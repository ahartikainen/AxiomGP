#!/usr/bin/env python3
"""Compile an axiom inventory and regression fixtures; fail closed on missing receipts.
The declared source grammar is intentionally narrow. When adding new theorem declaration
styles, extend inventory parsing rather than accidentally skipping declarations.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
import time
from collections import Counter

ROOT = Path(__file__).resolve().parents[1]

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def strip_comments(text):
    out = []
    i = 0
    depth = 0
    in_string = False
    while i < len(text):
        c = text[i]
        pair = text[i:i+2]
        if depth:
            if pair == '/-':
                depth += 1
                out.append('  ')
                i += 2
            elif pair == '-/':
                depth -= 1
                out.append('  ')
                i += 2
            else:
                out.append('\n' if c == '\n' else ' ')
                i += 1
        elif in_string:
            if c == '\\' and i + 1 < len(text):
                out.append('  ')
                i += 2
            else:
                if c == '"':
                    in_string = False
                out.append('\n' if c == '\n' else ' ')
                i += 1
        elif pair == '/-':
            depth = 1
            out.append('  ')
            i += 2
        elif pair == '--':
            j = text.find('\n', i)
            if j < 0:
                j = len(text)
            out.append(' ' * (j-i))
            i = j
        elif c == '"':
            in_string = True
            out.append(' ')
            i += 1
        else:
            out.append(c)
            i += 1
    if depth or in_string:
        raise ValueError('unterminated comment or string')
    return ''.join(out)

def inventory():
    declarations = []
    errors = []
    source_hashes = {}
    for p in sorted((ROOT/'lean').rglob('*.lean')):
        rel = p.relative_to(ROOT).as_posix()
        source_hashes[rel] = sha(p)
        content = strip_comments(p.read_text(encoding='utf-8'))
        if re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac)\b', content):
            errors.append(f'Forbidden placeholder/trust escape in {rel}')
        if re.search(r'\b(set_option\s+(?:warningAsError|debug\.skipKernelTC))\b', content):
            errors.append(f'Potential proof/audit bypass in {rel}')
        if not rel.startswith('lean/AxiomGP/'):
            continue
        ns = []
        for lineno,line in enumerate(content.splitlines(),1):
            if m := re.fullmatch(r'namespace\s+(\S+)\s*',line):
                ns.append(m[1])
            elif m := re.fullmatch(r'end\s+(\S+)\s*',line):
                if not ns or ns[-1] != m[1]:
                    errors.append(f'Unhandled namespace at {rel}:{lineno}')
                else:
                    ns.pop()
            elif m := re.match(r'^theorem\s+([^\s:(]+)',line):
                declarations.append({'name':'.'.join(ns+[m[1]]),'source':rel})
            elif re.match(r'^\s*(?:@[\S ]+\s+)?(?:private |protected |public )?(?:theorem|lemma)\b',line):
                errors.append(f'Unsupported theorem syntax at {rel}:{lineno}')
        if ns:
            errors.append(f'Unclosed namespace in {rel}')
    return declarations, errors, source_hashes

def run(cmd, path, log):
    started = time.monotonic()
    res = subprocess.run(cmd+[str(path)], cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    duration = time.monotonic() - started
    res.duration = duration
    log.write_text(f"command: {shlex.join(cmd+[str(path)])}\nexit: {res.returncode}\nduration_seconds: {duration:.3f}\n\n" + res.stdout, encoding='utf-8')
    print(f'{path.name}: exit {res.returncode}', flush=True)
    if res.stdout:
        print(res.stdout[-2000:], flush=True)
    return res

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--lean-command', default='lake env lean', help='Override only for a separately prepared local Lean environment')
    ap.add_argument('--out', default='.audit')
    args=ap.parse_args()
    out=(ROOT/args.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    cfg=json.loads((ROOT/'verification/theorems.json').read_text())
    levels=json.loads((ROOT/'verification/current.json').read_text())
    expected=cfg['theorems']
    decl, errors, hashes=inventory()
    if sorted((x['name'],x['source']) for x in decl)!=sorted((x['name'],x['source']) for x in expected):
        errors.append('Theorem inventory mismatch; review and commit updated inventory')
    names=[x['name'] for x in expected]
    if len(set(names)) != len(names):
        errors.append('Duplicate theorem names in inventory')
    ids=set()
    for item in levels['algorithms']:
        if item['id'] in ids:
            errors.append(f'Duplicate scope ID {item["id"]}')
        ids.add(item['id'])
        if item['level'] not in {'L0','L1','L2'}:
            errors.append(f'Unsupported level {item["id"]}')
        if item['level']=='L2' and not item['theorems']:
            errors.append(f'L2 without theorem obligation {item["id"]}')
        if not set(item['theorems']).issubset(names):
            errors.append(f'Unknown theorem in scope {item["id"]}')
        for module in item['modules']:
            if not (ROOT/'lean/AxiomGP'/f'{module}.lean').is_file():
                errors.append(f'Missing module {module}')
    audit=out/'AxiomAudit.lean'
    audit.write_text('import AxiomGP\n'+'\n'.join(f'#print axioms {n}' for n in names)+'\n', encoding='utf-8')
    cmd=shlex.split(args.lean_command)
    res=run(cmd,audit,out/'axioms.log')
    receipts={}
    for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",res.stdout,re.S):
        name, values=m.groups()
        if name in receipts:
            errors.append(f'Duplicate kernel receipt {name}')
        receipts[name]=[x.strip() for x in (values or '').split(',') if x.strip()]
    if res.returncode:
        errors.append('Lean axiom command failed')
    if set(receipts)!=set(names):
        errors.append(f'Axiom receipt set mismatch: missing={sorted(set(names)-set(receipts))}; extra={sorted(set(receipts)-set(names))}')
    allowed=set(cfg['allow_axioms'])
    for n,vals in receipts.items():
        if unexpected:=set(vals)-allowed:
            errors.append(f'{n}: unapproved axioms {sorted(unexpected)}')
    fixtures=sorted((ROOT/'lean/AxiomGPTests').glob('*.lean'))
    guard_count=0
    guard_passed=0
    guard_time=0.0
    fixture_reports=[]
    for fixture in fixtures:
        count=len(re.findall(r'^#guard\b',strip_comments(fixture.read_text(encoding='utf-8')),re.M))
        test=run(cmd,fixture,out/f'regression-{fixture.stem}.log')
        guard_count+=count
        guard_time+=test.duration
        if test.returncode:
            errors.append(f'Reference fixtures failed: {fixture.name}')
        else:
            guard_passed+=count
        fixture_reports.append({'file':fixture.name,'guards':count,'passed':test.returncode==0})
    if not fixtures:
        errors.append('No reference fixture files found')
    try:
        revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True,stderr=subprocess.DEVNULL).strip()
    except subprocess.CalledProcessError:
        revision=None
    roadmap=json.loads((ROOT/'research/roadmap.json').read_text())
    subjects=[x for f in roadmap['families'] for x in f['items']]
    for x in subjects:
        if not set(x.get('scopes',[])).issubset(ids):
            errors.append(f'Unknown scope in roadmap {x["id"]}')
    report={'schema':2,'round':levels['round'],'passed':not errors,'git_revision':revision,
        'theorems_expected':len(names),'theorems_receipted':len(receipts),'theorems':receipts,
        'reference_guards':guard_count,'reference_guards_passed':guard_passed,'fixture_reports':fixture_reports,
        'scoped_levels':{level:sum(x['level']==level for x in levels['algorithms']) for level in ['L0','L1','L2']},
        'roadmap_status':dict(Counter(x['status'] for x in subjects)),
        'unexpected_axioms':sorted({a for vals in receipts.values() for a in vals}-allowed),
        'timings_seconds':{'axiom_audit':res.duration,'reference_guards':guard_time},
        'source_sha256':hashes,'manifest_sha256':{f:sha(ROOT/f) for f in ['lean-toolchain','lakefile.toml','lake-manifest.json','verification/current.json','verification/theorems.json','research/roadmap.json']},'errors':errors}
    (out/'report.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k not in {'theorems','source_sha256','manifest_sha256'}},indent=2),flush=True)
    return 0 if not errors else 1

if __name__=='__main__':
    sys.exit(main())
