#!/usr/bin/env python3
"""Deterministic, dependency-free library progress views. No inferred promotions."""
import argparse
from collections import Counter, defaultdict
import html
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
BEGIN = '<!-- AXIOMGP-PROGRESS:BEGIN -->'
END = '<!-- AXIOMGP-PROGRESS:END -->'
COLORS = {'L0': '#52637a', 'L1': '#b45309', 'L2': '#215dbe',
          'L3': '#7c3ca8', 'L4': '#15803d', 'planned': '#94a3b8', 'other': '#52637a'}
LEVELS = [f'L{i}' for i in range(5)]
ALIASES = {
    'linear': 'Linear algebra', 'gaussian': 'Gaussian foundations',
    'kernel': 'Kernels', 'kernels': 'Kernels',
    'gaussian process': 'Gaussian processes', 'gaussian_process': 'Gaussian processes',
    'filtering': 'State-space / filtering', 'state-space': 'State-space / filtering',
    'state_space': 'State-space / filtering', 'splines': 'Splines',
    'geostatistics': 'Fields / geostatistics', 'spatial': 'Fields / geostatistics',
    'precision fields': 'Precision fields', 'structured': 'GP solvers / approximation',
    'approximation': 'GP solvers / approximation', 'GP approximation': 'GP solvers / approximation',
    'processes': 'Stochastic processes', 'sde': 'SDE', 'spde': 'SPDE',
    'likelihoods': 'Non-Gaussian', 'non-Gaussian': 'Non-Gaussian',
    'probabilistic numerics': 'Probabilistic numerics', 'interop': 'Interoperability',
}
ADAPTER_FAMILIES = {'gp': 'Gaussian processes', 'filtering': 'Filtering', 'fields': 'Fields / geostatistics',
                    'splines': 'Splines', 'sde_spde': 'SDE / SPDE', 'probnum': 'Probabilistic numerics',
                    'general_inference': 'General inference'}


def load(root, rel):
    return json.loads((root / rel).read_text(encoding='utf-8'))


def unique(items, key, label):
    result = {}
    for item in items:
        k = item[key]
        if k in result:
            raise ValueError(f'duplicate {label}: {k}')
        result[k] = item
    return result


def roadmap_style(status):
    if status == 'planned':
        return 'planned', 'planned'
    m = re.fullmatch(r'(reference|partial)_(L[0-4])', status)
    if not m:
        raise ValueError(f'unknown roadmap status: {status}')
    return m[2], 'partial' if m[1] == 'partial' else 'full'


def collect(root):
    manifest = load(root, 'verification/current.json')
    roadmap = load(root, 'research/roadmap.json')
    theorem_manifest = load(root, 'verification/theorems.json')
    benchmarks = load(root, 'benchmarks/registry.json')
    delivery = load(root, 'verification/delivery.json')
    scopes = unique(manifest['algorithms'], 'id', 'scope ID')
    theorems = unique(theorem_manifest['theorems'], 'name', 'theorem')
    subjects = unique([i for f in roadmap['families'] for i in f['items']], 'id', 'roadmap ID')
    unique(benchmarks['adapters'], 'id', 'benchmark ID')
    unique(delivery['targets'], 'id', 'delivery ID')
    if str(manifest['round']).lstrip('0') != str(theorem_manifest['round']).lstrip('0'):
        raise ValueError('round mismatch in verification manifests')
    groups = {'roadmap': {}, 'scopes': {}, 'benchmarks': {}, 'delivery': {}}
    rows = []
    scope_subjects = defaultdict(list)
    theorem_scopes = defaultdict(list)
    for f in roadmap['families']:
        for item in f['items']:
            level, kind = roadmap_style(item['status'])
            links = item.get('scopes', [])
            if not set(links) <= scopes.keys():
                raise ValueError(f'unknown scope in {item["id"]}')
            if level in LEVELS and not any(scopes[s]['level'] in LEVELS and int(scopes[s]['level'][1]) >= int(level[1]) for s in links):
                raise ValueError(f'no linked scope supports declared status in {item["id"]}')
            for s in links:
                scope_subjects[s].append(item['id'])
            add(groups, rows, 'roadmap', f['family'], item['id'], item['subject'], level, kind,
                item['status'], target=item['target'], links=[f'scopes:{s}' for s in links])
    for i in manifest['algorithms']:
        level = i['level']
        if level not in LEVELS:
            raise ValueError(f'unknown scope level: {level}')
        if not set(i['theorems']) <= theorems.keys():
            raise ValueError(f'unknown theorem in {i["id"]}')
        for thm in i['theorems']:
            theorem_scopes[thm].append(i['id'])
        for module in i['modules']:
            if not (root / 'lean/AxiomGP' / (module + '.lean')).is_file():
                raise ValueError(f'missing module in {i["id"]}: {module}')
        add(groups, rows, 'scopes', ALIASES.get(i['family'], i['family']), i['id'], i['scope'], level, 'full',
            level, assumptions=i['assumptions'], next=i['next'], modules=i['modules'], definitions=i['definitions'],
            theorems=i['theorems'], links=[f'roadmap:{s}' for s in scope_subjects[i['id']]], source_family=i['family'])
    for i in benchmarks['adapters']:
        add(groups, rows, 'benchmarks', ADAPTER_FAMILIES.get(i['family'], i['family']), i['id'], i['id'],
            'planned' if i['status'] == 'planned' else 'other', 'delivery', i['status'])
    for i in delivery['targets']:
        if not (root / i['source']).is_file():
            raise ValueError(f'missing delivery source: {i["source"]}')
        add(groups, rows, 'delivery', 'Native and language interfaces', i['id'], i['subject'],
            'planned' if i['status'] == 'planned' else 'other', 'delivery', i['status'], source=i['source'])
    inventory = [dict(t, scopes=theorem_scopes[t['name']]) for t in theorem_manifest['theorems']]
    return {'round': manifest['round'], 'groups': groups, 'rows': rows, 'theorems': inventory,
            'level_counts': dict(Counter(i['level'] for i in scopes.values())),
            'roadmap_counts': dict(Counter(i['status'] for i in subjects.values())),
            'module_count': len(list((root / 'lean/AxiomGP').rglob('*.lean'))),
            'counts': {'roadmap': len(subjects), 'scopes': len(scopes), 'benchmarks': len(benchmarks['adapters']), 'delivery': len(delivery['targets'])}}


def add(groups, rows, view, family, id_, subject, level, kind, status, **details):
    row = dict(key=f'{view}:{id_}', view=view, family=family, id=id_, subject=subject, level=level,
               kind=kind, status=status, **details)
    rows.append(row)
    groups[view].setdefault(family, []).append(row)


def esc(s):
    return html.escape(str(s), quote=True)


def label(row):
    if row['kind'] == 'partial':
        return f'Partial {row["level"]}'
    if row['kind'] == 'delivery':
        return f'{row["status"]} (delivery only)'
    return 'Planned' if row['level'] == 'planned' else row['level']


def code(row):
    return row['level'][1] if row['level'] in LEVELS else ('-' if row['level'] == 'planned' else '+')


def dot_svg(row, x, y, radius=8):
    level, kind = row['level'], row['kind']
    color = COLORS[level]
    hollow = kind == 'partial' or level == 'planned' or kind == 'delivery'
    title = f'{row["id"]} | {row["subject"]} | {label(row)}'
    return (f'<g data-item="{esc(row["key"])}"><title>{esc(title)}</title>'
            f'<circle cx="{x}" cy="{y}" r="{radius}" fill="{"#ffffff" if hollow else color}" stroke="{color}" stroke-width="{2 if hollow else 1}"/>'
            f'<text x="{x}" y="{y+3.1}" text-anchor="middle" font-size="9" font-weight="700" fill="{"#334155" if hollow else "#ffffff"}">{code(row)}</text></g>')


def svg(data):
    # Fixed light background is readable in both GitHub themes. No JS or external fonts.
    width = 1160
    parts = []
    def text(x, y, s, size=15, color='#334155', weight=400, anchor='start'):
        parts.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{esc(s)}</text>')
    def rect(x,y,w,h,fill='#ffffff',stroke='#dbe4ef',r=12):
        parts.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" fill="{fill}" stroke="{stroke}"/>')
    text(32, 39, 'AxiomGP | Library progress', 26, '#14243a', 700)
    text(32, 64, f'Round {data["round"]}  /  Declared proof inventory; audit results are authoritative', 13)
    lc=data['level_counts']; rc=data['roadmap_counts']; counts=data['counts']
    stats=[(str(counts['roadmap']), 'research subjects'),(str(counts['scopes']), 'verification scopes'),(str(len(data['theorems'])), 'registered theorems'),(str(lc.get('L4',0)), 'L4 scopes')]
    for idx,(value,description) in enumerate(stats):
        x=32+idx*277; rect(x,82,265,68,'#f8fafc'); text(x+13,113,value,25,'#14243a',700); text(x+13,135,description,13)
    x=42
    for level in ['planned',*LEVELS]:
        dummy=dict(key=f'legend:{level}',id=level,subject=level,level=level,kind='full',status=level)
        parts.append(dot_svg(dummy,x,177)); text(x+14,182,'Planned' if level=='planned' else level,13); x+=100 if level=='planned' else 64
    dummy=dict(key='legend:partial',id='partial',subject='Partial L2',level='L2',kind='partial',status='partial_L2')
    parts.append(dot_svg(dummy,x+4,177)); text(x+18,182,'Outlined number = partial coverage',13)
    y0=207; panelw=539; dots_per_line=25; step=19
    def panel(x, y, groups, title, subtitle):
        bodyh=sum(40+19*((len(items)+dots_per_line-1)//dots_per_line) for items in groups.values())
        h=bodyh+70; rect(x,y,panelw,h)
        text(x+17,y+27,title,19,'#14243a',700); text(x+17,y+48,subtitle,12)
        yy=y+73
        for family,items in groups.items():
            text(x+17,yy,family,14,'#14243a',600)
            text(x+panelw-17,yy,str(len(items)),12,'#52637a',500,'end')
            for j,row in enumerate(items):
                parts.append(dot_svg(row,x+25+(j%dots_per_line)*step,yy+19+(j//dots_per_line)*19))
            yy+=40+19*((len(items)+dots_per_line-1)//dots_per_line)
        return h
    road_sub=f'{counts["roadmap"]} items: {sum(v for k,v in rc.items() if k.startswith("reference_"))} complete, {sum(v for k,v in rc.items() if k.startswith("partial_"))} partial, {rc.get("planned",0)} planned'
    scope_sub='  |  '.join(f'{l}: {lc.get(l,0)}' for l in LEVELS)
    h1=panel(32,y0,data['groups']['roadmap'],'Research roadmap',road_sub)
    h2=panel(589,y0,data['groups']['scopes'],'Registered proof scopes',scope_sub)
    y=y0+max(h1,h2)+16
    adapters=[r for r in data['rows'] if r['view']=='benchmarks']; delivery=[r for r in data['rows'] if r['view']=='delivery']
    def small_panel(x,y,rows,title,cols):
        h=55+22*((len(rows)+cols-1)//cols)+20; rect(x,y,panelw,h); text(x+17,y+27,title,17,'#14243a',700)
        for j,r in enumerate(rows): parts.append(dot_svg(r,x+25+(j%cols)*21,y+49+(j//cols)*22))
        return h
    h=max(small_panel(32,y,adapters,f'External benchmark adapters ({len(adapters)})',23),small_panel(589,y,delivery,f'Native / language delivery ({len(delivery)})',23))
    height=y+h+45
    text(32,height-21,'One circle per registry item. Roadmap, scope and delivery counts are separate; an L2 scope is not family-wide certification.',12)
    return f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}" role="img" aria-labelledby="title desc" font-family="Arial,Helvetica,sans-serif">\n<title id="title">AxiomGP progress round {esc(data["round"])}</title><desc id="desc">{esc(road_sub)}. {esc(scope_sub)}. Green is L4; outlined circles indicate partial coverage.</desc><rect width="100%" height="100%" rx="16" fill="#f1f5f9"/>\n'+'\n'.join(parts)+'\n</svg>\n'


def page(data, template):
    groups=[]
    names={'roadmap':'Research roadmap','scopes':'Registered proof scopes','benchmarks':'External benchmark adapters','delivery':'Native and language delivery'}
    for view,families in data['groups'].items():
        groups.append(f'<section class="view" data-view="{view}"><h2>{names[view]} <span class="count">{data["counts"][view]}</span></h2><div class="group-grid">')
        for family,rows in families.items():
            groups.append(f'<section class="group" data-family="{esc(family)}"><h3>{esc(family)} <span class="count">{len(rows)}</span></h3><div class="items">')
            for row in rows:
                title=f'{row["id"]}: {row["subject"]} ({label(row)})'
                groups.append(f'<button class="item" type="button" data-key="{esc(row["key"])}" aria-label="{esc(title)}" title="{esc(title)}" aria-pressed="false"><span class="dot {esc(row["kind"])}" style="--dot:{COLORS[row["level"]]}" data-level="{row["level"]}">{code(row)}</span><span class="item-id">{esc(row["id"])}</span></button>')
            groups.append('</div></section>')
        groups.append('</div></section>')
    lc=data['level_counts']; rc=data['roadmap_counts']; c=data['counts']
    stats=[(c['roadmap'],'roadmap subjects'),(c['scopes'],'proof scopes'),(len(data['theorems']),'registered theorems'),(lc.get('L4',0),'L4 scopes')]
    stats_html=''.join(f'<div class="stat"><strong>{value}</strong><span>{esc(name)}</span></div>' for value,name in stats)
    summary=(f'Roadmap: {sum(v for k,v in rc.items() if k.startswith("reference_"))} complete, {sum(v for k,v in rc.items() if k.startswith("partial_"))} partial, {rc.get("planned",0)} planned. '
             f'Scopes: '+', '.join(f'{l}: {lc.get(l,0)}' for l in LEVELS)+'.')
    legend=[]
    for l in ['planned',*LEVELS]:
        legend.append(f'<span><i class="dot full" style="--dot:{COLORS[l]}" data-level="{l}">{"-" if l=="planned" else l[1]}</i>{"Planned" if l=="planned" else l}</span>')
    legend.append(f'<span><i class="dot partial" style="--dot:{COLORS["L2"]}" data-level="L2">2</i>Partial (outlined)</span>')
    theorem_rows=''.join(f'<tr><td>{esc(t["name"])}</td><td>{esc(t["source"])}</td><td>{esc(", ".join(t["scopes"]) or "Not assigned to a scope")}</td></tr>' for t in data['theorems'])
    # JSON inside a script element: protect closing tags and markup.
    payload=json.dumps({'rows':data['rows']},ensure_ascii=True,separators=(',',':')).replace('<','\\u003c').replace('>','\\u003e').replace('&','\\u0026')
    replacements={'@@ROUND@@':esc(data['round']),'@@STATS@@':stats_html,'@@SUMMARY@@':esc(summary),'@@LEGEND@@':''.join(legend),'@@GROUPS@@':'\n'.join(groups),'@@THEOREMS@@':theorem_rows,'@@DATA@@':payload}
    for token,value in replacements.items():
        template=template.replace(token,value)
    return template


def readme_block(data):
    lc=data['level_counts']; rc=data['roadmap_counts']; c=data['counts']
    return '\n'.join([BEGIN,'## Library progress','',f'**Round {data["round"]}** — {c["roadmap"]} research subjects, {c["scopes"]} scoped verification entries, {len(data["theorems"])} registered theorems.', '',
        '[![AxiomGP full-library progress](docs/progress.svg)](docs/progress.html)','',
        f'**Scope levels:** '+ ' · '.join(f'{l}: {lc.get(l,0)}' for l in LEVELS)+'.', '',
        f'**Research subjects:** {sum(v for k,v in rc.items() if k.startswith("reference_"))} complete reference claims · {sum(v for k,v in rc.items() if k.startswith("partial_"))} partial · {rc.get("planned",0)} planned.', '',
        f'**Other delivery targets:** {c["benchmarks"]} benchmark adapters and {c["delivery"]} native/language targets (not proof levels).','',
        'Green = L4; purple = L3; blue = L2; amber = L1; slate = L0; grey outline = planned. Outlined numbered circles mean partial coverage. Counts describe the committed manifests, not a new successful proof audit or a percentage of the entire project. Roadmap subjects and proof scopes overlap; do not add them together.','',
        '[Interactive offline HTML](docs/progress.html) — download and open locally for search, filters, item details, theorem names and next obligations. GitHub renders the SVG directly in this README; it does not execute the HTML file from the repository view. See [progress maintenance](docs/progress.md).', '',END])


def replace_readme(text, block):
    if text.count(BEGIN)!=1 or text.count(END)!=1 or text.index(BEGIN)>text.index(END):
        raise ValueError('README must contain exactly one ordered progress marker pair')
    return text[:text.index(BEGIN)]+block+text[text.index(END)+len(END):]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check',action='store_true',help='fail if committed generated files are stale; do not write')
    args=p.parse_args()
    try:
        data=collect(ROOT)
        outputs={'docs/progress.svg':svg(data), 'docs/progress.html':page(data,(ROOT/'scripts/progress_template.html').read_text(encoding='utf-8')),
                 'README.md':replace_readme((ROOT/'README.md').read_text(encoding='utf-8'),readme_block(data))}
        stale=[]
        for rel,value in outputs.items():
            path=ROOT/rel
            if not path.is_file() or path.read_bytes()!=value.encode('utf-8'):
                stale.append(rel)
                if not args.check:
                    path.write_bytes(value.encode('utf-8'))
        if stale and args.check:
            print('Stale progress files: '+', '.join(stale)+'; run python3 scripts/progress.py and commit the outputs.',file=sys.stderr)
            return 1
        print(f'Progress round {data["round"]}: {data["counts"]}; {len(data["theorems"])} registered theorems. '+('Verified generated files.' if args.check else f'Updated {len(stale)} files.'))
        return 0
    except (ValueError, KeyError, OSError, TypeError) as e:
        print(f'Progress generation failed: {e}',file=sys.stderr)
        return 1


if __name__=='__main__':
    sys.exit(main())
