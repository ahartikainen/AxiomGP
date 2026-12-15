#!/usr/bin/env python3
"""Package available evidence even when a build or audit has failed."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import zipfile

ROOT = Path(__file__).resolve().parents[1]

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--out', required=True, type=Path)
    p.add_argument('--evidence', default='.audit', type=Path)
    a = p.parse_args()
    a.out = a.out.resolve()
    a.out.parent.mkdir(parents=True, exist_ok=True)
    evidence = (ROOT / a.evidence).resolve()
    revision = subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=ROOT, capture_output=True, text=True)
    metadata = {
        'revision': revision.stdout.strip() if revision.returncode == 0 else None,
        'run_id': os.environ.get('GITHUB_RUN_ID'),
        'run_attempt': os.environ.get('GITHUB_RUN_ATTEMPT'),
        'job_status': os.environ.get('AUDIT_JOB_STATUS', 'local'),
        'report_present': (evidence / 'report.json').is_file(),
        'toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
    }
    with zipfile.ZipFile(a.out, 'w', compression=zipfile.ZIP_DEFLATED) as z:
        z.writestr('metadata.json', json.dumps(metadata, indent=2)+'\n')
        for path in sorted(evidence.rglob('*')):
            if path.is_file() and path.resolve() != a.out and path.suffix != '.zip':
                z.write(path, 'audit/' + path.relative_to(evidence).as_posix())
        for rel in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'verification/current.json', 'verification/theorems.json', 'research/roadmap.json']:
            z.write(ROOT / rel, 'manifests/' + rel)
        for rel in ['benchmarks/registry.json', 'verification/delivery.json']:
            if (ROOT / rel).is_file():
                z.write(ROOT / rel, 'manifests/' + rel)
        for rel in ['docs/progress.svg', 'docs/progress.html', 'docs/l2-closure.md']:
            if (ROOT / rel).is_file():
                z.write(ROOT / rel, 'progress/' + Path(rel).name)
    print(a.out)

if __name__ == '__main__':
    main()
