#!/usr/bin/env python3
"""Render the L2 closure register from the same authoritative manifests as progress.py."""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def render():
    roadmap = json.loads((ROOT / 'research/roadmap.json').read_text(encoding='utf-8'))
    verification = json.loads((ROOT / 'verification/current.json').read_text(encoding='utf-8'))
    scopes = {s['id']: s for s in verification['algorithms']}
    planned = {
        'R05-21': 'Implement disjunctive kriging using an orthogonal score basis, conditional coefficient prediction and exact reconstruction of the target function; prove finite predictor identities.',
        'R06-04': 'Implement a positive rational spectral approximation of the Matern family; prove denominator admissibility, nonnegative spectral density and the finite covariance construction.',
        'R08-08': 'Implement conservative finite-volume Fokker-Planck and tangent sensitivity steps; prove mass conservation, positivity under explicit step restrictions and the discrete sensitivity identity.',
        'R12-05': 'Native extraction/IEEE correspondence is a native delivery and L4 obligation. Preserve a typed executable specification and an explicit numerical error contract; do not claim native correspondence from Lean-only proofs.',
        'R12-06': 'Language bindings and external benchmarks are delivery obligations. Specify interface and finite conformance fixtures at L2; actual adapters and benchmark execution require later implementation.',
        'R12-18': 'Specify executable handle lifecycle, status, ownership and serialized model-version transitions; prove invalid transitions are rejected and ownership invariants preserved. Native ABI correspondence is later-stage.',
    }
    rows = [item for f in roadmap['families'] for item in f['items']]
    counts = {s: sum(x['status'] == s for x in rows) for s in ('reference_L2', 'partial_L2', 'planned')}
    lines = ['# L2 closure register', '', f"Round {verification['round']}. {len(rows)} research subjects: {counts['reference_L2']} complete scoped reference claims, {counts['partial_L2']} partial, {counts['planned']} planned.", '', 'This is a work register, not a proof audit. L2 means an executable reference and structural invariants under stated assumptions; L3 probability-law/convergence claims and L4 native/IEEE correspondence remain separate. The linked scope descriptions and `next` fields are recorded verbatim as evidence and follow-up obligations. Some follow-up obligations belong to later levels. A partial subject must not be promoted merely because a linked scope is L2. Review the subject-specific remaining algorithm coverage and explicitly justify promotion in the roadmap.', '', 'Native extraction/IEEE correspondence and language bindings/benchmarks remain planned delivery obligations. The versioned handle lifecycle now has a pure Lean reference; native ABI execution and serialization correspondence remain open. These subjects stay visible alongside mathematical subjects.', '']
    for f in roadmap['families']:
        lines += ['## ' + f['family'], '']
        for item in f['items']:
            linked = [scopes[s] for s in item.get('scopes', [])]
            lines += [f"### {item['id']} — {item['subject']}", '', f"**Status:** `{item['status']}`. " + ('**Scopes:** ' + ', '.join(s['id'] for s in linked) + '.' if linked else 'No registered reference scope.'), '']
            if item['status'] == 'reference_L2':
                lines += ['The roadmap records a complete reference-level claim. Preserve its regression checks; this does not certify the full native or probability-law implementation.', '']
            if item.get('completion_note'):
                lines += ['**Completion boundary:** ' + item['completion_note'], '']
            if linked:
                for scope in linked:
                    lines.append(f"- **{scope['id']}** — {scope['scope']}. Next: {scope['next']}")
                lines.append('')
            else:
                lines += [planned.get(item['id'], 'Add an executable reference for this subject, register its structural invariants and test admissible and rejected inputs.'), '']
    return '\n'.join(lines).rstrip() + '\n'


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check', action='store_true')
    args = p.parse_args()
    dest = ROOT / 'docs/l2-closure.md'
    expected = render()
    if args.check:
        if not dest.exists() or dest.read_text(encoding='utf-8') != expected:
            p.error('stale L2 closure register; run python3 scripts/l2_closure.py')
    else:
        dest.write_text(expected, encoding='utf-8')
    print('L2 closure register: ' + ('verified' if args.check else 'generated'))


if __name__ == '__main__':
    main()
