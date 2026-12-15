# Library progress views

The README embeds `docs/progress.svg`. It is a static, GitHub-compatible image: no JavaScript, hosting service, GitHub Pages deployment or third-party badge provider is required. `docs/progress.html` is a self-contained offline dashboard. Download it and open it in a browser to search all IDs, filter by inventory or level, select individual circles, follow linked entries, and inspect theorem declarations. The GitHub repository file viewer does not execute this HTML.

## Sources of truth

- `research/roadmap.json`: every research subject, including planned and partially covered work. The roadmap status is an explicit declaration, **not** the maximum level of any linked scope.
- `verification/current.json`: scoped claims, assumptions, definitions, linked theorem names and next obligations.
- `verification/theorems.json`: all registered Lean declarations, including declarations not assigned to a particular scope.
- `benchmarks/registry.json`: benchmark adapter delivery status.
- `verification/delivery.json`: individual Rust, Python, R and Julia delivery targets. Update each entry when its actual delivery status changes. These are not proof claims.

The inventories overlap: a roadmap subject may link several proof scopes, and a scope may support several subjects. They must not be added into a project-completion percentage. A complete scoped L2 claim does not imply that the entire research family is complete. The proof audit remains authoritative about successful compilation, receipts, axioms and executable guards. The dashboard renders declarations from the checked-in manifests; it does not produce proof receipts or infer a new verification level.

| Circle | Meaning |
| --- | --- |
| Grey outline with dash | Planned; no completed level claimed |
| Slate 0 | L0 mathematical specification |
| Amber 1 | L1 executable reference |
| Blue 2 | L2 structural correctness |
| Purple 3 | L3 mathematical correctness |
| Green 4 | L4 verified native computation |
| Outlined numbered circle | Partial coverage at that level; remaining work |
| Neutral outline with plus | Non-planned delivery status; see exact status in the HTML |

The renderer supports all L0-L4 levels for future campaigns. The current Lean proof-audit policy still accepts only L0-L2 scope levels. Do not extend that policy or promote an entry simply to change its colour. Establish the corresponding proof, executable and native obligations first, then extend the audit policy and evidence requirements in a reviewed change.

## Update with every campaign

1. Update the source manifests as part of the mathematical/implementation change. Keep scope and roadmap IDs stable. Add new items to their respective registries; never drop a planned item merely because it is not implemented.
2. Run from the repository root:

   ```sh
   python3 scripts/progress.py
   python3 scripts/progress.py --check
   python3 -m unittest discover -s scripts -p 'test_progress.py'
   ```

3. Include the generated `docs/progress.svg`, `docs/progress.html` and the generated README section in the same commit/patch. Run the existing Lean audit as appropriate.

The generator updates only the README section between `AXIOMGP-PROGRESS:BEGIN` and `AXIOMGP-PROGRESS:END`. Do not edit the generated block, SVG or HTML by hand. Make layout changes in `scripts/progress.py` and `scripts/progress_template.html`. Generation is deterministic: there are no timestamps or environment-dependent URLs. The script uses Python's standard library only.

CI checks that the generated files match the committed manifests and fails if they are stale, without committing back to the repository. This avoids recursive workflow runs, permissions changes and unreviewed changes to proof claims. The existing consolidated audit ZIP includes both progress views when available and the progress-check log.

The per-subject [L2 closure register](l2-closure.md) is rendered from the same manifests. Run `python3 scripts/l2_closure.py` and `python3 scripts/l2_closure.py --check` after editing scope or roadmap entries.
