# Local agent workflow

## 1. Set up and choose an obligation

Run from the root of your AxiomGP checkout. Lean 4.36.0 and the Mathlib
revision in the committed manifest are required for proof work. Use Elan /
Lake and Python 3 (standard library only for project scripts). In Windows use
the same toolchain in WSL2 if native Windows setup is unsuitable. Use Bash
for the shell examples below. Never change versions just to get proofs through.

```bash
git status --short
git log -1 --oneline
lean --version
lake --version
lake exe cache get
lake build
python3 scripts/agent_tasks.py --check
python3 scripts/agent_tasks.py --open
python3 scripts/agent_tasks.py --task WP-P01
```

The cache command may require network access initially. On a disconnected
machine use an already prepared, matching toolchain and Mathlib cache; if
these are unavailable, clearly record the blocker instead of treating a
source-code review as a Lean proof check. Retain the actual toolchain version,
Mathlib revision and build commands in evidence.

Select a work package, one or a few specific `Rxx-xx` subjects and a concrete
obligation that can be solved in a reviewable batch. Work package goals are
suggestions, not replacement formal definitions; always check what the
latest source already provides. The queue reads manifest statuses live;
when adding a new roadmap subject, assign it to one work package and update
the queue. It is not authoritative for proof completion.

**Local-agent prompt example:**

> Read AGENTS.md, docs/product.md, docs/verification.md and this workflow.
> Work on WP-D01, subject R08-05: extend the existing adaptive integrator so
> that accepted leaves have auditable local tolerances while preserving the
> original time and supplied total noise. Inspect current source and linked
> scopes first. Implement the smallest legitimate missing reference and
> named theorems, plus positive and negative guards. Do not claim a global
> stochastic error bound or Brownian law. Register the changes, run targeted
> checks and full audit if feasible. Return a local commit/patch and handoff.
> No push, no weakening, no hidden skips.

## 2. Bound the changes and coordinate local workers

One agent works on one package/subtask at a time. Multiple independently
running local workers may use separate worktrees and local branches; do not
let them edit the same checkout simultaneously. For example from a clean
reviewed baseline:

```bash
git worktree add -b agent/wp-d01 ../axiomgp-wp-d01 HEAD
cd ../axiomgp-wp-d01
git status --short
git rev-parse HEAD
```

Local branching is not remote authorization. Don't switch away from or
modify an owner's dirty checkout. Different worktrees need their own
project build outputs; a shared immutable matching Mathlib cache is fine,
not a shared writable project olean directory. Avoid unnecessary dependency
re-downloads. Work only on allocated modules and fixtures; do not change
fundamental definitions without coordinator review. If package A needs a
new common lemma from package B, agree on its signature or merge the
reviewed mathematical dependency locally before starting dependent tasks.
Priority is not a dependency graph; actual imports and proof assumptions
decide the dependency order.

**Parallel integration policy:** root imports, both verification manifests,
roadmap, generated outputs and audit scripts are shared. Agents may update
them in separate local branches for self-contained testing. The integrator
must reconcile these files deliberately, re-check theorem/scope IDs,
preserve all existing requirements, regenerate outputs once and run
the combined full audit on the integrated revision. Never resolve a
manifest conflict by selecting one side wholesale. Use new unique IDs
coordinated by the integrator. Work-package assignment IDs are scheduling
IDs, **not** scope IDs or Lean namespace names.

Prefer small coherent commits: one missing algorithm reference or tightly
related theorem/guard batch. Do not bulk reformat, rename, introduce a large
framework, or implement another repository's solver. Use existing primitives
and import narrow modules. Leave a note on a blocked mathematical claim
rather than repeatedly spending hours on an unclear goal.

## 3. Mathematical task specification

Before coding, establish the exact contract in the handoff or a short
research note:

- Subject ID and linked scope IDs; which finite algorithm or theorem is
  missing; input/output types and shapes; edge cases and rejection semantics.
- Domain assumptions (positivity, rank, support, regularity, independence,
  finite/infinite setting), reference definition or pseudocode, intended
  theorem statements, whether each is soundness, completeness, law or bound.
- Complexity expectation, approximation class (exact finite, discretization,
  deterministic/stochastic bound, convergence or heuristic); note if a
  claim belongs to L3 instead of L2. Use exact arithmetic where appropriate.
- Positive fixture, independent tiny exact comparison, negative/malformed
  case and meaningful degenerate/boundary case. For a law-only theorem,
  consider a counterexample to any weakened hypothesis; do not invent
  dummy executable tests that could not exercise the claim.
- Verified literature anchors and method assumptions in research notes,
  including known limitations and what distinguishes competing methods.
  Do not paste literature into Lean implementation source or invent references.

Use a name and a proof that add mathematical value. If only accepted-output
soundness is proved, write exactly that; success of a checked routine from
an input class needs a separate totality/completeness theorem. If you have
a candidate proof but cannot typecheck it, do not register it as completed.

## 4. Implement and register

1. Reuse foundations in `lean/AxiomGP/Foundations` and existing
   representation-specific modules, not a second dense algebra stack.
   Keep the mathematical statement independent of external providers.
2. Write conventional namespace and top-level `theorem` declarations
   that the current inventory parser handles. Prove from stated assumptions
   using Lean/Mathlib; avoid unsupported declaration styles unless the
   inventory/audit is upgraded and reviewed separately.
3. Add a `lean/AxiomGPTests/...` fixture with executable `#guard` positive
   and negative cases; prefer exact rational comparisons. Register imports
   in `lean/AxiomGPTests.lean`. Register the implementation module in the
   appropriate library import chain (`lean/AxiomGP.lean` /
   `lean/AxiomGP/Reference.lean`).
4. Register **every** declared theorem with fully qualified name and source
   in `verification/theorems.json`; every new or extended scoped obligation
   in `verification/current.json` with ID, family, precise scope, allowed
   reference level, modules, definitions, theorems, assumptions and next
   obligations. Update both round fields consistently when integrating a
   new proof round. Do not change the allow-list.
5. Link scopes to the existing research subject in `research/roadmap.json`;
   only promote when its explicit reference completion boundary is met.
   Preserve earlier completion notes, and record any remaining L3/L4 tasks.
6. Regenerate derived artifacts and check them. If only the proposed task
   queue changed, leave proof-round numbers and verification manifests alone.

## 5. Validate (targeted first, complete before claiming a verified revision)

Start with the exact touched Lean module; replace these illustrative
filenames with the real paths. Lean source checking alone does not ensure
the rebuilt root imports or olean files are current.

```bash
# Example using existing modules; substitute new/changed ones.
lake env lean lean/AxiomGP/SDE/Recursive.lean
lake build AxiomGP
# Use the actual changed test module(s) here:
lake env lean lean/AxiomGPTests/Campaign0026.lean
```

For fast iteration use the matching prepared local Lean environment where
needed (document exact commands and paths); never reuse stale project
oleans. Rebuild all imports and inspect compiler warnings. A targeted
axiom check can be made in a temporary `.audit/TargetAudit.lean` file with
`import AxiomGP` followed by one `#print axioms Fully.Qualified.Theorem`
for every new or altered theorem in the actual batch. Execute
`lake env lean .audit/TargetAudit.lean`, preserve the log, and check the exact
receipt set and allow-list. A successful process exit by itself is not a
successful axiom audit. If a changed theorem affects dependents, extend checks
to those modules/theorems. Never label this targeted evidence as the full
audit report.

Generate and verify the reports:

```bash
python3 scripts/l2_closure.py
python3 scripts/progress.py
python3 scripts/l2_closure.py --check
python3 scripts/progress.py --check
python3 scripts/agent_tasks.py --check
python3 -m unittest discover -s scripts -p 'test_*.py'
git diff --check
```

A quick inventory preflight (does not run Lean or verify axioms):

```bash
python3 - <<'PY'
from scripts.audit import inventory, ROOT
import json
actual, errors, _ = inventory()
expected = json.loads((ROOT / "verification/theorems.json").read_text())["theorems"]
key = lambda x: (x["name"], x["source"])
assert not errors, errors
assert sorted(map(key, actual)) == sorted(map(key, expected)), "Theorem inventory mismatch"
print(f"Inventory: {len(actual)} declarations")
PY
```

For a complete check, use the canonical fail-closed runner and package logs
including failures. Do not change the script or fixtures to make a run pass.

```bash
set -o pipefail
mkdir -p .audit
audit_dir=$(mktemp -d .audit/run-XXXXXX)
build_rc=0
audit_rc=not-run
if lake build 2>&1 | tee "$audit_dir/build.log"; then
    audit_rc=0
    python3 scripts/audit.py --out "$audit_dir" 2>&1 | tee "$audit_dir/audit.log" || audit_rc=$?
else
    build_rc=$?
fi
printf 'build_exit=%s\naudit_exit=%s\n' "$build_rc" "$audit_rc" > "$audit_dir/status.txt"
python3 scripts/package_audit.py --evidence "$audit_dir" \
    --out "../zip-axiomgp-local-audit-$(basename "$audit_dir").zip"
# Package creation is not success: require both checks to have passed.
test "$build_rc" = 0 && test "$audit_rc" = 0
```

Use a fresh evidence directory as above so a failed run cannot accidentally
package a previous pass. Record each exit status. Check
`$audit_dir/report.json`: exact theorem receipts,
no unexpected axioms, all expected regression guards passed, `passed: true`,
matching source/manifest/toolchain identity and appropriate commit revision.
Final verification should be run on the committed tree; a dirty-tree run may
have relevant file hashes but report an earlier HEAD, so identify it as such.
If a run times out or is blocked, retain the evidence and report partial
validation including which modules/theorems/guards were actually checked.
The current full audit covers all registered declarations and fixtures;
there is no claim of a full pass from a targeted one. Do not rerun endlessly
on a failure: identify the specific obligation, create a reproducible small
case, fix/prove it, and rerun. Keep failures in the handoff.

The repository already has a complete audit CI workflow. Do not dispatch it
or publish any changes by default; local validation and a single consolidated
`zip-` evidence bundle are sufficient for this collaboration.

## 6. Handoff and local patch

Before the end of each work interval, write this compact record in the local
task/commit report (evidence logs stay outside the source tree):

```text
Task / subject IDs:
Base commit / final local commit:
Exact claim and proof level:
Definitions, theorem names, module and scope IDs:
Assumptions / counterexamples / unsupported inputs:
What remains L2 versus L3/L4/delivery:
Commands and exit statuses (targeted/full):
Counts: new theorems, audited receipts, guards passed/expected:
Toolchain + Mathlib revision / evidence path / failed or skipped checks:
Manifest/dashboard changes:
Next smallest unresolved task:
```

Check for unintentional edits, commit only the reviewed task files (including
necessary manifest/import/generated changes), and export a mail-formatted
patch. For example:

```bash
git status --short
git diff --check
# After staging only your task's files:
git diff --cached --check
git commit -m "Prove scoped adaptive integration invariants"
git format-patch -1 HEAD --stdout > ../axiomgp-wp-d01.patch
```

The integrator should apply it to a clean, matching local base with
`git am path/to/axiomgp-wp-d01.patch` or cherry-pick a reviewed local commit.
Apply in dependency order. Use a disposable clean worktree for patch replay
where practical; verify final source tree and redo combined validation.
If a conflict occurs, inspect the base/overlap; do not force or discard the
owner's local changes. Keep later unverified work separate. No remote push.
