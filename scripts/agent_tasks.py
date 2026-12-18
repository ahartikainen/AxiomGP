#!/usr/bin/env python3
"""Read-only agent work queue; proof status comes exclusively from manifests."""

import argparse
from collections import Counter
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STATUSES = ("reference_L2", "partial_L2", "planned")


def read_json(path):
    return json.loads((ROOT / path).read_text(encoding="utf-8"))


def load():
    queue = read_json("research/work-packages.json")
    roadmap = read_json("research/roadmap.json")
    verification = read_json("verification/current.json")
    subjects = [item for family in roadmap["families"] for item in family["items"]]
    return queue, subjects, verification


def validate(queue, subjects, verification):
    """Reject missing/duplicated scheduling assignments and invalid references."""
    packages = queue["packages"]
    scopes = verification["algorithms"]
    subject_ids = [s["id"] for s in subjects]
    assignments = [sid for p in packages for sid in p["subjects"]]
    scope_ids = [s["id"] for s in scopes]
    errors = []

    for label, ids in (
        ("package IDs", [p["id"] for p in packages]),
        ("roadmap subject IDs", subject_ids),
        ("subject assignments", assignments),
        ("scope IDs", scope_ids),
    ):
        duplicates = sorted(k for k, count in Counter(ids).items() if count > 1)
        if duplicates:
            errors.append(f"Duplicate {label}: {', '.join(duplicates)}")

    missing = sorted(set(subject_ids) - set(assignments))
    extra = sorted(set(assignments) - set(subject_ids))
    if missing:
        errors.append("Unassigned subjects: " + ", ".join(missing))
    if extra:
        errors.append("Unknown assigned subjects: " + ", ".join(extra))

    for subject in subjects:
        if subject["status"] not in STATUSES:
            errors.append(f"Unknown roadmap status: {subject['id']}")
        unknown = set(subject.get("scopes", [])) - set(scope_ids)
        if unknown:
            errors.append(f"Unknown scopes for {subject['id']}: {sorted(unknown)}")

    if queue.get("schema") != 1:
        errors.append("Unsupported work-package schema")
    for package in packages:
        if (not package["subjects"] or not package["title"]
                or package["priority"] not in (1, 2, 3)
                or package["phase"] not in ("reference", "delivery")
                or not package["reference_targets"] or not package["acceptance"]
                or not package["later"]):
            errors.append(f"Incomplete or invalid package: {package['id']}")
    return errors


def print_package(package, subjects, scopes):
    print(f"{package['id']} | {package['title']} (priority {package['priority']}, "
          f"{package['phase']})")
    print("\nResearch subjects (manifest coverage only):")
    linked = set()
    for sid in package["subjects"]:
        s = subjects[sid]
        ids = s.get("scopes", [])
        linked.update(ids)
        print(f"  {sid} [{s['status']}] {s['subject']}")
        print(f"    Scopes: {', '.join(ids) or 'none'}")
        if s.get("completion_note"):
            print(f"    Boundary: {s['completion_note']}")
    print("\nProposed reference targets (inspect existing code; do not duplicate):")
    for target in package["reference_targets"]:
        print(f"  - {target}")
    print("\nAcceptance cases:")
    for criterion in package["acceptance"]:
        print(f"  - {criterion}")
    print(f"\nLater law/native obligations: {package['later']}")
    print("\nLinked proof scopes (current manifest; not an audit result):")
    for iid in sorted(linked):
        s = scopes[iid]
        print(f"  {iid} [{s['level']}] {s['scope']}")
        print("    Modules: " + ", ".join(
            f"lean/AxiomGP/{module}.lean" for module in s["modules"]))
        print(f"    Assumptions: {s['assumptions']}")
        print(f"    Next: {s['next']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="Validate assignment integrity")
    mode.add_argument("--open", action="store_true", help="List packages with partial/planned subjects")
    mode.add_argument("--task", metavar="ID", help="Show a work package and its current linked scopes")
    args = parser.parse_args()
    queue, subjects, verification = load()
    errors = validate(queue, subjects, verification)
    if errors:
        parser.exit(1, "\n".join(errors) + "\n")
    packages = sorted(queue["packages"], key=lambda p: p["priority"])
    if args.check:
        print(f"Work packages valid: {len(packages)} packages, "
              f"{len(subjects)} subjects, round {verification['round']}.")
        return
    by_subject = {s["id"]: s for s in subjects}
    if args.task:
        package = next((p for p in packages if p["id"] == args.task), None)
        if package is None:
            parser.error(f"unknown work package: {args.task}")
        print_package(package, by_subject, {s["id"]: s for s in verification["algorithms"]})
        return
    print(f"Round {verification['round']} — manifest coverage, not proof audit status.")
    print("P = scheduling priority; complete/partial/planned are reference subject counts.")
    for p in packages:
        counts = Counter(by_subject[s]["status"] for s in p["subjects"])
        if args.open and not (counts["partial_L2"] or counts["planned"]):
            continue
        summary = "/".join(str(counts[status]) for status in STATUSES)
        print(f"P{p['priority']}  {p['id']:7}  {summary:>9}  {p['title']}")


if __name__ == "__main__":
    main()
