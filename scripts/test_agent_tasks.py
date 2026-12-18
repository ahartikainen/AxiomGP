"""Work-package validation tests (no Lean installation required)."""

from copy import deepcopy
import unittest

import agent_tasks


class WorkPackageTests(unittest.TestCase):
    def setUp(self):
        self.queue, self.subjects, self.verification = agent_tasks.load()

    def test_exact_coverage(self):
        self.assertEqual(agent_tasks.validate(self.queue, self.subjects, self.verification), [])

    def test_missing_and_duplicate_assignments(self):
        queue = deepcopy(self.queue)
        removed = queue["packages"][0]["subjects"].pop()
        self.assertTrue(any(removed in e and "Unassigned" in e for e in
                            agent_tasks.validate(queue, self.subjects, self.verification)))
        queue["packages"][0]["subjects"].append(queue["packages"][1]["subjects"][0])
        self.assertTrue(any("Duplicate subject assignments" in e for e in
                            agent_tasks.validate(queue, self.subjects, self.verification)))

    def test_unknown_subject_and_scope(self):
        queue = deepcopy(self.queue)
        queue["packages"][0]["subjects"].append("R00-00")
        self.subjects[0]["scopes"].append("UNKNOWN")
        errors = agent_tasks.validate(queue, self.subjects, self.verification)
        self.assertTrue(any("Unknown assigned subjects" in e for e in errors))
        self.assertTrue(any("Unknown scopes" in e for e in errors))


if __name__ == "__main__":
    unittest.main()
