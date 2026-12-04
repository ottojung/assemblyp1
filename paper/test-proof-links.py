#!/usr/bin/env python3
"""Regression tests for the narrowly scoped Lean declaration locator."""
import importlib.util
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location("generator", Path(__file__).with_name("generate-proof-links.py"))
generator = importlib.util.module_from_spec(spec)
spec.loader.exec_module(generator)


class DeclarationTests(unittest.TestCase):
    def test_scopes_and_comments(self):
        source = """namespace AssemblyP1.Example
/- theorem fake : False := by
   /- nested comment -/
-/
section Variables
theorem real : True := by trivial
end Variables
namespace First
theorem witness : True := by trivial
end First
namespace Second
theorem witness : True := by trivial
end Second
-- theorem fake2 : True := by trivial
def quoted := "theorem fake3"
end AssemblyP1.Example
"""
        self.assertEqual(generator.resolve(source, "real"), ("AssemblyP1.Example.real", 6))
        self.assertEqual(generator.resolve(source, "First.witness"), ("AssemblyP1.Example.First.witness", 9))
        self.assertEqual(generator.resolve(source, "Second.witness"), ("AssemblyP1.Example.Second.witness", 12))
        for name in ("witness", "fake", "fake2", "fake3", "missing"):
            with self.assertRaises(ValueError):
                generator.resolve(source, name)

    def test_root_and_dotted_declarations(self):
        source = """namespace AssemblyP1.Example
theorem Object.member : True := by trivial
theorem _root_.Other.name : True := by trivial
private theorem hidden : True := by trivial
end AssemblyP1.Example
"""
        self.assertEqual(generator.resolve(source, "Object.member"), ("AssemblyP1.Example.Object.member", 2))
        self.assertEqual(generator.resolve(source, "Other.name"), ("Other.name", 3))
        with self.assertRaises(ValueError):
            generator.resolve(source, "hidden")


class StatusTests(unittest.TestCase):
    def row(self, key, kind, links=""):
        return ("\\addlinespace\nA claim.\n& \\LedgerStatus{" + key + "}{" + kind + "}"
                + links + "\\\\\n")

    def test_authoritative_status(self):
        linked = r"\LeanProof{Module}{theorem_name}"
        text = self.row("one", "kernel", linked) + self.row("two", "open")
        self.assertEqual(generator.claim_statuses(text),
                         {"one": "Kernel-checked", "two": "Open question"})
        for invalid in (self.row("one", "kernel"),
                        self.row("one", "paper", linked),
                        self.row("one", "unknown"),
                        text + self.row("one", "open")):
            with self.assertRaises(ValueError):
                generator.claim_statuses(invalid)


if __name__ == "__main__":
    unittest.main()
