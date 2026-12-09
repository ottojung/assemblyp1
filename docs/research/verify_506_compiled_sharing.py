#!/usr/bin/env python3
"""Targeted regression for the clean estimator's generated-C sharing.

Run after a successful lake build, with the repository's pinned Lean
toolchain. This is a structural check of particular code-generation
sites, not a compiler semantics proof or a performance benchmark.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

IR = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".lake/build/ir/AssemblyP1")
PREFIX = "lp_assemblyp1_AssemblyP1_"
DEFINITION = re.compile(r"^(?:LEAN_EXPORT )?[^\n;{}]+?\b(\w+)\([^\n;{}]*\)\s*\{", re.M)
CALL = re.compile(r"\b(\w+)\(")
REF = re.compile(r"\b(lp_assemblyp1_\w+)\b")


def definitions(module: str) -> dict[str, str]:
    source = (IR / f"{module}.c").read_text()
    result = {}
    for match in DEFINITION.finditer(source):
        start = match.end()
        depth = 1
        i = start
        # The relevant generated functions have no string literals
        # containing braces. Brace matching avoids line-count dependence.
        while depth:
            char = source[i]
            depth += (char == "{") - (char == "}")
            i += 1
        result[match[1]] = source[start:i - 1]
    return result


def body(module: str, function: str) -> str:
    defs = definitions(module)
    return defs[PREFIX + module + "_" + function]


def reachable(module: str, function: str) -> str:
    defs = definitions(module)
    pending = [PREFIX + module + "_" + function]
    visited = set()
    parts = []
    while pending:
        name = pending.pop()
        if name in visited or name not in defs:
            continue
        visited.add(name)
        src = defs[name]
        parts.append(src)
        # Includes function pointers captured in lean_alloc_closure.
        pending.extend(REF.findall(src))
    return "\n".join(parts)


def check(module: str, function: str, builds: dict[str, int],
          forbidden: tuple[str, ...] = (),
          setup: str | None = None, direct: dict[str, int] | None = None) -> None:
    all_code = reachable(module, function)
    calls = CALL.findall(all_code)
    for name, expected in builds.items():
        actual = calls.count(name)
        assert actual == expected, (module, function, name, expected, actual)
    if direct is None:
        direct = builds
    setup_calls = CALL.findall(body(module, setup or function))
    for name, expected in direct.items():
        assert setup_calls.count(name) == expected, (module, function, "setup", name)
    for name in forbidden:
        assert name not in all_code, (module, function, name)
    print(f"PASS {module}.{function}")


def p(module: str, function: str) -> str:
    return PREFIX + module + "_" + function


check("CleanMainComposition", "prepared",
      {p("CleanLogArray", "build"): 1},
      (p("CleanCappedScore", "tableLookup"),))
check("CleanGuardedLengthScan", "run",
      {p("CleanLogArray", "build"): 1},
      (p("CleanCappedScore", "tableLookup"),))
check("CleanNearIndex", "indexer",
      {p("CleanSuffixLiveIndex", "labels___redArg"): 2},
      (p("CleanSuffixLiveIndex", "positions"),))
check("CleanNearIndex", "junctionIndices",
      {p("CleanLocalJunctions", "flags"): 2},
      (p("CleanLocalJunctions", "junctionFlags"),))
check("CleanStrongConnectivity", "strongCheck",
      {p("CleanDenseAdjacency", "rows"): 2},
      (p("CleanStrongConnectivity", "dirNeighbors"),))
check("CleanDenseConnectivity", "connected",
      {p("CleanDenseAdjacency", "rows"): 2},
      (p("CleanDenseConnectivity", "neighbors"),))
check("CleanWeightedRealizer", "graph",
      {"lean_array_mk": 1},
      (p("CleanWeightedRealizer", "weightedAt"),), setup="graph___redArg")
# realize includes graph and its own once-materialized word lookup.
check("CleanWeightedRealizer", "realize",
      {"lean_array_mk": 2},
      (p("CleanWeightedRealizer", "weightedAt"),), setup="realize___redArg",
      direct={"lean_array_mk": 1})
check("CleanNearLengthScan", "nearList", {},
      (p("CleanNearEnumerator", "nearCandidates"),))
placement_code = reachable("CleanNearLengthScan", "nearList")
assert p("CleanPlacementScan", "nearCandidatesScan") in placement_code
assert "CleanPlacementScan_agreeScan" in placement_code
assert "CleanNearEnumerator_placePair" not in placement_code
print("All nine targeted sharing/placement code-generation checks passed.")
