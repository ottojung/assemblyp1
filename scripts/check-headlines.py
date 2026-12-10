#!/usr/bin/env python3
"""Guard the public theorem interface against mechanical readability regressions.

This is a source-policy check, not a mathematical or semantic proof audit.
Lean still checks every declaration and the paper's exact links.
"""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "paper"))
from tex_source import ledger_rows, strip_comments

source = (root / "AssemblyP1/Headlines.lean").read_text()
# The headline file uses ordinary non-nested documentation comments.
code = re.sub(r"/-.*?-/", "", source, flags=re.S)
code = re.sub(r"--[^\n]*", "", code)
assert not re.search(r"^\s*(?:abbrev|(?:noncomputable )?def|opaque|axiom|example)\s", code, re.M), \
    "Headlines must contain explicit theorems, not aliases or examples"

# A theorem's proof starts at ':= by' or at ':=' followed by a newline.
# A named local 'let ... := ...' in a statement is allowed.
decls = list(re.finditer(r"^theorem\s+([A-Za-z0-9_']+)\b(.*?)(?:\s*:=\s*by\b|:=\s*\n)",
                         code, re.M | re.S))
names = {m[1] for m in decls}
assert len(names) == len(decls) == len(re.findall(r"^theorem\s+", code, re.M)), \
    "Every headline must have a unique, explicit signature and a proof"
assert {"original_conjecture_false", "known_length_conjecture_false",
        "observed_only_recovery", "primitive_p2_population_theorem",
        "approximate_read_law_consistency"} <= names, "Missing principal result"

opaque_propositions = (
    r"HistoricalBridgingImplies\w*|CompleteHistoricalBridgingImplies\w*|"
    r"PartialHistoricalBridgingImplies\w*|HistoricalRawOverlapImplies\w*|"
    r"PlacementBridgingImplies\w*|HistoricalMolecule\w*Implies\w*|"
    r"PlacementMoleculeImplies\w*|HistoricalImpliesPlacement|PlacementImpliesHistorical|"
    r"HistoricalObservedOnly(?:Unique|Recovery)|PrimitiveP2PopulationUniqueness|"
    r"OneSidedLengthIdentifiability|PlacementCircuitRecovery|FiniteReadSuccessMonotone"
)
for m in decls:
    name, signature = m[1], m[2]
    assert ":" in signature, f"{name}: missing explicit type"
    assert not re.search(r"ReadSample\s+S\s+L\s+(?:n\b|\()", signature), \
        f"{name}: public generated samples must carry their own size"
    assert not re.search(r"\b0\s*<\s*R\.size\b", signature), \
        f"{name}: nonemptiness belongs in ReadSample, not theorem hypotheses"
    assert not re.search(r"\bpopulationLikelihood\b", signature), \
        f"{name}: oriented population likelihood should use Population.likelihood"
    assert not re.search(r"counterexample|witness", name, re.I), f"{name}: certificate export"
    assert not re.search(r"Fin\s+4\b|Fintype\.card\s|(?:\[Fintype|\[DecidableEq)\s+α\b", signature), \
        f"{name}: explicit alphabet implementation or alphabet parameter"
    assert not re.search(r"\b(?:Counterexample\w*|[A-Za-z0-9_]*Witness\w*|DNARefutations)\.", signature), \
        f"{name}: concrete certificate in type"
    assert not re.search(rf"\b(?:{opaque_propositions})\b", signature), \
        f"{name}: whole-proposition alias in type"
    if name.endswith("conjecture_false"):
        assert re.search(r"¬\s*\(?\s*∀", signature), f"{name}: expose negated universal proposition"


# Every public theorem is a reader entry point in the manuscript. The
# declaration-level and PDF-link checks run independently later in CI.
ledger = strip_comments((root / "paper/sections/b-epistemic-ledger.tex").read_text())
linked = set(re.findall(r"\\LeanProof\{Headlines\}\{([^}]+)\}", ledger))
assert names == linked, (
    f"Missing manuscript headline links: {sorted(names - linked)}; "
    f"stale headline links: {sorted(linked - names)}"
)
# Every numbered theorem-like statement has a ledger entry; source theorems
# and conditional results are still labelled honestly rather than declared proved.
statement_begin = re.compile(r"\\begin\{(theorem|proposition|lemma|corollary)\}")
statement_label = re.compile(r"\s*(?:\[[^\]]*\]\s*)?\\label\{([^}]+)\}")
numbered: dict[str, str] = {}
for section in sorted((root / "paper/sections").glob("*.tex")):
    if section.name == "b-epistemic-ledger.tex":
        continue
    source = strip_comments(section.read_text())
    for statement in statement_begin.finditer(source):
        line_number = source.count("\n", 0, statement.start()) + 1
        location = f"{section.name}:{line_number}"
        label = statement_label.match(source, statement.end())
        assert label, f"{location}: numbered {statement[1]} needs a ledger label"
        assert label[1] not in numbered, (
            f"{location}: duplicate statement label {label[1]} first used at {numbered[label[1]]}"
        )
        numbered[label[1]] = location
referenced = {label for statement, _ in ledger_rows(ledger)
              for label in re.findall(r"\\ref\{([^}]+)\}", statement)}
missing = numbered.keys() - referenced
assert not missing, f"Missing statement ledger entries: {sorted(missing)}"
print(f"Manuscript ledger covers all {len(numbered)} numbered results.")
print(f"Headlines interface: {len(names)} explicit theorem statements, no witness exports, all linked in the manuscript.")


# Keep the short reader entry point synchronized with the authoritative
# declarations; Lean independently checks that its proof applications typecheck.
principal = [
    "maximum_likelihood_optimal",
    "maximum_likelihood_optimal_randomized",
    "noisy_maximum_likelihood_optimal",
    "noisy_maximum_likelihood_optimal_randomized",
    "known_length_conjecture_false",
    "primitive_complete_support_conjecture_false",
    "finite_version_true",
    "population_version_true",
    "population_version_true_without_bridging",
    "population_version_unique",
    "population_version_unique_iff_identifiable",
    "decay_rate",
    "decay_rate_iff_identifiable",
    "clean_decay_rate",
    "clean_failure_root",
    "clean_failure_base_lt_one",
    "same_length_nonidentifiability_persists",
    "same_length_population_nonidentifiability",
    "same_length_population_identifiability_without_bridging",
    "historical_full_support_iff_p2",
    "known_length_recovery",
    "spectrum_fibre_graph_count",
    "spectrum_fibre_graph_singleton",
    "shortest_same_law_length",
    "bounded_length_structural_criterion",
    "singleton_gcd_iff_primitive",
    "bounded_length_primitive_criterion",
    "population_version_unique_bounded_length",
    "doubled_length_nonidentifiability",
    "primitive_p2_population_theorem",
    "bounded_length_population_unique_iff_identifiable",
    "bounded_length_decay_iff_identifiable",
    "bounded_length_recovery_iff_identifiable",
    "bounded_length_recovery",
    "historical_bridgeable_likelihood_recovery",
    "finite_version_false",
    "unrestricted_length_recovery",
    "geometric_prior_recovery_iff_identifiable",
    "geometric_prior_structural_criterion",
    "geometric_prior_primitive_criterion",
    "geometric_prior_iff_bounded_at_truth",
    "geometric_prior_recovery",
    "unrestricted_likelihood_supremum",
    "unrestricted_ml_attainment_iff",
    "unrestricted_ml_not_always_attained",
    "noisy_population_version",
    "noisy_population_unique_iff",
    "noisy_decay_rate",
    "noisy_failure_root",
    "noisy_failure_base_lt_one",
    "noisy_error_classification",
    "noisy_nonidentifiability",
]
front = (root / "AssemblyP1/MainResults.lean").read_text()
front_code = re.sub(r"/-.*?-/", "", front, flags=re.S)
front_code = re.sub(r"--[^\n]*", "", front_code)
front_decls = dict((m[1], m[2].strip()) for m in re.finditer(
    r"^theorem\s+([A-Za-z0-9_']+)\b(.*?)(?:\s*:=\s*by\b|:=\s*\n)",
    front_code, re.M | re.S))
assert list(front_decls) == principal, "MainResults principal set or scientific order changed"
assert len(front_decls) == len(re.findall(r"^theorem\s+", front_code, re.M))
for m in decls:
    if m[1] in principal:
        assert front_decls[m[1]] == m[2].strip(), \
            f"MainResults signature has drifted from Headlines: {m[1]}"
print(f"MainResults interface: {len(front_decls)} explicit signatures match authoritative declarations.")
