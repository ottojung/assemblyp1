#!/usr/bin/env python3
"""Independent audit verifier for the q65 review (#506 milestone 3, exactly
epsilon = 1/20, E43).

My own code, standard library only, no randomness, no module of the
repository imported and no code shared with `verify_506_guard_q65.py`.
It checks the audit's key claims from the source text:

  * every theorem of the six q65 modules is exactly the corresponding
    original theorem of `RAM40`/`RAM45`/`RAM49`-`RAM52` with the `6 <= u`
    binder removed (or, for the two `lGuard_runs_big`-style sites, with
    `hu6 : 6 <= u` replaced by `hu3 : 3 <= u`), so the statements and the
    cost constants are not merely self-consistent literals;
  * the consumed predecessor links `e43_after_pre_runs_any`,
    `smallCode_runsW_any` and `bndGuard_runsW_any` are the same kind of
    re-thread of their originals;
  * each new proof body replaces the original `6 <= u` link by its
    `_any` version, and no new proof body mentions any declaration that
    still carries a `6 <= u` binder (a global check, not a per-module
    allowlist);
  * no banned token (sorry/admit/axiom/constant/native_decide/
    implemented_by/unsafe/opaque/extern/partial), no `6 <= u` and no
    non-theorem declaration in the new modules; the import lists are
    pinned;
  * the raw `6 <= u` census is 67 occurrences in 24 modules, the six
    remaining occurrences are RAM23 2, Layout 2, SampleSize 2, and the
    only declarations without an `_any` version are the pinned four (the
    RAM23 `vumFits` diagnostic has its non-chain Capstone `_any` and the
    SampleSize second occurrence is a proof-local `have`);
  * `AssemblyP1.lean` registers the six imports and the 16 axioms lines
    exactly once;
  * the E43 gap-map entry is LABEL: OPEN, AUDIT is the merged q64 review,
    NOTE cites the q65 note Section 7, STATUS equals the note STATUS and
    says E43 stays OPEN; the note carries the R-Q65-2..4 repairs and the
    ledger, and the review carries R-Q65-1..4;
  * a small mutation suite is rejected.

Peak memory is a few MB and the runtime is a few seconds.
"""

from __future__ import annotations

import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MODDIR = ROOT / "AssemblyP1"
NOTE_PATH = HERE / "lean-506-guard-q65-506.md"
MAP_PATH = HERE / "m2-gap-map-506.md"
REVIEW_PATH = HERE / "lean-506-guard-q65-review-506.md"

CHECKS = 0
MUTATIONS = 0


class Fail(Exception):
    pass


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise Fail(msg)


# ---------------------------------------------------------------- text tools

def strip_comments(src: str) -> str:
    """Remove Lean block (nested) and line comments; keep everything else."""
    out = []
    i, n = 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if src.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif src.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            out.append(" ")
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def norm(s: str) -> str:
    return " ".join(s.split())


def mentions(code: str, name: str) -> bool:
    return re.search(rf"(?<![A-Za-z0-9_']){re.escape(name)}(?![A-Za-z0-9_'])", code) is not None


DECL_START = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\n]*\]\s*)?"
    r"(?:private\s+|protected\s+|noncomputable\s+|local\s+|scoped\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|example|axiom|constant|opaque"
    r"|section|namespace|end|open|variable)\b")
DECL_HEAD = re.compile(
    r"[ \t]*(?:@\[[^\n]*\]\s*)?"
    r"(?:private\s+|protected\s+|noncomputable\s+|local\s+|scoped\s+)*"
    r"(theorem|lemma)\s+([A-Za-z0-9_']+)")


def decl_table(code: str, strict: bool = False) -> dict:
    """name -> (normalised statement, normalised body) for theorem/lemma."""
    starts = [(m.start(), m.group(1)) for m in DECL_START.finditer(code)]
    out = {}
    for idx, (pos, kind) in enumerate(starts):
        if kind not in ("theorem", "lemma"):
            continue
        m = DECL_HEAD.match(code, pos)
        name = m.group(2)
        if strict and name in out:
            raise Fail(f"duplicate declaration {name}")
        i, depth = m.end(), 0
        while i < len(code):
            c = code[i]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
            elif depth == 0 and code.startswith(":=", i):
                break
            i += 1
        else:
            raise Fail(f"unterminated declaration {name}")
        end = starts[idx + 1][0] if idx + 1 < len(starts) else len(code)
        out[name] = (norm(code[pos:i]), norm(code[i:end]))
    return out


def non_theorem_decls(code: str) -> list:
    bad = []
    for m in DECL_START.finditer(code):
        if m.group(1) in ("theorem", "lemma", "section", "namespace", "end", "open", "variable"):
            continue
        rest = code[m.end():].lstrip()
        bad.append(rest.split(None, 1)[0] if rest else "<unnamed>")
    return bad


SIX = re.compile(r"6\s*(?:≤|<=)\s*u")
THREE = re.compile(r"3\s*(?:≤|<=)\s*u")


# ------------------------------------------------------------- pinned data

NEW_MODULES = [
    "Noisy5BLGuardVUMChain40", "Noisy5BLGuardVUMChain45",
    "Noisy5BLGuardVUMChain49", "Noisy5BLGuardVUMChain50",
    "Noisy5BLGuardVUMChain51", "Noisy5BLGuardVUMChain52",
]

IMPORTS = {
    "Noisy5BLGuardVUMChain40": ["import AssemblyP1.Noisy5BLGuardRAM40",
                               "import AssemblyP1.Noisy5BLGuardVUMChain35"],
    "Noisy5BLGuardVUMChain45": ["import AssemblyP1.Noisy5BLGuardRAM45",
                               "import AssemblyP1.Noisy5BLGuardVUMChain35"],
    "Noisy5BLGuardVUMChain49": ["import AssemblyP1.Noisy5BLGuardRAM49",
                               "import AssemblyP1.Noisy5BLGuardVUMChain45"],
    "Noisy5BLGuardVUMChain50": ["import AssemblyP1.Noisy5BLGuardRAM50",
                               "import AssemblyP1.Noisy5BLGuardVUMChain35"],
    "Noisy5BLGuardVUMChain51": ["import AssemblyP1.Noisy5BLGuardRAM51",
                               "import AssemblyP1.Noisy5BLGuardVUMChain50"],
    "Noisy5BLGuardVUMChain52": ["import AssemblyP1.Noisy5BLGuardRAM52",
                               "import AssemblyP1.Noisy5BLGuardVUMChain33",
                               "import AssemblyP1.Noisy5BLGuardVUMChain34",
                               "import AssemblyP1.Noisy5BLGuardVUMChain51"],
}

# (new module, new theorem, original module, original theorem)
PAIRS = [
    ("Noisy5BLGuardVUMChain40", "e43_letter_total_runsW_any", "Noisy5BLGuardRAM40", "e43_letter_total_runsW"),
    ("Noisy5BLGuardVUMChain40", "e43_letter_total_boundW_any", "Noisy5BLGuardRAM40", "e43_letter_total_boundW"),
    ("Noisy5BLGuardVUMChain45", "e43_global_runsW_any", "Noisy5BLGuardRAM45", "e43_global_runsW"),
    ("Noisy5BLGuardVUMChain49", "e43_global_runsW_small_any", "Noisy5BLGuardRAM49", "e43_global_runsW_small"),
    ("Noisy5BLGuardVUMChain50", "e43_global_runsW1_any", "Noisy5BLGuardRAM50", "e43_global_runsW1"),
    ("Noisy5BLGuardVUMChain50", "e43_global_runsW_small1_any", "Noisy5BLGuardRAM50", "e43_global_runsW_small1"),
    ("Noisy5BLGuardVUMChain51", "e43_global_runsW_cond_any", "Noisy5BLGuardRAM51", "e43_global_runsW_cond"),
    ("Noisy5BLGuardVUMChain51", "e43_global_runsW_of_fit_any", "Noisy5BLGuardRAM51", "e43_global_runsW_of_fit"),
    ("Noisy5BLGuardVUMChain51", "e43_global_runsW_small97_any", "Noisy5BLGuardRAM51", "e43_global_runsW_small97"),
    ("Noisy5BLGuardVUMChain51", "e43_global_runsW_gate135_any", "Noisy5BLGuardRAM51", "e43_global_runsW_gate135"),
    ("Noisy5BLGuardVUMChain52", "lGuard_runs_big_any", "Noisy5BLGuardRAM52", "lGuard_runs_big"),
    ("Noisy5BLGuardVUMChain52", "bigCode_runsW52_any", "Noisy5BLGuardRAM52", "bigCode_runsW52"),
    ("Noisy5BLGuardVUMChain52", "e43_runsW52_any", "Noisy5BLGuardRAM52", "e43_runsW52"),
    ("Noisy5BLGuardVUMChain52", "e43_global_runsW52_any", "Noisy5BLGuardRAM52", "e43_global_runsW52"),
    ("Noisy5BLGuardVUMChain52", "e43_global_runsW52_of_setup_any", "Noisy5BLGuardRAM52", "e43_global_runsW52_of_setup"),
    ("Noisy5BLGuardVUMChain52", "e43_global_runsW_all_any", "Noisy5BLGuardRAM52", "e43_global_runsW_all"),
]

LINK_PAIRS = [
    ("Noisy5BLGuardVUMChain35", "e43_after_pre_runs_any", "Noisy5BLGuardRAM35", "e43_after_pre_runs"),
    ("Noisy5BLGuardVUMChain34", "smallCode_runsW_any", "Noisy5BLGuardRAM34", "smallCode_runsW"),
    ("Noisy5BLGuardVUMChain33", "bndGuard_runsW_any", "Noisy5BLGuardRAM33", "bndGuard_runsW"),
]

BANNED = ["sorry", "admit", "axiom", "constant", "native_decide", "implemented_by",
          "unsafe", "opaque", "extern", "partial"]

# declarations that still carry `6 <= u` and have no `_any` version anywhere
UNCOVERED = {
    "Noisy5BLGuardRAM23": {"gateSmall_facts_at_u34"},
    "Noisy5BLGuardLayout": {"e43_global_runsW_all_layout", "e43_global_runsW_all_from_sample"},
    "Noisy5BLGuardSampleSize": {"e43_guardSample"},
}

CENSUS = {
    "Noisy5BLGuardRAM11": 1, "Noisy5BLGuardRAM18": 4, "Noisy5BLGuardRAM19": 2,
    "Noisy5BLGuardRAM21": 2, "Noisy5BLGuardRAM22": 2, "Noisy5BLGuardRAM23": 2,
    "Noisy5BLGuardRAM24": 2, "Noisy5BLGuardRAM25": 2, "Noisy5BLGuardRAM26": 1,
    "Noisy5BLGuardRAM29": 6, "Noisy5BLGuardRAM31": 1, "Noisy5BLGuardRAM33": 7,
    "Noisy5BLGuardRAM34": 10, "Noisy5BLGuardRAM35": 1, "Noisy5BLGuardRAM37": 3,
    "Noisy5BLGuardRAM40": 2, "Noisy5BLGuardRAM45": 1, "Noisy5BLGuardRAM49": 1,
    "Noisy5BLGuardRAM50": 2, "Noisy5BLGuardRAM51": 4, "Noisy5BLGuardRAM52": 6,
    "Noisy5BLGuardCost": 1, "Noisy5BLGuardLayout": 2, "Noisy5BLGuardSampleSize": 2,
}

REG_LINES = [f"import AssemblyP1.{m}" for m in NEW_MODULES] + [
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain40.e43_letter_total_runsW_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain40.e43_letter_total_boundW_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain45.e43_global_runsW_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain49.e43_global_runsW_small_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain50.e43_global_runsW1_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain50.e43_global_runsW_small1_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain51.e43_global_runsW_cond_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain51.e43_global_runsW_of_fit_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain51.e43_global_runsW_small97_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain51.e43_global_runsW_gate135_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain52.lGuard_runs_big_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain52.bigCode_runsW52_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain52.e43_runsW52_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain52.e43_global_runsW52_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain52.e43_global_runsW52_of_setup_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain52.e43_global_runsW_all_any",
]

NOTE_HEADINGS = [
    "## 0. Result",
    "## 1. Re-threading `3 <= u`: `RAM40`",
    "## 2. Re-threading `3 <= u`: `RAM45`",
    "## 3. Re-threading `3 <= u`: `RAM49`",
    "## 4. Re-threading `3 <= u`: `RAM50`",
    "## 5. Re-threading `3 <= u`: `RAM51`",
    "## 6. Re-threading `3 <= u`: `RAM52`",
    "## 7. E43",
    "## 8. Environment and checks",
    "## Ledger",
]

NOTE_STRINGS = [
    "E43 stays OPEN", "67 occurrences in 24 guard modules", "6 in 3",
    "width diagnostics at `u + 34`", "800008 * (n * L + 1)",
    "800271 * (n * L + 1)", "803542 * (n * L + 1)", "803843 * (n * L + 1)",
    "400000 * (n * L + 1)", "800000 * (n * L + 1)",
    "not re-threaded to `3 <= u`", "R-Q65-2", "R-Q65-3", "R-Q65-4",
    "verify_506_guard_q65_review.py",
]

LEDGER_FIELDS = ["- **Question.**", "- **Result.**", "- **Epistemic class.**",
                 "- **Assumptions.**", "- **Evidence.**", "- **Failed approaches.**",
                 "- **Recommended next packet.**", "- **Branch and commit.**"]


# ------------------------------------------------------------------- checks

def load(path: Path) -> str:
    check(path.exists(), f"missing file: {path}")
    return path.read_text()


def rethread_candidates(stmt: str, orig_name: str, new_name: str) -> list:
    s = stmt.replace(f"theorem {orig_name}", f"theorem {new_name}", 1)
    cands = []
    for var in ("hu6", "hu"):
        binder = f"({var} : 6 ≤ u)"
        if binder in s:
            cands.append(s.replace(binder + " ", "").replace(binder, ""))
            if "(hu3 : 3 ≤ u)" not in s:
                cands.append(s.replace(binder, "(hu3 : 3 ≤ u)"))
            cands.append(s.replace(binder, f"({var} : 3 ≤ u)"))
    return cands


def all_tables() -> dict:
    tables = {}
    for p in sorted(MODDIR.glob("*.lean")):
        raw = p.read_text()
        if "6 ≤ u" not in raw and "_any" not in raw:
            continue
        tables[p.stem] = decl_table(strip_comments(raw))
    return tables


def module_checks(mods: dict) -> None:
    tables = {m: decl_table(mods[m], strict=True) for m in mods}
    for m in NEW_MODULES:
        code = mods[m]
        check(non_theorem_decls(code) == [], f"non-theorem declaration in {m}: {non_theorem_decls(code)}")
        for bad in BANNED:
            check(re.search(rf"\b{re.escape(bad)}\b", code) is None, f"banned token {bad!r} in {m}")
        check(SIX.search(code) is None, f"{m} still contains 6 <= u")
        got_imports = [l.strip() for l in code.splitlines() if l.strip().startswith("import ")]
        check(got_imports == IMPORTS[m], f"{m} import list mismatch: {got_imports}")
        for name, (stmt, _) in tables[m].items():
            check(THREE.search(stmt) is not None, f"{m}.{name} has no 3 <= u binder")

    for new_mod, new_name, orig_mod, orig_name in PAIRS + LINK_PAIRS:
        orig = decl_table(load(MODDIR / f"{orig_mod}.lean"))
        check(orig_name in orig, f"missing original {orig_mod}.{orig_name}")
        check(new_name in tables.get(new_mod, decl_table(load(MODDIR / f"{new_mod}.lean"))),
              f"missing new theorem {new_mod}.{new_name}")
        new_stmt = tables.get(new_mod, decl_table(load(MODDIR / f"{new_mod}.lean")))[new_name][0]
        check(new_stmt in rethread_candidates(orig[orig_name][0], orig_name, new_name),
              f"{new_mod}.{new_name} is not the original {orig_mod}.{orig_name} minus 6 <= u")


def link_checks(mods: dict) -> None:
    tables = all_tables()
    for m in NEW_MODULES:
        tables[m] = decl_table(mods[m], strict=True)
    six_names = set()
    for m, table in tables.items():
        for name, (stmt, _) in table.items():
            if SIX.search(stmt):
                six_names.add(name)
    check(len(six_names) > 50, "too few 6 <= u declarations found")
    for m in NEW_MODULES:
        for name, (_, body) in tables[m].items():
            for s in six_names:
                check(not mentions(body, s), f"{m}.{name} proof mentions 6 <= u declaration {s}")
    for new_mod, new_name, orig_mod, orig_name in PAIRS + LINK_PAIRS:
        orig_body = tables[orig_mod][orig_name][1]
        new_body = tables[new_mod][new_name][1]
        used = [s for s in six_names if mentions(orig_body, s)]
        for s in used:
            check(mentions(new_body, s + "_any"), f"{new_mod}.{new_name} does not call {s}_any")
            check(not mentions(new_body, s), f"{new_mod}.{new_name} still calls {s}")


def census_checks() -> None:
    got = {}
    for p in sorted(MODDIR.glob("*.lean")):
        c = p.read_text().count("6 ≤ u")
        if c:
            got[p.stem] = c
    check(got == CENSUS, f"6 <= u census mismatch: {got}")
    check(sum(CENSUS.values()) == 67, "census total is not 67")
    check(got.get("Noisy5BLGuardRAM23") == 2 and got.get("Noisy5BLGuardLayout") == 2
          and got.get("Noisy5BLGuardSampleSize") == 2, "remaining 6 in 3 sites changed")
    tables = all_tables()
    covered = set()
    for table in tables.values():
        for name in table:
            if name.endswith("_any"):
                covered.add(name[:-4])
    uncovered = {}
    for m, table in tables.items():
        for name, (stmt, _) in table.items():
            if SIX.search(stmt) and name not in covered:
                uncovered.setdefault(m, set()).add(name)
    check(uncovered == UNCOVERED, f"uncovered 6 <= u declarations changed: {uncovered}")
    check("vumFits_at_u34_of_gateSmall_any" in tables.get("Noisy5BLGuardCapstone", {}),
          "the non-chain Capstone vumFits diagnostic is missing")


def assembly_checks(asm: str) -> None:
    lines = asm.splitlines()
    for line in REG_LINES:
        check(lines.count(line) == 1, f"AssemblyP1.lean has {lines.count(line)} copies of: {line}")


def extract_e43(map_text: str) -> dict:
    m = re.search(r"(?ms)^ENTRY E43\n(.*?)(?:\nENTRY |\Z)", map_text)
    check(m is not None, "E43 entry not found")
    fields = {}
    for key in ["NODE", "LABEL", "NOTE", "AUDIT", "AUDIT-STATUS", "STATUS"]:
        matches = re.findall(rf"(?m)^{key}:\s*(.*)$", m.group(1))
        check(len(matches) == 1, f"E43 has {len(matches)} {key} lines (expected 1)")
        fields[key] = matches[0].strip()
    return fields


def map_checks(map_text: str, note_text: str) -> None:
    e43 = extract_e43(map_text)
    check(e43["LABEL"] == "OPEN", f"E43 label is not OPEN: {e43['LABEL']}")
    check("lean-506-guard-q64-review-506.md" in e43["AUDIT"], "E43 AUDIT is not the merged q64 review")
    check("PASS with repairs R-Q64-1..4, E43 stays OPEN" in e43["AUDIT-STATUS"],
          "E43 AUDIT-STATUS is not the q64 review's")
    check("lean-506-guard-q65-506.md" in e43["NOTE"] and "§7" in e43["NOTE"],
          "E43 NOTE does not cite the q65 note Section 7")
    m = re.search(r"(?m)^STATUS:\s*(<<.*?>>)\s*$", note_text)
    check(m is not None, "note has no STATUS line")
    check(e43["STATUS"] == m.group(1), "E43 STATUS differs from the note STATUS")
    check("E43 stays OPEN" in e43["STATUS"], "E43 STATUS does not say stays OPEN")
    check("6 in 3" in e43["STATUS"], "E43 STATUS lost the remaining-site count")
    check("not re-threaded to 3 <= u" in e43["STATUS"], "E43 STATUS keeps the overstrong counterpart wording")
    for bad in ("GUARD) proved", "Theorem SG", "Theorem SP", "milestone 3 complete"):
        check(bad not in e43["STATUS"], f"E43 STATUS claims {bad}")


def note_checks(note: str) -> None:
    check("E43 stays OPEN" in note, "note does not say E43 stays OPEN")
    for h in NOTE_HEADINGS:
        check(re.search(rf"(?m)^{re.escape(h)}$", note) is not None, f"note missing heading {h}")
    for s in NOTE_STRINGS:
        check(s in note, f"note missing string {s!r}")
    for f in LEDGER_FIELDS:
        check(f in note, f"note missing ledger field {f}")
    check("1/20" in note, "note does not fix epsilon = 1/20")
    check(re.search(r"(?:epsilon|eps)\s*=\s*1/8", note) is None, "note considers another noise rate")


def review_checks(review: str) -> None:
    for r in ("R-Q65-1", "R-Q65-2", "R-Q65-3", "R-Q65-4"):
        check(r in review, f"review does not record {r}")
    check(re.search(r"(?m)^Overall for merge into `optimal-noisy`: \*\*", review) is not None,
          "review has no Overall line")
    for item in ("1", "2", "3", "4", "5"):
        check(re.search(rf"(?m)^\| {item} \|", review) is not None, f"review has no verdict row {item}")


def artifact_checks(mods: dict, asm: str, note: str, map_text: str, review: str) -> None:
    module_checks(mods)
    link_checks(mods)
    census_checks()
    assembly_checks(asm)
    note_checks(note)
    map_checks(map_text, note)
    review_checks(review)


def run_checks() -> None:
    mods = {m: strip_comments(load(MODDIR / f"{m}.lean")) for m in NEW_MODULES}
    artifact_checks(mods, load(ROOT / "AssemblyP1.lean"), load(NOTE_PATH),
                    load(MAP_PATH), load(REVIEW_PATH))


def mutation(name: str, mutate) -> None:
    global MUTATIONS
    MUTATIONS += 1
    mods = {m: strip_comments(load(MODDIR / f"{m}.lean")) for m in NEW_MODULES}
    asm = load(ROOT / "AssemblyP1.lean")
    note = load(NOTE_PATH)
    map_text = load(MAP_PATH)
    review = load(REVIEW_PATH)
    mods, asm, note, map_text, review = mutate(mods, asm, note, map_text, review)
    try:
        artifact_checks(mods, asm, note, map_text, review)
    except Fail:
        return
    raise Fail(f"mutation survived: {name}")


def main_mutations() -> None:
    m40 = "Noisy5BLGuardVUMChain40"
    m52 = "Noisy5BLGuardVUMChain52"

    def sub_after(text: str, marker: str, old: str, new: str) -> str:
        i = text.index(marker)
        return text[:i] + text[i:].replace(old, new, 1)

    def mut_e43(field: str, new: str):
        def f(mods, asm, note, map_text, review):
            entry = re.search(r"(?ms)^ENTRY E43\n(.*?)(?:\nENTRY |\Z)", map_text)
            block = entry.group(0)
            new_block, cnt = re.subn(rf"(?m)^{field}: .*$", f"{field}: {new}", block, count=1)
            check(cnt == 1, "mutation anchor missing")
            return mods, asm, note, map_text[:entry.start()] + new_block + map_text[entry.end():], review
        return f

    mutation("40 cost 800008 -> 800007",
             lambda mo, a, n, mp, r: ({**mo, m40: mo[m40].replace("K ≤ 800008 * (n * L + 1)", "K ≤ 800007 * (n * L + 1)", 1)}, a, n, mp, r))
    mutation("52 half re-thread (hu3 -> hu6)",
             lambda mo, a, n, mp, r: ({**mo, m52: mo[m52].replace("(hu3 : 3 ≤ u)", "(hu6 : 6 ≤ u)", 1)}, a, n, mp, r))
    mutation("40 calls the 6 <= u original",
             lambda mo, a, n, mp, r: ({**mo, m40: sub_after(mo[m40], "theorem e43_letter_total_runsW_any", "e43_after_pre_runs_any", "e43_after_pre_runs")}, a, n, mp, r))
    mutation("52 drops an _any chain link",
             lambda mo, a, n, mp, r: ({**mo, m52: sub_after(mo[m52], "theorem e43_runsW52_any", "smallCode_runsW_any", "smallCode_runsW_any_missing")}, a, n, mp, r))
    mutation("E43 label PROVED",
             lambda mo, a, n, mp, r: (mo, a, n, mut_e43("LABEL", "PROVED-AUDITED")(mo, a, n, mp, r)[3], r))
    mutation("missing registration",
             lambda mo, a, n, mp, r: (mo, a.replace(REG_LINES[-1] + "\n", ""), n, mp, r))
    mutation("note loses OPEN",
             lambda mo, a, n, mp, r: (mo, a, n.replace("E43 stays OPEN", "E43 closed"), mp, r))


def main() -> None:
    run_checks()
    accepted = CHECKS
    main_mutations()
    print(f"OK: {accepted} checks, {MUTATIONS} mutations rejected")


if __name__ == "__main__":
    try:
        main()
    except Fail as e:
        print(f"FAIL: {e}")
        raise SystemExit(1)
