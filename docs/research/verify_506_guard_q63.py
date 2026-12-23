#!/usr/bin/env python3
"""Finite structural and statement-level checks for q63 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, no randomness.

It parses declarations (comments stripped, whitespace normalised) and compares
each declaration exactly:
  * every theorem of Noisy5BLGuardVUMChain25/26 is pinned by exact normalised
    statement, with completeness and duplicate-name checks;
  * the modules define nothing (no def/instance/structure/...) and import
    their pinned sources (presence only; the independent review verifier
    pins the import list exactly);
  * no sorry/admit/axiom/constant/native_decide/unsafe/partial/extern/
    implemented_by/opaque, no private/protected/local/scoped/attributed or
    indented declarations;
  * no `6 <= u` anywhere in the code of the two new modules;
  * costs are pinned exactly (7000, 400000, 800000 times `n * L + 1`) and the
    chain-link dependencies (tail_runs_any, sBranch_runsW_any,
    lGuard_runsW_any, uWordFits_of_gate, uStatFits_of_gate) are present;
  * E43 gap-map entry has exactly one AUDIT/AUDIT-STATUS/NOTE/STATUS line;
    AUDIT/AUDIT-STATUS is the q63 review's, NOTE cites this note Section 3,
    STATUS is the one in the note, and label is still OPEN;
  * note says E43 stays OPEN, records costs and the remaining 6 <= u site
    list (56 binder sites in 17 modules), and has a complete Ledger;
  * AssemblyP1.lean carries the two imports and the three `#print axioms`
    registration lines;
  * a statement-level mutation suite is rejected (each mutation is re-run
    through the same pin set).

The printed check count covers accepted verification only.
It checks no proof term; those are checked by the build.
"""

from __future__ import annotations

import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q63-506.md"

CHECKS = 0
MUTATIONS = 0


class Fail(Exception):
    pass


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise Fail(msg)


def strip_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    while i < n:
        if src.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth:
                if src.startswith("/-", i):
                    depth += 1
                    i += 2
                elif src.startswith("-/", i):
                    depth -= 1
                    i += 2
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


NAME_END = r"(?![A-Za-z0-9_'])"
DECL_KEYWORDS = (
    r"theorem|lemma|def|instance|structure|class|inductive|abbrev|example"
    r"|axiom|constant|opaque"
)
DECL_MODIFIERS = r"(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
INDENTED_DECL = re.compile(
    rf"(?m)^[ \t]+(?:@\[[^\n]*\]\s*)?{DECL_MODIFIERS}(?:{DECL_KEYWORDS})\b")
MODIFIED_DECL = re.compile(
    rf"(?m)^(?:@\[[^\n]*\]\s*)?(?:private|protected|noncomputable|local|scoped)\s+"
    rf"(?:theorem|lemma|def)\b")


def declarations(code: str):
    result = []
    for m in re.finditer(
            r"^[ \t]*(?:@\[[^\n]*\]\s*)?" + DECL_MODIFIERS
            + r"(theorem|lemma)\s+([A-Za-z0-9_']+)" + NAME_END, code, re.M):
        name = m.group(2)
        i = m.end()
        depth = 0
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
        result.append((name, norm(code[m.start():i])))
    return result


def definitions(code: str):
    # reject any other declaration-like keyword at line start (after attrs/mods),
    # including unnamed instances/examples.
    bad = []
    for m in re.finditer(
            r"^[ \t]*(?:@\[[^\n]*\]\s*)?" + DECL_MODIFIERS
            + r"(def|instance|structure|class|inductive|abbrev|example|axiom|constant|opaque)\b",
            code, re.M):
        rest = code[m.end():].lstrip()
        name = rest.split(None, 1)[0] if rest else "<unnamed>"
        bad.append(name)
    return bad


def load(path: Path) -> str:
    check(path.exists(), f"missing file: {path}")
    return path.read_text()


def expect_exact(decls, expected):
    got_names = [n for n, _ in decls]
    exp_names = [n for n, _ in expected]
    check(got_names == exp_names, f"declaration name list mismatch: got {got_names}, expected {exp_names}")
    for (gn, gs), (en, es) in zip(decls, expected):
        check(gn == en, f"name mismatch {gn} != {en}")
        check(gs == norm(es), f"statement mismatch for {en}:\nGOT: {gs}\nEXP: {norm(es)}")


# ---- pinned statements ----

M25 = [
    ("bndGuard_runsHigh_any", """theorem bndGuard_runsHigh_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u) (hgate : gate L u n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20High st L n u B2 rb gb cb gBase qbase bndBase g rr) :
    ∃ t K, Runs bndGuardCode st t K ∧ K ≤ 7000 * (n * L + 1) ∧
      regVal t outOK = (if allOK L n u hn hL0 g rr then 1 else 0)"""),
    ("lGuard_runsWHigh_any", """theorem lGuard_runsWHigh_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u)
    (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20High st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs lGuardCode st t K ∧ K ≤ 400000 * (n * L + 1) ∧
      regVal t outOK = (if L ≤ 17 then
          (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)
        else (if allOK L n u hn hL0 g rr then 1 else 0))"""),
]

M26 = [
    ("bigCode_runs_any", """theorem bigCode_runs_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u)
    (hgate : gate L u n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) (h18 : 18 ≤ L) :
    ∃ t K, Runs bigCode st t K ∧ K ≤ 800000 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)"""),
]

MODULES = [
    (ROOT / "AssemblyP1/Noisy5BLGuardVUMChain25.lean", M25, [
        "import AssemblyP1.Noisy5BLGuardRAM25",
        "import AssemblyP1.Noisy5BLGuardVUMChain21",
        "import AssemblyP1.Noisy5BLGuardVUMChain24",
    ]),
    (ROOT / "AssemblyP1/Noisy5BLGuardVUMChain26.lean", M26, [
        "import AssemblyP1.Noisy5BLGuardRAM26",
        "import AssemblyP1.Noisy5BLGuardVUMChain24",
    ]),
]

REG_LINES = [
    "import AssemblyP1.Noisy5BLGuardVUMChain25",
    "import AssemblyP1.Noisy5BLGuardVUMChain26",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain25.bndGuard_runsHigh_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain25.lGuard_runsWHigh_any",
    "#print axioms AssemblyP1.Noisy5BLGuardVUMChain26.bigCode_runs_any",
]

NOTE_HEADINGS = [
    "## 0. Result",
    "## 1. Re-threading `3 <= u`: `RAM25`",
    "## 2. Re-threading `3 <= u`: `RAM26`",
    "## 3. E43",
    "## 4. Environment and checks",
    "## Ledger",
]

NOTE_STRINGS = [
    "bndGuard_runsHigh_any", "lGuard_runsWHigh_any", "bigCode_runs_any",
    "7000 * (n * L + 1)", "400000 * (n * L + 1)", "800000 * (n * L + 1)",
    "Noisy5BLGuardVUMChain25.lean", "Noisy5BLGuardVUMChain26.lean",
    "tail_runs_any", "sBranch_runsW_any", "lGuard_runsW_any",
    "uWordFits_of_gate", "uStatFits_of_gate",
    "56 binder sites in 17 modules",
    "RAM18, RAM22, RAM24, RAM29, RAM31, RAM33, RAM34, RAM35, RAM37, RAM40, RAM45, RAM49, RAM50, RAM51, RAM52, Layout, SampleSize",
    "RAM23's two are width diagnostics at u + 34",
    "Build completed successfully (10115 jobs)",
    "(9446 jobs)",
    "gap-map checks passed",
    "research documentation integrity checks passed",
    "verify_506_guard_q63.py",
]

LEDGER_FIELDS = [
    "- **Question.**", "- **Result.**", "- **Epistemic class.**", "- **Assumptions.**",
    "- **Evidence.**", "- **Failed approaches.**", "- **Recommended next packet.**",
    "- **Branch and commit.**",
]

BANNED = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe", "partial", "extern", "implemented_by"]


# ---- artifact-level checks (shared by the accepted run and every mutation) ----

def module_checks(mod_texts: dict) -> None:
    for path, expected, imports in MODULES:
        src = mod_texts.get(path, "")
        code = strip_comments(src)
        decls = declarations(code)
        names = [n for n, _ in decls]
        check(len(names) == len(set(names)), f"duplicate declaration names in {path}")
        check(definitions(code) == [], f"unexpected non-theorem declarations in {path}: {definitions(code)}")
        for bad in BANNED:
            check(re.search(rf"\b{re.escape(bad)}\b", code) is None, f"banned token {bad!r} in {path}")
        check(INDENTED_DECL.search(code) is None, f"indented declaration in {path}")
        check(MODIFIED_DECL.search(code) is None, f"modified declaration in {path}")
        expect_exact(decls, expected)
        for imp in imports:
            check(imp in code, f"{path.name} missing import {imp}")
        # must not mention 6 <= u in code (comments are stripped)
        check("6 ≤ u" not in code and "6 <= u" not in code, f"{path.name} still contains 6 <= u in code")
        # must use 3 <= u
        check("3 ≤ u" in code or "3 <= u" in code, f"{path.name} missing 3 <= u")
        if path.name.endswith("VUMChain25.lean"):
            check("7000 * (n * L + 1)" in code, f"{path.name} missing 7000 cost")
            check("400000 * (n * L + 1)" in code, f"{path.name} missing 400000 cost")
            check("tail_runs_any" in code, f"{path.name} missing tail_runs_any call")
            check("sBranch_runsW_any" in code, f"{path.name} missing sBranch_runsW_any call")
            check("bndGuard_runsHigh_any" in code, f"{path.name} missing bndGuard_runsHigh_any call")
        if path.name.endswith("VUMChain26.lean"):
            check("800000 * (n * L + 1)" in code, f"{path.name} missing 800000 cost")
            check("lGuard_runsW_any" in code, f"{path.name} missing lGuard_runsW_any call")
            check("uWordFits_of_gate" in code, f"{path.name} missing uWordFits_of_gate")
            check("uStatFits_of_gate" in code, f"{path.name} missing uStatFits_of_gate")


def assembly_checks(asm_text: str) -> None:
    for line in REG_LINES:
        check(line in asm_text, f"AssemblyP1.lean missing registration line: {line}")


def note_checks(note_text: str) -> None:
    check("E43 stays OPEN" in note_text, "note must say E43 stays OPEN")
    for heading in NOTE_HEADINGS:
        check(re.search(rf"(?m)^{re.escape(heading)}$", note_text) is not None,
              f"note missing heading: {heading}")
    for s in NOTE_STRINGS:
        check(s in note_text, f"note missing required string: {s}")
    for field in LEDGER_FIELDS:
        check(field in note_text, f"note missing ledger field: {field}")


def extract_e43(map_text: str) -> dict:
    # find ENTRY E43 block
    m = re.search(r"(?ms)^ENTRY E43\n(.*?)(?:\nENTRY |\Z)", map_text)
    check(m is not None, "E43 entry not found")
    block = m.group(1)
    fields = {}
    for key in ["NODE", "LABEL", "NOTE", "AUDIT", "AUDIT-STATUS", "STATUS"]:
        pat = re.compile(rf"(?m)^{key}:\s*(.*)$")
        matches = pat.findall(block)
        check(len(matches) == 1, f"E43 has {len(matches)} {key} lines (expected 1)")
        fields[key] = matches[0].strip()
    return fields


def map_checks(map_text: str, note_text: str) -> None:
    e43 = extract_e43(map_text)
    check(e43["LABEL"] == "OPEN", f"E43 label is not OPEN: {e43['LABEL']}")
    check("lean-506-guard-q63-review-506.md" in e43["AUDIT"], "E43 AUDIT should cite q63 review")
    check("PASS with repairs R-Q63-1..3, E43 stays OPEN" in e43["AUDIT-STATUS"], "E43 AUDIT-STATUS mismatch")
    check("lean-506-guard-q63-506.md" in e43["NOTE"], "E43 NOTE should cite q63 note")
    check("§3. E43" in e43["NOTE"] or "§3" in e43["NOTE"], "E43 NOTE should cite section 3")
    # STATUS must match note's STATUS line exactly
    note_status_m = re.search(r'(?m)^STATUS:\s*(<<.*?>>)\s*$', note_text)
    check(note_status_m is not None, "note missing STATUS line")
    note_status = note_status_m.group(1)
    check(e43["STATUS"] == note_status, "E43 STATUS does not match note STATUS")
    check("E43 stays OPEN" in e43["STATUS"], "E43 STATUS must say stays OPEN")
    check("q63 re-threads RAM25/RAM26 at 3 <= u" in e43["STATUS"], "E43 STATUS missing q63 summary")


def run_checks() -> None:
    module_checks({p: load(p) for p, _, _ in MODULES})
    assembly_checks(load(ROOT / "AssemblyP1.lean"))
    note_checks(load(NOTE))
    map_checks(load(MAP), load(NOTE))


def mutation(name: str, mutate) -> None:
    global MUTATIONS
    MUTATIONS += 1
    try:
        mod_texts, note_text, map_text, asm_text = mutate()
        module_checks(mod_texts)
        assembly_checks(asm_text)
        note_checks(note_text)
        map_checks(map_text, note_text)
    except Fail:
        return
    raise Fail(f"mutation survived: {name}")


def main() -> None:
    run_checks()
    accepted = CHECKS

    base = {p: load(p) for p, _, _ in MODULES}
    note = load(NOTE)
    gmap = load(MAP)
    asm = load(ROOT / "AssemblyP1.lean")

    def m(mods=None, note_t=None, map_t=None, asm_t=None):
        d = dict(base)
        if mods:
            d.update(mods)
        return (d,
                note_t if note_t is not None else note,
                map_t if map_t is not None else gmap,
                asm_t if asm_t is not None else asm)

    def mut_e43(field: str, new: str) -> str:
        m43 = re.search(r"(?ms)^ENTRY E43\n(.*?)(?:\nENTRY |\Z)", gmap)
        assert m43
        block = m43.group(0)
        new_block, count = re.subn(rf"(?m)^{field}: .*$", f"{field}: {new}", block, count=1)
        assert count == 1
        return gmap[:m43.start()] + new_block + gmap[m43.end():]

    def mut_status(new_status: str) -> str:
        return re.sub(r'(?m)^STATUS: <<.*?>>$', f'STATUS: {new_status}', note, count=1)

    p25 = ROOT / "AssemblyP1/Noisy5BLGuardVUMChain25.lean"
    p26 = ROOT / "AssemblyP1/Noisy5BLGuardVUMChain26.lean"

    # statement/cost mutations
    mutation("25 cost 7000->6999", lambda: m({p25: base[p25].replace("K ≤ 7000 * (n * L + 1)", "K ≤ 6999 * (n * L + 1)", 1)}))
    mutation("25 cost 400000->400001", lambda: m({p25: base[p25].replace("K ≤ 400000 * (n * L + 1)", "K ≤ 400001 * (n * L + 1)", 1)}))
    mutation("25 weaken 3<=u to 2<=u", lambda: m({p25: base[p25].replace("(hu : 3 ≤ u)", "(hu : 2 ≤ u)")}))
    mutation("25 reintroduce 6<=u binder", lambda: m({p25: base[p25].replace("(hu : 3 ≤ u)", "(hu : 6 ≤ u)")}))
    mutation("25 change output register", lambda: m({p25: base[p25].replace("regVal t outOK =", "regVal t rSave =", 1)}))
    mutation("25 change gateSmall argument", lambda: m({p25: base[p25].replace("gateSmall L (u + 34) n = true", "gateSmall L (u + 4) n = true")}))
    mutation("25 add private def", lambda: m({p25: base[p25] + "\nprivate def sneaky : Nat := 1\n"}))
    mutation("25 add attributed theorem", lambda: m({p25: base[p25] + "\n@[simp] theorem sneaky2 : True := trivial\n"}))
    mutation("25 add indented theorem", lambda: m({p25: base[p25] + "\n  theorem sneaky3 : True := trivial\n"}))
    mutation("25 drop tail_runs_any call", lambda: m({p25: base[p25].replace("tail_runs_any", "tail_runs")}))
    mutation("26 cost 800000->799999", lambda: m({p26: base[p26].replace("K ≤ 800000 * (n * L + 1)", "K ≤ 799999 * (n * L + 1)", 1)}))
    mutation("26 weaken 3<=u to 2<=u", lambda: m({p26: base[p26].replace("(hu3 : 3 ≤ u)", "(hu3 : 2 ≤ u)")}))
    mutation("26 reintroduce 6<=u binder", lambda: m({p26: base[p26].replace("(hu3 : 3 ≤ u)", "(hu3 : 3 ≤ u) (hu6 : 6 ≤ u)")}))
    mutation("26 change output register", lambda: m({p26: base[p26].replace("regVal t outOK =", "regVal t rSave =", 1)}))
    mutation("26 drop lGuard_runsW_any call", lambda: m({p26: base[p26].replace("lGuard_runsW_any", "lGuard_runsW")}))
    mutation("26 add local instance", lambda: m({p26: base[p26] + "\nlocal instance : Inhabited Nat := ⟨0⟩\n"}))

    # registration mutations
    mutation("missing reg line", lambda: m(asm_t=asm.replace("#print axioms AssemblyP1.Noisy5BLGuardVUMChain26.bigCode_runs_any\n", "")))
    mutation("missing import", lambda: m(asm_t=asm.replace("import AssemblyP1.Noisy5BLGuardVUMChain25\n", "")))

    # gap map / note mutations
    mutation("E43 label PROVED", lambda: m(map_t=mut_e43("LABEL", "PROVED-AUDITED")))
    mutation("E43 status loses OPEN", lambda: m(map_t=gmap.replace("E43 stays OPEN. q63", "E43 closed. q63", 1),
                                             note_t=note.replace("E43 stays OPEN. q63", "E43 closed. q63", 1)))
    mutation("E43 audit swapped to q62 review", lambda: m(map_t=mut_e43("AUDIT", "[lean-506-guard-q62-review-506.md](lean-506-guard-q62-review-506.md) §Overall")))
    mutation("note loses 56 count", lambda: m(note_t=note.replace("56 binder sites in 17 modules", "55 binder sites in 17 modules")))
    mutation("note loses ledger", lambda: m(note_t=note.replace("## Ledger", "## Ledger notes")))
    mutation("note loses cost 7000", lambda: m(note_t=note.replace("7000 * (n * L + 1)", "6999 * (n * L + 1)")))
    mutation("audit status changed", lambda: m(map_t=gmap.replace("PASS with repairs R-Q63-1..3, E43 stays OPEN", "PASS, E43 stays OPEN", 1)))
    mutation("note status removed", lambda: m(note_t=re.sub(r'(?m)^STATUS:.*\n', '', note, count=1)))
    mutation("note status diverges from map", lambda: m(note_t=mut_status("<<E43 stays OPEN. divergent.>>")))

    print(f"OK: {accepted} checks, {MUTATIONS} mutations rejected")


if __name__ == "__main__":
    try:
        main()
    except Fail as e:
        print(f"FAIL: {e}")
        raise SystemExit(1)
