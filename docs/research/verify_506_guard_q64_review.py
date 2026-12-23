#!/usr/bin/env python3
"""Independent audit verifier for the q64 Lean packet (#506 milestone 3,
exactly epsilon = 1/20, E43).

This file was written by the independent reviewer; it shares no code with
docs/research/verify_506_guard_q64.py. Standard library only, no randomness.

It checks, from the source:
  * each of the 28 new `_any` theorems exists in the six new
    Noisy5BLGuardVUMChain modules, carries `3 <= u`, carries no `6 <= u`,
    and its normalized statement equals the original's statement after the
    only allowed substitution (drop the `6 <= u` binder, keep/replace the
    `3 <= u` one); this pins every cost in every conclusion;
  * the six new modules contain only theorems (no def/instance/axiom/...),
    no banned token, and no top-level command other than
    import/set_option/namespace/open/theorem/end;
  * all 28 theorems are registered once in AssemblyP1.lean and the six
    modules are imported there;
  * the raw `6 <= u` census over the guard modules is exactly the pinned
    per-module census (67 occurrences in 24 modules), and the note's
    22-in-9 breakdown is the pinned one;
  * every cost row of the q64 note's tables equals the code's bound;
  * the E43 gap-map entry is still OPEN, the tree line still says
    `[OPEN] (E43)`, and the entry STATUS is the note's STATUS verbatim;
  * the q64 note says E43 stays OPEN and states the repaired 28-theorem
    count;
  * a mutation suite (changed cost, weakened u bound, reintroduced
    `6 <= u`, swapped link, changed gate argument, added private def or
    attribute line, dropped registration, upgraded E43 label, wrong note
    count) is rejected.

It checks no proof term; the kernel build checks those.
"""

from __future__ import annotations

import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent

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


# ---- the 28 pairs: (original module, new module, theorem name) -----------

PAIRS = [
    ("Noisy5BLGuardRAM29", "Noisy5BLGuardVUMChain29", n) for n in [
        "restore_sBranch_runs", "uThenS_runs", "uSPrim_runs", "vThen_runs",
        "gThen_runs", "smallCode_runs"]
] + [
    ("Noisy5BLGuardRAM31", "Noisy5BLGuardVUMChain31", "e43_runs"),
] + [
    ("Noisy5BLGuardRAM33", "Noisy5BLGuardVUMChain33", n) for n in [
        "afterQ_runsW", "guardMid_runsW", "tail_runsW", "bndGuard_runsW",
        "sBranch_runsW", "lGuard_runsW", "bigCode_runsW"]
] + [
    ("Noisy5BLGuardRAM34", "Noisy5BLGuardVUMChain34", n) for n in [
        "restore_sBranch_runsW", "uThenS_runsW", "uSPrim_runsW", "vThen_runsW",
        "gThen_runsW", "smallCode_runsW", "e43_runsW", "e43_runsW_at",
        "smallCode_runs_fixed", "e43_runs_fixed"]
] + [
    ("Noisy5BLGuardRAM35", "Noisy5BLGuardVUMChain35", "e43_after_pre_runs"),
    ("Noisy5BLGuardRAM37", "Noisy5BLGuardVUMChain37", "e43_total_runsW"),
    ("Noisy5BLGuardRAM37", "Noisy5BLGuardVUMChain37", "e43_total_boundW"),
    ("Noisy5BLGuardRAM37", "Noisy5BLGuardVUMChain37", "e43_total_runsW_at"),
]

NEW_MODULES = ["Noisy5BLGuardVUMChain29", "Noisy5BLGuardVUMChain31",
               "Noisy5BLGuardVUMChain33", "Noisy5BLGuardVUMChain34",
               "Noisy5BLGuardVUMChain35", "Noisy5BLGuardVUMChain37"]

# external `_any` links each new module must consume (the note's chain claims)
LINKS = {
    "Noisy5BLGuardVUMChain29": ["sBranch_runsW_any"],
    "Noisy5BLGuardVUMChain31": ["smallCode_runs_any", "bigCode_runs_any"],
    "Noisy5BLGuardVUMChain33": ["sConj_runsW_any", "vumFits_at_u34_of_gateSmall_any"],
    "Noisy5BLGuardVUMChain34": ["sBranch_runsW_any", "bigCode_runsW_any",
                               "smallCode_runs_any", "e43_runs_any"],
    "Noisy5BLGuardVUMChain35": ["e43_runsW_any"],
    "Noisy5BLGuardVUMChain37": ["e43_after_pre_runs_any"],
}

BANNED = ["sorry", "admit", "axiom", "constant", "native_decide",
          "implemented_by", "unsafe", "partial", "opaque", "extern"]

TOP_LEVEL_OK = {"import", "set_option", "namespace", "open", "theorem", "end"}

# independent raw census, recomputed from the source (module -> occurrences)
CENSUS = {
    "Noisy5BLGuardRAM11": 1, "Noisy5BLGuardRAM18": 4, "Noisy5BLGuardRAM19": 2,
    "Noisy5BLGuardRAM21": 2, "Noisy5BLGuardRAM22": 2, "Noisy5BLGuardRAM23": 2,
    "Noisy5BLGuardRAM24": 2, "Noisy5BLGuardRAM25": 2, "Noisy5BLGuardRAM26": 1,
    "Noisy5BLGuardRAM29": 6, "Noisy5BLGuardRAM31": 1, "Noisy5BLGuardRAM33": 7,
    "Noisy5BLGuardRAM34": 10, "Noisy5BLGuardRAM35": 1, "Noisy5BLGuardRAM37": 3,
    "Noisy5BLGuardRAM40": 2, "Noisy5BLGuardRAM45": 1, "Noisy5BLGuardRAM49": 1,
    "Noisy5BLGuardRAM50": 2, "Noisy5BLGuardRAM51": 4, "Noisy5BLGuardRAM52": 6,
    "Noisy5BLGuardCost": 1, "Noisy5BLGuardLayout": 2,
    "Noisy5BLGuardSampleSize": 2,
}

NOTE_BREAKDOWN = {
    "Noisy5BLGuardRAM23": 2, "Noisy5BLGuardRAM40": 2, "Noisy5BLGuardRAM45": 1,
    "Noisy5BLGuardRAM49": 1, "Noisy5BLGuardRAM50": 2, "Noisy5BLGuardRAM51": 4,
    "Noisy5BLGuardRAM52": 6, "Noisy5BLGuardLayout": 2,
    "Noisy5BLGuardSampleSize": 2,
}


def declaration(code: str, name: str):
    m = re.search(rf"(?m)^theorem {re.escape(name)}\b", code)
    if not m:
        return None
    i = m.start()
    depth = 0
    j = i
    while j < len(code):
        c = code[j]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif depth == 0 and code.startswith(":=", j):
            return norm(code[i:j])
        j += 1
    raise Fail(f"unterminated declaration {name}")


def theorem_names(code: str):
    return re.findall(r"(?m)^theorem (\S+)", code)


def load(rel: str) -> str:
    p = ROOT / rel
    check(p.is_file(), f"missing file {rel}")
    return p.read_text()


def module_checks(mods: dict) -> None:
    for mod in NEW_MODULES:
        src = mods[mod]
        code = strip_comments(src)
        names = theorem_names(code)
        check(len(names) == len(set(names)), f"{mod}: duplicate theorem names")
        # only theorems as declarations
        decl_kinds = re.findall(
            r"(?m)^(theorem|lemma|def|instance|structure|class|inductive|abbrev|example)\b",
            code)
        check(set(decl_kinds) == {"theorem"}, f"{mod}: non-theorem declaration {set(decl_kinds)}")
        for bad in BANNED:
            check(re.search(rf"\b{bad}\b", code) is None, f"{mod}: banned token {bad}")
        # top-level commands only from the allowed set
        for line in code.splitlines():
            if not line or line[0].isspace():
                continue
            word = line.split(None, 1)[0]
            check(word in TOP_LEVEL_OK, f"{mod}: unexpected top-level command {word!r}")
        # every theorem at 3 <= u and never 6 <= u
        for nm in names:
            sig = declaration(code, nm)
            check(sig is not None, f"{mod}: declaration {nm} not parsed")
            check("3 ≤ u" in sig or "3 <= u" in sig, f"{mod}.{nm}: no 3 <= u")
            check("6 ≤ u" not in sig and "6 <= u" not in sig, f"{mod}.{nm}: has 6 <= u")
        for link in LINKS[mod]:
            check(re.search(rf"\b{link}\b", code) is not None,
                  f"{mod}: chain link {link} not consumed")


def statement_checks(mods: dict) -> None:
    originals = {}
    for orig, new, nm in PAIRS:
        if orig not in originals:
            originals[orig] = strip_comments(load(f"AssemblyP1/{orig}.lean"))
        code = strip_comments(mods[new])
        a = declaration(originals[orig], nm)
        b = declaration(code, nm + "_any")
        check(a is not None, f"missing original {orig}.{nm}")
        check(b is not None, f"missing re-thread {new}.{nm}_any")
        a = re.sub(rf"^theorem {re.escape(nm)}\b", "theorem", a)
        b = re.sub(rf"^theorem {re.escape(nm)}_any\b", "theorem", b)
        expected = re.sub(r"\(hu[0-9]* : [36] ≤ u\) ", "", a)
        got = re.sub(r"\(hu[0-9]* : 3 ≤ u\) ", "", b)
        check("6 ≤ u" not in got, f"{new}.{nm}_any leaks 6 <= u")
        check(expected == got, f"statement mismatch {new}.{nm}_any")


def registration_checks(asm: str) -> None:
    for mod in NEW_MODULES:
        check(f"import AssemblyP1.{mod}\n" in asm, f"AssemblyP1.lean misses import {mod}")
    for orig, new, nm in PAIRS:
        line = f"#print axioms AssemblyP1.{new}.{nm}_any"
        check(asm.count(line) == 1, f"registration count of {line} is {asm.count(line)}")


def census_checks(note: str) -> None:
    got = {}
    for stem, count in CENSUS.items():
        text = load(f"AssemblyP1/{stem}.lean")
        c = text.count("6 ≤ u")
        if c:
            got[stem] = c
    check(got == CENSUS, f"census mismatch: {got}")
    check(sum(got.values()) == 67, f"census total {sum(got.values())} != 67")
    check(len(got) == 24, f"census modules {len(got)} != 24")
    check(sum(NOTE_BREAKDOWN.values()) == 22, "note breakdown does not sum to 22")
    check("22 in 9" in note, "note does not state the 22-in-9 breakdown")
    for stem, count in NOTE_BREAKDOWN.items():
        short = stem.replace("Noisy5BLGuard", "")
        check(f"`{short}` {count}" in note, f"note misses {short} {count}")


def note_cost_checks(note: str, mods: dict) -> None:
    rows = re.findall(r"(?m)^\| `([A-Za-z0-9_]+)` \| `([^`]+)`[^|]*\|", note)
    check(len(rows) == 28, f"note has {len(rows)} cost rows, expected 28")
    for nm, cost in rows:
        mod = next((m for o, m, thm in PAIRS if thm + "_any" == nm), None)
        check(mod is not None, f"note cost row for unknown theorem {nm}")
        sig = declaration(strip_comments(mods[mod]), nm)
        check(sig is not None, f"missing {mod}.{nm}")
        m = re.search(r"K ≤ (.*?) ∧", sig)
        if m is None:
            m = re.search(r"K ≤ (.*)$", sig)
        check(m is not None, f"no cost in {mod}.{nm}")
        check(norm(m.group(1)) == norm(cost), f"note cost {nm}: {cost} != code {m.group(1)}")


def note_scope_checks(note: str) -> None:
    check("E43 stays OPEN" in note, "note does not say E43 stays OPEN")
    check("Twenty-eight theorems" in note, "note does not state 28 theorems")
    check("all 21 statements" not in note, "note still says 21 statements")
    check("No milestone completion" in note, "note does not disclaim milestone completion")


def e43_block(map_text: str):
    m = re.search(r"(?ms)^ENTRY E43\n(.*?)(?:\nENTRY |\Z)", map_text)
    check(m is not None, "E43 entry missing")
    return m.group(1)


def map_checks(map_text: str, note: str) -> None:
    block = e43_block(map_text)
    fields = {}
    for key in ["LABEL", "STATUS", "AUDIT", "AUDIT-STATUS", "NOTE"]:
        found = re.findall(rf"(?m)^{key}: (.*)$", block)
        check(len(found) == 1, f"E43 has {len(found)} {key} lines")
        fields[key] = found[0]
    check(fields["LABEL"] == "OPEN", f"E43 label is {fields['LABEL']}")
    check(re.search(r"(?m)^\s*- .*\[OPEN\] \(E43\)$", map_text) is not None,
          "tree line for E43 is not [OPEN]")
    note_status = re.search(r"(?m)^STATUS: (<<.*?>>)$", note)
    check(note_status is not None, "note has no STATUS line")
    check(fields["STATUS"] == note_status.group(1), "E43 STATUS differs from note STATUS")
    check("E43 stays OPEN" in fields["STATUS"], "E43 STATUS does not say stays OPEN")
    check("lean-506-guard-q64-review-506.md" in fields["AUDIT"], "E43 AUDIT does not cite this review")
    check("PASS with repairs R-Q64" in fields["AUDIT-STATUS"], "E43 AUDIT-STATUS is not the q64 verdict")
    check("E43 stays OPEN" in fields["AUDIT-STATUS"], "E43 AUDIT-STATUS loses OPEN")


def run_checks(mods=None, note=None, gmap=None, asm=None) -> int:
    if mods is None:
        mods = {m: load(f"AssemblyP1/{m}.lean") for m in NEW_MODULES}
    if note is None:
        note = load("docs/research/lean-506-guard-q64-506.md")
    if gmap is None:
        gmap = load("docs/research/m2-gap-map-506.md")
    if asm is None:
        asm = load("AssemblyP1.lean")
    module_checks(mods)
    statement_checks(mods)
    registration_checks(asm)
    census_checks(note)
    note_cost_checks(note, mods)
    note_scope_checks(note)
    map_checks(gmap, note)
    return CHECKS


def mutation(name, fn) -> None:
    global MUTATIONS
    MUTATIONS += 1
    mods = {m: load(f"AssemblyP1/{m}.lean") for m in NEW_MODULES}
    note = load("docs/research/lean-506-guard-q64-506.md")
    gmap = load("docs/research/m2-gap-map-506.md")
    asm = load("AssemblyP1.lean")
    try:
        fn(mods, note, gmap, asm)
    except Fail:
        return
    raise Fail(f"mutation survived: {name}")


def mutate_mod(mod: str, old: str, new: str, count: int = 1):
    def fn(mods, note, gmap, asm):
        text = mods[mod]
        check(old in text, f"mutation source missing in {mod}: {old}")
        mods[mod] = text.replace(old, new, count)
        run_checks(mods, note, gmap, asm)
    return fn


def main() -> None:
    accepted = run_checks()

    mutation("29 cost 200600 -> 200599",
             mutate_mod("Noisy5BLGuardVUMChain29", "K ≤ 200600 * (n * L + 1)",
                        "K ≤ 200599 * (n * L + 1)"))
    mutation("29 weaken 3 <= u to 2 <= u",
             mutate_mod("Noisy5BLGuardVUMChain29", "(hu3 : 3 ≤ u)", "(hu3 : 2 ≤ u)"))
    mutation("31 reintroduce 6 <= u",
             mutate_mod("Noisy5BLGuardVUMChain31", "(hu3 : 3 ≤ u)",
                        "(hu3 : 3 ≤ u) (hu6 : 6 ≤ u)"))
    mutation("33 gateSmall u+34 -> u+4",
             mutate_mod("Noisy5BLGuardVUMChain33", "gateSmall L (u + 34) n = true",
                        "gateSmall L (u + 4) n = true"))
    mutation("33 swap sConj link",
             mutate_mod("Noisy5BLGuardVUMChain33", "sConj_runsW_any", "sConj_runsW", -1))
    mutation("37 cost 800045 -> 800044",
             mutate_mod("Noisy5BLGuardVUMChain37", "K ≤ 800045 * (n * L + 1)",
                        "K ≤ 800044 * (n * L + 1)"))
    mutation("29 add private def",
             mutate_mod("Noisy5BLGuardVUMChain29", "end AssemblyP1.Noisy5BLGuardVUMChain29",
                        "private def sneaky : Nat := 1\n\nend AssemblyP1.Noisy5BLGuardVUMChain29"))
    mutation("29 add attribute line",
             mutate_mod("Noisy5BLGuardVUMChain29", "set_option autoImplicit false",
                        "set_option autoImplicit false\nattribute [simp] Nat.add_comm"))
    mutation("29 rename a theorem",
             mutate_mod("Noisy5BLGuardVUMChain29", "theorem smallCode_runs_any",
                        "theorem smallCode_runs_anyX"))

    def drop_registration(mods, note, gmap, asm):
        line = "#print axioms AssemblyP1.Noisy5BLGuardVUMChain37.e43_total_runsW_at_any\n"
        check(line in asm, "registration line missing")
        asm_new = asm.replace(line, "", 1)
        run_checks(mods, note, gmap, asm_new)
    mutation("drop a registration", drop_registration)

    def upgrade_label(mods, note, gmap, asm):
        block = e43_block(gmap)
        new_block = re.sub(r"(?m)^LABEL: OPEN$", "LABEL: PROVED-AUDITED", block, count=1)
        check(new_block != block, "label mutation failed")
        run_checks(mods, note, gmap.replace(block, new_block, 1), asm)
    mutation("E43 label PROVED-AUDITED", upgrade_label)

    def wrong_count(mods, note, gmap, asm):
        run_checks(mods, note.replace("Twenty-eight theorems", "Twenty-one theorems", 1), gmap, asm)
    mutation("note count back to 21", wrong_count)

    def wrong_status(mods, note, gmap, asm):
        note2 = re.sub(r"(?m)^STATUS: <<.*?>>$",
                       "STATUS: <<E43 stays OPEN. divergent.>>", note, count=1)
        run_checks(mods, note2, gmap, asm)
    mutation("note STATUS diverges from map", wrong_status)

    print(f"OK: {accepted} checks, {MUTATIONS} mutations rejected")


if __name__ == "__main__":
    try:
        main()
    except Fail as e:
        print(f"FAIL: {e}")
        raise SystemExit(1)
