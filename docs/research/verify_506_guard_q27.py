#!/usr/bin/env python3
"""Finite structural, statement-level and arithmetic checks for the q27
support loop (#506 milestone 3, exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean programs by substring search.  It
*parses* them out of the source and then checks

  * the exact instruction list of ``supCond`` as parsed opcode/operand
    tuples;
  * the exact right-hand sides of the ``Code`` definitions ``supPrefixCode``,
    ``supBody``, ``supLoop`` and ``supLinCode`` (whitespace-normalised full
    text, not a substring);
  * the full declarations (binders and type) of the eight registered
    endpoints and of the five auxiliary declarations it relies on
    (``supCond_preserves_sP``, ``supCond_preserves_sL``, ``mul_eq_one``,
    ``ite_one_eq_one``, ``ok_mul_bit``), compared verbatim after whitespace
    normalisation -- not by substring;
  * the arithmetic behind the cost bound: the Python ``clog2`` self-test,
    ``clog 2 ((2 L + c - 1)/c) <= 6`` for ``L <= 17`` and ``c >= 1``, the
    prefix bound ``24 L^2 + 4 L + n (56 L + 22) + 10 C + 153 <=
    974 n + 7217``, and the per-iteration accounting
    ``1 + (P + 4) + (d X + 1) = (d + 1) X + 1`` with ``X = 974 n + 7222``;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in the module;
  * the exact ordered registration list in ``AssemblyP1.lean``;
  * a mutation suite (instruction, code, statement-level, cost,
    registration and forbidden-token mutations) is rejected.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MODULE = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM17.lean"
MAIN = ROOT / "AssemblyP1.lean"

CHECKS = 0


class Fail(Exception):
    pass


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise Fail(msg)


# ---------------------------------------------------------------------------
# source handling
# ---------------------------------------------------------------------------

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


def read(path: Path) -> str:
    return strip_comments(path.read_text(encoding="utf-8"))


def norm(s: str) -> str:
    return " ".join(s.split())


# ---------------------------------------------------------------------------
# program parsing
# ---------------------------------------------------------------------------

def parse_instr_list(src: str, name: str):
    m = re.search(r"def\s+" + re.escape(name) + r"\b[^\n]*List Instr\s*:=\s*\[", src)
    if not m:
        raise Fail(f"instruction list {name} not found")
    start = m.end()
    depth = 1
    j = start
    while j < len(src) and depth:
        if src[j] == "[":
            depth += 1
        elif src[j] == "]":
            depth -= 1
        j += 1
    if depth:
        raise Fail(f"unterminated instruction list {name}")
    body = src[start:j - 1]
    out = []
    for entry in body.split(","):
        toks = entry.split()
        if not toks:
            continue
        head = toks[0]
        if head == ".imm":
            val = int(toks[2]) if toks[2].isdigit() else toks[2]
            out.append(("imm", toks[1], val))
        elif head == ".mov":
            out.append(("mov", toks[1], toks[2]))
        elif head == ".bin":
            out.append(("bin", toks[1].lstrip("."), toks[2], toks[3], toks[4]))
        elif head in (".load", ".store", ".readBit"):
            out.append((head.lstrip("."),) + tuple(toks[1:]))
        else:
            raise Fail(f"unknown instruction {entry!r} in {name}")
    return out


def parse_code_def(src: str, name: str) -> str:
    m = re.search(r"^def\s+" + re.escape(name) + r"\s*:\s*Code\s*:=\s*", src, re.M)
    if not m:
        raise Fail(f"code definition {name} not found")
    lines = src[m.end():].split("\n")
    out = []
    for idx, line in enumerate(lines):
        if idx == 0:
            out.append(line)
            continue
        if line.strip() == "" or line.startswith((" ", "\t")):
            out.append(line)
        else:
            break
    return norm(" ".join(out))


# ---------------------------------------------------------------------------
# statements
# ---------------------------------------------------------------------------

def theorem_signature(src: str, name: str) -> str:
    m = re.search(r"^theorem\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"theorem {name} not found")
    rest = src[m.end():]
    depth = 0
    i = 0
    while i < len(rest) - 1:
        ch = rest[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0 and rest.startswith(":=", i):
            break
        i += 1
    return norm(rest[:i])


EXPECTED = {
    "supCond_spec":
        '{w : ℕ} (s : State w) {p q : ℕ} (hP : regVal s sP = p) '
        '(hL : regVal s sL = q) (h1w : 1 < 2 ^ w) : '
        'regVal (execBlock supCond s) rCond = (if p < q then 1 else 0)',
    "supPrefixCode_preserves_sL":
        ': preserves sL supPrefixCode',
    "clog_six":
        '{L c : ℕ} (hL1 : 1 ≤ L) (hc : 0 < c) (hL : L ≤ 17) : '
        'Nat.clog 2 ((2 * L + c - 1) / c) ≤ 6',
    "supPrefix_cost_le":
        '{L n c : ℕ} (hL1 : 1 ≤ L) (hL : L ≤ 17) (hc : 0 < c) : '
        '24 * L * L + 4 * L + n * (56 * L + 22) + '
        '10 * Nat.clog 2 ((2 * L + c - 1) / c) + 153 ≤ 974 * n + 7217',
    "ok_final_eq":
        '{L n : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L) (u : ℕ) '
        '(g : DNARead L) (rr : Fin n → DNARead L) {ok : ℕ} (hokle : ok ≤ 1) '
        '(hsem : ok = 1 ↔ ∀ j : Fin L, j.val < L → '
        'smallOK hn hL0 hL u g (nodeWindow hL0 g j) rr = true) : '
        'ok = (if smallLinOK hn hL0 hL u g rr then 1 else 0)',
    "supBody_step_runs":
        '{L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L) '
        '(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) '
        '(hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ) '
        '(hB2def : B2 = 2 * 56 ^ (L - 1)) '
        '(hGenW : gb + L ≤ 2 ^ width n L) '
        '(hReadW : rb + n * L + L < 2 ^ width n L) {i ok : ℕ} (hi : i < L) '
        '(inv : SupInv hn hL0 hL st u B2 rb gb g rr i ok) : '
        '∃ t, Runs supBody st t '
        '(24 * L * L + 4 * L + n * (56 * L + 22) + '
        '10 * Nat.clog 2 ((2 * L + countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩) - 1) / '
        'countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩)) + 153 + 4) ∧ '
        'SupInv hn hL0 hL t u B2 rb gb g rr (i + 1) '
        '(ok * (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0)) ∧ '
        'regVal t rCond = (if i + 1 < L then 1 else 0)',
    "supLoop_runs":
        '{L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L) '
        '(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) '
        '(hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ) '
        '(hB2def : B2 = 2 * 56 ^ (L - 1)) '
        '(hGenW : gb + L ≤ 2 ^ width n L) '
        '(hReadW : rb + n * L + L < 2 ^ width n L) {i ok : ℕ} (hi : i ≤ L) '
        '(inv : SupInv hn hL0 hL st u B2 rb gb g rr i ok) '
        '(hcond : regVal st rCond = (if i < L then 1 else 0)) : '
        "∃ t K ok', Runs supLoop st t K ∧ "
        'K ≤ (L - i) * (974 * n + 7222) + 1 ∧ '
        'SupInv hn hL0 hL t u B2 rb gb g rr L ok\' ∧ regVal t rCond = 0',
    "supLinOK_runs":
        '{L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L) '
        '(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) '
        '(hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ) '
        '(hB2def : B2 = 2 * 56 ^ (L - 1)) '
        '(hGenW : gb + L ≤ 2 ^ width n L) '
        '(hReadW : rb + n * L + L < 2 ^ width n L) '
        '(hin : SupIn st L n u B2 rb gb g rr) (hP0 : regVal st sP = 0) '
        '(hOK0 : memVal st 5 = 1) : '
        '∃ t K, Runs supLinCode st t K ∧ K ≤ L * (974 * n + 7222) + 5 ∧ '
        'memVal t 5 = (if smallLinOK hn hL0 hL u g rr then 1 else 0) ∧ '
        'SupIn t L n u B2 rb gb g rr',
    "supCond_preserves_sP":
        '{w : ℕ} (s : State w) : regVal (execBlock supCond s) sP = regVal s sP',
    "supCond_preserves_sL":
        '{w : ℕ} (s : State w) : regVal (execBlock supCond s) sL = regVal s sL',
    "mul_eq_one":
        '{a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a * b = 1 ↔ a = 1 ∧ b = 1',
    "ite_one_eq_one":
        '{P : Prop} [Decidable P] : (if P then 1 else 0) = 1 ↔ P',
    "ok_mul_bit":
        '{P Q : Prop} [Decidable P] {ok : ℕ} (hokle : ok ≤ 1) '
        '(hsem : ok = 1 ↔ Q) : ok * (if P then 1 else 0) = 1 ↔ Q ∧ P',
}

EXPECTED_PROGRAMS = {
    "supCond": [("bin", "lt", "rCond", "sP", "sL")],
}

EXPECTED_CODES = {
    "supPrefixCode":
        '(supReloadCode.seq (AssemblyP1.Noisy5BLGuardRAM14.cntCode.seq '
        '(AssemblyP1.Noisy5BLGuardRAM13.fhatCode.seq '
        '(block AssemblyP1.Noisy5BLGuardRAM14.dCode)))).seq supSuffix',
    "supBody": 'supPrefixCode.seq (block supCond)',
    "supLoop": '.loop rCond supBody',
    "supLinCode": '(block supCond).seq supLoop',
}

REGISTERED = [
    "clog_six",
    "supPrefix_cost_le",
    "ok_final_eq",
    "supBody_step_runs",
    "supLoop_runs",
    "supLinOK_runs",
]

FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque")


# ---------------------------------------------------------------------------
# arithmetic
# ---------------------------------------------------------------------------

def clog2(x: int) -> int:
    return 0 if x <= 1 else (x - 1).bit_length()


def verify_arithmetic() -> None:
    # self-test of the Python clog2 against powers of two
    for k in range(0, 11):
        check(clog2(2 ** k) == k, f"clog2 self-test at 2^{k}")
        if k:
            check(clog2(2 ** k + 1) == k + 1, f"clog2 self-test at 2^{k}+1")
    for L in range(1, 18):
        for c in range(1, 129):
            x = (2 * L + c - 1) // c
            check(x <= 2 ** 6, f"(2L+c-1)/c > 64 at L={L}, c={c}")
            check(clog2(x) <= 6, f"clog bound fails at L={L}, c={c}")
    for L in range(1, 18):
        for n in range(1, 65):
            for c in range(1, 65):
                C = clog2((2 * L + c - 1) // c)
                check(24 * L * L + 4 * L + n * (56 * L + 22) + 10 * C + 153
                      <= 974 * n + 7217, f"prefix cost bound fails at L={L}, n={n}, c={c}")
    for L in range(1, 18):
        for n in range(1, 65):
            X = 974 * n + 7222
            for d in range(0, L + 1):
                check(1 + ((974 * n + 7217) + 4) + (d * X + 1) == (d + 1) * X + 1,
                      f"loop accounting fails at d={d}, L={L}, n={n}")
            check(4 + (L * X + 1) == L * X + 5, f"final cost fails at L={L}, n={n}")


# ---------------------------------------------------------------------------
# checks
# ---------------------------------------------------------------------------

def verify_text(src: str, src_main: str) -> None:
    for token in FORBIDDEN:
        check(not re.search(r"\b" + token + r"\b", src),
              f"forbidden token {token!r} in the module")

    for name, expected in EXPECTED_PROGRAMS.items():
        got = parse_instr_list(src, name)
        check(got == expected, f"{name} changed: {got}")

    for name, expected in EXPECTED_CODES.items():
        got = parse_code_def(src, name)
        check(got == expected, f"code definition {name} changed:\n  got {got}")

    for name, sig in EXPECTED.items():
        got = theorem_signature(src, name)
        check(got == sig, f"statement of {name} changed:\n  got {got}")

    found = re.findall(
        r"^#print axioms AssemblyP1\.Noisy5BLGuardRAM17\.(\w+)$", src_main, re.M)
    check(found == REGISTERED, f"registration list changed: {found}")


def verify() -> None:
    verify_arithmetic()
    verify_text(read(MODULE), read(MAIN))


def mutations() -> int:
    src = read(MODULE)
    src_main = read(MAIN)
    cases = []

    def case(name, old, new, main=False):
        cases.append((name, old, new, main))

    case("instruction opcode", ".bin .lt rCond sP sL", ".bin .lt rCond sL sP")
    case("instruction register", ".bin .lt rCond sP sL", ".bin .lt rCond sP sP")
    case("code body order", "supPrefixCode.seq (block supCond)",
         "(block supCond).seq supPrefixCode")
    case("code loop register", ".loop rCond supBody", ".loop sP supBody")
    case("code entry test dropped", "(block supCond).seq supLoop", "supLoop")
    case("statement clog bound", "Nat.clog 2 ((2 * L + c - 1) / c) ≤ 6",
         "Nat.clog 2 ((2 * L + c - 1) / c) ≤ 5")
    case("statement prefix cost", "≤ 974 * n + 7217", "≤ 974 * n + 7218")
    case("statement loop hypothesis", "(hi : i ≤ L)", "(hi : i < L)")
    case("statement loop cost", "K ≤ (L - i) * (974 * n + 7222) + 1",
         "K ≤ (L - i) * (974 * n + 7222)")
    case("statement loop condition", "regVal st rCond = (if i < L then 1 else 0)",
         "regVal st rCond = (if i < L then 0 else 1)")
    case("statement step bit",
         "regVal t rCond = (if i + 1 < L then 1 else 0)",
         "regVal t rCond = (if i + 1 < L then 0 else 1)")
    case("statement step accumulator",
         "(ok * (if smallOK", "(ok + (if smallOK")
    case("statement final cost", "K ≤ L * (974 * n + 7222) + 5",
         "K ≤ L * (974 * n + 7222) + 6")
    case("statement final bit", "memVal t 5 = (if smallLinOK hn hL0 hL u g rr then 1 else 0)",
         "memVal t 5 = (if smallLinOK hn hL0 hL u g rr then 0 else 1)")
    case("statement final input", "(hP0 : regVal st sP = 0)", "(hP0 : regVal st sP = 1)")
    case("statement bit lemma",
         "ok = (if smallLinOK hn hL0 hL u g rr then 1 else 0)",
         "ok = (if smallLinOK hn hL0 hL u g rr then 1 else 1)")
    case("aux mul_eq_one", "a * b = 1 ↔ a = 1 ∧ b = 1",
         "a * b = 1 ↔ a = 1 ∧ b ≤ 1")
    case("aux supCond preserves sP", "regVal (execBlock supCond s) sP = regVal s sP",
         "regVal (execBlock supCond s) sP = regVal s sP + 0")
    case("aux ok_mul_bit", "ok * (if P then 1 else 0) = 1 ↔ Q ∧ P",
         "ok * (if P then 1 else 0) = 1 ↔ Q ∨ P")
    case("registration order",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM17.supLoop_runs\n"
         "#print axioms AssemblyP1.Noisy5BLGuardRAM17.supLinOK_runs",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM17.supLinOK_runs\n"
         "#print axioms AssemblyP1.Noisy5BLGuardRAM17.supLoop_runs", True)
    case("registration dropped",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM17.ok_final_eq\n", "", True)
    case("forbidden token", "theorem ok_final_eq", "axiom ok_final_eq")
    rejected = 0
    for name, old, new, main in cases:
        base = src_main if main else src
        check(old in base, f"mutation {name!r} does not apply")
        mutated = base.replace(old, new, 1)
        try:
            if main:
                verify_text(src, mutated)
            else:
                verify_text(mutated, src_main)
        except Fail:
            rejected += 1
        else:
            raise Fail(f"mutation {name!r} was not rejected")
    check(rejected == len(cases), "not all mutations were rejected")
    return rejected


def main() -> int:
    try:
        verify()
        n = mutations()
    except Fail as exc:
        print(f"FAIL: {exc}")
        return 1
    print(f"OK ({CHECKS} checks, {n} mutations rejected)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
