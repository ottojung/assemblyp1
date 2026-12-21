#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-adm-506.md.

Written from the definitions in the audit of the O4 `ADM`-composition packet
(#506 milestone 2, exactly eps = 1/20, leaf O4, E22). It shares no code with
the author's verify_506_x10_o4_adm.py: the decoder, the census, the read-law
enumeration, the homometry check and the statement parser are fresh
implementations here.

Blocks:
  [A] exact constants and inequalities used by the note (spacings, Bernstein
      coefficients, union bound, affordability, the C = 2 x 10^15
      obstruction, the guard constants, the lag-bound convention);
  [B] the read law: literal enumeration at L = 2, 3, the mean formulas and
      the channel normalisation;
  [C] an independent exhaustive census of the anchor decoder ADM (exact
      counts fed in): soundness for every word and completeness on H_adm,
      with the antipodal L = 2D boundary included, plus the twice-antipodal
      mutant as a non-vacuity witness;
  [D] real-scale instances: the antipodal word at L = 2000, the R-O4D-1
      boundary at L = 4000, the strictness witness against WIDE2, the
      far-marker exclusion, and the m = 3 reflected-triangle homometry at
      L = 2000 over all 16 ordered pairs and all lags;
  [E] selector arithmetic: union budget, affordability, ceiling step and
      the obstruction at C = 2 x 10^15;
  [F] exact statement pins of the note (whole normalised statements with
      pinned occurrence counts) and statement-level mutations;
  [G] gap-map consistency: O4/E22 stay OPEN, the progress paragraph is
      labelled unaudited, quotes the measured verifier counts and upgrades
      no label.

Flags: --long widens the census; --quick skips the text pins.
"""

from __future__ import annotations

import argparse
import itertools
import re
import sys
from fractions import Fraction
from pathlib import Path

# --------------------------------------------------------------------------
# harness: every check counted, every failure fatal
# --------------------------------------------------------------------------

CHECKS = 0

# final totals (the last check is the total pin itself)
TOTALS = {False: 13370, True: 35690}


def ck(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def eq(got, want, msg):
    global CHECKS
    CHECKS += 1
    if got != want:
        raise AssertionError(f"{msg}: got {got!r}, want {want!r}")


DNA = "ACGT"
ORDER = {a: i for i, a in enumerate(DNA)}
ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)


# --------------------------------------------------------------------------
# basic word utilities (own implementation)
# --------------------------------------------------------------------------

def counts(word, alphabet=DNA):
    return tuple(word.count(a) for a in alphabet)


def pair_count(word, d, a, c):
    L = len(word)
    return sum(1 for p in range(L) if word[p] == a and word[(p + d) % L] == c)


def rot_class(word):
    L = len(word)
    return min(word[r:] + word[:r] for r in range(L))


def primitive(word):
    L = len(word)
    for p in range(1, L):
        if L % p == 0 and word == (word[:p] * (L // p)):
            return False
    return True


def cdist(p, x, L):
    d = (p - x) % L
    return min(d, L - d)


def in_hadm(word, D, alphabet=DNA):
    """Definition 4.1, literally (own implementation)."""
    L = len(word)
    if len(set(word)) == 1:
        return False
    if not primitive(word):
        return False
    m = counts(word, alphabet)
    for x in alphabet:
        if m[alphabet.index(x)] != 1:
            continue
        p0 = word.index(x)
        for b in alphabet:
            if all(cdist(p, p0, L) <= D for p in range(L) if word[p] != b):
                return True
    return False


# --------------------------------------------------------------------------
# ADM (Definition 4.2) fed with exact counts, and one semantic mutant
# --------------------------------------------------------------------------

def adm(word, D, alphabet=DNA, antipodal_twice=False):
    L = len(word)
    m = {a: word.count(a) for a in alphabet}
    anchors = [a for a in alphabet if m[a] == 1]
    out = set()
    for x in anchors:
        placed = {y: [] for y in alphabet if y != x}
        ok = True
        for y in placed:
            for d in range(1, D + 1):
                nxy = pair_count(word, d, x, y)
                nyx = pair_count(word, d, y, x)
                if L % 2 == 0 and d == L // 2:
                    if nxy != nyx:
                        ok = False
                    placed[y].extend([d] * nxy)
                    if antipodal_twice:
                        placed[y].extend([d] * nyx)
                else:
                    placed[y].extend([d] * nxy)
                    placed[y].extend([(L - d) % L] * nyx)
        allpos = []
        for y in placed:
            allpos.extend(placed[y])
            if len(placed[y]) > m[y]:
                ok = False
        if len(set(allpos)) != len(allpos):
            ok = False
        if not ok:
            continue
        short = [y for y in placed if len(placed[y]) < m[y]]
        if len(short) == 0:
            if 1 + sum(len(v) for v in placed.values()) != L:
                continue
            background = None
        elif len(short) == 1:
            background = short[0]
        else:
            continue
        g = [None] * L
        g[0] = x
        clash = False
        for y, ps in placed.items():
            for p in ps:
                if g[p] is not None:
                    clash = True
                g[p] = y
        if clash:
            continue
        if any(v is None for v in g):
            if background is None:
                continue
            g = [background if v is None else v for v in g]
        out.add(rot_class("".join(g)))
    return out


# --------------------------------------------------------------------------
# WIDE2 (Definition 3.1 of x10-o4-next), for the containment instances
# --------------------------------------------------------------------------

def wide2_member(word, D):
    L = len(word)
    m = counts(word)
    if word.count("T") != 1:
        return False
    pT = word.index("T")
    if m == (L - 3, 1, 1, 1):
        pC, pG = word.index("C"), word.index("G")
        a1, a2 = (pC - pT) % L, (pG - pC) % L
        if 1 <= a1 <= D and 1 <= a2 <= D and a1 + a2 < L:
            return True
        r1, r2 = (pG - pT) % L, (pC - pG) % L
        if 1 <= r1 <= D and 1 <= r2 <= D and r1 + r2 < L:
            return True
    for vec, order in (((L - 4, 2, 1, 1), ("C", "G", "C")),
                       ((L - 4, 1, 2, 1), ("G", "C", "G"))):
        if m != vec:
            continue
        marks = [i for i in range(L) if word[i] in "CG"]
        seq = sorted(marks, key=lambda p: (p - pT) % L)
        letters = tuple(word[p] for p in seq)
        gaps = [(seq[0] - pT) % L, (seq[1] - seq[0]) % L,
                (seq[2] - seq[1]) % L]
        if letters == order and all(151 <= g <= 300 for g in gaps):
            return True
    return False


# --------------------------------------------------------------------------
# [A] constants and exact inequalities
# --------------------------------------------------------------------------

def block_constants():
    for L in (2000, 2001, 3999, 4000, 4001, 8000):
        tauL = Fraction(7, 15 * L)
        tauP = Fraction(98, 225 * L)
        eq(2 * tauL, BETA / L, f"2 tau_L = beta/L at L={L}")
        eq(2 * tauP, BETA * BETA / L, f"2 tau_P = beta^2/L at L={L}")

    c_letter, s_letter = Fraction(7, 15), Fraction(1, 4)
    eq(c_letter ** 2 / (2 * (s_letter + c_letter / 3)), Fraction(98, 365),
       "letter Bernstein coefficient")
    c_pair, s_pair = Fraction(98, 225), 1002
    eq(c_pair ** 2 / (2 * (s_pair + c_pair / 3)), Fraction(2401, 25366800),
       "pair Bernstein coefficient")

    ck(4 + 16 * 2000 < 2 ** 16, "4 + 16 D < 2^16")

    # the displayed exponent domination, on the whole range v >= 3
    for v in (3, 4, 5, 10, 50, 200):
        ck(10 ** 5 * Fraction(2401, 25366800) * (v + 2)
           >= Fraction(7, 10) * (v + 17), f"pair exponent at v={v}")
        ck(10 ** 5 * Fraction(98, 365) * (v + 2)
           >= Fraction(7, 10) * (v + 17), f"letter exponent at v={v}")
    ck(10 ** 5 * Fraction(2401, 25366800) > Fraction(7, 10), "pair slope")
    ck(10 ** 5 * Fraction(98, 365) > Fraction(7, 10), "letter slope")

    # the lag bound of the merged record
    def D_of(L):
        return 1000 if L < 4000 else 2000
    for L in (2000, 2001, 3999, 4000, 4001, 8000):
        ck(D_of(L) <= L // 2, f"D(L) <= L/2 at L={L}")
    eq(D_of(2000), 1000, "D(2000)")
    eq(D_of(3999), 1000, "D(3999)")
    eq(D_of(4000), 2000, "D(4000)")

    # affordability at the merged constant
    ck(125 * 2 ** 205 <= 2 ** 4148, "125*2^205 <= 2^4148")
    ck(125 * 10 ** 18 <= 2 ** 4148, "125*10^18 <= 2^4148")
    ck(125 * 2 ** 210 <= 2 ** 4148, "125*2^210 <= 2^4148")
    ck(2 ** 4148 + 1 <= 2 ** 4149, "2^4148 + 1 <= 2^4149")
    ck(25 * 10 ** 13 <= 2 ** 205, "25*10^13 <= 2^205")
    ck(25 * 2 ** 200 <= 2 ** 205, "25*2^200 <= 2^205")
    ck(25 * 2 ** 205 <= 2 ** 210, "25*2^205 <= 2^210")
    ck(2 ** 4148 >= 10 ** 8 * 4 * 2 ** 29, "guard completeness arithmetic")

    # the obstruction at the shared-verify constant
    C = 2 * 10 ** 15
    ck(2 ** 205 > 14 * 10 ** 12, "2^205 > 1.4e13")
    ck(10 ** 18 > 14 * 10 ** 12, "10^18 > 1.4e13")
    ck(125 * 2 ** 205 > C, "125*2^205 > 2e15")
    ck(125 * 10 ** 18 > C, "125*10^18 > 2e15")
    ck(625 * 10 ** 13 > C, "625*10^13 > 2e15")
    eq(Fraction(625 * 10 ** 13, C), Fraction(25, 8), "sharp ratio 25/8")
    q = (125 * 2 ** 205) // C
    ck(q * C <= 125 * 2 ** 205 < (q + 1) * C, "integer quotient of 125*2^205")
    ck(2 ** 161 <= q < 2 ** 162, "the soundness gap is 2^161.x")
    eq((125 * 10 ** 18) // C, 62500, "completeness gap 62500")
    # the two constants alone already obstruct C, by monotonicity at delta
    ck(2 ** 205 > C and 10 ** 18 > C, "C_0 and c_q alone exceed 2e15")

    # design arithmetic
    eq(24 * 2000 + 1, 48001, "24 D + 1 = 48001")
    eq(2 ** 3, 8, "2^3 = k+1 at k=7 (the minimal s is 3)")
    ck(2 ** 4 >= 8, "s = 4 is admissible")
    eq(5 ** 4, 625, "5^4 = 625")
    eq(5 ** 3, 125, "5^3 = 125")
    eq(5 ** 2, 25, "5^2 = 25 at s' = 3")
    eq(5 ** (3 // 2 + (3 % 2)), 25, "5^ceil(3/2) = 25")

    # u - t <= 5 and v - t <= 8 on a dense grid
    for num in range(12, 161):
        t = Fraction(num, 4)
        ti = max(3, -((-t.numerator) // t.denominator))
        u, v = ti + 4, ti + 7
        ck(u - t <= 5, f"u-t <= 5 at t={t}")
        ck(v - t <= 8, f"v-t <= 8 at t={t}")
        ck(5 ** (-((-(v - t)) // 2)) <= 625, f"5^ceil((v-t)/2) <= 625 at t={t}")


# --------------------------------------------------------------------------
# [B] the read law, literally
# --------------------------------------------------------------------------

def channel(a, y):
    return Fraction(19, 20) if a == y else Fraction(1, 60)


def block_read_law():
    eq(Fraction(19, 20) + 3 * Fraction(1, 60), 1, "channel normalisation")
    eq(Fraction(19, 20) - Fraction(1, 60), BETA, "beta")
    eq(Fraction(1, 60), ALPHA, "alpha")
    for L in (2, 3):
        for S in ("AC", "AA", "ACG", "AAC", "AAA"):
            if len(S) != L:
                continue
            m = counts(S)
            EX = {a: Fraction(0) for a in DNA}
            EZ = {}
            total = Fraction(0)
            for y in itertools.product(DNA, repeat=L):
                q = Fraction(0)
                for r in range(L):
                    term = Fraction(1)
                    for i in range(L):
                        term *= channel(S[(i + r) % L], y[i])
                    q += term
                q /= L
                total += q
                for a in DNA:
                    EX[a] += q * Fraction(y.count(a), L)
                for d in range(1, L):
                    for p in range(L - d):
                        key = (d, y[p], y[p + d])
                        EZ[key] = EZ.get(key, Fraction(0)) + q / (L - d)
            eq(total, 1, f"read law sums to one at S={S}")
            for a in DNA:
                eq(EX[a], ALPHA + BETA * Fraction(m[DNA.index(a)], L),
                   f"E[X_{a}] at S={S}")
            for d in range(1, L):
                for a in DNA:
                    for c in DNA:
                        N = pair_count(S, d, a, c)
                        mu = (ALPHA * ALPHA * L
                              + ALPHA * BETA * (m[DNA.index(a)] + m[DNA.index(c)])
                              + BETA * BETA * N) / L
                        eq(EZ.get((d, a, c), Fraction(0)), mu,
                           f"E[Z_{d}^{a}{c}] at S={S}")


# --------------------------------------------------------------------------
# [C] exhaustive census of ADM on exact counts
# --------------------------------------------------------------------------

def census_once(alphabet, L, D):
    for w in ("".join(t) for t in itertools.product(alphabet, repeat=L)):
        truth = rot_class(w)
        cls = adm(w, D, alphabet)
        if cls:
            eq(len(cls), 1, "candidate class is single")
            eq(next(iter(cls)), truth, f"soundness at {w}, D={D}")
        if in_hadm(w, D, alphabet):
            eq(cls, {truth}, f"completeness at {w}, D={D}")
        mut = adm(w, D, alphabet, antipodal_twice=True)
        if L % 2 == 0 and D == L // 2 and mut != cls:
            yield True
        else:
            yield False


def block_census(long_mode):
    plan = [("AC", 8), ("ACGT", 5)]
    if long_mode:
        plan = [("AC", 9), ("ACGT", 6)]
    caught = 0
    for alphabet, Lmax in plan:
        for L in range(2, Lmax + 1):
            for D in range(1, L // 2 + 1):
                for hit in census_once(alphabet, L, D):
                    caught += hit
    ck(caught > 0, "the twice-antipodal mutant fails somewhere (non-vacuity)")


# --------------------------------------------------------------------------
# [D] real-scale instances
# --------------------------------------------------------------------------

def block_real_scale():
    L = 2000
    S = "T" + "A" * 999 + "C" + "A" * 999
    ck(in_hadm(S, 1000), "antipodal word in H_adm(1000)")
    eq(adm(S, 1000), {rot_class(S)}, "antipodal word decoded once")
    ck(adm(S, 1000, antipodal_twice=True) != {rot_class(S)},
       "twice-antipodal rule fails at L = 2000")

    L = 4000
    T = ["A"] * L
    T[0], T[1500], T[3000] = "T", "C", "G"
    T = "".join(T)
    ck(in_hadm(T, 2000), "boundary word in H_adm(2000)")
    ck(not in_hadm(T, 1000), "boundary word not in H_adm(1000)")
    ck(wide2_member(T, 2000), "boundary word in WIDE2")

    for L in (2000, 4000):
        D = 1000 if L < 4000 else 2000
        W = ["A"] * L
        W[0], W[500], W[900], W[1200] = "T", "C", "C", "G"
        W = "".join(W)
        ck(in_hadm(W, D), f"strictness witness in H_adm at L={L}")
        ck(not wide2_member(W, D), f"strictness witness not in WIDE2 at L={L}")
        eq(adm(W, D), {rot_class(W)}, f"strictness witness decoded at L={L}")

    # H_adm is a proper subset of H_10: a primitive word outside H_adm
    for L, D in ((3999, 1000), (4005, 2000)):
        F = ["A"] * L
        F[0], F[D + 1], F[D + 2] = "T", "C", "G"
        F = "".join(F)
        ck(primitive(F), f"far-marker word primitive at L={L}")
        ck(not in_hadm(F, D), f"far-marker word excluded at L={L}")

    # the m = 3 reflected-triangle homometry at L = 2000
    L = 2000
    P, Q = {0, 151, 451}, {0, 300, 451}
    eq(sorted({(q - p) % L for p in P for q in P if q != p}),
       sorted({(q - p) % L for p in Q for q in Q if q != p}),
       "the directed T-T distance multisets agree")
    for d in range(1, L):
        nP = sum(1 for p in P if (p + d) % L in P)
        nQ = sum(1 for p in Q if (p + d) % L in Q)
        eq(nP, nQ, f"T-T counts at d={d}")
        tableP = {("T", "T"): nP, ("T", "A"): 3 - nP,
                  ("A", "T"): 3 - nP, ("A", "A"): L - 6 + nP}
        tableQ = {("T", "T"): nQ, ("T", "A"): 3 - nQ,
                  ("A", "T"): 3 - nQ, ("A", "A"): L - 6 + nQ}
        eq(tableP, tableQ, f"all 16 pairs at d={d}")
        eq(sum(tableP.values()), L, f"counts sum to L at d={d}")
    # spot-check the derivation against brute force
    SP = "".join("T" if i in P else "A" for i in range(L))
    SQ = "".join("T" if i in Q else "A" for i in range(L))
    for d in (1, 2, 150, 151, 300, 451, 500, 1000, 1999):
        for a in "TA":
            for c in "TA":
                eq(pair_count(SP, d, a, c), pair_count(SQ, d, a, c),
                   f"brute-force pair {a}{c} at d={d}")
    ck(rot_class(SP) != rot_class(SQ), "the two classes differ")
    ck(SP != SQ, "the two words differ")


# --------------------------------------------------------------------------
# [E] selector arithmetic
# --------------------------------------------------------------------------

def block_selector():
    k, s = 7, 4
    ck(2 ** s >= k + 1, "2^s >= k+1")
    for num in range(12, 161):
        t = Fraction(num, 4)
        ti = max(3, -((-t.numerator) // t.denominator))
        u = ti + s
        ck(Fraction(k + 1, 2 ** u) <= Fraction(1, 2) ** t if t.denominator == 1
           else u >= t + s, f"union budget at t={t}")
        ck(u - t <= 5, f"u-t <= 5 at t={t}")
        ck(Fraction(8, 2 ** u) <= Fraction(1, 2) ** ti, f"exact budget at t={t}")
    ck(125 * 2 ** 205 <= 2 ** 4148, "affordable C_0")
    ck(125 * 10 ** 18 <= 2 ** 4148, "affordable c_q")
    eq(2 ** 4149, 2 ** 4148 + 2 ** 4148, "final constant")
    C = 2 * 10 ** 15
    ck(125 * 2 ** 205 > C, "obstructed at 2e15")
    eq(Fraction(625 * 10 ** 13, C), Fraction(25, 8), "ratio 25/8")
    # N* monotonicity: the branch constant alone cannot fit C = 2e15
    ck(2 ** 205 > C, "C_0 alone exceeds 2e15")


# --------------------------------------------------------------------------
# [F] exact statement pins
# --------------------------------------------------------------------------

NOTE = "x10-o4-adm-506.md"


def normalise(text):
    return " ".join(text.split())


STATEMENT_PINS = (
    # (name, exact normalised statement, required occurrences)
    ("D-convention",
     "`D = D(L) = 1000` for `2000 <= L < 4000` and `2000` for `L >= 4000`", 1),
    ("family",
     "k = |F| = 7 at L >= 2000, s = 4 (2^s >= k+1), u = ti + 4.", 1),
    ("selector-constants",
     "`C_0^comp = 2^4148`, `C = 2^4149` unchanged", 1),
    ("NqG",
     "`N_q^G = 2^29 L(u+3+b) <= 10^18 N*`", 1),
    ("cq-C0",
     "`c_q = 10^18` and `C_0 = 2^205` (integer `u`) / `2^210` (general `delta`)", 1),
    ("tag-registration",
     "registers at the free tag `21` as `ADMG_u`", 1),
    ("slice-theorem",
     "Pr[ ADMG_u returns a VERIFY^{ADMG}_u-accepted (g,x) with g not a rotation of S ] <= 2^-v.", 1),
    ("C0-form",
     "Moreover `n >= 2^205 N*(L,L,2^-u)` implies the same with `2^-u` on the right", 1),
    ("sharp-gate",
     "For every `S in C_506(L)` and every `n >= 10^13 N*(L,L,2^-v)`", 1),
    ("obstruction-1", "`125 * 2^205 > 2 x 10^15`", 3),
    ("obstruction-2", "`125 * 10^18 = 1.25 x 10^20 > 2 x 10^15`", 2),
    ("obstruction-3", "`625 * 10^13 = 6.25 x 10^15 > 2 x 10^15`", 1),
    ("budget",
     "`(k+1) 2^-u <= 16 * 2^{-(ti+4)} = 2^-ti <= delta`", 1),
    ("antipodal-repair", "the antipodal position counted once", 2),
    ("m3-repair", "`m = 3` only for the repeated-anchor ambiguity", 1),
    ("proper-subset", "`H_adm(D)` is a proper subset of `H_10`", 1),
    ("work", "at most `48001 nL + W_guard(n,L)` on a well-formed payload", 1),
    ("keep-open", "O4 stays **OPEN**", 2),
)

MUTATIONS = (
    ("slice-bound", "rotation of S ] <= 2^-v.", "rotation of S ] <= 2^-u."),
    ("all-truths", "For every `S in C_506(L)` and every `n >= 10^13",
     "For some `S in C_506(L)` and every `n >= 10^13"),
    ("sharp-gate-exponent", "For every `S in C_506(L)` and every `n >= 10^13 N*(L,L,2^-v)`:",
     "For every `S in C_506(L)` and every `n >= 10^13 N*(L,L,2^-u)`:"),
    ("obstruction-sign", "`125 * 2^205 > 2 x 10^15`",
     "`125 * 2^205 < 2 x 10^15`"),
    ("work-value", "`48001 nL + W_guard(n,L)`", "`48000 nL + W_guard(n,L)`"),
    ("m3", "`m = 3` only", "`m >= 3` only"),
    ("C0-exponent", "`C_0 = 2^205`", "`C_0 = 2^204`"),
    ("family-k", "k = |F| = 7 at L >= 2000", "k = |F| = 8 at L >= 2000"),
    ("family-s", "s = 4 (2^s >= k+1)", "s = 5 (2^s >= k+1)"),
    ("D-cutoff", "`D = D(L) = 1000` for `2000 <= L < 4000`",
     "`D = D(L) = 1000` for `2000 <= L < 4001`"),
    ("final-C", "`C_0^comp = 2^4148`, `C = 2^4149` unchanged",
     "`C_0^comp = 2^4148`, `C = 2^4150` unchanged"),
    ("C0-comp", "`C_0^comp = 2^4148`, `C = 2^4149` unchanged",
     "`C_0^comp = 2^4147`, `C = 2^4149` unchanged"),
    ("tag", "registers at the free tag `21` as `ADMG_u`",
     "registers at the free tag `22` as `ADMG_u`"),
    ("keep-open", "O4 stays **OPEN**", "O4 is **CLOSED**"),
)


def pin_statements(text):
    norm = normalise(text)
    for name, statement, count in STATEMENT_PINS:
        eq(norm.count(statement), count, f"pin {name}: occurrence count")
    return norm


def block_pins(text):
    norm = pin_statements(text)
    caught = 0
    for name, old, new in MUTATIONS:
        ck(old in norm, f"mutation site present: {name}")
        mutated = norm.replace(old, new, 1)
        ck(mutated != norm, f"mutation non-vacuous: {name}")
        try:
            pin_statements(mutated)
        except AssertionError:
            caught += 1
            continue
        raise AssertionError(f"mutation survived: {name}")
    eq(caught, len(MUTATIONS), "every statement mutation is caught")


# --------------------------------------------------------------------------
# [G] the gap-map entry
# --------------------------------------------------------------------------

def block_gap_map(path):
    text = normalise(path.read_text(encoding="utf-8"))
    e22 = text.index("ENTRY E22")
    e22_end = text.index("ENTRY E23")
    entry = text[e22:e22_end]
    ck("LABEL: OPEN" in entry, "E22 is OPEN")
    o4 = text.index("### O4.")
    rest = text[o4:]
    ck("**OPEN**" in rest, "O4 entry mentions OPEN")
    para_start = rest.index("Progress, not a closure (2026-12-21, O4 `ADM`-composition packet; unaudited)")
    para_end = rest.index("**Independent audit (2026-12-21, O4 `ADM`-composition audit).**", para_start)
    para = rest[para_start:para_end]
    ck("unaudited" in para, "the progress paragraph is labelled unaudited")
    ck("O4 stays **OPEN**" in para, "the paragraph keeps O4 OPEN")
    ck("E22 stays **OPEN**" in para, "the paragraph keeps E22 OPEN")
    ck("no leaf is upgraded" in para, "the paragraph upgrades no leaf")
    ck("milestone 2 is not complete" in para, "the paragraph does not complete M2")
    for upgrade in ("**PASS**", "PROVED-AUDITED", "**CLOSED**"):
        ck(upgrade not in para, f"no label upgrade {upgrade!r} in the paragraph")
    ck("254963" in para, "the measured default check count is quoted")
    ck("1895521" in para, "the measured --long check count is quoted")


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------

def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--long", action="store_true")
    ap.add_argument("--quick", action="store_true")
    args = ap.parse_args(argv)
    here = Path(__file__).resolve().parent

    block_constants()
    block_read_law()
    block_census(args.long)
    block_real_scale()
    block_selector()
    if not args.quick:
        text = (here / NOTE).read_text(encoding="utf-8")
        block_pins(text)
        block_gap_map(here / "m2-gap-map-506.md")
        # the total is pinned per mode (the pin itself is the last check)
        eq(CHECKS, TOTALS[args.long] - 1, "pinned total")

    print(f"OK: {CHECKS} exact checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
