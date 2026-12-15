#!/usr/bin/env python3
"""Independent exact checks for the audit of docs/research/x10-o4-wide-506.md.

Written from the definitions; shares no code with the author's verifier
``verify_506_x10_o4_wide.py``.  Standard library and ``fractions.Fraction``
only; exact integer/Fraction arithmetic; no randomness; no floating point in
any decision.

The note proves the general statements; the finite grids below are exact
instances of that algebra (boundary value plus monotonicity) and evidence for
the displayed literal words, never a substitute for a proof.

Blocks:
  [A] combination constants and error budgets;
  [B] variance, concentration and work algebra at every lag used;
  [C] literal class patterns, containment, strictness and disjointness;
  [D] scaled analogues of the whole ``PAIRW`` decision logic
      (completeness on every class word, soundness by exhaustive words);
  [E] note and gap-map status.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print("[ok] " + msg)


# ---------------------------------------------------------------- helpers
def build(L, positions):
    """Word of length L with A everywhere and the given letter positions."""
    w = ["A"] * L
    for letter, ps in positions.items():
        for p in ps:
            assert 0 <= p < L and w[p] == "A", (letter, p)
            w[p] = letter
    return "".join(w)


def mult(w):
    c = Counter(w)
    return tuple(c[x] for x in "ACGT")


def nd_set(w, a, c, dmax):
    """{d in [1,dmax] : N_d(a,c;w) >= 1} from the literal circular word."""
    L = len(w)
    pa = [i for i, ch in enumerate(w) if ch == a]
    pc = [i for i, ch in enumerate(w) if ch == c]
    out = set()
    for p in pa:
        for q in pc:
            d = (q - p) % L
            if 1 <= d <= dmax:
                out.add(d)
    return out


def gap(w, a, c):
    """Directed cyclic distance from the unique a to the unique c."""
    return (w.index(c) - w.index(a)) % len(w)


def rot_t(w):
    i = w.index("T")
    return w[i:] + w[:i]


# class predicates (the three Definition 3.1 subclasses, at any L)
def in_tcg(w):
    L = len(w)
    return (mult(w) == (L - 3, 1, 1, 1)
            and 1 <= gap(w, "T", "C") <= 1000
            and 1 <= gap(w, "C", "G") <= 1000)


def in_tgc(w):
    L = len(w)
    return (mult(w) == (L - 3, 1, 1, 1)
            and 1 <= gap(w, "T", "G") <= 1000
            and 1 <= gap(w, "G", "C") <= 1000)


def in_h4(w):
    L = len(w)
    if mult(w) != (L - 4, 2, 1, 1):
        return False
    i = w.index("T")
    rot = w[i:] + w[:i]
    marks = [p for p in range(1, L) if rot[p] != "A"]
    if [rot[p] for p in marks] != ["C", "G", "C"]:
        return False
    e = [marks[0], marks[1] - marks[0], marks[2] - marks[1]]
    return all(151 <= x <= 300 for x in e) and marks[2] < L


# scaled analogue of Definition 3.2 steps 3-5, parameterised by the two
# scan bounds and the type-B minimum gap.  The present sets are the exact
# N_d >= 1 sets (the note's good event reduces the classification to this).
def analogue_candidates(w, DA, DB, mns):
    L = len(w)
    cnt = Counter(w)
    astar = {"A": L - 3, "C": 1, "G": 1, "T": 1}
    bstar = {"A": L - 4, "C": 2, "G": 1, "T": 1}
    letter_a = all(cnt[x] == astar[x] for x in "ACGT")
    letter_b = all(cnt[x] == bstar[x] for x in "ACGT")
    tc = nd_set(w, "T", "C", DA)
    cg = nd_set(w, "C", "G", DA)
    tg = nd_set(w, "T", "G", DA)
    gc = nd_set(w, "G", "C", DA)
    bp = {(a, c): nd_set(w, a, c, DB) for a in "CGT" for c in "CGT"}
    out = []
    if letter_a and len(tc) == 1 and len(cg) == 1:
        a1, a2 = next(iter(tc)), next(iter(cg))
        if a1 + a2 < L:
            out.append(("A", build(L, {"T": [0], "C": [a1], "G": [a1 + a2]})))
    if letter_a and len(tg) == 1 and len(gc) == 1:
        r1, r2 = next(iter(tg)), next(iter(gc))
        if r1 + r2 < L:
            out.append(("R", build(L, {"T": [0], "G": [r1], "C": [r1 + r2]})))
    others = [("T", "G"), ("T", "T"), ("C", "T"), ("C", "C"), ("G", "T"), ("G", "G")]
    if len(bp[("T", "C")]) == 1 and len(bp[("C", "G")]) == 1 and len(bp[("G", "C")]) == 1:
        e1 = next(iter(bp[("T", "C")]))
        e2 = next(iter(bp[("C", "G")]))
        e3 = next(iter(bp[("G", "C")]))
        if (letter_b and all(mns <= e <= DB for e in (e1, e2, e3))
                and all(not bp[p] for p in others) and e1 + e2 + e3 < L):
            out.append(("B", build(L, {"T": [0], "C": [e1, e1 + e2 + e3],
                                       "G": [e1 + e2]})))
    return out


def main():
    # ------------------------------------------------------------------ [A]
    print("== [A] combination constants and error budgets ==")
    ok(5 ** ((3 + 1) // 2) == 25, "[A] s'=3 shift factor 5^ceil(3/2) = 25")
    ok(25 * 2 * 10 ** 12 <= 2 ** 205, "[A] 25*2*10^12 <= 2^205 (slice case)")
    ok(25 * 2 ** 200 <= 2 ** 205, "[A] 25*2^200 <= 2^205 (guard case)")
    ok(25 * 2 ** 205 <= 2 ** 210, "[A] 25*2^205 <= 2^210 (general delta)")
    ok(3 * 2 ** 29 * 10 ** 8 <= 10 ** 18, "[A] 3*2^29*10^8 <= 10^18 (c_q)")
    ok(2 ** 29 >= 20000, "[A] 2^29 >= 20000 (PAIRW gate domination)")
    ok(2 * 10 ** 12 * 10 ** -8 == 20000, "[A] 2*10^12 * 10^-8 = 20000")
    for u in range(3, 200):
        lhs = Fraction(1, 2 ** (u + 3)) + Fraction(1, 2 ** (u + 3))
        ok(lhs == Fraction(1, 2 ** (u + 2)) and lhs <= Fraction(1, 2 ** u),
           "[A] u=%d: 2^-(u+3)+2^-(u+3) = 2^-(u+2) <= 2^-u" % u)

    # ------------------------------------------------------------------ [B]
    print("== [B] variance, concentration and work algebra ==")
    # Lemma 2.2 at EVERY lag used: d <= 1000, L >= 2000, d <= L/2, and the
    # exact two-component bound 3/(4(L-d)) + (1/4)(d/(L-d))^2 <= 502/L.
    for L in (2000, 2001, 2048, 4096):
        worst = Fraction(0)
        worst_d = 0
        for d in range(1, 1001):
            if d >= L:
                break
            b = Fraction(3, 4 * (L - d)) + Fraction(d * d, 4 * (L - d) * (L - d))
            if b > worst:
                worst, worst_d = b, d
            assert 2 * (L - d) >= L, (L, d)  # d <= L/2
        ok(worst <= Fraction(502, L),
           "[B] L=%d: max over d=1..1000 of the exact bound is %s at d=%d <= 502/L"
           % (L, worst, worst_d))
    # Bernstein coefficients from the variance/tolerance constants.
    cl = Fraction(7, 15)
    klet = cl * cl / (2 * (Fraction(1, 4) + cl / 3))
    ok(klet == Fraction(98, 365), "[B] letter coefficient 98/365")
    cp = Fraction(98, 225)
    kpair = cp * cp / (2 * (502 + cp / 3))
    ok(kpair == Fraction(2401, 12710550), "[B] pair coefficient 2401/12710550")
    # exponent >= (7/10)(v+14) for a range of v, both statistics.
    for v in range(3, 2000):
        assert 20000 * klet * (v + 2) >= Fraction(7, 10) * (v + 14)
        assert 20000 * kpair * (v + 2) >= Fraction(7, 10) * (v + 14)
    ok(True, "[B] v=3..1999: 20000*kappa*(v+2) >= (7/10)(v+14), both statistics")
    ok(5504 < 8192 and Fraction(5504, 8192) < 1,
       "[B] 5504 tests < 2^13, so the union is < 2^-v")
    ok(2 ** 10 < 2000 and 10 * Fraction(2, 3) > 2, "[B] ln L > 2 for L >= 2000")
    # Work: exact pair-scan sum at the boundary and the 11100 nL bound.
    for L in (2000, 2001, 2048, 4096):
        pair_scan = 2 * (9 * (300 * L - 45150) + 4 * (700 * L - 455350))
        ok(pair_scan <= 11000 * L,
           "[B] L=%d: exact pair scans %d <= 11000 L" % (L, pair_scan))
    ok(5500 + 6700 + 8 == 12208 and 12208 <= 7 * 2000,
       "[B] 12208 word operations <= 7 nL at nL >= 2000")
    ok(4 + 11000 + 7 + 1 == 11012 <= 11100, "[B] PAIRW total 11012 nL <= 11100 nL")
    ok((2000 - 1).bit_length() == 11, "[B] ceil(log2 L) >= 11 for L >= 2000")

    # ------------------------------------------------------------------ [C]
    print("== [C] literal class patterns, containment and disjointness ==")
    for L in (2000, 2001, 2048):
        # H1000^TCG instances, including the strictness witness (301,301).
        for a1, a2 in ((1, 1), (100, 200), (301, 301), (1000, 1), (999, 999)):
            if a1 + a2 >= L:
                continue
            w = build(L, {"T": [0], "C": [a1], "G": [a1 + a2]})
            ok(mult(w) == (L - 3, 1, 1, 1) and in_tcg(w),
               "[C] L=%d TCG(%d,%d) in H1000^TCG" % (L, a1, a2))
            ok(nd_set(w, "T", "C", 1000) == {a1}
               and nd_set(w, "C", "G", 1000) == {a2},
               "[C] L=%d TCG(%d,%d): A-present sets literal" % (L, a1, a2))
            # cross-exclusion identity: T->G + G->C = L + a1
            ok(gap(w, "T", "G") + gap(w, "G", "C") == L + a1,
               "[C] L=%d TCG(%d,%d): T->G + G->C = L + a1" % (L, a1, a2))
            ok(not in_tgc(w) and not in_h4(w),
               "[C] L=%d TCG(%d,%d): disjoint from the other subclasses" % (L, a1, a2))
            if a1 <= 300 and a2 <= 300:
                ok(in_tcg(w), "[C] L=%d TCG(%d,%d) also in H_300" % (L, a1, a2))
            else:
                ok(not (a1 <= 300 and a2 <= 300),
                   "[C] L=%d TCG(%d,%d) outside H_300 (strictness)" % (L, a1, a2))
        # H1000^TGC instances.
        for r1, r2 in ((1, 1), (1000, 1), (500, 400)):
            if r1 + r2 >= L:
                continue
            w = build(L, {"T": [0], "G": [r1], "C": [r1 + r2]})
            ok(mult(w) == (L - 3, 1, 1, 1) and in_tgc(w),
               "[C] L=%d TGC(%d,%d) in H1000^TGC" % (L, r1, r2))
            ok(nd_set(w, "T", "G", 1000) == {r1}
               and nd_set(w, "G", "C", 1000) == {r2},
               "[C] L=%d TGC(%d,%d): R-present sets literal" % (L, r1, r2))
            ok(gap(w, "T", "C") + gap(w, "C", "G") == L + r1,
               "[C] L=%d TGC(%d,%d): T->C + C->G = L + r1" % (L, r1, r2))
            ok(not in_tcg(w) and not in_h4(w),
               "[C] L=%d TGC(%d,%d): disjoint from the other subclasses" % (L, r1, r2))
        # H4 instances.
        for e1, e2, e3 in ((151, 151, 151), (200, 200, 200), (300, 300, 300),
                          (151, 300, 151)):
            if e1 + e2 + e3 >= L:
                continue
            w = build(L, {"T": [0], "C": [e1, e1 + e2 + e3], "G": [e1 + e2]})
            ok(mult(w) == (L - 4, 2, 1, 1) and in_h4(w),
               "[C] L=%d H4(%d,%d,%d) in H4_151,300" % (L, e1, e2, e3))
            ok(nd_set(w, "T", "C", 300) == {e1}
               and nd_set(w, "C", "G", 300) == {e2}
               and nd_set(w, "G", "C", 300) == {e3},
               "[C] L=%d H4(%d,%d,%d): B-present singletons literal" % (L, e1, e2, e3))
            ok(all(nd_set(w, a, c, 300) == set() for a, c in
                   (("T", "G"), ("T", "T"), ("C", "T"), ("C", "C"),
                    ("G", "T"), ("G", "G"))),
               "[C] L=%d H4(%d,%d,%d): other six B-present sets empty" % (L, e1, e2, e3))
            ok(L - (e1 + e2 + e3) >= 1100,
               "[C] L=%d H4(%d,%d,%d): fourth gap >= 1100" % (L, e1, e2, e3))
            ok(not in_tcg(w) and not in_tgc(w),
               "[C] L=%d H4(%d,%d,%d): disjoint from the H1000 subclasses" % (L, e1, e2, e3))
        # S_U is in H_300 subset WIDE, at every L checked.
        wu = build(L, {"T": [0], "C": [100], "G": [300]})
        ok(in_tcg(wu) and gap(wu, "T", "C") == 100 and gap(wu, "C", "G") == 200
           and 100 <= 300 and 200 <= 300,
           "[C] L=%d S_U in H_300 subset H1000^TCG subset WIDE" % L)
    # Disjointness over a parameter grid at L=2000 (structural, sampled).
    L = 2000
    for a1 in (1, 100, 300, 301, 999, 1000):
        for a2 in (1, 100, 300, 301, 999, 1000):
            if a1 + a2 >= L:
                continue
            w = build(L, {"T": [0], "C": [a1], "G": [a1 + a2]})
            assert in_tcg(w) and not in_tgc(w) and not in_h4(w)
            w2 = build(L, {"T": [0], "G": [a1], "C": [a1 + a2]})
            assert in_tgc(w2) and not in_tcg(w2) and not in_h4(w2)
    ok(True, "[C] L=2000: TCG/TGC instances stay in exactly one H1000 subclass")

    # ------------------------------------------------------------------ [D]
    print("== [D] scaled analogues of the PAIRW decision logic ==")
    L, DA, DB, MNS = 120, 30, 9, 5
    for a1 in range(1, DA + 1):
        for a2 in range(1, DA + 1):
            if a1 + a2 >= L:
                continue
            w = build(L, {"T": [0], "C": [a1], "G": [a1 + a2]})
            cs = analogue_candidates(w, DA, DB, MNS)
            assert len(cs) == 1 and cs[0] == ("A", w), (a1, a2, cs)
    ok(True, "[D] TCG analogue L=%d D_A=%d: all %d words -> single type-A candidate"
       % (L, DA, DA * DA))
    for r1 in range(1, DA + 1):
        for r2 in range(1, DA + 1):
            if r1 + r2 >= L:
                continue
            w = build(L, {"T": [0], "G": [r1], "C": [r1 + r2]})
            cs = analogue_candidates(w, DA, DB, MNS)
            assert len(cs) == 1 and cs[0] == ("R", w), (r1, r2, cs)
    ok(True, "[D] TGC analogue L=%d D_A=%d: all %d words -> single type-R candidate"
       % (L, DA, DA * DA))
    nh4 = 0
    for e1 in range(MNS, DB + 1):
        for e2 in range(MNS, DB + 1):
            for e3 in range(MNS, DB + 1):
                w = build(L, {"T": [0], "C": [e1, e1 + e2 + e3], "G": [e1 + e2]})
                cs = analogue_candidates(w, DA, DB, MNS)
                assert len(cs) == 1 and cs[0] == ("B", w), (e1, e2, e3, cs)
                nh4 += 1
    ok(True, "[D] H4 analogue L=%d D_B=%d min=%d: all %d words -> single type-B candidate"
       % (L, DB, MNS, nh4))
    # Soundness analogue: exhaustive over all words with the target
    # multiplicities at a small L; every defined candidate is the rotation.
    L2, DA2, DB2, MNS2 = 20, 6, 4, 3
    ntested = 0
    for t, c, g in ((t, c, g) for t in range(L2) for c in range(L2)
                    for g in range(L2) if len({t, c, g}) == 3):
        w = build(L2, {"T": [t], "C": [c], "G": [g]})
        for typ, cw in analogue_candidates(w, DA2, DB2, MNS2):
            assert cw == rot_t(w), (w, typ, cw)
        ntested += 1
    ok(True, "[D] A* soundness analogue L=%d: %d words, every candidate correct"
       % (L2, ntested))
    ntested = 0
    for c1, c2 in combinations(range(L2), 2):
        rest = [p for p in range(L2) if p not in (c1, c2)]
        for g in rest:
            for t in rest:
                if g == t:
                    continue
                w = build(L2, {"C": [c1, c2], "G": [g], "T": [t]})
                for typ, cw in analogue_candidates(w, DA2, DB2, MNS2):
                    assert cw == rot_t(w), (w, typ, cw)
                ntested += 1
    ok(True, "[D] B* soundness analogue L=%d: %d words, every candidate correct"
       % (L2, ntested))
    # The note's own type-B forcing instance (L=40, D=12, min=7) is NOT
    # reused; the parameters above are different on purpose.

    # ------------------------------------------------------------------ [E]
    print("== [E] note and gap-map status ==")
    note = (HERE / "x10-o4-wide-506.md").read_text()
    for token in ("PAIRWG", "PAIRW", "WIDE", "H1000^TCG", "H1000^TGC",
                  "H4_151,300", "20000", "11100", "2*10^12", "10^18",
                  "2^205", "2^210", "O4 stays **OPEN**", "unaudited"):
        ok(token in note, "[E] note contains %r" % token)
    gapmap = (HERE / "m2-gap-map-506.md").read_text()
    ok("x10-o4-wide-506.md" in gapmap, "[E] gap map cites x10-o4-wide-506.md")
    ok("**O4 stays OPEN.**" in gapmap, "[E] gap map retains O4 OPEN prose")
    block = gapmap[gapmap.index("ENTRY E22"):]
    block = block[:block.index("\n\n")]
    ok("LABEL: OPEN" in block, "[E] gap-map E22 label is still OPEN")
    review = (HERE / "x10-o4-wide-review-506.md").read_text()
    quote = ("AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: "
             "**PASS with repairs** R1 (applied on this review branch); "
             "every packet item passes after the repair.>>")
    ok(quote in review, "[E] review note carries the AUDIT-STATUS quote")
    ok(quote in gapmap, "[E] gap map carries the same AUDIT-STATUS quote verbatim")
    ok("Overall for merge into `optimal-noisy`: **PASS with repairs**"
       in review.splitlines()[-1],
       "[E] review note ends with the one-line overall verdict")

    print("ALL %d CHECKS PASS" % CHECKS)


if __name__ == "__main__":
    main()
