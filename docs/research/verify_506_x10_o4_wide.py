#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o4-wide-506.md (#506 milestone 2).

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.

Blocks:
  [A] combination constants (N* exponent shifts, gate constants,
      error-budget algebra);
  [B] variance/concentration/work arithmetic (cross-multiplied forms,
      Bernstein coefficients, affine comparisons, test counts);
  [C] literal class patterns at L=2000 (multiplicities, gaps, exact
      N_d present sets over scanned ranges), the scaled type-B
      forcing enumeration, and cross-order exclusion instances;
  [D] note-text and gap-map status checks.

Finite grids are instances of algebra proved in the note (boundary
value plus monotonicity/slope); they are not substitutes for the
proofs, and no imported theorem is re-proved here.
"""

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


def word_from_positions(L, pos):
    """pos: dict letter -> list of positions; A fills the rest."""
    w = ["A"] * L
    for letter, ps in pos.items():
        for p in ps:
            assert w[p] == "A"
            w[p] = letter
    return "".join(w)


def nd_present(word, a, c, dmax):
    """Set of d in [1,dmax] with N_d(a,c) >= 1, from literal word."""
    L = len(word)
    pa = [i for i, ch in enumerate(word) if ch == a]
    pc = [i for i, ch in enumerate(word) if ch == c]
    out = set()
    for p in pa:
        for q in pc:
            d = (q - p) % L
            if 1 <= d <= dmax:
                out.add(d)
    return out


def positions_from_T(word):
    """Marker positions relative to the unique T (T at 0 rotation)."""
    L = len(word)
    t = word.index("T")
    rot = word[t:] + word[:t]
    return rot


def main():
    # ------------------------------------------------------------------ [A]
    print("== [A] combination constants ==")
    ok(5 ** ((3 + 1) // 2) == 25, "[A] 5^ceil(3/2) = 25 (s'=3 shift factor)")
    # slice-case domination for PAIRW: 25 * 2*10^12 <= 2^205
    ok(25 * 2 * 10**12 == 5 * 10**13 and 25 * 2 * 10**12 <= 2**205,
       "[A] 25*2*10^12 = 5*10^13 <= 2^205 (slice case constant)")
    ok(2**200 > 10**60, "[A] 2^200 > 10^60 (crude domination chain)")
    ok(25 * 2**200 <= 2**205, "[A] 25*2^200 <= 2^205 (guard case)")
    ok(25 * 2**205 <= 2**210, "[A] 25*2^205 <= 2^210 (general-delta C_0)")
    ok(3 * 2**29 * 10**8 == 161061273600000000,
       "[A] 3*2^29*10^8 exact value")
    ok(3 * 2**29 * 10**8 <= 10**18, "[A] 3*2^29*10^8 <= 10^18 (c_q)")
    ok(2**29 >= 20000, "[A] 2^29 >= 20000 (PAIRW gate domination factor)")
    for u in list(range(3, 60)) + [100, 500, 1000]:
        lhs = Fraction(1, 2**(u + 3)) + Fraction(1, 2**(u + 3))
        ok(lhs == Fraction(1, 2**(u + 2)) and lhs <= Fraction(1, 2**u),
           "[A] budget u=%d: 2^-(u+3)+2^-(u+3) = 2^-(u+2) <= 2^-u" % u)

    # ------------------------------------------------------------------ [B]
    print("== [B] variance / concentration / work arithmetic ==")
    # Lemma 2.2 algebra, cross-multiplied exact forms.
    # Conditional: 3/(4(L-d)) <= 3/(2L)  iff  2(L-d) >= L (for d <= L/2).
    for L, d in [(2000, 1), (2000, 300), (2000, 999), (2000, 1000),
                 (2001, 1000), (2048, 1000), (4096, 1000), (10007, 1000)]:
        ok(2 * (L - d) >= L and d <= L // 2,
           "[B] L=%d d=%d: 2(L-d) >= L" % (L, d))
    ok(all(2 * (L - d) >= L for L in [2000, 2001, 2048, 4096]
           for d in range(1, 1001) if d <= L // 2),
       "[B] 2(L-d) >= L for all d <= L/2 on grid")
    # Start: (1/4)(1000/(L/2))^2 = 10^6/L^2 <= 500/L iff 10^6 <= 500 L.
    for L in [2000, 2001, 2048, 4096, 10**6]:
        ok(Fraction(10**6, L * L) <= Fraction(500, L) and L >= 2000,
           "[B] 10^6/L^2 <= 500/L at L=%d (iff 10^6 <= 500L)" % L)
    ok(Fraction(3, 2) + 500 == Fraction(1003, 2) and Fraction(1003, 2) <= 502,
       "[B] total pair variance constant 501.5 <= 502")
    # Bernstein coefficients recomputed exactly.
    cl = Fraction(7, 15)
    kap_let = cl * cl / (2 * (Fraction(1, 4) + cl / 3))
    ok(kap_let == Fraction(98, 365), "[B] letter coefficient = 98/365")
    cp = Fraction(98, 225)
    kap_pair = cp * cp / (2 * (502 + cp / 3))
    ok(kap_pair == Fraction(2401, 12710550),
       "[B] pair coefficient (s=502) = 2401/12710550")
    # Affine comparisons against (7/10)(v+14) at K=20000:
    # value at v=3 and positive slope (both exact).
    ok(20000 * kap_let * 5 >= Fraction(7, 10) * 17 and 20000 * kap_let > Fraction(7, 10),
       "[B] letters: exponent >= (7/10)(v+14) (value at v=3 + slope)")
    ok(20000 * kap_pair * 5 == Fraction(4802000, 254211)
       and 20000 * kap_pair * 5 >= Fraction(119, 10),
       "[B] pairs: exponent at v=3 is 4802000/254211 >= 119/10")
    ok(20000 * kap_pair == Fraction(960400, 254211)
       and 20000 * kap_pair > Fraction(7, 10),
       "[B] pairs: slope 960400/254211 > 7/10")
    ok(48020000 >= 119 * 254211 and 9604000 > 7 * 254211,
       "[B] pair affine cross-multiplications")
    # Test counts and union budget.
    ok(9 * 300 + 4 * 700 == 5500, "[B] distinct pair statistics = 5500")
    ok(5500 + 4 == 5504 and 5504 < 8192 == 2**13,
       "[B] 5504 tests < 2^13 (union budget)")
    ok(Fraction(5504, 8192) < 1, "[B] 5504/8192 < 1")
    # ln L > 2 ingredients (imported bracket 2/3 < ln2): exact integers.
    ok(2**10 == 1024 < 2000 and 10 * Fraction(2, 3) > 2,
       "[B] 2^10 < 2000 and 10*(2/3) > 2 (ln L > 2)")
    # Work arithmetic.
    ok(9 * 300 + 4 * 700 == 5500 and 2 * 5500 == 11000,
       "[B] pair-scan bound 11000 nL")
    ok(2000 + 2000 + 2700 + 8 == 6708 and 5500 + 6708 == 12208,
       "[B] classification+init count = 12208")
    ok(12208 <= 7 * 2000, "[B] 12208 <= 7*nL for nL >= 2000")
    ok(4 + 11000 + 7 + 1 == 11012 and 11012 <= 11100,
       "[B] PAIRW total <= 11100 nL")
    # Gate: ceil(log2 L) >= 11 for L >= 2000.
    ok((2000 - 1).bit_length() == 11 and 2**10 == 1024 < 2000,
       "[B] ceil(log2 L) >= 11 for L >= 2000")

    # ------------------------------------------------------------------ [C]
    print("== [C] literal class patterns at L=2000 ==")
    L = 2000
    # H1000^TCG instance: gaps 301, 999 (outside H_300).
    w = word_from_positions(L, {"T": [0], "C": [301], "G": [1300]})
    rot = positions_from_T(w)
    ok(rot[0] == "T" and rot.index("C") == 301 and rot.index("G") == 1300,
       "[C] TCG instance gaps 301,999 from T")
    ok(all(w.count(a) == n for a, n in
           [("A", L - 3), ("C", 1), ("G", 1), ("T", 1)]),
       "[C] TCG instance multiplicities (L-3,1,1,1)")
    ok(nd_present(w, "T", "C", 1000) == {301}
       and nd_present(w, "C", "G", 1000) == {999},
       "[C] TCG instance A-present sets {301},{999}")
    # Cross-order exclusion: R distances sum to L.
    dTG = (w.index("G") - w.index("T")) % L
    dGC = (w.index("C") - w.index("G")) % L
    ok(dTG + dGC == L + 301 and dTG + dGC > L,
       "[C] TCG instance: T->G + G->C = L+301 > L (R excluded)")
    # H1000^TGC instance: gaps 1000, 1.
    w2 = word_from_positions(L, {"T": [0], "G": [1000], "C": [1001]})
    ok(nd_present(w2, "T", "G", 1000) == {1000}
       and nd_present(w2, "G", "C", 1000) == {1},
       "[C] TGC instance R-present sets {1000},{1}")
    dTC = (w2.index("C") - w2.index("T")) % L
    dCG = (w2.index("G") - w2.index("C")) % L
    ok(dTC + dCG == L + 1000 and dTC + dCG > L,
       "[C] TGC instance: T->C + C->G = L+1000 > L (A excluded)")
    # H4_151,300 instance: gaps 200,200,200.
    w4 = word_from_positions(L, {"T": [0], "C": [200, 600], "G": [400]})
    ok(all(w4.count(a) == n for a, n in
           [("A", L - 4), ("C", 2), ("G", 1), ("T", 1)]),
       "[C] H4 instance multiplicities (L-4,2,1,1)")
    ok(nd_present(w4, "T", "C", 300) == {200}
       and nd_present(w4, "C", "G", 300) == {200}
       and nd_present(w4, "G", "C", 300) == {200},
       "[C] H4 instance singleton B-present sets {200} x3")
    ok(all(nd_present(w4, a, c, 300) == set() for a, c in
           [("T", "G"), ("T", "T"), ("C", "T"), ("C", "C"),
            ("G", "T"), ("G", "G")]),
       "[C] H4 instance other six B-present sets empty on [1,300]")
    ok(L - 600 == 1400, "[C] H4 instance fourth gap = 1400 >= 1100")
    # S_U literal instance.
    wu = word_from_positions(L, {"T": [0], "C": [100], "G": [300]})
    ok(nd_present(wu, "T", "C", 1000) == {100}
       and nd_present(wu, "C", "G", 1000) == {200}
       and all(wu.count(a) == n for a, n in
               [("A", L - 3), ("C", 1), ("G", 1), ("T", 1)]),
       "[C] S_U^(2000) in H1000^TCG (gaps 100,200)")
    # Scaled type-B forcing analogue (evidence for the logic):
    # L=40, D=12, min gap 7 (> D/2). Enumerate all choices of
    # positions 0=x_T < x < y (two C) and z (G), distinct, and check:
    # if the analogous pattern holds (exactly one T->C distance in
    # [1,D] and it is d1 in [min,D]; no T->G, C->T, G->T distance in
    # [1,D]; exactly one C->G distance = d2; exactly one G->C
    # distance = d3), then positions are 0,d1,d1+d2,d1+d2+d3.
    Ls, Ds, mns = 40, 12, 7
    def dists(pos_from, pos_to):
        return sorted((q - p) % Ls for p in pos_from for q in pos_to
                      if (q - p) % Ls != 0)
    checked = 0
    for x, y in combinations(range(1, Ls), 2):
        for z in range(1, Ls):
            if z in (x, y):
                continue
            dTC = [d for d in dists([0], [x, y]) if d <= Ds]
            dTG = [d for d in dists([0], [z]) if d <= Ds]
            dCG = [d for d in dists([x, y], [z]) if d <= Ds]
            dGC = [d for d in dists([z], [x, y]) if d <= Ds]
            dCT = [d for d in dists([x, y], [0]) if d <= Ds]
            dGT = [d for d in dists([z], [0]) if d <= Ds]
            if (len(dTC) == 1 and mns <= dTC[0] <= Ds and dTG == []
                    and len(dCG) == 1 and mns <= dCG[0] <= Ds
                    and len(dGC) == 1 and mns <= dGC[0] <= Ds
                    and dCT == [] and dGT == []):
                checked += 1
                ok(z == x + dCG[0] and y == z + dGC[0] and x == dTC[0],
                   "[C] scaled type-B forcing at x=%d y=%d z=%d" % (x, y, z))
    ok(checked > 0, "[C] scaled type-B forcing: %d configurations checked" % checked)

    # ------------------------------------------------------------------ [D]
    print("== [D] note-text and gap-map status ==")
    note = (HERE / "x10-o4-wide-506.md").read_text()
    for token in ["PAIRWG", "PAIRW", "WIDE", "H1000^TCG", "H1000^TGC",
                  "H4_151,300", "20000", "2*10^12", "10^18", "2^205",
                  "2^210", "O4 stays **OPEN**", "unaudited",
                  "S_U^(L)"]:
        ok(token in note, "[D] note contains %r" % token)
    gap = (HERE / "m2-gap-map-506.md").read_text()
    ok("x10-o4-wide-506.md" in gap, "[D] gap map cites x10-o4-wide-506.md")
    ok("**O4 stays OPEN.**" in gap, "[D] gap map retains O4 OPEN label")

    print("ALL %d CHECKS PASS" % CHECKS)


if __name__ == "__main__":
    main()
