#!/usr/bin/env python3
"""Independent exact verifier for the audit of x10-o5-anchor-506.md
(#506 milestone 2, exactly eps = 1/20, slice B = L, L >= 400, gap-map leaf O5).

Written from the definitions for the audit; it imports no code from the
packet's verifier verify_506_x10_o5_anchor.py (only the standard library and
fractions.Fraction are used; no randomness; no floating point in any
decision).

Blocks:
  [A] tail-pattern automaton: independent exact DP values, the 1/3
      threshold, monotonicity, and exhaustive brute-force cross-checks at
      small pattern lengths;
  [B] p_loc by two independent exact routes: the closed geometric form
      (19/20)^16 * 7/4 and inclusion-exclusion over the 16 anchor windows;
      equality with the anchor note's fraction;
  [C] the displayed constants: F(368)(1-p_loc) < 0.04684 <= 1/20,
      368 lambda > 2.84, 320 lambda > 2.47, F(292) <= 1/3 < F(291);
  [D] exact L = 400 (and further L) profiles of A^{L-2}CG and
      A^350 C G^{L-351}: membership, exact R, good centres and r_good;
  [E] the hit-origin characterisation: exhaustive toys at small (L, k) and
      handcrafted L = 400 instances checked from the literal pattern
      definition;
  [F] the Z-coordinate independence step on a scaled exhaustive toy:
      X = 1 implies T_I <= 1, exact factorisation of {T_I <= 1} and
      {0 not active}, and T_I's law matching the tail DP;
  [G] note and gap-map text checks.
"""

import itertools
import re
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKS = 0
FAILURES = []


def expect(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(msg)
        print("FAIL:", msg)
    return bool(cond)


def tail_le1(m, k=15):
    """Exact P[#occurrences of A^k c* wholly inside a truth-A segment of
    length m is <= 1], as a Fraction.

    Independent implementation: sparse dict over (trailing A run capped at
    k, occurrence count capped at 2) with exact integer weights.
    """
    dp = {(0, 0): 1}
    for _ in range(m):
        nd = {}
        for (run, c), v in dp.items():
            # observed A: weight 57/60
            key = (min(k, run + 1), c)
            nd[key] = nd.get(key, 0) + 57 * v
            # observed c*: weight 1/60; an occurrence iff k trailing A's
            key = (0, min(2, c + (1 if run >= k else 0)))
            nd[key] = nd.get(key, 0) + v
            # any other letter: weight 2/60
            key = (0, c)
            nd[key] = nd.get(key, 0) + 2 * v
        dp = nd
    total = sum(dp.values())
    assert total == 60 ** m
    return Fraction(sum(v for (r, c), v in dp.items() if c <= 1), 60 ** m)


def brute_tail_le1(m, k):
    """Exhaustive weighted enumeration over all category sequences."""
    weights = (57, 1, 2)
    le1 = 0
    for seq in itertools.product(range(3), repeat=m):
        w = 1
        run = 0
        cnt = 0
        for cat in seq:
            w *= weights[cat]
            if cat == 0:
                run += 1
            elif cat == 1:
                if run >= k:
                    cnt += 1
                run = 0
            else:
                run = 0
        if cnt <= 1:
            le1 += w
    return Fraction(le1, 60 ** m)


# ---------------------------------------------------------------- [B] p_loc
def ploc_geometric():
    """Closed form of the clean-window probability: (19/20)^16 * 7/4."""
    return Fraction(19, 20) ** 16 * Fraction(7, 4)


def ploc_inclusion_exclusion():
    """Exact P[some W_j window uncorrupted] by inclusion-exclusion over the
    16 windows W_j = [p-j, p-j+15] (L >= 31, so the 31 positions are
    distinct)."""
    masks = []
    for j in range(16):
        mask = 0
        for s in range(16):
            mask |= 1 << (15 + j - s)  # offset of p-j+s in [p-15, p+15]
        masks.append(mask)
    total = Fraction(0)
    q = Fraction(19, 20)
    for size in range(1, 17):
        for sub in itertools.combinations(range(16), size):
            union = 0
            for j in sub:
                union |= masks[j]
            total += (-1) ** (size + 1) * q ** bin(union).count("1")
    return total


# ------------------------------------------------------------- [D] profiles
def profile(S):
    L = len(S)
    cnt = Counter(S)
    singles = sorted(a for a in cnt if cnt[a] == 1)
    cstar = singles[0]
    p = S.index(cstar)
    W = ["".join(S[(p - j + s) % L] for s in range(16)) for j in range(16)]
    r = []
    for d in range(L):
        tot = Fraction(0)
        for j in range(16):
            wd = "".join(S[(p - j - d + s) % L] for s in range(16))
            dist = sum(1 for x, y in zip(wd, W[j]) if x != y)
            tot += Fraction(19, 20) ** (16 - dist) * Fraction(1, 60) ** dist
        r.append(tot)
    R = sum(r[1:], Fraction(0))
    primitive = all(S[q:] + S[:q] != S for q in range(1, L))
    h16 = len({"".join(S[(i + s) % L] for s in range(16)) for i in range(L)}) == L
    return dict(L=L, cnt=cnt, cstar=cstar, p=p, r=r, R=R,
                primitive=primitive, h16=h16, W=W)


def good_centres(S):
    L = len(S)
    return [c for c in range(L)
            if all(S[(c + i) % L] == "A" for i in range(-15, 16))]


# ------------------------------------------------- [E] hit characterisation
def patterns(k):
    out = {}
    for j in range(k):
        s = ["A"] * k
        s[j] = "C"
        if j < k - 1:
            s[j + 1] = "G"
        out.setdefault("".join(s), set()).add(j)
    return out


def toy_characterisation(L, k):
    """Exhaustive over all 4^L words: literal hit origins == active C set."""
    pats = patterns(k)
    for tup in itertools.product("ACGT", repeat=L):
        z = "".join(tup)
        z2 = z + z
        origins = set()
        for s in range(L):
            js = pats.get(z2[s:s + k])
            if js:
                for j in js:
                    origins.add((s + j) % L)
        active = set()
        for q in range(L):
            if z[q] != "C":
                continue
            tail = all(z[(q - i) % L] == "A" for i in range(1, k))
            cg = False
            if z[(q + 1) % L] == "G":
                a = next((d for d in range(1, L) if z[(q - d) % L] != "A"), L)
                b = next((d for d in range(1, L) if z[(q + 1 + d) % L] != "A"), L)
                cg = a + b >= k
            if tail or cg:
                active.add(q)
        if origins != active:
            return False, z, origins, active
    return True, None, None, None


def literal_origins(z):
    L = len(z)
    origins = set()
    for j in range(16):
        s = ["A"] * 16
        s[j] = "C"
        if j < 15:
            s[j + 1] = "G"
        pat = "".join(s)
        for t in range(L):
            if "".join(z[(t + i) % L] for i in range(16)) == pat:
                origins.add((t + j) % L)
    return origins


def active_set(z):
    L = len(z)
    active = set()
    for q in range(L):
        if z[q] != "C":
            continue
        tail = all(z[(q - i) % L] == "A" for i in range(1, 16))
        cg = False
        if z[(q + 1) % L] == "G":
            a = next((d for d in range(1, L) if z[(q - d) % L] != "A"), L)
            b = next((d for d in range(1, L) if z[(q + 1 + d) % L] != "A"), L)
            cg = a + b >= 16
        if tail or cg:
            active.add(q)
    return active


# ------------------------------------------------ [F] independence toy exact
def toy_independence(L, k):
    """Scaled F_CG (truth C at 0, G at 1, A elsewhere), window k, tail arc
    I = [k+1, L-k]; exhaustively over all 3^L category sequences."""
    I = list(range(k + 1, L - k + 1))
    lo = I[0]
    t1 = inact = both = viol = one = 0
    for tup in itertools.product(range(3), repeat=L):
        w = 1
        z = []
        for q, cat in enumerate(tup):
            truth = "C" if q == 0 else ("G" if q == 1 else "A")
            wtab = {"A": (57, 1, 2), "C": (1, 57, 2), "G": (1, 1, 58)}[truth]
            w *= wtab[cat]
            z.append(("A", "C", "G")[cat])
        active = set()
        for q in range(L):
            if z[q] != "C":
                continue
            tail = all(z[(q - i) % L] == "A" for i in range(1, k))
            cg = False
            if z[(q + 1) % L] == "G":
                a = next((d for d in range(1, L) if z[(q - d) % L] != "A"), L)
                b = next((d for d in range(1, L) if z[(q + 1 + d) % L] != "A"), L)
                cg = a + b >= k
            if tail or cg:
                active.add(q)
        T = sum(1 for q in I if z[q] == "C" and q - (k - 1) >= lo
                and all(z[q - i] == "A" for i in range(1, k)))
        if len(active) == 1 and T > 1:
            viol += 1
        if len(active) == 1:
            one += w
        if T <= 1:
            t1 += w
        if 0 not in active:
            inact += w
        if T <= 1 and 0 not in active:
            both += w
    D = 60 ** L
    return dict(viol=viol,
                factorised=Fraction(both, D) == Fraction(t1, D) * Fraction(inact, D),
                law=Fraction(t1, D) == tail_le1(len(I), k - 1),
                located_le=Fraction(one, D) <= Fraction(t1, D),
                t1=Fraction(t1, D), inact=Fraction(inact, D))


def main():
    lam = Fraction(19, 20) ** 15 / 60
    rgood = lam + 15 * Fraction(19, 20) ** 14 / 60 ** 2

    # ---------------- [A] tail automaton
    f291 = tail_le1(291)
    f292 = tail_le1(292)
    f368 = tail_le1(368)
    f398 = tail_le1(398)
    print("[A] F(291)=%s" % float(f291))
    print("[A] F(292)=%s" % float(f292))
    print("[A] F(368)=%s" % float(f368))
    expect(f291 > Fraction(1, 3), "[A] F(291) > 1/3")
    expect(f292 <= Fraction(1, 3), "[A] F(292) <= 1/3")
    expect(f292 < Fraction(33177, 100000), "[A] F(292) < 0.33177")
    expect(f368 < Fraction(20381, 100000), "[A] F(368) < 0.20381")
    expect(f368 <= Fraction(1, 3), "[A] F(368) <= 1/3")
    seq = [tail_le1(m) for m in (280, 292, 300, 320, 368, 398)]
    expect(all(seq[i] > seq[i + 1] for i in range(len(seq) - 1)),
           "[A] F strictly decreasing on the sample 280,292,300,320,368,398")
    expect(tail_le1(15) == 1, "[A] F(15) = 1 (no occurrence fits)")
    expect(tail_le1(16) == 1, "[A] F(16) = 1 (at most one occurrence fits)")
    expect(tail_le1(31) == 1, "[A] F(31) = 1 (at most one occurrence fits)")
    expect(tail_le1(32) == 1 - Fraction(57, 60) ** 30 * Fraction(1, 60) ** 2,
           "[A] F(32) = 1 - (19/20)^30 (1/20)^2 (two occurrences)")
    for (m, k) in ((6, 2), (7, 2), (6, 3), (7, 3), (6, 4)):
        expect(tail_le1(m, k) == brute_tail_le1(m, k),
               "[A] DP = brute force at (m,k)=(%d,%d)" % (m, k))

    # ---------------- [B] p_loc
    ploc_geo = ploc_geometric()
    ploc_ie = ploc_inclusion_exclusion()
    ploc_anchor = Fraction(2019089894973348173767, 2621440000000000000000)
    print("[B] p_loc(geometric)=%s" % float(ploc_geo))
    print("[B] p_loc(inclusion-exclusion)=%s" % float(ploc_ie))
    expect(ploc_geo == ploc_ie, "[B] geometric = inclusion-exclusion")
    expect(ploc_geo == ploc_anchor, "[B] equals the anchor note's p_loc fraction")
    expect(ploc_geo >= Fraction(3, 4), "[B] p_loc >= 3/4")
    expect(ploc_geo < 1, "[B] p_loc < 1")

    # ---------------- [C] constants
    prod = f368 * (1 - ploc_geo)
    print("[C] F(368)(1-p_loc)=%s" % float(prod))
    expect(prod < Fraction(4684, 100000), "[C] F(368)(1-p_loc) < 0.04684")
    expect(prod <= Fraction(1, 20), "[C] F(368)(1-p_loc) <= 1/20")
    expect(368 * lam > Fraction(284, 100), "[C] 368 lambda > 2.84")
    expect(368 * lam > Fraction(1, 4), "[C] 368 lambda > 1/4")
    expect(320 * lam > Fraction(247, 100), "[C] 320 lambda > 2.47")
    expect(320 * lam > Fraction(1, 4), "[C] 320 lambda > 1/4")
    expect(Fraction(2, 60) <= Fraction(1, 20), "[C] 2/60 <= 1/20")

    # ---------------- [D] profiles
    for L in (400, 401):
        S = "A" * (L - 2) + "CG"
        pr = profile(S)
        gc = good_centres(S)
        expect(pr["primitive"], "[D] A^{L-2}CG primitive at L=%d" % L)
        expect(not pr["h16"], "[D] A^{L-2}CG not in H^(16) at L=%d" % L)
        expect(pr["cstar"] == "C" and pr["p"] == L - 2,
               "[D] A^{L-2}CG c* = C at p = L-2, L=%d" % L)
        expect(pr["R"] > Fraction(1, 4), "[D] A^{L-2}CG R > 1/4 at L=%d" % L)
        expect(len(gc) == L - 32, "[D] A^{L-2}CG good centres = L-32, L=%d" % L)
        expect(all(pr["r"][(pr["p"] - c) % L] == rgood for c in gc),
               "[D] A^{L-2}CG r_d = r_good on good centres, L=%d" % L)
        expect(all(pr["r"][(pr["p"] - c) % L] >= lam for c in gc),
               "[D] A^{L-2}CG r_d >= lambda on good centres, L=%d" % L)
        expect(pr["R"] >= (L - 32) * lam, "[D] A^{L-2}CG R >= (L-32) lambda, L=%d" % L)
    S = "A" * 398 + "CG"
    pr = profile(S)
    expect(pr["R"] == Fraction(24792334186858730067289, 6635520000000000000000),
           "[D] exact R(A^398CG) matches the note")
    expect(sorted({400 - pr["cnt"][S[(pr["p"] + r) % 400]] for r in range(400)}) == [2, 399],
           "[D] A^398CG bad-set sizes are 2 and 399")

    for L in (400, 401, 500):
        S = "A" * 350 + "C" + "G" * (L - 351)
        pr = profile(S)
        gc = good_centres(S)
        expect(pr["primitive"], "[D] A^350 C G^{L-351} primitive at L=%d" % L)
        expect(not pr["h16"], "[D] A^350 C G^{L-351} not in H^(16) at L=%d" % L)
        expect(pr["cstar"] == "C" and pr["p"] == 350,
               "[D] A^350 C G^{L-351} c* = C at p = 350, L=%d" % L)
        expect(pr["R"] >= 320 * lam, "[D] A^350 C G^{L-351} R >= 320 lambda, L=%d" % L)
        expect(pr["R"] > Fraction(247, 100), "[D] A^350 C G^{L-351} R > 2.47, L=%d" % L)
        expect(len(gc) == 320, "[D] A^350 C G^{L-351} good centres = 320, L=%d" % L)
        expect(all(pr["r"][(pr["p"] - c) % L] >= lam for c in gc),
               "[D] A^350 C G^{L-351} r_d >= lambda on good centres, L=%d" % L)
        expect(all(S[(350 - i) % L] == "A" for i in range(1, 351)),
               "[D] A^350 C G^{L-351} has A^350 before C, L=%d" % L)
        expect(all(S[i] == "A" for i in range(292)),
               "[D] A^350 C G^{L-351} has a 292-arc of A, L=%d" % L)

    # ---------------- [E] hit characterisation
    for (L, k) in ((6, 3), (7, 3), (8, 3), (8, 4)):
        ok, z, o, a = toy_characterisation(L, k)
        expect(ok, "[E] exhaustive toy characterisation at (L,k)=(%d,%d)" % (L, k))
    # handcrafted L = 400 instances, literal pattern definition vs active set
    L = 400
    base = ["A"] * L
    instances = []
    def mk(mods):
        z = base[:]
        for pos, ch in mods:
            z[pos % L] = ch
        return "".join(z)
    instances.append(mk([]))
    instances.append(mk([(0, "C")]))
    instances.append(mk([(0, "C"), (1, "G")]))
    instances.append(mk([(0, "C"), (1, "G"), (16, "T")]))
    instances.append(mk([(0, "C"), (1, "G"), (2, "T")]))
    instances.append(mk([(0, "C"), (1, "G"), (-1, "T")]))
    instances.append(mk([(0, "C"), (1, "G"), (-15, "T")]))
    instances.append(mk([(0, "C"), (1, "G"), (-16, "T")]))
    instances.append(mk([(0, "C"), (200, "C"), (1, "G")]))
    instances.append(mk([(100, "C"), (101, "G"), (300, "G")]))
    instances.append(mk([(0, "C"), (1, "G")] + [(i, "T") for i in range(20, 36)]))
    for z in instances:
        expect(literal_origins(z) == active_set(z),
               "[E] L=400 instance: literal hit origins == active C set")

    # ---------------- [F] independence toy
    toy = toy_independence(12, 3)
    print("[F] toy (L,k)=(12,3): T<=1 mass=%s, 0-inactive mass=%s" %
          (float(toy["t1"]), float(toy["inact"])))
    expect(toy["t1"] < 1, "[F] toy: P[T_I <= 1] is nontrivial")
    expect(toy["viol"] == 0, "[F] toy: X = 1 implies T_I <= 1")
    expect(toy["located_le"], "[F] toy: P[X = 1] <= P[T_I <= 1]")
    expect(toy["factorised"], "[F] toy: P[T_I<=1, 0 not active] = P[T_I<=1] P[0 not active]")
    expect(toy["law"], "[F] toy: T_I law equals the tail DP with k-1 preceding A's")

    # ---------------- [G] text checks
    note = (HERE / "x10-o5-anchor-506.md").read_text(encoding="utf-8")
    gap = (HERE / "m2-gap-map-506.md").read_text(encoding="utf-8")
    for needle in ("0.20381", "0.33177", "0.04684", "TAIL(292)",
                   "A^{350} C G^{L-351}",
                   "24792334186858730067289/6635520000000000000000",
                   "stays **OPEN**", "F(291) > 1/3"):
        expect(needle in note, "[G] note contains %r" % needle)
    expect("O5 anchor packet" in gap, "[G] gap map has the O5 anchor paragraph")
    expect("O5 stays **OPEN**" in gap, "[G] gap map keeps O5 OPEN")
    expect("AUDIT-STATUS: <<" in gap, "[G] gap map has an AUDIT-STATUS quote")

    print("%d checks, %d failed" % (CHECKS, len(FAILURES)))
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main())
