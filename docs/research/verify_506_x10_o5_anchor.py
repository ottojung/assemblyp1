#!/usr/bin/env python3
"""Exact verifier for x10-o5-anchor-506.md (#506 milestone 2, exactly
eps = 1/20, slice B = L, L >= 400, gap-map leaf O5).

Standard library and fractions.Fraction only; no randomness; no floating
point in any decision.  Integer (scaled by 60^n) dynamic programming is
used for the tail-pattern automaton; the toy hit characterisation is
checked by exhaustive enumeration of every letter assignment.

Blocks:
  [A] tail-pattern DP values (exact), monotonicity samples, and a
      generalised small-pattern brute-force cross-check of the DP;
  [B] exhaustive toy (window k = 3, 4) characterisation of hit origins
      for the two-defect CG truth, by the literal pattern definition;
  [C] the L = 400 profile of A^{398}CG: membership, exact R, good
      centres, bad-set sizes, the tail segment and its disjointness
      from the central block;
  [D] the activity probability at position 0 for A^{L-2}CG (finite
      geometric sum), its equality with the imported p_loc, and the
      product bound for the singleton counters;
  [E] the A^{350} C G^{L-351} subfamily at L = 400, 401: membership,
      exact R above the centre-count lower bound, good centres.
"""

import itertools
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


def tail_dp_le1(n, k=15):
    """Exact P[count of A^k c* patterns wholly in a truth-A segment of
    length n is <= 1], by integer DP scaled by 60^n.

    State (run, c): run = trailing observed-A count capped at k,
    c = pattern count capped at 2.  Per position the weights are
    A: 57, c*: 1, other letters: 2 (all over 60).
    """
    dp = [[0] * 3 for _ in range(k + 1)]
    dp[0][0] = 1
    for _ in range(n):
        nd = [[0] * 3 for _ in range(k + 1)]
        for run in range(k + 1):
            for c in range(3):
                v = dp[run][c]
                if not v:
                    continue
                nd[min(k, run + 1)][c] += 57 * v
                nc = min(2, c + (1 if run >= k else 0))
                nd[0][nc] += v
                nd[0][c] += 2 * v
        dp = nd
    total = sum(sum(row) for row in dp)
    le1 = sum(dp[r][c] for r in range(k + 1) for c in (0, 1))
    assert total == 60 ** n
    return Fraction(le1, 60 ** n)


def brute_tail_le1(n, k):
    """Weighted enumeration of all category sequences (A/c*/other)."""
    weights = (57, 1, 2)
    le1 = 0
    for seq in itertools.product(range(3), repeat=n):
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
    return Fraction(le1, 60 ** n)


def toy_cg_characterisation(L, k):
    """Exhaustive check for the scaled CG truth (C at 0, G at 1, A
    elsewhere, cycle length L, window size k): hit origins from the
    literal pattern definition equal the active-C set (tail-active:
    previous k-1 observed A; CG-active: observed G next and
    a + b >= k, a/b the cyclic distances to the nearest non-A)."""
    patterns = {}
    for j in range(k):
        s = ["A"] * k
        s[j] = "C"
        if j < k - 1:
            s[j + 1] = "G"
        patterns.setdefault("".join(s), []).append(j)
    for tup in itertools.product("ACGT", repeat=L):
        z = "".join(tup)
        z2 = z + z
        origins = set()
        for s in range(L):
            js = patterns.get(z2[s:s + k])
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
                a = next(d for d in range(1, L) if z[(q - d) % L] != "A")
                b = next(d for d in range(1, L) if z[(q + 1 + d) % L] != "A")
                cg = a + b >= k
            if tail or cg:
                active.add(q)
        if origins != active:
            return False
    return True


def profile(S):
    L = len(S)
    cnt = Counter(S)
    singletons = [a for a in "ACGT" if cnt[a] == 1]
    cstar = min(singletons)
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
    windows = ["".join(S[(i + s) % L] for s in range(16)) for i in range(L)]
    primitive = all(S[q:] + S[:q] != S for q in range(1, L))
    return {
        "L": L, "cnt": cnt, "cstar": cstar, "p": p, "W": W, "r": r,
        "R": R, "windows": windows, "primitive": primitive,
    }


def bad_size_formula_ok(S, p):
    L = len(S)
    cnt = Counter(S)
    sizes = []
    for r in range(L):
        letter = S[(p + r) % L]
        bad = sum(1 for d in range(1, L) if S[(p + r - d) % L] != letter)
        if bad != L - cnt[letter]:
            return False, sizes
        sizes.append(bad)
    return True, sizes


def good_centres(S):
    """Centres c whose cyclic 31-interval contains no non-A."""
    L = len(S)
    out = []
    for c in range(L):
        if all(S[(c + i) % L] == "A" for i in range(-15, 16)):
            out.append(c)
    return out


def main():
    lam = Fraction(19, 20) ** 15 / 60
    rgood_cg = lam + 15 * Fraction(19, 20) ** 14 / 60 ** 2

    # [A] tail DP
    v291 = tail_dp_le1(291)
    v292 = tail_dp_le1(292)
    v300 = tail_dp_le1(300)
    v359 = tail_dp_le1(359)
    v368 = tail_dp_le1(368)
    v398 = tail_dp_le1(398)
    expect(v292 <= Fraction(1, 3), "[A] DP_292 <= 1/3")
    expect(v291 > Fraction(1, 3), "[A] DP_291 > 1/3 (292 least for this route)")
    expect(v368 <= Fraction(1, 3), "[A] DP_368 <= 1/3")
    expect(v292 < Fraction(33177, 100000), "[A] DP_292 < 0.33177")
    expect(v292 > Fraction(33176, 100000), "[A] DP_292 > 0.33176")
    expect(v368 < Fraction(20381, 100000), "[A] DP_368 < 0.20381")
    expect(v368 > Fraction(20380, 100000), "[A] DP_368 > 0.20380")
    seq = [v292, v300, v359, v368, v398]
    expect(all(seq[i] > seq[i + 1] for i in range(len(seq) - 1)),
           "[A] DP values strictly decreasing on samples")
    expect(tail_dp_le1(10, 3) == brute_tail_le1(10, 3),
           "[A] generalised tail DP = brute force (k=3, n=10)")
    expect(tail_dp_le1(11, 3) == brute_tail_le1(11, 3),
           "[A] generalised tail DP = brute force (k=3, n=11)")

    # [B] toy CG hit characterisation
    expect(toy_cg_characterisation(8, 3), "[B] toy CG characterisation (L=8,k=3)")
    expect(toy_cg_characterisation(9, 4), "[B] toy CG characterisation (L=9,k=4)")

    # [C] A^{398}CG at L = 400
    S = "A" * 398 + "CG"
    L = 400
    pr = profile(S)
    expect(pr["cnt"] == Counter({"A": 398, "C": 1, "G": 1}), "[C] CG counts")
    expect(pr["cstar"] == "C" and pr["p"] == 398, "[C] CG c* and p")
    expect(pr["primitive"], "[C] CG primitive")
    expect(len(set(pr["windows"])) < L, "[C] CG not in H^(16)")
    expect(pr["W"][15] == "A" * 15 + "C", "[C] CG W_15 = A^15 C")
    expect(pr["W"][0] == "CG" + "A" * 14, "[C] CG W_0 = CG A^14")
    expect(pr["R"] == Fraction(24792334186858730067289, 6635520000000000000000),
           "[C] CG exact R (audited value)")
    expect(pr["R"] > Fraction(1, 4), "[C] CG R > 1/4")
    centres = good_centres(S)
    expect(len(centres) == 368, "[C] CG good centres = L-32 = 368")
    expect(all(pr["r"][(pr["p"] - c) % L] == rgood_cg for c in centres),
           "[C] CG r_d = r_good on every good centre")
    expect(all(pr["r"][(pr["p"] - c) % L] >= lam for c in centres),
           "[C] CG r_d >= lambda on good centres")
    ok, sizes = bad_size_formula_ok(S, pr["p"])
    expect(ok, "[C] CG |bad(r)| = L - mult(S[p+r]) for every r")
    expect(set(sizes) == {2, 399}, "[C] CG bad sizes are 2 (A) and 399 (C,G)")
    seg = {(pr["p"] + t) % L for t in range(17, L - 15)}
    central = {(pr["p"] + t) % L for t in range(-15, 17)}
    expect(len(seg) == 368 and all(S[x] == "A" for x in seg),
           "[C] CG tail segment (length 368, all A)")
    expect(seg.isdisjoint(central) and len(central) == 32,
           "[C] CG segment disjoint from central block")

    # [D] activity at 0 and the singleton-counter product
    inner = Fraction(19, 20) ** 15 + Fraction(19, 20) * sum(
        Fraction(19, 20) ** (k - 1) * Fraction(1, 20) * Fraction(19, 20) ** (15 - k)
        for k in range(1, 16))
    pact = Fraction(19, 20) * inner
    ploc = Fraction(2019089894973348173767, 2621440000000000000000)
    expect(pact == Fraction(19, 20) ** 16 * Fraction(7, 4),
           "[D] P[0 active] = (19/20)^16 * 7/4 (geometric sum)")
    expect(pact == ploc, "[D] P[0 active] equals imported p_loc fraction")
    prod = v368 * (1 - pact)
    expect(prod <= Fraction(1, 20), "[D] DP_368 * (1-p_act0) <= 1/20")
    expect(prod < Fraction(4684, 100000), "[D] product < 0.04684")
    expect(prod > Fraction(4683, 100000), "[D] product > 0.04683")
    expect(368 * lam > Fraction(284, 100), "[D] 368*lambda > 2.84")
    expect(368 * lam > Fraction(1, 4), "[D] 368*lambda > 1/4")
    expect(368 * rgood_cg > Fraction(358, 100), "[D] 368*r_good > 3.58")

    # [E] A^{350} C G^{L-351} subfamily at L = 400, 401
    expect(320 * lam > Fraction(247, 100), "[E] 320*lambda > 2.47")
    expect(320 * lam > Fraction(1, 4), "[E] 320*lambda > 1/4")
    for Lx in (400, 401):
        Sx = "A" * 350 + "C" + "G" * (Lx - 351)
        prx = profile(Sx)
        expect(prx["cnt"] == Counter({"A": 350, "C": 1, "G": Lx - 351}),
               f"[E] big family L={Lx} counts")
        expect(prx["cstar"] == "C" and prx["p"] == 350,
               f"[E] big family L={Lx} c* and p")
        expect(prx["primitive"], f"[E] big family L={Lx} primitive")
        expect(len(set(prx["windows"])) < Lx, f"[E] big family L={Lx} not H^(16)")
        expect(prx["W"][15] == "A" * 15 + "C", f"[E] big family L={Lx} W_15")
        expect(prx["R"] > Fraction(247, 100), f"[E] big family L={Lx} R > 2.47")
        expect(prx["R"] > Fraction(1, 4), f"[E] big family L={Lx} R > 1/4")
        run_ok = all(Sx[(350 - i) % Lx] == "A" for i in range(1, 351))
        expect(run_ok, f"[E] big family L={Lx} preceding 350-run of A")
        centres_x = good_centres(Sx)
        expect(len(centres_x) == 320, f"[E] big family L={Lx} good centres = 320")
        expect(all(prx["r"][(prx["p"] - c) % Lx] >= lam for c in centres_x),
               f"[E] big family L={Lx} r_d >= lambda on good centres")

    # [F] note-text and gap-map checks
    note = (HERE / "x10-o5-anchor-506.md").read_text(encoding="utf-8")
    gap = (HERE / "m2-gap-map-506.md").read_text(encoding="utf-8")
    text_checks = [
        ("0.33177" in note, "[F] note displays F(292) bound 0.33177"),
        ("0.20381" in note, "[F] note displays F(368) bound 0.20381"),
        ("0.04684" in note, "[F] note displays singleton product bound 0.04684"),
        ("TAIL(292)" in note, "[F] note defines TAIL(292)"),
        ("A^{350} C G^{L-351}" in note, "[F] note states the subfamily"),
        ("24792334186858730067289/6635520000000000000000" in note,
         "[F] note displays exact R(A^398CG)"),
        ("least for this tail route" in note, "[F] note states 292 minimality scope"),
        ("P - P_0" in note, "[F] note states singleton-counter identity"),
        ("3 x 2^{-(u+2)}" in note, "[F] note displays repaired gate bound"),
        ("stays **OPEN**" in note, "[F] note keeps O5 OPEN"),
        ("unaudited" in note, "[F] note marks itself unaudited"),
        ("O5 anchor packet" in gap, "[F] gap map gains the O5 anchor paragraph"),
    ]
    for cond, msg in text_checks:
        expect(cond, msg)

    print(f"{CHECKS} checks, {len(FAILURES)} failed")
    return 1 if FAILURES else 0


if __name__ == "__main__":
    raise SystemExit(main())
