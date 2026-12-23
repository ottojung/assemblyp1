#!/usr/bin/env python3
"""Independent exact checks for the audit of x10-o7-agg-506.md.

Written from scratch for this audit (no code shared with the target verifier
or with any other 506 verifier).  Standard library only; integers and
``fractions.Fraction``; no randomness; no floating point in any decision.

Blocks
  [A] Lemma 0 / Theorem 1 at small L, recomputed by brute force: the window
      multiplicities of the ZC pair, the p- and q-differences, the exact
      likelihood-ratio form, and the endpoint marginals by a direct window
      sum (not the note's closed form).
  [B] the pinned rational chain at L = 19362, recomputed by the direct
      window sum; and the two repair witnesses: the unordered endpoint
      bound of Lemma 1 fails at L = 2, x = AC, and Theorem 2's
      exp(-10^14) soundness display is not uniform in L (it fails at
      L = 19, and a > p fails from L = 29674 on).
  [C] the reversal family: non-rotation/primitivity, the exact
      pushforward q_x'(y) = q_x(reverse(y)), blindness of reversal-
      invariant aggregates, and the h = L fibre census.
  [D] the non-W_r(g)-projection witness with two *explicitly realised*
      read samples; and the counterexample to Lemma 2 as stated
      (L = 2, g = ACG, r = 1: W_1(g) = Sigma^2 minus {TT}, so the counts
      determine the whole sample and the endpoint statistic).
  [E] (--mutate) semantic mutations that must be rejected.

Default run: ``python3 docs/research/verify_506_x10_o7_agg_audit.py``.
"""

from __future__ import annotations

import sys
from fractions import Fraction as Fr
from itertools import product

SIGMA = "ACGT"
CHECKS = 0
BAD: list[str] = []


def chk(tag: str, cond: bool) -> bool:
    global CHECKS
    CHECKS += 1
    if not cond:
        BAD.append(tag)
    return bool(cond)


def kern(a: str, b: str) -> Fr:
    return Fr(19, 20) if a == b else Fr(1, 60)


# ---------------------------------------------------------------- read laws
def window_counts(x: str, L: int) -> dict[tuple, int]:
    h = len(x)
    out: dict[tuple, int] = {}
    for i in range(h):
        w = tuple(x[(i + j) % h] for j in range(L))
        out[w] = out.get(w, 0) + 1
    return out


def clean_law(x: str, L: int) -> dict[tuple, Fr]:
    h = len(x)
    return {w: Fr(c, h) for w, c in window_counts(x, L).items()}


def noisy_law(x: str, L: int) -> dict[tuple, Fr]:
    """q_x = K^{tensor L} p_x, applied one coordinate at a time."""
    law = clean_law(x, L)
    for pos in range(L):
        nxt: dict[tuple, Fr] = {}
        for w, pr in law.items():
            for out in SIGMA:
                v = w[:pos] + (out,) + w[pos + 1:]
                nxt[v] = nxt.get(v, Fr(0)) + pr * kern(out, w[pos])
        law = nxt
    return law


def endpoint_marginal(x: str, L: int, a: str, b: str) -> Fr:
    """Direct sum over the windows: P(y_0=a, y_{L-1}=b) = mean K(a|v_0)K(b|v_{L-1})."""
    h = len(x)
    total = Fr(0)
    for i in range(h):
        total += kern(a, x[i % h]) * kern(b, x[(i + L - 1) % h])
    return total / h


def rotations(x: str):
    return {x[i:] + x[:i] for i in range(len(x))}


def primitive(x: str) -> bool:
    n = len(x)
    for d in range(1, n):
        if n % d == 0 and x == x[:d] * (n // d):
            return False
    return True


def canonical_kmer_multiset(y: tuple, k: int) -> tuple:
    counts: dict[tuple, int] = {}
    for t in range(len(y) - k + 1):
        w = y[t:t + k]
        w = min(w, w[::-1])
        counts[w] = counts.get(w, 0) + 1
    return tuple(sorted(counts.items()))


def hamming(a: tuple, b: tuple) -> int:
    return sum(x != y for x, y in zip(a, b))


# ---------------------------------------------------------------- [A]
def block_A() -> None:
    for L in range(2, 6):
        h = L + 6
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"

        def wt(t: int) -> tuple:
            return tuple("A" * (L - 1 - t) + "C" + "A" * t)

        wstar = tuple("C" + "A" * (L - 2) + "C")
        AL = tuple("A" * L)

        # Lemma 0: exact window multiplicities
        dS = window_counts(S, L)
        dg = window_counts(g, L)
        expS: dict[tuple, int] = {AL: 6}
        for t in range(L):
            expS[wt(t)] = expS.get(wt(t), 0) + 1
        expG: dict[tuple, int] = {AL: 13}
        for t in range(1, L - 1):
            expG[wt(t)] = expG.get(wt(t), 0) + 2
        for t in (0, L - 1):
            expG[wt(t)] = expG.get(wt(t), 0) + 1
        expG[wstar] = expG.get(wstar, 0) + 1
        chk(f"[A] L={L} Lemma 0 for S", dS == expS)
        chk(f"[A] L={L} Lemma 0 for g", dg == expG)
        chk(f"[A] L={L} multiplicity sums", sum(dS.values()) == h
            and sum(dg.values()) == 2 * h)

        # Theorem 1 first display: p_S - p_g
        expD: dict[tuple, Fr] = {AL: Fr(-1, 2 * h), wt(0): Fr(1, 2 * h),
                                 wt(L - 1): Fr(1, 2 * h), wstar: Fr(-1, 2 * h)}
        for u in set(dS) | set(dg) | set(expD):
            lhs = Fr(dS.get(u, 0), h) - Fr(dg.get(u, 0), 2 * h)
            chk(f"[A] L={L} p-diff {''.join(u)}", lhs == expD.get(u, Fr(0)))

        # Theorem 1 second display: q_S - q_g, and the likelihood ratio
        qS, qG = noisy_law(S, L), noisy_law(g, L)
        ag = {a: kern(a, "A") - kern(a, "C") for a in SIGMA}
        alpha = {a: kern(a, "A") for a in SIGMA}
        rho = {a: kern(a, "C") / kern(a, "A") for a in SIGMA}
        for y in product(SIGMA, repeat=L):
            mid = Fr(1)
            for j in range(1, L - 1):
                mid *= alpha[y[j]]
            rhs = -Fr(1, 2 * h) * ag[y[0]] * mid * ag[y[-1]]
            chk(f"[A] L={L} q-diff {''.join(y)}",
                qS.get(y, Fr(0)) - qG.get(y, Fr(0)) == rhs)
            if qG.get(y, Fr(0)) != 0:
                T = sum(rho[c] for c in y)
                P = rho[y[0]] * rho[y[-1]]
                chk(f"[A] L={L} LR {''.join(y)}",
                    qS[y] / qG[y] == 2 * (6 + T)
                    / (13 + 2 * T + P - rho[y[0]] - rho[y[-1]]))

        # endpoint marginals: direct window sums, and P_S = P_g + delta
        for a in "AC":
            for b in "AC":
                Pg = endpoint_marginal(g, L, a, b)
                PS = endpoint_marginal(S, L, a, b)
                tau = {"A": 1, "C": -1}
                chk(f"[A] L={L} P_S = P_g + delta ({a}{b})",
                    PS == Pg - Fr(98, 225 * h) * tau[a] * tau[b])
        chk(f"[A] L={L} endpoint total",
            sum(endpoint_marginal(g, L, a, b)
                for a in SIGMA for b in SIGMA) == 1)


# ---------------------------------------------------------------- [B]
def pins(L: int):
    h, m = L + 6, 2 * L + 12
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    Pcc = endpoint_marginal(g, L, "C", "C")
    p = Pcc - Fr(98, 225 * h)
    a = Fr(19, 20) * Pcc
    return h, m, Pcc, p, a, a / p


def block_B() -> None:
    L = 19362
    h, m, Pcc, p, a, z = pins(L)
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    cells = [(x, y) for x in SIGMA for y in SIGMA]
    masses = {(x, y): endpoint_marginal(g, L, x, y) for x, y in cells}
    chk("[B] 16 ordered cell masses sum to one", sum(masses.values()) == 1)
    for c, v in masses.items():
        chk(f"[B] ordered cell range {c}",
            Fr(1, 3600) <= v <= Fr(19, 20) ** 2)
    for x in SIGMA:
        for y in SIGMA:
            if x < y:
                un = masses[(x, y)] + masses[(y, x)]
                chk(f"[B] unordered lower bound {x}{y}", un >= Fr(1, 3600))

    # repair witness 1: the *unordered* upper bound of Lemma 1 is false
    worst = max(endpoint_marginal("AC", 2, x, y)
                + (endpoint_marginal("AC", 2, y, x) if x != y else 0)
                for x in SIGMA for y in SIGMA)
    chk("[B] unordered upper bound fails at L=2, x=AC",
        worst == Fr(65, 72) and worst > Fr(19, 20) ** 2)

    # pinned rational chain of Theorem 2
    chk("[B] a > p > 0", a > p > 0)
    chk("[B] z >= 102/100", z >= Fr(102, 100))
    n = 4 * m ** 4 * (m + 3)
    chk("[B] 4m^4(m+3) >= 128 L^5", n >= 128 * L ** 5)
    chk("[B] soundness exponent >= 10^14", n * p * (z - 1) ** 2 / (2 * z) >= 10 ** 14)
    chk("[B] soundness exponent >= 10^14 already at n = 128 L^5",
        128 * L ** 5 * p * (z - 1) ** 2 / (2 * z) >= 10 ** 14)
    chk("[B] 32 * 2^-100 == 2^-95", Fr(32, 2 ** 100) == Fr(1, 2 ** 95))

    # repair witness 2: the exp(-10^14) display is not uniform in L.
    h19, _, _, p19, a19, z19 = pins(19)
    ex19 = 128 * 19 ** 5 * p19 * (z19 - 1) ** 2 / (2 * z19)
    chk("[B] L=19: a > p but exponent < 10^14 (display not uniform)",
        a19 > p19 and ex19 < 10 ** 14)
    chk("[B] L=19: exponent still clears 95 ln 2 (2^-95 holds)",
        ex19 >= 66)
    _, _, _, p1, a1, _ = pins(29673)
    _, _, _, p2, a2, _ = pins(29674)
    chk("[B] a > p at L=29673 but not at L=29674", a1 > p1 and a2 <= p2)

    # Chernoff algebra at the pin: D(a||p) = p(z ln z - z + 1) is the exact
    # form and the rational lower bound (z-1)^2/(2z) is positive.
    chk("[B] rational Chernoff factor positive",
        (z - 1) ** 2 / (2 * z) > 0)
    chk("[B] p*(z-1)^2/(2z) <= p*z*... sanity: p < a",
        p * (z - 1) ** 2 / (2 * z) < a * (z - 1))


# ---------------------------------------------------------------- [C]
def block_C() -> None:
    for L in range(5, 13):
        x = "ACAG" + "A" * (L - 4)
        rev = x[::-1]
        xp = rev[rev.index("G"):] + rev[:rev.index("G")]
        chk(f"[C] L={L} x != x' rotations", rotations(x) != rotations(xp)
            and xp not in rotations(x))
        chk(f"[C] L={L} primitive", primitive(x) and primitive(xp))

    for L in range(5, 8):
        x = "ACAG" + "A" * (L - 4)
        rev = x[::-1]
        xp = rev[rev.index("G"):] + rev[:rev.index("G")]
        qx, qxp = noisy_law(x, L), noisy_law(xp, L)
        for y in product(SIGMA, repeat=L):
            chk(f"[C] L={L} pushforward {''.join(y)}",
                qxp.get(y, Fr(0)) == qx.get(y[::-1], Fr(0)))
        # reversal-invariant per-read features have equal aggregate laws
        for k in (1, 2):
            lawx: dict[tuple, Fr] = {}
            lawp: dict[tuple, Fr] = {}
            for y, pr in qx.items():
                key = canonical_kmer_multiset(y, k)
                lawx[key] = lawx.get(key, Fr(0)) + pr
            for y, pr in qxp.items():
                key = canonical_kmer_multiset(y, k)
                lawp[key] = lawp.get(key, Fr(0)) + pr
            chk(f"[C] L={L} k={k} canonical aggregate blind", lawx == lawp)
        # unordered endpoint pair multiset of the circular word
        def upairs(w: str) -> dict:
            d: dict = {}
            hh = len(w)
            for i in range(hh):
                key = frozenset((w[i], w[(i + L - 1) % hh]))
                d[key] = d.get(key, 0) + 1
            return d
        chk(f"[C] L={L} unordered endpoint multiset equal", upairs(x) == upairs(xp))

    # at h = L the own-length fibre is exactly the rotation class
    for L in range(2, 7):
        groups: dict[tuple, list[str]] = {}
        for t in product(SIGMA, repeat=L):
            w = "".join(t)
            key = tuple(sorted(clean_law(w, L).items()))
            groups.setdefault(key, []).append(w)
        for grp in groups.values():
            chk(f"[C] L={L} fibre is a rotation class",
                len({r for w in grp for r in [min(rotations(w))]}) == 1
                and all(set(rotations(w)) == set(rotations(grp[0])) for w in grp))
        chk(f"[C] L={L} non-trivial fibre groups exist",
            max(len(v) for v in groups.values()) >= 2)


# ---------------------------------------------------------------- [D]
def block_D() -> None:
    L = 4
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    Tg = set(window_counts(g, L))
    W1 = {w for v in Tg for w in product(SIGMA, repeat=L)
          if hamming(v, w) <= 1}
    chk("[D] T(g) strictly inside W_1(g)", Tg < W1)
    rep: dict[frozenset, tuple] = {}
    for y in product(SIGMA, repeat=L):
        if y in W1:
            continue
        rep.setdefault(frozenset((y[0], y[-1])), y)
    chk("[D] off-W_1 representative for every endpoint cell", len(rep) == 10)

    # exact *noisy* unordered endpoint masses of g (Definition 1's P_g),
    # by the direct window sum
    P: dict[frozenset, Fr] = {}
    for c in rep:
        letters = sorted(c)
        if len(letters) == 1:
            P[c] = endpoint_marginal(g, L, letters[0], letters[0])
        else:
            P[c] = (endpoint_marginal(g, L, letters[0], letters[1])
                    + endpoint_marginal(g, L, letters[1], letters[0]))
    # n0 is large enough that every 5% band exceeds the rounding error
    n0 = 10 ** 6
    chk("[D] every band exceeds 1/n0", min(P.values()) / 20 > Fr(1, n0))

    def accepts(counts: dict) -> bool:
        return all(abs(Fr(counts.get(c, 0), n0) - P[c]) <= P[c] / 20 for c in rep)

    counts = {c: int(n0 * P[c]) for c in rep}
    first = sorted(rep, key=lambda s: tuple(sorted(s)))[0]
    counts[first] += n0 - sum(counts.values())
    # sample 1 is realised by counts[c] copies of rep[c]; every rep is off W_1
    chk("[D] sample 1 accepted", accepts(counts))

    heavy = max(rep, key=lambda c: counts[c])
    cc = frozenset(("C", "C"))
    shift = int(n0 * P[cc] / 10) + 1
    counts2 = dict(counts)
    counts2[heavy] -= shift
    counts2[cc] += shift
    chk("[D] sample 2 rejected", not accepts(counts2))
    chk("[D] both samples are realisable off W_1 (zero W_1 count vector)",
        all(c in rep for c in counts) and all(c in rep for c in counts2)
        and sum(counts.values()) == n0 and sum(counts2.values()) == n0)

    # counterexample to Lemma 2 as stated: L=2, g=ACG, r=1
    L2 = 2
    g2 = "ACG"
    Tg2 = set(window_counts(g2, L2))
    W1_2 = {w for v in Tg2 for w in product(SIGMA, repeat=L2)
            if hamming(v, w) <= 1}
    universe = set(product(SIGMA, repeat=L2))
    chk("[D] g=ACG: W_1 = universe minus {TT}", W1_2 == universe - {("T", "T")})
    # the W_1 counts therefore determine the whole sample, hence V_end
    cells2 = [frozenset((x, y)) for x in SIGMA for y in SIGMA]
    for n in (1, 2, 3):
        seen: dict[tuple, bool] = {}
        for draws in product(product(SIGMA, repeat=L2), repeat=n):
            wcounts = tuple(sum(1 for y in draws if y == w) for w in sorted(W1_2))
            cnt: dict[frozenset, int] = {}
            for y in draws:
                key = frozenset((y[0], y[1]))
                cnt[key] = cnt.get(key, 0) + 1
            val = all(abs(Fr(cnt.get(c, 0), n) - P2(c)) <= P2(c) / 20
                      for c in cells2)
            if wcounts in seen:
                chk(f"[D] g=ACG n={n}: W_1 counts determine V_end",
                    seen[wcounts] == val)
            else:
                seen[wcounts] = val


def P2(c: frozenset) -> Fr:
    """Unordered endpoint mass of g = ACG at L = 2."""
    letters = sorted(c)
    if len(letters) == 1:
        return endpoint_marginal("ACG", 2, letters[0], letters[0])
    return (endpoint_marginal("ACG", 2, letters[0], letters[1])
            + endpoint_marginal("ACG", 2, letters[1], letters[0]))


# ---------------------------------------------------------------- [E]
def block_E(verbose: bool) -> None:
    L, h = 2, 8
    S = "A" * (L + 5) + "C"
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    qS, qG = noisy_law(S, L), noisy_law(g, L)
    y = ("A", "A")
    diff = qS[y] - qG[y]
    chk("[E] m1 wrong coefficient rejected", diff != -Fr(97, 225 * h))
    chk("[E] m2 sign flip rejected", diff != -diff)
    L3 = 5
    x = "ACAG" + "A" * (L3 - 4)
    rev = x[::-1]
    xp = rev[rev.index("G"):] + rev[:rev.index("G")]
    bad = xp[:2] + ("C" if xp[2] != "C" else "A") + xp[3:]
    qx, qxp, qbad = noisy_law(x, L3), noisy_law(xp, L3), noisy_law(bad, L3)
    chk("[E] m3 untouched x' gives the pushforward",
        all(qxp.get(y, Fr(0)) == qx.get(y[::-1], Fr(0))
            for y in product(SIGMA, repeat=L3)))
    chk("[E] m3 one-letter change breaks it",
        any(qbad.get(y, Fr(0)) != qx.get(y[::-1], Fr(0))
            for y in product(SIGMA, repeat=L3)))
    Lz = 19362
    hz, mz, Pcc, p, a, z = pins(Lz)
    chk("[E] m4 true band passes z pin", z >= Fr(102, 100))
    z10 = Fr(9, 10) * Pcc / p
    chk("[E] m4 +-P/10 band fails z pin", z10 < Fr(102, 100))
    if verbose:
        print("mutations: m1..m4 evaluated")


def main(argv: list[str]) -> int:
    verbose = "--mutate" in argv
    block_A()
    block_B()
    block_C()
    block_D()
    if verbose:
        block_E(verbose)
    if BAD:
        for tag in BAD[:20]:
            print("FAIL:", tag)
        print(f"FAILED ({len(BAD)} of {CHECKS} checks)")
        return 1
    print(f"OK (x10-o7-agg-506 audit, {CHECKS} checks)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
