#!/usr/bin/env python3
"""Exact finite checks for x10-o7-agg-506.md.

Standard library only; integers and ``fractions.Fraction``; no randomness; no
floating point in any decision; no substring tests; own code (no code shared
with any other 506 verifier).

Blocks
  [A] exact ZC difference structure at small L (p_S - p_g, q_S - q_g, the
      exact likelihood-ratio form, the endpoint marginals), by brute force
      over every read;
  [B] the endpoint aggregate at the pinned ZC parameters L = 19362: exact
      cell masses, the exact 16-cell noncentrality, and the rational chains
      behind the soundness/completeness exponents;
  [C] the reversal boundary family x = ACAG A^(L-4), x' = rotation of
      reverse(x): non-rotation, primitivity, the exact reversal pushforward
      q_x'(y) = q_x(reverse(y)), and blindness of reversal-invariant
      aggregates;
  [D] the endpoint aggregate is not a W_r(g)-projection: two read samples
      with identical W_1(g) counts and different endpoint counts;
  [E] semantic mutations: deliberately wrong variants that must be rejected.

Default run: ``python3 docs/research/verify_506_x10_o7_agg.py``.
``--mutate`` runs block [E] as well and prints its verdict.
"""

from __future__ import annotations

import sys
from fractions import Fraction as F
from itertools import product

AL = "ACGT"
CHECKS = 0
FAILS: list[str] = []


def ok(name: str, cond: bool) -> bool:
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(name)
    return bool(cond)


def K(a: str, b: str) -> F:
    return F(19, 20) if a == b else F(1, 60)


# ---------------------------------------------------------------- circular words
def windows(x: str, L: int):
    h = len(x)
    for i in range(h):
        yield i, tuple(x[(i + j) % h] for j in range(L))


def spectrum(x: str, L: int) -> dict[tuple, F]:
    h = len(x)
    d: dict[tuple, int] = {}
    for _, w in windows(x, L):
        d[w] = d.get(w, 0) + 1
    return {w: F(c, h) for w, c in d.items()}


def read_law(x: str, L: int) -> dict[tuple, F]:
    """Exact q_x over all 4^L reads: apply K^{tensor L} coordinatewise."""
    state = spectrum(x, L)
    for c in range(L):
        nxt: dict[tuple, F] = {}
        for t, wgt in state.items():
            b = t[c]
            for a in AL:
                key = t[:c] + (a,) + t[c + 1:]
                nxt[key] = nxt.get(key, F(0)) + wgt * K(a, b)
        state = nxt
    return state


def is_rotation(x: str, y: str) -> bool:
    return len(x) == len(y) and (len(x) == 0 or y in (x + x))


def primitive(x: str) -> bool:
    n = len(x)
    return all(x != x[:d] * (n // d) for d in range(1, n) if n % d == 0)


def canonical_kmer_counts(y: tuple, k: int) -> tuple:
    """Counts of canonical k-mers (w and reverse(w) identified): reversal-invariant."""
    counts: dict[tuple, int] = {}
    for t in range(len(y) - k + 1):
        w = y[t:t + k]
        w = min(w, w[::-1])
        counts[w] = counts.get(w, 0) + 1
    return tuple(sorted(counts.items()))


# ---------------------------------------------------------------- [A] ZC structure
def block_A() -> None:
    for L in range(2, 6):
        h = L + 6
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        pS, pG = spectrum(S, L), spectrum(g, L)

        A_L = tuple("A" * L)
        CA = tuple("C" + "A" * (L - 1))
        AC = tuple("A" * (L - 1) + "C")
        two = tuple("C" + "A" * (L - 2) + "C")
        expected = {A_L: F(-1, 2 * h), CA: F(1, 2 * h), AC: F(1, 2 * h),
                    two: F(-1, 2 * h)}
        for w in set(pS) | set(pG) | set(expected):
            ok(f"[A] p-diff L={L} w={''.join(w)}",
               pS.get(w, F(0)) - pG.get(w, F(0)) == expected.get(w, F(0)))

        qS, qG = read_law(S, L), read_law(g, L)
        alpha = {a: K(a, "A") for a in AL}
        tau = {"A": 1, "C": -1}
        for y in product(AL, repeat=L):
            lhs = qS.get(y, F(0)) - qG.get(y, F(0))
            if y[0] in "AC" and y[-1] in "AC":
                mid = F(1)
                for k in range(1, L - 1):
                    mid *= alpha[y[k]]
                rhs = -F(98, 225 * h) * tau[y[0]] * tau[y[-1]] * mid
            else:
                rhs = F(0)
            ok(f"[A] q-diff L={L} y={''.join(y)}", lhs == rhs)

        # exact likelihood-ratio form
        # q_S/q_g = 2 (6+T) / (13 + 2T + P - rho_0 - rho_{L-1})
        rho = {"A": F(1, 57), "C": F(57), "G": F(1), "T": F(1)}
        for y in product(AL, repeat=L):
            if qG.get(y, F(0)) == 0:
                continue
            T = sum(rho[a] for a in y)
            P = rho[y[0]] * rho[y[-1]]
            ok(f"[A] LR form L={L} y={''.join(y)}",
               qS[y] / qG[y]
               == 2 * (6 + T) / (13 + 2 * T + P - rho[y[0]] - rho[y[-1]]))

        # endpoint marginals: direct vs closed form
        def Pg(a: str, b: str) -> F:
            m = 2 * h
            al = {u: K(u, "A") for u in AL}
            ga = {u: K(u, "C") for u in AL}
            return (al[a] * al[b] * (m - 3) + al[a] * ga[b] + ga[a] * ga[b]
                    + ga[a] * al[b]) / m

        for a, b in product("AC", repeat=2):
            direct_g = sum(v for y, v in qG.items() if y[0] == a and y[-1] == b)
            direct_S = sum(v for y, v in qS.items() if y[0] == a and y[-1] == b)
            ok(f"[A] endpoint P_g L={L} ({a},{b})", direct_g == Pg(a, b))
            delta = -F(98, 225 * h) * tau[a] * tau[b]
            ok(f"[A] endpoint P_S L={L} ({a},{b})", direct_S == Pg(a, b) + delta)
        ok(f"[A] endpoint total L={L}",
           sum(Pg(a, b) for a, b in product(AL, repeat=2)) == 1)


# ---------------------------------------------------------------- [B] ZC pins
def block_B() -> None:
    L = 19362
    h, m = L + 6, 2 * L + 12
    al = {u: K(u, "A") for u in AL}
    ga = {u: K(u, "C") for u in AL}
    tau = {"A": 1, "C": -1}

    def Pg(a: str, b: str) -> F:
        return (al[a] * al[b] * (m - 3) + al[a] * ga[b] + ga[a] * ga[b]
                + ga[a] * al[b]) / m

    def delta(a: str, b: str) -> F:
        return -F(98, 225 * h) * tau[a] * tau[b]

    cells = list(product(AL, repeat=2))
    ok("[B] 16-cell masses sum to one", sum(Pg(a, b) for a, b in cells) == 1)
    for c in cells:
        ok(f"[B] cell mass range {c}", F(1, 3600) <= Pg(*c) <= F(19, 20) ** 2)
    ok("[B] delta sums to zero over AC^2",
       sum(delta(a, b) for a, b in product("AC", repeat=2)) == 0)
    for a, b in product("AC", repeat=2):
        ok(f"[B] P_S nonnegative {a}{b}", Pg(a, b) + delta(a, b) >= 0)

    pcc = Pg("C", "C")
    p = pcc - F(98, 225 * h)          # mean of N_CC/n under the truth S
    a = F(19, 20) * pcc               # lower edge of the +-P/20 band
    ok("[B] band edge above the S-mean: a > p > 0", a > p > 0)
    z = a / p
    ok("[B] z >= 102/100", z >= F(102, 100))

    for C0 in (1, 10 ** 12):
        n = C0 * 4 * m ** 4 * (m + 3)
        Nc = n * sum(delta(a, b) ** 2 / Pg(a, b)
                     for a, b in product("AC", repeat=2))
        ok(f"[B] C0={C0}: noncentrality >= L^4", Nc >= L ** 4)
        ok(f"[B] C0={C0}: n >= 128 L^5", n >= 128 * L ** 5)
        # Chernoff: D(a||p) >= p (z-1)^2 / (2z) (from ln z >= 2(z-1)/(z+1)).
        ok(f"[B] C0={C0}: soundness exponent >= 10^14",
           n * p * (z - 1) ** 2 / (2 * z) >= 10 ** 14)

    # completeness: 32 exp(-L^5/22875) <= 2^-3 via exp(-t) <= 2^-t
    ok("[B] L^5 >= 2287500", L ** 5 >= 2287500)
    ok("[B] 32 * 2^-100 <= 2^-3", 32 * 2 ** -100 <= 2 ** -3)
    ok("[B] h = L+6, m = 2L+12", h == L + 6 and m == 2 * L + 12)

    # mutation witness: dropping the CC cell loses the L^4 pin at C0 = 1
    n = 4 * m ** 4 * (m + 3)
    Nc_no_cc = n * sum(delta(a, b) ** 2 / Pg(a, b)
                      for a, b in product("AC", repeat=2) if (a, b) != ("C", "C"))
    ok("[B] mutation: noncentrality without CC < L^4 (C0=1)", Nc_no_cc < L ** 4)


# ---------------------------------------------------------------- [C] reversal
def block_C() -> None:
    for L in range(5, 13):
        x = "ACAG" + "A" * (L - 4)
        rev = x[::-1]
        xp = rev[rev.index("G"):] + rev[:rev.index("G")]
        ok(f"[C] L={L}: non-rotation", not is_rotation(x, xp))
        ok(f"[C] L={L}: primitive", primitive(x) and primitive(xp))

    for L in range(5, 8):
        x = "ACAG" + "A" * (L - 4)
        rev = x[::-1]
        xp = rev[rev.index("G"):] + rev[:rev.index("G")]
        qx, qxp = read_law(x, L), read_law(xp, L)
        for y in product(AL, repeat=L):
            ok(f"[C] L={L} reversal pushforward y={''.join(y)}",
               qxp.get(y, F(0)) == qx.get(y[::-1], F(0)))
        # unordered endpoint-pair multiset is reversal-invariant and equal
        def unordered_pairs(w):
            d: dict[frozenset, int] = {}
            h = len(w)
            for i in range(h):
                key = frozenset((w[i], w[(i + L - 1) % h]))
                d[key] = d.get(key, 0) + 1
            return d
        ok(f"[C] L={L}: unordered endpoint pairs equal",
           unordered_pairs(x) == unordered_pairs(xp))
        # blindness of a concrete reversal-invariant aggregate: the law of
        # the 1-mer count vector
        for k in (1, 2):
            if k > L:
                continue
            lawx: dict[tuple, F] = {}
            lawp: dict[tuple, F] = {}
            for y, pr in qx.items():
                key = canonical_kmer_counts(y, k)
                lawx[key] = lawx.get(key, F(0)) + pr
            for y, pr in qxp.items():
                key = canonical_kmer_counts(y, k)
                lawp[key] = lawp.get(key, F(0)) + pr
            ok(f"[C] L={L} k={k}: canonical k-mer aggregate law blind",
               lawx == lawp)

    # at h = L the own-length fibre is the rotation class (C_506 membership)
    for L in range(5, 8):
        groups: dict[tuple, list[str]] = {}
        for t in product(AL, repeat=L):
            w = "".join(t)
            key = tuple(sorted((k, v) for k, v in spectrum(w, L).items()))
            groups.setdefault(key, []).append(w)
        for key, grp in groups.items():
            if len(grp) < 2:
                continue
            base = grp[0]
            ok(f"[C] L={L}: fibre group is a rotation class",
               all(is_rotation(base, w) for w in grp))


# ---------------------------------------------------------------- [D] non-W_r
def hamming(a: tuple, b: tuple) -> int:
    return sum(x != y for x, y in zip(a, b))


def block_D() -> None:
    L = 4
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    Tg = set(w for _, w in windows(g, L))
    W1 = set()
    for v in Tg:
        for w in product(AL, repeat=L):
            if hamming(v, w) <= 1:
                W1.add(w)
    ok("[D] W_0(g) strictly inside W_1(g)", Tg < W1)
    # one outside-W_1 read per unordered endpoint cell
    rep = {}
    for y in product(AL, repeat=L):
        if y in W1:
            continue
        key = frozenset((y[0], y[-1]))
        rep.setdefault(key, y)
    cells = sorted(rep, key=lambda s: tuple(sorted(s)))
    ok("[D] outside-W_1 reads exist for every endpoint cell", len(cells) == 10)

    def endpoint_probs(gword: str) -> dict:
        h = len(gword)
        d: dict = {}
        for i in range(h):
            key = frozenset((gword[i], gword[(i + L - 1) % h]))
            d[key] = d.get(key, 0) + F(1, h)
        return d

    # Definition 1's P_g is the *noisy* read-endpoint marginal q_g, not the
    # clean window-endpoint distribution: use Theorem 1's exact closed form.
    al = {u: K(u, "A") for u in AL}
    ga = {u: K(u, "C") for u in AL}
    m = 2 * L + 12

    def noisy(a: str, b: str) -> F:
        return (al[a] * al[b] * (m - 3) + al[a] * ga[b]
                + ga[a] * ga[b] + ga[a] * al[b]) / m

    P = {}
    for c in cells:
        u = sorted(c)
        P[c] = (noisy(u[0], u[0]) if len(u) == 1
                else noisy(u[0], u[1]) + noisy(u[1], u[0]))
    # n0 is large enough that every 5% band exceeds the rounding error
    n0 = 10 ** 6
    counts = {c: int(n0 * P[c]) for c in cells}
    counts[cells[0]] += n0 - sum(counts.values())

    def accepts(counts: dict) -> bool:
        return all(abs(F(counts.get(c, 0), n0) - P[c]) <= P[c] / 20 for c in cells)

    ok("[D] sample 1 (all off W_1) accepted by V_end", accepts(counts))
    # sample 2: one shift from a heavy cell to {C,C} leaves its 5% band
    cc = frozenset(("C", "C"))
    heavy = max(cells, key=lambda c: counts[c])
    delta = int(n0 * P[cc] / 10) + 1
    counts2 = dict(counts)
    counts2[heavy] -= delta
    counts2[cc] += delta
    ok("[D] sample 2 (all off W_1) rejected by V_end", not accepts(counts2))
    ok("[D] both samples have the identical (zero) W_1 count vector",
       all(y not in W1 for y in (rep[c] for c in cells)))


# ---------------------------------------------------------------- [E] mutations
def block_E(verbose: bool) -> None:
    # m1: wrong coefficient in the q difference
    L = 2
    h = L + 6
    S = "A" * (L + 5) + "C"
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    qS, qG = read_law(S, L), read_law(g, L)
    y = ("A", "A")
    true_diff = qS[y] - qG[y]
    wrong_coeff = -F(97, 225 * h)
    ok("[E] m1 wrong coefficient rejected",
       true_diff != wrong_coeff)
    ok("[E] m2 sign flip rejected", true_diff != -true_diff)
    # m3: one-letter change of x' breaks the reversal pushforward
    L = 5
    x = "ACAG" + "A" * (L - 4)
    rev = x[::-1]
    xp = rev[rev.index("G"):] + rev[:rev.index("G")]
    xbad = ("C" if xp[2] != "C" else "A").join([xp[:2], xp[3:]])
    qx, qxp, qbad = read_law(x, L), read_law(xp, L), read_law(xbad, L)
    ok("[E] m3 untouched x' gives the pushforward",
       all(qxp.get(y, F(0)) == qx.get(y[::-1], F(0))
           for y in product(AL, repeat=L)))
    ok("[E] m3 one-letter change breaks it",
       any(qbad.get(y, F(0)) != qx.get(y[::-1], F(0))
           for y in product(AL, repeat=L)))
    # m4: a +-P/10 band puts the lower edge below the S-mean, so the
    # soundness pin z >= 102/100 must fail
    Lz = 19362
    hz, mz = Lz + 6, 2 * Lz + 12
    al = {u: K(u, "A") for u in "AC"}
    ga = {u: K(u, "C") for u in "AC"}
    Pcc = (al["C"] * al["C"] * (mz - 3) + al["C"] * ga["C"]
           + ga["C"] * ga["C"] + ga["C"] * al["C"]) / mz
    p = Pcc - F(98, 225 * hz)
    ok("[E] m4 true +-P/20 band passes", F(19, 20) * Pcc / p >= F(102, 100))
    ok("[E] m4 wrong +-P/10 band fails",
       F(9, 10) * Pcc / p < F(102, 100))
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
    if FAILS:
        for name in FAILS[:20]:
            print("FAIL:", name)
        print(f"FAILED ({len(FAILS)} of {CHECKS} checks)")
        return 1
    print(f"OK (x10-o7-agg-506, {CHECKS} checks)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
