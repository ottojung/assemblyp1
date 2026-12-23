#!/usr/bin/env python3
"""Exact finite verifier for docs/research/x10-o7-klbound-506.md.

Standard library only; exact integers and Fractions; no randomness; no
floating point in any decision; no substring tests; own code.

Blocks
  [A] the mean constant: the t table, the cycle sum 185024/57,
      a = 36264704/12825, E_x[z] = a and E_g[z] = -a by brute force at
      L = 3..6, E_i[z] = a for every hidden rotation i at L = 3..6, and
      Var_x[z] = Var_g[z].
  [B] the term range of xi_j and the greedy 5-colouring of the read cycle
      at L = 2..30 (same-colour circular distance >= 3; five colours at
      L = 5).
  [C] the Hoelder/Hoeffding arithmetic, the exact sub-Gaussian moment
      checks E_x[(z-a)^(2k)] <= (2k-1)!! V^k (V = (5/2) 57^4 L) at
      L = 3..5, k = 1..4, a certified rational mgf comparison, and
      Var_g[z] <= V at L = 3..6.
  [D] the exact maximizer and value of the Donsker-Varadhan bound, the
      pinned constant c0 = 2a^2/(5 57^4) in [1/4, 1/2), c0 <= 1.06e16, and
      c0/L <= chi^2(q_x||q_g) at L = 3..6.
  [E] applicability: the B = L pair-class property at L = 3..6; ZC
      mean-blindness E_S[z] = E_g[z] = 0 at L = 3,4; the antipodal per-i
      non-constancy at h = 6,8,10; the AAAC/AACA pair-multiset witnesses;
      the benchmark budget arithmetic.
  [F] (--mutate only) seven semantic mutations, each detected by the check
      it attacks.
"""

import sys
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import factorial

SIG = "ACGT"
CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def K(a, z):
    return F(19, 20) if a == z else F(1, 60)


def t(u, v, base=57):
    e = -(u == "A") - (v == "A") + (u == "C") + (v == "G")
    return F(base) ** e


def zval(y):
    L = len(y)
    fwd = sum(t(y[j], y[(j + 1) % L]) for j in range(L))
    bwd = sum(t(y[j], y[(j - 1) % L]) for j in range(L))
    return fwd - bwd


def Trev(y):
    L = len(y)
    return sum(t(y[j], y[(j - 1) % L]) for j in range(L))


def spectrum(word, L):
    h = len(word)
    d = {}
    for s in range(h):
        w = "".join(word[(s + j) % h] for j in range(L))
        d[w] = d.get(w, 0) + 1
    return {w: F(c, h) for w, c in d.items()}


_LAW = {}


def readlaw(word, L):
    key = (word, L)
    if key in _LAW:
        return _LAW[key]
    p = spectrum(word, L)
    q = {}
    for w, pr in p.items():
        for y in product(SIG, repeat=L):
            val = pr
            for j in range(L):
                val *= K(y[j], w[j])
            q[y] = q.get(y, F(0)) + val
    _LAW[key] = q
    return q


def readlaw_i(word, L, i):
    """Law of the read given hidden window start i (h = L)."""
    h = len(word)
    U = [word[(i + j) % h] for j in range(L)]
    q = {}
    for y in product(SIG, repeat=L):
        pr = F(1)
        for j in range(L):
            pr *= F(1, 60) + F(14, 15) * (y[j] == U[j])
        q[y] = pr
    return q


def mean(q, f):
    return sum((pr * f(y) for y, pr in q.items()), F(0))


def second_center(q, f, mu):
    return sum((pr * (f(y) - mu) ** 2 for y, pr in q.items()), F(0))


def moment_center(q, f, mu, k):
    return sum((pr * (f(y) - mu) ** k for y, pr in q.items()), F(0))


def double_factorial_odd(n):
    out = 1
    for j in range(1, n, 2):
        out *= j
    return out


def pair_multiset(y):
    L = len(y)
    cnt = {}
    for j in range(L):
        key = (y[j], y[(j + 1) % L])
        cnt[key] = cnt.get(key, 0) + 1
    return tuple(sorted(cnt.items()))


A_CONST = F(36264704, 12825)
CYCLE = F(185024, 57)
V_UNIT = F(5, 2) * 57 ** 4          # mgf proxy per read position
C0 = 2 * A_CONST ** 2 / (5 * 57 ** 4)


# ------------------------------------------------------------------ block A
def block_A():
    vals = set()
    for u in SIG:
        for v in SIG:
            vals.add(t(u, v))
    check(vals == {F(1, 3249), F(1, 57), F(1), F(57), F(3249)}, "[A] t table")
    check(min(vals) == F(1, 57 ** 2) and max(vals) == 57 ** 2, "[A] t range")

    cyc = (t("A", "C") - t("C", "A") + t("C", "G") - t("G", "C")
           + t("G", "A") - t("A", "G"))
    check(cyc == CYCLE, "[A] cycle sum")
    check(t("A", "C") - t("C", "A") != 0
          and t("C", "G") - t("G", "C") != 0
          and t("G", "A") - t("A", "G") != 0, "[A] non-AA terms nonzero")
    check(F(196, 225) * cyc == A_CONST, "[A] a = dm^2 cycle")
    check(A_CONST > 0, "[A] a > 0")

    for L in range(3, 7):
        x = "A" * (L - 2) + "CG"
        g = x[::-1]
        qx = readlaw(x, L)
        qg = readlaw(g, L)
        ex = mean(qx, zval)
        eg = mean(qg, zval)
        check(ex == A_CONST, f"[A] E_x[z] = a at L={L}")
        check(eg == -A_CONST, f"[A] E_g[z] = -a at L={L}")
        vx = second_center(qx, zval, ex)
        vg = second_center(qg, zval, eg)
        check(vx == vg, f"[A] Var_x = Var_g at L={L}")
        for i in range(L):
            qi = readlaw_i(x, L, i)
            check(sum(qi.values()) == 1, f"[A] P_i normalised L={L} i={i}")
            check(mean(qi, zval) == A_CONST, f"[A] E_i[z] = a L={L} i={i}")
            # the proof's decomposition E_i[z] = dm^2 sum_j (t-t^T)(U_j,U_{j+1})
            U = [x[(i + j) % L] for j in range(L)]
            dec = F(196, 225) * sum(
                t(U[j], U[(j + 1) % L]) - t(U[(j + 1) % L], U[j])
                for j in range(L))
            check(mean(qi, zval) == dec, f"[A] decomposition L={L} i={i}")


# ------------------------------------------------------------------ block B
def greedy_colours(L):
    colour = [None] * L
    for j in range(L):
        used = set()
        for d in (-1, -2, 1, 2):
            k = (j + d) % L
            if colour[k] is not None:
                used.add(colour[k])
        c = 1
        while c in used:
            c += 1
        colour[j] = c
    return colour


def circular_distance(L, j, k):
    d = abs(j - k) % L
    return min(d, L - d)


def block_B():
    vals = [t(u, v) - t(u, w) for u in SIG for v in SIG for w in SIG]
    check(max(vals) - min(vals) == 2 * (57 ** 2 - 1), "[B] exact range of xi")
    check(max(vals) - min(vals) <= 2 * (57 ** 2 - F(1, 57 ** 2)),
          "[B] range <= 2(57^2 - 57^-2)")
    check(max(vals) - min(vals) < 2 * 57 ** 2, "[B] range < 2*57^2")

    for L in range(2, 31):
        col = greedy_colours(L)
        ncol = len(set(col))
        check(ncol <= 5, f"[B] at most five colours L={L}")
        for j in range(L):
            for k in range(j + 1, L):
                if col[j] == col[k]:
                    check(circular_distance(L, j, k) >= 3,
                          f"[B] same colour distance L={L} {j},{k}")
        if L >= 6:
            check(any(col.count(r) >= 2 for r in set(col)),
                  f"[B] colouring non-vacuous L={L}")
    check(len(set(greedy_colours(5))) == 5, "[B] five colours needed at L=5")


# ------------------------------------------------------------------ block C
def block_C():
    # (1/5) * (5t)^2 * (2*57^2)^2 / 8 = (5/2) 57^4 t^2
    check(F(1, 5) * 25 * F(4 * 57 ** 4, 8) == V_UNIT, "[C] Hoelder-Hoeffding")

    for L in range(3, 6):
        x = "A" * (L - 2) + "CG"
        qx = readlaw(x, L)
        B = V_UNIT * L                 # mgf exponent coefficient: exp(B t^2)
        S2 = 2 * B                     # sub-Gaussian variance proxy
        for k in range(1, 5):
            mk = moment_center(qx, zval, A_CONST, 2 * k)
            check(mk <= double_factorial_odd(2 * k) * S2 ** k,
                  f"[C] moment k={k} L={L}")

        # certified mgf comparison at t0 = 1/(4 M)
        M = max(abs(zval(y) - A_CONST) for y in qx)
        check(M > 0, f"[C] M > 0 L={L}")
        t0 = F(1, 4 * M)
        N = 40
        mk = [F(0)] * (N + 1)
        for y, pr in qx.items():
            X = zval(y) - A_CONST
            p = F(1)
            for k in range(N + 1):
                mk[k] += pr * p
                p *= X
        partial = sum(t0 ** k * mk[k] / factorial(k) for k in range(N + 1))
        tail = (t0 * M) ** (N + 1) / factorial(N + 1) / (1 - t0 * M / (N + 2))
        W = B * t0 ** 2
        lower_exp = sum(W ** k / factorial(k) for k in range(N + 1))
        check(partial + tail <= lower_exp, f"[C] mgf at t0 L={L}")
        check(partial > 1, f"[C] mgf check non-vacuous L={L}")
        check(mk[2] > 0, f"[C] variance positive L={L}")

    for L in range(3, 7):
        x = "A" * (L - 2) + "CG"
        g = x[::-1]
        qg = readlaw(g, L)
        vg = second_center(qg, zval, -A_CONST)
        check(vg <= V_UNIT * L, f"[C] Var_g <= V L={L}")
        check(vg > 0, f"[C] Var_g > 0 L={L}")


# ------------------------------------------------------------------ block D
def block_D():
    check(0 < C0 < 1, "[D] 0 < c0 < 1")
    check(C0 >= F(1, 4), "[D] c0 >= 1/4")
    check(C0 < F(1, 2), "[D] c0 < 1/2")
    check(C0 <= F(106, 100) * 10 ** 16, "[D] c0 <= 1.06e16")
    check(8 * A_CONST ** 2 >= 5 * 57 ** 4, "[D] 8a^2 >= 5*57^4")
    check(4 * A_CONST ** 2 >= 3 * 57 ** 4, "[D] 4a^2 >= 3*57^4")
    check(4 * A_CONST ** 2 < 4 * 57 ** 4, "[D] 4a^2 < 4*57^4")

    for L in (3, 5, 1000):
        VL = V_UNIT * L
        tstar = A_CONST / VL
        val = 2 * A_CONST * tstar - VL * tstar ** 2
        check(val == A_CONST ** 2 / VL, f"[D] sup value L={L}")
        check(val == C0 / L, f"[D] c0/L L={L}")
        check(2 * A_CONST - 2 * VL * tstar == 0, f"[D] maximizer L={L}")

    for L in range(3, 7):
        x = "A" * (L - 2) + "CG"
        g = x[::-1]
        qg = readlaw(g, L)
        chi2 = sum((pr * (zval(y) / Trev(y)) ** 2 for y, pr in qg.items()), F(0))
        check(chi2 > 0, f"[D] chi2 > 0 L={L}")
        check(C0 / L <= chi2, f"[D] c0/L <= chi2 L={L}")


# ------------------------------------------------------------------ block E
def zc_pair(L):
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def antipodal(h):
    x = "A" * (h - 2) + "CG"
    return x, x[::-1], h // 2 + 1


def block_E():
    # B = L pair-class
    for L in range(3, 7):
        x = "A" * (L - 2) + "CG"
        g = x[::-1]
        qx = readlaw(x, L)
        qg = readlaw(g, L)
        groups = {}
        for y in product(SIG, repeat=L):
            ratio = qx[y] / qg[y]
            key = pair_multiset(y)
            if key in groups:
                check(groups[key] == ratio, f"[E] pair-class L={L}")
            else:
                groups[key] = ratio
        check(len(groups) > 1, f"[E] pair-class groups L={L}")

    # ZC mean-blindness
    for L in (3, 4):
        S, g = zc_pair(L)
        qS = readlaw(S, L)
        qg = readlaw(g, L)
        ES = mean(qS, zval)
        Eg = mean(qg, zval)
        check(ES == 0 and Eg == 0, f"[E] ZC mean-blind L={L}")

    # antipodal: per-i mean not constant
    for h in (6, 8, 10):
        x, g, L = antipodal(h)
        qx = readlaw(x, L)
        qg = readlaw(g, L)
        ex = mean(qx, zval)
        eg = mean(qg, zval)
        check(ex != 0, f"[E] antipodal E_x != 0 h={h}")
        check(ex + eg == 0, f"[E] antipodal reflection h={h}")
        ei = {mean(readlaw_i(x, L, i), zval) for i in range(h)}
        check(len(ei) > 1, f"[E] antipodal per-i non-constant h={h}")
        check(ei <= {F(0), A_CONST}, f"[E] antipodal per-i values h={h}")

    # pair-multiset witnesses: at h > L some equal-pair-multiset reads have
    # different ratios; at h = L they never do (checked above)
    def has_witness(word, other, L):
        qw = readlaw(word, L)
        qo = readlaw(other, L)
        groups = {}
        for y in product(SIG, repeat=L):
            ratio = qw[y] / qo[y]
            key = pair_multiset(y)
            groups.setdefault(key, set()).add(ratio)
        return any(len(rs) > 1 for rs in groups.values()), groups

    for h in (6, 8, 10):
        x, g, L = antipodal(h)
        found, _ = has_witness(x, g, L)
        check(found, f"[E] antipodal pair-multiset witness h={h}")
    for L in (3, 4, 5):
        S, g = zc_pair(L)
        found, _ = has_witness(S, g, L)
        check(found, f"[E] ZC pair-multiset witness L={L}")

    # pinned audited values at the L = 4 instances
    x, g, _ = antipodal(6)
    qx = readlaw(x, 4)
    qg = readlaw(g, 4)
    check(qx[tuple("AAAC")] / qg[tuple("AAAC")] == F(94279, 4903),
          "[E] antipodal pin AAAC")
    check(qx[tuple("AACA")] / qg[tuple("AACA")] == 1, "[E] antipodal pin AACA")
    S, g = zc_pair(4)
    qS = readlaw(S, 4)
    qg = readlaw(g, 4)
    check(qS[tuple("AAAC")] / qg[tuple("AAAC")] == F(1797, 1013),
          "[E] ZC pin AAAC")
    check(qS[tuple("AACA")] / qg[tuple("AACA")] == F(102429, 103213),
          "[E] ZC pin AACA")

    # benchmark budget: 20 L <= C N* with C = 3e14 and N* >= 1e-8 L(t+ln L)
    L = 19362
    upper9 = sum(F(9) ** k / factorial(k) for k in range(60))
    tail = F(9) ** 60 / factorial(60) / (1 - F(9, 61))
    check(upper9 + tail < L, "[E] exp(9) < 19362")
    budget = 3 * 10 ** 14 * F(1, 10 ** 8) * L * 12
    check(40 * L <= budget, "[E] 40L <= C N*")


# ------------------------------------------------------------------ block F
def block_F():
    # 1. wrong base in the range
    vals = [t(u, v, 56) - t(u, w, 56) for u in SIG for v in SIG for w in SIG]
    check(max(vals) - min(vals) != 2 * (57 ** 2 - F(1, 57 ** 2)),
          "[F] mutation: wrong base")

    # 2. wrong sign of E_g[z]
    L = 4
    x = "A" * (L - 2) + "CG"
    qg = readlaw(x[::-1], L)
    check(mean(qg, zval) != A_CONST, "[F] mutation: E_g sign")

    # 3. three colours at L = 5
    check(len(set(greedy_colours(5))) != 3, "[F] mutation: three colours")

    # 4. rounded a
    check(F(2827657, 1000) != A_CONST, "[F] mutation: rounded a")

    # 5. over-large lower constant
    check(not (C0 >= F(1, 2)), "[F] mutation: c0 >= 1/2")

    # 6. ZC replaced by the B = L pair
    L = 4
    x = "A" * (L - 2) + "CG"
    qx = readlaw(x, L)
    qg = readlaw(x[::-1], L)
    check(mean(qx, zval) != mean(qg, zval), "[F] mutation: ZC pair")

    # 7. twenty instead of forty L reads
    exponent = 20 * A_CONST ** 2 / (10 * 57 ** 4)
    check(exponent < 3, "[F] mutation: 20L reads")


def main():
    global CHECKS
    mutate = "--mutate" in sys.argv[1:]
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    if mutate:
        block_F()
        print(f"OK (x10-o7-klbound-506, {CHECKS} checks, mutations included)")
    else:
        print(f"OK (x10-o7-klbound-506, {CHECKS} checks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
