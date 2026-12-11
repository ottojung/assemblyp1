#!/usr/bin/env python3
"""Finite checks for nstar6-same-length-support-506.md.

Standard library only.  Exact rational arithmetic for the support, collapse and
mass lemmas; floating-point logarithms only for the KL census, as labelled.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import math

LAM = Fraction(14, 15)
CH = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)] for a in range(4)]
FAILS = []


def check(name, cond):
    print(("[ok] " if cond else "[FAIL] ") + name)
    if not cond:
        FAILS.append(name)


# ---------------------------------------------------------------- words


def rotations(w):
    h = len(w)
    return [tuple(w[(i + j) % h] for j in range(h)) for i in range(h)]


def primitive(w):
    h = len(w)
    return all(w != w[:p] * (h // p) for p in range(1, h) if h % p == 0)


def necklace_rep(w):
    return min(rotations(w))


def window_counts(w, k):
    h = len(w)
    c = Counter()
    for x in range(h):
        c[tuple(w[(x + i) % h] for i in range(k))] += 1
    return c


def spectrum(w, k):
    return tuple(sorted(window_counts(w, k).items()))


def read_law(w, L):
    """Exact read law as a dict over 4^L reads."""
    h = len(w)
    q = {}
    for y in product(range(4), repeat=L):
        p = Fraction(0)
        for x in range(h):
            pr = Fraction(1)
            for i in range(L):
                pr *= CH[w[(x + i) % h]][y[i]]
            p += pr
        q[y] = p / h
    return q


def kl_float(p, q):
    return sum(float(pv) * math.log(float(pv) / float(q[y])) for y, pv in p.items() if pv > 0)


def window_difference(S, T, L):
    h = len(S)
    D = {}
    for u, c in window_counts(S, L).items():
        D[u] = D.get(u, Fraction(0)) + Fraction(c, h)
    for u, c in window_counts(T, L).items():
        D[u] = D.get(u, Fraction(0)) - Fraction(c, h)
    return {u: v for u, v in D.items() if v}


# ---------------------------------------------------------------- marginals


def marginal(D, J):
    out = {}
    for u, v in D.items():
        key = tuple(u[i] for i in J)
        out[key] = out.get(key, Fraction(0)) + v
    return {k: v for k, v in out.items() if v}


def m_exact(D, L):
    """First order m with a non-zero marginal, or None."""
    for m in range(1, L + 1):
        for J in combinations(range(L), m):
            if marginal(D, J):
                return m
    return None


def first_nonzero_marginal(D, L, m):
    for J in combinations(range(L), m):
        DJ = marginal(D, J)
        if DJ:
            return J, DJ
    return None, None


def apply_channel_tensor(tensor, m):
    """Apply K on every one of the m coordinates of a dict-based tensor."""
    cur = dict(tensor)
    for i in range(m):
        nxt = {}
        for u, v in cur.items():
            for a in range(4):
                if CH[a][u[i]] == 0:
                    continue
                key = u[:i] + (a,) + u[i + 1:]
                nxt[key] = nxt.get(key, Fraction(0)) + v * CH[a][u[i]]
        cur = {k: v for k, v in nxt.items() if v}
    return cur


def check_collapse(name, S, T, L):
    D = window_difference(S, T, L)
    m = m_exact(D, L)
    J, DJ = first_nonzero_marginal(D, L, m)
    lhs = apply_channel_tensor(DJ, m)
    rhs = {u: v * LAM ** m for u, v in DJ.items()}
    check(f"{name}: m = {m}, marginal collapse K^m D_J = lambda^m D_J exactly on J = {J}",
          lhs == rhs)
    check(f"{name}: |supp D_J| = {len(DJ)} >= 2^m = {2 ** m}",
          len(DJ) >= 2 ** m)
    mass = sum(abs(v) for v in DJ.values())
    check(f"{name}: ||D_J||_1 = {mass} >= 2^m/h = {Fraction(2 ** m, len(S))}",
          mass >= Fraction(2 ** m, len(S)))
    return m


# ---------------------------------------------------------------- support lemma


def rank_exact(rows, ncol):
    rows = [row[:] for row in rows if any(row)]
    r = 0
    for c in range(ncol):
        piv = None
        for i in range(r, len(rows)):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
        if r == len(rows):
            break
    return r


def fourier_basis(L, m, q=2):
    """Characters of (Z_q)^L with at least m non-trivial coordinates (q prime 2 or 2x2)."""
    if q == 2:
        pts = list(product((0, 1), repeat=L))
        basis = []
        for k in range(m, L + 1):
            for S in combinations(range(L), k):
                basis.append([(-1) ** sum(x[i] for i in S) for x in pts])
    else:  # q = 4 as Z_2 x Z_2, coordinates are pairs of bits
        pts = list(product(range(4), repeat=L))
        bits = [(a & 1, (a >> 1) & 1) for a in range(4)]
        chars = [(1, 1), (1, -1), (-1, 1), (-1, -1)]  # trivial first
        basis = []
        for k in range(m, L + 1):
            for S in combinations(range(L), k):
                for assign in product(range(4), repeat=k):
                    if any(assign[t] == 0 for t in range(k)):
                        continue  # every coordinate in S must be non-trivial
                    row = []
                    for x in pts:
                        v = 1
                        for t, i in enumerate(S):
                            v *= chars[assign[t]][0] ** bits[x[i]][0] * chars[assign[t]][1] ** bits[x[i]][1]
                        row.append(v)
                    basis.append(row)
    return pts, basis


def min_support_by_search(L, m, q=2):
    pts, basis = fourier_basis(L, m, q)
    N = len(pts)
    d = len(basis)
    for s in range(1, N + 1):
        for X in combinations(range(N), s):
            Xs = set(X)
            rows = [[basis[j][x] for j in range(d)] for x in range(N) if x not in Xs]
            if rank_exact(rows, d) < d:
                return s
    return None


def check_support_lemma():
    exact_ok = True
    for L in range(2, 5):
        for m in range(1, L + 1):
            s = min_support_by_search(L, m, q=2)
            exact_ok = exact_ok and s == 2 ** m
            print(f"  binary L={L}, m={m}: minimum support {s} (2^m = {2 ** m})")
    check("Lemma 1 exhaustively over the binary alphabet for m <= L <= 4", exact_ok)
    s = min_support_by_search(2, 2, q=4)
    check(f"Lemma 1 over the four-letter alphabet L=2, m=2: minimum support {s} = 4", s == 4)


# ---------------------------------------------------------------- census


def check_census(maxh=8, maxL=4):
    worst = None
    count = 0
    for h in range(2, maxh + 1):
        seen = set()
        reps = []
        for t in product((0, 1), repeat=h):
            r = necklace_rep(t)
            if r not in seen:
                seen.add(r)
                reps.append(r)
        for L in range(2, min(h, maxL) + 1):
            for i in range(len(reps)):
                for j in range(i + 1, len(reps)):
                    S, T = reps[i], reps[j]
                    if window_counts(S, L) == window_counts(T, L):
                        continue
                    D = window_difference(S, T, L)
                    m = m_exact(D, L)
                    qS, qT = read_law(S, L), read_law(T, L)
                    if qS == qT:
                        continue
                    val = kl_float(qS, qT)
                    bound = float(Fraction(1, 2) * (4 * LAM * LAM) ** m) / h ** 2
                    ratio = val / bound
                    count += 1
                    if worst is None or ratio < worst[0]:
                        worst = (ratio, h, L, m, S, T, val, bound)
    check(f"KL >= (1/2)(4 lambda^2)^m/h^2 on {count} binary same-length pairs "
          f"(worst ratio {worst[0]:.4f} at h={worst[1]}, L={worst[2]}, m={worst[3]})",
          worst[0] >= 1)
    print(f"  worst pair {''.join(map(str, worst[4]))} / {''.join(map(str, worst[5]))}: "
          f"KL = {worst[6]:.6f}, bound = {worst[7]:.6f}")


# ---------------------------------------------------------------- main


def main():
    # constants and channel
    le = 0
    for a in range(4):
        for b in range(4):
            lhs = CH[a][b]
            rhs = (LAM if a == b else Fraction(0)) + (1 - LAM) * Fraction(1, 4)
            le = max(le, abs(lhs - rhs))
    check("K = lambda I + (1-lambda) Pi", le == 0)
    check("lambda^2 = 196/225", LAM * LAM == Fraction(196, 225))
    check("4 lambda^2 = 784/225", 4 * LAM * LAM == Fraction(784, 225))
    check("8 lambda^4 = 307328/50625", 8 * LAM ** 4 == Fraction(307328, 50625))
    print(f"  8 lambda^4 = {float(8 * LAM ** 4):.6f}")

    # m is not bounded by 3: a pair with m = 4
    S4 = (0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1)
    T4 = (0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1)
    check("the m = 4 pair is primitive", primitive(S4) and primitive(T4))
    # singleton own-length fibre: exhaustive over binary words (a DNA word with
    # the same spectrum can only use the letters of the spectrum)
    L = 5
    spec4 = spectrum(S4, L)
    fibre = [w for w in product((0, 1), repeat=len(S4)) if spectrum(w, L) == spec4]
    check("the m = 4 pair is a #506 truth (singleton own-length L=5 fibre)",
          all(necklace_rep(w) == necklace_rep(S4) for w in fibre))

    m1 = check_collapse("nstar3 pair at L=3", (0, 0, 0, 0, 1, 0, 1), (0, 0, 0, 1, 0, 0, 1), 3)
    check("nstar3 pair has m = 2", m1 == 2)
    Lf = 5
    Sf = tuple([0] * Lf + [1] + [0] * (Lf - 3) + [1, 1])
    Tf = tuple([0] * Lf + [1, 1] + [0] * (Lf - 3) + [1])
    m2 = check_collapse(f"nstar4 family at L={Lf}", Sf, Tf, Lf)
    check(f"nstar4 family has m = 3", m2 == 3)
    m3 = check_collapse("m=4 pair at L=5", S4, T4, L)
    check("the second pair has m = 4", m3 == 4)

    check_support_lemma()
    check_census()

    print()
    if FAILS:
        print(f"{len(FAILS)} FAILED check(s)")
        raise SystemExit(1)
    print("all checks passed")


if __name__ == "__main__":
    main()
