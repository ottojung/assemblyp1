#!/usr/bin/env python3
"""Independent finite checks for nstar6-audit-506.md.

Audits the same-length separation note at
origin/research/506-s49-nstar6-20261211 (proof b7d3f96, repair e8a94ac).
Standard library only.  This file imports neither the shipped verifier nor any
research-branch file; every routine is reimplemented here.

Exact rational arithmetic is used for the channel, the marginal-collapse and
the mass bound.  Floating-point logarithms are used only for the KL census,
as labelled.  The support-lemma search is exact over the Boolean and
(Z/2 x Z/2) Fourier bases and sampled over Z/3.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, log, pi, cos, sin

LAM = Fraction(14, 15)
CH = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
      for a in range(4)]
FAILS = []


def check(name, cond):
    print(("[ok] " if cond else "[FAIL] ") + name)
    if not cond:
        FAILS.append(name)


# ------------------------------------------------------------------ words

def rotations(w):
    h = len(w)
    return [tuple(w[(i + j) % h] for j in range(h)) for i in range(h)]


def primitive(w):
    h = len(w)
    return all(w != w[:p] * (h // p) for p in range(1, h) if h % p == 0)


def necklace_rep(w):
    return min(rotations(w))


def necklaces(h, alph=(0, 1)):
    seen = set()
    out = []
    for t in product(alph, repeat=h):
        r = necklace_rep(t)
        if r not in seen:
            seen.add(r)
            out.append(r)
    return out


def window_counts(w, k):
    h = len(w)
    c = Counter()
    for x in range(h):
        c[tuple(w[(x + i) % h] for i in range(k))] += 1
    return c


def spectrum(w, k):
    return tuple(sorted(window_counts(w, k).items()))


def window_law(w, L):
    h = len(w)
    return {u: Fraction(c, h) for u, c in window_counts(w, L).items()}


def read_law(w, L):
    """Read law as floats over the four-letter alphabet."""
    h = len(w)
    out = {}
    for y in product(range(4), repeat=L):
        s = 0.0
        for x in range(h):
            pr = 1.0
            for i in range(L):
                pr *= float(CH[w[(x + i) % h]][y[i]])
            s += pr
        out[y] = s / h
    return out


def kl(P, Q):
    return sum(pv * log(pv / Q[y]) for y, pv in P.items() if pv > 0)


def window_difference(S, T, L):
    D = {}
    for u, c in window_counts(S, L).items():
        D[u] = D.get(u, Fraction(0)) + Fraction(c, len(S))
    for u, c in window_counts(T, L).items():
        D[u] = D.get(u, Fraction(0)) - Fraction(c, len(T))
    return {u: v for u, v in D.items() if v}


# --------------------------------------------------------------- marginals

def marginal(D, J):
    out = {}
    for u, v in D.items():
        key = tuple(u[i] for i in J)
        out[key] = out.get(key, Fraction(0)) + v
    return {k: v for k, v in out.items() if v}


def first_marginal_order(D, L):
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


def channel_tensor(tensor, m):
    cur = dict(tensor)
    for i in range(m):
        nxt = {}
        for u, v in cur.items():
            for a in range(4):
                c = CH[a][u[i]]
                if c == 0:
                    continue
                key = u[:i] + (a,) + u[i + 1:]
                nxt[key] = nxt.get(key, Fraction(0)) + v * c
        cur = {k: v for k, v in nxt.items() if v}
    return cur


def check_pair_structure(name, S, T, L):
    """Collapse, support and mass bound for one pair, exactly."""
    D = window_difference(S, T, L)
    m = first_marginal_order(D, L)
    J, DJ = first_nonzero_marginal(D, L, m)
    ok_col = channel_tensor(DJ, m) == {u: v * LAM ** m for u, v in DJ.items()}
    check(f"{name}: m = {m}, K^m D_J = lambda^m D_J exactly (J = {J})", ok_col)
    check(f"{name}: |supp D_J| = {len(DJ)} >= 2^m = {2 ** m}",
          len(DJ) >= 2 ** m)
    mass = sum(abs(v) for v in DJ.values())
    check(f"{name}: ||D_J||_1 = {mass} >= 2^m/h = {Fraction(2 ** m, len(S))}",
          mass >= Fraction(2 ** m, len(S)))
    # D_J is a difference of two window marginals, so its support is at most
    # the sum of the two window counts; this bounds m.
    check(f"{name}: 2^m <= 2h (support of a difference of two window laws)",
          2 ** m <= 2 * len(S))
    return m


# --------------------------------------------------- support lemma (exact)

def rank_fraction(rows, ncol):
    rows = [r[:] for r in rows if any(r)]
    r = 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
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


def boolean_basis(L, m):
    """Fourier characters of (Z/2)^L of degree at least m, as +/-1 rows."""
    pts = list(product((0, 1), repeat=L))
    basis = []
    for k in range(m, L + 1):
        for S in combinations(range(L), k):
            basis.append([(-1) ** sum(x[i] for i in S) for x in pts])
    return pts, basis


def z2z2_basis(L, m):
    """Fourier characters of (Z/2 x Z/2)^L of degree at least m."""
    pts = list(product(range(4), repeat=L))
    bits = [(a & 1, (a >> 1) & 1) for a in range(4)]
    chars = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
    basis = []
    for k in range(m, L + 1):
        for S in combinations(range(L), k):
            for assign in product(range(4), repeat=k):
                if any(assign[t] == 0 for t in range(k)):
                    continue
                row = []
                for x in pts:
                    v = 1
                    for t, i in enumerate(S):
                        c = chars[assign[t]]
                        v *= c[0] ** bits[x[i]][0] * c[1] ** bits[x[i]][1]
                    row.append(v)
                basis.append(row)
    return pts, basis


def min_support_exact(pts, basis):
    """Smallest support of a non-zero function in span(basis)."""
    N = len(pts)
    d = len(basis)
    for s in range(1, N + 1):
        for X in combinations(range(N), s):
            Xs = set(X)
            rows = [[basis[j][x] for j in range(d)] for x in range(N) if x not in Xs]
            if rank_fraction(rows, d) < d:
                return s
    return None


def check_support_lemma():
    print("  Lemma 1 (support >= 2^m) exact searches:")
    ok = True
    for L in range(2, 5):
        for m in range(1, L + 1):
            pts, basis = boolean_basis(L, m)
            s = min_support_exact(pts, basis)
            ok = ok and s == 2 ** m
            print(f"    Boolean L={L}, m={m}: min support {s} (2^m = {2 ** m})")
    check("Lemma 1 exhaustively over the Boolean alphabet, m <= L <= 4", ok)
    pts, basis = z2z2_basis(2, 2)
    s = min_support_exact(pts, basis)
    check(f"Lemma 1 over (Z/2 x Z/2), L=2, m=2: min support {s} = 4", s == 4)
    # sampled check over Z/3 (not exhaustive): random combinations must have
    # support at least 2^m.
    import random
    random.seed(506)
    ok3 = True
    for L, m in [(2, 1), (2, 2), (3, 2), (3, 3)]:
        pts3 = list(product(range(3), repeat=L))
        chars = []
        for k in range(m, L + 1):
            for S in combinations(range(L), k):
                for assign in product((1, 2), repeat=k):
                    row = []
                    for x in pts3:
                        v = 1
                        for t, i in enumerate(S):
                            ang = 2 * pi * assign[t] * x[i] / 3
                            v *= cos(ang) + 1j * sin(ang)
                        row.append(v)
                    chars.append(row)
        for _ in range(40):
            coeffs = [random.randint(-3, 3) for _ in chars]
            vals = [sum(c * row[x] for c, row in zip(coeffs, chars))
                    for x in range(len(pts3))]
            support = sum(1 for v in vals if abs(v) > 1e-9)
            if support and support < 2 ** m:
                ok3 = False
    check("Lemma 1 sampled over Z/3 (random combinations), L <= 3", ok3)


# --------------------------------------------------------------- censuses

def census_same_length(maxh, maxL, alph=(0, 1), label="binary"):
    worst = None
    count = 0
    eq_comp_ok = True
    support_ok = True
    for h in range(2, maxh + 1):
        reps = necklaces(h, alph)
        for L in range(2, min(h, maxL) + 1):
            qcache = {}
            for w in reps:
                qcache[w] = read_law(w, L)
            for i in range(len(reps)):
                for j in range(i + 1, len(reps)):
                    S, T = reps[i], reps[j]
                    D = window_difference(S, T, L)
                    if not D:
                        continue
                    m = first_marginal_order(D, L)
                    # m >= 2 exactly when the one-letter compositions agree
                    comp_equal = window_counts(S, 1) == window_counts(T, 1)
                    if comp_equal != (m >= 2):
                        eq_comp_ok = False
                    if 2 ** m > 2 * h:
                        support_ok = False
                    val = kl(qcache[S], qcache[T])
                    bound = float(Fraction(1, 2) * (4 * LAM * LAM) ** m) / h ** 2
                    ratio = val / bound
                    count += 1
                    if worst is None or ratio < worst[0]:
                        worst = (ratio, h, L, m, S, T, val, bound)
    check(f"{label}: KL >= (1/2)(4 lambda^2)^m/h^2 on {count} same-length pairs "
          f"(worst ratio {worst[0]:.4f} at h={worst[1]}, L={worst[2]}, m={worst[3]})",
          worst[0] >= 1)
    print(f"    worst pair {''.join(map(str, worst[4]))} / "
          f"{''.join(map(str, worst[5]))}: KL = {worst[6]:.6f}, bound = {worst[7]:.6f}")
    check(f"{label}: m >= 2 exactly when the one-letter compositions agree",
          eq_comp_ok)
    check(f"{label}: 2^m <= 2h on every pair", support_ok)


def census_cross_length(maxh, maxL):
    worst = None
    count = 0
    prop_ok = True
    for h in range(2, maxh + 1):
        NS = necklaces(h)
        for hp in range(h + 1, maxh + 1):
            NT = necklaces(hp)
            g = gcd(h, hp)
            for L in range(2, min(h, maxL) + 1):
                qcache = {}
                for w, tag in [(w, 'S') for w in NS] + [(w, 'T') for w in NT]:
                    qcache[(tag, w)] = read_law(w, L)
                for S in NS:
                    for T in NT:
                        D = window_difference(S, T, L)
                        if not D:
                            continue
                        m = first_marginal_order(D, L)
                        comp = window_counts(S, 1)
                        cS = {a: comp.get((a,), 0) for a in range(2)}
                        comp2 = window_counts(T, 1)
                        cT = {a: comp2.get((a,), 0) for a in range(2)}
                        proportional = all(cT[a] * h == cS[a] * hp for a in range(2))
                        if proportional and m < 2:
                            prop_ok = False
                        val = kl(qcache[('S', S)], qcache[('T', T)])
                        bound = (float(Fraction(1, 2) * (4 * LAM * LAM) ** m)
                                 * g * g / (h * h * hp * hp))
                        ratio = val / bound
                        count += 1
                        if worst is None or ratio < worst[0]:
                            worst = (ratio, h, hp, L, m, g, val, bound)
    check(f"cross-length remark: KL >= (1/2)(4 lambda^2)^m g^2/(h^2 h'^2) on "
          f"{count} pairs (worst ratio {worst[0]:.4f} at h={worst[1]}, h'={worst[2]}, "
          f"L={worst[3]}, m={worst[4]}, g={worst[5]})", worst[0] >= 1)
    check("cross-length remark: proportional composition implies m >= 2", prop_ok)


# ------------------------------------------------------------------ main

def main():
    # channel and constants
    le = 0
    for a in range(4):
        for b in range(4):
            rhs = (LAM if a == b else Fraction(0)) + (1 - LAM) * Fraction(1, 4)
            le = max(le, abs(CH[a][b] - rhs))
    check("K = lambda I + (1-lambda) Pi", le == 0)
    check("lambda^2 = 196/225", LAM * LAM == Fraction(196, 225))
    check("4 lambda^2 = 784/225 > 1", 4 * LAM * LAM == Fraction(784, 225)
          and 4 * LAM * LAM > 1)
    check("8 lambda^4 = 307328/50625", 8 * LAM ** 4 == Fraction(307328, 50625))
    print(f"    8 lambda^4 = {float(8 * LAM ** 4):.6f}")

    # the m = 4 witness and its #506 fibre
    S4 = (0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1)
    T4 = (0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1)
    L = 5
    check("the m = 4 pair is primitive", primitive(S4) and primitive(T4))
    spec4 = spectrum(S4, L)
    fibre = [w for w in product((0, 1), repeat=len(S4)) if spectrum(w, L) == spec4]
    check("the m = 4 pair is a #506 truth (singleton own-length L=5 fibre)",
          all(necklace_rep(w) == necklace_rep(S4) for w in fibre))

    # exact collapse / support / mass on several pairs
    m1 = check_pair_structure("nstar3 pair at L=3",
                              (0, 0, 0, 0, 1, 0, 1), (0, 0, 0, 1, 0, 0, 1), 3)
    check("nstar3 pair has m = 2", m1 == 2)
    Lf = 5
    Sf = tuple([0] * Lf + [1] + [0] * (Lf - 3) + [1, 1])
    Tf = tuple([0] * Lf + [1, 1] + [0] * (Lf - 3) + [1])
    m2 = check_pair_structure(f"nstar4 family at L={Lf}", Sf, Tf, Lf)
    check("nstar4 family has m = 3", m2 == 3)
    m4 = check_pair_structure("m=4 pair at L=5", S4, T4, L)
    check("the second pair has m = 4", m4 == 4)
    # the full KL of the m = 4 pair still clears the bound
    val4 = kl(read_law(S4, L), read_law(T4, L))
    b4 = float(Fraction(1, 2) * (4 * LAM * LAM) ** m4) / len(S4) ** 2
    check(f"m=4 pair: KL = {val4:.4f} >= bound {b4:.4f}", val4 >= b4)

    check_support_lemma()

    print("  same-length census:")
    census_same_length(10, 5)
    census_same_length(6, 3, alph=(0, 1, 2, 3), label="four-letter")

    # family consistency: the lower bound stays under the nstar4 upper bound
    fam_ok = True
    for Lf in range(4, 9):
        S = tuple([0] * Lf + [1] + [0] * (Lf - 3) + [1, 1])
        T = tuple([0] * Lf + [1, 1] + [0] * (Lf - 3) + [1])
        D = window_difference(S, T, Lf)
        m = first_marginal_order(D, Lf)
        h = 2 * Lf
        lower = float(Fraction(1, 2) * (4 * LAM * LAM) ** m) / h ** 2
        upper = (28 / 15) * log(57) / Lf
        fam_ok = fam_ok and m == 3 and lower <= upper
    check("family: m = 3 and the audited bound is below the nstar4 upper bound "
          "(7.55/L) for L = 4..8", fam_ok)

    print("  cross-length remark census:")
    census_cross_length(8, 4)

    print()
    if FAILS:
        print(f"{len(FAILS)} FAILED check(s)")
        raise SystemExit(1)
    print("all checks passed")


if __name__ == "__main__":
    main()
