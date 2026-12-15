#!/usr/bin/env python3
"""Independent audit verifier for lemmaw-adaptive-506.md (#506 milestone 2,
leaf O7, o7adaptaudit packet).

Written from scratch for the audit; it shares no code with
verify_506_lemmaw_adaptive.py.  Standard library only; integers and
Fractions only; no randomness; no floating point in any decision.

Blocks:
  A  shape counts, aggregate words, per-read anchored and start costs
  B  the 5% channel: matrix identity, eigenstructure, contraction bound
  C  ln 2 bounds (exact series), c_B and elementary rational facts
  D  gap-lemma instances (independent necklace/moment/profile enumeration)
  E  Theorem L4D instances over all DNA words h <= 8 (note: h <= 6)
  F  the C_0 = 10^30 constant chain, in the note's form and a weakened form
  G  Bernstein exponent algebra as exact linear forms in ti >= 3
  H  Theorem E instance at L = 2: identical read laws, out-of-class longer
  I  worst-case runtime arithmetic for the L <= 4 check
  J  the batch-2 exponent bookkeeping of Theorem A
"""
from fractions import Fraction
from itertools import product
from math import gcd

CHECKS = 0


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAIL: " + label)


def frac_lcm(a, b):
    return a // gcd(a, b) * b


def binom_row(n):
    """Binomial coefficients C(n, k) for k = 0..n (Pascal, no math.comb)."""
    row = [1]
    for _ in range(n):
        row = [1] + [row[i] + row[i + 1] for i in range(len(row) - 1)] + [1]
    return row


# ---------------------------------------------------------------- A: shapes
def n_shapes(L):
    out = 0
    for s in range(1, 5):
        if L - 1 >= s - 1:
            out += binom_row(L - 1)[s - 1]
    return out


def n_tot(L):
    out = 0
    for s in range(1, 5):
        if L - 1 >= s - 1:
            out += 4 ** s * binom_row(L - 1)[s - 1]
    return out


def shape_abs_sum(L):
    out = 0
    for s in range(1, 5):
        if L - 1 >= s - 1:
            out += s * binom_row(L - 1)[s - 1]
    return out


def start_sum(L):
    # sum over shapes J of (L - max J), grouped by max J = m:
    # shapes with 0, m in J and at most 2 further elements among 1..m-1.
    out = L  # the shape {0}
    for m in range(1, L):
        interior = m - 1
        cnt = 1
        if interior >= 1:
            cnt += interior
        if interior >= 2:
            cnt += interior * (interior - 1) // 2
        out += (L - m) * cnt
    return out


def block_A():
    for L, want in ((2, 2), (3, 4), (4, 8), (5, 15), (20, 1160)):
        ok(n_shapes(L) == want, "N_sh(%d)=%d" % (L, want))
    for L in range(2, 31):
        ok(n_shapes(L) == L * (L * L - 3 * L + 8) // 6, "N_sh closed form L=%d" % L)
        ok(n_shapes(L) <= 4 * L ** 3, "N_sh<=4L^3 L=%d" % L)
        ok(n_tot(L) <= 256 * n_shapes(L), "N_tot<=256 N_sh L=%d" % L)
        ok(n_tot(L) >= n_shapes(L), "N_tot>=N_sh L=%d" % L)
        ok(shape_abs_sum(L) <= 4 * n_shapes(L), "sum|J|<=4 N_sh L=%d" % L)
        ok(shape_abs_sum(L) >= n_shapes(L), "sum|J|>=N_sh L=%d" % L)
        ok(n_tot(L + 1) > n_tot(L), "N_tot increasing L=%d" % L)
    for L in range(3, 31):
        ok(12 * n_shapes(L) >= L ** 3, "N_sh>=L^3/12 L=%d" % L)
    ok(n_tot(2) == 20, "N_tot(2)=20")
    ok(n_tot(12) <= 1024 * 12 ** 3, "N_tot(12)<=1024*12^3")
    for L in range(5, 21):
        ok(100 * start_sum(L) >= L ** 4, "start sum >=L^4/100 L=%d" % L)
        ok(start_sum(L) <= L ** 4, "start sum <=L^4 L=%d" % L)


# --------------------------------------------------------------- B: channel
def channel():
    eps = Fraction(1, 20)
    K = []
    for a in range(4):
        row = []
        for b in range(4):
            row.append(1 - eps if a == b else eps / 3)
        K.append(row)
    return K


def matmul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    return [[sum((A[i][r] * B[r][j] for r in range(k)), Fraction(0))
             for j in range(m)] for i in range(n)]


def kron(A, B):
    ra, ca, rb, cb = len(A), len(A[0]), len(B), len(B[0])
    out = [[Fraction(0)] * (ca * cb) for _ in range(ra * rb)]
    for i in range(ra):
        for j in range(ca):
            for r in range(rb):
                for c in range(cb):
                    out[i * rb + r][j * cb + c] = A[i][j] * B[r][c]
    return out


def matvec(A, v):
    return [sum((A[i][j] * v[j] for j in range(len(v))), Fraction(0))
            for i in range(len(A))]


def rank(A):
    M = [row[:] for row in A]
    rows, cols = len(M), len(M[0]) if M else 0
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if M[i][c] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        M[r], M[pivot] = M[pivot], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
        if r == rows:
            break
    return r


def identity(d):
    return [[Fraction(int(i == j)) for j in range(d)] for i in range(d)]


def block_B():
    K = channel()
    for a in range(4):
        ok(sum(K[a]) == 1, "channel row sums to 1, row %d" % a)
        for b in range(4):
            ok(K[a][b] == K[b][a], "channel symmetric (%d,%d)" % (a, b))
    lam = Fraction(14, 15)
    J = [[Fraction(1)] * 4 for _ in range(4)]
    target = [[lam * int(i == j) + Fraction(1, 60) for j in range(4)]
              for i in range(4)]
    ok(K == target, "K = (14/15) I + (1/60) J")
    ok(K[0][0] == Fraction(19, 20) and K[0][1] == Fraction(1, 60),
       "K entries 19/20, 1/60")
    # eigenbasis: 1 with eigenvalue 1, a basis of 1^perp with eigenvalue lam
    u1 = [Fraction(1)] * 4
    perp = [[Fraction(1), Fraction(-1), Fraction(0), Fraction(0)],
            [Fraction(1), Fraction(0), Fraction(-1), Fraction(0)],
            [Fraction(1), Fraction(0), Fraction(0), Fraction(-1)]]
    ok(matvec(K, u1) == u1, "K 1 = 1")
    for v in perp:
        ok(matvec(K, v) == [lam * x for x in v], "K v = lam v on 1^perp")
    ok(rank([u1] + perp) == 4, "eigenvectors span R^4")
    # tensor eigenbasis spans and diagonalises K^{tensor L}; minimum product
    for L in range(1, 4):
        T = identity(1)
        for _ in range(L):
            T = kron(T, K)
        d = 4 ** L
        basis = []
        eigenvalues = []
        for choice in product(range(4), repeat=L):
            w = [Fraction(1)]
            lam_prod = Fraction(1)
            for idx in choice:
                w = kron([w], [u1 if idx == 0 else perp[idx - 1]])[0]
                lam_prod *= Fraction(1) if idx == 0 else lam
            basis.append(w)
            eigenvalues.append(lam_prod)
        for vec, lam_prod in zip(basis, eigenvalues):
            ok(matvec(T, vec) == [lam_prod * x for x in vec],
               "tensor eigenvector L=%d" % L)
        ok(rank(basis) == d, "tensor eigenbasis spans L=%d" % L)
        ok(min(eigenvalues) == lam ** L, "min tensor eigenvalue = lam^L, L=%d" % L)
    # contraction on exact instances, squared to stay rational:
    # ||K^{tensor L} v||_inf^2 >= lam^{2L} ||v||_2^2 / 4^L
    for L in (2, 3):
        T = identity(1)
        for _ in range(L):
            T = kron(T, K)
        d = 4 ** L
        for p in range(d):
            for q in range(p + 1, d):
                v = [Fraction(int(i == p) - int(i == q)) for i in range(d)]
                y = matvec(T, v)
                inf2 = max(x * x for x in y)
                l22 = sum(x * x for x in v)
                ok(inf2 >= lam ** (2 * L) * l22 / d,
                   "contraction instance L=%d p=%d q=%d" % (L, p, q))
    for L in range(1, 5):
        ok(lam ** L / 2 ** L >= lam ** 4 / 2 ** 4,
           "lam^L/2^L >= lam^4/16, L=%d" % L)
    ok(lam ** 4 / (16 * 3 * 3) <= Fraction(1, 4), "gamma_0<=1/4")


# ------------------------------------------------------- C: ln 2 and c_B
def block_C():
    # e > 65/24: the partial sum to k=4 equals 65/24, the rest is positive.
    partial = sum((Fraction(1, fac) for fac in (1, 1, 2, 6, 24)), Fraction(0))
    ok(partial == Fraction(65, 24), "sum_{k<=4} 1/k! = 65/24")
    # e < 87/32: partial sum to k=10 plus the tail bound 1/(10! 10).
    s = Fraction(0)
    fac = 1
    for k in range(11):
        if k:
            fac *= k
        s += Fraction(1, fac)
    ok(s + Fraction(1, fac * 10) < Fraction(87, 32), "e < 87/32")
    ok(65 ** 7 > 1024 * 24 ** 7, "(65/24)^7 > 2^10")
    ok(8 * 1024 > 87 ** 2, "(87/32)^2 < 8")
    # ln 2 < 7/10 from e > 65/24; ln 2 > 2/3 from e < 87/32
    # c_B = (ln 2)/(684 v_5) with v_5 = 45472/855
    v5 = Fraction(45472, 855)
    cB = Fraction(2, 3) / (684 * v5)
    ok(cB > Fraction(1, 60000), "c_B > 1/60000 from ln2 > 2/3")
    ok(Fraction(7, 10) / (684 * v5) < Fraction(1, 5000),
       "upper sanity: (7/10)/(684 v5) < 1/5000")
    ok(Fraction(14, 15) ** 4 == Fraction(38416, 50625), "(14/15)^4")
    ok(15 ** 8 < 2 * 14 ** 8, "(15/14)^8 < 2")
    ok(Fraction(14, 15) ** 4 > Fraction(3, 4), "(14/15)^4 > 3/4")


# ------------------------------------------------------------- D: gap lemma
def rotations(w):
    return [w[i:] + w[:i] for i in range(len(w))]


def canonical(w):
    return min(rotations(w))


def primitive(w):
    return len(set(rotations(w))) == len(w)


def necklaces(alpha, h):
    seen = set()
    for w in product(alpha, repeat=h):
        seen.add(canonical(w))
    return sorted(seen)


def all_shapes(L):
    out = []
    for size in range(1, 5):
        if size > L:
            continue
        for rest in product(range(1, L), repeat=size - 1):
            if len(set(rest)) != len(rest):
                continue
            J = tuple(sorted((0,) + rest))
            out.append(J)
    return sorted(set(out))


def moment(w, J):
    h = len(w)
    tot = 0
    for t in range(h):
        p = 1
        for j in J:
            p *= 1 if w[(t + j) % h] == "A" else -1
        tot += p
    return Fraction(tot, h)


def window_profile(w, L):
    h = len(w)
    counts = {}
    for t in range(h):
        p = tuple(w[(t + j) % h] for j in range(L))
        counts[p] = counts.get(p, 0) + 1
    return counts


def block_D():
    nonzero_moments = 0
    for L in (2, 3, 4):
        pool = []
        for h in range(max(2, L), 9):
            pool += [w for w in necklaces("AC", h) if primitive(w)]
        vecs = {w: {J: moment(w, J) for J in all_shapes(L)} for w in pool}
        ok(len(pool) > 10, "binary pool nonempty L=%d" % L)
        for i, w1 in enumerate(pool):
            for w2 in pool[i + 1:]:
                h, m = len(w1), len(w2)
                for J in all_shapes(L):
                    d = abs(vecs[w1][J] - vecs[w2][J])
                    if d == 0:
                        continue
                    nonzero_moments += 1
                    ok(d >= Fraction(1, frac_lcm(h, m)),
                       "moment gap >= 1/lcm L=%d h=%d m=%d" % (L, h, m))
                    if h == m:
                        ok(d >= Fraction(2, h),
                           "same-length moment parity gap L=%d h=%d" % (L, h))
    ok(nonzero_moments > 1000, "moment gap checks non-vacuous")

    nonzero_profiles = 0
    for L in (2, 3, 4):
        pool = []
        for h in range(max(2, L), 6):
            pool += [w for w in necklaces("ACGT", h) if primitive(w)]
        profs = {w: {p: Fraction(c, len(w))
                     for p, c in window_profile(w, L).items()} for w in pool}
        for i, w1 in enumerate(pool):
            for w2 in pool[i + 1:]:
                h, m = len(w1), len(w2)
                for p in set(profs[w1]) | set(profs[w2]):
                    d = abs(profs[w1].get(p, Fraction(0))
                            - profs[w2].get(p, Fraction(0)))
                    if d == 0:
                        continue
                    nonzero_profiles += 1
                    ok(d >= Fraction(1, frac_lcm(h, m)),
                       "profile gap >= 1/lcm L=%d h=%d m=%d" % (L, h, m))
    ok(nonzero_profiles > 500, "profile gap checks non-vacuous")

    # the corollary's noisy-profile implication: a nonzero binary moment gap d
    # at some shape J (|J| <= 4) gives an anchored noisy profile gap
    # >= lam^4 d / 256 (2^|J| <= 16 patterns for the signed sum, 2^|J| <= 16
    # again for the inf/2-norm step, lam^|J| >= lam^4).
    lam = Fraction(14, 15)
    checked = 0
    for L in (2, 3, 4):
        pool = []
        for h in range(max(2, L), 9):
            pool += [w for w in necklaces("AC", h) if primitive(w)]
        K = channel()
        tensors = {}
        for J in all_shapes(L):
            T = identity(1)
            for _ in J:
                T = kron(T, K)
            tensors[J] = T
        for w1 in pool:
            for w2 in pool:
                if w1 == w2 or len(w1) != len(w2):
                    continue
                h = len(w1)
                dmax = 0
                Jmax = None
                for J in all_shapes(L):
                    d = abs(moment(w1, J) - moment(w2, J))
                    if d > dmax:
                        dmax, Jmax = d, J
                if dmax == 0:
                    continue
                J = Jmax
                pats = sorted(set(tuple(w1[(t + j) % h] for j in J)
                                  for t in range(h))
                              | set(tuple(w2[(t + j) % h] for j in J)
                                    for t in range(h)))
                v = []
                for p in pats:
                    c1 = sum(1 for t in range(h)
                             if tuple(w1[(t + j) % h] for j in J) == p)
                    c2 = sum(1 for t in range(h)
                             if tuple(w2[(t + j) % h] for j in J) == p)
                    v.append(Fraction(c1, h) - Fraction(c2, h))
                T = tensors[J]
                noisy = 0
                for y in range(4 ** len(J)):
                    val = sum((T[y][idx] * v[idx] for idx in range(len(v))),
                              Fraction(0))
                    noisy = max(noisy, abs(val))
                ok(noisy >= lam ** 4 * dmax / 256,
                   "noisy profile implication L=%d h=%d" % (L, h))
                checked += 1
    ok(checked > 100, "noisy implication checks non-vacuous")


# --------------------------------------------------------------- E: L4D
def block_E():
    for L in (2, 3, 4):
        registered = {}
        classes = 0
        for h in range(L, 9):
            groups = {}
            for w in product("ACGT", repeat=h):
                key = tuple(sorted(window_profile(w, L).items()))
                groups.setdefault(key, []).append(w)
            for members in groups.values():
                w0 = members[0]
                if not primitive(w0):
                    continue
                if set(members) != set(rotations(w0)) or len(members) != h:
                    continue
                classes += 1
                vec = tuple(sorted((p, Fraction(c, h))
                                   for p, c in window_profile(w0, L).items()))
                if vec in registered:
                    ok(False, "L4D collision L=%d %s %s"
                       % (L, registered[vec], w0))
                registered[vec] = w0
        ok(classes > 1000, "L4D pool non-vacuous L=%d" % L)
        ok(len(registered) == classes, "L4D no collision L=%d" % L)


# ---------------------------------------------------- F: C_0 constant chain
def block_F():
    C0 = 10 ** 30
    G = 10 ** 9
    lam = Fraction(14, 15)
    v5 = Fraction(45472, 855)
    cB_true = Fraction(2, 3) / (684 * v5)

    def chain(cB, tag):
        ok(C0 * cB >= Fraction(4, 3) * G, tag + " B0")
        ok(C0 * cB * 81 * 3 / 4 >= 6, tag + " n>=6")
        ok(lam ** 16 * 3 * C0 * cB * G * 9
           >= Fraction(49, 100) * (81920 * 13 * 4) ** 2, tag + " B1")
        ok(C0 * cB * 81 / 12 >= 10 * Fraction(10, 3), tag + " B3a")
        ok(lam ** 16 * 3 * C0 * cB * G > 160 ** 2 * 4608 ** 2 * 4 ** 2,
           tag + " B2")
        # corrected (B2) exponent: needs lam^8 sqrt(3 C0 cB G)*3/(81920*5 L) >= ln 2
        ok(lam ** 16 * 3 * C0 * cB * G * 9
           >= Fraction(49, 100) * (81920 * 5 * 4) ** 2, tag + " B2 corrected")
        ok(lam ** 4 / (16 * 3 * 3) <= Fraction(1, 4), tag + " gamma0<=1/4")

    chain(Fraction(1, 60000), "cB=1/60000")
    # robustness: even a (4/5)^4 loss on c_B (the (B-1)^4 form at B=5) leaves
    # every inequality true with room to spare.
    chain(Fraction(4, 5) ** 4 * cB_true, "cB=(4/5)^4 cB_true")
    ok(Fraction(1, 60000) < cB_true, "1/60000 below the true c_B bound")


# ------------------------------------------------------ G: exponent algebra
def linear_nonneg(slope, intercept, at=3):
    ok(slope >= 0, "linear form slope >= 0")
    ok(slope * at + intercept >= 0, "linear form nonnegative at 3")


def block_G():
    linear_nonneg(30 - 7, 30 * 6 - 7)             # 30(ti+6) >= 7(ti+1)
    linear_nonneg(13 - 3, -30)                    # ti/(ti+10) >= 3/13
    linear_nonneg(3 - 1, -6)                      # ti/(ti+6) >= 1/3
    linear_nonneg(4 - 3, -3)                      # ti/(ti+1) >= 3/4
    linear_nonneg(5 - 3, -6)                      # ti/(ti+2) >= 3/5
    # ti <= (4/3) t for t >= 3, i.e. ceil(t) <= t+1 <= (4/3)t: t/3 >= 1 at t=3
    linear_nonneg(Fraction(1, 3), -1, at=3)
    ok(Fraction(3, 5) > Fraction(3, 13), "3/5 > 3/13 (B2 covered by B1)")
    for n in range(3, 400):
        n1 = (n + 1) // 2
        n2 = n - n1
        ok(n1 >= Fraction(n, 3) and n2 >= Fraction(n, 3),
           "n1,n2 >= n/3 at n=%d" % n)
        ok(Fraction(n2, n1) >= Fraction(1, 2), "n2/n1 >= 1/2 at n=%d" % n)


# --------------------------------------------------------- H: Theorem E
def block_H():
    S = tuple("AAA") + tuple("CCCC")
    g = tuple("AAAA") + tuple("CCC") + tuple("AA") + tuple("CCCCC")
    ok(len(S) == 7 and len(g) == 14, "Theorem E lengths 7, 14")
    ok(primitive(S) and primitive(g), "Theorem E primitive")
    dS = window_profile(S, 2)
    dg = window_profile(g, 2)
    ok(all(dg.get(p, 0) == 2 * c for p, c in dS.items())
       and all(c == 2 * dS.get(p, 0) for p, c in dg.items()),
       "D_2(g) = 2 D_2(S)")
    # identical read laws: K^{tensor 2} on the normalised profiles agree
    K = channel()
    T = kron(K, K)
    pats = sorted(set(dS) | set(dg))
    pS = [Fraction(dS.get(p, 0), 7) for p in pats]
    pg = [Fraction(dg.get(p, 0), 14) for p in pats]
    ok(matvec(T, pS) == matvec(T, pg), "identical read laws at L=2")
    # S in C_506(2): its fibre over all 4^7 words is exactly its rotations
    groups = {}
    for w in product("ACGT", repeat=7):
        key = tuple(sorted(window_profile(w, 2).items()))
        groups.setdefault(key, []).append(w)
    ok(set(groups[tuple(sorted(dS.items()))]) == set(rotations(S)),
       "S's own-length fibre is its rotation class")
    # g is out of class: S^2 lies in its fibre and is not a rotation of g
    ok(tuple(sorted(window_profile(S * 2, 2).items()))
       == tuple(sorted(dg.items())), "S^2 has the same D_2 as g")
    ok(not primitive(S * 2), "S^2 imprimitive")
    ok(canonical(S * 2) != canonical(g), "S^2 not a rotation of g")


# ------------------------------------------------------------- I: runtime
def block_I():
    for L in (2, 3, 4):
        ok(4 ** L <= 256, "4^L<=256 L=%d" % L)
        ok((4 ** L) ** 2 <= 65536, "(4^L)^2<=65536 L=%d" % L)
    for n in range(1, 300):
        for L in (2, 3, 4):
            ok((n + L + 1) * L <= 11 * n * L, "m<=U<=n+L+1 gives O(nL)")
            ok(n * L >= 1, "nL>=1")


# ------------------------------------------- J: Theorem A batch-2 exponents
def block_J():
    # x1 = 3 n1 gamma^2/160, gamma <= 1, n1 = ceil(n/2), n2 = n - n1.
    # x2 >= x1 (1 - 2/(n+1)) and x1 <= 3(n+1)/320 for odd n; the loss is
    # therefore at most 3/160, and N_tot >= 20 covers it.
    for n in range(3, 500):
        n1 = (n + 1) // 2
        n2 = n - n1
        ok(Fraction(n2, n1) >= 1 - Fraction(2, n + 1), "n2/n1 bound n=%d" % n)
        ok(Fraction(2, n + 1) * Fraction(3 * n1, 160) <= Fraction(3, 160),
           "x1 loss <= 3/160 n=%d" % n)
    ok(n_tot(2) == 20, "N_tot >= 20")
    ok(Fraction(3, 160) < 3, "3/160 < ln 20")
    # the exact Bernstein coefficient: 3/10 at tau = gamma/4
    ok(Fraction(3, 10) * Fraction(1, 16) == Fraction(3, 160), "3/160")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    block_I()
    block_J()
    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
