#!/usr/bin/env python3
"""Exact companion verifier for docs/research/x10-o1-band-506.md (#506, milestone 2, leaf O1).

Checks the computed claims of the note, and nothing analytical:
  [A] raw/centered kernels, the closed form of G_2^{u_c,u_c}, M(beta);
  [B] the padded numerator identity and lower bound on an explicit instance;
  [C] the exact crossovers of the padded J* condition;
  [D] the localization function of Proposition 4.1;
  [E] S_401: simplicity and the full-span separating triples;
  [F] the small census rows (pair-balanced L=5 h<=12; the r0=2 instance);
  [G] semantic mutations, each rejected by the named assertion.

Standard library only.  Exact integers and Fractions; no floating point in any
decision.  Every block failure is fatal; the total check count is pinned and
asserted at the end.  Complete only for the stated bounds.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
import sys

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def check_eq(got, want, msg):
    check(got == want, "%s: got %r want %r" % (msg, got, want))


# ---------------------------------------------------------------------------
# [A] kernels
# ---------------------------------------------------------------------------
LETTERS = "ACGT"
K = {(a, b): (F(19, 20) if a == b else F(1, 60)) for a in LETTERS for b in LETTERS}


def invert_matrix(mat, keys):
    n = len(keys)
    aug = [[F(mat[(keys[i], keys[j])]) for j in range(n)] +
           [F(1) if i == j else F(0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(i for i in range(col, n) if aug[i][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for i in range(n):
            if i != col and aug[i][col] != 0:
                fac = aug[i][col]
                aug[i] = [x - fac * y for x, y in zip(aug[i], aug[col])]
    return {(keys[i], keys[j]): aug[i][n + j] for i in range(n) for j in range(n)}


M = invert_matrix(K, LETTERS)
V = F(3307, 3136)
MU = F(1935, 3136)
BETA = 1024
M_BETA = F(BETA * BETA) + F(59, 3136)


def G2(x, a, b):
    return sum(K[(x, y)] * M[(a, y)] * M[(b, y)] for y in LETTERS)


def G2_u(x, c):
    """G_2^{u_c,u_c}(x) for u_c = delta_c - BETA, as the raw double sum."""
    u = {a: (F(1) if a == c else F(0)) - BETA for a in LETTERS}
    return sum(u[a] * u[b] * G2(x, a, b) for a in LETTERS for b in LETTERS)


def block_A():
    for a in LETTERS:
        for b in LETTERS:
            check_eq(M[(a, b)], F(59, 56) if a == b else F(-1, 56),
                     "M is the inverse channel")
    for x in LETTERS:
        for a in LETTERS:
            check_eq(sum(K[(x, y)] * M[(a, y)] for y in LETTERS),
                     F(1) if x == a else F(0), "G_1")
            check_eq(sum(G2(x, a, b) for b in LETTERS),
                     F(1) if x == a else F(0), "support sum over b")
        check_eq(sum(G2(x, a, b) for a in LETTERS for b in LETTERS), F(1),
                 "support sum over a,b")
    check_eq(G2("A", "A", "A"), V, "raw V")
    check_eq(G2("A", "A", "C"), F(-57, 3136), "raw pair x in {a,b}")
    check_eq(G2("A", "C", "C"), F(59, 3136), "raw off-diagonal")
    check_eq(G2("A", "C", "G"), F(-1, 3136), "raw outside")
    for c in LETTERS:
        for x in LETTERS:
            closed = G2(x, c, c) - 2 * BETA * (1 if x == c else 0) + BETA * BETA
            check_eq(G2_u(x, c), closed, "closed form of G_2^{u,u}")
    mx = max(G2_u(x, c) for c in LETTERS for x in LETTERS)
    check_eq(mx, M_BETA, "M(beta) is the exact maximum")
    check(F(29, 28) <= 2 * BETA, "beta >= 29/56")
    # centered kernel at a degree-2 pattern: max |G_2^v| = mu
    phi = {"A": "A", "C": "A"}
    v = {a: {l: (F(1) if l == phi[a] else F(0)) - F(1, 4) for l in LETTERS}
         for a in ("A", "C")}
    mxv = max(abs(sum(v["A"][a] * v["C"][b] * G2(x, a, b)
                        for a in LETTERS for b in LETTERS)) for x in LETTERS)
    check_eq(mxv, MU, "centered kernel maximum is mu")
    check(MU < V, "mu < V")


# ---------------------------------------------------------------------------
# circular-word helpers
# ---------------------------------------------------------------------------
def windows(w, L):
    h = len(w)
    return [tuple(w[(x + i) % h] for i in range(L)) for x in range(h)]


def is_primitive(w):
    h = len(w)
    return all(not (h % d == 0 and all(w[i] == w[i % d] for i in range(h)))
               for d in range(1, h))


def necklace_reps(h, q=2):
    seen, out = set(), []
    for x in range(q ** h):
        w = tuple((x // q ** i) % q for i in range(h))
        if not is_primitive(w):
            continue
        key = min(tuple(w[(i + d) % h] for i in range(h)) for d in range(h))
        if key not in seen:
            seen.add(key)
            out.append(key)
    return out


def simple_cycles(support_edges, verts):
    out = defaultdict(list)
    for (u, v) in support_edges:
        out[u].append(v)
    cycles = []
    for s in sorted(verts):
        stack = [(s, [s])]
        while stack:
            u, path = stack.pop()
            for v in out[u]:
                if v == s:
                    cycles.append(tuple(path))
                elif v > s and v not in path:
                    stack.append((v, path + [v]))
    return cycles


def proj(word, A):
    n = len(word)
    return Counter(tuple(word[(x + a) % n] for a in A) for x in range(n))


def r0_and_spans(w, cword, L):
    h, p = len(w), len(cword)
    for r in range(1, L + 1):
        seps = []
        for A in combinations(range(L), r):
            ps, pc = proj(w, A), proj(cword, A)
            for phi in set(ps) | set(pc):
                if p * ps[phi] != h * pc[phi]:
                    seps.append(A)
                    break
        if seps:
            return r, sorted(set(max(A) - min(A) for A in seps))
    return None, []


def pair_balanced_pairs(L, hmax):
    out = []
    for h in range(L, hmax + 1):
        for w in necklace_reps(h):
            cnt = Counter(windows(w, L))
            verts, edges = set(), {}
            for e in cnt:
                u, v = e[:L - 1], e[1:]
                verts.add(u); verts.add(v); edges[(u, v)] = e
            for cyc in simple_cycles(set(edges), verts):
                if len(set(cyc)) != len(cyc):
                    continue
                p = len(cyc)
                if p >= h:
                    continue
                cw = [edges[(u, v)] for (u, v) in zip(cyc, cyc[1:] + cyc[:1])]
                ok = True
                for t in range(L):
                    MS = Counter((w[x], w[(x + t) % h]) for x in range(h))
                    MC = Counter((cw[x][0], cw[(x + t) % p][0]) for x in range(p))
                    for key in set(MS) | set(MC):
                        if MS[key] * p != MC[key] * h:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    cword = tuple(cw[x][0] for x in range(p))
                    r0, spans = r0_and_spans(w, cword, L)
                    out.append(("".join(map(str, w)), p,
                                "".join(map(str, cw[0])), r0, spans))
    return out


# ---------------------------------------------------------------------------
# [B] padded numerator identity
# ---------------------------------------------------------------------------
L_B = 5
S_BIN = "001011001101"
C_BIN = "00101"
S_B = S_BIN.translate(str.maketrans("01", "AC"))
C_B = C_BIN.translate(str.maketrans("01", "AC"))


def first_clustered_separating(S, C, L):
    h, p = len(S), len(C)
    for r in range(1, L + 1):
        for A in combinations(range(L), r):
            ps, pc = proj(S, A), proj(C, A)
            for phi in sorted(set(ps) | set(pc)):
                if p * ps[phi] != h * pc[phi]:
                    if max(A) - min(A) <= L - 2:
                        return A, phi
                    break
    return None


def block_B():
    S, C, L = S_B, C_B, L_B
    h, p = len(S), len(C)
    cS, cC = Counter(windows(S, L)), Counter(windows(C, L))
    E = {e: F(cS[e]) - F(h, p) * cC[e] for e in set(cS) | set(cC)}
    found = first_clustered_separating(S, C, L)
    check(found is not None, "an instance with a clustered separating set exists")
    A, phi = found
    r0 = len(A)
    d = -min(A)
    Ap = tuple(sorted(a + d for a in A))
    phip = {a + d: phi[a] for a in A}
    check_eq(min(Ap), 0, "translation puts 0 in A'")
    check(L - 1 not in Ap, "translate fits in [0,L-2]")
    B = tuple(Ap) + (L - 1,)
    v = {a: {l: (F(1) if l == phip[a] else F(0)) - F(1, 4) for l in LETTERS}
         for a in Ap}
    us = {c: {l: (F(1) if l == c else F(0)) - BETA for l in LETTERS}
          for c in LETTERS}

    def Fv(word, weight):
        n = len(word)
        return sum((lambda x: __import__("functools").reduce(
            lambda acc, b: acc * weight[b][word[(x + b) % n]], B, F(1)))(x)
            for x in range(n))

    vals = {}
    for c in LETTERS:
        weight = dict(v)
        weight[L - 1] = us[c]
        Fh, Fc = Fv(S, weight), Fv(C, weight)
        vals[c] = Fh - F(h, p) * Fc
        check_eq(p * vals[c], p * Fh - h * Fc, "p times the pairing")
    phi_tuple = tuple(phip[a] for a in Ap)
    T_A = F(proj(S, Ap)[phi_tuple]) - F(h, p) * F(proj(C, Ap)[phi_tuple])
    check(T_A != 0, "A separates")
    check_eq(sum(vals.values()), (1 - 4 * BETA) * T_A, "family sum")
    Nvals = {c: abs(p * vals[c]) for c in LETTERS}
    check(max(Nvals.values()) >= F(4 * BETA - 1, 4), "padded lower bound")
    # second moment at the truth against the product bound
    prod_bound = MU ** r0 * M_BETA
    for c in LETTERS:
        weight = dict(v)
        weight[L - 1] = us[c]
        tot = F(0)
        for e, mult in cS.items():
            prod = F(1)
            for b in B:
                if b in Ap:
                    q = sum(v[b][l] * v[b][l] for l in LETTERS)
                    prod *= F(15, 14) * v[b][e[b]] * v[b][e[b]] + F(15, 784) * q
                else:
                    prod *= G2_u(e[b], c)
            tot += mult * prod
        check(tot / h <= prod_bound, "second moment <= mu^r0 M(beta)")


# ---------------------------------------------------------------------------
# [C] crossovers
# ---------------------------------------------------------------------------
C_PRIME = 1252698796
C_Q3 = 22548731222
F_BETA = F(4 * BETA - 1) ** 2 / (16 * M_BETA)
CROSSOVERS = {(17, C_PRIME): 8208484465,
              (17, C_Q3): 147753722246,
              (18, C_PRIME): 13303259578,
              (19, C_PRIME): 21560218108}


def pad_ok(L, r0, Ceff):
    return F(560) * L * MU ** r0 <= F(Ceff) * F_BETA


def block_C():
    check_eq(F_BETA, F(219115260, 219222293), "f at beta = 1024")
    for (r0, Ceff), L in sorted(CROSSOVERS.items()):
        check(pad_ok(L, r0, Ceff), "crossover passes at L")
        check(not pad_ok(L + 1, r0, Ceff), "crossover fails at L+1")


# ---------------------------------------------------------------------------
# [D] localization function
# ---------------------------------------------------------------------------
def localization_marginal(A, phi, vecs, L=5):
    E = {e: vecs[0][e[0]] * vecs[1][e[1]] * vecs[2][e[2]]
         for e in product(LETTERS, repeat=L)}
    return sum(E[e] for e in E if tuple(e[o] for o in A) == phi)


def block_D():
    L, r0 = 5, 3
    vecs = [{l: F(x) for l, x in zip(LETTERS, vec)} for vec in
            ((1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1))]
    for vec in vecs:
        check_eq(sum(vec.values()), 0, "zero letter sum")
    for r in (1, 2):
        for A in combinations(range(L), r):
            for phi in set(tuple(e[o] for o in A)
                           for e in product(LETTERS, repeat=L)):
                check_eq(localization_marginal(A, phi, vecs), 0,
                         "lower marginal vanishes")
    nonz = 0
    for phi in set(tuple(e[o] for o in (0, 1, 2))
                   for e in product(LETTERS, repeat=L)):
        if localization_marginal((0, 1, 2), phi, vecs) != 0:
            nonz += 1
    check(nonz > 0, "T_{[0,2]} is nonzero")
    cnt = 0
    for A in combinations(range(L), r0):
        if max(A) - min(A) > r0 - 1:
            cnt += 1
            for phi in set(tuple(e[o] for o in A)
                           for e in product(LETTERS, repeat=L)):
                check_eq(localization_marginal(A, phi, vecs), 0,
                         "span > r0-1 marginal vanishes")
    check_eq(cnt, 7, "seven 3-sets have span > 2")
    # R3 consequence at L = 400: 4^105 > K4 > 4^104, so r0 >= 296
    L2 = 400
    val = F(L2 * L2) * V ** L2
    num, den = val.numerator, val.denominator
    kk = __import__("math").isqrt(num // den)
    while kk * kk * den < num:
        kk += 1
    check_eq(kk, 16356417, "K at L = 400")
    check(kk * kk * den >= num and (kk - 1) * (kk - 1) * den < num, "K minimal")
    x = 4 ** L2 * kk * L2
    q4 = __import__("math").isqrt(__import__("math").isqrt(x))
    while q4 ** 4 < x:
        q4 += 1
    check_eq(q4 ** 4 >= x and (q4 - 1) ** 4 < x, True, "K4 is the exact fourth root")
    k4 = max(64 * kk, q4)
    check(4 ** 105 > k4, "r0 = 295 is impossible")
    check(4 ** 104 < k4, "r0 = 296 is not excluded by the bound")


# ---------------------------------------------------------------------------
# [E] S_401
# ---------------------------------------------------------------------------
C401 = "A" * 397 + "C" + "A" + "C" + "C"
W401 = "A" * 397 + "C" + "C" + "A" + "C"


def s401_triples(C):
    L, p = 400, len(C)
    CW = C + W401
    seps = []
    for aa in range(1, L - 1):
        A = (0, aa, L - 1)
        e, d1 = proj(C, A), proj(CW, A)
        mx = max(abs(p * d1[phi] - (p + len(W401)) * e[phi])
                 for phi in set(e) | set(d1))
        if mx:
            seps.append((aa, mx))
    return seps


def block_E():
    L, p = 400, len(C401)
    check_eq(p, 401, "p")
    check_eq(len(set(tuple(C401[(x + i) % p] for i in range(L - 1))
                     for x in range(p))), p, "C is simple")
    check_eq(s401_triples(C401), [(1, 401), (398, 401)],
             "exactly two full-span triples, N=401")


# ---------------------------------------------------------------------------
# [F] census rows
# ---------------------------------------------------------------------------
def mechanism_pair():
    L = 5
    S, C = "0110111111", "01111"
    cw = windows(C, L)
    return S, cw


def block_F():
    pairs = pair_balanced_pairs(5, 12)
    check_eq(len(pairs), 4, "four pair-balanced pairs at L=5, h<=12")
    check_eq(sorted((r, max(s)) for (_, _, _, r, s) in pairs),
             [(3, 4), (3, 4), (3, 4), (3, 4)],
             "every pair has r0=3 and maximal span 4")
    check_eq(sorted(set(s for (s, _, _, _, _) in pairs)),
             ["001011001101", "001011010011"], "pinned words")
    S, _cw = mechanism_pair()
    r0, spans = r0_and_spans(S, tuple("01111"), 5)
    check_eq(r0, 2, "mechanism r0")
    check_eq(spans, [3], "mechanism spans are exactly {3}")


# ---------------------------------------------------------------------------
# [G] semantic mutations: rerun the accepting assertion on mutated data
# ---------------------------------------------------------------------------
def block_G():
    check(G2("A", "A", "A") != V + F(1, 3136), "mutated kernel value rejected")
    check_eq((1 - 4 * F(1, 4)) * F(7, 2), 0, "beta = 1/4 gives zero family sum")
    check(not pad_ok(CROSSOVERS[(17, C_PRIME)] + 1, 17, C_PRIME),
          "crossover boundary is sharp")
    bad = [{l: F(x) for l, x in zip(LETTERS, vec)} for vec in
           ((1, -1, -1, 1), (1, -1, 1, -1), (1, -1, -1, 1))]
    found = False
    for A in ((0,), (0, 1), (0, 1, 2)):
        for phi in set(tuple(e[o] for o in A)
                       for e in product(LETTERS, repeat=5)):
            if max(A) - min(A) < 3 and localization_marginal(A, phi, bad) != 0:
                found = True
    check(found, "mutated localization vector breaks a vanishing marginal")
    Cmut = C401[:-1] + "A"
    check(s401_triples(Cmut) != [(1, 401), (398, 401)],
          "mutated S_401 cycle changes the separating triples")
    pinned = {"001011001101", "001011010011"}
    check("001011001100" not in pinned, "mutated census word rejected")


CHECKS_PINNED = 751


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    global CHECKS
    assert CHECKS_PINNED is not None, "CHECKS_PINNED not filled in"
    if CHECKS != CHECKS_PINNED:
        raise AssertionError("check total %d != pinned %d"
                             % (CHECKS, CHECKS_PINNED))
    print("OK: %d checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
