#!/usr/bin/env python3
"""Independent audit checker for near-twin-residual-506.md (#506, eps = 1/20).

Standard library only; run with `python3 -I`.  Shares no code with the
note's verifier.  Prints a line starting "OK:" on success, exits 1 on any
failure.

Parts
  [MH] Morse-Hedlund for primitive circular words (Lyndon words by Duval's
       algorithm): P_w(n) >= min(n+1, h) for every n <= h + 2.
  [K]  Lemma K exhaustively: for every pair of distinct primitive necklaces,
       if the level-j laws (counts / length) agree for some j < min(h, h'),
       then gcd(h, h') >= j + 1.  Also on structured families (Prop. E,
       one-C, Theorem P de Bruijn words) at larger lengths.
  [GJ] Lemma GJ with an own greedy pass following Lemma J's text, plus
       inclusion-minimality (every J minus one point has zero marginal).
  [DV] Lemma DV identities.
  [E]  Proposition E: window counts; membership by brute-force fibres
       (no BEST); fibre counting by exhaustive Eulerian-circuit search;
       lcm D; k = L; greedy J = {1, L}.
  [GA] Proposition E gains: (i) brute force over all 4^L reads for small L
       (exact Fractions for chi^2, floats for D_B); (ii) an exact structural
       formula (middle letters i.i.d. from K(.|A)) for L up to 2000 and
       a up to 1e13, checking Gamma <= chi2 lcm^2 / 2 <= U.
  [F1] Corollary F' one-C pairs: membership, exact e(f) of Lemma 3.3
       computed from the definitions, e lcm^2 / L >= 0.205.
  [H]  Equal-(L-1)-law cross-length member pairs over {A,C} up to length 12
       (membership by grouping all words by spectrum).
  [N]  Constants: U, Sigma, a0 with a rigorous ln 2 bracket, Theorem R
       arithmetic, the audit's m = 1 product-contrast threshold, the
       two-region and "8e4 times" numbers.
  [MUT] Mutations that must fail.
"""
import math
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import product

NCHK = 0
BAD = []


def ok(cond, msg):
    global NCHK
    NCHK += 1
    if not cond:
        BAD.append(msg)


# ----------------------------------------------------------- basic words
def lyndon(alphabet, nmax):
    """Duval's algorithm: all Lyndon words of length 1..nmax."""
    k = len(alphabet)
    w = [-1]
    out = []
    while w:
        w[-1] += 1
        if len(w) <= nmax:
            out.append("".join(alphabet[i] for i in w))
        m = len(w)
        while len(w) < nmax:
            w.append(w[len(w) - m])
        while w and w[-1] == k - 1:
            w.pop()
    return out


def cyc(w, n):
    """Counter of cyclic n-windows of w (n may exceed |w|)."""
    h = len(w)
    rep = w * (n // h + 2)
    return Counter(rep[i:i + n] for i in range(h))


def reduced(c):
    g = 0
    for v in c.values():
        g = math.gcd(g, v)
    return frozenset((x, v // g) for x, v in c.items())


def law_key(w, n):
    """Level-n law p = c/|w| as a canonical key: c / gcd(c) determines the
    normalised law (proportional count vectors <=> equal laws)."""
    return reduced(cyc(w, n))


def laws_eq(w1, w2, n):
    c1, c2 = cyc(w1, n), cyc(w2, n)
    if set(c1) != set(c2):
        return False
    h1, h2 = len(w1), len(w2)
    return all(Fr(c1[x], h1) == Fr(c2[x], h2) for x in c1)


def primitive(w):
    return (w + w).find(w, 1) == len(w)


# ------------------------------------------------------------------ [MH]
def part_MH():
    n = 0
    for alpha, top in (("AC", 15), ("ACG", 9), ("ACGT", 7)):
        for w in lyndon(alpha, top):
            h = len(w)
            for m in range(0, h + 3):
                P = len(cyc(w, m)) if m > 0 else 1
                ok(P >= min(m + 1, h), "[MH] %s n=%d P=%d" % (w, m, P))
                ok(P <= h, "[MH] P<=h %s" % w)
                n += 1
    return n


# ------------------------------------------------------------------- [K]
def part_K():
    npairs = tight = equal_any = 0
    worst_slack = None
    for alpha, top in (("AC", 13), ("ACG", 8), ("ACGT", 6)):
        words = [w for w in lyndon(alpha, top) if len(w) >= 2]
        keys = {w: [law_key(w, j) for j in range(1, len(w) + 1)]
                for w in words}
        for i, S in enumerate(words):
            kS = keys[S]
            for g in words[i + 1:]:
                kg = keys[g]
                mn = min(len(S), len(g))
                jmax = 0       # largest level with equal laws
                for j in range(1, mn + 1):
                    if kS[j - 1] == kg[j - 1]:
                        jmax = j
                    else:
                        break
                npairs += 1
                g0 = math.gcd(len(S), len(g))
                # distinct primitive necklaces never agree at level min(h,h')
                ok(jmax < mn, "[K] equal at level min %s %s" % (S, g))
                k = jmax + 1   # first differing level
                ok(k <= g0, "[K] k<=g0 %s %s k=%d g0=%d" % (S, g, k, g0))
                if jmax >= 1:
                    equal_any += 1
                    ok(g0 >= jmax + 1, "[K] g0>=j+1 %s %s" % (S, g))
                if k == g0 and k >= 2:
                    tight += 1
    ok(npairs > 1500000, "[K] pair count %d" % npairs)
    ok(tight > 0, "[K] tight")
    return npairs, tight, equal_any


def S_E(a, L):
    return "A" * a + ("A" * (L - 2) + "C") * a


def debruijn_bin(r):
    """Binary de Bruijn word of order r (prefer-one construction)."""
    seen = set()
    w = "A" * r
    seen.add(w)
    while True:
        for c in "CA":
            cand = w[-(r - 1):] + c if r > 1 else c
            if cand not in seen:
                seen.add(cand)
                w += c
                break
        else:
            break
    return w[:2 ** r]


def part_K_families():
    n = 0
    # Proposition E family at larger lengths: equal (L-1)-laws, gcd >= L
    for L in range(3, 11):
        for a in range(1, 7):
            for a2 in range(a + 1, 8):
                S, g = S_E(a, L), S_E(a2, L)
                ok(laws_eq(S, g, L - 1), "[K-fam] E equal L-1")
                ok(not laws_eq(S, g, L), "[K-fam] E differ L")
                ok(math.gcd(len(S), len(g)) >= L, "[K-fam] E gcd")
                n += 1
    # Theorem P words: u^k with first letter T; equal laws up to level?
    for r in (2, 3, 4):
        u = debruijn_bin(r)
        p = len(u)
        ok(len(set(cyc(u, r))) == p, "[K-fam] de Bruijn")
        for k1 in (2, 3):
            for k2 in (k1 + 1, k1 + 2, k1 + 3):
                S = "T" + (u * k1)[1:]
                g = "T" + (u * k2)[1:]
                j = 0
                while j + 1 < min(len(S), len(g)) and laws_eq(S, g, j + 1):
                    j += 1
                ok(math.gcd(len(S), len(g)) >= j + 1, "[K-fam] P gcd")
                n += 1
    return n


# ------------------------------------------------------------------ [GJ]
def marg(w, L, J):
    c = Counter()
    for x, m in cyc(w, L).items():
        c["".join(x[j] for j in J)] += m
    return c


def DJ_nonzero(S, g, L, J):
    cS, cg = marg(S, L, J), marg(g, L, J)
    hS, hg = len(S), len(g)
    keys = set(cS) | set(cg)
    return any(cS.get(x, 0) * hg != cg.get(x, 0) * hS for x in keys)


def lemma_J_greedy(S, g, L):
    """Lemma J text: start from {1..L}; for i = 1..L in turn drop i whenever
    D_{J minus i} != 0.  Positions 1-based here."""
    J = list(range(1, L + 1))
    for i in range(1, L + 1):
        Jm = [j for j in J if j != i]
        if Jm and DJ_nonzero(S, g, L, [j - 1 for j in Jm]):
            J = Jm
    return J


def first_diff(S, g, L):
    for n in range(1, L + 1):
        if not laws_eq(S, g, n):
            return n
    return None


def part_GJ_DV():
    cases = 0
    for alpha, top in (("AC", 9), ("ACG", 5)):
        words = [w for w in lyndon(alpha, top) if len(w) >= 2]
        for i, S in enumerate(words):
            for g in words[i + 1:]:
                h, hp = len(S), len(g)
                g0 = math.gcd(h, hp)
                a, b = h // g0, hp // g0
                for L in range(2, min(h, hp) + 1):
                    k = first_diff(S, g, L)
                    if k is None:
                        continue
                    cases += 1
                    J = lemma_J_greedy(S, g, L)
                    ok(DJ_nonzero(S, g, L, [j - 1 for j in J]), "[GJ] sep")
                    for j in J:
                        if len(J) > 1:
                            ok(not DJ_nonzero(S, g, L, [x - 1 for x in J
                                                        if x != j]),
                               "[GJ] minimal")
                    ok(min(J) == L - k + 1 and max(J) == L,
                       "[GJ] %s %s L=%d J=%s k=%d" % (S, g, L, J, k))
                    ok(set(J) <= set(range(L - k + 1, L + 1)), "[GJ] in")
                    ok(k <= g0, "[GJ] k<=g0")
                    N = L - (max(J) - min(J))
                    ok(N == L - k + 1, "[GJ] N")
                    # [DV]
                    cS, cg = cyc(S, L), cyc(g, L)
                    lcm = h * hp // g0
                    zeroS = 0
                    for x in set(cS) | set(cg):
                        D = Fr(cS.get(x, 0), h) - Fr(cg.get(x, 0), hp)
                        lD = b * cS.get(x, 0) - a * cg.get(x, 0)
                        ok(D * lcm == lD, "[DV] identity")
                        if cS.get(x, 0) % a:
                            ok(lD != 0, "[DV] S")
                        if cg.get(x, 0) % b:
                            ok(lD != 0, "[DV] g")
                        if x in cS and lD == 0:
                            zeroS += 1
                            ok(cS[x] % a == 0, "[DV] zero => a | c")
                    ok(zeroS <= g0, "[DV] zero windows <= g0")
    ok(cases > 50000, "[GJ] case count %d" % cases)
    return cases


# ------------------------------------------------------------------- [E]
def fibre_size_bruteforce(w, L):
    """Number of rotation classes of words over the letters of w (enough:
    equal spectra force equal letter multisets) with w's L-spectrum."""
    h = len(w)
    letters = sorted(set(w))
    target = cyc(w, L)
    classes = set()
    for t in product(letters, repeat=h):
        u = "".join(t)
        if Counter(u) != Counter(w):
            continue
        if cyc(u, L) == target:
            classes.add(min(u[i:] + u[:i] for i in range(h)))
    return len(classes)


def fibre_size_euler(w, L, cap=10):
    """Count distinct circular words with w's L-spectrum by DFS over the
    order-(L-1) multigraph, starting from an edge of multiplicity 1 (each
    such circular word has exactly one rotation starting there)."""
    c = cyc(w, L)
    start = next(x for x, m in c.items() if m == 1)
    rem = dict(c)
    rem[start] -= 1
    out = defaultdict(list)
    for x in c:
        out[x[:-1]].append(x)
    total = [0]
    h = len(w)

    def dfs(v, used):
        if total[0] > cap:
            return
        if used == h:
            if v == start[:-1]:
                total[0] += 1
            return
        for x in out[v]:
            if rem[x] > 0:
                rem[x] -= 1
                dfs(x[1:], used + 1)
                rem[x] += 1
    sys.setrecursionlimit(10000)
    dfs(start[1:], 1)
    return total[0]


def part_E():
    n = 0
    for L in range(3, 11):
        for a in range(1, 13):
            w = S_E(a, L)
            h = len(w)
            ok(h == a * L, "[E] len")
            c = cyc(w, L)
            mid = "A" * (L - 2)
            expect = Counter()
            expect["A" * L] += a - 1
            expect["A" * (L - 1) + "C"] += 1
            expect["C" + "A" * (L - 1)] += 1
            for j in range(1, L - 1):
                expect["A" * j + "C" + "A" * (L - 1 - j)] += a
            expect["C" + mid + "C"] += a - 1
            expect = Counter({x: m for x, m in expect.items() if m})
            ok(c == expect, "[E] counts L=%d a=%d" % (L, a))
            ok(primitive(w), "[E] primitive")
            c1 = cyc(w, L - 1)
            ok(len(c1) == L and set(c1.values()) == {a}, "[E] L-1 spectrum")
            if L <= 7 and a <= 8:
                ok(fibre_size_euler(w, L) == 1, "[E] euler L=%d a=%d" % (L, a))
            if h <= 15:
                ok(fibre_size_bruteforce(w, L) == 1,
                   "[E] brute L=%d a=%d" % (L, a))
            b = a + 1
            wb = S_E(b, L)
            cb = cyc(wb, L)
            lcm = a * b * L
            ok(lcm == len(w) * len(wb) // math.gcd(len(w), len(wb)), "[E] lcm")
            lD = {x: b * c.get(x, 0) - a * cb.get(x, 0)
                  for x in set(c) | set(cb)}
            lD = {x: v for x, v in lD.items() if v}
            ok(lD == {"A" * L: -1, "A" * (L - 1) + "C": 1,
                      "C" + "A" * (L - 1): 1, "C" + mid + "C": -1},
               "[E] lcm D L=%d a=%d" % (L, a))
            if L <= 7 and a <= 5:
                ok(first_diff(w, wb, L) == L, "[E] k = L")
                ok(lemma_J_greedy(w, wb, L) == [1, L], "[E] J = {1,L}")
            n += 1
    return n


# ------------------------------------------------------------------ [GA]
LAM = Fr(14, 15)
KD = Fr(19, 20)        # K(x|x)
KO = Fr(1, 60)         # K(y|x), y != x


def Kf(y, x):
    return KD if y == x else KO


def read_law(w, L):
    c = cyc(w, L)
    h = len(w)
    q = {}
    for y in product("ACGT", repeat=L):
        s = Fr(0)
        for x, m in c.items():
            t = Fr(m, h)
            for u, v in zip(y, x):
                t *= Kf(u, v)
            s += t
        q[y] = s
    return q


def gains_bruteforce(L, a):
    b = a + 1
    qa, qb = read_law(S_E(a, L), L), read_law(S_E(b, L), L)
    lcm = a * b * L
    chi = sum((qa[y] - qb[y]) ** 2 / qb[y] for y in qa)
    BC = sum(math.sqrt(float(qa[y]) * float(qb[y])) for y in qa)
    # stable: 1 - BC = (1/2) sum (sqrt qa - sqrt qb)^2
    H = 0.5 * sum((math.sqrt(float(qa[y])) - math.sqrt(float(qb[y]))) ** 2
                  for y in qa)
    DB = -math.log1p(-H)
    ok(abs((1 - BC) - H) < 1e-12, "[GA] BC consistency")
    return chi * lcm * lcm, DB * lcm * lcm


def gains_structural(L, a):
    """Exact structure: every window of S_a either has middle A^{L-2}
    (A^L: a-1, A^{L-1}C: 1, CA^{L-1}: 1, CA^{L-2}C: a-1) or is
    A^j C A^{L-1-j}, 1 <= j <= L-2 (count a).  For a read y with
    y1, yL in {A, C}: q_a(y) = mu(mid)/(aL) [Q_a(y1,yL) + a K(y1|A)K(yL|A) R],
    R = sum over middle letters of K(y|C)/K(y|A) in {1/57, 57, 1}.
    Returns (chi2 lcm^2, Gamma) in floating point."""
    b = a + 1
    lcm = a * b * L
    kd, ko = 19 / 20, 1 / 60

    def K(y, x):
        return kd if y == x else ko

    def Q(m, y1, yL):
        return ((m - 1) * K(y1, "A") * K(yL, "A") + K(y1, "A") * K(yL, "C")
                + K(y1, "C") * K(yL, "A") + (m - 1) * K(y1, "C") * K(yL, "C"))
    M = L - 2
    # distribution of (nC, nGT) among M middle letters from K(.|A)
    lp = [math.lgamma(i + 1) for i in range(M + 1)]
    pts = []
    for nC in range(M + 1):
        for nG in range(M - nC + 1):
            nA = M - nC - nG
            logp = (lp[M] - lp[nA] - lp[nC] - lp[nG] + nA * math.log(kd)
                    + nC * math.log(ko) + nG * math.log(2 * ko))
            if logp < -745:
                continue
            R = nA / 57 + 57 * nC + nG
            pts.append((math.exp(logp), R))
    chi = 0.0
    Hs = 0.0
    lam4 = (14 / 15) ** 4
    for y1 in "AC":
        for yL in "AC":
            ka = K(y1, "A") * K(yL, "A")
            Qa, Qb = Q(a, y1, yL), Q(b, y1, yL)
            for pr, R in pts:
                Tb = (Qb + b * ka * R) / (b * L)
                Ta = (Qa + a * ka * R) / (a * L)
                chi += pr / Tb
                Hs += pr / (math.sqrt(Ta) + math.sqrt(Tb)) ** 2
    chi_l = lam4 * chi                 # chi^2 * lcm^2
    H = 0.5 * lam4 * Hs / (lcm * lcm)  # 1 - BC
    Gamma = -math.log1p(-H) * lcm * lcm
    return chi_l, Gamma


def U_exact():
    sig = Fr(0)
    ab = [(KD ** 2 / 2, KD ** 2 / 57), (KD * KO, KD * KO / 57),
          (KD * KO, KD * KO / 57), (KD ** 2 / 2, KO ** 2 / 57)]
    for al, be in ab:
        sig += max(3 / (al + be), 1 / be)
    return LAM ** 4 * sig / 2, sig


def part_GA():
    U, sig = U_exact()
    Uf = float(U)
    table = {}
    for L, a in ((3, 1), (3, 2), (3, 8), (3, 32), (4, 2), (4, 3), (5, 2),
                 (6, 2), (6, 8), (6, 32)):
        chiL, G = gains_bruteforce(L, a)
        chiS, GS = gains_structural(L, a)
        ok(abs(float(chiL) - chiS) <= 1e-9 * chiS, "[GA] struct chi L=%d a=%d"
           % (L, a))
        ok(abs(G - GS) <= 1e-6 * GS, "[GA] struct Gamma L=%d a=%d" % (L, a))
        ok(G <= float(chiL) / 2 * (1 + 1e-12), "[GA] DB<=chi/2")
        ok(chiL <= 2 * U, "[GA] chi<=2U")
        table[(L, a)] = G
    worst_chi = worst_G = 0.0
    for L in (3, 5, 10, 30, 100, 300, 1000, 2000):
        for a in (1, 2, 10, 100, 10 ** 4, 10 ** 7, 10 ** 10, 10 ** 13):
            chiS, GS = gains_structural(L, a)
            ok(GS <= chiS / 2 * (1 + 1e-9), "[GA] DB<=chi/2 L=%d" % L)
            ok(chiS / 2 <= Uf, "[GA] chi/2<=U L=%d a=%d" % (L, a))
            worst_chi = max(worst_chi, chiS / 2)
            worst_G = max(worst_G, GS)
    return Uf, float(sig), table, worst_chi, worst_G


# ------------------------------------------------------------------ [F1]
def e_onec(L, h, hp):
    """Exact e(f) of Lemma 3.3 for S = A^{h-1}C, g = A^{hp-1}C, J = {L}
    (m = 1, every shift, nu = L, c = 1), f = e_C - e_A."""
    lam = LAM
    S, g = "A" * (h - 1) + "C", "A" * (hp - 1) + "C"
    lcm = h * hp // math.gcd(h, hp)
    f = {"A": -1, "C": 1, "G": 0, "T": 0}
    nu = L
    res = None
    vals = {}
    for T in (S, g):
        n = len(T)
        rep = T * 3
        Ws = [sum(f[rep[u + s]] for s in range(L)) for u in range(n)]
        mean = Fr(sum(Ws), n)
        var = Fr(sum(x * x for x in Ws), n) - mean * mean
        # E f(Y)^2 for the read letter at one position (law of letter = p_T)
        pC = Fr(T.count("C"), n)
        Ef2 = sum(Fr(T.count(x), n) * sum(Kf(y, x) * f[y] ** 2 for y in "ACGT")
                  for x in "AC")
        sig2 = lam ** 2 * var + 1 * 1 * nu * Ef2
        vals[T] = (Fr(sum(Ws), n), sig2, pC)
    # <f, D_J> with D_J the letter-law difference
    dS, dg = Fr(1, h), Fr(1, hp)
    fD = (dS - dg) - (-(dS - dg))
    Delta = nu * lam * fD
    R = nu * 2
    for T in (S, g):
        sig2 = vals[T][1]
        e = Delta ** 2 / (8 * sig2 + Fr(4, 3) * R * Delta)
        res = e if res is None else min(res, e)
    # mean check: E_S F - E_g F = nu lam <f, D_J>
    ok(lam * (vals[S][0] - vals[g][0]) == Delta, "[F1] mean gap")
    return res, lcm


def part_F1():
    worst = None
    n = 0
    for L in range(2, 8):
        for h in range(L + 1, L + 16):
            w = "A" * (h - 1) + "C"
            if h <= 13:
                ok(fibre_size_bruteforce(w, L) == 1, "[F1] member")
            for hp in range(h + 1, L + 24):
                e, lcm = e_onec(L, h, hp)
                r = e * lcm * lcm / L
                ok(r >= Fr(205, 1000), "[F1] e >= 0.205 L/lcm^2 L=%d %d %d"
                   % (L, h, hp))
                worst = r if worst is None else min(worst, r)
                n += 1
    # closed form of the note, L >= 2
    for L in list(range(2, 50)) + [10 ** 3, 10 ** 9]:
        ok(4 * LAM ** 2 / (8 + Fr(8, L) + Fr(16, 3) * LAM) >= Fr(205, 1000),
           "[F1] closed form")
    return n, float(worst)


# ------------------------------------------------------------------- [H]
def part_H():
    members = {}
    for n in range(2, 13):
        for L in (3, 4, 5):
            if n < L:
                continue
            groups = defaultdict(set)
            for t in product("AC", repeat=n):
                u = "".join(t)
                groups[frozenset(cyc(u, L).items())].add(
                    min(u[i:] + u[:i] for i in range(n)))
            for key, cls in groups.items():
                if len(cls) == 1:
                    w = next(iter(cls))
                    if primitive(w):
                        members.setdefault(L, []).append(w)
    found = []
    for L in (3, 4, 5):
        mem = members[L]
        for i, S in enumerate(mem):
            for g in mem[i + 1:]:
                if len(S) == len(g):
                    continue
                if laws_eq(S, g, L - 1) and not laws_eq(S, g, L):
                    g0 = math.gcd(len(S), len(g))
                    ok(g0 >= L, "[H] g0 >= L")
                    if len(S) + len(g) <= 20:
                        ok(lemma_J_greedy(S, g, L) == [1, L], "[H] J")
                    found.append((L, S, g))
    n34 = sum(1 for x in found if x[0] in (3, 4))
    ok(n34 == 60, "[H] 60 pairs at L=3,4 (got %d)" % n34)
    ok(len(found) == 70, "[H] 70 pairs at L=3,4,5 (got %d)" % len(found))
    return n34, len(found)


# ------------------------------------------------------------------- [N]
def ln2_bracket():
    # ln 2 = sum_{k>=1} 1/(k 2^k); tail after K terms < 1/(K 2^K)
    s = Fr(0)
    K = 70
    for k in range(1, K + 1):
        s += Fr(1, k * 2 ** k)
    return s, s + Fr(1, K * 2 ** K)


def part_N(U):
    lo, hi = ln2_bracket()
    v5 = Fr(45472, 855)
    C = Fr(3 * 10 ** 14)
    cB_hi = hi / (684 * v5)
    cB_lo = lo / (684 * v5)
    kap_lo = Fr(1808, 100) / (C * cB_hi)
    kap_hi = Fr(1808, 100) / (C * cB_lo)
    G0 = Fr(111, 10000) * C
    ok(U < G0, "[N] U < G0")
    ok(abs(float(U) - 80612.2) < 0.1, "[N] U value %.2f" % float(U))

    def a0(kap):
        a = int(U / kap)
        while U * (a + 1) >= kap * a * a:
            a += 1
        while U * a < kap * (a - 1) ** 2:
            a -= 1
        return a
    A_lo, A_hi = a0(kap_lo), a0(kap_hi)
    ok(A_lo == 25486781130667, "[N] a0 with kappa lower bound = %d" % A_lo)
    ok(A_hi <= A_lo <= A_hi + 1, "[N] a0 bracket")
    # monotone: once U(a+1) < kappa a^2 it stays (a > U/(2 kappa))
    ok(A_lo > U / (2 * kap_lo), "[N] monotone region")
    # Theorem R arithmetic
    T = Fr(55 * 10 ** 7)  # 5.5e8
    ok(T == 550000000, "[N] T")
    # g0 < sqrt(L/T) < 2 iff L < 4T = 2.2e9
    ok(4 * T == 2200000000, "[N] 2.2e9")
    # (k-1)/L < 1/sqrt(T L) < 2e-9 for L > T
    ok(1 / math.sqrt(550000000.0 * 550000001.0) < 2e-9, "[N] 2e-9")
    ok(Fr(21, 1) * 10 ** 6 * (1 - Fr(2, 10 ** 9)) - 1 >= Fr(209, 10) * 10 ** 6,
       "[N] 2.09e7")
    # Corollary A constant (B^4 form) Q_B with c_A at m = 5
    CcB_lo = C * cB_lo
    cA = min((2 * LAM ** 2) ** m / (8 * m * (1 + m * m)) for m in range(1, 40))
    QB = CcB_lo * cA / (2 * Fr(207945, 100000))
    ok(QB > Fr(21, 1) * 10 ** 6, "[N] Q_B >= 2.1e7 (%.4g)" % float(QB))
    # audit sketch: an m = 1 product contrast e_v - e_w (Phi = 2) gives
    # e >= N/(16 lcm^2 (1+beta)(1+eps)); threshold C c_B / (32 * 2.07945)
    Q1 = CcB_lo / (32 * Fr(207945, 100000))
    ok(Q1 > Fr(85, 1) * 10 ** 6, "[N] m=1 product threshold %.4g" % float(Q1))
    ok(2 * LAM ** 2 > 1, "[N] 2 lam^2 > 1")
    # m = 2 product contrast: lam^4 / (8 * 2 * max(4 lam^4, 4)) constant
    c2 = LAM ** 4 / (8 * 2 * max(4 * LAM ** 4, 4))
    Q2 = CcB_lo * c2 / (2 * Fr(207945, 100000))
    ok(Q2 < Fr(21, 1) * 10 ** 6, "[N] m=2 product threshold below 2.1e7")
    # audit sketch: Theorem A's first form keeps Phi = ||lcm D_J||^2; with
    # Lemma LC, f_* is certified when (1+beta) Gamma / (N Phi) <= c_m C,
    # c_m = ln2 lam^{2m} / (3 * 4 * 8 * 2.07945 * m (1 + m^2)) (t = 3 worst)
    cm = [lo * LAM ** (2 * m) / (3 * 4 * 8 * Fr(207945, 100000) * m * (1 + m * m)
                                 * (1 + Fr(1, 10 ** 4))) for m in (1, 5)]
    ok(cm[0] * C > Fr(45, 1) * 10 ** 10, "[N] Phi-kept constant m=1 %.3g"
       % float(cm[0] * C))
    ok(cm[1] * C > 4 * 10 ** 9, "[N] Phi-kept constant m=5 %.3g"
       % float(cm[1] * C))
    # numbers quoted in the summary
    ratio = U * 225 / 98
    ok(ratio > 180000, "[N] whole-read / certified floor up to %.4g"
       % float(ratio))
    prod2 = G0 * Fr(225, 98) * Fr(21, 1) * 10 ** 6
    ok(prod2 > 10 ** 20, "[N] two-region product %.3g" % float(prod2))
    # one-C promise step: 0.205/2 >= 0.1
    ok(Fr(205, 1000) / 2 >= Fr(1, 10), "[N] one-C promise")
    return float(kap_lo), A_lo, float(QB), float(Q1), float(Q2), \
        float(ratio), float(prod2)


# ----------------------------------------------------------------- [MUT]
def part_MUT():
    # Lemma K is false without primitivity of S: S = (AC)^2, g = ACACAC?
    # Both non-primitive; laws equal at every level, gcd 2 < j + 1 for j = 2.
    S, g = "ACAC", "ACACAC"
    ok(laws_eq(S, g, 3) and math.gcd(4, 6) < 4, "[MUT] needs primitive")
    # strengthening k <= g0 - 1 fails on a real pair
    S, g = "AAAC", "AAAACAAC"
    k = 1
    while laws_eq(S, g, k):
        k += 1
    ok(k == 4 and math.gcd(4, 8) == 4, "[MUT] tight k = g0 = 4")
    # MH strengthened to min(n+2, h) fails
    w = "AAAC"
    ok(len(cyc(w, 1)) < min(1 + 2, 4), "[MUT] MH +2 fails")
    # GJ strengthened (J in last k-1) fails on the tight pair at L = 5
    J = lemma_J_greedy("AAAC", "AAAACAAC", 4)
    ok(min(J) == 1, "[MUT] GJ J starts at L-k+1 = 1 (J=%s)" % J)
    # U/50 fails
    U, _ = U_exact()
    # U is loose (true sup about 1.4e3) but a bound U/150 already fails,
    # and so does any L-free bound of 50: the gain grows with L at first
    chiS, GS = gains_structural(1000, 1)
    ok(chiS / 2 > float(U) / 150, "[MUT] U/150 violated at L=1000, a=1")
    ok(GS > 50, "[MUT] Gamma <= 50 violated at L=1000, a=1")


def main():
    nMH = part_MH()
    nK, tight, eqany = part_K()
    nKf = part_K_families()
    nGJ = part_GJ_DV()
    nE = part_E()
    Uf, sig, table, wchi, wG = part_GA()
    nF1, worstF1 = part_F1()
    n34, nH = part_H()
    U, _ = U_exact()
    kap, a0, QB, Q1, Q2, ratio, prod2 = part_N(U)
    part_MUT()
    print("[MH] %d (word, level) cases" % nMH)
    print("[K] %d pairs (%d with some equal level), tight k=g0>=2: %d; "
          "families %d" % (nK, eqany, tight, nKf))
    print("[GJ/DV] %d (pair, L) cases" % nGJ)
    print("[E] %d family members" % nE)
    print("[GA] U = %.2f, Sigma = %.2f; worst chi2 lcm^2/2 = %.2f, worst "
          "Gamma = %.2f (L<=2000, a<=1e13)" % (Uf, sig, wchi, wG))
    print("[GA] small Gamma: " + ", ".join("L%d a%d %.3f" % (k[0], k[1], v)
                                          for k, v in sorted(table.items())))
    print("[F1] %d one-C pairs, min e lcm^2/L = %.4f" % (nF1, worstF1))
    print("[H] %d pairs at L=3,4; %d with L=5" % (n34, nH))
    print("[N] kappa >= %.5e, a0 = %d, Q_B = %.4g, m=1 product %.4g, "
          "m=2 product %.4g, U*225/98 = %.4g, two-region product %.3g"
          % (kap, a0, QB, Q1, Q2, ratio, prod2))
    if BAD:
        for m in BAD[:25]:
            print("FAIL:", m)
        print("FAILED: %d of %d checks" % (len(BAD), NCHK))
        sys.exit(1)
    print("OK: %d checks passed" % NCHK)


if __name__ == "__main__":
    main()
