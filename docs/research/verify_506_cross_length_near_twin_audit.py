#!/usr/bin/env python3
"""Independent audit checker for cross-length-near-twin-506.md (#506, eps = 1/20).

Standard library only; run with `python3 -I`.  Shares no code with the
note's verifier.  Prints a line starting "OK:" and exits 0 when every check
passes; otherwise prints the failures and exits 1.

Blocks
  [P]  Theorem P on small de Bruijn instances: membership of S_k, S_{k+1} in
       C_506(L) by brute-force fibres (multiset permutations, no BEST) and by
       exhaustive Eulerian-circuit search; primitivity; p + L distinct
       windows; the exact window-law difference (delta - rho)/(k(k+1)p);
       the chi-square bound L v5/(k^3 (k+1) p) (exact for L <= 4, floats with
       20x margin above); D_B <= KL/2 <= chi2/2.  Mutation: with r = L the
       membership claim fails on some instance.
  [J]  Lemma J on members of C_506(L) over ACGT (brute-force fibres): an own
       greedy J; D_J != 0; every proper subset of J (all of them, not only
       J minus one point) has zero marginal; 2^|J| <= |supp D_J| <= h + h';
       the collapse (q_S)_J - (q_g)_J = lambda^|J| D_J exactly; the noisy
       J-marginal TV >= (2 lambda)^|J| / (2 lcm) >= lambda/lcm exactly;
       D_B on J >= (98/225)/lcm^2 and data processing (full read D_B >= J
       D_B); the integer table transform 60^m |g| (q_g)_J = K'^{(x)m} c_{g,J}.
  [M]  Theorem M's contest on tiny pairs: exact Pr_S[Lambda_J <= 1] over all
       read outcomes for n <= 6 vs e^{1/2} BC_J^n; rounding to grid 1/(2n)
       keeps |Lambda^ - Lambda| <= 1 and exact antisymmetry.
  [E]  Constants: v5, kappa, (9/8) v5/kappa, L1(C), the 2.016 t bound for
       real t, Corollary P's two instances (near-twin inequality, Guard T
       failing via Lemma U's bound, distinct/L), bullet-3 range of r,
       Lemma CAP constant, inverse-channel norm 31/28, and the audit's
       error-budget and guard findings (R-CL repairs).
"""
import itertools
import math
import random
import sys
from fractions import Fraction as Fr

BAD = []
N_OK = [0]


def ensure(cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append(what)


LAMBDA = Fr(14, 15)
ALPH = "ACGT"


# ------------------------------------------------------------------ basics
def windows(w, L):
    n = len(w)
    return [tuple(w[(i + j) % n] for j in range(L)) for i in range(n)]


def spectrum(w, L):
    d = {}
    for x in windows(w, L):
        d[x] = d.get(x, 0) + 1
    return d


def rot_canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def primitive(w):
    n = len(w)
    for d in range(1, n):
        if n % d == 0 and w == w[d:] + w[:d]:
            return False
    return True


def multiset_perms(letters):
    """Distinct permutations of a multiset (iterative, lexicographic)."""
    a = sorted(letters)
    n = len(a)
    while True:
        yield "".join(a)
        i = n - 2
        while i >= 0 and a[i] >= a[i + 1]:
            i -= 1
        if i < 0:
            return
        j = n - 1
        while a[j] <= a[i]:
            j -= 1
        a[i], a[j] = a[j], a[i]
        a[i + 1:] = reversed(a[i + 1:])


def fibre_brute(w, L):
    """Set of rotation classes with the same cyclic L-spectrum (exact:
    the L-spectrum fixes the letter multiset)."""
    target = spectrum(w, L)
    out = set()
    for v in multiset_perms(list(w)):
        if spectrum(v, L) == target:
            out.add(rot_canon(v))
    return out


def member_brute(w, L):
    return len(w) >= L and primitive(w) and len(fibre_brute(w, L)) == 1


def circuits_distinct(w, L, cap=3):
    """Exhaustive search over Eulerian circuits of the order-(L-1) de Bruijn
    multigraph of w, all starting with the edge of the first window of w;
    returns the set of distinct circular words spelled (up to `cap`)."""
    spec = spectrum(w, L)
    first = windows(w, L)[0]
    h = len(w)
    out_edges = {}
    for x in spec:
        out_edges.setdefault(x[:-1], []).append(x)
    found = set()
    rem = dict(spec)
    rem[first] -= 1
    seq = [first]

    def dfs(v):
        if len(found) >= cap:
            return
        if len(seq) == h:
            word = "".join(e[0] for e in seq)
            found.add(rot_canon(word))
            return
        for x in out_edges.get(v, []):
            if rem[x] > 0:
                rem[x] -= 1
                seq.append(x)
                dfs(x[1:])
                seq.pop()
                rem[x] += 1

    sys.setrecursionlimit(10000)
    dfs(first[1:])
    return found


def de_bruijn_martin(r):
    """Binary de Bruijn word over {A,C} by the prefer-one rule."""
    s = [0] * r
    seen = {tuple(s)}
    while True:
        for b in (1, 0):
            cand = tuple(s[len(s) - r + 1:] + [b]) if r > 1 else (b,)
            if cand not in seen:
                seen.add(cand)
                s.append(b)
                break
        else:
            break
    word = s[:2 ** r]
    return "".join("AC"[b] for b in word)


# ------------------------------------------------------------- noisy laws
def mism(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def law_int(spec, m):
    """N(y) = sum_x c(x) 57^(m - mismatches); law = N/(h 60^m)."""
    res = {}
    for y in itertools.product(ALPH, repeat=m):
        res[y] = sum(c * 57 ** (m - mism(y, x)) for x, c in spec.items())
    return res


def transform_int(spec, m):
    """Coordinatewise transform with K'(a,a)=57, K'(a,b)=1 (O(m 4^m))."""
    idx = {a: i for i, a in enumerate(ALPH)}
    arr = [0] * (4 ** m)
    for x, c in spec.items():
        k = 0
        for a in x:
            k = 4 * k + idx[a]
        arr[k] += c
    stride = 1
    for _ in range(m):
        new = [0] * len(arr)
        for base in range(len(arr)):
            digit = (base // stride) % 4
            tot = 0
            for d in range(4):
                src = base + (d - digit) * stride
                tot += arr[src] * (57 if d == digit else 1)
            new[base] = tot
        arr = new
        stride *= 4
    out = {}
    for k in range(4 ** m):
        y = []
        kk = k
        for _ in range(m):
            y.append(ALPH[kk % 4])
            kk //= 4
        out[tuple(reversed(y))] = arr[k]
    return out


def proj(spec, J):
    d = {}
    for x, c in spec.items():
        v = tuple(x[j] for j in J)
        d[v] = d.get(v, 0) + c
    return d


def marg_diff(specS, hS, specg, hg, J):
    a, b = proj(specS, J), proj(specg, J)
    keys = set(a) | set(b)
    return {v: Fr(a.get(v, 0), hS) - Fr(b.get(v, 0), hg) for v in keys}


def nonzero(d):
    return any(x != 0 for x in d.values())


# --------------------------------------------------------------------- [P]
def block_P():
    info = []
    v5 = Fr(14, 15) ** 2 * (Fr(20, 19) + 60)
    for r in (1, 2, 3):
        u = de_bruijn_martin(r)
        p = len(u)
        ensure(p == 2 ** r, "[P] de Bruijn length r=%d" % r)
        ensure(len({tuple(u[(i + j) % p] for j in range(r))
                    for i in range(p)}) == p, "[P] de Bruijn windows r=%d" % r)
        for L in range(r + 1, p + 1):
            if L < 2:
                continue
            for k in (2, 3):
                S = "T" + (u * k)[1:]
                g = "T" + (u * (k + 1))[1:]
                h, hp = len(S), len(g)
                for w in (S, g):
                    ensure(primitive(w), "[P] primitive")
                    if len(w) <= 16:
                        ensure(member_brute(w, L), "[P] brute member %s L=%d"
                               % (w, L))
                    c = circuits_distinct(w, L)
                    ensure(len(c) == 1, "[P] circuit-forced %s L=%d" % (w, L))
                    ensure(len(spectrum(w, L)) == p + L, "[P] distinct p+L")
                lcm = h * hp // math.gcd(h, hp)
                ensure(lcm == k * (k + 1) * p, "[P] lcm")
                sS, sg = spectrum(S, L), spectrum(g, L)
                diff = {x: Fr(sS.get(x, 0), h) - Fr(sg.get(x, 0), hp)
                        for x in set(sS) | set(sg)}
                nz = {x: d for x, d in diff.items() if d != 0}
                plus = [x for x, d in nz.items() if d == Fr(1, lcm)]
                minus = [x for x, d in nz.items() if d == Fr(-1, lcm)]
                ensure(len(nz) == 2 * L and len(plus) == L and len(minus) == L,
                       "[P] diff is +-1/lcm on 2L windows")
                ensure(all("T" in x for x in plus) and
                       all("T" not in x for x in minus), "[P] diff sides")
                # chi2(q_S || q_g)
                if L <= 6:
                    NS, Ng = law_int(sS, L), law_int(sg, L)
                    bound = L * v5 / (k ** 3 * (k + 1) * p)
                    if L <= 4:
                        chi2 = sum((Fr(NS[y], h) - Fr(Ng[y], hp)) ** 2
                                   / Fr(Ng[y], hp) for y in NS) / 60 ** L
                        ensure(chi2 <= bound, "[P] chi2 exact bound")
                        ratio = float(chi2 / bound)
                    else:
                        D = 60.0 ** L
                        chi2f = sum((NS[y] / h - Ng[y] / hp) ** 2
                                    / (Ng[y] / hp) for y in NS) / D
                        ensure(chi2f <= float(bound) * (1 + 1e-9), "[P] chi2 float")
                        ratio = chi2f / float(bound)
                    D = 60.0 ** L
                    BC = sum(math.sqrt(NS[y] / h * Ng[y] / hp) for y in NS) / D
                    KL = sum(NS[y] / h / D * math.log((NS[y] / h) / (Ng[y] / hp))
                             for y in NS)
                    DB = -math.log(min(BC, 1.0))
                    ensure(DB <= KL / 2 + 1e-15, "[P] D_B <= KL/2")
                    ensure(KL <= ratio * float(bound) * (1 + 1e-9) + 1e-15,
                           "[P] KL <= chi2")
                    info.append(ratio)
    # mutation: r = L (hypothesis r <= L-1 violated) must break membership
    broke = 0
    for r in (2, 3):
        u = de_bruijn_martin(r)
        L = r
        for k in (2, 3):
            S = "T" + (u * k)[1:]
            if len(circuits_distinct(S, L)) > 1:
                broke += 1
    ensure(broke > 0, "[P] mutation r=L should break membership")
    return info, broke


# --------------------------------------------------------------------- [J]
def members(L, hmax):
    mem = []
    for h in range(L, hmax + 1):
        groups = {}
        for t in itertools.product(ALPH, repeat=h):
            w = "".join(t)
            key = tuple(sorted(spectrum(w, L).items()))
            groups.setdefault(key, set()).add(rot_canon(w))
        for key, cls in groups.items():
            if len(cls) == 1:
                w = next(iter(cls))
                if primitive(w):
                    mem.append(w)
    return mem


def greedy(sS, hS, sg, hg, L):
    J = list(range(L))
    for i in range(L):
        Jp = [j for j in J if j != i]
        if Jp and nonzero(marg_diff(sS, hS, sg, hg, Jp)):
            J = Jp
    return J


def block_J():
    rng = random.Random(20261224)
    stats = {"pairs": 0, "cross": 0, "minratio": None, "nonmin_size": 0}
    for L, hmax in ((2, 5), (3, 6)):
        mem = members(L, hmax)
        pairs = [(a, b) for a in mem for b in mem if a < b]
        rng.shuffle(pairs)
        cross = [pq for pq in pairs if len(pq[0]) != len(pq[1])][:260]
        same = [pq for pq in pairs if len(pq[0]) == len(pq[1])][:40]
        # the one-C family, which is the X5(2) extremal shape
        oneC = [("A" * (h - 1) + "C", "A" * h + "C") for h in range(L, hmax)]
        for S, g in cross + same + oneC:
            h, hp = len(S), len(g)
            lcm = h * hp // math.gcd(h, hp)
            sS, sg = spectrum(S, L), spectrum(g, L)
            J = greedy(sS, h, sg, hp, L)
            m = len(J)
            DJ = marg_diff(sS, h, sg, hp, J)
            ensure(nonzero(DJ), "[J] D_J != 0")
            for size in range(0, m):
                for T in itertools.combinations(J, size):
                    if size == 0:
                        tot = sum(DJ.values())
                        ensure(tot == 0, "[J] total mass")
                    else:
                        ensure(not nonzero(marg_diff(sS, h, sg, hp, list(T))),
                               "[J] proper subset marginal %s %s" % (S, g))
            # minimum size, informational
            msize = min(s for s in range(1, L + 1)
                        for T in itertools.combinations(range(L), s)
                        if nonzero(marg_diff(sS, h, sg, hp, list(T))))
            if msize < m:
                stats["nonmin_size"] += 1
            supp = sum(1 for d in DJ.values() if d != 0)
            ensure(2 ** m <= supp <= h + hp, "[J] support")
            ensure(m <= math.log2(h + hp) + 1e-12, "[J] |J| <= log2(h+h')")
            pS, pg = proj(sS, J), proj(sg, J)
            NS, Ng = law_int(pS, m), law_int(pg, m)
            TS, Tg = transform_int(pS, m), transform_int(pg, m)
            ensure(NS == TS and Ng == Tg, "[J] table transform")
            den = 60 ** m
            tv = Fr(0)
            ok_collapse = True
            for v in NS:
                d = Fr(NS[v], h * den) - Fr(Ng[v], hp * den)
                if d != LAMBDA ** m * DJ.get(v, Fr(0)):
                    ok_collapse = False
                tv += abs(d)
            tv /= 2
            ensure(ok_collapse, "[J] collapse %s %s" % (S, g))
            b1 = (2 * LAMBDA) ** m / (2 * lcm)
            ensure(tv >= b1 >= LAMBDA / lcm, "[J] TV bound %s %s" % (S, g))
            r = tv / b1
            if stats["minratio"] is None or r < stats["minratio"]:
                stats["minratio"] = r
            BCJ = sum(math.sqrt(NS[v] / h * Ng[v] / hp) for v in NS) / den
            DBJ = -math.log(BCJ)
            ensure(DBJ >= (98 / 225) / lcm ** 2 * (1 - 1e-9), "[J] D_B on J")
            if L <= 3:
                NSf, Ngf = law_int(sS, L), law_int(sg, L)
                denf = 60 ** L
                BCf = sum(math.sqrt(NSf[y] / h * Ngf[y] / hp)
                          for y in NSf) / denf
                ensure(-math.log(BCf) >= DBJ * (1 - 1e-9), "[J] data processing")
            stats["pairs"] += 1
            if h != hp:
                stats["cross"] += 1
    return stats


# --------------------------------------------------------------------- [M]
def block_M():
    pairs = [("AC", "AAC", 2), ("AAC", "AAAC", 2), ("ACG", "AACG", 2),
             ("AACC", "AAACC", 3), ("ACGT", "AACGT", 2)]
    worst = 0.0
    for S, g, L in pairs:
        h, hp = len(S), len(g)
        sS, sg = spectrum(S, L), spectrum(g, L)
        J = greedy(sS, h, sg, hp, L)
        m = len(J)
        pS = {v: c / (h * 60 ** m) for v, c in law_int(proj(sS, J), m).items()}
        pg = {v: c / (hp * 60 ** m) for v, c in law_int(proj(sg, J), m).items()}
        outs = list(pS)
        BC = sum(math.sqrt(pS[v] * pg[v]) for v in outs)
        llr = {v: math.log(pS[v] / pg[v]) for v in outs}
        for n in range(1, 7):
            if len(outs) ** n > 200000:
                break
            # exact distribution of Lambda via convolution over counts
            prob_le1 = 0.0
            for combo in itertools.combinations_with_replacement(range(len(outs)), n):
                cnt = {}
                for i in combo:
                    cnt[i] = cnt.get(i, 0) + 1
                coef = math.factorial(n)
                for c in cnt.values():
                    coef //= math.factorial(c)
                lam = sum(llr[outs[i]] for i in combo)
                pr = coef * math.prod(pS[outs[i]] for i in combo)
                if lam <= 1:
                    prob_le1 += pr
            bound = math.exp(0.5) * BC ** n
            ensure(prob_le1 <= bound * (1 + 1e-9), "[M] Chernoff on J")
            worst = max(worst, prob_le1 / bound)
            # rounding to grid 1/(2n): |Lambda^ - Lambda| <= 1, antisymmetry
            q = 2 * n
            lS = {v: round(math.log(pS[v]) * q) / q for v in outs}
            lg = {v: round(math.log(pg[v]) * q) / q for v in outs}
            for combo in itertools.combinations_with_replacement(range(len(outs)), n):
                a = sum(lS[outs[i]] - lg[outs[i]] for i in combo)
                b = sum(lg[outs[i]] - lS[outs[i]] for i in combo)
                lam = sum(llr[outs[i]] for i in combo)
                ensure(abs(a - lam) <= 1 + 1e-9 and a == -b, "[M] rounding")
    return worst


# --------------------------------------------------------------------- [E]
# rigorous rational bounds
LN2_L, LN2_U = Fr(693147180559945, 10 ** 15), Fr(693147180559946, 10 ** 15)
LN43_U = Fr(287682072451781, 10 ** 15) + Fr(1, 10 ** 15)
C3 = 3 * 10 ** 14


def block_E():
    out = {}
    v5 = Fr(14, 15) ** 2 * (Fr(20, 19) + 60)
    ensure(v5 == Fr(45472, 855), "[E] v5 value")
    # v5 as chi2(K(.|b)||K(.|a))
    Pb = [Fr(57, 60), Fr(1, 60), Fr(1, 60), Fr(1, 60)]
    Pa = [Fr(1, 60), Fr(57, 60), Fr(1, 60), Fr(1, 60)]
    ensure(sum((x - y) ** 2 / y for x, y in zip(Pb, Pa)) == v5, "[E] v5 chi2")
    cB_L, cB_U = LN2_L / (684 * v5), LN2_U / (684 * v5)
    CcB_L, CcB_U = C3 * cB_L, C3 * cB_U
    ensure(Fr(5715, 10 ** 3) * 10 ** 6 < CcB_L / 1000 < CcB_U / 1000 <
           Fr(5717, 10 ** 3) * 10 ** 6, "[E] C c_B = 5.716e9")
    kap_L, kap_U = Fr(1808, 100) / CcB_U, Fr(1808, 100) / CcB_L
    ensure(Fr(3162, 10 ** 12) < kap_L and kap_U < Fr(3164, 10 ** 12),
           "[E] kappa = 3.163e-9")
    # (9/8) v5/kappa
    fac_U = Fr(9, 8) * v5 / kap_L
    ensure(fac_U < Fr(19, 10) * 10 ** 10, "[E] (9/8)v5/kappa < 1.9e10")
    out["fac"] = float(fac_U)
    # L1
    L1_L = Fr(49, 225) * CcB_L / Fr(202, 100)
    ensure(L1_L > Fr(616, 100) * 10 ** 8, "[E] L1 > 6.16e8")
    out["L1"] = float(L1_L)
    # 2.016 t for real t >= 3, k <= 16: f(t) = 2.016 t - t ln2 - ln(2k) - 1/2
    # is increasing; check f(3) >= 0 at k = 16 with rigorous ln 32 = 5 ln 2.
    f3 = Fr(2016, 1000) * 3 - 3 * LN2_U - 5 * LN2_U - Fr(1, 2)
    ensure(f3 > 0, "[E] 2.016 t at t=3, k=16")
    out["f3"] = float(f3)
    # slack: 2.02 t - (49/225)/B^4 >= 2.016 t for t >= 3, B >= 3
    ensure(Fr(4, 1000) * 3 > Fr(49, 225) / 81, "[E] slack")
    # Theorem M(2) chain at L = L1 boundary: (49/225) C c_B t / L >= 2.02 t
    ensure(Fr(49, 225) * CcB_L / L1_L >= Fr(202, 100), "[E] L1 chain")
    # Lemma CAP
    ensure(2 * LN2_L - 1 > Fr(1, 3), "[E] CAP 2ln2-1 > 1/3")
    # MGF bound on [0,1]: E e^{theta Z} <= 1 + mu(e^theta - 1) <= e^{mu(e^theta-1)}
    for mu in (0.01, 0.2, 0.5, 0.9):
        ensure(1 + mu * (2 - 1) <= math.exp(mu * (2 - 1)), "[E] CAP mgf")
    # inverse channel 1->1 norm
    Kinv_diag = (1 / LAMBDA) * (1 - (1 - LAMBDA) / 4)
    Kinv_off = (1 / LAMBDA) * ((1 - LAMBDA) / 4)
    ensure(Kinv_diag + 3 * Kinv_off == Fr(31, 28), "[E] inverse norm 31/28")
    # K * Kinv = I check
    K = [[Fr(57, 60) if i == j else Fr(1, 60) for j in range(4)] for i in range(4)]
    Ki = [[Kinv_diag if i == j else -Kinv_off for j in range(4)] for i in range(4)]
    prod = [[sum(K[i][l] * Ki[l][j] for l in range(4)) for j in range(4)]
            for i in range(4)]
    ensure(all(prod[i][j] == (1 if i == j else 0) for i in range(4)
               for j in range(4)), "[E] Kinv")
    # Corollary P instances
    inst = []
    for (L, r) in ((400, 30), (10 ** 9, 60)):
        p = 2 ** r
        ensure(L <= p and r <= L - 1, "[E] P hypotheses")
        # k from the true kappa: floor((9/8)(v5/kappa) p^2) + 2; use both bounds
        for kap in (kap_L, kap_U):
            k = (Fr(9, 8) * v5 * p * p / kap).__floor__() + 2
            B = (k + 1) * p
            lhs = L * v5 / (2 * k ** 3 * (k + 1) * p)
            ensure(lhs < kap_L * L / Fr(B) ** 3, "[E] near-twin L=%d" % L)
            ensure(B * L > Fr(1377, 10) * 10 ** 6, "[E] BL")
            # Lemma U: C N* <= C((225/98) B^4 (B ln4 + ln4/3 + t ln2) + 1)
            for t in (3, 10, 100):
                ub = C3 * (Fr(225, 98) * B ** 4 * (2 * B * LN2_U + LN43_U
                                                    + t * LN2_U) + 1)
                ensure(ub < 4 ** L * (B + 1), "[E] Guard T fails L=%d" % L)
            # leftover regime (Corollary M) needs C N* < 2(225/98)2.016 t B^4;
            # X5(2) lower bound C c_B B^4 t/L vs that threshold:
            thr = 2 * Fr(225, 98) * Fr(2016, 1000)
            lowr = CcB_U / L  # upper estimate of the lower bound coefficient
            ubr = C3 * Fr(225, 98) * (2 * B * LN2_L)  # coefficient of B^4 t? (>> thr)
            inst.append((L, r, float(math.log10(B)), (p + L) / L,
                         float(CcB_L / L / thr), float(ubr > thr)))
    out["inst"] = inst
    # instance 2: lower bound alone does not exclude the leftover, Lemma U
    # does not place it there (the upper bound is ~B^5, far above 9.26 t B^4)
    L, r = 10 ** 9, 60
    ensure(CcB_U / L < 2 * Fr(225, 98) * Fr(2016, 1000), "[E] inst2 lower < thr")
    # bullet 3: r_max = floor((2L - 221)/15): Guard T still fails (log2 form,
    # rigorous enough: use exact integers for L <= 2000)
    for L in (200, 400, 1000, 2000):
        rmax = (2 * L - 221) // 15
        if rmax < math.ceil(math.log2(L)):
            continue
        p = 2 ** rmax
        k = (Fr(9, 8) * v5 * p * p / kap_L).__floor__() + 2
        B = (k + 1) * p
        ub = C3 * (Fr(225, 98) * B ** 4 * (2 * B * LN2_U + LN43_U + 3 * LN2_U) + 1)
        ensure(ub < 4 ** L * (B + 1), "[E] bullet3 L=%d r=%d" % (L, rmax))
        out.setdefault("b3", []).append((L, rmax))
    # actual largest r for which Lemma U still shows Guard T failing at
    # L = 1000 (the note's (2L-221)/15 is conservative: it drops the factor
    # B+1 on the right side)
    L = 1000
    best = None
    for rr in range(10, 200):
        p = 2 ** rr
        k = (Fr(9, 8) * v5 * p * p / kap_L).__floor__() + 2
        B = (k + 1) * p
        ub = C3 * (Fr(225, 98) * B ** 4 * (2 * B * LN2_U + LN43_U + 3 * LN2_U) + 1)
        if ub < 4 ** L * (B + 1):
            best = rr
        else:
            break
    ensure(best is not None and best >= (2 * L - 221) // 15, "[E] bullet3 range")
    out["b3max"] = (L, best, (2 * L - 221) // 15)
    # error budgets (audit findings)
    e = math.e
    # TOUR4_B: delta/2 + (k-1) delta/(2k) < delta
    for k in range(1, 17):
        ensure(Fr(1, 2) + Fr(k - 1, 2 * k) < 1, "[E] TOUR4 budget")
    # per-pair remark inside TOUR2_B (exact TOUR2 terms): E delta/2,
    # E2 (k-1) e delta'' = (k-1)/(8k) delta, certified contests (k-1)/(2k) delta
    def remark(k, cert):
        return Fr(1, 2) + Fr(k - 1, 8 * k) + (k - 1) * cert(k)
    over = [k for k in range(1, 17) if remark(k, lambda k: Fr(1, 2 * k)) > 1]
    ensure(over == list(range(6, 17)), "[E] per-pair remark over budget k>=6")
    ensure(all(remark(k, lambda k: Fr(1, 4 * k)) <= 1 for k in range(1, 17)),
           "[E] per-pair repaired with ln(4k/delta)")
    out["over"] = over
    # Section 4 reduction: E + E2 + E3 + E4 + abort, exact TOUR2 terms
    def red(k, ab):
        return (0.5 + (k - 1) / (8 * k) + (k - 1) / (4 * k)
                + (k - 1) / (8 * e * k) + ab)
    ensure(red(16, 1 / 8) > 1, "[E] Q* reduction over budget at k=16")
    ensure(all(red(k, 1 / 16) < 1 for k in range(1, 17)),
           "[E] Q* reduction repaired (abort delta/16)")
    out["red"] = (red(16, 1 / 8), red(16, 1 / 16))
    # guard with k^2: C >= 256 K_M/(3 c_B) <= 3e14 needs K_M <= 6.7e7
    KM_max = Fr(3 * C3, 256) * cB_L
    ensure(Fr(66, 1) * 10 ** 6 < KM_max < Fr(68, 1) * 10 ** 6, "[E] guard K_M")
    out["KM"] = float(KM_max)
    # B^4 >= lcm^2 for distinct lengths <= B
    for B in range(3, 60):
        ensure(all((h * hp // math.gcd(h, hp)) ** 2 < B ** 4
                   for h in range(2, B + 1) for hp in range(2, B + 1)),
               "[E] lcm^2 < B^4")
    # |J| bound: 4^m <= (h+h')^2 <= 4B^2, 57^m <= (2B)^log2(57)
    ensure(abs(math.log2(57) - 5.833) < 1e-3, "[E] log2 57")
    return out


def main():
    pinfo, broke = block_P()
    jst = block_J()
    mw = block_M()
    est = block_E()
    if BAD:
        for b in BAD[:40]:
            print("FAIL:", b)
        print("FAILED: %d of %d checks" % (len(BAD), N_OK[0]))
        sys.exit(1)
    print("[P] %d chi2 instances, ratio chi2/bound in [%.3f, %.3f]; "
          "mutation r=L breaks membership on %d" % (len(pinfo), min(pinfo),
                                                     max(pinfo), broke))
    print("[J] %d pairs (%d cross-length); min TV/bound %.4f; "
          "greedy J larger than min size on %d pairs"
          % (jst["pairs"], jst["cross"], float(jst["minratio"]),
             jst["nonmin_size"]))
    print("[M] max Pr[Lambda_J<=1]/(e^.5 BC^n) = %.3f" % mw)
    print("[E] (9/8)v5/kappa < %.4g; L1 > %.4g; f(3) = %.5f; K_M max %.3g"
          % (est["fac"], est["L1"], est["f3"], est["KM"]))
    for (L, r, lgB, dl, rat, _) in est["inst"][::2]:
        print("[E] L=%d r=%d log10 B=%.2f distinct/L=%.3g "
              "(X5(2) lower coefficient)/(leftover threshold)=%.3g"
              % (L, r, lgB, dl, rat))
    print("[E] per-pair remark over budget for k in", est["over"],
          "; Q* reduction budget at k=16: %.4f (abort d/8), %.4f (abort d/16)"
          % est["red"])
    print("[E] bullet-3 r_max checked:", est.get("b3"), "; at L=1000 largest r =", est["b3max"][1], "vs note", est["b3max"][2])
    print("OK: %d checks passed" % N_OK[0])


if __name__ == "__main__":
    main()
