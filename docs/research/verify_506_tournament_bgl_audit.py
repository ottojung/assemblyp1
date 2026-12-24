#!/usr/bin/env python3
"""Independent audit checks for tournament-bgl-506.md (standard library only).

Written from the note's text only; shares no code with verify_506_tournament_bgl.py.

[M] Lemma M: for every primitive circular word of length h <= 8 over ACGT and every
    2 <= L <= h: exact BEST count (integer Bareiss determinant) equals
    sum_{w in fibre} prod m_x!/sigma(w) (fibre by brute force over all 4^h words);
    0 <= ec - prod m_x! < 4^h h!; my own CRT test with the note's stopping rule agrees
    with brute force.  Non-primitive words: the criterion alone is wrong (needs step (i)).
[P] stopping rule: for h = 2..1200 the exact product of the primes <= X exceeds 4^h h!;
    X <= 8(h log2 h + 2h) + 64 and pi(X) <= 3h + 20 for h = 2..20000 (all h).
    Rosser-Schoenfeld (1962) (3.16) theta(x) > x(1 - 1/ln x) for 41 <= x <= 2e6 and
    (3.6) pi(x) < 1.25506 x/ln x for 1 < x <= 2e6, checked at the worst points;
    sum floor(log2 p) >= theta(x)/ln 2 - pi(x).
[L] likelihood facts on an L = 3 tiny model with a word set different from the note's
    verifier (lengths 3..5, words using G and T): E_S e^{Lambda(g,S)} = 1,
    E_S e^{-Lambda(S,g)/2} = BC^m, Markov and Bhattacharyya-Chernoff tails exactly
    enumerated for m = 1..3; D_B <= KL/2; the one-C bound of bounded-defect §7
    KL(q_{A^{B-2}C} || q_{A^{B-1}C}) <= 57 L v5/((B-1)^2 B^2) for L = 2, 3 and B <= 9.
[R] Lemma R: fixed-point rounding of the four log terms to 1/(8mL) gives
    |Lambda^ - Lambda| <= 1 and exact antisymmetry (random instances, Decimal reference).
[T] output rule of TOUR2_B (my own implementation from the text), randomized with real
    Lambda values and +-1 rounding (antisymmetric and not): E2 & E3 => truth output;
    E4 => output in the cheap phase; at most one candidate strongly beats all.
[K] constants: c_B; 1.5 eta + 0.5 <= 4.52 t on a fine real grid t in [3, 400];
    the delta budget; 8k <= 2^7; kappa; the guard constant 16 K_M/(3 c_B) at
    K_M = 1e9 (< 3e14 but NOT below the first-half term 2*9*1.4e13); the near-twin
    threshold B0 for the one-C pair.
Prints a line starting with OK: on success, exits 1 on failure.
"""
import sys
import math
import random
from fractions import Fraction
from decimal import Decimal, getcontext
from itertools import product

FAILS = []
NCHK = 0
INFO = []


def ok(cond, msg):
    global NCHK
    NCHK += 1
    if not cond:
        FAILS.append(msg)


SIG = "ACGT"


# ---------------------------------------------------------------- words
def rotations(w):
    return [w[i:] + w[:i] for i in range(len(w))]


def necklace(w):
    return min(rotations(w))


def sym_order(w):
    return sum(1 for r in rotations(w) if r == w)


def lwindows(w, L):
    d = w * (L // len(w) + 2)
    return [d[i:i + L] for i in range(len(w))]


def spec_key(w, L):
    cnt = {}
    for x in lwindows(w, L):
        cnt[x] = cnt.get(x, 0) + 1
    return tuple(sorted(cnt.items()))


# ---------------------------------------------------------------- BEST pieces
def debruijn(w, L):
    ws = lwindows(w, L)
    vs = sorted(set(x[:-1] for x in ws))
    pos = {v: i for i, v in enumerate(vs)}
    n = len(vs)
    adj = [[0] * n for _ in range(n)]
    outdeg = [0] * n
    for x in ws:
        a, b = pos[x[:-1]], pos[x[1:]]
        adj[a][b] += 1
        outdeg[a] += 1
    lap = [[(outdeg[i] if i == j else 0) - adj[i][j] for j in range(n)] for i in range(n)]
    # remove the LAST vertex this time (the note's verifier removes the first)
    minor = [row[:-1] for row in lap[:-1]]
    mults = [c for _, c in spec_key(w, L)]
    return minor, outdeg, mults


def bareiss(M):
    n = len(M)
    if n == 0:
        return 1
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((r for r in range(k + 1, n) if A[r][k] != 0), None)
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def det_modp(M, p):
    # elimination by columns from the right, pivot = last nonzero
    n = len(M)
    if n == 0:
        return 1 % p
    A = [[x % p for x in row] for row in M]
    d = 1
    for c in range(n - 1, -1, -1):
        r = next((r for r in range(c, -1, -1) if A[r][c]), None)
        if r is None:
            return 0
        if r != c:
            A[r], A[c] = A[c], A[r]
            d = -d
        piv = A[c][c]
        d = d * piv % p
        inv = pow(piv, -1, p)
        for rr in range(c):
            f = A[rr][c] * inv % p
            if f:
                A[rr] = [(x - f * y) % p for x, y in zip(A[rr], A[c])]
    return d % p


def primes_upto(X):
    ps = []
    for q in range(2, X + 1):
        if all(q % p for p in ps if p * p <= q):
            ps.append(q)
    return ps


def stop_rule(h):
    """note's rule: need = 2h + h ceil(log2 h) + 1; double X from 2 until
    sum_{p<=X} floor(log2 p) >= need."""
    clog = 0
    while (1 << clog) < h:
        clog += 1
    need = 2 * h + h * clog + 1
    X = 2
    while True:
        ps = primes_upto(X)
        if sum(int(math.floor(math.log2(p) + 1e-12)) for p in ps) >= need:
            return X, ps, need
        X *= 2


def factmod(a, p):
    r = 1
    for i in range(2, a + 1):
        r = r * i % p
    return r


_SR = {}


def crt_test(w, L):
    h = len(w)
    if h not in _SR:
        _SR[h] = stop_rule(h)
    _, ps, _ = _SR[h]
    minor, outdeg, mults = debruijn(w, L)
    for p in ps:
        lhs = det_modp(minor, p)
        for d in outdeg:
            lhs = lhs * factmod(d - 1, p) % p
        rhs = 1
        for m in mults:
            rhs = rhs * factmod(m, p) % p
        if lhs != rhs:
            return False
    return True


def section_M():
    ncase = 0
    nnon = 0
    for h in range(2, 9):
        words = ["".join(t) for t in product(SIG, repeat=h)]
        neck = sorted(set(necklace(w) for w in words))
        for L in range(2, h + 1):
            buckets = {}
            for c in neck:
                buckets.setdefault(spec_key(c, L), []).append(c)
            for c in neck:
                fib = buckets[spec_key(c, L)]
                minor, outdeg, mults = debruijn(c, L)
                ec = bareiss(minor)
                for d in outdeg:
                    ec *= math.factorial(d - 1)
                pm = 1
                for m in mults:
                    pm *= math.factorial(m)
                # BEST = sum over fibre of prod m_x!/sigma(w)
                s = sum(Fraction(pm, sym_order(f)) for f in fib)
                ok(Fraction(ec) == s, "M BEST sum %s L=%d" % (c, L))
                if sym_order(c) != 1:
                    continue
                ncase += 1
                single = len(fib) == 1
                if not single:
                    nnon += 1
                ok(0 <= ec - pm < 4 ** h * math.factorial(h), "M Delta range %s L=%d" % (c, L))
                ok((ec == pm) == single, "M criterion %s L=%d" % (c, L))
                ok(crt_test(c, L) == single, "M CRT %s L=%d" % (c, L))
    INFO.append("M: %d primitive (word,L) cases h<=8, %d non-singleton" % (ncase, nnon))
    # non-primitive: criterion without step (i) gives wrong answers somewhere
    bad = 0
    for w in ["AAAA", "ACAC", "AACAAC", "ACGACG"]:
        for L in range(2, len(w) + 1):
            minor, outdeg, mults = debruijn(w, L)
            ec = bareiss(minor)
            for d in outdeg:
                ec *= math.factorial(d - 1)
            pm = 1
            for m in mults:
                pm *= math.factorial(m)
            if ec != pm:
                bad += 1
    ok(bad > 0, "M non-primitive words need step (i)")


# ---------------------------------------------------------------- primes
def sieve(N):
    s = bytearray([1]) * (N + 1)
    s[0] = s[1] = 0
    for i in range(2, int(N ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, N + 1, i)))
    return [i for i in range(N + 1) if s[i]]


def section_P():
    N = 2_000_000
    PS = sieve(N)
    # Rosser-Schoenfeld (3.16): theta(x) > x(1 - 1/ln x), x >= 41. theta is a step
    # function; RHS increasing; worst point just below the next prime.
    th = 0.0
    for i, p in enumerate(PS[:-1]):
        th += math.log(p)
        nxt = PS[i + 1]
        if nxt > 41:
            x = max(41.0, nxt - 1e-9)
            ok(th > x * (1 - 1 / math.log(x)) - 1e-6, "P theta at %d" % p)
        # (3.6): pi(x) < 1.25506 x/ln x, worst at x = p (for p >= 3)
        if p >= 3:
            ok(i + 1 < 1.25506 * p / math.log(p), "P pi at %d" % p)
    # sum floor(log2 p) >= theta/ln2 - pi
    s = 0
    th = 0.0
    for i, p in enumerate(PS[:200000]):
        s += p.bit_length() - 1
        th += math.log(p)
        if i % 997 == 0:
            ok(s >= th / math.log(2) - (i + 1) - 1e-6, "P floor-sum at %d" % p)
    # stopping rule: X bound and prime count, every h in 2..20000
    import bisect
    pref = [0]
    for p in PS:
        pref.append(pref[-1] + p.bit_length() - 1)
    worstX = 0.0
    for h in range(2, 20001):
        clog = (h - 1).bit_length()
        need = 2 * h + h * clog + 1
        X = 2
        while pref[bisect.bisect_right(PS, X)] < need:
            X *= 2
        worstX = max(worstX, X / (h * math.log2(h) + 2 * h))
        ok(X <= 8 * (h * math.log2(h) + 2 * h) + 64, "P X bound h=%d" % h)
        ok(bisect.bisect_right(PS, X) <= 3 * h + 20, "P count h=%d" % h)
    INFO.append("P: max X/(h log2 h + 2h) = %.2f for h<=20000" % worstX)
    # exact product of primes <= X exceeds 4^h h!, h <= 1200
    for h in range(2, 1201):
        clog = (h - 1).bit_length()
        need = 2 * h + h * clog + 1
        X = 2
        while pref[bisect.bisect_right(PS, X)] < need:
            X *= 2
        prod = 1
        for p in PS[:bisect.bisect_right(PS, X)]:
            prod *= p
        ok(prod > 4 ** h * math.factorial(h), "P product h=%d" % h)
        ok((h - 1).bit_length() == math.ceil(math.log2(h) - 1e-12), "P ceil log2 h=%d" % h)


# ---------------------------------------------------------------- likelihoods
def read_law(w, L):
    """exact Fraction read law of circular word w at L under the 1/20 channel."""
    wins = lwindows(w, L)
    law = {}
    for y in product(SIG, repeat=L):
        tot = Fraction(0)
        for x in wins:
            mm = sum(1 for a, b in zip(x, y) if a != b)
            tot += Fraction(57) ** (L - mm) / Fraction(60) ** L
        law["".join(y)] = tot / len(w)
    return law


def section_L():
    L = 3
    words = ["ACG", "AGT", "ACGT", "AGGT", "ACTG", "AACGT", "AGTTC", "GGTAC", "AGCT", "ACGTT"]
    for w in words:
        ok(sym_order(w) == 1, "L primitive %s" % w)
    laws = {w: read_law(w, L) for w in words}
    for w in words:
        ok(sum(laws[w].values()) == 1, "L law sums to 1 %s" % w)
    pairs = [(a, b) for a in words for b in words if a != b]
    random.seed(506)
    pairs = random.sample(pairs, 30)
    for S, g in pairs:
        qS, qg = laws[S], laws[g]
        ys = sorted(qS)
        ok(sum(qS[y] * qg[y] / qS[y] for y in ys) == 1, "L E e^Lambda(g,S) = 1")
        bc = sum(math.sqrt(qS[y] * qg[y]) for y in ys)
        kl = sum(float(qS[y]) * math.log(qS[y] / qg[y]) for y in ys)
        DB = -math.log(bc)
        ok(DB <= kl / 2 + 1e-15, "L D_B <= KL/2 %s %s" % (S, g))
        lr = [math.log(qS[y] / qg[y]) for y in ys]   # Lambda(S,g) per read
        pr = [float(qS[y]) for y in ys]
        dist = {0: (0.0, 1.0)}
        for m in (1, 2, 3):
            nd = {}
            for key, (v, pv) in dist.items():
                for l, py in zip(lr, pr):
                    nv = v + l
                    k2 = round(nv * 1e9)
                    if k2 in nd:
                        nd[k2] = (nd[k2][0], nd[k2][1] + pv * py)
                    else:
                        nd[k2] = (nv, pv * py)
            dist = nd
            mom = sum(p * math.exp(-v / 2) for v, p in dist.values())
            ok(abs(mom - bc ** m) <= 1e-12, "L E e^{-Lambda/2} = BC^m")
            for a in (0.25, 0.75, 1.5, 2.5, 4.0):
                markov = sum(p for v, p in dist.values() if -v >= a - 1e-9)
                ok(markov <= math.exp(-a) + 1e-12, "L Markov %s %s m=%d a=%g" % (S, g, m, a))
                cher = sum(p for v, p in dist.values() if v <= a + 1e-9)
                ok(cher <= math.exp(a / 2) * bc ** m + 1e-12, "L Chernoff %s %s m=%d a=%g" % (S, g, m, a))
    # one-C pair of bounded-defect §7
    v5 = Fraction(45472, 855)
    ratios = []
    for L in (2, 3):
        for B in range(L + 2, 10):
            g = "A" * (B - 2) + "C"
            gp = "A" * (B - 1) + "C"
            q1, q2 = read_law(g, L), read_law(gp, L)
            kl = sum(float(q1[y]) * math.log(q1[y] / q2[y]) for y in q1)
            bc = sum(math.sqrt(q1[y] * q2[y]) for y in q1)
            DB = -math.log(bc)
            bound = float(57 * L * v5 / ((B - 1) ** 2 * B ** 2))
            ok(kl <= bound, "L one-C KL bound L=%d B=%d" % (L, B))
            ok(DB <= kl / 2 + 1e-15, "L one-C D_B <= KL/2")
            ratios.append(DB * B ** 4 / L)
    INFO.append("L: one-C pair D_B*B^4/L in [%.3f, %.3f] for L=2,3, B<=9" % (min(ratios), max(ratios)))


# ---------------------------------------------------------------- Lemma R
def section_R():
    getcontext().prec = 60
    random.seed(7)
    ln57 = Decimal(57).ln()
    ln60 = Decimal(60).ln()
    for trial in range(40):
        L = random.choice((3, 4, 5))
        hs = [random.randint(L, L + 4) for _ in range(2)]
        g, gp = ["".join(random.choice(SIG) for _ in range(h)) for h in hs]
        m = random.choice((5, 30, 200))
        S = "".join(random.choice(SIG) for _ in range(random.randint(L, L + 4)))
        reads = []
        for _ in range(m):
            st = random.randrange(len(S))
            x = (S * 3)[st:st + L]
            y = "".join(c if random.random() < 0.95 else random.choice([d for d in SIG if d != c]) for c in x)
            reads.append(y)
        grid = Fraction(1, 8 * m * L)

        def rnd(dec):
            # round a Decimal to the grid (nearest multiple), exact Fraction result
            f = Fraction(dec)
            return Fraction(round(f / grid)) * grid

        r57, r60 = rnd(ln57), rnd(ln60)

        def lnq_hat(w, y):
            mms = [sum(1 for a, b in zip(x, y) if a != b) for x in lwindows(w, L)]
            M = min(mms)
            sig = sum(Decimal(57) ** (M - mm) for mm in mms)
            return -rnd(Decimal(len(w)).ln()) - L * r60 + (L - M) * r57 + rnd(sig.ln())

        def lnq(w, y):
            tot = sum(Decimal(57) ** (L - sum(1 for a, b in zip(x, y) if a != b)) for x in lwindows(w, L))
            return (tot / Decimal(60) ** L / len(w)).ln()

        lam = sum(lnq(g, y) - lnq(gp, y) for y in reads)
        lh = sum(lnq_hat(g, y) - lnq_hat(gp, y) for y in reads)
        lh_rev = sum(lnq_hat(gp, y) - lnq_hat(g, y) for y in reads)
        ok(abs(Fraction(lam) - lh) <= 1, "R |Lambda^ - Lambda| <= 1")
        ok(lh == -lh_rev, "R exact antisymmetry")


# ---------------------------------------------------------------- output rule
def tour2_rule(G, lam_hat, lam_full, eta):
    """my implementation of TOUR2_B steps 1-2 from the note's text.
    returns (output or None, phase)"""
    def strong(a, b):
        return lam_hat[(a, b)] >= eta
    for g in G:
        if all(strong(g, x) for x in G if x != g):
            return g, 1
    P = [g for g in G if not any(strong(x, g) for x in G if x != g)]
    win = [g for g in P if all(lam_full[(g, x)] > 0 for x in P if x != g)]
    return (win[0], 2) if len(win) == 1 else (None, 2)


def section_T():
    random.seed(1234)
    n_e23 = n_e4 = 0
    for trial in range(60000):
        k = random.randint(1, 6)
        G = list(range(k))
        S = random.randrange(k)
        eta = random.choice((1.01, 2.0, 5.2, 9.0))
        lam = {}
        lam_hat = {}
        lam_full = {}
        anti = random.random() < 0.5
        for i in G:
            for j in G:
                if i < j:
                    v = random.uniform(-3 * eta, 3 * eta)
                    lam[(i, j)], lam[(j, i)] = v, -v
                    f = random.uniform(-5, 5)
                    if random.random() < 0.05:
                        f = 0.0
                    lam_full[(i, j)], lam_full[(j, i)] = f, -f
                    if anti:
                        e = random.uniform(-1, 1)
                        lam_hat[(i, j)], lam_hat[(j, i)] = v + e, -v - e
                    else:
                        lam_hat[(i, j)] = v + random.uniform(-1, 1)
                        lam_hat[(j, i)] = -v + random.uniform(-1, 1)
        # at most one strongly beats all (needs eta > 1 when rounding is not antisymmetric)
        cnt = sum(1 for g in G if all(lam_hat[(g, x)] >= eta for x in G if x != g))
        ok(cnt <= 1, "T at most one strong winner")
        E2 = all(lam[(g, S)] < eta - 1 for g in G if g != S)
        E3 = all(lam_full[(S, g)] > 0 for g in G if g != S)
        E4 = all(lam[(S, g)] >= eta + 1 for g in G if g != S)
        out, phase = tour2_rule(G, lam_hat, lam_full, eta)
        if E2 and E3:
            n_e23 += 1
            ok(out == S, "T E2&E3 => truth")
        if E4:
            n_e4 += 1
            ok(out == S and phase == 1, "T E4 => truth in cheap phase")
    ok(n_e23 > 1000 and n_e4 > 1000, "T enough good-event cases")
    INFO.append("T: %d E2&E3 cases, %d E4 cases" % (n_e23, n_e4))


# ---------------------------------------------------------------- constants
def section_K():
    v5 = 45472 / 855
    cB = math.log(2) / (684 * v5)
    ok(1.9e-5 < cB < 1.91e-5, "K c_B")
    for k in range(1, 17):
        base = math.log(8 * math.e * k)
        t = 3.0
        while t <= 400:
            eta = base + t * math.log(2)
            ok(1.5 * eta + 0.5 <= 4.52 * t, "K 1.5eta+0.5 k=%d t=%g" % (k, t))
            t += 0.01
        ok(8 * k <= 2 ** 7, "K 8k <= 2^7")
        # delta budget (in units of delta): E 1/2 + E2 (k-1)e/(8ek) + E3 2(k-1)/(8k) (+ E4 (k-1)/(8ek)... E4 used only for speed)
        ok(Fraction(1, 2) + Fraction(k - 1, 8 * k) + Fraction(2 * (k - 1), 8 * k) <= 1, "K budget item1")
        ok(Fraction(1, 2) + Fraction(k - 1, 8 * k) * 2 <= 1, "K budget item2")
    for C in (2.52e14 + 1, 3e14):
        kappa = 18.08 / (C * cB)
        ok(kappa < 1.1e-8, "K kappa")
        ok(abs(C * cB * kappa / 4 - 4.52) < 1e-9, "K m'D = 4.52 t")
    # m' step: (C c_B/2) B^3 t / L >= 4 for B > L >= 2, t >= 3, given C c_B >= 16/3 (K_M >= 1)
    ok((16 / 3) / 2 * 27 * 3 / 2 >= 4, "K m' regime")
    guardC = 16 * 1e9 / (3 * cB)
    firsthalf = 2 * 9 * 1.4e13 + 1
    ok(guardC < 3e14, "K guard constant < 3e14 at K_M = 1e9")
    INFO.append("K: guard C at K_M=1e9 is %.4e vs first-half term %.4e (dominated: %s); "
                "dominated iff K_M <= %.3e" % (guardC, firsthalf, guardC <= firsthalf,
                                              firsthalf * 3 * cB / 16))
    # near-twin threshold for the one-C pair via the §7 upper bound
    kappa = 18.08 / (3e14 * cB)
    B = 10
    while 57 * v5 * B / (2 * (B - 1) ** 2) >= kappa:
        B *= 2
    lo, hi = B // 2, B
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if 57 * v5 * mid / (2 * (mid - 1) ** 2) < kappa:
            hi = mid
        else:
            lo = mid
    INFO.append("K: one-C pair shown a near-twin (C=3e14) once B >= %.3e" % hi)


def main():
    random.seed(0)
    section_K()
    section_T()
    section_R()
    section_L()
    section_P()
    section_M()
    for line in INFO:
        print("INFO", line)
    if FAILS:
        for f in FAILS[:40]:
            print("FAIL:", f)
        print("FAILED %d of %d checks" % (len(FAILS), NCHK))
        sys.exit(1)
    print("OK: %d independent audit checks passed" % NCHK)


if __name__ == "__main__":
    main()
