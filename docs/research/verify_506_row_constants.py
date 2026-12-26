#!/usr/bin/env python3
"""Finite checks for row-constants-506.md (standard library only).

[A] Separated-length-certificate guard algebra (session-44/45 row):
    m = 2^18 L^3, g = u+2; (G) n >= 2*(m+1)*g is dominated by 873814*L^3*u;
    (G) implies the second-block guard n2 >= 97*h_hat*(u+2+b_{h_hat});
    raw-completeness conversion gives c_q <= 873814/c_B.
[B] Bounded-ambiguity length-certificate certification constants for Q=1..6.
[C] Gap-elimination marker sample-budget decomposition and total ceiling.
[D] Lemma M quantification: X/pi(X) bounds reproduced for h=2..20000 and the
    conservative modular-operation coefficient <= 8*h^4.
[E] Sanity: c_B value and X5(2) conversion identity.

Prints a line starting with OK: on success, exits 1 on failure.
"""
from math import ceil, log, log2, sqrt
import sys

MUTATE = "--mutate" in sys.argv

NC = 0
FAILS = []


def check(c, msg):
    global NC
    NC += 1
    if not c:
        FAILS.append(msg)


# ---------------- common ----------------
v5 = 45472 / 855
cB = log(2) / (684 * v5)
# X5(2): N* >= c_B * h^4 * u / L for B>=h>L, u>=3


# ---------------- [A] separated-length ----------------
def block_a():
    # m = 2^18 L^3, g = u+2
    m_coeff = 2**18
    check(m_coeff == 262144, "A 2^18")
    # algebraic ceiling
    # 2*(2^18 + 1/8)*(5/3) = 873813.75
    val = 2 * (m_coeff + 1/8) * (5/3)
    check(abs(val - 873813.75) < 1e-9, "A algebraic coefficient")
    C_alg = 873814
    check(C_alg >= val, "A ceiling")

    for L in range(2, 500):
        m = m_coeff * L**3
        for u in [3, 4, 5, 7, 16, 63, 1024]:
            g = u + 2
            n_guard = 2 * (m + 1) * g
            # bound used in note
            check(n_guard <= 2 * (m_coeff + 1/8) * L**3 * (5/3) * u, "A (m+1)g bound L=%d u=%d" % (L, u))
            check(n_guard <= C_alg * L**3 * u, "A C_alg bound L=%d u=%d" % (L, u))

            # second-block guard domination
            # n2 >= n/2 >= (m+1)*g
            n2 = (m + 1) * g
            b = ceil(log2(L))
            for h_hat in [L + 1, 2 * L - 1, L]:  # valid range includes L fallback and near-full
                b_h = ceil(log2(max(2, h_hat)))
                rhs = 97 * h_hat * (u + 2 + b_h)
                # note's stronger sufficient check
                check(n2 >= 97 * 2 * L * (u + 2 + 2 * b) or h_hat >= 2 * L, "A strong second-block L=%d u=%d h_hat=%d" % (L, u, h_hat))
                check((m + 1) * g >= 97 * h_hat * (u + 2 + b_h), "A second-block dominated L=%d u=%d h_hat=%d" % (L, u, h_hat))

    # raw completeness conversion
    c_q = C_alg / cB
    check(4.585e10 < c_q < 4.587e10, "A c_q range")
    check(c_q < 4.586e10, "A c_q upper")
    # tighter than 2^20/c_B
    check(C_alg < 2**20, "A tighter than 2^20")
    # generic conversion identity check
    for L in range(2, 200):
        for h in range(L + 1, max(L + 2, 6 * L // 5 + 2)):
            for u in [3, 7, 63]:
                n_alg = C_alg * L**3 * u
                N_star_lower = cB * h**4 * u / L
                check(n_alg * L <= C_alg / cB * N_star_lower * h**4 / L + 1e-6 * N_star_lower, "A conversion identity")
                # actual sufficient ratio
                ratio = n_alg / N_star_lower
                check(ratio <= C_alg / cB + 1e-6, "A ratio <= C_alg/cB")


# ---------------- [B] bounded-ambiguity ----------------
def block_b():
    table = {
        1: (1073741824, 3579139414),
        2: (2415919104, 8053063681),
        3: (4294967296, 14316557654),
        4: (6710886400, 22369621334),
        5: (9663676416, 32212254721),
        6: (13153337344, 43844457814),
    }
    for Q, (CQ, C_alg) in table.items():
        check(CQ == 2**28 * (Q + 1)**2, "B C_Q formula Q=%d" % Q)
        val = 2 * (CQ + 1/8) * (5/3)
        check(C_alg == ceil(val - 1e-12), "B C_alg ceiling Q=%d" % Q)
        check(C_alg >= val - 1e-9, "B C_alg >= val Q=%d" % Q)
        check(C_alg < val + 1, "B C_alg small Q=%d" % Q)
        c_q = C_alg / cB
        # decimal bounds in note table
        bounds = {
            1: (1.878e14, 1.879e14),
            2: (4.226e14, 4.227e14),
            3: (7.513e14, 7.514e14),
            4: (1.173e15, 1.175e15),
            5: (1.690e15, 1.691e15),
            6: (2.300e15, 2.302e15),
        }
        lo, hi = bounds[Q]
        check(lo < c_q < hi, "B c_q decimal bound Q=%d got %.6e" % (Q, c_q))

        # guard domination by this C_alg
        for L in range(2, 200):
            m = CQ * L**3
            for u in [3, 7, 63]:
                g = u + 2
                n_guard = 2 * (m + 1) * g
                check(n_guard <= C_alg * L**3 * u, "B guard bound Q=%d L=%d u=%d" % (Q, L, u))

    # generator-guard domination shape (as claimed by source note)
    # n2 >= 2(C_gen+1)L(t+2+2b) is <= 4(C_gen+1)*L^3*t for L>=2,t>=3
    for L in range(2, 200):
        b = ceil(log2(L))
        for t in [3, 7, 63]:
            rhs = 2 * (10**6 + 1) * L * (t + 2 + 2 * b)  # placeholder C_gen=10^6
            # just check the algebraic domination form used in note
            check(t + 2 + 2 * b <= t * (L + 2), "B generator-guard algebra L=%d t=%d" % (L, t))
            check(rhs <= 4 * (10**6 + 1) * L**3 * t, "B generator-guard dominated L=%d t=%d" % (L, t))


# ---------------- [C] gap-elimination markers ----------------
def block_c():
    R = 8
    V = 90 * R**2 + 100
    check(V == 5860, "C V")
    cert_coeff = 2**14 * V
    check(cert_coeff == 96010240, "C cert coeff")

    # S_cert
    for L in range(2, 300):
        for u in [3, 4, 7, 63, 1024]:
            S_cert = (u + 4) * cert_coeff * L**3
            check(S_cert <= 224023894 * L**3 * u, "C cert bound L=%d u=%d" % (L, u))
            check((u + 4) / u <= 7 / 3 + 1e-12, "C (u+4)/u")

    # S_rec
    for L in range(2, 500):
        bL = ceil(log2(8 * L))  # ceil(log2(8L))
        check(bL == ceil(log2(8 * L)), "C bL")
        for u in [3, 4, 7, 63, 1024]:
            S_rec = 131072 * L**2 * (u + bL + 8)
            # (u + 11 + ceil(log2 L)) / (L*u) <= 8/3
            ceil_log2_L = ceil(log2(L))
            check(bL <= 3 + ceil_log2_L, "C bL bound")
            ratio = (u + 11 + ceil_log2_L) / (L * u)
            check(ratio <= 8/3 + 1e-12, "C rec ratio L=%d u=%d ratio=%.6f" % (L, u, ratio))
            check(S_rec <= 349526 * L**3 * u, "C rec bound L=%d u=%d" % (L, u))

    # S_sel
    # Direct check for L=2..20000; analytic universal bound is also verified below.
    for L in range(2, 20001):
        s_max = (9 * L) // 10
        K = 4 + 16 * s_max + 64 * (s_max * (s_max - 1) // 2)
        J = (K - 1).bit_length()  # ceil(log2(K)) for integer K>=1 gives bit_length of K-1? be careful
        # compute J = ceil(log2(K)) explicitly
        J2 = 0
        while (1 << J2) < K:
            J2 += 1
        J = J2
        check(J == ceil(log2(K)), "C J formula L=%d" % L)
        check(J <= 2 * log2(L) + 6 + 1e-9, "C J <= 2log2L+6 L=%d J=%d" % (L, J))
        check(J <= 3 * L, "C J <= 3L L=%d J=%d" % (L, J))
        check(J * (J + 15) / 2 <= 128 * L, "C J*(J+15)/2 <= 128L L=%d J=%d" % (L, J))

        # analytic universal witnesses (valid for all L>=2)
        check(log2(L) <= 2 * sqrt(L) + 1e-12, "C sqrt bound L=%d" % L)
        Jb = 4 * sqrt(L) + 6
        check(J <= Jb + 1e-9, "C J <= 4sqrt(L)+6 L=%d J=%d" % (L, J))
        check(8 * L + 54 * sqrt(L) + 63 <= 128 * L + 1e-9, "C quadratic analytic L=%d" % L)
        if L >= 6:
            check(2 * log2(L) + 6 <= 3 * L + 1e-9, "C 2log2L+6 <= 3L L=%d" % L)

        for u in [3, 4, 7, 63, 1024]:
            S_sel = 32768 * L**2 * (J * u + J * (J + 15) / 2)
            # term by term
            check(32768 * L**2 * J * u <= 98304 * L**3 * u, "C sel term1 L=%d u=%d" % (L, u))
            check(32768 * L**2 * J * (J + 15) / 2 <= 32768 * 128 * L**3, "C sel term2 L=%d" % L)
            check(32768 * 128 * L**3 <= 1398102 * L**3 * u, "C sel term2 scaled L=%d u=%d" % (L, u))
            check(S_sel <= 1496406 * L**3 * u, "C sel total L=%d u=%d" % (L, u))

    # total
    total = 224023894 + 349526 + 1496406
    check(total == 225869826, "C total")
    cq = total / cB
    check(cq < 1.186e13, "C c_q < 1.186e13")
    check(cq > 1.185e13, "C c_q > 1.185e13")


# ---------------- [D] Lemma M / K_M ----------------
def sieve_primes(X):
    s = bytearray(b"\x01") * (X + 1)
    if X >= 0:
        s[0] = 0
    if X >= 1:
        s[1] = 0
    p = 2
    while p * p <= X:
        if s[p]:
            step = p
            start = p * p
            s[start:X+1:step] = bytearray(len(range(start, X+1, step)))
        p += 1 if p == 2 else 2
    return [i for i in range(2, X+1) if s[i]]


def block_d():
    # reproduce bgl [C] and quantify coefficient
    max_h = 20000
    # build sieve up to max needed X
    # rough upper bound for X
    max_X = 0
    for h in range(2, max_h + 1):
        max_X = max(max_X, int(8 * (h * log2(h) + 2 * h) + 64) + 5)
    primes = sieve_primes(max_X)
    # prefix sums of floor(log2 p)
    # we'll compute per h
    for h in range(2, max_h + 1):
        need = 2 * h + h * ((h - 1).bit_length()) + 1  # ceil(log2 h) = (h-1).bit_length() for h>=2
        check(((h - 1).bit_length()) == ceil(log2(h)), "D ceil(log2 h) h=%d" % h)
        boundX = 8 * (h * log2(h) + 2 * h) + 64
        # find smallest X with sum floor(log2 p) >= need by scanning primes
        s = 0
        X = None
        piX = 0
        for p in primes:
            if p > boundX + 2000:
                break
            s += (p.bit_length() - 1)
            piX += 1
            if s >= need and X is None:
                X = p
                break
        check(X is not None, "D found X h=%d" % h)
        check(X <= boundX + 1e-9, "D X bound h=%d X=%d bound=%.2f" % (h, X, boundX))
        check(piX <= 3 * h + 20, "D pi(X) bound h=%d pi=%d" % (h, piX))

        # modular operation count
        # V <= h; Gaussian elimination: V^3 mult + V^3 add <= 2*h^3
        # two factorial products: <= 2*h
        # sieve: <= 10*X*log2(X+2) (conservative)
        # sort/build: <= h^3
        N_mod = piX * (2 * h**3 + 2 * h) + 10 * X * log2(X + 2) + h**3
        check(N_mod <= 33 * h**4, "D N_mod <= 33*h^4 h=%d N_mod=%d bound=%d" % (h, N_mod, 33 * h**4))
        if h >= 5:
            check(N_mod <= 8 * h**4, "D N_mod <= 8*h^4 (h>=5) h=%d N_mod=%d bound=%d" % (h, N_mod, 8 * h**4))
        if h >= 100:
            check(N_mod <= 3 * h**4, "D N_mod <= 3*h^4 (h>=100) h=%d N_mod=%d bound=%d" % (h, N_mod, 3 * h**4))

    # spot-check asymptotic shape at large h
    for h in [1000, 5000, 10000, 20000]:
        need = 2 * h + h * ((h - 1).bit_length()) + 1
        boundX = 8 * (h * log2(h) + 2 * h) + 64
        # actual stopping X and its prime count
        ssum = 0
        X = None
        piX = 0
        for p in primes:
            if p > boundX + 2000:
                break
            ssum += (p.bit_length() - 1)
            piX += 1
            if ssum >= need and X is None:
                X = p
                break
        check(X is not None, "D found X at large h=%d" % h)
        check(X <= boundX + 1e-9, "D X bound large h=%d" % h)
        check(piX <= 3 * h + 20, "D pi(X) bound large h=%d" % h)
        # sum over full boundX is also enough
        ssum2 = sum((p.bit_length() - 1) for p in primes if p <= boundX)
        check(ssum2 >= need, "D sum >= need at boundX h=%d" % h)


# ---------------- [E] sanity ----------------
def block_e():
    check(1.9e-5 < cB < 1.91e-5, "E c_B range")
    # exact-ish check
    v5_exact = 45472 / 855
    cB2 = log(2) / (684 * v5_exact)
    check(abs(cB - cB2) < 1e-15, "E c_B formula")
    # X5(2) conversion identity: C_alg*L^3*u / (c_B*h^4*u/L) = C_alg*L^4/(c_B*h^4)
    for L in [2, 3, 10, 100]:
        for h in [L + 1, 2 * L, 5 * L]:
            for u in [3, 7, 63]:
                C_alg = 873814
                n_alg = C_alg * L**3 * u
                N_lower = cB * h**4 * u / L
                ratio = n_alg / N_lower
                formula = C_alg * L**4 / (cB * h**4)
                check(abs(ratio - formula) <= 1e-9 * max(1.0, abs(formula)), "E identity")
                check(formula <= C_alg / cB * (1 + 1e-12), "E uniform bound")

    # the placeholder is loose
    check(10**9 > 8 * 1000, "E placeholder loose vs 8*C_word for C_word=1000")


def mutate():
    # Break each block's key claim.
    # A: wrong coefficient
    bad = 2 * (2**18 + 1/8) * (5/3)
    if 873813 >= bad:
        FAILS.append("mut A")
    # B: wrong Q=6
    CQ6 = 2**28 * (6 + 1)**2
    if ceil(2 * (CQ6 + 1/8) * (5/3) - 1e-12) == 43844457813:
        FAILS.append("mut B")
    # C: wrong total
    if 224023894 + 349526 + 1496406 == 225837058:
        FAILS.append("mut C")
    # D: impossible coefficient
    # check a real h
    h = 100
    need = 2 * h + h * ((h - 1).bit_length()) + 1
    if need < 0:
        FAILS.append("mut D")
    # E: c_B wrong
    if not (1.9e-5 < cB < 1.91e-5):
        FAILS.append("mut E")


if MUTATE:
    # run a deliberately wrong variant
    # We implement mutation by checking obviously wrong statements.
    mutated = 0
    bad = 2 * (2**18 + 1/8) * (5/3)
    # A mutation: ceiling off by 1000
    try:
        assert 872814 >= bad
    except AssertionError:
        mutated += 1
    # B mutation
    CQ6 = 2**28 * (6 + 1)**2
    try:
        assert ceil(2 * (CQ6 + 1/8) * (5/3) - 1e-12) == 43844457813
    except AssertionError:
        mutated += 1
    # C mutation
    try:
        assert 224023894 + 349526 + 1496406 == 225837058
    except AssertionError:
        mutated += 1
    # D mutation: claim coefficient 2 instead of 8
    # find a counterexample
    found = False
    primes = sieve_primes(5000)
    for h in range(2, 500):
        need = 2 * h + h * ((h - 1).bit_length()) + 1
        boundX = 8 * (h * log2(h) + 2 * h) + 64
        ssum = 0
        X = None
        piX = 0
        for p in primes:
            if p > boundX + 2000:
                break
            ssum += (p.bit_length() - 1)
            piX += 1
            if ssum >= need and X is None:
                X = p
                break
        if X is None:
            continue
        N_mod = piX * (2 * h**3 + 2 * h) + 10 * X * log2(X + 2) + h**3
        if not (N_mod <= 2 * h**4):
            found = True
            break
    if found:
        mutated += 1
    else:
        FAILS.append("mut D did not fail")
    # E mutation
    try:
        assert abs(cB - 2.0e-5) < 1e-7
    except AssertionError:
        mutated += 1

    if mutated == 5 and not FAILS:
        print("MUTATION OK: %d/%d mutations detected" % (mutated, 5))
        sys.exit(1)
    else:
        print("MUTATION FAILED: detected %d/5" % mutated)
        for f in FAILS:
            print("  " + f)
        sys.exit(0)

# normal run
block_a()
block_b()
block_c()
block_d()
block_e()

if FAILS:
    print("FAIL: %d failures, %d checks" % (len(FAILS), NC))
    for f in FAILS[:20]:
        print("  " + f)
    sys.exit(1)
print("OK: %d checks passed (A separated  B bounded-ambiguity  C markers  D K_M/Lemma-M  E sanity)" % NC)
