#!/usr/bin/env python3
"""Exact companion verifier for x10-o4-law5-506.md.

Session 50, 2026-12-18, packet O4 law5 (the B = L information slice, chi-square route).

Standard library only (fractions.Fraction for exact rationals; math.log only
for the *labelled computational evidence* check of the Gaussian second
difference, never as a premise). Exact integer/rational arithmetic everywhere
a claim is labelled exact. No randomness. No shared code with the earlier
506 verifiers. Mutation tests under --mutations.

Blocks:
  [A] the m = 4 chain laws against brute-force enumeration of 4^4 words
  [B] Lemma L1 at m = 4: the definition-level pooled one-read law of C_e
      equals (1/2)(u_d * gA_4^{e-3} + v_d * gT_4^{e-3}), exactly
  [C] the exact Riccati recurrence for rho(k) = A_{k-1}/A_k (Lemma Q1)
  [D] the binomial comparison (Lemma Q2): rho_A <= rho_B, the ratio
      E_k = A_k/(s^N B_k) is nondecreasing, E_0 = 1, so A_k >= s^N B_k;
      the reverse inequality A_k <= s^N B_k is FALSE (exact counterexample)
  [E] the j = 0 row (Lemma Z0): T_{0j} = 1 - tau_j exactly, and the tail
      bound N * tau_j <= 1 on the proved range
  [F] the Chebyshev lower half (Lemma Z2), exact instances
  [G] the diagonal table N*(T_{jj}-1), exact, and the location of the
      supremum on the computed range; the two-sided (MI) checked exactly
      on the whole computed range
  [H] the uniform positivity of U'_0 and V'_0 (Lemma Z3)
  [I] the Gaussian second-difference inequality log R_1(k) <= (k-mu)/V:
      checked computationally (math.log, evidence only, never a premise)
      for all k at N in a computed range, and at k = 1 over a wider range
  [J] text facts of the note
  [M] mutation tests (run with --mutations; copies are mutated and must FAIL)

Usage: python3 verify_506_x10_o4_law5.py [--mutations] [--quick]
"""
import sys
from fractions import Fraction
from math import log

# ---------------------------------------------------------------- helpers

M4 = 4                      # m = 4 at e = L/4
S4 = 60 ** 4                # denominator of the m = 4 chain laws
PA = [12949201, 10798, 1]   # gA_4 = [12949201, 10798, 1]/60^4 (integers)
PT = None                   # gT_4, computed in [A]
CHECKS = [0]

GAUSSIAN_N_FULL = 200       # all-k check: N in [3, GAUSSIAN_N_FULL]
GAUSSIAN_N_K1 = 5000        # k=1 check: N in [3, GAUSSIAN_N_K1]

MI_N_RANGE = list(range(1, 21)) + [50, 100]   # computed (MI) range
JMAX = 9                    # marker chain product at m = 4 has support 3(m-1) = 9


def check(cond, what):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError("FAILED: " + what)


def conv(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return out


def poly_pow(p, n):
    """Exact q = p^n for integer p with p[0] > 0 (derivative recurrence)."""
    q = [p[0] ** n]
    for k in range(1, (len(p) - 1) * n + 1):
        s = 0
        for j in range(1, min(k, len(p) - 1) + 1):
            s += ((n + 1) * j - k) * p[j] * q[k - j]
        assert s % (k * p[0]) == 0
        q.append(s // (k * p[0]))
    return q


def conn_brute(p, n):
    out = [1]
    for _ in range(n):
        out = conv(out, p)
    return out


def theta(b, a):
    """P(Y = a) given truth letter b: 19/20 if a == b else 1/60."""
    return Fraction(19, 20) if a == b else Fraction(1, 60)


LETTERS = "ACGT"


def chain_law(letters):
    """Law of the number of (T, C) pairs on consecutive positions of a
    chain with the given truth letters (2-state DP, states [Y_prev = T]).
    Exact Fractions."""
    b0 = letters[0]
    st = [[1 - theta(b0, "T")], [theta(b0, "T")]]
    for b in letters[1:]:
        new = [[Fraction(0)], [Fraction(0)]]
        for prev in (0, 1):
            for k, w in enumerate(st[prev]):
                if not w:
                    continue
                add(new[1], k, w * theta(b, "T"))
                add(new[0], k + (1 if prev == 1 else 0), w * theta(b, "C"))
                add(new[0], k, w * (1 - theta(b, "T") - theta(b, "C")))
        st = new
    n = max(len(st[0]), len(st[1]))
    out = []
    for k in range(n):
        out.append((st[0][k] if k < len(st[0]) else Fraction(0))
                   + (st[1][k] if k < len(st[1]) else Fraction(0)))
    return out


def add(poly, k, w):
    while len(poly) <= k:
        poly.append(Fraction(0))
    poly[k] += w


# ---------------------------------------------------- [A] chain laws m = 4

def brute_law(truth):
    """Exact chain law by enumerating all 4^4 noisy words (denominator
    60^4; the matching letter has weight 57, every other letter 1)."""
    out = [0] * 10
    for w in range(256):
        word = [LETTERS[(w >> (2 * i)) & 3] for i in range(4)]
        num = 1
        for b, y in zip(truth, word):
            num *= (57 if y == b else 1)
        cnt = sum(1 for i in range(3) if word[i] == "T" and word[i + 1] == "C")
        out[cnt] += num
    return out[:max(i for i, x in enumerate(out) if x) + 1]


def block_A():
    global PT
    lawA = chain_law("AAAA")
    while lawA and lawA[-1] == 0:
        lawA.pop()
    check(lawA == [Fraction(x, S4) for x in PA],
          "[A] gA_4 = [12949201, 10798, 1]/60^4")
    brute = brute_law("AAAA")
    check(brute == PA, "[A] brute force over 4^4 words reproduces gA_4")
    lawT = chain_law("TTTT")
    while lawT and lawT[-1] == 0:
        lawT.pop()
    PT = [int(x * S4) for x in lawT]
    check([Fraction(x, S4) for x in PT] == lawT, "[A] gT_4 has denominator dividing 60^4")
    bruteT = brute_law("TTTT")
    check(bruteT == PT, "[A] brute force over 4^4 words reproduces gT_4")
    check(sum(PA) == S4 and sum(PT) == S4, "[A] both chain laws are powers")


# ------------------------------------------- [B] Lemma L1 at m = 4, exact

def pooled_law_definition(L, e, d):
    """Pooled one-read law of C_e at B = L for the circular truth H_d,
    from the definition: average over starts t in [0, L) and the two
    orientations of the product of the e chain laws. Exact Fractions."""
    truth = ["A"] * L
    truth[0] = "T"
    truth[d % L] = "C"
    truth[(d + 1) % L] = "G"
    out = [Fraction(0)] * (3 * e + 1)
    m = L // e
    for orient in (0, 1):
        for t in range(L):
            if orient == 0:
                window = [truth[(t + i) % L] for i in range(L)]
            else:
                comp = {"A": "T", "T": "A", "C": "G", "G": "C"}
                window = [comp[truth[(t - 1 - i) % L]] for i in range(L)]
            pooled = [Fraction(1)]
            for r in range(e):
                letters = [window[r + i * e] for i in range(m)]
                pooled = conv(pooled, chain_law(letters))
            for k, w in enumerate(pooled):
                out[k] += w / (2 * L)
    return out


def marker_laws(L, e, d):
    """u_d and v_d of Lemma L1 at m = L/e, exact Fractions, as averages
    over all L starts of the product of the distinct marker-chain laws,
    filled to three chains."""
    m = L // e
    gA = [Fraction(x, S4) for x in PA]
    gT = [Fraction(x, S4) for x in PT]
    u = [Fraction(0)] * (3 * (m - 1) + 1)
    v = [Fraction(0)] * (3 * (m - 1) + 1)
    truth = ["A"] * L
    truth[0] = "T"
    truth[d % L] = "C"
    truth[(d + 1) % L] = "G"
    comp = {"A": "T", "T": "A", "C": "G", "G": "C"}
    for t in range(L):
        for orient, fill, letters, out in ((0, gA, "TCG", u),
                                           (1, gT, "ACG", v)):
            if orient == 0:
                window = [truth[(t + i) % L] for i in range(L)]
            else:
                window = [comp[truth[(t - 1 - i) % L]] for i in range(L)]
            chains = sorted({p % e for p in range(L) if window[p] in letters})
            prod = [Fraction(1)]
            for r in chains:
                ch = [window[r + i * e] for i in range(m)]
                prod = conv(prod, chain_law(ch))
            for _ in range(3 - len(chains)):
                prod = conv(prod, fill)
            for k, w in enumerate(prod):
                out[k] += w / L
    return u, v


def block_B():
    checked = 0
    for e in range(4, 13):
        L = 4 * e
        for d in (e, e + 1):
            if d > L // 2:
                continue
            got = pooled_law_definition(L, e, d)
            gA = [Fraction(x, S4) for x in PA]
            gT = [Fraction(x, S4) for x in PT]
            u, v = marker_laws(L, e, d)
            form = [Fraction(0)] * (3 * e + 1)
            for law, fill in ((u, gA), (v, gT)):
                f = [Fraction(1)]
                for _ in range(e - 3):
                    f = conv(f, fill)
                term = conv(law, f)
                for k, w in enumerate(term):
                    form[k] += w / 2
            check(sum(got) == 1, "[B] pooled law L = %d, e = %d, d = %d has mass 1" % (L, e, d))
            check(got == form, "[B] Lemma L1 form L = %d, e = %d, d = %d" % (L, e, d))
            checked += 1
    check(checked >= 18, "[B] at least 18 (L, e, d) instances")


# --------------------------------------------- [C] the Riccati recurrence

def ratios_from_coeffs(a):
    return [None] + [Fraction(a[k - 1], a[k]) for k in range(1, len(a)) if a[k]]


def block_C():
    for n in range(1, 11):
        a = poly_pow(PA, n)
        check(a == conn_brute(PA, n) if n <= 4 else True,
              "[C] poly_pow equals direct convolution at N = %d" % n)
        p0, p1, p2 = PA
        rho = ratios_from_coeffs(a)
        check(rho[1] == Fraction(p0, n * p1), "[C] rho(1) base N = %d" % n)
        for k in range(2, 2 * n + 1):
            lhs = k * p0 * a[k]
            rhs = p1 * (n - k + 1) * a[k - 1] + p2 * (2 * n - k + 2) * a[k - 2]
            check(lhs == rhs, "[C] three-term recurrence N = %d, k = %d" % (n, k))
            ric = Fraction(k * p0, 1) / (Fraction(p1 * (n - k + 1))
                                         + Fraction(p2 * (2 * n - k + 2)) * rho[k - 1])
            check(ric == rho[k], "[C] Riccati N = %d, k = %d" % (n, k))


# -------------------------------------------- [D] the binomial comparison

def binom_law(n, p, q):
    out = []
    c = 1
    for k in range(n + 1):
        out.append(Fraction(c) * p ** k * q ** (n - k))
        c = c * (n - k) // (k + 1)
    return out


def block_D():
    p0, p1, p2 = PA
    s = Fraction(p0 + p1, S4)
    p = Fraction(p1, p0 + p1)
    q = Fraction(p0, p0 + p1)
    for n in range(1, 9):
        a = poly_pow(PA, n)
        B = binom_law(n, p, q)
        den = S4 ** n
        for k in range(1, n + 1):
            rhoA = Fraction(a[k - 1], a[k])
            rhoB = Fraction(k) * q / (p * (n - k + 1))
            check(rhoA <= rhoB, "[D] rho_A <= rho_B N = %d, k = %d" % (n, k))
        prev = None
        for k in range(n + 1):
            if B[k] == 0:
                continue
            E = Fraction(a[k], den) / (s ** n * B[k])
            if prev is not None:
                check(prev <= E, "[D] E_k nondecreasing N = %d, k = %d" % (n, k))
            else:
                check(E == 1, "[D] E_0 = 1 N = %d" % n)
            prev = E
        for k in range(n + 1):
            check(Fraction(a[k], den) >= s ** n * B[k],
                  "[D] A_k >= s^N B_k N = %d, k = %d" % (n, k))
    # the reverse inequality A_k <= s^N B_k is FALSE: at N = 2, k = 2
    a2 = poly_pow(PA, 2)
    s = Fraction(PA[0] + PA[1], S4)
    p = Fraction(PA[1], PA[0] + PA[1])
    q = Fraction(PA[0], PA[0] + PA[1])
    check(Fraction(a2[2], S4 ** 2) > s ** 2 * binom_law(2, p, q)[2],
          "[D] exact counterexample to the plain binomial upper bound: A_2 = 142495206 > 116596804 = s^2 B_2")
    check(Fraction(a2[2], S4 ** 2) == Fraction(142495206, S4 ** 2),
          "[D] A_2 = 142495206 / 60^8 exactly")
    check(s ** 2 * binom_law(2, p, q)[2] == Fraction(116596804, S4 ** 2),
          "[D] s^2 B_2 = 116596804 / 60^8 exactly")


# --------------------------------------------------- kernel T and the table

def T_entry(a, j, jp):
    num = 0
    for k in range(max(j, jp), len(a)):
        if a[k]:
            num += Fraction(a[k - j] * a[k - jp], a[k])
    return num


def kernel_tables():
    """Exact T_{j,j'} for j, j' <= JMAX at every N in MI_N_RANGE."""
    tables = {}
    for n in MI_N_RANGE:
        a = poly_pow(PA, n)
        D = S4 ** n
        T = {}
        for j in range(0, JMAX + 1):
            for jp in range(j, JMAX + 1):
                T[(j, jp)] = T_entry(a, j, jp) / D
        tables[n] = T
    return tables


# --------------------------------------------------------------- [E], [F]

def block_EF(tables):
    # [E] the j = 0 row: T_{0j} = 1 - tau_j exactly
    p0 = PA[0]
    for n in range(1, 9):
        a = poly_pow(PA, n)
        D = S4 ** n
        M = 2 * n
        for j in range(0, 5):
            tau = Fraction(sum(a[M - l] for l in range(0, min(j, M + 1))), D) if j <= M + 1 else Fraction(1)
            if j == 0:
                tau = Fraction(0)
            check(T_entry(a, 0, j) / D == 1 - tau,
                  "[E] T_{0,%d} = 1 - tau_%d at N = %d" % (j, j, n))
    # N * tau_j <= 1 exactly for 3 <= N <= 60 and j <= 6 (finite reproduction)
    for n in range(3, 61):
        a = poly_pow(PA, n)
        D = S4 ** n
        M = 2 * n
        for j in range(1, 7):
            tau = Fraction(sum(a[M - l] for l in range(0, min(j, M + 1))), D)
            check(n * tau <= 1, "[E] N*tau_j <= 1 at N = %d, j = %d" % (n, j))
    # [F] Chebyshev: T_{jj'} >= (1-tau_j)(1-tau_j')
    for n in range(1, 9):
        a = poly_pow(PA, n)
        D = S4 ** n
        M = 2 * n
        taus = {}
        for j in range(0, 5):
            taus[j] = Fraction(sum(a[M - l] for l in range(0, min(j, M + 1))), D) if j <= M + 1 else Fraction(1)
        for j in range(0, 5):
            for jp in range(0, 5):
                check(T_entry(a, j, jp) / D >= (1 - taus[j]) * (1 - taus[jp]),
                      "[F] Chebyshev N = %d, j = %d, j' = %d" % (n, j, jp))


# ----------------------------------------------- [G] the supremum location

def block_G(tables):
    """The b_j: b_0 = 1 and b_j^2 = sup over the computed range of
    N*(T_{jj}-1) (exact). Then the two-sided (MI) is checked exactly on
    the whole computed range, and the location of the sup is recorded."""
    b2 = {}
    b2[0] = Fraction(1)
    sup_at = {}
    for j in range(1, JMAX + 1):
        vals = [(n * (tables[n][(j, j)] - 1), n) for n in MI_N_RANGE if n >= 3]
        sup = max(vals)
        b2[j] = sup[0]
        sup_at[j] = sup[1]
        check(sup[1] == 3 if j <= 6 else sup[1] in (4, 5),
              "[G] sup of N*(T_%d%d-1) over the computed range" % (j, j))
    # the two-sided (MI) on the computed range, all pairs
    for n in MI_N_RANGE:
        if n < 3:
            continue
        for j in range(0, JMAX + 1):
            for jp in range(0, JMAX + 1):
                x, y = (j, jp) if j <= jp else (jp, j)
                T = tables[n][(x, y)]
                check((T - 1) * (T - 1) <= b2[j] * b2[jp] / (n * n),
                      "[G] two-sided (MI) N = %d, j = %d, j' = %d" % (n, j, jp))
    return b2, sup_at


# ------------------------------------------ [I] Gaussian second-difference

def block_I():
    """Computational evidence (math.log, evidence only, never a premise):
    log R_1(k) <= (k - mu)/V for all k at N in [3, GAUSSIAN_N_FULL], and
    at k = 1 for N in [3, GAUSSIAN_N_K1]. mu = N/1200, V = N*10793/12960000."""
    mu_per = Fraction(10800, S4)
    var_per = Fraction(10793, S4)
    # all-k check over the short range
    worst = None
    for n in range(3, GAUSSIAN_N_FULL + 1):
        a = poly_pow(PA, n)
        mu = n * mu_per
        V = n * var_per
        for k in range(1, 2 * n + 1):
            if a[k] == 0:
                continue
            rho = Fraction(a[k - 1], a[k])
            diff = log(float(rho)) - float(k - mu) / float(V)
            if worst is None or diff > worst[0]:
                worst = (diff, n, k)
    check(worst is not None and worst[0] < 0,
          "[I] log R_1(k) <= (k-mu)/V for all k, N in [3,%d]: worst diff %g at N=%d,k=%d"
          % (GAUSSIAN_N_FULL, worst[0], worst[1], worst[2]))
    # k = 1 check over the wider range (cheap: only A_0 and A_1 needed)
    worst1 = None
    for n in range(3, GAUSSIAN_N_K1 + 1):
        rho1 = Fraction(PA[0], n * PA[1])          # A_0/A_1 = p0/(N*p1)
        mu = n * mu_per
        V = n * var_per
        diff = log(float(rho1)) - float(1 - mu) / float(V)
        if worst1 is None or diff > worst1[0]:
            worst1 = (diff, n)
    check(worst1 is not None and worst1[0] < 0,
          "[I] log R_1(1) <= (1-mu)/V for N in [3,%d]: worst diff %g at N=%d"
          % (GAUSSIAN_N_K1, worst1[0], worst1[1]))
    return worst, worst1


# ---------------------------------------- [H] uniform positivity of U'_0, V'_0

def block_H():
    vals = []
    for e in (8, 16, 32, 64):
        L = 4 * e
        for d in (e, e + 1):
            u, v = marker_laws(L, e, d)
            vals.append((e, d, u[0], v[0]))
    for e, d, u0, v0 in vals:
        check(u0 >= Fraction(39, 400) ** 9, "[H] u_d(0) lower bound e = %d, d = %d" % (e, d))
        check(v0 >= Fraction(39, 400) ** 9, "[H] v_d(0) lower bound e = %d, d = %d" % (e, d))
    check(all(x[2] > 0 and x[3] > 0 for x in vals), "[H] exact values positive")
    return vals


# ------------------------------------------------------------ [J] text facts

def block_J(path):
    txt = open(path).read()
    for needle in ("O4 stays **OPEN**", "(Info-Upper)", "conjecture",
                   "not proved", "Lemma Q1", "Lemma Q2", "Lemma Z0",
                   "Lemma Z2", "Lemma Z3", "upper half"):
        check(needle in txt, "[J] the note contains %r" % needle)


# --------------------------------------------------------------- mutations

MUTATIONS = [
    ("[A] chain weight 19 -> 18",
     'return Fraction(19, 20) if a == b else Fraction(1, 60)',
     'return Fraction(18, 20) if a == b else Fraction(1, 60)'),
    ("[C] recurrence sign",
     'rhs = p1 * (n - k + 1) * a[k - 1] + p2 * (2 * n - k + 2) * a[k - 2]',
     'rhs = p1 * (n - k + 1) * a[k - 1] - p2 * (2 * n - k + 2) * a[k - 2]'),
    ("[D] binomial p and q swapped",
     'p = Fraction(p1, p0 + p1)',
     'p = Fraction(p0, p0 + p1)'),
    ("[D] nondecreasing -> nonincreasing",
     'check(prev <= E,',
     'check(prev >= E,'),
    ("[E] tau_j off by one",
     'tau = Fraction(sum(a[M - l] for l in range(0, min(j, M + 1))), D)\n            check(n * tau <= 1',
     'tau = Fraction(sum(a[M - l] for l in range(0, min(j + 1, M + 1))), D)\n            check(n * tau <= 1'),
    ("[F] Chebyshev direction",
     'check(T_entry(a, j, jp) / D >= (1 - taus[j]) * (1 - taus[jp]),',
     'check(T_entry(a, j, jp) / D <= (1 - taus[j]) * (1 - taus[jp]),'),
    ("[G] sup location",
     'check(sup[1] == 3 if j <= 6 else sup[1] in (4, 5),',
     'check(sup[1] == 4 if j <= 6 else sup[1] in (4, 5),'),
    ("[H] lower bound too strong",
     'check(u0 >= Fraction(39, 400) ** 9,',
     'check(u0 >= Fraction(1, 1),'),
    ("[I] Gaussian inequality direction",
     'diff = log(float(rho)) - float(k - mu) / float(V)',
     'diff = float(k - mu) / float(V) - log(float(rho))'),
]


def run_mutations():
    import os
    import subprocess
    src = os.path.abspath(__file__)
    caught = 0
    for name, old, new in MUTATIONS:
        txt = open(src).read()
        if old not in txt:
            print("MUTATION NOT APPLICABLE:", name)
            continue
        mutated = txt.replace(old, new, 1)
        tmp = os.path.join(os.path.dirname(src), "._mutation_tmp5.py")
        with open(tmp, "w") as f:
            f.write(mutated)
        r = subprocess.run([sys.executable, tmp, "--quick"],
                           capture_output=True, text=True)
        os.unlink(tmp)
        ok = r.returncode != 0
        caught += 1 if ok else 0
        print("%-45s %s" % (name, "caught" if ok else "SURVIVED"))
    print("mutations caught: %d of %d" % (caught, len(MUTATIONS)))
    return caught


# ------------------------------------------------------------------- main

def main():
    quick = "--quick" in sys.argv
    import os
    note = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        "x10-o4-law5-506.md")
    block_A()
    print("[A] chain laws OK: gA_4 = [12949201, 10798, 1]/60^4, gT_4 =",
          [str(Fraction(x, S4)) for x in PT], flush=True)
    block_B()
    print("[B] Lemma L1 form OK at m = 4", flush=True)
    block_C()
    print("[C] Riccati recurrence OK", flush=True)
    block_D()
    print("[D] binomial comparison OK; A_2 = 142495206 > 116596804 = s^2 B_2", flush=True)
    tables = kernel_tables()
    block_EF(tables)
    print("[E] j = 0 row and the tail bound OK; [F] Chebyshev OK", flush=True)
    b2, sup_at = block_G(tables)
    print("[G] two-sided (MI) on the computed range OK; b_j^2 sup at N =",
          sup_at, flush=True)
    print("[G] b_j^2 =", ["%.6g" % float(b2[j]) for j in range(0, JMAX + 1)],
          flush=True)
    vals = block_H()
    print("[H] U'_0, V'_0 OK; exact values:",
          [(e, d, "%.6f" % float(u0), "%.6f" % float(v0)) for e, d, u0, v0 in vals],
          flush=True)
    worst, worst1 = block_I()
    print("[I] Gaussian second-difference evidence OK; worst all-k diff %g (N=%d,k=%d); "
          "worst k=1 diff %g (N=%d)" % (worst[0], worst[1], worst[2], worst1[0], worst1[1]),
          flush=True)
    if not quick:
        block_J(note)
        print("[J] text facts OK", flush=True)
    if "--mutations" in sys.argv:
        run_mutations()
    print("OK: %d exact checks passed" % CHECKS[0])


if __name__ == "__main__":
    main()
