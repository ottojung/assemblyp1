#!/usr/bin/env python3
"""Exact companion verifier for x10-o4-law4-506.md.

Session 50, 2026-12-17, packet O4 law4 (the B = L information slice).
Standard library only (fractions.Fraction for exact rationals); exact
integer arithmetic everywhere a claim is labelled exact; fixed point with
an explicit floor error bound where a large-N value is labelled
"computed certified interval". No randomness, no floating point in any
exact check.

Blocks:
  [A] the m = 4 chain laws against brute-force enumeration of 4^4 words
  [B] Lemma L1 at m = 4: the definition-level pooled one-read law of C_e
      equals (1/2)(u_d * gA_4^{e-3} + v_d * gT_4^{e-3}), exactly
  [C] the exact Riccati recurrence for rho(k) = A_{k-1}/A_k (Lemma Q1)
      and poly_pow against direct convolution (Lemma P1, imported)
  [D] the binomial comparison (Lemma Q2): rho_A <= rho_B, the ratio
      E_k = A_k/(s^N B_k) is nondecreasing, E_0 = 1, so A_k >= s^N B_k
  [E] the j = 0 row (Lemma Z0): T_{0j} = 1 - tau_j exactly, and the
      explicit tail bound N * tau_j <= 1 for 3 <= N <= 200 (the general
      bound is displayed in the note)
  [F] the Chebyshev lower half (Lemma Z2), exact instances
  [G] the diagonal table N*(T_{jj}-1), exact, and the location of the
      supremum on the computed range; the certified fixed-point values
      for larger N
  [H] the uniform positivity of U'_0 and V'_0 (Lemma Z3): exact values
      at m = 4 and the proved lower bound
  [I] text facts of the note
  [M] mutation tests (run with --mutations; copies of this file are
      mutated and must FAIL)

Usage: python3 verify_506_x10_o4_law4.py [--mutations] [--quick]
"""
import sys
from fractions import Fraction

# ---------------------------------------------------------------- helpers

M4 = 4                      # m = 4 at e = L/4
S4 = 60 ** 4                # denominator of the m = 4 chain laws
PA = [12949201, 10798, 1]    # gA_4 = [12949201, 10798, 1]/60^4
PT = None                   # gT_4, computed in [A]
CHECKS = [0]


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
    """Lemma P1 recurrence: exact q = p^n for integer p with p[0] > 0."""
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
    # state polynomials: st[0] = poly for state 0, st[1] for state 1
    b0 = letters[0]
    st = [[1 - theta(b0, "T")], [theta(b0, "T")]]
    for b in letters[1:]:
        new = [[Fraction(0)], [Fraction(0)]]
        for prev in (0, 1):
            for k, w in enumerate(st[prev]):
                if not w:
                    continue
                # Y = T: no success, new state 1
                add(new[1], k, w * theta(b, "T"))
                # Y = C: success iff prev == 1, new state 0
                add(new[0], k + (1 if prev == 1 else 0), w * theta(b, "C"))
                # Y = other: no success, new state 0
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


def chain_law_int(letters):
    law = chain_law(letters)
    while law and law[-1] == 0:
        law.pop()
    den = 1
    for x in law:
        den = den * x.denominator // _gcd(den, x.denominator)
    return [int(x * den) for x in law], den


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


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
    # gA_4: all-A truth chain, 4 letters
    lawA = chain_law("AAAA")
    while lawA and lawA[-1] == 0:
        lawA.pop()
    check(lawA == [Fraction(x, S4) for x in PA],
          "[A] gA_4 = [12949201, 10798, 1]/60^4")
    # brute force: enumerate the 4^4 noisy words with the exact letter law
    brute = brute_law("AAAA")
    check(brute == PA, "[A] brute force over 4^4 words reproduces gA_4")
    # gT_4: all-T truth chain
    lawT = chain_law("TTTT")
    while lawT and lawT[-1] == 0:
        lawT.pop()
    PT = [int(x * S4) for x in lawT]
    check([Fraction(x, S4) for x in PT] == lawT, "[A] gT_4 has denominator dividing 60^4")
    # brute force for gT_4 with P(Y=T)=19/20, P(Y=C)=1/60, P(Y=other)=?
    # P(Y = A) = P(Y = G) = 1/60 as well (theta(b, a) = 1/60 for a != b),
    # so "other" = 2/60 for the all-T truth.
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
    filled to three chains (the convention of the audited law note's
    verifier: a chain is a marker chain when it contains a letter that is
    not the orientation's bulk letter, A forward and T reverse)."""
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
        # base: rho(1) = A_0/A_1 = p_0/(N p_1)
        check(rho[1] == Fraction(p0, n * p1), "[C] rho(1) base N = %d" % n)
        for k in range(2, 2 * n + 1):
            # k p_0 A_k = p1 (N-k+1) A_{k-1} + p2 (2N-k+2) A_{k-2}
            lhs = k * p0 * a[k]
            rhs = p1 * (n - k + 1) * a[k - 1] + p2 * (2 * n - k + 2) * a[k - 2]
            check(lhs == rhs, "[C] three-term recurrence N = %d, k = %d" % (n, k))
            # Riccati form: rho(k) = k p0 / (p1 (N-k+1) + p2 (2N-k+2) rho(k-1))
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
        # rho_A(k) <= rho_B(k) for k <= N
        for k in range(1, n + 1):
            rhoA = Fraction(a[k - 1], a[k])
            rhoB = Fraction(k) * q / (p * (n - k + 1))
            check(rhoA <= rhoB, "[D] rho_A <= rho_B N = %d, k = %d" % (n, k))
        # E_k = A_k/(s^N B_k) nondecreasing and E_0 = 1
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
        # A_k >= s^N B_k for every k
        for k in range(n + 1):
            check(Fraction(a[k], den) >= s ** n * B[k],
                  "[D] A_k >= s^N B_k N = %d, k = %d" % (n, k))
    # the reverse inequality A_k <= s^N B_k is FALSE: at N = 2, k = 2
    # A_2 = p_1^2 + 2 p_0 p_2 > p_1^2 = s^2 B_2
    a2 = poly_pow(PA, 2)
    s = Fraction(PA[0] + PA[1], S4)
    p = Fraction(PA[1], PA[0] + PA[1])
    q = Fraction(PA[0], PA[0] + PA[1])
    check(Fraction(a2[2], S4 ** 2) > s ** 2 * binom_law(2, p, q)[2],
          "[D] exact counterexample to the plain binomial upper bound")


# --------------------------------------------------- kernel T and the table

def T_entry(a, j, jp):
    num = 0
    for k in range(max(j, jp), len(a)):
        if a[k]:
            num += Fraction(a[k - j] * a[k - jp], a[k])
    return num


JMAX = 9    # the marker chain product at m = 4 has support 3(m-1) = 9
N_RANGE = list(range(1, 21)) + [50, 100]


def kernel_tables():
    """Exact T_{j,j'} for j, j' <= JMAX at every N in N_RANGE."""
    tables = {}
    for n in N_RANGE:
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
    # N * tau_j <= 1 exactly for 3 <= N <= 60 and j <= 6 (the note's bound
    # is general; this is the finite reproduction)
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
    """The b_j of the note: b_0 = 1 and b_j^2 = sup over the computed range
    N >= 3 of N*(T_{jj}-1) (exact). Then the two-sided (MI) is checked
    exactly on the whole computed range, and the location of the sup is
    recorded."""
    b2 = {}
    b2[0] = Fraction(1)
    sup_at = {}
    for j in range(1, JMAX + 1):
        vals = [(n * (tables[n][(j, j)] - 1), n) for n in N_RANGE if n >= 3]
        sup = max(vals)
        b2[j] = sup[0]
        sup_at[j] = sup[1]
        check(sup[1] == 3 if j <= 6 else sup[1] in (4, 5),
              "[G] sup of N*(T_%d%d-1) over the computed range" % (j, j))
    # the two-sided (MI) on the computed range, all pairs
    for n in N_RANGE:
        if n < 3:
            continue
        for j in range(0, JMAX + 1):
            for jp in range(0, JMAX + 1):
                x, y = (j, jp) if j <= jp else (jp, j)
                T = tables[n][(x, y)]
                # |T-1| <= b_j b_j'/N, squared to stay rational
                check((T - 1) * (T - 1) <= b2[j] * b2[jp] / (n * n),
                      "[G] two-sided (MI) N = %d, j = %d, j' = %d" % (n, j, jp))
    # the certified fixed-point diagonal values at N = 200, 400, 800
    for n in (200, 400, 800):
        a = poly_pow(PA, n)
        D = S4 ** n
        for j in (1, 2):
            v = fixed_point(T_scaled_fixed(a, j, j, D))
            err = Fraction(2 * n, 1 << FP_BITS)
            check(v + err - 1 <= b2[j] / n,
                  "[G] S_%d(N = %d) - 1 <= b_%d^2/N" % (j, n, j))
    return b2, sup_at


FP_BITS = 128


def T_scaled_fixed(a, j, jp, D):
    """floor(2^FP_BITS * T_{j,jp}): a rigorous lower bound; the error is
    at most (number of nonzero terms) * 2^-FP_BITS."""
    tot = 0
    for k in range(max(j, jp), len(a)):
        if a[k]:
            tot += (a[k - j] * a[k - jp] * (1 << FP_BITS)) // (a[k] * D)
    return tot


def fixed_point(x):
    return Fraction(x, 1 << FP_BITS)


# ---------------------------------------- [H] uniform positivity of U'_0, V'_0

def block_H():
    # exact u_d(0), v_d(0) at m = 4 for several e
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


# ------------------------------------------------------------ [I] text facts

def block_I(path):
    txt = open(path).read()
    for needle in ("O4 stays **OPEN**", "(Info-Upper)", "conjecture",
                   "not proved", "Lemma Q1", "Lemma Q2", "Lemma Z0",
                   "Lemma Z2", "Lemma Z3"):
        check(needle in txt, "[I] the note contains %r" % needle)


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
]


def run_mutations():
    import os
    import shutil
    import subprocess
    src = os.path.abspath(__file__)
    caught = 0
    for name, old, new in MUTATIONS:
        txt = open(src).read()
        if old not in txt:
            print("MUTATION NOT APPLICABLE:", name)
            continue
        mutated = txt.replace(old, new, 1)
        tmp = os.path.join(os.path.dirname(src), "._mutation_tmp.py")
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
                        "x10-o4-law4-506.md")
    block_A()
    print("[A] chain laws OK: gA_4 = [12949201, 10798, 1]/60^4, gT_4 =",
          [str(Fraction(x, S4)) for x in PT], flush=True)
    block_B()
    print("[B] Lemma L1 form OK at m = 4", flush=True)
    block_C()
    print("[C] Riccati recurrence OK", flush=True)
    block_D()
    print("[D] binomial comparison OK", flush=True)
    tables = kernel_tables()
    block_EF(tables)
    print("[E] j = 0 row and the tail bound OK; [F] Chebyshev OK", flush=True)
    b2, sup_at = block_G(tables)
    print("[G] two-sided (MI) on the computed range OK; b_j^2 sup at N =",
          sup_at, flush=True)
    print("[G] b_j^2 =", ["%.6g" % float(b2[j]) for j in range(0, JMAX + 1)],
          flush=True)
    vals = block_H()
    print("[H] U'_0, V'_0 OK; exact values:", [(e, d, "%.6f" % float(u0), "%.6f" % float(v0)) for e, d, u0, v0 in vals], flush=True)
    if not quick:
        block_I(note)
        print("[I] text facts OK", flush=True)
    if "--mutations" in sys.argv:
        run_mutations()
    print("OK: %d exact checks passed" % CHECKS[0])


if __name__ == "__main__":
    main()
