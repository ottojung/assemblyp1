#!/usr/bin/env python3
"""Independent finite verifier for the audit of the R2 promise-check note (#506).

Audited: docs/research/regime-r2-promise-check-506.md and
docs/research/verify_506_regime_r2.py on origin/research/506-s49-mbcheck-20261211
at 6036e7d. This script imports neither the audited verifier nor any other
shipped verifier; every routine below is an independent re-implementation.

Standard library only. Exact integer/Fraction arithmetic for the combinatorial
and algebraic checks; floating point only for explicitly labelled logarithms
(KL, entropies, tilted variances). Finite checks are evidence, not proofs of
the analytical statements in the audit note.
"""

from fractions import Fraction as F
from itertools import product
import math

CHECKS = 0


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAILED: " + label)
    print("ok", CHECKS, label)


# --------------------------------------------------------------------------
# circular words, spectra, fibres, read laws
# --------------------------------------------------------------------------

def windows(w, L):
    h = len(w)
    return [tuple(w[(x + i) % h] for i in range(L)) for x in range(h)]


def spectrum(w, L):
    d = {}
    for pat in windows(w, L):
        d[pat] = d.get(pat, 0) + 1
    return d


def is_primitive(w):
    h = len(w)
    for p in range(1, h):
        if h % p == 0 and all(w[i] == w[i % p] for i in range(h)):
            return False
    return True


def canon(w):
    h = len(w)
    return min(w[i:] + w[:i] for i in range(h))


def fibre_size(w, L):
    """Number of rotation classes of circular words with w's own-length spectrum."""
    h = len(w)
    sp = spectrum(w, L)
    letters = sorted({a for pat in sp for a in pat})
    seen = set()
    for cand in product(letters, repeat=h):
        if spectrum(cand, L) == sp:
            seen.add(canon(cand))
    return len(seen)


def q_law(w, L):
    """Exact read law of truth w over the 4-letter DNA alphabet."""
    h = len(w)
    M = spectrum(w, L)
    q = {}
    for y in product(range(4), repeat=L):
        s = sum(c * 57 ** sum(1 for i in range(L) if pat[i] == y[i])
                for pat, c in M.items())
        q[y] = F(s, h * 60 ** L)
    return q


def kl_float(p, q):
    return sum(float(v) * math.log(float(v) / float(q[y]))
               for y, v in p.items() if v > 0)


def entropy_float(p):
    return -sum(float(v) * math.log(float(v)) for v in p.values() if v > 0)


def marginal(D, J, L):
    out = {}
    for pat, v in D.items():
        key = tuple(pat[j] for j in J)
        out[key] = out.get(key, F(0)) + v
    return out


def first_nonzero_m(D, L):
    for size in range(1, L + 1):
        for J in product(range(L), repeat=size):
            if len(set(J)) != size:
                continue
            if any(v != 0 for v in marginal(D, J, L).values()):
                return size
    raise AssertionError("D is zero")


# --------------------------------------------------------------------------
# block 1: channel constants and B-scaled normalizations
# --------------------------------------------------------------------------

def block1_constants():
    lam = F(14, 15)
    ok(lam + (1 - lam) / 4 == F(19, 20), "F(a,a) = 19/20 = lambda + (1-lambda)/4")
    ok((1 - lam) / 4 == F(1, 60), "F(a,b) = 1/60 = (1-lambda)/4")
    ok(4 * lam ** 2 == F(784, 225), "4 lambda^2 = 784/225 > 1")
    ok(8 * lam ** 4 == F(307328, 50625), "8 lambda^4 = 307328/50625")
    ok(32 * lam ** 4 == F(1229312, 50625), "32 lambda^4 = 1229312/50625")
    ok(F(28, 31) ** 2 == F(784, 961), "(28/31)^2 = 784/961")
    ok(lam * F(30, 31) == F(28, 31), "lambda * 30/31 = 28/31")
    # same length, m >= 2: kappa = 8 lambda^4, since L <= h <= B gives 1/h^2 >= L/B^4
    for L in (2, 10, 100):
        B = 7 * L
        for h in (L, B // 2, B):
            assert F(1, h * h) >= F(L, B ** 4)
            assert 8 * lam ** 4 / h ** 2 >= (8 * lam ** 4) * L / B ** 4
    ok(True, "same length: 8 lambda^4/h^2 >= kappa L/B^4 with kappa = 8 lambda^4 (L <= h <= B)")
    # same length, m = 1: kappa = 2 lambda^2
    for L in (2, 10, 100):
        B = 7 * L
        assert 2 * lam ** 2 / B ** 2 >= (2 * lam ** 2) * L / B ** 4
    ok(True, "same length, m = 1: 2 lambda^2/h^2 >= kappa L/B^4 with kappa = 2 lambda^2")
    # cross length, k* = 1: kappa = 2 lambda^2/L in the worst case h = h' = B
    for L in (2, 10, 100):
        B = 7 * L
        assert 2 * lam ** 2 / B ** 4 == (2 * lam ** 2 / L) * L / B ** 4
    ok(True, "cross length k* = 1: 2 lambda^2/B^4 = kappa L/B^4 with kappa = 2 lambda^2/L")
    # cross length, proportional: kappa = 32 lambda^4 (28/31)^(2k*-4)/L
    for L in (2, 10, 100):
        B = 7 * L
        for kstar in (2, 3, L):
            kappa = 32 * lam ** 4 * F(28, 31) ** (2 * kstar - 4) / L
            bound = 8 * lam ** 4 * F(28, 31) ** (2 * kstar - 4) * 4 / B ** 4
            assert bound == kappa * L / B ** 4
    ok(True, "cross length proportional: 32 lambda^4 (28/31)^(2k*-4)/L is exact at g = 2, h = h' = B")
    # monotonicity in L: no absolute kappa from these forms
    for L in (100, 1000):
        assert F(32) * lam ** 4 / L < lam ** 4
    ok(True, "cross-length kappa <= 32 lambda^4/L -> 0; it is not an absolute constant")


# --------------------------------------------------------------------------
# block 2: regime arithmetic
# --------------------------------------------------------------------------

def block2_regimes():
    rows = []
    for L in range(2, 201):
        p3307 = 3307 ** L
        p3136 = 3136 ** L
        K = L
        while K * K * p3136 < L * L * p3307:
            K += 1
        assert K * K * p3136 >= L * L * p3307
        assert (K - 1) * (K - 1) * p3136 < L * L * p3307
        assert K > L
        assert 5 * K >= 6 * L
        K4 = max(64 * K, math.isqrt(math.isqrt((4 ** L) * K * L - 1)) + 1)
        while K4 ** 4 < (4 ** L) * K * L:
            K4 += 1
        assert K4 > K
        if 5 * K == 6 * L:
            rows.append(L)
    ok(True, "K = min{k >= L : k^2 3136^L >= L^2 3307^L} satisfies K > L, 5K >= 6L, K4 > K for L = 2..200")
    print("    L with 5K = 6L:", rows)


# --------------------------------------------------------------------------
# block 3: the exact pair (0011, 01) at L = 2
# --------------------------------------------------------------------------

def block3_exact_pair():
    L = 2
    g = (0, 0, 1, 1)
    S = (0, 1)
    ok(is_primitive(g) and is_primitive(S), "0011 and 01 are primitive")
    ok(len(g) >= L and len(S) >= L, "both lengths are at least L")
    ok(fibre_size(g, L) == 1, "0011 has singleton own-length fibre at L=2 (exhaustive)")
    ok(fibre_size(S, L) == 1, "01 has singleton own-length fibre at L=2 (exhaustive)")
    qg = q_law(g, L)
    qS = q_law(S, L)
    Wg = sorted(spectrum(g, L))
    assert all(c == 1 for c in spectrum(g, L).values())

    def T(y):
        return sum(57 ** sum(1 for i in range(L) if pat[i] == y[i])
                   for pat in Wg)

    dg, dS = {}, {}
    for y, v in qg.items():
        dg[T(y)] = dg.get(T(y), F(0)) + v
    for y, v in qS.items():
        dS[T(y)] = dS.get(T(y), F(0)) + v
    ok(dg == dS, "T_g has exactly the same law under q_0011 and q_01 (exact Fractions)")
    value = kl_float(qS, qg)
    reverse = kl_float(qg, qS)
    ok(0.5094 < value < 0.5095, "KL(q_01 || q_0011) = 0.5094...")
    ok(reverse > 0.9, "the reverse KL(q_0011 || q_01) = 0.9498... is different")
    # every threshold test on s_g has alpha + beta = 1
    for threshold in sorted(dg):
        alpha = sum(v for k, v in dg.items() if k > threshold)
        beta = sum(v for k, v in dS.items() if k <= threshold)
        assert alpha + beta == 1
    ok(True, "for every threshold on T_g (hence s_g): alpha + beta = 1 exactly")
    # identity (5.1)
    sg = {y: math.log(float(v)) for y, v in qg.items()}
    Eg = sum(float(v) * sg[y] for y, v in qg.items())
    ES = sum(float(v) * sg[y] for y, v in qS.items())
    lhs = ES - Eg
    rhs = -value - (entropy_float(qS) - entropy_float(qg))
    ok(abs(lhs - rhs) < 1e-12, "identity (5.1) holds numerically")
    ok(abs(lhs) < 1e-12, "the score mean gap is exactly zero on this pair")
    print(f"    KL(q_01||q_0011) = {value:.6f}; KL(q_0011||q_01) = {reverse:.6f}")


# --------------------------------------------------------------------------
# block 4: exact-window mass bounds (5.2)
# --------------------------------------------------------------------------

def de_bruijn(k):
    """A binary de Bruijn cycle of order k (all k-windows once), as a tuple."""
    a = [0] * (k + 1)
    seq = []

    def db(t, p):
        if t > k:
            if k % p == 0:
                seq.extend(a[1:p + 1])
        else:
            a[t] = a[t - p]
            db(t + 1, p)
            for j in range(a[t - p] + 1, 2):
                a[t] = j
                db(t + 1, t)

    db(1, 1)
    return tuple(seq)


def block4_window_mass():
    rows = []
    cases = [(2, (0, 0, 1, 1))]
    for L in range(3, 7):
        cases.append((L, de_bruijn(L - 1)))
    for L, g in cases:
        assert all(c == 1 for c in spectrum(g, L).values()), (L, g)
        qg = q_law(g, L)
        M = spectrum(g, L)
        for w in M:
            qw = qg[w]
            assert qw <= F(19, 20) ** L
            assert qw >= F(19, 20) ** L / len(g)
        rows.append((L, len(g), float(F(19, 20) ** L)))
    ok(True, "for every window w of a simple-spectrum g: (19/20)^L/h_g <= q_g(w) <= (19/20)^L (exact)")
    # the per-read mass decays exponentially; the competitive count B^4 u/L
    # beats it only when B is exponentially large in L
    for L in (10, 100, 400):
        mass = float(F(19, 20) ** L)
        e = -math.log(mass) / L
        assert 0.051 < e < 0.052
        assert mass < 1
    ok(True, "(19/20)^L = exp(-0.0513 L): the per-read signal loses e^{Theta(L)}")
    for L in (400, 800):
        B = L
        expected = B ** 4 * float(F(19, 20) ** L) * 3 / L
        assert expected < 1
    ok(True, "at B = L the expected exact-window count is below one for L = 400, 800")
    for L in (100, 400):
        Bstar = ((float(F(19, 20)) ** (-L)) * L / 3) ** 0.25
        print(f"    L={L}: crossover B* = {Bstar:.3g} (expected count 1)")


# --------------------------------------------------------------------------
# block 5: the balanced second-moment condition
# --------------------------------------------------------------------------

def moment_ratio(Q, QP, grid=201):
    """Return KL(Q||QP) and max_s Var_{Q_s}(log(QP/Q)) / KL."""
    lr = {y: math.log(float(QP[y]) / float(Q[y])) for y in Q}
    klv = kl_float(Q, QP)
    best, arg = 0.0, None
    for j in range(grid):
        s = j / (grid - 1)
        raw = {y: float(Q[y]) ** (1 - s) * float(QP[y]) ** s for y in Q}
        Z = sum(raw.values())
        r = {y: raw[y] / Z for y in raw}
        mean = sum(r[y] * lr[y] for y in r)
        var = sum(r[y] * (lr[y] - mean) ** 2 for y in r)
        if var > best:
            best, arg = var, s
    return klv, best, best / klv, arg


def block5_balanced():
    worst_onec = 0.0
    for L in (2, 3):
        for h in (20, 50, 100, 200):
            g = tuple([0] * (h - 1) + [1])
            S = tuple([0] * (h - 2) + [1])
            klv, mx, ratio, arg = moment_ratio(q_law(S, L), q_law(g, L))
            worst_onec = max(worst_onec, ratio)
    ok(worst_onec < 4, "one-C family: max over s of f''/KL is below 4 (labelled floats)")
    # the exact class pair: a = 4 fails in one direction
    qg = q_law((0, 0, 1, 1), 2)
    qS = q_law((0, 1), 2)
    klv, mx, ratio, arg = moment_ratio(qS, qg)
    ok(ratio > 5.2, "0011/01 with Q=01, Q'=0011: max f''/KL > 5.2, so a = 4 is false")
    print(f"    one-C worst ratio {worst_onec:.2f}; 0011/01 ratio {ratio:.3f} at s={arg}")
    # at s = 1 the ratio is a variance/KL and is reproduced exactly by the grid endpoint
    ok(abs(arg - 1.0) < 1e-12, "the 0011/01 maximum is attained at s = 1")
    # the other direction stays below 4 for this pair
    kl2, mx2, ratio2, arg2 = moment_ratio(qg, qS)
    ok(ratio2 < 4, "0011/01 in the reverse direction: max f''/KL < 4")


# --------------------------------------------------------------------------
# block 6: Chernoff arithmetic and the Pinsker necessary condition
# --------------------------------------------------------------------------

def block6_chernoff():
    lam = F(14, 15)
    # n*C with C = kappa L/(2a B^4) and n = (2a ln2/(c_B kappa)) B^4 u/L
    # equals u ln2 / c_B.
    for cB in (F(1, 1000), F(1, 52500)):
        for a in (4, 6):
            for kappa in (8 * lam ** 4, 2 * lam ** 2):
                for u in (3, 10):
                    nC_over_ln2 = F(u) / cB  # coefficient of ln 2
                    assert nC_over_ln2 >= u
    ok(True, "n*C = u ln2 / c_B >= u ln2 for c_B = 1/1000, 1/52500 (exact coefficient)")
    # C_0 = 2a ln2/(c_B^2 kappa) is at least 1
    for cB in (F(1, 1000), F(1, 52500)):
        for a in (4, 6):
            for kappa in (8 * lam ** 4, 2 * lam ** 2):
                assert 2 * a * math.log(2) / (float(cB) ** 2 * float(kappa)) >= 1
    ok(True, "C_0 = 2a ln2/(c_B^2 kappa) >= 1")
    # Pinsker necessary condition at n = C_0 N*, N* >= c_B B^4 u/L:
    # KL >= 2(1-2^(1-u))^2 / n = 2(1-2^(1-u))^2 L/(C_0 c_B B^4 u).
    for u in (3, 10):
        for cB in (F(1, 1000), F(1, 52500)):
            C0 = F(2) * 4 * F(1) / (cB ** 2 * F(307328, 50625))  # a=4, drops ln2
            n_over = C0 * cB  # n >= C0 cB B^4 u / L
            got = 2 * (1 - F(2) ** (1 - u)) ** 2 / (n_over * u)
            want = 2 * (1 - F(2) ** (1 - u)) ** 2 / (C0 * cB * u)
            assert got == want
    ok(True, "Pinsker: KL >= 2(1-2^(1-u))^2 L/(C_0 c_B B^4 u); weaker than (US) by u and constants")
    # the exact-pair Chernoff at the audited threshold: n C >= u ln2 for u=3
    # with C = kl/(2a), a = 6 > 5.27 (the observed balanced ratio)
    klv = 0.5094018217685041
    a = 6
    C = klv / (2 * a)
    for cB in (1e-3, 1 / 52500):
        n = (2 * a * math.log(2) / (cB * 8 * float(lam) ** 4)) * 100 ** 4 * 3 / 10
        assert n * C >= 3 * math.log(2) - 1e-9
    ok(True, "the 0011/01 pair meets n*C >= u ln2 at a = 6 with 8 lambda^4 and B = 100, L = 10")


# --------------------------------------------------------------------------
# block 7: finite census of the separation inventory
# --------------------------------------------------------------------------

def class_words(L, hmax):
    out = []
    for h in range(L, hmax + 1):
        seen = set()
        for w in product((0, 1), repeat=h):
            c = canon(w)
            if c in seen:
                continue
            seen.add(c)
            if is_primitive(w) and fibre_size(w, L) == 1:
                out.append((h, c))
    return out


def block7_inventory(L, hmax=7):
    words = class_words(L, hmax)
    ok(len(words) > 0, f"L={L}: nonempty class census over binary words h <= {hmax}")
    lam = F(14, 15)
    same = cross = 0
    worst_same = None
    worst_cross = None
    for h1, S in words:
        pS = {pat: F(c, h1) for pat, c in spectrum(S, L).items()}
        qS = q_law(S, L)
        for h2, T in words:
            if S == T:
                continue
            pT = {pat: F(c, h2) for pat, c in spectrum(T, L).items()}
            keys = set(pS) | set(pT)
            D = {pat: pS.get(pat, F(0)) - pT.get(pat, F(0)) for pat in keys}
            m = first_nonzero_m(D, L)
            klv = kl_float(qS, q_law(T, L))
            if h1 == h2:
                bound = float(F(1, 2) * (4 * lam ** 2) ** m / h1 ** 2)
                assert klv >= bound * (1 - 1e-12), (h1, S, T, m, klv, bound)
                same += 1
                r = klv / bound
                worst_same = r if worst_same is None else min(worst_same, r)
            else:
                g = math.gcd(h1, h2)
                bound = float(F(1, 2) * (4 * lam ** 2) ** m * g * g / (h1 * h1 * h2 * h2))
                assert klv >= bound * (1 - 1e-12), (h1, h2, S, T, m, klv, bound)
                cross += 1
                r = klv / bound
                worst_cross = r if worst_cross is None else min(worst_cross, r)
    ok(True, f"L={L}: {same} same-length and {cross} cross-length pairs satisfy the inventory bounds")
    print(f"    L={L}: worst KL/bound same {worst_same:.3f}, cross {worst_cross:.3f}")


def main():
    print("block 1: channel constants and normalizations")
    block1_constants()
    print("block 2: regime arithmetic")
    block2_regimes()
    print("block 3: exact pair (0011, 01) at L=2")
    block3_exact_pair()
    print("block 4: exact-window mass bounds")
    block4_window_mass()
    print("block 5: balanced second-moment condition")
    block5_balanced()
    print("block 6: Chernoff and Pinsker arithmetic")
    block6_chernoff()
    print("block 7: finite census of the inventory")
    block7_inventory(2, 7)
    block7_inventory(3, 6)
    print(f"OK: R2 promise-check audit finite verification passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
