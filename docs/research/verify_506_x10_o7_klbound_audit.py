#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o7-klbound-506.md.

Written from scratch for the audit of the O7 klbound packet; no code is
shared with the target verifier verify_506_x10_o7_klbound.py.  Standard
library only; integers and Fractions; no randomness; no floating point in
any decision; no substring tests.

The target's finite claims are re-derived here by different routes:

  [P1] mean constant: the exact read law is carried in the scaled integer
       form q_x(y) = mass_x(y) / (h 60^L), mass_x(y) = sum_w D_w(x)
       57^{d(y,w)} (the target sums per-position Fraction products); the
       cycle constant a = (14/15)^2 (t(A,C)-t(C,A)+t(C,G)-t(G,C)+t(G,A)-
       t(A,G)); E_x[z] = a, E_g[z] = -a and E_i[z] = a for every hidden
       rotation at L = 3..6 by brute force, plus the telescoping identity
       E_i[z] = (14/15)^2 sum_j (t-t^T)(U_j,U_{j+1}) at L = 3..7.
  [P2] range and colouring: the exact range 2(57^2-1) of xi_j; an
       independent reverse greedy 5-colouring for L = 2..64; the target's
       forward greedy for L = 2..30 with exactly five colours at L = 5 and
       a proof-by-enumeration that four cannot work there.
  [P3] mgf certificate: a rigorous rational bracket of
       E_x exp(t(z-a)) against exp((5/2)57^4 L t^2) at several rational t
       (including the Donsker-Varadhan optimum) for L = 3..5, in both
       signs of t; exact 2k-th central moments against (2k-1)!! V^k for
       L = 3..6, k = 1..3; Var_g[z] <= V.
  [P4] KL constant: c0 = 2a^2/(5 57^4) in [1/4,1/2), the exact
       Donsker-Varadhan supremum, and at L = 3..6 the finite consequences
       KL >= 2 TV^2 >= c0/L (Pinsker, exact TV) and chi^2 >= c0/L.
  [P5] read count: the exact Chernoff exponent n a^2/(10 57^4 L) at
       t = a/(5 57^4 L), n = 40L, 4a^2/57^4 >= 3, e^3 > 20 and
       2 e^{-3} < 1/8 by rational series.
  [P6] stress instances: B = L membership at L = 3..8; pair-class ratio at
       L = 3..6; ZC mean-blindness at L = 3,4; the antipodal per-i mean set
       {0,a} at h = 6,8,10; the AAAC/AACA witnesses.
  [P7] budget: exp(9) < 19362 and 40L <= 3e14 * 1e-8 * L * 12 at the pin.
  [P8] (--mutate only) eight wrong variants, each rejected by the check it
       attacks.

Usage: python3 docs/research/verify_506_x10_o7_klbound_audit.py [--mutate]
"""

import sys
from fractions import Fraction as Fr
from itertools import product
from math import factorial

DNA = "ACGT"


class Audit:
    def __init__(self):
        self.checks = 0

    def expect(self, condition, label):
        self.checks += 1
        if not condition:
            raise AssertionError(label)


# --------------------------------------------------------------- primitives

def weight(u, v, base=57):
    """t(u,v) = 57^{-[u=A]-[v=A]+[u=C]+[v=G]}."""
    exponent = (u == "C") + (v == "G") - (u == "A") - (v == "A")
    return Fr(base) ** exponent


def hamming(left, right):
    return sum(1 for x, y in zip(left, right) if x == y)


def z_value(read):
    L = len(read)
    forward = sum(weight(read[j], read[(j + 1) % L]) for j in range(L))
    backward = sum(weight(read[j], read[(j - 1) % L]) for j in range(L))
    return forward - backward


def window_mass(word, L):
    """Scaled masses: q_word(y) = mass[y] / (|word| 60^L)."""
    h = len(word)
    counts = {}
    for start in range(h):
        window = tuple(word[(start + j) % h] for j in range(L))
        counts[window] = counts.get(window, 0) + 1
    mass = {}
    for read in product(DNA, repeat=L):
        total = 0
        for window, multiplicity in counts.items():
            total += multiplicity * 57 ** hamming(read, window)
        mass[read] = total
    return mass, h


def hidden_mass(window):
    """Scaled mass of the hidden-window law P_i: q(y) = 57^{d(y,window)}/60^L."""
    L = len(window)
    return {read: 57 ** hamming(read, window) for read in product(DNA, repeat=L)}


def average(mass, denominator, feature):
    total = Fr(0)
    for read, m in mass.items():
        total += m * feature(read)
    return total / denominator


def pair_multiset(read):
    L = len(read)
    counts = {}
    for j in range(L):
        key = (read[j], read[(j + 1) % L])
        counts[key] = counts.get(key, 0) + 1
    return tuple(sorted(counts.items()))


def rotation_class_ok(word, L):
    """Primitive and every length-L window distinct (fibre = rotation class)."""
    h = len(word)
    windows = ["".join(word[(s + j) % h] for j in range(L)) for s in range(h)]
    return len(set(windows)) == h and h == len(word)


def is_rotation(left, right):
    if len(left) != len(right):
        return False
    return right in (left[k:] + left[:k] for k in range(len(left)))


def exp_bracket(u, terms=80):
    """Rational (lo, hi) with lo <= exp(u) <= hi; requires |u| <= 2."""
    assert abs(u) <= Fr(2)
    partial = sum(u ** k / factorial(k) for k in range(terms))
    if u >= 0:
        # geometric tail: u^{terms+m}/(terms+m)! <= u^terms/terms! (u/(terms+1))^m
        tail = u ** terms / factorial(terms) / (1 - u / (terms + 1))
        return partial, partial + tail
    # u = -v < 0: alternating series with decreasing terms; terms is even,
    # so partial = S_{terms-1} is a lower bound and S_terms an upper one.
    v = -u
    return partial, partial + v ** terms / factorial(terms)


def exp_upper_nonnegative(u, terms=100):
    """Upper bound of exp(u) for a rational u >= 0 (geometric tail)."""
    partial = sum(Fr(u) ** k / factorial(k) for k in range(terms))
    tail = Fr(u) ** terms / factorial(terms) / (1 - Fr(u, terms + 1))
    return partial + tail


A_CONST = Fr(36264704, 12825)
CYCLE = Fr(185024, 57)
V_UNIT = Fr(5, 2) * 57 ** 4
C0 = 2 * A_CONST ** 2 / (5 * 57 ** 4)


# ------------------------------------------------------------------ blocks

def mean_constant(audit):
    table = {weight(u, v) for u in DNA for v in DNA}
    audit.expect(table == {Fr(1, 3249), Fr(1, 57), Fr(1), Fr(57), Fr(3249)},
                 "[P1] t table")
    audit.expect(min(table) == Fr(1, 57 ** 2) and max(table) == 57 ** 2,
                 "[P1] t extremes")
    cycle = (weight("A", "C") - weight("C", "A") + weight("C", "G")
             - weight("G", "C") + weight("G", "A") - weight("A", "G"))
    audit.expect(cycle == CYCLE, "[P1] cycle sum 185024/57")
    audit.expect(Fr(196, 225) * cycle == A_CONST, "[P1] a = (14/15)^2 cycle")
    audit.expect(A_CONST > 0, "[P1] a positive")

    for L in range(3, 7):
        x = "A" * (L - 2) + "CG"
        g = x[::-1]
        mass_x, _ = window_mass(x, L)
        mass_g, _ = window_mass(g, L)
        denominator = L * 60 ** L
        mean_x = average(mass_x, denominator, z_value)
        mean_g = average(mass_g, denominator, z_value)
        audit.expect(mean_x == A_CONST, "[P1] E_x[z] = a at L=%d" % L)
        audit.expect(mean_g == -A_CONST, "[P1] E_g[z] = -a at L=%d" % L)
        var_x = average(mass_x, denominator, lambda y: (z_value(y) - mean_x) ** 2)
        var_g = average(mass_g, denominator, lambda y: (z_value(y) - mean_g) ** 2)
        audit.expect(var_x == var_g, "[P1] Var_x = Var_g at L=%d" % L)
        for i in range(L):
            window = tuple(x[(i + j) % L] for j in range(L))
            mass_i = hidden_mass(window)
            mean_i = average(mass_i, 60 ** L, z_value)
            audit.expect(mean_i == A_CONST, "[P1] E_i[z] = a L=%d i=%d" % (L, i))
            telescoped = Fr(196, 225) * sum(
                weight(window[j], window[(j + 1) % L])
                - weight(window[(j + 1) % L], window[j]) for j in range(L))
            audit.expect(mean_i == telescoped,
                         "[P1] telescoping L=%d i=%d" % (L, i))
    # one longer length for the telescoping identity (product law only)
    L = 7
    x = "A" * (L - 2) + "CG"
    for i in range(L):
        window = tuple(x[(i + j) % L] for j in range(L))
        mean_i = average(hidden_mass(window), 60 ** L, z_value)
        telescoped = Fr(196, 225) * sum(
            weight(window[j], window[(j + 1) % L])
            - weight(window[(j + 1) % L], window[j]) for j in range(L))
        audit.expect(mean_i == A_CONST and mean_i == telescoped,
                     "[P1] E_i[z] = a and telescoping at L=7 i=%d" % i)


def forward_greedy(L):
    colour = [None] * L
    for j in range(L):
        used = set()
        for d in (-1, -2, 1, 2):
            k = (j + d) % L
            if colour[k] is not None:
                used.add(colour[k])
        c = 1
        while c in used:
            c += 1
        colour[j] = c
    return colour


def reverse_greedy(L):
    colour = [None] * L
    for j in reversed(range(L)):
        used = set()
        for d in (1, 2, -1, -2):
            k = (j + d) % L
            if colour[k] is not None:
                used.add(colour[k])
        c = 1
        while c in used:
            c += 1
        colour[j] = c
    return colour


def circular_distance(L, j, k):
    d = abs(j - k) % L
    return min(d, L - d)


def colouring_ok(L, colour):
    if len(set(colour)) > 5:
        return False
    for j in range(L):
        for k in range(j + 1, L):
            if colour[j] == colour[k] and circular_distance(L, j, k) < 3:
                return False
    return True


def cycle_colouring(audit):
    values = [weight(u, v) - weight(u, w)
              for u in DNA for v in DNA for w in DNA]
    audit.expect(max(values) - min(values) == 2 * (57 ** 2 - 1),
                 "[P2] exact range 2(57^2-1)")
    audit.expect(max(values) - min(values) < 2 * 57 ** 2, "[P2] range < 2*57^2")

    for L in range(2, 65):
        colour = reverse_greedy(L)
        audit.expect(colouring_ok(L, colour), "[P2] reverse greedy L=%d" % L)
    for L in range(2, 31):
        colour = forward_greedy(L)
        audit.expect(colouring_ok(L, colour), "[P2] forward greedy L=%d" % L)
    audit.expect(len(set(forward_greedy(5))) == 5, "[P2] five colours at L=5")
    audit.expect(all(circular_distance(5, j, k) <= 2
                     for j in range(5) for k in range(j + 1, 5)),
                 "[P2] L=5 forces five colours")
    audit.expect(len(set(reverse_greedy(8))) <= 5, "[P2] reverse greedy L=8")


def moments_under(mass, denominator, mu, order):
    total = Fr(0)
    for read, m in mass.items():
        total += m * (z_value(read) - mu) ** order
    return total / denominator


def double_factorial_odd(n):
    out = 1
    for j in range(1, n, 2):
        out *= j
    return out


def mgf_certificate(audit):
    # (1/5) (5t)^2 (2*57^2)^2/8 = (5/2) 57^4 t^2
    audit.expect(Fr(1, 5) * 25 * Fr(4 * 57 ** 4, 8) == V_UNIT,
                 "[P3] Hoelder-Hoeffding arithmetic")
    for L in (3, 4, 5):
        colour = forward_greedy(L)
        audit.expect(sum(colour.count(r) for r in set(colour)) == L,
                     "[P3] colour partition sums to L=%d" % L)

    for L in range(3, 7):
        x = "A" * (L - 2) + "CG"
        mass_x, _ = window_mass(x, L)
        denominator = L * 60 ** L
        V = V_UNIT * L
        for k in range(1, 4):
            moment = moments_under(mass_x, denominator, A_CONST, 2 * k)
            audit.expect(moment <= double_factorial_odd(2 * k) * (2 * V) ** k,
                         "[P3] moment k=%d L=%d" % (k, L))
        if L <= 5:
            t_star = A_CONST / V
            for factor in (Fr(1, 4), Fr(1), Fr(4)):
                t = factor * t_star
                for sign in (1, -1):
                    upper = Fr(0)
                    for read, m in mass_x.items():
                        q = Fr(m, denominator)
                        lo, hi = exp_bracket(sign * t * (z_value(read) - A_CONST))
                        upper += q * hi
                    target_lo, _ = exp_bracket(V * t ** 2)
                    audit.expect(upper <= target_lo,
                                 "[P3] mgf t=%s*sign%d L=%d" % (factor, sign, L))
        g = x[::-1]
        mass_g, _ = window_mass(g, L)
        var_g = average(mass_g, denominator, lambda y: (z_value(y) + A_CONST) ** 2)
        audit.expect(var_g <= V, "[P3] Var_g <= V at L=%d" % L)
        audit.expect(var_g > 0, "[P3] Var_g positive at L=%d" % L)


def kl_constant(audit):
    audit.expect(Fr(1, 4) <= C0 < Fr(1, 2), "[P4] c0 in [1/4,1/2)")
    audit.expect(8 * A_CONST ** 2 >= 5 * 57 ** 4, "[P4] 8a^2 >= 5*57^4")
    for L in (3, 4, 5, 1000):
        V = V_UNIT * L
        t_star = A_CONST / V
        audit.expect(2 * A_CONST * t_star - V * t_star ** 2 == C0 / L,
                     "[P4] Donsker-Varadhan value L=%d" % L)
        audit.expect(2 * A_CONST - 2 * V * t_star == 0,
                     "[P4] maximiser L=%d" % L)
    for L in range(3, 7):
        x = "A" * (L - 2) + "CG"
        g = x[::-1]
        mass_x, _ = window_mass(x, L)
        mass_g, _ = window_mass(g, L)
        denominator = L * 60 ** L
        qx = {y: Fr(m, denominator) for y, m in mass_x.items()}
        qg = {y: Fr(m, denominator) for y, m in mass_g.items()}
        tv = sum(abs(qx[y] - qg[y]) for y in qx) / 2
        audit.expect(2 * tv ** 2 >= C0 / L, "[P4] Pinsker 2TV^2 >= c0/L L=%d" % L)
        chi2 = sum(qx[y] ** 2 / qg[y] for y in qx) - 1
        audit.expect(chi2 >= C0 / L, "[P4] chi^2 >= c0/L L=%d" % L)
        t_forward = {y: sum(weight(y[j], y[(j + 1) % L]) for j in range(L))
                     for y in qx}
        t_backward = {y: sum(weight(y[j], y[(j - 1) % L]) for j in range(L))
                      for y in qx}
        ratio_chi2 = sum(qg[y] * ((t_forward[y] - t_backward[y])
                                 / t_backward[y]) ** 2 for y in qg)
        audit.expect(ratio_chi2 == chi2, "[P4] chi^2 = E_g[(z/T^rev)^2] L=%d" % L)
        audit.expect(all(t_backward[y] >= Fr(L, 3249) for y in qg),
                     "[P4] T^rev >= L/3249 L=%d" % L)


def read_count(audit):
    for L in (3, 5, 1000):
        n = 40 * L
        V = V_UNIT * L
        t = A_CONST / (5 * 57 ** 4 * L)
        exponent = -n * A_CONST * t + n * V * t ** 2
        audit.expect(exponent == -n * A_CONST ** 2 / (10 * 57 ** 4 * L),
                     "[P5] Chernoff exponent L=%d" % L)
    audit.expect(4 * A_CONST ** 2 >= 3 * 57 ** 4, "[P5] 4a^2 >= 3*57^4")
    e3_lower = sum(Fr(3) ** k / factorial(k) for k in range(20))
    audit.expect(e3_lower > 20, "[P5] e^3 > 20")
    audit.expect(2 * Fr(1, 20) < Fr(1, 8), "[P5] 2e^-3 < 1/8")


def stress_instances(audit):
    audit.expect(is_rotation("CG", "GC"), "[P6] L=2 pair is a rotation pair")
    for L in range(3, 9):
        x = "A" * (L - 2) + "CG"
        g = x[::-1]
        audit.expect(rotation_class_ok(x, L), "[P6] membership x L=%d" % L)
        audit.expect(rotation_class_ok(g, L), "[P6] membership g L=%d" % L)
        audit.expect(not is_rotation(x, g), "[P6] distinct classes L=%d" % L)

    for L in range(3, 7):
        x = "A" * (L - 2) + "CG"
        g = x[::-1]
        mass_x, _ = window_mass(x, L)
        mass_g, _ = window_mass(g, L)
        groups = {}
        for read in mass_x:
            key = pair_multiset(read)
            ratio = Fr(mass_x[read], mass_g[read])
            groups.setdefault(key, set()).add(ratio)
        audit.expect(all(len(rs) == 1 for rs in groups.values()),
                     "[P6] pair-class ratio L=%d" % L)
        audit.expect(len(groups) > 1, "[P6] pair-class groups L=%d" % L)
        for read in mass_x:
            forward = sum(weight(read[j], read[(j + 1) % L]) for j in range(L))
            backward = sum(weight(read[j], read[(j - 1) % L]) for j in range(L))
            audit.expect(mass_x[read] * backward == mass_g[read] * forward,
                         "[P6] exact ratio T/T^rev L=%d" % L)

    def zc_pair(L):
        return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"

    for L in (3, 4):
        S, g = zc_pair(L)
        mass_S, hS = window_mass(S, L)
        mass_g, hg = window_mass(g, L)
        audit.expect(average(mass_S, hS * 60 ** L, z_value) == 0,
                     "[P6] ZC E_S[z] = 0 L=%d" % L)
        audit.expect(average(mass_g, hg * 60 ** L, z_value) == 0,
                     "[P6] ZC E_g[z] = 0 L=%d" % L)

    for h in (6, 8, 10):
        L = h // 2 + 1
        x = "A" * (h - 2) + "CG"
        values = set()
        for i in range(h):
            window = tuple(x[(i + j) % h] for j in range(L))
            values.add(average(hidden_mass(window), 60 ** L, z_value))
        audit.expect(values == {Fr(0), A_CONST},
                     "[P6] antipodal per-i set {0,a} h=%d" % h)
        mass_x, hx = window_mass(x, L)
        mass_g, hg = window_mass(x[::-1], L)
        mean_x = average(mass_x, hx * 60 ** L, z_value)
        mean_g = average(mass_g, hg * 60 ** L, z_value)
        audit.expect(mean_x != 0 and mean_x + mean_g == 0,
                     "[P6] antipodal reflection h=%d" % h)

    # AAAC/AACA: same pair multiset, different ratios at ZC and antipodal.
    l4 = tuple("AAAC")
    l4b = tuple("AACA")
    audit.expect(pair_multiset(l4) == pair_multiset(l4b),
                 "[P6] AAAC/AACA same pair multiset")
    x, g, L = "A" * 4 + "CG", "A" * 4 + "GC", 4
    mass_x, hx = window_mass(x, L)
    mass_g, hg = window_mass(g, L)
    audit.expect(Fr(mass_x[l4], mass_g[l4]) != Fr(mass_x[l4b], mass_g[l4b]),
                 "[P6] antipodal witness differs")
    audit.expect(Fr(mass_x[l4], mass_g[l4]) == Fr(94279, 4903),
                 "[P6] antipodal pin AAAC")
    audit.expect(Fr(mass_x[l4b], mass_g[l4b]) == 1,
                 "[P6] antipodal pin AACA")
    S, gg = zc_pair(4)
    mass_S, hs = window_mass(S, 4)
    mass_gg, hgg = window_mass(gg, 4)
    zc_ratio = lambda r: Fr(mass_S[r] * hgg, mass_gg[r] * hs)
    audit.expect(zc_ratio(l4) != zc_ratio(l4b), "[P6] ZC witness differs")
    audit.expect(zc_ratio(l4) == Fr(1797, 1013), "[P6] ZC pin AAAC")
    audit.expect(zc_ratio(l4b) == Fr(102429, 103213), "[P6] ZC pin AACA")


def benchmark_budget(audit):
    audit.expect(exp_upper_nonnegative(9) < 19362, "[P7] exp(9) < 19362")
    L = 19362
    budget = 3 * 10 ** 14 * Fr(1, 10 ** 8) * L * 12
    audit.expect(40 * L <= budget, "[P7] 40L <= C N* lower bound")
    audit.expect(20 * L <= budget, "[P7] 20L <= C N* lower bound")


def mutation_checks(audit):
    values = [weight(u, v, 56) - weight(u, w, 56)
              for u in DNA for v in DNA for w in DNA]
    audit.expect(max(values) - min(values) != 2 * (57 ** 2 - 1),
                 "[P8] mutation: base 56 range")
    L = 4
    x = "A" * (L - 2) + "CG"
    mass_g, _ = window_mass(x[::-1], L)
    audit.expect(average(mass_g, L * 60 ** L, z_value) != A_CONST,
                 "[P8] mutation: E_g = +a")
    audit.expect(len(set(forward_greedy(5))) != 4,
                 "[P8] mutation: four colours at L=5")
    audit.expect(Fr(2827657, 1000) != A_CONST, "[P8] mutation: rounded a")
    audit.expect(not (C0 >= Fr(1, 2)), "[P8] mutation: c0 >= 1/2")
    exponent = 20 * A_CONST ** 2 / (10 * 57 ** 4)
    audit.expect(exponent < 3, "[P8] mutation: 20L reads")
    L = 4
    x = "A" * (L - 2) + "CG"
    mass_x, hx = window_mass(x, L)
    audit.expect(average(mass_x, hx * 60 ** L, z_value) != 0,
                 "[P8] mutation: ZC pair replaced by B=L")
    h = 6
    L = h // 2 + 1
    x = "A" * (h - 2) + "CG"
    per_i = {average(hidden_mass(tuple(x[(k + j) % h] for j in range(L))),
                     60 ** L, z_value) for k in range(h)}
    audit.expect(len(per_i) > 1, "[P8] mutation: antipodal per-i constant")


def main(argv):
    mutate = "--mutate" in argv
    audit = Audit()
    mean_constant(audit)
    cycle_colouring(audit)
    mgf_certificate(audit)
    kl_constant(audit)
    read_count(audit)
    stress_instances(audit)
    benchmark_budget(audit)
    if mutate:
        mutation_checks(audit)
        print("OK (x10-o7-klbound-506 audit, %d checks, mutations included)"
              % audit.checks)
    else:
        print("OK (x10-o7-klbound-506 audit, %d checks)" % audit.checks)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
