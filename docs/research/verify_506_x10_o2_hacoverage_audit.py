#!/usr/bin/env python3
"""Independent audit checks for x10-o2-hacoverage-506.md (#506, O2, exactly epsilon = 1/20).

Written for the audit by the auditor; it shares no code with
verify_506_x10_o2_hacoverage.py.  Standard library only; exact integers and
Fractions; no floating point in any assertion; no randomness.  The total
number of checks is pinned at the end, so a change of content fails the pin.

Blocks
  A  the A-line read law against the definition (h >= L, including h = L)
     and against the power-sum form
  B  exact moments of delta under P and under q_h
  C  the profile shape, by exact rational comparison (no logarithms)
  D  the uniform union bound: two candidates per distance, the far region at
     the worst truth, and the total
  E  the cap Hcap >= B from X5(2)
  F  the (n_A,n_C) cell law: sufficiency, the exact law-level forcing, and
     the singleton own-length fibre of A^{h-1}C at small lengths
  G  the A-line TV/chi-square formulas against brute force, and C_pair at u = 3
  H  the chi-square lower bound read off the minimax separation
  I  semantic mutations
"""

from fractions import Fraction as Q
from itertools import product
from math import factorial

# rational brackets around ln 2 (ln 2 = 0.6931471805...)
LN2_LO = Q(693147, 1000000)
LN2_HI = Q(6931472, 10000000)

CHECKS = []
FAILED = []


def check(name, cond):
    CHECKS.append(name)
    if not bool(cond):
        FAILED.append(name)


def words(alpha, length):
    return ["".join(t) for t in product(alpha, repeat=length)]


# --------------------------------------------------------------------------
# the channel, straight from the definition
# --------------------------------------------------------------------------

MATCH = Q(19, 20)
CHANGE = Q(1, 60)


def k(a, b):
    return MATCH if a == b else CHANGE


def q_def(S, Y):
    """q_S(Y) = (1/|S|) sum_x prod_i K(S_{x+i}, Y_i), S circular."""
    h = len(S)
    L = len(Y)
    acc = Q(0)
    for x in range(h):
        term = Q(1)
        for i in range(L):
            term *= k(S[(x + i) % h], Y[i])
        acc += term
    return acc / h


def q_power(S, Y):
    """The power-sum form (1/(h 60^L)) sum_x 57^{#matches}, used as a cross-check."""
    h = len(S)
    L = len(Y)
    total = 0
    for x in range(h):
        hits = 0
        for i in range(L):
            if S[(x + i) % h] == Y[i]:
                hits += 1
        total += 57 ** hits
    return Q(total, h * 60 ** L)


def delta(Y):
    return 56 * Y.count("C") - Q(56, 57) * Y.count("A")


def p_A(Y):
    out = Q(1)
    for c in Y:
        out *= k("A", c)
    return out


def q_closed(Y, h):
    L = len(Y)
    nA = Y.count("A")
    nC = Y.count("C")
    return (Q(1, h) * MATCH ** nA * CHANGE ** (L - nA)
            * ((h - L) + Q(nA, 57) + 57 * nC + (L - nA - nC)))


# --------------------------------------------------------------------------
# Block A: the A-line read law from the definition
# --------------------------------------------------------------------------

for L, h in ((2, 2), (2, 5), (3, 4), (3, 8), (4, 6), (5, 7)):
    S = "A" * (h - 1) + "C"
    for Y in words("ACGT", L):
        qd = q_def(S, Y)
        check("A definition equals power-sum L=%d h=%d %s" % (L, h, Y),
              qd == q_power(S, Y))
        check("A closed form L=%d h=%d %s" % (L, h, Y), qd == q_closed(Y, h))
        check("A delta identity L=%d h=%d %s" % (L, h, Y),
              q_closed(Y, h) == p_A(Y) * (h + delta(Y)) / h)


# --------------------------------------------------------------------------
# Block B: exact moments of delta
# --------------------------------------------------------------------------

V = None
for L in (1, 2, 3, 4):
    EP = sum((p_A(Y) * delta(Y) for Y in words("ACGT", L)), Q(0))
    EP2 = sum((p_A(Y) * delta(Y) ** 2 for Y in words("ACGT", L)), Q(0))
    EP3 = sum((p_A(Y) * delta(Y) ** 3 for Y in words("ACGT", L)), Q(0))
    if L == 1:
        V = EP2
    check("B E_P[delta]=0 L=%d" % L, EP == 0)
    check("B E_P[delta^2]=vL L=%d" % L, EP2 == V * L)
    for h in (L + 1, 2 * L, 3 * L + 2):
        S = "A" * (h - 1) + "C"
        E1 = sum((q_def(S, Y) * delta(Y) for Y in words("ACGT", L)), Q(0))
        E2 = sum((q_def(S, Y) * delta(Y) ** 2 for Y in words("ACGT", L)), Q(0))
        check("B E_h[delta]=vL/h L=%d h=%d" % (L, h), E1 == V * L / h)
        check("B E_h[delta^2] L=%d h=%d" % (L, h), E2 == V * L + EP3 / h)
        check("B variance positive L=%d h=%d" % (L, h), E2 - E1 * E1 > 0)


# --------------------------------------------------------------------------
# Block C: the profile shape, exact rational comparison
# --------------------------------------------------------------------------

def g_of(hist, h):
    return sum((c * d / (1 + d / h) for d, c in hist), Q(0))


def step_sign(hist, h):
    """Sign of f(h+1)-f(h) = sum c log(1+1/(h+d)) as the exact product."""
    prod = Q(1)
    total = 0
    for d, c in hist:
        assert c >= 0 and c == int(c)
        assert h + d > 0 and h + 1 + d > 0
        prod *= Q(h + 1 + d, h + d) ** int(c)
        total += int(c)
    prod *= Q(h, h + 1) ** total
    return (prod > 1) - (prod < 1)


HISTS = [
    [(Q(-56, 57), 2), (Q(0), 4), (Q(56), 3)],          # falling from the start
    [(Q(-56, 57), 4), (Q(0), 2), (Q(56), 1)],          # rises, then falls
    [(Q(-56, 57), 3), (Q(56, 57), 3), (Q(0), 1)],      # still rising on 2..39
]
for idx, hist in enumerate(HISTS):
    hs = list(range(2, 40))
    gs = [g_of(hist, h) for h in hs]
    check("C g nondecreasing hist %d" % idx,
          all(gs[j] <= gs[j + 1] for j in range(len(gs) - 1)))
    signs = [step_sign(hist, h) for h in range(2, 39)]
    check("C no flat step hist %d" % idx, 0 not in signs)
    first_down = signs.index(-1) if -1 in signs else len(signs)
    check("C rises then falls hist %d" % idx,
          all(s == 1 for s in signs[:first_down])
          and all(s == -1 for s in signs[first_down:]))
    root = next((h for h in hs if g_of(hist, h) >= 0), None)
    check("C agrees with the sign of g hist %d" % idx,
          root is None or abs(root - hs[first_down]) <= 1)


# --------------------------------------------------------------------------
# Block D: the uniform union bound
# --------------------------------------------------------------------------

L0 = 400
CB = Q(1, 52500)
CA = 2 ** 27

# |h-h0| <= h0/2 region: a b^2 (a+56L) <= (2 h0)(h0^2)(146/3 h0)
check("D chi-square denominator", 2 * 1 * Q(146, 3) == Q(292, 3))
check("D exponent denominator", 4 * 282 * Q(292, 3) == 109792)
C_A_EXP = CA * CB * V / (4 * 282 * Q(292, 3))
check("D c_A bracket", Q(1238, 1000) <= C_A_EXP <= Q(1239, 1000))
check("D a_I bracket at u=3", Q(371, 100) <= 3 * C_A_EXP <= Q(372, 100))

# two h at each distance d in the near region: e.g. h0=100, L=80, Hcap=200
NEAR = sum(1 for h in range(80, 201) if h != 100 and 2 * abs(h - 100) <= 100)
check("D two candidates per distance occur", NEAR > 50)


def exp_upper(x, terms=24):
    """Rigorous upper bound on e^{-x} for x >= 0.

    For x <= 80, e^{-x} = (e^{-y})^m with y = x/m <= 2 and m = ceil(x/2), and
    e^{y} >= sum_{k<=terms} y^k/k! gives e^{-x} <= (1/sum)^m.  For x > 80,
    x >= k LN2_HI with k = floor(x/LN2_HI) and LN2_HI >= ln 2, so
    e^{-x} <= 2^{-k}.
    """
    if x > 80:
        return Q(1, 2 ** int(x / LN2_HI))
    m = max(1, (x.numerator + 2 * x.denominator - 1) // (2 * x.denominator))
    y = x / m
    s = Q(1)
    term = Q(1)
    for i in range(1, terms + 1):
        term *= y / i
        s += term
    return (1 / s) ** m


def near_tail(a, horizon=40):
    """Upper bound on sum_{d>=1} e^{-a d^2} (d^2 >= 3d-2)."""
    total = Q(0)
    for d in range(1, horizon + 1):
        total += exp_upper(a * d * d)
    # sum_{d>horizon} e^{-a d^2} <= e^{-a(3 horizon+1)} / (1 - e^{-3a})
    k_rem = int(a * (3 * horizon + 1) / LN2_HI)
    k3 = int(3 * a / LN2_HI)
    assert k3 >= 2
    rem = Q(1, 2 ** k_rem) / (1 - Q(1, 2 ** k3))
    return total + rem


for u in (3, 4, 5, 10, 100):
    a = C_A_EXP * u
    t = near_tail(a)
    check("D one-sided near tail u=%d" % u, t <= Q(1, 2 ** u))
    check("D two-sided near tail u=%d" % u, 2 * t <= Q(1, 2 ** u))
check("D one-sided near tail at u=3 pinned",
      Q(24, 1000) <= near_tail(3 * C_A_EXP) <= Q(25, 1000))
check("D two-sided near tail at u=3 below 1/8",
      2 * near_tail(3 * C_A_EXP) < Q(1, 8))

# far region at the least promise n = C_A c_B u (6L/5)^4/L
N_MIN = CA * CB * 3 * Q(6 * L0, 5) ** 4 / L0


def floor_fourth_root(x):
    z = 0
    while Q(z + 1) ** 4 <= x:
        z += 1
    return z


HCAP_MIN = floor_fourth_root(N_MIN * L0 / 3)
check("D cap at the least promise below 4096", HCAP_MIN < 4096)
# exponent >= n V L/(309608 h0^2) = V u z^2/309608 with z = Hcap = (nL/u)^{1/4}
U3 = 3
EXP_WORST = V * U3 * Q(HCAP_MIN * HCAP_MIN) / 309608
check("D far product is past its decreasing point",
      Q(HCAP_MIN * HCAP_MIN) > Q(309608, 2 * V * U3))
FAR = HCAP_MIN * exp_upper(EXP_WORST)
check("D far region at the least promise", FAR <= Q(1, 2 ** U3))
check("D far region covers the count", FAR * 2 ** U3 <= Q(1, 1))
check("D near plus far total", 2 * near_tail(3 * C_A_EXP) + FAR <= Q(1, 8))
# the note's pinned far value is exponent/L at h0 = 6L/5; it is only a lower
# bound on the worst-case exponent because the coefficient it uses is smaller
FAR_PIN = V * CA * CB * U3 * Q(36, 25) * L0 / 309608
check("D note's far pin reproduced", Q(758) <= FAR_PIN <= Q(759))
check("D far pin is below the worst-case exponent", FAR_PIN <= EXP_WORST)

# --------------------------------------------------------------------------
# Block E: the cap
# --------------------------------------------------------------------------

check("E cap constant at least 1", CA * CB >= 1)
check("E cap constant pinned", Q(2555) <= CA * CB <= Q(2557))


# --------------------------------------------------------------------------
# Block F: the (n_A,n_C) cell law
# --------------------------------------------------------------------------

for L, h in ((2, 4), (3, 5)):
    S = "A" * (h - 1) + "C"
    for Y in words("ACGT", L):
        for Y2 in words("ACGT", L):
            if (Y.count("A"), Y.count("C")) == (Y2.count("A"), Y2.count("C")):
                check("F sufficiency L=%d h=%d %s %s" % (L, h, Y, Y2),
                      q_def(S, Y) == q_def(S, Y2))


def cell_law(S, L):
    law = {}
    for Y in words("ACGT", L):
        key = (Y.count("A"), Y.count("C"))
        law[key] = law.get(key, Q(0)) + q_def(S, Y)
    return law


def circular_classes(length):
    seen = set()
    out = []
    for w in words("ACGT", length):
        if w in seen:
            continue
        cls = {w[i:] + w[:i] for i in range(length)}
        seen |= cls
        out.append(w)
    return out


for L, h, top in ((2, 3, 5), (3, 4, 5)):
    base = cell_law("A" * (h - 1) + "C", L)
    for length in range(h, top + 1):
        for W in circular_classes(length):
            if cell_law(W, L) == base:
                m = W.count("C")
                check("F forcing L=%d len=%d W=%s" % (L, length, W),
                      set(W) <= {"A", "C"} and length == m * h and m >= 1)


def mean_second(S, L, letter):
    m1 = Q(0)
    m2 = Q(0)
    for Y in words("ACGT", L):
        q = q_def(S, Y)
        m1 += q * Y.count(letter)
        m2 += q * Y.count(letter) ** 2
    return m1, m2


m1a, m2a = mean_second("AAC", 2, "C")
m1b, m2b = mean_second("AAAACC", 2, "C")
m1c, m2c = mean_second("A" * 6 + "C" * 3, 2, "C")
check("F m=2 mean equal", m1a == m1b)
check("F m=2 second moment differs", m2a != m2b)
check("F m=3 mean equal too", m1a == m1c)
check("F m=3 second moment differs", m2a != m2c)

# the singleton own-length L-spectrum fibre of A^{h-1}C (small instances only;
# the L >= 400 statement is the audited import r2-open Theorem 2.2)
for L, h in ((2, 3), (2, 5), (3, 4)):
    S = "A" * (h - 1) + "C"
    spec = sorted("".join(S[(x + i) % h] for i in range(L)) for x in range(h))
    matches = 0
    for W in words("ACGT", h):
        if sorted("".join(W[(x + i) % h] for i in range(L)) for x in range(h)) == spec:
            matches += 1
            rot = any(W == S[i:] + S[:i] for i in range(h))
            check("F fibre member is a rotation L=%d h=%d W=%s" % (L, h, W), rot)
    check("F fibre nonempty L=%d h=%d" % (L, h), matches >= 1)


# --------------------------------------------------------------------------
# Block G: TV, chi-square and the pairwise constant
# --------------------------------------------------------------------------

for L, h, hp in ((2, 3, 4), (3, 4, 5), (3, 5, 7)):
    qh = {Y: q_def("A" * (h - 1) + "C", Y) for Y in words("ACGT", L)}
    qhp = {Y: q_def("A" * (hp - 1) + "C", Y) for Y in words("ACGT", L)}
    tv = sum((abs(qh[Y] - qhp[Y]) for Y in qh), Q(0)) / 2
    eabs = sum((p_A(Y) * abs(56 * Y.count("C") - Q(56, 57) * Y.count("A"))
                for Y in words("ACGT", L)), Q(0))
    check("G TV formula L=%d h=%d h'=%d" % (L, h, hp),
          tv == Q(abs(hp - h), 2 * h * hp) * eabs)
    chi = sum(((qh[Y] - qhp[Y]) ** 2 / qh[Y] for Y in qh), Q(0))
    echi = sum((p_A(Y) * delta(Y) ** 2 / (h + delta(Y)) for Y in words("ACGT", L)), Q(0))
    check("G chi-square formula L=%d h=%d h'=%d" % (L, h, hp),
          chi == Q((hp - h) ** 2, h * hp * hp) * echi)
    M = max(abs(Q(hp - h) * delta(Y) / (hp * (h + delta(Y))))
            for Y in words("ACGT", L))
    check("G M bound L=%d h=%d h'=%d" % (L, h, hp), M <= Q(56 * L, h - L))

LN2_LO = Q(693147, 1000000)
LN2_HI = Q(6931472, 10000000)
TV3 = 1 - Q(2, 8)
CPAIR = 4 * 282 * 3 * LN2_HI / (2 * TV3 * TV3)
check("G C_pair at u=3 pinned", Q(2084) <= CPAIR <= Q(2086))
check("G exponent at C_pair is at least u ln2",
      CPAIR * 2 * TV3 * TV3 / (4 * 282) >= 3 * LN2_LO)


# --------------------------------------------------------------------------
# Block H: the chi-square lower bound from the minimax separation
# --------------------------------------------------------------------------

def exp_lower(z, terms=12):
    """Rigorous lower bound on e^z from a Taylor partial sum."""
    return sum((z ** j / factorial(j) for j in range(terms + 1)), Q(0))


# at u = 3 the simplification chi^2 >= 2 tv^2/N* is justified:
# ln(1+4tv^2) >= 2tv^2  <=  e^{2tv^2} <= 1+4tv^2, proved by e^w <= (1-w/m)^-m
Z3 = 2 * TV3 * TV3
M_BOUND = 40
check("H u=3 chi-square step", (1 - Z3 / M_BOUND) ** (-M_BOUND) <= 1 + 4 * TV3 * TV3)
# at u = 4 it is not: e^{2tv^2} > 1+4tv^2 strictly
TV4 = 1 - Q(2, 16)
Z4 = 2 * TV4 * TV4
check("H u=4 chi-square step fails", exp_lower(Z4) > 1 + 4 * TV4 * TV4)


# --------------------------------------------------------------------------
# Block I: semantic mutations
# --------------------------------------------------------------------------

Y = "AC"
H = 5
WRONG = (Q(1, H) * MATCH ** Y.count("A") * CHANGE ** (2 - Y.count("A"))
         * ((H - 2) + Q(Y.count("A"), 57) + 58 * Y.count("C")
            + (2 - Y.count("A") - Y.count("C"))))
check("I closed-form mutation caught", q_closed(Y, H) != WRONG)

EP2 = sum((p_A(Y) * delta(Y) ** 2 for Y in words("ACGT", 2)), Q(0))
check("I wrong v caught", EP2 != Q(53) * 2 and EP2 == V * 2)

C_BAD = CA * CB * V / (4 * 562 * Q(292, 3))
check("I M=560 would fail the two-sided tail", 2 * near_tail(3 * C_BAD) > Q(1, 8))

L, h, hp = 3, 4, 5
qh = {Y: q_def("A" * (h - 1) + "C", Y) for Y in words("ACGT", L)}
qhp = {Y: q_def("A" * (hp - 1) + "C", Y) for Y in words("ACGT", L)}
chi = sum(((qh[Y] - qhp[Y]) ** 2 / qh[Y] for Y in qh), Q(0))
echi = sum((p_A(Y) * delta(Y) ** 2 / (h + delta(Y)) for Y in words("ACGT", L)), Q(0))
check("I wrong chi-square denominator caught",
      chi != Q((hp - h) ** 2, h * hp) * echi)

# --------------------------------------------------------------------------
# pin
# --------------------------------------------------------------------------

PINNED = 5082
TOTAL = len(CHECKS)
print("TOTAL CHECKS:", TOTAL)
if FAILED:
    print("FAILED CHECKS:", FAILED[:20])
    raise SystemExit(1)
if PINNED is not None:
    assert TOTAL == PINNED, (TOTAL, PINNED)
print("ALL AUDIT CHECKS PASSED")
