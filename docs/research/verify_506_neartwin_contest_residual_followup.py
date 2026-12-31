#!/usr/bin/env python3
"""Finite verifier for neartwin-contest-residual-followup-506.md.

Checks the two-block g0=1,k=1 candidate family obstruction:
  - explicit clean window-law difference D formula
  - clean D_B(p_S,p_g) small-B exact-Decimal identity
  - noisy read-law D_B(q_S,q_g) exact-enough float computation on small instances
  - fail-closed near-twin test: D_B(q_S,q_g) >= kappa*L/B^3 ? (witness must not pass)
  - R1/Gamma lower bound via A-count projection
  - target/B4 certificate violation from proved bounds

Scope: exactly epsilon=1/20. No closure claim.

Run:
  python3 -I docs/research/verify_506_neartwin_contest_residual_followup.py
  python3 -I docs/research/verify_506_neartwin_contest_residual_followup.py --mutate
"""
from __future__ import annotations

import math
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 80

MUTATE = "--mutate" in sys.argv

# Constants (scope lock)
EPS = Fraction(1, 20)
LAMBDA = Fraction(14, 15)
C_DEFAULT = 3 * 10**14
V5 = Fraction(45472, 855)
C_B_COEFF = math.log(2) / (684 * float(V5))
C_CB = C_DEFAULT * C_B_COEFF
KAPPA = 18.08 / C_CB
G0 = 0.0111 * C_DEFAULT
Q_LC = 4.2e-4 * C_DEFAULT
Q_B = 2.1e7
R2_THRESHOLD = 5.5e8

ALPH = "ACGT"
IDX = {c: i for i, c in enumerate(ALPH)}


def check(name, cond):
    if not cond:
        raise AssertionError(name)
    return 1


def k_channel():
    # K[y,x] = P(read y | source x)
    K = [[Fraction(0) for _ in range(4)] for _ in range(4)]
    for x in range(4):
        for y in range(4):
            K[y][x] = (LAMBDA + (Fraction(1) - LAMBDA) / 4) if x == y else ((Fraction(1) - LAMBDA) / 4)
    return K


K1 = k_channel()


def tensor_apply_prob(K, y_tuple, x_tuple):
    # probability of read y given source x
    p = Fraction(1, 1)
    for yi, xi in zip(y_tuple, x_tuple):
        p *= K[yi][xi]
    return p


def all_words(L):
    if L == 0:
        yield ()
        return
    for t in all_words(L - 1):
        for a in range(4):
            yield t + (a,)


def cyclic_windows(word, L):
    h = len(word)
    ww = word + word
    return [tuple(ww[i:i + L]) for i in range(h)]


def word_from_str(s):
    return tuple(IDX[c] for c in s)


def window_law(word, L):
    wins = cyclic_windows(word, L)
    h = len(wins)
    d = {}
    for w in wins:
        d[w] = d.get(w, Fraction(0)) + Fraction(1, h)
    return d


def read_law(p_w, L):
    # q(y) = sum_x K^{otimes L}(y|x) p_w(x)
    q = {}
    # enumerate source windows in support
    support = list(p_w.items())
    for y in all_words(L):
        s = Fraction(0)
        for x, px in support:
            s += tensor_apply_prob(K1, y, x) * px
        if s != 0:
            q[y] = s
    return q


def bhattacharyya(q1, q2):
    # BC = sum_y sqrt(q1(y)*q2(y))
    keys = set(q1) | set(q2)
    bc = 0.0
    for y in keys:
        a = float(q1.get(y, 0))
        b = float(q2.get(y, 0))
        if a > 0 and b > 0:
            bc += math.sqrt(a * b)
    # clamp for numeric safety
    bc = min(1.0, max(0.0, bc))
    return bc


def D_B(q1, q2):
    bc = bhattacharyya(q1, q2)
    if bc <= 0.0:
        return float('inf')
    return -math.log(bc)


def clean_DB_two_block(L, B):
    # exact Decimal for D_B(p_S,p_g) of the two-block family
    # p=B/2, q=B/2-1, h=B-1, h'=B-3
    p = B // 2
    q = B // 2 - 1
    h = p + q
    hp = p + q - 2
    # BC = (sqrt((p-L+1)(p-L)) + sqrt((q-L+1)(q-L)) + 2(L-1)) / sqrt(h*h')
    a = Decimal((p - L + 1) * (p - L))
    b = Decimal((q - L + 1) * (q - L))
    num = a.sqrt() + b.sqrt() + Decimal(2 * (L - 1))
    den = (Decimal(h) * Decimal(hp)).sqrt()
    bc = num / den
    # D_B = -ln(bc)
    # use high precision ln via Decimal
    return float(-bc.ln()), float(bc)


def make_two_block(B):
    # returns S,g as tuples of alphabet indices
    assert B % 2 == 0
    p = B // 2
    q = B // 2 - 1
    pp = B // 2 - 1
    qp = B // 2 - 2
    A, Cc = IDX['A'], IDX['C']
    S = (A,) * p + (Cc,) * q
    g = (A,) * pp + (Cc,) * qp
    assert len(S) == B - 1
    assert len(g) == B - 3
    return S, g


def count_letter(window, letter_idx):
    return sum(1 for x in window if x == letter_idx)




def check_constants():
    checks = 0
    checks += check("kappa bracket low", KAPPA > 3.16e-9)
    checks += check("kappa bracket high", KAPPA < 3.17e-9)
    checks += check("G0", abs(G0 - 3.33e12) < 1.0)
    checks += check("Q_LC", abs(Q_LC - 1.26e11) < 1.0)
    checks += check("Q_B", Q_B == 2.1e7)
    checks += check("R2 threshold", R2_THRESHOLD == 5.5e8)
    checks += check("lambda", LAMBDA == Fraction(14, 15))
    checks += check("cB bracket", 1.9e-5 < C_B_COEFF < 1.91e-5)
    checks += check("C*cB bracket", 5.71e9 < C_CB < 5.72e9)
    return checks


def check_d_formula():
    """Check explicit D formula for the two-block family."""
    checks = 0
    for B in [10, 12, 20, 50, 100]:
        for L in [2, 3, 4, 5, min(8, B // 2 - 2)]:
            if L < 2 or L > B // 2 - 2:
                continue
            S, g = make_two_block(B)
            pS = window_law(S, L)
            pg = window_law(g, L)
            h = len(S)
            hp = len(g)
            lcm = h * hp
            # build expected D
            Awin = tuple([IDX['A']] * L)
            Cwin = tuple([IDX['C']] * L)
            expected = {Awin: Fraction(2 * L - 3, lcm), Cwin: Fraction(2 * L - 1, lcm)}
            for r in range(1, L):
                w1 = tuple([IDX['A']] * r + [IDX['C']] * (L - r))
                w2 = tuple([IDX['C']] * r + [IDX['A']] * (L - r))
                expected[w1] = expected.get(w1, Fraction(0)) + Fraction(-2, lcm)
                expected[w2] = expected.get(w2, Fraction(0)) + Fraction(-2, lcm)
            # compare
            keys = set(pS) | set(pg) | set(expected)
            for k in keys:
                got = pS.get(k, Fraction(0)) - pg.get(k, Fraction(0))
                exp = expected.get(k, Fraction(0))
                checks += check(f"D formula B={B} L={L} key={k}", got == exp)
            # TV
            tv = sum(abs(pS.get(k, Fraction(0)) - pg.get(k, Fraction(0))) for k in keys) / 2
            checks += check(f"TV formula B={B} L={L}", tv == Fraction(4 * L - 4, lcm))
    return checks


def check_clean_db_identity():
    """Clean D_B(p_S,p_g) * B^3 / L -> (L-1)/L for the two-block family (small-B Decimal)."""
    checks = 0
    # small B values where L is moderate
    for L in [3, 5, 8]:
        vals = []
        target = (L - 1) / L
        for B in [200, 400, 800, 1600, 3200, 6400]:
            if L > B // 2 - 2:
                continue
            db, bc = clean_DB_two_block(L, B)
            ratio = db * (B ** 3) / L
            vals.append((B, ratio, db))
            checks += check(f"clean DB ratio positive B={B} L={L}", ratio > 0)
        # should approach (L-1)/L
        if len(vals) >= 2:
            checks += check(f"clean DB ratio close L={L}", abs(vals[-1][1] - target) < 0.02)
            checks += check(f"clean DB ratio trend L={L}", abs(vals[-1][1] - target) <= abs(vals[0][1] - target) + 1e-9)
    # exact asymptotic sanity: for very large B, ratio ~ (L-1)/L
    db, _ = clean_DB_two_block(10, 10**6)
    ratio = db * ((10**6) ** 3) / 10
    checks += check("clean DB ratio B=10^6 L=10", abs(ratio - 0.9) < 0.01)
    # This means clean D_B is ~(L-1)/B^3, which is ABOVE the near-twin threshold kappa*L/B^3
    # by factor (L-1)/(kappa*L) ~ 1/kappa for large L.
    checks += check("clean above near-twin factor", ((10 - 1) / 10) / KAPPA > 2.8e8)
    return checks


def noisy_read_law_float(word, L):
    """Return q(y) as float dict over all reads y (including zeros omitted)."""
    p = window_law(word, L)
    support = list(p.items())
    q = {}
    # Precompute K row/col as floats
    Kf = [[float(K1[i][j]) for j in range(4)] for i in range(4)]
    for y in all_words(L):
        s = 0.0
        for x, px in support:
            prob = float(px)
            for yi, xi in zip(y, x):
                prob *= Kf[yi][xi]
                if prob == 0.0:
                    break
            if prob != 0.0:
                s += prob
        if s > 0.0:
            q[y] = s
    return q


def D_B_float(q1, q2):
    keys = set(q1) | set(q2)
    bc = 0.0
    for y in keys:
        a = q1.get(y, 0.0)
        b = q2.get(y, 0.0)
        if a > 0.0 and b > 0.0:
            bc += math.sqrt(a * b)
    bc = min(1.0, max(0.0, bc))
    if bc <= 0.0:
        return float('inf'), bc
    return -math.log(bc), bc


def TV_float(q1, q2):
    keys = set(q1) | set(q2)
    return 0.5 * sum(abs(q1.get(y, 0.0) - q2.get(y, 0.0)) for y in keys)


def acount_marginal(q, L):
    # distribution of number of A's
    m = [0.0] * (L + 1)
    for y, prob in q.items():
        m[count_letter(y, IDX['A'])] += prob
    return m


def check_noisy_family():
    """Exact-enough noisy D_B for small two-block instances: fail-closed near-twin test."""
    checks = 0
    rows = []
    # Small instances where 4^L is cheap
    for L in [2, 3, 4, 5, 6]:
        for B in range(max(2 * L + 4, L + 4), max(2 * L + 4, L + 4) + 12, 2):
            # ensure valid two-block parameters
            p = B // 2
            qlen = B // 2 - 1
            if p < L or qlen < L:
                continue
            S, g = make_two_block(B)
            pS = window_law(S, L)
            pg = window_law(g, L)
            qS = noisy_read_law_float(S, L)
            qg = noisy_read_law_float(g, L)
            db, bc = D_B_float(qS, qg)
            db_clean, _ = clean_DB_two_block(L, B)
            tv = TV_float(qS, qg)
            # A-count projection
            mS = acount_marginal(qS, L)
            mg = acount_marginal(qg, L)
            tv_a = 0.5 * sum(abs(mS[i] - mg[i]) for i in range(L + 1))
            db_a_lower = 0.5 * tv_a * tv_a  # Le Cam: D_B >= TV^2/2
            lcm = len(S) * len(g)
            neartwin_threshold = KAPPA * L / (B ** 3)
            # checks
            checks += check(f"BC in (0,1) B={B} L={L}", 0.0 < bc < 1.0)
            checks += check(f"DB positive B={B} L={L}", db > 0.0)
            checks += check(f"DB <= clean DB B={B} L={L}", db <= db_clean + 1e-9)
            checks += check(f"DB >= A-count TV^2/2 B={B} L={L}", db + 1e-9 >= db_a_lower)
            checks += check(f"not near-twin B={B} L={L}", db > neartwin_threshold)
            # R1-style Gamma
            Gamma = db * (lcm ** 2)
            checks += check(f"Gamma positive B={B} L={L}", Gamma > 0)
            rows.append((L, B, db, db_clean, neartwin_threshold, Gamma, tv_a))
    checks += check("some rows", len(rows) >= 10)
    # also verify the obstruction: threshold is much smaller than actual for these instances
    for L, B, db, db_clean, thr, Gamma, tv_a in rows:
        checks += check(f"gap factor > 1 B={B} L={L}", db / thr > 1.0)
    return checks, rows


def check_target_violation():
    """For the spreadnext candidate parameters, target/B4 violated by proved bounds."""
    checks = 0
    L = 10**9
    B = 2**20000  # symbolic; use log/asymptotic arithmetic
    # lcm = (B-1)(B-3)
    # B4 form: (1+beta)(lcm/B^2)^2 <= Q_B. beta > 2.1e7
    # (lcm/B^2)^2 = ((1-1/B)(1-3/B))^2 > (1-4/B)^2 > 1 - 8/B
    # so left >= (1+2.1e7)*(1-8/B) > 2.1e7 = Q_B for huge B
    B_sym = 2**20000
    lcm_over_B2_sq = ((1 - Fraction(1, B_sym)) * (1 - Fraction(3, B_sym))) ** 2
    checks += check("B4 factor close to 1", lcm_over_B2_sq > Fraction(10**1000 - 1, 10**1000))
    checks += check("B4 violated symbolically", (1 + 2.1e7) * float(lcm_over_B2_sq) > Q_B)
    # two-point: (1+beta)*Gamma >= (1+2.1e7)*1.5488e18 > Q_LC*L
    Gamma_lower = 1.5488e18
    checks += check("two-point violated", (1 + 2.1e7) * Gamma_lower > Q_LC * L)
    # R1 satisfied
    checks += check("R1 satisfied", Gamma_lower > G0)
    # but near-twin threshold is kappa*L/B^3 which is astronomically small (not decided)
    # clean DB is ~L/B^3, above threshold by factor 1/kappa
    checks += check("clean above threshold factor", (1.0 / KAPPA) > 3e8)
    return checks


def mutation():
    # A wrong claim: the two-block family is a near-twin for small instances.
    # This should fail because actual noisy D_B is far above kappa*L/B^3.
    L, B = 4, 12
    S, g = make_two_block(B)
    qS = noisy_read_law_float(S, L)
    qg = noisy_read_law_float(g, L)
    db, _ = D_B_float(qS, qg)
    thr = KAPPA * L / (B ** 3)
    # Mutated (wrong) assertion:
    assert db < thr, "mutation: family would be near-twin (this should not hold)"


def main():
    if MUTATE:
        try:
            mutation()
        except AssertionError:
            print("MUTATION FAIL")
            return 1
        print("MUTATION UNCAUGHT")
        return 2

    checks = 0
    checks += check_constants()
    checks += check_d_formula()
    checks += check_clean_db_identity()
    noisy_checks, rows = check_noisy_family()
    checks += noisy_checks
    checks += check_target_violation()

    print(f"OK: {checks} checks passed")
    print(f"noisy rows: {len(rows)}")
    # print a small table for the note
    print("L B D_B(q_S,q_g) D_B(p_S,p_g) kappa*L/B^3 ratio=D_B/(kappa*L/B^3) Gamma")
    for L, B, db, db_clean, thr, Gamma, tv_a in rows[:12]:
        print(f"{L} {B} {db:.6e} {db_clean:.6e} {thr:.6e} {db/thr:.3e} {Gamma:.6e}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
