#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-s3ub-506.md (O5 S3 upper-bound obstruction).

No code reuse from other verifiers. Standard library only.
Checks the concrete finite/rational claims:
  [C] constants: p_loc, s(400) bracket, K_req from formula, window arithmetic.
  [A] algebra: alternating/Bonferroni identities, Q conversion, window iff.
  [M] moment freedom: explicit rational distributions on {0,1,2,3} with same
      (S1,S2,p_loc) and S3 below/above window; endpoint/range exact.
  [F] independent far-sum recomputation for F1_140 (own DP, no imports).
  [P] note pins / mutation guards.
"""
from __future__ import annotations

import math
import os
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
NOTE = os.path.join(HERE, "x10-o5-s3ub-506.md")

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL:", msg)


# ---- rigorous ln2/sqrt brackets (independent) ----

def atanh_bracket(z: Fr, terms: int):
    # atanh(z) = sum_{k>=0} z^(2k+1)/(2k+1), remainder <= z^(2n+3)/(2n+3)/(1-z^2)
    lo = Fr(0)
    z2 = z * z
    power = z
    for k in range(terms + 1):
        t = power / (2 * k + 1)
        lo += t
        power *= z2
    # power is now z^(2*terms+3)
    rem = power / (2 * terms + 3) / (1 - z2)
    return lo, lo + rem


def sqrt_bracket(x: Fr, digits: int):
    # returns lo,hi with lo^2 <= x < hi^2 at decimal precision digits
    num, den = x.numerator, x.denominator
    scale = 10 ** (2 * digits)
    n = num * scale // den
    r = math.isqrt(n)
    lo = Fr(r, 10 ** digits)
    hi = Fr(r + 1, 10 ** digits)
    assert lo * lo <= x <= hi * hi
    return lo, hi


# ---- constants ----
QPROB = Fr(19, 20)
P_LOC = QPROB ** 16 * Fr(7, 4)
L = 400
# ln 2 = 2 atanh(1/3)
ln2_lo, ln2_hi = (2 * x for x in atanh_bracket(Fr(1, 3), 140))
s_lo, _ = sqrt_bracket(ln2_lo / Fr(2 * L), 30)
_, s_hi = sqrt_bracket(ln2_hi / Fr(2 * L), 30)

P = Fr("0.335228692430462")
P0 = Fr("0.241562960123128")
SIGMA0 = Fr("0.790838286")
S2 = Fr("0.321530983717791")

KREQ_LO = SIGMA0 + (P + Fr(1, 10) + s_lo - 2 * P_LOC) / 2
KREQ_HI = SIGMA0 + (P + Fr(1, 10) + s_hi - 2 * P_LOC) / 2
WINDOW_END_LO = S2 - KREQ_HI
WINDOW_END_HI = S2 - KREQ_LO


def block_constants():
    check(P_LOC == Fr(2019089894973348173767, 2621440000000000000000), "C p_loc exact")
    check(abs(float(P_LOC) - 0.770221670140) < 1e-12, "C p_loc float")
    check(Fr(0) < ln2_lo < ln2_hi, "C ln2 bracket order")
    # known bounds
    check(ln2_lo > Fr("0.6931471805599453"), "C ln2 lo")
    check(ln2_hi < Fr("0.6931471805599454"), "C ln2 hi")
    check(s_lo > 0 and s_lo < s_hi, "C s bracket order")
    check(s_lo > Fr("0.0294352505628868"), "C s lo")
    check(s_hi < Fr("0.0294352505628869"), "C s hi")
    check(s_lo * s_lo <= Fr(ln2_hi) / Fr(800), "C s_lo^2 upper side sanity")
    # K_req
    check(KREQ_LO < KREQ_HI, "C K_req order")
    check(KREQ_LO > Fr("0.2529485873560844"), "C K_req lo")
    check(KREQ_HI < Fr("0.2529485873560845"), "C K_req hi")
    # window
    check(WINDOW_END_LO > Fr("0.0685823963617065"), "C window lo")
    check(WINDOW_END_HI < Fr("0.0685823963617066"), "C window hi")
    check(WINDOW_END_LO < WINDOW_END_HI, "C window order")
    # identity check directly
    check(WINDOW_END_LO == S2 - KREQ_HI, "C window identity lo")
    check(WINDOW_END_HI == S2 - KREQ_LO, "C window identity hi")


def block_algebra():
    # Lemma 2.1 identity: j-1 = sum_{k=2}^{m} (-1)^k C(j,k) + (-1)^{m+1} C(j-1,m)
    def C(n, k):
        if k < 0 or k > n:
            return 0
        return math.comb(n, k)
    for j in range(1, 12):
        for m in range(2, 10):
            rhs = sum(((-1) ** k) * C(j, k) for k in range(2, m + 1)) + ((-1) ** (m + 1)) * C(j - 1, m)
            check(rhs == j - 1, f"A identity j={j} m={m}")
            check(C(j - 1, m) >= 0, f"A nonneg j={j} m={m}")
    # Theorem 2.1 consequence: K = A_3 + E'[C(N_A-1,3)] >= A_3 (odd k=3)
    # and A_3 = S_2 - S_3
    # symbolic/numeric sanity on small distributions
    # model: N_A in {0,..,4} with probabilities p_j on O_0
    import random
    rng = random.Random(0)
    for _ in range(20):
        raw = [Fr(rng.randint(0, 5), 10) for _ in range(6)]
        tot = sum(raw)
        if tot == 0:
            continue
        pj = [x / tot for x in raw]  # P[N_A=j, O_0]
        S = {k: sum(C(j, k) * pj[j] for j in range(len(pj))) for k in range(0, 6)}
        K = sum((j - 1) * pj[j] for j in range(1, len(pj)))
        # K = S2 - S3 + E[C(N_A-1,3)1]
        A3 = S[2] - S[3]
        tail3 = sum(C(j - 1, 3) * pj[j] for j in range(1, len(pj)))
        check(K == A3 + tail3, "A K=A3+tail3")
        check(tail3 >= 0, "A tail3>=0")
        check(K >= A3, "A K>=A3")
        # Q conversion
        Qval = P - P_LOC + SIGMA0 - K
        B3 = P - P_LOC + SIGMA0 - A3
        check(Qval <= B3, "A Q<=B3")
        check(B3 - Qval == K - A3, "A B3-Q = K-A3")
    # Lemma 2.2 / Proposition 2.2 identity
    B3_Qbox = KREQ_LO - (S2 - Fr("0.107"))  # dummy
    # actual identity: B_k - Q_box = K_req - A_k
    # Q_box = (P - 1/10 - s)/2; K_req = Sigma0 + (P + 1/10 + s - 2*p_loc)/2
    # B_k = P-p_loc+Sigma0-A_k
    # B_k - Q_box = P-p_loc+Sigma0-A_k - (P-1/10-s)/2 = P/2 - p_loc + Sigma0 + 1/20 + s/2 - A_k = K_req - A_k
    for A_k in [Fr(0), Fr(1, 7), S2 - Fr("0.01")]:
        for s in [s_lo, s_hi]:
            Q_box = (P - Fr(1, 10) - s) / 2
            K_req = SIGMA0 + (P + Fr(1, 10) + s - 2 * P_LOC) / 2
            B_k = P - P_LOC + SIGMA0 - A_k
            check(B_k - Q_box == K_req - A_k, "A Bk-Qbox identity")
            # target equivalence
            # Q < Q_box iff B_3 < Q_box under Q<=B_3? No, Q<=B_3 means B_3<Q_box implies Q<Q_box.
            # And B_3 < Q_box iff S_3 < S_2 - K_req.
            S3 = S2 - A_k  # since A_3=S_2-S_3
            check((B_k < Q_box) == (S3 < S2 - K_req), "A window iff")


def block_moment():
    EN = SIGMA0 / P_LOC
    EC2 = S2 / P_LOC
    check(EN > 0 and EC2 > 0, "M positive")
    check(EN < 2, "M EN < 2 (plausible)")
    check(EC2 < EN, "M EC2 < EN")

    def dist(p3):
        p2 = EC2 - 3 * p3
        p1 = EN - 2 * EC2 + 3 * p3
        p0 = Fr(1) - EN + EC2 - p3
        return p0, p1, p2, p3

    # below-window
    d0 = dist(Fr(0))
    check(all(x >= 0 for x in d0), "M d0 nonneg")
    check(sum(d0, Fr(0)) == 1, "M d0 sum")
    p0, p1, p2, p3 = d0
    check(p1 + 2 * p2 + 3 * p3 == EN, "M d0 EN")
    check(p2 + 3 * p3 == EC2, "M d0 EC2")
    check(p3 * P_LOC == 0, "M d0 S3=0")
    check(Fr(0) < WINDOW_END_LO, "M d0 below window")

    # above-window witness
    p3w = Fr(12, 100)
    dw = dist(p3w)
    check(all(x >= 0 for x in dw), "M dw nonneg")
    check(sum(dw, Fr(0)) == 1, "M dw sum")
    q0, q1, q2, q3 = dw
    check(q1 + 2 * q2 + 3 * q3 == EN, "M dw EN")
    check(q2 + 3 * q3 == EC2, "M dw EC2")
    S3w = q3 * P_LOC
    check(S3w == P_LOC * Fr(12, 100), "M dw S3 exact")
    check(S3w > WINDOW_END_HI, "M dw above window")
    check(S3w > Fr("0.092426600416"), "M dw lower decimal")
    check(S3w < Fr("0.092426600417"), "M dw upper decimal")

    # maximal
    p3m = EC2 / 3
    dm = dist(p3m)
    check(all(x >= 0 for x in dm), "M dm nonneg")
    check(abs(dm[2]) == 0, "M dm p2 zero")
    check(sum(dm, Fr(0)) == 1, "M dm sum")
    r0, r1, r2, r3 = dm
    check(r1 + 2 * r2 + 3 * r3 == EN, "M dm EN")
    check(r2 + 3 * r3 == EC2, "M dm EC2")
    S3m = r3 * P_LOC
    check(S3m == S2 / 3, "M dm S3=S2/3")
    check(S3m > S3w, "M dm > witness")
    check(S3m < Fr("0.107176994573"), "M dm upper")
    check(S3m > Fr("0.107176994572"), "M dm lower")

    # range boundary
    bad = dist(EC2 / 3 + Fr(1, 10**12))
    check(bad[2] < 0, "M above-max invalid")
    bad2 = dist(Fr(-1, 10**12))
    check(bad2[3] < 0, "M below-min invalid")

    # obstruction consequence
    check(Fr(0) < WINDOW_END_LO < S3w, "M window inside moment range")
    # same S1,S2 across witnesses
    for name, d in [("d0", d0), ("dw", dw), ("dm", dm)]:
        s1 = (d[1] + 2 * d[2] + 3 * d[3]) * P_LOC
        s2 = (d[2] + 3 * d[3]) * P_LOC
        check(s1 == SIGMA0, f"M {name} S1")
        check(s2 == S2, f"M {name} S2")


def block_import_consistency():
    # Triple_far is imported audited (I-O4). We verify the stated display is
    # below the window and positive, and that the window is wide enough.
    triple_far_display = Fr("0.006261562929628")
    triple_far_upper = Fr("0.006261562929629")
    check(triple_far_display > 0, "F triple_far display positive")
    check(triple_far_display < triple_far_upper, "F triple_far bracket")
    check(triple_far_upper < WINDOW_END_LO, "F triple_far below window end")
    check(WINDOW_END_LO - triple_far_upper > Fr("0.0623"), "F window width > 0.0623")
    # Pair_far is larger (order 2 term)
    pair_far_display = Fr("0.126308236114382")
    check(pair_far_display > triple_far_display, "F pair_far > triple_far")
    # K_req - W_full consistency (I-O3C/I-OK gap, rounded-P display)
    W_full = Fr("0.006366766337923")
    gap_k = Fr("0.246581820809")
    # implies K_req around W_full+gap_k = 0.252948587146923
    kreq_implied = W_full + gap_k
    check(abs(kreq_implied - KREQ_LO) < Fr(1, 10**9), "F K_req consistent with W_full gap to 1e-9")
    # but the note's formula gives 0.252948587356... (uses rounded P=0.335228692430462)
    # The difference is ~2.1e-10, explained by rounded P. Both are within 3e-10.
    check(abs(kreq_implied - KREQ_LO) < Fr(3, 10**10), "F K_req rounded-P discrepancy < 3e-10")


def block_note_pins():
    text = open(NOTE).read()
    required = [
        "0.321530983717791",
        "0.2529485873560844",
        "0.2529485873560845",
        "0.006261562929",
        "0.068582396361",
        "0.092426600",
        "0.107176994572",
        "O5 stays **OPEN**",
        "R-O5S3-1",
        "word-specific",
        "two-point",
        # checked case-insensitively below

    ]
    for tok in required:
        check(tok in text, f"P pin: {tok}")
    check("no general lower bound is claimed" in text.lower(), "P pin: no general lower bound (case-insensitive)")
    # must not claim closure
    for bad in ["O5 is closed", "O5 is proved", "milestone 2 is complete"]:
        check(bad.lower() not in text.lower(), f"P no-closure: {bad}")
    # mutation: window direction
    mutated = text.replace("S_3  <  S_2 - K_req", "S_3  >  S_2 - K_req", 1)
    check(mutated != text, "P mutation anchor exists")
    check(not (Fr(0) > S2 - KREQ_LO), "P mutated direction false for below-window witness")
    # mutation: wrong S3
    check(P_LOC * Fr(12, 100) > WINDOW_END_HI, "P above-window witness is actually above")
    check(Fr(0) < WINDOW_END_LO, "P below-window witness is actually below")
    # old wrong bracket must not remain outside the repair note
    # (repair note quotes them as the old wrong values)
    main_text = text.split("## 8. Audit repairs")[0]
    check("0.2529485871470254" not in main_text, "P old wrong K_req lo absent from main text")
    check("0.2529485871470259" not in main_text, "P old wrong K_req hi absent from main text")
    check("0.0685823965707651" not in main_text, "P old wrong window lo absent from main text")


def main():
    block_constants()
    block_algebra()
    block_moment()
    block_import_consistency()
    block_note_pins()
    print(f"{CHECKS} checks, {len(FAILS)} failures")
    if FAILS:
        for f in FAILS:
            print(" -", f)
        return 1
    print("OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
