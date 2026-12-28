#!/usr/bin/env python3
"""Verifier for session-constants-rows-506.md (stdlib only).

Checks arithmetic/explicit bounds extracted for the session-44/45/46-related
rows of list-completeness-map-506.md and the K_M bound from
tournament-bgl-506.md Lemma M.  No new mathematics and no closure claim.
"""
from __future__ import annotations

import math


def check(name: str, cond: bool) -> None:
    if not cond:
        raise SystemExit(f"FAIL: {name}")
    print(f"ok: {name}")


def ceil_log2(n: int) -> int:
    # ceil(log2(n)) for integer n>=2
    return (n - 1).bit_length()


def C_Q(Q: int) -> int:
    R = 2 ** (Q * Q)
    return 8 * Q * Q * R * R * (Q + 10 + ceil_log2(128 * Q * Q * 4 ** (Q * Q)))


def A_Q(Q: int) -> int:
    C = C_Q(Q)
    return 16 + ceil_log2(C + 1)


def main() -> None:
    # Common 5% channel constants (separated-length §0, bounded-ambiguity-length §2)
    eps = 1 / 20
    p0 = 29 / 300
    lam = 14 / 15
    check("p0", abs(p0 - eps * (1 + lam)) < 1e-15)
    check("p0+lambda^2", abs((p0 + lam * lam) - 871 / 900) < 1e-15)
    check("5lambda^2-lambda", abs((5 * lam * lam - lam) - 154 / 45) < 1e-15)
    for Q in range(1, 20):
        check(f"12(Q+1)lambda^2-lambda>8Q+7 Q={Q}", 12 * (Q + 1) * lam * lam - lam > 8 * Q + 7)

    # Row 1: R0 bounded rotation ambiguity (bounded-rotation-ambiguity-506.md §0,§1,§5)
    check("R1_formula", 2 ** (1 * 1) == 2)
    check("R2_formula", 2 ** (2 * 2) == 16)
    c1 = C_Q(1)
    c2 = C_Q(2)
    check("C1", c1 == 640)
    check("A1", A_Q(1) == 26)
    check("C2", c2 == 237568)
    check("A2", A_Q(2) == 34)
    cq1 = 3 * 10**8 * (c1 + 1)
    cq2 = 3 * 10**8 * (c2 + 1)
    check("cq1", cq1 == 192_300_000_000)
    check("cq2", cq2 == 71_270_700_000_000)
    # C_2 arithmetic decomposition from note
    check("C2_decomp", 8 * 4 * 256 * (12 + ceil_log2(128 * 4 * 256)) == 237568)
    check("C2_inner", ceil_log2(128 * 4 * 256) == 17)
    # map displays 7.13 x 10^13
    check("cq2_display", abs(cq2 / 1e13 - 7.12707) < 0.01)

    # Sanity for Q<=6 table (explicit values used elsewhere)
    expected = {
        1: (2, 640, 26),
        2: (16, 237568, 34),
        3: (512, 792723456, 46),
        4: (65536, 31336081391616, 61),
        5: (33554432, 17338858565376409600, 80),
        6: (68719476736, 137364196253712239975989248, 103),
    }
    for Q, (R, C, A) in expected.items():
        check(f"RQ_{Q}", 2 ** (Q * Q) == R)
        check(f"CQ_{Q}", C_Q(Q) == C)
        check(f"AQ_{Q}", A_Q(Q) == A)

    # Row 2: separated length certificate (separated-length-certificate-506.md §0-§4)
    # C_1: n >= 32 L (t+2+b), t>=3,b>=1 => t+2+b <= 2(t+b)
    check("C1_factor", all(t + 2 + b <= 2 * (t + b) for t in range(3, 200) for b in range(1, 200)))
    check("C1_value", 32 * 2 == 64)

    # C_2: n >= 2*(m+1)*g, m=2^18*L^3, g=t+2 <= 5t/3
    m_coeff = 2**18
    check("m_coeff", m_coeff == 262144)
    # 2*(2^18+1)*(5/3) = 10/3*262145 = 873816.66...
    c2_coeff = 10 * (m_coeff + 1) / 3
    check("C2_coeff_upper", c2_coeff <= 873817)
    check("C2_coeff_value", math.ceil(c2_coeff) == 873817)
    # actual guard: n1 >= (m+1)g and n2 >= 97*h*(t+2+b_h); n>=2*(m+1)g is sufficient
    ok = True
    for L in range(2, 300):
        for t in [3, 4, 16, 63, 1024]:
            m = m_coeff * L**3
            g = t + 2
            n = 2 * (m + 1) * g
            n1 = n // 2
            n2 = n - n1
            h = min(2 * L - 1, (6 * L - 1) // 5)
            b_h = ceil_log2(h)
            if not (n1 >= (m + 1) * g and n2 >= 97 * h * (t + 2 + b_h)):
                ok = False
    check("sep_explicit_C2_range", ok)
    # explicit inequality n >= 2*(m+1)*g is covered by C2*L^3*t
    check("sep_C2_bound_all", all(2 * (2**18 + 1) * (t + 2) <= 873817 * t for t in range(3, 1000)))

    # Raw-completeness conversion for separated row
    v5 = 45472 / 855
    cB = math.log(2) / (684 * v5)
    check("cB_value", 1.9e-5 < cB < 1.91e-5)
    check("sep_cq_over_cB", 873817 / cB < 4.6e10)
    check("sep_cq_over_cB_lower", 873817 / cB > 4.5e10)
    check("map_placeholder_2^20", 2**20 == 1048576)

    # Row 3: bounded-ambiguity length certificate
    for Q in range(1, 7):
        Cq = 2**28 * (Q + 1) ** 2
        check(f"bal_CQ_formula_Q{Q}", Cq == (2**28) * ((Q + 1) ** 2))
        # Chebyshev union constant: 2^17*(Q+1)^2/C_Q = 2^-11
        check(f"bal_chebyshev_Q{Q}", 2**17 * (Q + 1) ** 2 / Cq == 2**-11)
        check(f"bal_chebyshev_le_1_64_Q{Q}", 2**17 * (Q + 1) ** 2 / Cq <= 1 / 64)
    check("bal_C6", 2**28 * 7**2 == 13_153_337_344)
    check("bal_C6_coeff", math.ceil(10 * (13_153_337_344 + 1) / 3) == 43_844_457_817)
    # general budget inequality
    check("bal_budget_general", all(2 * (2**28 * (Q + 1) ** 2 + 1) * (t + 2) <= math.ceil(10 * (2**28 * (Q + 1) ** 2 + 1) / 3) * t
                                     for Q in range(1, 7) for t in range(3, 200)))

    # Row 4: gap-elimination markers
    R = 8
    u_denom_L = 16  # u = 1/(16L)
    # m_j = ceil(2*R^2/u^2)*(t+j+8) = 2*64*256*L^2*(t+j+8)
    sel_coeff = 2 * R**2 * (u_denom_L**2)
    check("gap_sel_coeff", sel_coeff == 32768)
    V = 90 * R**2 + 100
    check("gap_V", V == 5860)
    m_cert = 2**14 * V
    check("gap_m_cert", m_cert == 96_010_240)
    R4 = 16
    m_rec_coeff = 512 * R4**2
    check("gap_m_rec_coeff", m_rec_coeff == 131072)

    # S_cert bound
    check("gap_Scert_formula", m_cert * 7 / 3 == 224_023_893 + 1/3)  # (1+4/3)=7/3
    check("gap_Scert_bound", 96_010_240 * 7 / 3 < 2.5e8)
    check("gap_Scert_all_t", all(m_cert * (t + 4) <= 224_023_894 * t for t in range(3, 1000)))

    # selection + recovery lower order bound (conservative)
    worst = 0.0
    for L in range(2, 500):
        s_max = (9 * L) // 10
        K = 4 + 16 * s_max + 64 * s_max * (s_max - 1) // 2
        J = ceil_log2(K)
        for t in [3, 10, 100]:
            S_sel = 32768 * L**2 * J * (t + J + 7)
            S_rec = 131072 * L**2 * (t + ceil_log2(8 * L) + 8)
            ratio = (S_sel + S_rec) / (L**3 * t)
            if ratio > worst:
                worst = ratio
    check("gap_sel_rec_ratio_bound", worst <= 737280)
    # total
    check("gap_total_C", 224_023_894 + 737280 <= 225_000_000)

    # K_M bound
    def Tm(h: int) -> int:
        return (8 * h * (ceil_log2(h) + 3) + 32) * (2 * h**3 + 5 * h**2) + 10 * h**3

    # finite range ratio
    max_ratio = 0.0
    for h in range(2, 20001):
        r = Tm(h) / h**4
        if r > max_ratio:
            max_ratio = r
    check("KM_ratio_2_20000", max_ratio <= 289)
    check("KM_ratio_2_20000_value", 288.0 < max_ratio < 288.1)

    # coarse formula bound
    bad = []
    for h in range(2, 200001):
        if Tm(h) / h**4 > max(289, 16 * ceil_log2(h) + 96):
            bad.append(h)
    check("KM_log_bound_200k", len(bad) == 0)

    # spot checks for formula structure
    h = 2
    need = 2 * h + h * ceil_log2(h) + 1
    check("KM_need_h2", need == 2 * 2 + 2 * 1 + 1)
    X = 12 * h * (ceil_log2(h) + 3) + 64
    check("KM_X_h2", X == 12 * 2 * (1 + 3) + 64)

    # RS condition for h>=20000: ln(X) >= 13 and coefficient >=0.624
    h = 20000
    X = 12 * h * (ceil_log2(h) + 3) + 64
    check("KM_X_20000_ln", math.log(X) >= 13)
    coeff = 1 / (2 * math.log(2)) - 1.26 / math.log(X)
    check("KM_RS_coeff_20000", coeff >= 0.624)
    check("KM_RS_covers_need_20000", 0.624 * X >= 7.488 * h * (ceil_log2(h) + 3))
    check("KM_need_bound_20000", 7.488 * h * (ceil_log2(h) + 3) >= h * ceil_log2(h) + 3 * h + 1)

    # monotone in effect: for larger h the RS coefficient only grows
    for h in [20000, 100000, 10**6]:
        X = 12 * h * (ceil_log2(h) + 3) + 64
        coeff = 1 / (2 * math.log(2)) - 1.26 / math.log(X)
        check(f"KM_RS_coeff_{h}", coeff >= 0.624)

    # prime-count bound: pi(X) <= X/2 for X>=1000
    for h in [2, 10, 100, 20000]:
        X = 12 * h * (ceil_log2(h) + 3) + 64
        check(f"KM_pi_bound_{h}", X / 2 <= 8 * h * (ceil_log2(h) + 3) + 32)

    print("ALL OK")


if __name__ == "__main__":
    main()
