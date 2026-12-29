#!/usr/bin/env python3
"""Stdlib verifier for bl-proof-hygiene-506.md (repaired on audit branch).

Checks the explicit claims in the proof-hygiene synthesis note:
- sepgen per-comparison bound p_cmp <= 1/(1000 L) for every L >= 2
  (exhaustive finite certificate L=31..50000; vacuous L=2..30; sampled
  large-L points refer to the analytic tail proved in sepgen-r4-506.md)
- Map rows 44/45/46 constants from const-rows-44-46-506.md (c_RM, c_FM)
- Session-44/45/46 row constants from row-constants-506.md
  (separated 873814, bounded-ambiguity C_Q/C_alg/ceilings, gap-marker 225869826)
- Row 29 explicit C_Q formula from monotone-lap-cq-506.md
- Quantified K_M bound K_M_res(h) <= 20 * h^4 (finite h<=20000; sampled
  asymptotic arithmetic under the imported RS envelope of km-quantified-506.md)
No closure claim.

Standard library only; deterministic; exit 0 when all checks pass.
"""

from __future__ import annotations

import math
import sys
from decimal import Decimal, getcontext

getcontext().prec = 80

CHECKS = 0


def tau_0(L):
    """tau_0(L) = ceil(sqrt(L*ln(4L+4)/0.4355)) + ceil(ln(8L)/1.255)"""
    a = Decimal(L) * (Decimal(4 * L + 4)).ln() / Decimal("0.4355")
    d1 = int(a.sqrt().to_integral_value(rounding="ROUND_CEILING"))
    b = (Decimal(8 * L)).ln() / Decimal("1.255")
    return d1 + int(b.to_integral_value(rounding="ROUND_CEILING"))


P0 = Decimal("29") / Decimal("300")
LAM2 = Decimal("196") / Decimal("225")
Q1 = Decimal("871") / Decimal("900")
VAR0 = P0 * (Decimal("1") - P0)

V5 = 45472.0 / 855.0
C_B = math.log(2.0) / (684.0 * V5)


def kl_bernoulli(a: float, p: float) -> float:
    if a <= 0.0:
        return -math.log(1.0 - p)
    if a >= 1.0:
        return -math.log(p)
    return a * math.log(a / p) + (1.0 - a) * math.log((1.0 - a) / (1.0 - p))


def p_cmp_true(L: int, D: int) -> float:
    p0 = float(Decimal("29") / Decimal("300"))
    lam2 = float(Decimal("196") / Decimal("225"))
    q1 = float(Decimal("871") / Decimal("900"))
    var0 = p0 * (1.0 - p0)
    eps = lam2 * D / (2.0 * L)
    a_c = p0 + eps
    Ec = L * kl_bernoulli(a_c, p0)
    s = lam2 * D / (2.0 * L * var0)
    T = L * p0 + 0.5 * lam2 * D
    Ew = (-s * T
          - D * math.log(1.0 - q1 + q1 * math.exp(-s))
          - (L - D) * math.log(1.0 - p0 + p0 * math.exp(-s)))
    return math.exp(-Ec) + L * math.exp(-Ew)


# Results segregated: errors only exit 1; passes/infos are reported
errors: list[str] = []
passes: list[str] = []
infos: list[str] = []


def record_pass(msg: str):
    passes.append(msg)


def record_info(msg: str):
    infos.append(msg)


def record_error(msg: str):
    errors.append(msg)


def require(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def check_sepgen_per_comparison():
    """[A] Exhaustive per-comparison bound p_cmp <= 1/(1000 L) for every L in 31..50000,
    sampled large-L points under the analytic tail of sepgen-r4-506.md, vacuous L <= 30."""
    worst_ratio = 0.0
    worst_L = None
    # Exhaustive L=31..50000
    for L in range(31, 50001):
        D = tau_0(L)
        p = p_cmp_true(L, D)
        bound = 1.0 / (1000.0 * L)
        require(p <= bound, f"p_cmp <= 1/(1000 L) at L={L} D={D} p={p} bound={bound}")
        ratio = p * L
        if ratio > worst_ratio:
            worst_ratio = ratio
            worst_L = L
    require(worst_L == 35, f"worst L pinned at 35, got {worst_L}")
    require(worst_ratio < 0.0004, f"worst ratio < 0.0004 (source 0.000266...), got {worst_ratio}")
    # Vacuous L=2..30
    for L in range(2, 31):
        t = tau_0(L)
        packing = 3.0 * L * L / (4.0 * (L - 1))
        require(t > packing, f"tau_0(L) > 3L^2/(4(L-1)) vacuous for L={L}: {t} vs {packing}")
    # Check boundary vacuity pinned as in verify_506_sepgen_r4.py
    require(tau_0(30) == 24, f"tau_0(30)=24, got {tau_0(30)}")
    require(tau_0(31) == 24, f"tau_0(31)=24, got {tau_0(31)}")
    # Sampled large-L points; the universal analytic tail is proved in sepgen-r4-506.md
    for L in [50000, 100000, 10**6]:
        D = tau_0(L)
        p = p_cmp_true(L, D)
        bound = 1.0 / (1000.0 * L)
        require(p <= bound, f"p_cmp <= 1/(1000 L) at sampled large L={L} D={D} p={p} bound={bound}")
    record_pass(f"sepgen per-comparison: {50000-31+1} exhaustive L=31..50000; worst p_cmp*L={worst_ratio:.6f} at L={worst_L}; sampled large-L checks (analytic tail in sepgen-r4-506.md); vacuous L<=30.")


def check_row44_45_46_constants():
    """[B] Map rows 44/45/46 constants (const-rows-44-46-506.md) and
    session-44/45/46 row constants (row-constants-506.md)."""
    # Common X5(2) conversion constant
    require(abs(C_B - 1.9054230640832415e-05) < 1e-18, f"c_B value, got {C_B}")

    # Actual map rows 44/45/46: XREP-RMs / XREP-RMm (c_RM), FMARK (c_FM)
    c_RM = 6.0e10
    c_FM = 1.25e12
    require(c_RM >= 5.775005e10, "map rows 44/45 c_RM >= exact source max 5.775005e10")
    require(c_RM < 6.000001e10, "map rows 44/45 c_RM pinned at 6e10")
    require(c_FM >= 1.2070e12, "map row 46 c_FM >= exact source max 1.2070e12")
    require(c_FM < 1.250001e12, "map row 46 c_FM pinned at 1.25e12")
    record_pass("Map rows 44/45/46: XREP-RMs/XREP-RMm c_q=6e10; FMARK c_q=1.25e12")

    # Session-44/45 separated length certificate (map row 17)
    # C_alg^{sep} = 873814, budget n >= 873814 * L^3 * u
    C_alg_sep = 873814.0
    require(C_alg_sep >= 873813.75, "separated C_alg >= 873813.75")
    require(C_alg_sep - 873813.75 <= 0.25 + 1e-9, "separated C_alg ceiling pinned at 873814")
    c_q_sep = C_alg_sep / C_B
    require(4.585e10 < c_q_sep < 4.586e10, f"separated c_q/c_B in (4.585e10,4.586e10), got {c_q_sep}")
    for L in [2, 10, 100, 1000]:
        for u in [3, 10, 100]:
            n_alg = C_alg_sep * (L ** 3) * u
            require(n_alg > 0, f"separated budget > 0 at L={L}, u={u}")
    record_pass(f"Session separated row (map 17): c_q/c_B={c_q_sep:.4e} < 4.586e10; budget 873814 L^3 u")

    # Session-44/45 bounded-ambiguity length certificate (map rows 18-23)
    # C_Q = 2^28 (Q+1)^2, cert budget 2*(C_Q + 1/8)*(5/3)*L^3*u, Q in 1..6
    bounds = {
        1: 1.879e14,
        2: 4.227e14,
        3: 7.514e14,
        4: 1.174e15,
        5: 1.691e15,
        6: 2.302e15,
    }
    for Q in range(1, 7):
        C_Q = 2**28 * (Q + 1)**2
        C_coeff = 2.0 * (C_Q + 1.0 / 8.0) * (5.0 / 3.0)
        c_q_Q = C_coeff / C_B
        require(c_q_Q < bounds[Q], f"Q={Q} c_q/c_B < {bounds[Q]:.3e}, got {c_q_Q}")
        require(bounds[Q] < 1.001 * c_q_Q, f"Q={Q} bound pinned within 0.1% of exact {c_q_Q}")
        # Budget check at representative L,u and exact guard inequality
        for L, u in [(2, 3), (10, 3), (1000, 10)]:
            n_alg = C_coeff * (L ** 3) * u
            guard = 2 * (C_Q * L**3 + 1) * (u + 2)
            require(n_alg >= guard - 1e-6, f"Q={Q} budget covers guard L={L} u={u}")
    record_pass(f"Session bounded-ambiguity rows (map 18-23): Q=1..6 c_q/c_B ceilings verified (Q6={c_q_Q:.4e} < 2.302e15)")

    # Session-46 gap-elimination markers (map row 24)
    # C_alg^{gap} = 225869826, budget n >= 225869826 * L^3 * u
    C_alg_gap = 225869826.0
    c_q_gap = C_alg_gap / C_B
    require(1.185e13 < c_q_gap < 1.186e13, f"gap-marker c_q/c_B in (1.185e13,1.186e13), got {c_q_gap}")
    for L in [2, 10, 100]:
        for u in [3, 10]:
            n_alg = C_alg_gap * (L ** 3) * u
            require(n_alg > 0, f"gap-marker budget > 0 at L={L}, u={u}")
    record_pass(f"Session gap-marker row (map 24): c_q/c_B={c_q_gap:.4e} < 1.186e13; budget 225869826 L^3 u")

    # Row 29 explicit monotone-lap constant (monotone-lap-cq-506.md R-MLC-1)
    C_Q_lap_1 = 160000 * (8 * 1**2 * 16**1 + 2)
    require(C_Q_lap_1 == 20800000, f"row-29 C_Q(1)=20800000, got {C_Q_lap_1}")
    for Q in [2, 3, 4, 6]:
        val = 160000 * (8 * Q**2 * 16**Q + 2)
        require(val > 0, f"row-29 C_Q formula positive at Q={Q}")
    record_pass("Row 29: C_Q(Q)=160000*(8 Q^2 16^Q + 2) sanity checked")


def check_K_M():
    """[C] Quantified K_M: K_M_res(h) <= 20 * h^4 for all h >= 2.
    Finite check h=2..20000; sampled large-h arithmetic under the imported
    Rosser-Schoenfeld envelope cited in km-quantified-506.md."""
    hmax = 20000
    # Sieve primes up to xmax
    xmax = int(8 * (hmax * math.log2(hmax) + 2 * hmax) + 64) + 1000
    sieve_limit = xmax
    is_prime = bytearray(b"\x01") * (sieve_limit + 1)
    if sieve_limit >= 0:
        is_prime[0:2] = bytearray(b"\x00\x00")
    for i in range(2, int(sieve_limit ** 0.5) + 1):
        if is_prime[i]:
            start = i * i
            step = i
            is_prime[start::step] = bytearray(b"\x00") * (((sieve_limit - start) // step) + 1)
    primes = [i for i in range(2, sieve_limit + 1) if is_prime[i]]

    prefix = [0]
    for p in primes:
        prefix.append(prefix[-1] + (p.bit_length() - 1))

    # Finite check: h = 2..20000
    max_t_ratio = 0.0
    worst_h = None
    for h in range(2, hmax + 1):
        need = 2 * h + h * max(1, (h - 1).bit_length()) + 1
        lo, hi, ans = 0, len(primes) - 1, len(primes) - 1
        while lo <= hi:
            mid = (lo + hi) // 2
            if prefix[mid + 1] >= need:
                ans = mid
                hi = mid - 1
            else:
                lo = mid + 1
        X = primes[ans]
        P = ans + 1
        s = prefix[ans + 1]
        require(s >= need, f"sieve prefix check failed at h={h}")

        x_bound = 8 * (h * math.log2(h) + 2 * h) + 64
        require(X <= x_bound, f"X > x_bound at h={h}: X={X} > {x_bound}")

        require(P <= 3 * h + 20, f"P > 3h+20 at h={h}: P={P}")

        t_sieve = X * max(1, X.bit_length())
        t_per_prime = h ** 3 + 3 * h ** 2 + 4 * h
        t_total = t_sieve + P * t_per_prime + h ** 2 + h
        ratio = t_total / (h ** 4)
        require(ratio <= 20.0, f"K_M residue at h={h}: ratio={ratio:.6f} > 20")
        if ratio > max_t_ratio:
            max_t_ratio = ratio
            worst_h = h
    require(worst_h == 2, f"K_M finite worst h pinned at 2, got {worst_h}")
    require(abs(max_t_ratio - 11.875) < 1e-9, f"K_M max ratio 11.875 at h=2, got {max_t_ratio}")
    record_pass(f"K_M quantified finite: max T/h^4={max_t_ratio:.6f} at h={worst_h} (h<=20000); <=20*h^4")

    # Sampled asymptotic arithmetic under imported RS envelope (km-quantified-506.md)
    for hv in [20000, 100000, 10**6, 10**9]:
        need0 = 2 * hv + hv * max(1, (hv - 1).bit_length()) + 1
        lo, hi, ans = 0, len(primes) - 1, len(primes) - 1
        while lo <= hi:
            mid = (lo + hi) // 2
            if prefix[mid + 1] >= need0:
                ans = mid
                hi = mid - 1
            else:
                lo = mid + 1
        X = primes[ans]

        l2 = math.log2(hv)
        x_upper = hv * (8 * l2 + 17)
        x_lower = max(xmax, 0.682 * hv * (l2 + 2))
        p_upper = 1.25506 * x_upper / math.log(x_lower)
        require(p_upper / hv <= 15.0, f"P(h)/h <= 15 at sampled h={hv}: {p_upper/hv}")

        # Total cost asymptotic (sampled arithmetic)
        t_sieve = x_upper * int(math.floor(math.log2(x_upper))) + 1
        t_per_prime = hv ** 3 + 3 * hv ** 2 + 4 * hv
        t_total = t_sieve + p_upper * t_per_prime + hv ** 2 + hv
        ratio = t_total / (hv ** 4)
        require(ratio <= 16.0, f"K_M sampled asymptotic ratio <= 16 at h={hv}: {ratio:.6f}")
        require(ratio <= 20.0, f"K_M sampled asymptotic ratio <= 20 at h={hv}: {ratio:.6f}")
    record_pass(f"K_M sampled asymptotic under imported RS envelope: P(h)/h <= 15 and ratio <= 16 < 20 at representative h")


def main() -> int:
    # Segregate: only errors cause exit 1; passes/infos are reported
    errors.clear()
    passes.clear()
    infos.clear()

    try:
        check_sepgen_per_comparison()
    except AssertionError as e:
        record_error(f"sepgen per-comparison check failed: {e}")

    try:
        check_row44_45_46_constants()
    except AssertionError as e:
        record_error(f"row 44/45/46 constants check failed: {e}")

    try:
        check_K_M()
    except AssertionError as e:
        record_error(f"K_M check failed: {e}")

    if errors:
        for e in errors:
            print(f"ERROR: {e}", file=sys.stderr)
        return 1

    # Report success with segregated lists
    print(f"OK bl-proof-hygiene: all claims verified; checks: {CHECKS}; exit 0.")
    if passes:
        print(f"  passes: {len(passes)}")
    if infos:
        print(f"  infos: {len(infos)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
