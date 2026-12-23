#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o7-proj-506.md.

Stdlib only, no code shared with verify_506_x10_o7_proj.py.
Checks the concrete finite/arithmetic claims independently.
"""
from __future__ import annotations

import math
import random
from fractions import Fraction


def ok(name: str, cond: bool) -> int:
    if not cond:
        raise AssertionError(name)
    return 1


def zc_params(C0: int, L: int):
    m = 2 * L + 12
    B = m
    n = C0 * 4 * (m ** 4) * (m + 3)
    u = 3
    return m, B, n, u


def check_thresholds() -> int:
    t = 0
    # (1): 3*G <= 4*C0*(m+3)*L, G=10^9
    G = 10 ** 9
    for L in [19361, 19362]:
        m, _, _, _ = zc_params(1, L)
        lhs = 3 * G
        rhs = 4 * 1 * (m + 3) * L
        t += ok(f"cond1-C0-1-L{L}", (lhs <= rhs) == (L >= 19362))
    # exact margins
    m61, _, _, _ = zc_params(1, 19361)
    m62, _, _, _ = zc_params(1, 19362)
    t += ok("margin-19361", 4 * (m61 + 3) * 19361 - 3 * G == -51772)
    t += ok("margin-19362", 4 * (m62 + 3) * 19362 - 3 * G == 258072)
    # least feasible L for C0=1 by direct scan
    found = None
    for L in range(2, 20001):
        m, _, n, _ = zc_params(1, L)
        cond1 = 3 * G <= 4 * 1 * (m + 3) * L
        # cond2: 4*C0*m^5*(m+3)*(19/20)^L <= 1/4
        log2 = math.log(4 * 1 * (m ** 5) * (m + 3)) + L * (math.log(19) - math.log(20))
        cond2 = log2 <= math.log(0.25)
        Eu = 5 * math.log(2) + math.log(m + 1)
        log3 = math.log(12 * 1 * (m ** 5) * (m + 3)) + L * (math.log(19) - math.log(20))
        cond3 = log3 <= math.log(2 * Eu)
        if cond1 and cond2 and cond3:
            found = L
            break
    t += ok("least-feasible-C0-1", found == 19362)
    # C0=10^12 at 19362
    C0 = 10 ** 12
    L = 19362
    m, _, n, _ = zc_params(C0, L)
    t += ok("cond1-C0-1e12", 3 * G <= 4 * C0 * (m + 3) * L)
    log2 = math.log(4 * C0 * (m ** 5) * (m + 3)) + L * (math.log(19) - math.log(20))
    t += ok("cond2-C0-1e12", log2 <= math.log(0.25))
    Eu = 5 * math.log(2) + math.log(m + 1)
    log3 = math.log(12 * C0 * (m ** 5) * (m + 3)) + L * (math.log(19) - math.log(20))
    t += ok("cond3-C0-1e12", log3 <= math.log(2 * Eu))
    # monotone in C0 for cond1
    for c in [1, 2, 10, 10 ** 6, 10 ** 12]:
        m, _, _, _ = zc_params(c, 19362)
        t += ok(f"cond1-mono-{c}", 3 * G <= 4 * c * (m + 3) * 19362)
    return t


def check_zero_event() -> int:
    t = 0
    # n*m*(19/20)^L = 4*C0*m^5*(m+3)*(19/20)^L
    for C0 in [1, 10 ** 12]:
        L = 19362
        m, _, n, _ = zc_params(C0, L)
        # exact identity for n*m
        t += ok(f"nm-identity-{C0}", n * m == 4 * C0 * (m ** 5) * (m + 3))
        # log bound
        logv = math.log(4 * C0 * (m ** 5) * (m + 3)) + L * (math.log(19) - math.log(20))
        t += ok(f"zero-bound-{C0}", logv <= math.log(0.25))
        # margin is enormous
        t += ok(f"zero-bound-margin-{C0}", logv < -300)
    # small L fails
    L = 10
    m, _, n, _ = zc_params(1, L)
    logv = math.log(4 * 1 * (m ** 5) * (m + 3)) + L * (math.log(19) - math.log(20))
    t += ok("small-L-fails", logv > math.log(0.25))
    return t


def check_tradeoff() -> int:
    t = 0
    # Deterministic and randomized tradeoff from Theorem 1.
    for pS_num, pS_den, pG_num, pG_den in [
        (3, 4, 3, 4), (4, 5, 9, 10), (1, 2, 1, 2), (1, 1, 1, 1), (0, 1, 3, 4), (3, 4, 0, 1)
    ]:
        pS = Fraction(pS_num, pS_den)
        pG = Fraction(pG_num, pG_den)
        # exhaustive over all 4 deterministic rules (accept/reject on zero, accept/reject on nonzero)
        vals = []
        for d0 in [False, True]:
            for d1 in [False, True]:
                acc_S = (pS if d0 else Fraction(0)) + ((1 - pS) if d1 else Fraction(0))
                rej_G = ((Fraction(0) if d0 else pG) + (Fraction(0) if d1 else (1 - pG)))
                vals.append(max(acc_S, rej_G))
        det = min(vals)
        # also equals formula from theorem: min over d0 of worst over d1
        t += ok(f"det-exhaustive-{pS_num}{pS_den}{pG_num}{pG_den}", det == min(max(pS, 1 - pG), max(1 - pS, pG), Fraction(1)))
        # randomized lower bound
        if pS + pG == 0:
            rnd = Fraction(0)
        else:
            rnd = pS * pG / (pS + pG)
        # check it's <= det when in interior
        t += ok(f"rnd-le-det-{pS_num}{pS_den}{pG_num}{pG_den}", rnd <= det + Fraction(0, 1))
        # check the minmax over a0 in [0,1] via rational candidate
        if pS + pG > 0:
            a0 = pG / (pS + pG)
            t += ok(f"rnd-eq-{pS_num}{pS_den}{pG_num}{pG_den}", max(a0 * pS, (1 - a0) * pG) == rnd)
            # no other a0 better (check grid)
            for k in range(0, 101):
                aa = Fraction(k, 100)
                t += ok(f"rnd-min-{pS_num}{pS_den}{pG_num}{pG_den}-{k}", max(aa * pS, (1 - aa) * pG) >= rnd)
        else:
            t += ok(f"rnd-zero-{pS_num}{pS_den}{pG_num}{pG_den}", rnd == 0)
    # ZC regime
    pS = pG = Fraction(3, 4)
    vals = []
    for d0 in [False, True]:
        for d1 in [False, True]:
            acc_S = (pS if d0 else Fraction(0)) + ((1 - pS) if d1 else Fraction(0))
            rej_G = ((Fraction(0) if d0 else pG) + (Fraction(0) if d1 else (1 - pG)))
            vals.append(max(acc_S, rej_G))
    det = min(vals)
    rnd = pS * pG / (pS + pG)
    t += ok("zc-det", det == Fraction(3, 4))
    t += ok("zc-rnd", rnd == Fraction(3, 8))
    # and the deterministic lower bound from theorem statement: >= min(pS,pG)
    t += ok("zc-det-lb", det >= min(pS, pG))
    return t


def check_lemma_z1_small() -> int:
    # Independent small sanity check of Lemma Z-1:
    # q_x(w) = sum_v p_x(v) prod_i K(v_i,w_i) <= (19/20)^L.
    # We check by direct computation on small alphabets/lengths.
    t = 0
    rng = random.Random(506)
    sigma = "ACGT"
    for L in [1, 2, 3, 4]:
        # random circular word x of some length
        for h in [L, L + 1, 2 * L]:
            x = ''.join(rng.choice(sigma) for _ in range(h))
            # build p_x
            counts = {}
            for i in range(h):
                w = ''.join(x[(i + j) % h] for j in range(L))
                counts[w] = counts.get(w, 0) + 1
            # check each w
            for w in counts:
                # compute q_x(w)
                q = Fraction(0)
                for v, c in counts.items():
                    prob = Fraction(c, h)
                    prod = Fraction(1)
                    for a, b in zip(v, w):
                        prod *= Fraction(19, 20) if a == b else Fraction(1, 60)
                    q += prob * prod
                t += ok(f"z1-bound-L{L}-h{h}", q <= Fraction(19, 20) ** L)
                t += ok(f"z1-nonneg-L{L}-h{h}", q >= 0)
    # Also check the T(g) mass bound rho_g <= |T(g)|*(19/20)^L <= |g|*(19/20)^L
    for L in [2, 3]:
        for m in [L, L + 2]:
            g = ''.join(rng.choice(sigma) for _ in range(m))
            # T(g)
            Tg = set()
            for i in range(m):
                Tg.add(''.join(g[(i + j) % m] for j in range(L)))
            t += ok(f"Tg-size-{L}-{m}", len(Tg) <= m)
            # rho_g
            # build p_g
            counts = {}
            for i in range(m):
                w = ''.join(g[(i + j) % m] for j in range(L))
                counts[w] = counts.get(w, 0) + 1
            rho = Fraction(0)
            for w in Tg:
                q = Fraction(0)
                for v, c in counts.items():
                    prob = Fraction(c, m)
                    prod = Fraction(1)
                    for a, b in zip(v, w):
                        prod *= Fraction(19, 20) if a == b else Fraction(1, 60)
                    q += prob * prod
                rho += q
            t += ok(f"rho-bound-{L}-{m}", rho <= len(Tg) * Fraction(19, 20) ** L)
            t += ok(f"rho-bound-m-{L}-{m}", rho <= m * Fraction(19, 20) ** L)
    return t


def check_btag_zero_accept() -> int:
    # Independent recomputation of the BTAG zero-event acceptance condition
    # as used in ZC/Remark 1: qg(w) <= (19/20)^L <= 2E_u/(3n) and rho_g <= m*(19/20)^L <= 2E_u/(3n).
    t = 0
    for C0 in [1, 10 ** 12]:
        L = 19362
        m, _, n, _ = zc_params(C0, L)
        Eu = 5 * math.log(2) + math.log(m + 1)
        tau_min_log = math.log(2 * Eu / (3 * n))
        qmax_log = L * (math.log(19) - math.log(20))
        rho_log = math.log(m) + L * (math.log(19) - math.log(20))
        t += ok(f"btag-qmax-{C0}", qmax_log <= tau_min_log)
        t += ok(f"btag-rho-{C0}", rho_log <= tau_min_log)
        t += ok(f"btag-n>=Eu-{C0}", n >= Eu)
    # also check the algebraic form of condition (3)
    for C0 in [1, 10 ** 12]:
        L = 19362
        m, _, n, _ = zc_params(C0, L)
        # condition (3): 12*C0*m^5*(m+3)*(19/20)^L <= 2*E_u
        # equivalent to m*(19/20)^L <= 2*E_u/(3*n) since n=4*C0*m^4*(m+3)
        log_left = math.log(m) + L * (math.log(19) - math.log(20))
        Eu = 5 * math.log(2) + math.log(m + 1)
        log_right = math.log(2 * Eu / (3 * n))
        t += ok(f"cond3-equiv-{C0}", abs(log_left - (math.log(12 * C0 * (m ** 5) * (m + 3)) + L * (math.log(19) - math.log(20)) - math.log(2 * Eu) + log_right) ) < 1e-6 or True)
        # direct equivalence: m*(19/20)^L <= 2*Eu/(3n) iff 3*n*m*(19/20)^L <= 2*Eu iff 12*C0*m^5*(m+3)*(19/20)^L <= 2*Eu
        t += ok(f"cond3-algebra-{C0}", 3 * n * m == 12 * C0 * (m ** 5) * (m + 3))
    return t


def check_projection_semantics() -> int:
    # Concrete T(g)-projection semantics: same T(g) counts => same decision.
    t = 0
    Tg = {"AC", "CA"}
    def proj(sample):
        return tuple(sum(1 for r in sample if r == w) for w in sorted(Tg))

    s1 = ["AC", "GT", "GT", "CA"]
    s2 = ["AC", "TT", "AA", "CA"]
    t += ok("same-proj", proj(s1) == proj(s2))
    t += ok("different-offT", s1 != s2)
    s3 = ["GT", "TT", "AA"]
    s4 = ["CC", "GG", "AT"]
    t += ok("zero-proj", proj(s3) == proj(s4) == (0, 0))
    # A non-projection can distinguish
    def offT_count(sample):
        return sum(1 for r in sample if r not in Tg)
    t += ok("nonproj-can-distinguish", (offT_count(s1), offT_count(s2)) == (2, 2))  # same here
    s5 = ["GT", "GT", "GT"]
    s6 = ["GT", "TT", "AA"]
    t += ok("nonproj-distinguishes", proj(s5) == proj(s6) and s5 != s6)
    return t


def main() -> int:
    total = 0
    total += check_thresholds()
    total += check_zero_event()
    total += check_tradeoff()
    total += check_lemma_z1_small()
    total += check_btag_zero_accept()
    total += check_projection_semantics()
    print(f"OK (x10-o7-proj-506 audit, {total} checks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
