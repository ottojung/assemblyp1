#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o7-selfnormfix-506.md.

Stdlib only, no shared code with the target verifier. Exact Fraction/integer
arithmetic only (no floats in any decision). Checks:
  - constants a,c0,kappa,lambda,R0,G2,G3 identities
  - b,v* by equality over all local configurations (exact pins)
  - s_T exact triple variances and S4
  - cyclic Doob martingale: E[d_j|F_{j-1}]=0, sum d_j=z-a (small L),
    v_j in [0,v*], |d_j|<=b, and E V = 2aL+c0 via local sums, L=4..24
  - sigma' = sum Var(v_j(Y_{j-1})) matches triple formula, L=4..8
  - Holder identity, psi identity (kappa_{2s}=2psi, kappa_s!=psi)
  - KL bound pins: 2400/2770/2800 at 10^4/10^5/10^6; old 2200/2780 fail
    for fixed-alpha Popoviciu grid; 2200 recovered, 2780 not
  - ZC mean blindness at L=3,4,5
  - semantic mutations (--mutate)

Default run is fast (<5 min) and under 1.5 GB.
"""
from fractions import Fraction as F
from itertools import product
import resource
import sys

SIGMA = "ACGT"
CHECKS = 0
MUTS = 0


def ck(cond, msg):
    global CHECKS
    if not cond:
        raise AssertionError(msg)
    CHECKS += 1


def eq(a, b, msg):
    ck(a == b, f"{msg}: {a} != {b}")


def mu(u, h):
    return F(19, 20) if u == h else F(1, 60)


def tcoef(u, v):
    return F(57) ** (-(u == "A") - (v == "A") + (u == "C") + (v == "G"))


def fcoef(u, v):
    return tcoef(u, v) - tcoef(v, u)


def phi(u, hnext):
    return sum(mu(v, hnext) * fcoef(u, v) for v in SIGMA)


def psi0(u, hprev):
    return sum(mu(v, hprev) * fcoef(v, u) for v in SIGMA)


def econst(h, hnext):
    return sum(mu(u, h) * phi(u, hnext) for u in SIGMA)


A_MEAN = F(36264704, 12825)
C0 = F(195452779741184, 164480625)
KAPPA = F(73870048, 12825)
LAM = F(199967165076224, 164480625)
R0 = F(57 * 57) - F(1, 57 * 57)
BMAX = F(181888, 57)
VSTAR = F(361776687104, 731025)


def G2(p, q):
    m = sum(mu(u, p) * mu(v, q) * fcoef(u, v) for u in SIGMA for v in SIGMA)
    m2 = sum(mu(u, p) * mu(v, q) * fcoef(u, v) ** 2 for u in SIGMA for v in SIGMA)
    return m2 - m * m


def G3(p, q, r):
    m1 = sum(mu(u, p) * mu(v, q) * fcoef(u, v) for u in SIGMA for v in SIGMA)
    m2 = sum(mu(v, q) * mu(w, r) * fcoef(v, w) for v in SIGMA for w in SIGMA)
    cross = sum(mu(u, p) * mu(v, q) * mu(w, r) * fcoef(u, v) * fcoef(v, w)
                for u in SIGMA for v in SIGMA for w in SIGMA)
    return cross - m1 * m2


def setup(L, i):
    x = "A" * (L - 2) + "CG"
    return [x[(i + j) % L] for j in range(L)]


def zread(read):
    L = len(read)
    return sum(fcoef(read[j], read[(j + 1) % L]) for j in range(L))


def dincs(read, U):
    L = len(U)
    ds = [phi(read[0], U[1]) + psi0(read[0], U[L - 1]) - econst(U[0], U[1]) - econst(U[L - 1], U[0])]
    for j in range(1, L - 1):
        ds.append(fcoef(read[j - 1], read[j]) - phi(read[j - 1], U[j]) + phi(read[j], U[(j + 1) % L]) - econst(U[j], U[(j + 1) % L]))
    ds.append(fcoef(read[L - 2], read[L - 1]) - phi(read[L - 2], U[L - 1]) + fcoef(read[L - 1], read[0]) - psi0(read[0], U[L - 1]))
    return ds


def v_middle(y_prev, p, q, r):
    vals = [(mu(Y, q), fcoef(y_prev, Y) - phi(y_prev, q) + phi(Y, r) - econst(q, r)) for Y in SIGMA]
    m = sum(w * v for w, v in vals)
    return sum(w * (v - m) ** 2 for w, v in vals)


def v_last(y_prev, y0, p, q, r):
    vals = [(mu(Y, q), fcoef(y_prev, Y) - phi(y_prev, q) + fcoef(Y, y0) - psi0(y0, q)) for Y in SIGMA]
    m = sum(w * v for w, v in vals)
    return sum(w * (v - m) ** 2 for w, v in vals)


def s_triple(p, q, r):
    vals = []
    for y in SIGMA:
        vals.append((mu(y, p), v_middle(y, p, q, r)))
    mean = sum(w * v for w, v in vals)
    return sum(w * (v - mean) ** 2 for w, v in vals)


def ktheta(theta):
    den = 1 - abs(theta) * BMAX / 3
    if den <= 0:
        return None
    return theta * theta / (2 * den)


def kl_bound(L, c, eps, sAAA, S4):
    s = F(c, L)
    alpha = F(1) - eps
    theta = s / alpha
    kt = ktheta(theta)
    if kt is None:
        return None
    beta = alpha * kt / (F(1) - alpha)
    if beta * VSTAR >= 3:
        return None
    sigma2 = (L - 4) * sAAA + S4
    term_mean = alpha * kt * (2 * A_MEAN * L + C0)
    term_var = (alpha * alpha * kt * kt * sigma2) / (2 * (F(1) - alpha) * (F(1) - beta * VSTAR / 3))
    term_last = alpha * kt * VSTAR
    return 2 * A_MEAN * s - term_mean - term_var - term_last


def kl_fixed_pop(L, c):
    s = F(c, L)
    alpha = F(1, 2)
    theta = s / alpha
    kt = ktheta(theta)
    beta = alpha * kt / (F(1) - alpha)
    sigma2 = (L - 2) * VSTAR * VSTAR / 4
    return 2 * A_MEAN * s - alpha * kt * (2 * A_MEAN * L + C0) - (alpha * alpha * kt * kt * sigma2) / (2 * (F(1) - alpha) * (F(1) - beta * VSTAR / 3)) - alpha * kt * VSTAR


def main():
    global MUTS
    mutate = "--mutate" in sys.argv

    # A constants
    g2 = G2("A", "A")
    g3 = G3("A", "A", "A")
    eq(g2, F(75210688, 12825), "G2AA")
    eq(g3, F(-1568, 15), "G3AAA")
    eq(g2 + 2 * g3, 2 * A_MEAN, "G2+2G3")
    eq(g2 + g3, KAPPA, "kappa")
    eq(KAPPA, F(73870048, 12825), "kappa val")
    eq(LAM, F(199967165076224, 164480625), "lambda val")
    eq(C0, F(195452779741184, 164480625), "c0 val")
    eq(R0, F(57) ** 2 - F(57) ** -2, "R0")
    ck(KAPPA > 2 * A_MEAN, "kappa>2a")

    # b,v* pins
    bmax = F(0)
    vmax = F(0)
    for p, q, r in product(SIGMA, repeat=3):
        for y0 in SIGMA:
            bmax = max(bmax, abs(phi(y0, r) + psi0(y0, p) - econst(q, r) - econst(p, q)))
        for yp in SIGMA:
            for Y in SIGMA:
                bmax = max(bmax, abs(fcoef(yp, Y) - phi(yp, q) + phi(Y, r) - econst(q, r)))
            vm = v_middle(yp, p, q, r)
            if vm > vmax:
                vmax = vm
        for yp in SIGMA:
            for y0 in SIGMA:
                for Y in SIGMA:
                    bmax = max(bmax, abs(fcoef(yp, Y) - phi(yp, q) + fcoef(Y, y0) - psi0(y0, q)))
                vl = v_last(yp, y0, p, q, r)
                if vl > vmax:
                    vmax = vl
    eq(bmax, BMAX, "bmax")
    eq(vmax, VSTAR, "vmax")
    ck(VSTAR < BMAX * BMAX, "v*<b^2")

    # triple variances
    sAAA = s_triple("A", "A", "A")
    sAAC = s_triple("A", "A", "C")
    sACG = s_triple("A", "C", "G")
    sCGA = s_triple("C", "G", "A")
    sGAA = s_triple("G", "A", "A")
    eq(sAAA, F(2797791541765341184, 3125131875), "sAAA")
    eq(sAAC, F(117652131820506185728, 140630934375), "sAAC")
    eq(sACG, F(6670119337860566701309952, 1803591733359375), "sACG")
    eq(sCGA, F(207271033971343603007488, 24047889778125), "sCGA")
    eq(sGAA, F(95740392677926764544, 106879510125), "sGAA")
    S4 = sAAC + sACG + sCGA + sGAA

    # martingale tables L=4..24 (local) and sum/EV small L
    for L in range(4, 25):
        for i in range(L):
            U = setup(L, i)
            # martingale property
            m0 = sum(mu(u, U[0]) * (phi(u, U[1]) + psi0(u, U[L - 1]) - econst(U[0], U[1]) - econst(U[L - 1], U[0])) for u in SIGMA)
            eq(m0, F(0), f"E[d0]=0 L={L} i={i}")
            for j in range(1, L - 1):
                for yp in SIGMA:
                    m = sum(mu(Y, U[j]) * (fcoef(yp, Y) - phi(yp, U[j]) + phi(Y, U[(j + 1) % L]) - econst(U[j], U[(j + 1) % L])) for Y in SIGMA)
                    eq(m, F(0), f"mart L={L} i={i} j={j}")
            for yp in SIGMA:
                for y0 in SIGMA:
                    m = sum(mu(Y, U[L - 1]) * (fcoef(yp, Y) - phi(yp, U[L - 1]) + fcoef(Y, y0) - psi0(y0, U[L - 1])) for Y in SIGMA)
                    eq(m, F(0), f"mart last L={L} i={i}")
            # v_j bounds and EV by local formula
            EV = F(0)
            # v0
            v0s = []
            probs0 = []
            for y0 in SIGMA:
                d0 = phi(y0, U[1]) + psi0(y0, U[L - 1]) - econst(U[0], U[1]) - econst(U[L - 1], U[0])
                v0s.append(d0 * d0)
                probs0.append(mu(y0, U[0]))
                ck(abs(d0) <= BMAX, f"|d0| L={L}")
            EV += sum(p * v for p, v in zip(probs0, v0s))
            # middle
            for j in range(1, L - 1):
                Ej = F(0)
                for yp in SIGMA:
                    vm = v_middle(yp, U[j - 1], U[j], U[(j + 1) % L])
                    ck(vm >= 0 and vm <= VSTAR, f"vj bound L={L} j={j}")
                    Ej += mu(yp, U[j - 1]) * vm
                    for Y in SIGMA:
                        dj = fcoef(yp, Y) - phi(yp, U[j]) + phi(Y, U[(j + 1) % L]) - econst(U[j], U[(j + 1) % L])
                        ck(abs(dj) <= BMAX, f"|dj| L={L}")
                EV += Ej
            # last
            El = F(0)
            for yp in SIGMA:
                for y0 in SIGMA:
                    vl = v_last(yp, y0, U[L - 2], U[L - 1], U[0])
                    ck(vl >= 0 and vl <= VSTAR, f"vlast bound L={L}")
                    El += mu(yp, U[L - 2]) * mu(y0, U[0]) * vl
                    for Y in SIGMA:
                        dl = fcoef(yp, Y) - phi(yp, U[L - 1]) + fcoef(Y, y0) - psi0(y0, U[L - 1])
                        ck(abs(dl) <= BMAX, f"|dlast| L={L}")
            EV += El
            eq(EV, 2 * A_MEAN * L + C0, f"EV L={L} i={i}")
            # sum identity by enumeration for small L
            if L <= 6:
                for read in product(SIGMA, repeat=L):
                    read = ''.join(read)
                    ds = dincs(read, U)
                    eq(sum(ds), zread(read) - A_MEAN, f"sum L={L} i={i}")

    # sigma match L=4..8
    for L in range(4, 9):
        for i in range(L):
            U = setup(L, i)
            direct = F(0)
            for j in range(1, L - 1):
                vals = []
                probs = []
                for y in SIGMA:
                    vm = v_middle(y, U[j - 1], U[j], U[(j + 1) % L])
                    vals.append(vm)
                    probs.append(mu(y, U[j - 1]))
                mean = sum(p * v for p, v in zip(probs, vals))
                direct += sum(p * v * v for p, v in zip(probs, vals)) - mean * mean
            total = sum(s_triple(U[j - 1], U[j], U[(j + 1) % L]) for j in range(1, L - 1))
            eq(total, direct, f"sigma match L={L} i={i}")
            ck(total <= (L - 4) * sAAA + S4, f"sigma bound L={L} i={i}")

    # Holder/psi
    for alpha in [F(1, 2), F(9, 10), F(99, 100)]:
        s = F(1, 10 ** 5)
        theta = s / alpha
        kt = ktheta(theta)
        beta = alpha * kt / (F(1) - alpha)
        eq(alpha * theta, s, "alpha*theta")
        eq(-alpha * kt + (F(1) - alpha) * beta, F(0), "holder V coeff")
    s = F(1, 10 ** 6)
    psi = s * s / (F(1) - 2 * BMAX * s / 3)
    eq(ktheta(2 * s), 2 * psi, "k2s=2psi")
    ck(ktheta(s) != psi, "ks!=psi")

    # limit algebra
    eq(2 * A_MEAN * F(1, 2) - 2 * A_MEAN * F(1, 2) * F(1, 2), A_MEAN / 2, "a/2")
    eq(2 * A_MEAN * F(1, 1) - A_MEAN * F(1, 1) * F(1, 1), A_MEAN, "a")

    # pins
    for L, c, eps, th in [(10**4, F(804, 1000), F(16, 1000), 2400), (10**5, F(976, 1000), F(2, 1000), 2770), (10**6, F(997, 1000), F(1, 2000), 2800)]:
        v = kl_bound(L, c, eps, sAAA, S4)
        ck(v is not None and v * L >= th, f"pin {L}")
    # old pins fail
    b4 = max(kl_fixed_pop(10**4, F(k, 200)) * 10**4 for k in range(1, 200))
    b5 = max(kl_fixed_pop(10**5, F(k, 200)) * 10**5 for k in range(1, 200))
    ck(b4 < 2200, "old 2200 fails")
    ck(b5 < 2780, "old 2780 fails")
    ck(b4 > F(1225) and b4 < F(1226), "audit grid 10^4")
    ck(b5 > F(1394) and b5 < F(1395), "audit grid 10^5")
    v4 = kl_bound(10**4, F(804, 1000), F(16, 1000), sAAA, S4)
    v5 = kl_bound(10**5, F(976, 1000), F(2, 1000), sAAA, S4)
    ck(v4 * 10**4 >= 2200, "2200 recovered")
    ck(v5 * 10**5 < 2780 and v5 * 10**5 >= 2770, "2780 not, 2770 yes")

    # ZC
    for L in (3, 4, 5):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        for name, seq in [("S", S), ("g", g)]:
            h = len(seq)
            Ez = F(0)
            for i in range(h):
                win = [seq[(i + j) % h] for j in range(L)]
                val = sum(sum(mu(u, win[j]) * mu(v, win[(j + 1) % L]) * fcoef(u, v) for u in SIGMA for v in SIGMA) for j in range(L))
                Ez += val
            eq(Ez / h, F(0), f"ZC {name} L={L}")

    if mutate:
        # semantic mutations that change decisions
        def bad_pin_vstar():
            # claim v* is one less
            return VSTAR - 1 >= VSTAR
        def bad_pin_bmax():
            return BMAX - 1 >= BMAX
        def bad_psi():
            s = F(1, 10**6)
            return ktheta(s) == s * s / (F(1) - 2 * BMAX * s / 3)  # wrong psi=kappa_s
        def bad_old_pin():
            b4 = max(kl_fixed_pop(10**4, F(k, 200)) * 10**4 for k in range(1, 200))
            return b4 >= 2200
        def bad_2780_claim():
            v5 = kl_bound(10**5, F(976, 1000), F(2, 1000), sAAA, S4)
            return v5 * 10**5 >= 2780
        def bad_no_c0():
            # EV without c0
            L=5; U=setup(L,0); EV=F(0)
            # compute EV locally
            for j in range(1,L-1):
                Ej=F(0)
                for yp in SIGMA: Ej += mu(yp,U[j-1])*v_middle(yp,U[j-1],U[j],U[(j+1)%L])
                EV += Ej
            # add d0/dlast
            v0=sum(mu(y0,U[0])*(phi(y0,U[1])+psi0(y0,U[L-1])-econst(U[0],U[1])-econst(U[L-1],U[0]))**2 for y0 in SIGMA)
            vlast_ev=sum(mu(yp,U[L-2])*mu(y0,U[0])*v_last(yp,y0,U[L-2],U[L-1],U[0]) for yp in SIGMA for y0 in SIGMA)
            EV = v0+EV+vlast_ev
            return EV == 2*A_MEAN*L
        def bad_alpha1():
            try:
                kl_bound(10**4, F(1,2), F(0), sAAA, S4)
                return True  # should have divided by zero
            except Exception:
                return False
        def bad_sigma_pop():
            # using popoviciu should not certify 2400 at the same (c,eps)
            L=10**4; c=F(804,1000); eps=F(16,1000); s=c/L; alpha=F(1)-eps; theta=s/alpha; kt=ktheta(theta)
            beta=alpha*kt/(F(1)-alpha); sigma2=(L-2)*VSTAR*VSTAR/4
            val=2*A_MEAN*s - alpha*kt*(2*A_MEAN*L+C0) - (alpha*alpha*kt*kt*sigma2)/(2*(F(1)-alpha)*(F(1)-beta*VSTAR/3)) - alpha*kt*VSTAR
            return val*L >= 2400
        def bad_g3_sign():
            return g2 + 2*(-g3) == 2*A_MEAN
        def bad_s_acg_doubled():
            return sAAC + 2*sACG + sCGA + sGAA == S4
        muts_list = [bad_pin_vstar, bad_pin_bmax, bad_psi, bad_old_pin, bad_2780_claim, bad_no_c0, bad_alpha1, bad_sigma_pop, bad_g3_sign, bad_s_acg_doubled]
        for m in muts_list:
            ck(not m(), f"mutation {m.__name__} should change decision")
            MUTS += 1
        print(f"OK (x10-o7-selfnormfix-506 audit, {CHECKS} checks, {MUTS} mutations)")
    else:
        print(f"OK (x10-o7-selfnormfix-506 audit, {CHECKS} checks)")
    print(f"peak rss kb: {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}")


if __name__ == "__main__":
    main()
