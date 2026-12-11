#!/usr/bin/env python3
"""Bounded exact verifier for the sparse-full part of
docs/research/sparse-dense-audit-506.md (#506).

Exact rational checks (fractions.Fraction) for finite L=5..8 plus a seeded
Monte Carlo sanity run. Evidence only: does not prove all-L statements.
Standard library only.
"""
import itertools, random
from fractions import Fraction as F

# Letters 0=A,1=C,2=G,3=T. Under K_A: probs 19/20,1/60,1/60,1/60.
# Z=R-1 values: A:-56/57, C:56, G:0, T:0.  tZ = (57/56)Z in {-1,57,0,0}.
PROB = [F(19,20), F(1,60), F(1,60), F(1,60)]
Z = [F(-56,57), F(56), F(0), F(0)]
TZ = [-1, 57, 0, 0]
R57 = [1, 3249, 57, 57]  # 57*R(y)

def check_moments():
    mu = [sum(PROB[i]*Z[i]**k for i in range(4)) for k in range(9)]
    assert mu[1] == 0
    v = mu[2]
    assert v == F(45472,855), v
    print("mu1..mu8 exact (float):", [float(x) for x in mu[1:]])
    # Bernstein constant: exponent = n/(K*L), K=8*(3249+Mb/6)/v^2, Mb=3136+v^2/5
    Mb = F(3136) + v*v/5
    K = 8*(3249+Mb/6)/(v*v)
    assert K <= 11, K
    print("Bernstein K =", float(K), "<= 11 OK; 64/K =", float(F(64)/K), ">5 OK")
    # corrected transfer identity: E_A[(B_d-1)^2] = (4v+v^2)/L (not v^4)
    print("4v+v^2 =", float(4*v+v*v), "  (the session-45 draft printed 4v+v^4)")
    return v

def lag_sums_tz(tz, L):
    # integer cyclic sums S_e = sum_j tz_j tz_{j+e}, e=0..L-1
    return [sum(tz[j]*tz[(j+e) % L] for j in range(L)) for e in range(L)]

def pair_average_check(L, v):
    """Exact E_A[(B_d-1)^2] and E_A[(B_d-B_*)^2], d=1, B_* uniform pair."""
    e1 = F(0)
    est = F(0)
    npair = L*(L-1)//2
    for letters in itertools.product(range(4), repeat=L):
        w = F(1)
        for x in letters: w *= PROB[x]
        z = [Z[x] for x in letters]
        lin = sum(z) * 2 / L
        Fd = [sum(z[x]*z[(x+d) % L] for x in range(L)) for d in range(L)]
        B1 = 1 + lin + Fd[1]/L
        e1 += w * (B1 - 1)**2
        acc = F(0)
        for a in range(L):
            for b in range(a+1, L):
                acc += (B1 - (1 + lin + Fd[(b-a) % L]/L))**2
        est += w * acc / npair
    assert e1 == (4*v + v*v)/L, (L, e1)
    # parity: the antipodal offset doubles Var(F_x) for even L
    exact = (2*v*v*(L-3)/(L*(L-1)) if L % 2 else v*v*(2*L-5)/(L*(L-1)))
    assert est == exact, (L, est, exact)
    assert est <= 2*v*v/L
    print(f"L={L}: E[(B_d-1)^2]=(4v+v^2)/L exact; "
          f"E[(B_d-B_*)^2]={float(est):.6f} = exact parity value <= 2v^2/L")

def enum_checks(L, v):
    M = (L-1)//2
    # accumulate under P_A: E[a_e], E[a_e^2], E[a_e^4]; also E_d[a_e] via B_d weights
    Ea = [F(0)]*(M+1); Ea2 = [F(0)]*(M+1); Ea4 = [F(0)]*(M+1)
    Ed = [[F(0)]*(M+1) for _ in range(M+1)]  # Ed[d][e]
    # conditional norms: group by S_e (integer); need E[a_d * 1_{S_e=s}]
    cond_num = {e: {} for e in range(1, M+1)}  # e -> {s: [prob, sum prob*a_d...]}
    total = F(0)
    for letters in itertools.product(range(4), repeat=L):
        w = F(1)
        for x in letters: w *= PROB[x]
        total += w
        tz = [TZ[x] for x in letters]
        S = lag_sums_tz(tz, L)
        zz = [Z[x] for x in letters]
        a = [None]+[F(56,57)**2 * F(S[e], L) for e in range(1, M+1)]
        r57 = [R57[x] for x in letters]
        for e in range(1, M+1):
            Ea[e] += w*a[e]; Ea2[e] += w*a[e]**2; Ea4[e] += w*a[e]**4
            dct = cond_num[e].setdefault(S[e], [F(0)]+[F(0)]*(M+1))
            dct[0] += w
            for d in range(1, M+1): dct[d] += w*a[d]
        for d in range(1, M+1):
            Bd = F(sum(r57[x]*r57[(x+d) % L] for x in range(L)), L*3249)
            wd = w*Bd
            for e in range(1, M+1): Ed[d][e] += wd*a[e]
    assert total == 1
    for e in range(1, M+1):
        assert Ea[e] == 0, (L,e,Ea[e])
        assert Ea2[e] == v*v/L, (L,e,Ea2[e], v*v/L)
    for d in range(1, M+1):
        for e in range(1, M+1):
            expect = v*v/L if e == d else F(0)
            assert Ed[d][e] == expect, (L,d,e,Ed[d][e],expect)
    # conditional expectation norms ||E[a_d|a_e]||^2 under P_A
    condmax = F(0)
    for e in range(1, M+1):
        for d in range(1, M+1):
            if d == e: continue
            nrm = F(0)
            for s,(pw,*vals) in cond_num[e].items():
                # vals[k] = sum of prob*a_{k+1} over group (vals[0] <-> lag 1)
                nrm += vals[d-1]**2 / pw
            condmax = max(condmax, nrm)
            print(f"  L={L} ||E[a_{d}|a_{e}]||^2 = {float(nrm):.6g}  (xL^2={float(nrm)*L*L:.4g})")
    print(f"L={L}: Ea2 exact OK; Ed means exact OK; Ea4*L^2/v^4 = "
          f"{[float(Ea4[e]*L*L/(v**4)) for e in range(1,M+1)]}; max cond norm^2 xL^2 = {float(condmax)*L*L:.4g}")

def conv_check(rng):
    for trial in range(200):
        L = rng.randint(5, 40)
        u = [rng.randint(-3200, 3200) for _ in range(L)]
        # linear convolution of reversed u with u
        rev = u[::-1]
        conv = [0]*(2*L-1)
        for i,x in enumerate(rev):
            for j,y in enumerate(u):
                conv[i+j] += x*y
        # cyclic lag e sum_j u_j u_{(j+e)%L}; linear lag sums:
        # conv[L-1+e] = sum_j u_j u_{j+e} (j+e<L) ... derive & test both parts
        for e in range(L):
            lin_e = sum(u[j]*u[j+e] for j in range(L-e))          # pairs with j+e<L
            wrap = sum(u[j]*u[j+e-L] for j in range(L-e, L)) if e>0 else 0  # pairs wrapping past end
            cyc = sum(u[j]*u[(j+e) % L] for j in range(L))
            assert lin_e + wrap == cyc, (L,e,lin_e,wrap,cyc)
            if e>0:
                assert conv[L-1+e] == lin_e, (conv[L-1+e], lin_e)
                assert conv[e-1] == wrap, (conv[e-1], wrap)
    print("convolution/cyclic identity: 200 seeded trials OK")

def mc_trial(L, d, n, seed):
    rng = random.Random(seed)
    # simulate: truth S_d (C at 0,d else A), uniform shift, 5% noise:
    # clean letter a -> observed: a w.p.19/20 else each other 1/60.
    clean_base = [1 if i in (0,d) else 0 for i in range(L)]  # 0=A,1=C (letters 2,3 only via noise)
    M = (L-1)//2
    acc = [0.0]*(M+1)
    zmap = {0:-56/57, 1:56.0, 2:0.0, 3:0.0}
    for _ in range(n):
        shift = rng.randrange(L)
        obs = []
        for j in range(L):
            a = clean_base[(j+shift) % L]
            r = rng.random()
            if r < 19/20: o = a
            else:
                others = [x for x in range(4) if x != a]
                o = others[rng.randrange(3)]
            obs.append(zmap[o])
        for e in range(1, M+1):
            s = 0.0
            for j in range(L): s += obs[j]*obs[(j+e) % L]
            acc[e] += s/L
    est = max(range(1, M+1), key=lambda e: acc[e])
    print(f"MC L={L} d={d} n={n} seed={seed}: argmax={est} {'OK' if est==d else 'MISS'}")
    return est == d

if __name__ == "__main__":
    v = check_moments()
    for L in (5, 6, 7):
        pair_average_check(L, v)
    for L in (5,6,7,8):
        enum_checks(L, v)
    conv_check(random.Random(12345))
    ok = [mc_trial(24,7,4000,1), mc_trial(30,3,6000,2), mc_trial(18,8,3000,3)]
    print("MC successes:", ok, "(evidence only, not a proof)")
    print("ALL VERIFIER CHECKS PASSED")
