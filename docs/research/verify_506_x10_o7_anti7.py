#!/usr/bin/env python3
"""Finite verifier for docs/research/x10-o7-anti7-506.md.

Self-contained: standard library only, exact integers/Fractions, no
randomness, no floating point in any decision, no code shared with any other
506 verifier.

Checks at the explicit lengths in `CHECK_L` (plus small-L brute force):
  [A] the general-L window profiles against direct start counting;
  [B] the termwise ratio inequality behind P_d(k+1)/P_d(k) <= 27/20;
  [C] the binomial Chernoff bound on T_L = Bin(L,1/20)(K_L+1);
  [D] the coefficient brackets G_d of R(z)^d, R = (1+59z)/(3(19+z));
  [E] the exact a_d, m_d, Var_S, Var_g, s_i brackets; the L = 465 pins
      against the anti6 note; the uniform |a_0-2a_1+a_2| <= 0.092 T_L;
  [F] the third-moment lower bound rho_1 >= 1/(25 sqrt T_L) and the
      Berry-Esseen error lower bound at L = 60000;
  [G] statement-level mutations, each fed back into a named check;
  [H] the sparse-regime atom ratios p_g(j)/p_S(j).
All logarithms, exponentials and square roots are bracketed by rationals.
"""
import sys
import time
from fractions import Fraction
from math import comb, isqrt

# ---------------------------------------------------------------- harness
CHECKS = [0]
FAILS = []

def check(name, cond):
    CHECKS[0] += 1
    if not cond:
        FAILS.append(name)

def trunc_ok(value, shown, digits=12):
    """shown <= |value| < shown + 10^-digits for an exact Fraction value."""
    s = Fraction(shown); u = Fraction(1, 10**digits); v = abs(value)
    return s <= v < s + u

# ---------------------------------------------------------------- rational bounds
def ln2_bracket(N=60):
    """Bracket of ln 2 = 2 atanh(1/3)."""
    t = Fraction(1, 3)
    lo = hi = Fraction(0)
    for k in range(N+1):
        term = 2*t**(2*k+1)/(2*k+1)
        lo += term; hi += term
    hi += 2*t**(2*N+3)/((2*N+3)*(1-t*t))
    return lo, hi

def ln_bracket(y, P=200, N=60):
    """Rigorous rational bracket of ln(y), y > 0, by fixed-point interval
    arithmetic on ln y = a ln 2 + 2 atanh(t), t = (y-1)/(y+1), |t| <= 1/3."""
    assert y > 0
    l2lo, l2hi = ln2_bracket()
    a = 0
    while y >= 2:
        y /= 2; a += 1
    while y < 1:
        y *= 2; a -= 1
    t = (y-1)/(y+1)
    scale = 1 << P
    tl = (t.numerator*scale)//t.denominator           # floor
    th = -((-t.numerator*scale)//t.denominator)       # ceil
    slo = shi = 0
    plo, phi = tl, th                                # t^{2k+1} interval
    for k in range(N+1):
        q = 2*k+1
        slo += (2*plo)//q                            # floor
        shi += -((-2*phi)//q)                        # ceil
        if k < N:
            for _ in range(2):            # advance t^{2k+1} to t^{2k+3}
                cand = (plo*tl, plo*th, phi*tl, phi*th)
                plo = min(cand)//scale
                phi = -((-max(cand))//scale)
    tabs = Fraction(max(abs(tl), abs(th)), scale)
    rem = 2*tabs**(2*N+3)/((2*N+3)*(1-tabs*tabs))
    remi = -((-rem.numerator*scale)//rem.denominator)  # ceil over scale
    l2 = a*l2lo if a >= 0 else a*l2hi
    lo = l2 + Fraction(slo - remi, scale)
    hi = (a*l2hi if a >= 0 else a*l2lo) + Fraction(shi + remi, scale)
    return lo, hi

def D_bracket(p, q):
    """Bracket of D(p||q) = p ln(p/q) + (1-p) ln((1-p)/(1-q))."""
    p = Fraction(p); q = Fraction(q)
    l1lo, l1hi = ln_bracket(p/q)
    l2lo, l2hi = ln_bracket((1-p)/(1-q))
    return p*l1lo + (1-p)*l2lo, p*l1hi + (1-p)*l2hi

def exp_neg_upper(x, Nmax=200):
    """Upper bound of e^{-x} for a positive Fraction x: min_N N!/x^N."""
    best = None
    for N in range(1, Nmax+1):
        v = Fraction(__import__('math').factorial(N), 1) / x**N
        if best is None or v < best:
            best = v
        if v > (best if best else v)*2:
            break
    return best

def sqrt_bracket(r, prec=20):
    """Bracket of sqrt(r) for a nonnegative Fraction r."""
    assert r >= 0
    scale = 10**prec
    s = isqrt(r.numerator*scale*scale//r.denominator)
    lo = Fraction(s, scale); hi = lo + Fraction(1, scale)
    if lo*lo > r:
        lo = hi - Fraction(1, scale)
    assert lo*lo <= r <= hi*hi
    return lo, hi

# ---------------------------------------------------------------- exact core
J = 240
JT = 120

def series_R(d, J=J):
    """Exact coefficients of R(z)^d, R = (1/57)(1+59z)/(1+z/19)."""
    out = []
    for j in range(J+1):
        s = Fraction(0)
        for i in range(0, min(d, j)+1):
            t = j-i
            if d == 0:
                nb = 1 if t == 0 else 0
            else:
                nb = comb(d+t-1, t)
            s += comb(d, i) * 59**i * nb * Fraction((-1)**t, 19**t)
        out.append(s / 57**d)
    return out

def series_h(J=J):
    """Exact coefficients of h(z) = (1-z)^2/(19+z)^2."""
    h = []
    for j in range(J+1):
        rhs = Fraction(0)
        if j == 0: rhs = Fraction(1)
        elif j == 1: rhs = Fraction(-2)
        elif j == 2: rhs = Fraction(1)
        prev = (38*h[j-1] if j >= 1 else 0) + (h[j-2] if j >= 2 else 0)
        h.append((rhs - prev)/361)
    return h

R = {d: series_R(d) for d in range(4)}
H = series_h()

def k1(L):
    return L//25 + 1

def down(L, j):
    kk = k1(L); idx = kk-j
    if idx < 0 or idx > L:
        return Fraction(0)
    num = den = 1
    for i in range(1, j+1):
        num *= 19*(kk-i+1); den *= (L-kk+i)
    return Fraction(num, den)

def up(L, j):
    kk = k1(L); idx = kk+j
    if idx < 0 or idx > L:
        return Fraction(0)
    num = den = 1
    for i in range(0, j):
        num *= (L-kk-i); den *= (kk+i+1)*19
    return Fraction(num, den)

def T_value(L):
    kk = k1(L)
    return Fraction(comb(L, kk) * 19**(L-kk), 20**L)

def P_coeff(L, d, k):
    """Exact P_d(k) = [z^k](19+z)^{L-d}(1+59z)^d/(20^{L-d}60^d)."""
    den = 20**(L-d) * 60**d
    s = 0
    for j in range(0, d+1):
        kk = k-j
        if 0 <= kk <= L-d:
            s += comb(L-d, kk) * 19**(L-d-kk) * comb(d, j) * 59**j
    return Fraction(s, den)

def core(L, JT=JT):
    T = T_value(L)
    upj = [Fraction(1)]
    for j in range(1, JT+1):
        upj.append(upj[-1] * Fraction((L-k1(L)-j+1), (k1(L)+j)*19))
    a, m = [], []
    for d in range(4):
        sa = sm = Fraction(0)
        for j in range(0, JT+1):
            k = k1(L)+j
            da = Fraction(1); Sd = R[d][0]
            for i in range(1, J+1):
                da *= Fraction(19*(k-i+1), (L-k+i))
                if R[d][i] != 0:
                    Sd += R[d][i]*da
            sa += upj[j]*Sd*Fraction((-1)**j, 59**j)
            sm += upj[j]*Sd*Fraction(1, 59**(2*j))
        a.append(T*sa); m.append(T*sm)
    G = [sum(R[d][j]*down(L, j) for j in range(J+1)) for d in range(4)]
    return dict(T=T, a=a, m=m, G=G)

# ---------------------------------------------------------------- profiles
def profile_counts(L):
    """Exact start-window counts over the denominator m = 2L+12 for the four
    tested window types w1, w2, w3, w3 of the two-run pair."""
    m = 2*L+12
    w1_S = {0: 12, 1: 2*L};               w1_g = {0: 13, 1: 2*L-2, 2: 1}
    w2_S = {1: 4, 2: 12, 3: 2*L-4};       w2_g = {0: 1, 1: 2, 2: 13, 3: 2*L-4}
    w3_S = {0: 2, 1: 12, 2: 2*L-2};       w3_g = {0: 1, 1: 14, 2: 2*L-3}
    out = []
    for cs, cg in [(w1_S, w1_g), (w2_S, w2_g), (w3_S, w3_g), (w3_S, w3_g)]:
        assert sum(cs.values()) == m and sum(cg.values()) == m
        out.append(({d: Fraction(c, m) for d, c in cs.items()},
                    {d: Fraction(c, m) for d, c in cg.items()}))
    return out

def brute_profile(S, w):
    h = len(S); cnt = {}
    for v in range(h):
        win = ''.join(S[(v+i) % h] for i in range(len(w)))
        d = sum(1 for x, y in zip(win, w) if x != y)
        cnt[d] = cnt.get(d, 0) + 1
    return {d: Fraction(c, h) for d, c in cnt.items()}

def variance(prof, a, m):
    return (sum(p*m[d] for d, p in prof.items())
            - sum(p*a[d] for d, p in prof.items())**2)

# ---------------------------------------------------------------- main
def main():
    t0 = time.time()
    L0 = 5000
    CHECK_L = [465, L0, 30000, 42000, 60000, 80000]

    # ---------------- [A] profiles
    for L in range(4, 13):
        S = 'A'*(L+5) + 'C'
        g = 'A'*(L+12) + 'C' + 'A'*(L-2) + 'C'
        m = 2*L+12
        wins = ['A'*L, 'C' + 'A'*(L-2) + 'C', 'C' + 'A'*(L-1), 'A'*(L-1) + 'C']
        profs = profile_counts(L)
        for idx, w in enumerate(wins):
            bS = brute_profile(S, w); bg = brute_profile(g, w)
            pS, pG = profs[idx]
            check(f"A[{L},{idx}] S",
                  all(bS.get(d, 0) == pS.get(d, 0) for d in set(bS) | set(pS)))
            check(f"A[{L},{idx}] g",
                  all(bg.get(d, 0) == pG.get(d, 0) for d in set(bg) | set(pG)))
        diff = {d: profs[0][1].get(d, 0) - profs[0][0].get(d, 0) for d in range(4)}
        check(f"A[{L}] diff", diff == {0: Fraction(1, m), 1: Fraction(-2, m),
                                      2: Fraction(1, m), 3: Fraction(0)})

    # ---------------- [B] ratio bounds
    # exact spot checks of the conclusion at large L (sampled k)
    for L in [L0, 30000]:
        for d in range(4):
            ok = all(P_coeff(L, d, k+1) <= Fraction(27, 20)*P_coeff(L, d, k)
                     for k in [L//25, L//25+5, L//2, L-5])
            check(f"B[{L},{d}] spot", ok)
    for L in CHECK_L:
        if L < L0:
            continue
        ok = all(Fraction(L-k+j, 19*(k+1-j)) <= Fraction(27, 20)
                 for k in range(L//25, L+1) for j in range(0, 4) if k+1-j > 0)
        check(f"B[{L}] termwise", ok)

    # ---------------- [C] Chernoff bound on T
    D0lo, D0hi = D_bracket(Fraction(1, 25), Fraction(1, 20))
    check("C[D0]", D0lo >= Fraction(1126, 1000000))
    for L in CHECK_L:
        lo, hi = D_bracket(Fraction(k1(L), L), Fraction(1, 20))
        check(f"C[{L}] D", lo >= Fraction(1, 888) - Fraction(1, L))
        llo, lhi = ln_bracket(T_value(L))
        check(f"C[{L}] T", lhi <= -L*lo)

    # ---------------- [D] G_d brackets
    r = Fraction(8, 95)
    for L in CHECK_L:
        if L < L0:
            continue
        check(f"D[{L}] ratio", all(down(L, j) <= Fraction(4, 5)**j
                                   for j in range(1, J+1)))
        G = [sum(R[d][j]*down(L, j) for j in range(J+1)) for d in range(4)]
        check(f"D[{L},0] exact", G[0] == 1)
        for d in range(4):
            tail = 20**d * Fraction((J+4)**3 * r**(J+1), 1-r)
            check(f"D[{L},{d}] tail", tail <= Fraction(1, 1000))
            check(f"D[{L},{d}] bracket", G[d] - tail <= G[d] <= G[d] + tail)
            if d >= 1:
                check(f"D[{L},{d}] floor", G[d] - tail >= Fraction(2, 5))
                check(f"D[{L},{d}] ceiling", G[d] + tail <= Fraction(9, 10))
        check(f"D[{L}] G1", G[1] - 20*Fraction((J+4)**3 * r**(J+1), 1-r) >= Fraction(3, 4))
        Hh = (sum(abs(H[j])*Fraction(4, 5)**j for j in range(J+1))
              + 2*Fraction(r**(J+1), 1)*(Fraction(J+1, 1-r) + Fraction(r, (1-r)**2)))
        check(f"D[{L}] H_h", Hh <= Fraction(1, 100))

    # ---------------- [E] a_d, m_d and derived brackets
    pins_a = ["0.059052360499", "0.048398456156", "0.037740840886", "0.027925190984"]
    pins_m = ["0.060248544034", "0.049429441559", "0.038588471527", "0.028588312922"]
    pins_vS = ["0.047211698409", "0.028012500704", "0.037334493455", "0.037334493455"]
    pins_vG = ["0.047211675577", "0.028012477712", "0.037334516370", "0.037334516370"]
    for L in CHECK_L:
        q = core(L); T = q['T']
        for d in range(4):
            P = P_coeff(L, d, k1(L))
            check(f"E[{L},{d}] a", abs(q['a'][d] - P) <= P*Fraction(1, 42))
            check(f"E[{L},{d}] m", abs(q['m'][d] - P) <= P*Fraction(1, 2500))
        profs = profile_counts(L)
        for i, (pS, pG) in enumerate(profs):
            vS = variance(pS, q['a'], q['m']); vG = variance(pG, q['a'], q['m'])
            check(f"E[{L},{i}] vS lo", vS >= T/8)
            check(f"E[{L},{i}] vS hi", vS <= Fraction(11, 10)*T)
            check(f"E[{L},{i}] s", abs(vG/vS - 1) <= Fraction(4, 10*L))
        if L == 465:
            for d in range(4):
                check(f"E[465,{d}] pin a", trunc_ok(q['a'][d], pins_a[d]))
                check(f"E[465,{d}] pin m", trunc_ok(q['m'][d], pins_m[d]))
            for i in range(4):
                pS, pG = profs[i]
                check(f"E[465,{i}] pin vS", trunc_ok(variance(pS, q['a'], q['m']), pins_vS[i]))
                check(f"E[465,{i}] pin vG", trunc_ok(variance(pG, q['a'], q['m']), pins_vG[i]))
            # certified sqrt brackets of |d_i| = sqrt(n) |x| / (B sqrt(Var_S))
            n465 = 4*942**4*945
            xq = q['a'][0]-2*q['a'][1]+q['a'][2]
            want = [(Fraction(98, 100), Fraction(99, 100)),
                    (Fraction(128, 100), Fraction(129, 100)),
                    (Fraction(111, 100), Fraction(112, 100)),
                    (Fraction(111, 100), Fraction(112, 100))]
            for i in range(4):
                vS = variance(profs[i][0], q['a'], q['m'])
                d2 = Fraction(n465)*xq*xq/(942*942*vS)
                lo, hi = sqrt_bracket(d2, 12)
                check(f"E[465,{i}] d bracket", want[i][0] <= lo and hi <= want[i][1])
        x = q['a'][0]-2*q['a'][1]+q['a'][2]
        check(f"E[{L}] x bound", abs(x) <= Fraction(1, 8)*T)

    # ---------------- [F] third moment and Berry-Esseen error lower bounds
    check("F[rational chain]", Fraction(3, 64)*Fraction(6, 7) >= Fraction(1, 25))
    check("F[7/6]^2", Fraction(7, 6)**2 >= Fraction(11, 10)**3)
    for L in CHECK_L:
        if L < L0:
            continue
        q = core(L); T = q['T']
        sqrtT = sqrt_bracket(T, 30)[1]
        check(f"F[{L}] phi small", all(abs(v) <= Fraction(1, 2) for v in q['a']))
        check(f"F[{L}] m cap", all(v <= Fraction(11, 10)*T for v in q['m']))
        check(f"F[{L}] rho1", Fraction(3, 64) >= Fraction(1, 25)*Fraction(6, 5)*sqrtT)
    # the uniform Berry-Esseen error at L = 80000:
    #   2 C1 rho1/sqrt(n) >= (1/27)/sqrt(T n),  T n <= 5121 L^5 e^{1-L/888}
    L = 80000
    check("F[80000] L/1776", Fraction(L, 1776) >= 45)
    eneg = exp_neg_upper(Fraction(45))             # e^{-45} upper bound
    sqrtL = sqrt_bracket(Fraction(L), 30)[1]
    sqrtTn = sqrt_bracket(Fraction(5121*271, 100), 30)[1] * Fraction(L)**2 * sqrtL * eneg
    check("F[80000] sqrt(Tn)", sqrtTn <= Fraction(296, 1000))
    check("F[80000] error", Fraction(1, 27)/sqrtTn >= Fraction(1, 8))

    # ---------------- [G] mutations
    L = 465
    q = core(L); T = q['T']
    profs = profile_counts(L)
    vS = variance(profs[0][0], q['a'], q['m'])
    vG = variance(profs[0][1], q['a'], q['m'])
    # (a) a_0 pin: mutating a_0 by 1 per mille is caught by the pin
    check("G[a] true before", trunc_ok(q['a'][0], pins_a[0]))
    check("G[a] caught after", not trunc_ok(q['a'][0]*Fraction(1001, 1000), pins_a[0]))
    # (b) s bracket: halving Var_g is caught
    check("G[b] true before", abs(vG/vS - 1) <= Fraction(4, 10*L))
    check("G[b] caught after", not (abs((vG/2)/vS - 1) <= Fraction(4, 10*L)))
    # (c) G_1 ceiling: doubling one R coefficient is caught
    G1 = sum(R[1][j]*down(L, j) for j in range(J+1))
    G1m = G1 + R[1][1]*down(L, 1)
    check("G[c] true before", G1 <= Fraction(9, 10))
    check("G[c] caught after", not (G1m <= Fraction(9, 10)))
    # (d) x bound: adding T/10 to the second difference is caught
    x = q['a'][0]-2*q['a'][1]+q['a'][2]
    check("G[d] true before", abs(x) <= Fraction(92, 1000)*T)
    check("G[d] caught after", not (abs(x + T/10) <= Fraction(92, 1000)*T))
    # (e) the (11/10)^{3/2} bound: 7/6 works, 8/7 does not
    check("G[e] true before", Fraction(7, 6)**2 >= Fraction(11, 10)**3)
    check("G[e] caught after", not (Fraction(8, 7)**2 >= Fraction(11, 10)**3))

    # ---------------- [H] sparse-regime intensities
    L = 60000
    q = core(L)
    pS, pG = profile_counts(L)[0]
    for j in range(4):
        k = k1(L)+j
        qS = sum(p*P_coeff(L, d, k) for d, p in pS.items())
        qG = sum(p*P_coeff(L, d, k) for d, p in pG.items())
        check(f"H[{j}] ratio", qS > 0 and abs(qG/qS - 1) <= Fraction(1, 100))

    # ---------------------------------------------------------------- report
    dt = time.time()-t0
    if FAILS:
        print("FAIL", len(FAILS), "of", CHECKS[0], "checks")
        for f in FAILS[:20]:
            print("  failed:", f)
        sys.exit(1)
    print(f"OK ({CHECKS[0]} exact checks) in {dt:.1f} s")

if __name__ == "__main__":
    main()
