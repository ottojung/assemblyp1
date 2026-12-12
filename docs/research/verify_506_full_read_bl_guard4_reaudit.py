#!/usr/bin/env python3
"""Independent exact re-audit verifier for the repaired guard4 note (#506).

Re-audits docs/research/full-read-bl-guard4-506.md at e35297af
(origin/research/506-s49-g4fix-20261212) against the audit at 456ceb67.
Standard library only; every decision is exact Fraction/integer arithmetic.
Decimal printouts are labelled NUMERIC.  This script is written from the
definitions in the audited notes; it imports nothing from the shipped
guard4 verifier.  Run: python3 docs/research/verify_506_full_read_bl_guard4_reaudit.py
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial

NOK = 0


def ok(msg):
    global NOK
    NOK += 1
    print(f"[ok] {msg}")


# ---------------------------------------------------------------- [A]
print("== [A] channel, inverse, noise moments, log brackets ==")
# K(a,a)=19/20, K(a,b)=1/60 (eps=1/20); invert K by exact Gauss-Jordan.
K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)] for a in range(4)]
aug = [row[:] + [Fraction(1) if i == j else Fraction(0) for j in range(4)] for i, row in enumerate(K)]
for col in range(4):
    piv = next(r for r in range(col, 4) if aug[r][col] != 0)
    aug[col], aug[piv] = aug[piv], aug[col]
    pv = aug[col][col]
    aug[col] = [x / pv for x in aug[col]]
    for r in range(4):
        if r != col and aug[r][col] != 0:
            f = aug[r][col]
            aug[r] = [x - f * y for x, y in zip(aug[r], aug[col])]
M = [row[4:] for row in aug]
assert M == [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)] for a in range(4)]
assert all(sum(K[a][c] * M[c][b] for c in range(4)) == (1 if a == b else 0)
           for a in range(4) for b in range(4))
ok("K inverse by own Gauss-Jordan: M=59/56 diag, -1/56 off; K M = I")
lam = 1 - Fraction(1, 20) * Fraction(4, 3)
assert lam == Fraction(14, 15) and lam * lam == Fraction(196, 225)
ok("lambda=14/15, lambda^2=196/225, lambda^2/2=98/225")


def qvec(s):
    q = [Fraction(1, 60)] * 4
    q[s] = Fraction(19, 20)
    return q


def eta_moments(s):
    """Exact moments of eta = e_Y - q_s over Y~q_s, by enumeration."""
    q = qvec(s)
    C = [[Fraction(0)] * 4 for _ in range(4)]
    e2 = e4 = Fraction(0)
    third = [Fraction(0)] * 4
    for y in range(4):
        eta = [(Fraction(1) if a == y else Fraction(0)) - q[a] for a in range(4)]
        n2 = sum(v * v for v in eta)
        e2 += q[y] * n2
        e4 += q[y] * n2 * n2
        for a in range(4):
            third[a] += q[y] * eta[a] * n2
        for a in range(4):
            for b in range(4):
                C[a][b] += q[y] * eta[a] * eta[b]
    return C, e2, e4, third


Cs, thirds = [], []
for s in range(4):
    C, e2, e4, third = eta_moments(s)
    Cs.append(C)
    thirds.append(third)
    assert e2 == Fraction(29, 300), (s, e2)
    assert e4 == Fraction(15737, 90000) and e4 <= Fraction(1, 5), (s, e4)
    assert sum(C[a][a] for a in range(4)) == Fraction(29, 300)
    for a in range(4):
        want = Fraction(-133, 1500) if a == s else Fraction(133, 4500)
        assert third[a] == want, (s, a, third[a])
ok("per clean letter: E||eta||^2=29/300, E||eta||^4=15737/90000<=1/5, tr C=29/300")
ok("third moments E[eta_a||eta||^2]: -133/1500 (a=s), 133/4500 (a!=s); "
   "4*(difference)= -532/1125 (asserted below from the values)")

def frob(A, B):
    return sum(A[a][b] * B[a][b] for a in range(4) for b in range(4))

inners = {(s, t): frob(Cs[s], Cs[t]) for s in range(4) for t in range(4)}
assert all(v == Fraction(137, 30000) for (s, t), v in inners.items() if s == t)
assert all(v == Fraction(2131, 810000) for (s, t), v in inners.items() if s != t)
assert max(inners.values()) <= Fraction(1, 200) and min(inners.values()) >= Fraction(1, 400)
assert 4 * (Fraction(-133, 1500) - Fraction(133, 4500)) == Fraction(-532, 1125)
ok("Frobenius inners: same=137/30000, diff=2131/810000, all in [1/400,1/200]")

# E[M(a,Y)^2 | clean alpha]: exact enumeration over Y.
m2vals = set()
for alpha in range(4):
    q = qvec(alpha)
    for a in range(4):
        v = sum(q[y] * M[a][y] ** 2 for y in range(4))
        m2vals.add(v)
assert m2vals == {Fraction(3307, 3136), Fraction(59, 3136)}
assert Fraction(3307, 3136) ** 2 < 4
ok("E[M(a,Y)^2|clean] in {3307/3136, 59/3136}; max^2=(3307/3136)^2<4 (lag Var<=4)")

# ln2 bracket via ln2 = 2*atanh(1/3), geometric tail (all terms positive).
x = Fraction(1, 3)
N = 40
partial = sum(x ** (2 * k + 1) / (2 * k + 1) for k in range(N))
tail = x ** (2 * N + 1) / ((2 * N + 1) * (1 - x * x))
lo, hi = 2 * partial, 2 * (partial + tail)
assert Fraction(693147, 1000000) < lo and hi < Fraction(693148, 1000000)
assert lo > Fraction(1, 2) and hi < Fraction(7, 10)
ok(f"ln2 bracket lo={float(lo):.9f} hi={float(hi):.9f} (NUMERIC) in "
   "(0.693147,0.693148); 1/2<ln2<7/10")

# ln 18 < 29/10: e^(29/10) exceeds its 9-term Taylor partial sum, which exceeds 18.
xs = Fraction(29, 10)
exppart = sum(xs ** k / factorial(k) for k in range(9))
assert exppart > 18
ok(f"e^(29/10) > partial sum (k<=8) = {float(exppart):.6f} (NUMERIC) > 18, so ln18<29/10")

# ---------------------------------------------------------------- [B]
print("== [B] Lemma 4.1 finite sanity (evidence only) and range boundary ==")

def primitive(w):
    n = len(w)
    return len({tuple(w[(r + j) % n] for j in range(n)) for r in range(n)}) == n

def w_block(w, L):
    """Sum_a Var(count_a of missing length-(h-L) blocks), uniform starts."""
    h = len(w)
    g0 = h - L
    tot = Fraction(0)
    for a in set(w):
        vals = [sum(1 for j in range(g0) if w[(r + j) % h] == a) for r in range(h)]
        mean = Fraction(sum(vals), h)
        tot += sum((Fraction(v) - mean) ** 2 for v in vals) / h
    return tot

checked = 0
for alpha_size, hmax in ((2, 8), (3, 6)):
    for h in range(3, hmax + 1):
        for w in product(range(alpha_size), repeat=h):
            if not primitive(w):
                continue
            for L in range(2, h):
                g0 = h - L
                W = w_block(w, L)
                Eg = sum(1 for i in range(h) if w[(i + g0) % h] != w[i])
                assert W >= min(Fraction(1, 2), Fraction(Eg, 2 * h)), (w, L, W, Eg)
                assert W >= Fraction(1, h), (w, L, W)
                checked += 1
ok(f"Lemma 4.1 inequality W_block>=min(1/2,E_g/(2h))>=1/h on {checked} "
   "primitive (word,L) cases (finite evidence; proof is analytic)")

assert 225 ** 2 * 11856 == 600210000 <= 24500 ** 2 == 600250000 < 600260625 == 225 ** 2 * 11857
for b in (22, 40, 80):
    assert 3 * b - (2 * b - 2) == b + 2          # Miss adjacency positions
    assert 2 * b - 4 > b + 2                     # three-segment span (b>=22)
ok("boundary 225^2*11856=600210000<=24500^2=600250000<600260625=225^2*11857; "
   "Miss arc has b+2 adjacency positions (not b+1), and 2b-4>b+2")

# Lemma 4.2 coefficient re-derivation (see reaudit note Section 1.3):
# Var(Z) <= [L/5+L^2/100] + (116/300)L*gap + (532/1125)L^2 + 2L^2*gap
#         <= L^2*[1/100 + 532/1125 + 1/(5L)] + L^2*gap*[2 + 116/(300L)]   (L>=1)
assert Fraction(1, 100) + Fraction(532, 1125) + Fraction(1, 5 * 18) <= 1
assert 2 + Fraction(116, 300 * 18) <= 3
ok("Lemma 4.2 re-derived: constant coeff 1/100+532/1125+1/(5L)<=1 and "
   "gap coeff 2+116/(300L)<=3 at L>=18, hence Var(Z)<=L^2(1+3*gap_full)")

# ---------------------------------------------------------------- [C]
print("== [C] defect family: exact gaps and Var(Z) scale ==")

def build(H, starts):
    w = [i % 2 for i in range(H)]
    for p in starts:
        assert [w[(p + j) % H] for j in range(4)] == [0, 1, 0, 1]
        w[(p + 1) % H] = 0
        w[(p + 2) % H] = 1
    return w

def cyclic_counts(w, k):
    n = len(w)
    return Counter(tuple(w[(r + j) % n] for j in range(k)) for r in range(n))

def lag_pair(w, t, a, b):
    n = len(w)
    return Fraction(sum(1 for i in range(n) if w[i] == a and w[(i + t) % n] == b), n)

def var_z_family(b):
    """Exact Var(Z) for candidate T_b under S_b, via the conditional decomposition.
    Returns (VarZ, mean covariance contribution over uniform windows)."""
    H, L = 3 * b, 2 * b
    S = build(H, [0, b - 2, 2 * b - 2])
    var_eta2 = Fraction(15737, 90000) - Fraction(29, 300) ** 2
    isame, idiff = Fraction(137, 30000), Fraction(2131, 810000)
    egiven, vgiven = [], []
    for r in range(H):
        W = [S[(r + j) % H] for j in range(L)]
        nA = W.count(0)
        nC = L - nA
        dev = Fraction(nA) - Fraction(L, 2)
        assert dev in (Fraction(-1), Fraction(0), Fraction(1))
        Mvec = [lam * dev, -lam * dev, Fraction(0), Fraction(0)]
        eg = Fraction(29 * L, 300) + lam * lam * 2 * dev * dev
        diag = L * var_eta2
        off = 4 * (Fraction(nA * (nA - 1) // 2) * isame + Fraction(nC * (nC - 1) // 2) * isame
                   + Fraction(nA * nC) * idiff)
        mh = Fraction(0)
        covm = Fraction(0)
        for s_letter, cnt in ((0, nA), (1, nC)):
            if cnt == 0:
                continue
            quad = sum(Mvec[a] * Cs[s_letter][a][bb] * Mvec[bb]
                       for a in range(4) for bb in range(4))
            mh += cnt * quad
            covm += cnt * sum(Mvec[a] * thirds[s_letter][a] for a in range(4))
        vgiven.append(diag + off + 4 * mh + 4 * covm)
        egiven.append((eg, 4 * covm))
    mean_v = sum(vgiven) / H
    mean_e = sum(e for e, _ in egiven) / H
    var_e = sum((e - mean_e) ** 2 for e, _ in egiven) / H
    mean_cov = sum(c for _, c in egiven) / H
    return mean_v + var_e, mean_cov

for b in (22, 40, 80):
    H, L = 3 * b, 2 * b
    S = build(H, [0, b - 2, 2 * b - 2])
    T = build(L, [0, b - 2])
    assert len(S) == H and len(T) == L and primitive(S) and primitive(T)
    mers = {tuple(S[(r + j) % H] for j in range(L - 1)) for r in range(H)}
    assert len(mers) == H
    ok(f"b={b}: |S|={H}, |T|={L}, both primitive; S has {H} distinct cyclic (L-1)-mers")
    for k in range(1, 18):
        cS, cT = cyclic_counts(S, k), cyclic_counts(T, k)
        assert all(Fraction(cS.get(p, 0), H) == Fraction(cT.get(p, 0), L)
                   for p in set(cS) | set(cT)), k
    ok(f"b={b}: cyclic frequencies agree at every order 1..17 (E17, hence E9)")
    W = w_block(S, L)   # missing blocks have length b=H-L
    assert W == Fraction(8, 3 * b), W
    assert lam * lam * W == Fraction(3136, 675 * L)
    ok(f"b={b}: W_block={W}=8/(3b); letter gap lambda^2*W={lam*lam*W}=3136/(675L)")
    # Linear 9-mer count variances in length-L windows (uniform starts on the truth).
    def window_vars(X):
        n = len(X)
        Mlen = L - 8
        supp = sorted({tuple(X[(r + j) % n] for j in range(9)) for r in range(n)})
        idx = {w: i for i, w in enumerate(supp)}
        vecs = []
        for r in range(n):
            v = [0] * len(supp)
            for x0 in range(Mlen):
                mer = tuple(X[(r + x0 + j) % n] for j in range(9))
                v[idx[mer]] += 1
            vecs.append(v)
        mean = [Fraction(sum(v[i] for v in vecs), n) for i in range(len(supp))]
        diag = [sum((Fraction(v[i]) - mean[i]) ** 2 for v in vecs) / n for i in range(len(supp))]
        return supp, diag
    suppS, dS = window_vars(S)
    suppT, dT = window_vars(T)
    assert suppS == suppT and len(suppS) == 12
    pure = [(0, 1, 0, 1, 0, 1, 0, 1, 0), (1, 0, 1, 0, 1, 0, 1, 0, 1)]
    diffs = [dS[i] - dT[i] for i in range(len(suppS))]
    assert all(d == 0 for i, d in enumerate(diffs) if suppS[i] not in pure)
    assert all(diffs[suppS.index(p)] == Fraction(4, 3 * b) for p in pure)
    dmu = sum(diffs) / Fraction((L - 8) ** 2)
    assert dmu == Fraction(16, 3 * L * (L - 8) ** 2)
    # pure-pattern Var(T_w) difference: count-var diff 4/(3b) over M^2=(2b-8)^2=4(b-4)^2
    tw = Fraction(4, 3 * b) / Fraction((L - 8) ** 2)
    assert tw == Fraction(1, 3 * b * (b - 4) ** 2)
    assert tw == Fraction(8, 3 * L ** 3) * Fraction(L, L - 8) ** 2
    ok(f"b={b}: defect-pattern count vars agree; pure diffs 4/(3b) each; "
       f"Delta_mu={dmu}=16/(3L(L-8)^2) NUMERIC={float(dmu):.3e}")
    def eq(w, t):
        return lag_pair(w, t, 0, 0) + lag_pair(w, t, 1, 1)
    d1 = eq(S, b + 1) - eq(S, 1)
    d2 = eq(S, b + 2) - eq(S, 2)
    d3 = eq(S, b + 3) - eq(S, 3)
    assert (d1, d2, d3) == (Fraction(4, 3 * L), Fraction(8, 3 * L), Fraction(-4, 3 * L))
    daa = lag_pair(S, b + 1, 0, 0) - lag_pair(T, 1, 0, 0)
    dcc = lag_pair(S, b + 1, 1, 1) - lag_pair(T, 1, 1, 1)
    assert daa == dcc == Fraction(1, 3 * b) and daa + dcc == d1
    ok(f"b={b}: lag equality gaps {d1},{d2},{d3} = 4/(3L),8/(3L),-4/(3L); "
       f"per-letter Delta_1 A=C={daa}=1/(3b) (sum 2/(3b)=4/(3L))")
    ok(f"b={b}: pure-pattern Var(T_w) difference {tw}=1/(3b(b-4)^2)=(8/(3L^3))(L/(L-8))^2")

for b, L in ((22, 44), (40, 80), (52, 104)):
    vz, meancov = var_z_family(b)
    assert Fraction(L * L, 400) <= vz <= Fraction(L * L, 25), (b, vz)
    # Exact mean covariance contribution: -(1064/1125)*lambda*E[dev^2], E[dev^2]=4/(3b).
    assert meancov == Fraction(-1064, 1125) * lam * Fraction(4, 3 * b), (b, meancov)
    assert meancov > -1
    ok(f"b={b} (L={L}): exact Var(Z)/L^2={float(vz)/L**2:.6f} (NUMERIC) in [1/400,1/25]; "
       f"mean 4Cov={float(meancov):.6f} (NUMERIC) > -1")

# Brute-force validation of the conditional decomposition on one length-6
# window: enumerate all 4^6 noise outcomes exactly and compare Var(Z|W)
# with diag + off-diagonal + 4Var(M.H) + 4Cov(M.H,||H||^2).
_w6 = [0, 1, 0, 0, 1, 1]
_cand6 = [0, 0, 0, 1, 1, 2]
_mu6 = [lam * _cand6.count(a) + Fraction(6, 60) for a in range(4)]
_e1 = _e2 = Fraction(0)
for _Y in product(range(4), repeat=6):
    _p = Fraction(1)
    for _xj, _wj in zip(_Y, _w6):
        _p *= qvec(_wj)[_xj]
    _z = sum((Fraction(_Y.count(a)) - _mu6[a]) ** 2 for a in range(4))
    _e1 += _p * _z
    _e2 += _p * _z * _z
_M6 = [lam * _w6.count(a) + Fraction(6, 60) - _mu6[a] for a in range(4)]
_diag6 = 6 * (Fraction(15737, 90000) - Fraction(29, 300) ** 2)
_off6 = sum(4 * frob(Cs[_w6[j]], Cs[_w6[k]])
            for j in range(6) for k in range(j + 1, 6))
_mh6 = sum(sum(_M6[a] * Cs[wj][a][bb] * _M6[bb] for a in range(4) for bb in range(4))
           for wj in _w6)
_cov6 = sum(sum(_M6[a] * thirds[wj][a] for a in range(4)) for wj in _w6)
assert _e2 - _e1 * _e1 == _diag6 + _off6 + 4 * _mh6 + 4 * _cov6
assert _e1 == sum(v * v for v in _M6) + Fraction(29 * 6, 300)
ok("brute-force L=6 enumeration: conditional Var(Z|W) decomposition "
   "(diag+off+4Var(M.H)+4Cov) matches exactly")

# Proposition 7.1 repaired bounds for all L>=102 (algebraic reductions):
# lower: D(L)=2*inner_diff*L(L-1)-1-L^2/400 >= 0; D(102)>0 (checked) and
# D'(L)=2*inner_diff*(2L-1)-L/200 is increasing (2nd deriv 4*inner_diff-1/200>0)
# with D'(102)>0 (checked), hence D>=0 for L>=102.
idiff = Fraction(2131, 810000)
assert 2 * idiff * 102 * 101 - 1 >= Fraction(102 * 102, 400)
assert 4 * idiff - Fraction(1, 200) > 0
assert 2 * idiff * (2 * 102 - 1) - Fraction(102, 200) > 0
# upper: Var(Z) <= L^2/100 + L/5 + 2*(116/300)*(3136/675) + 1 <= L^2/25 for L>=102:
#        2 + that const < (3/100)L^2 - L/5 at L=102, RHS increasing for L>=102.
const_ub = 2 * Fraction(116, 300) * Fraction(3136, 675) + 1
assert const_ub < Fraction(3, 100) * 102 * 102 - Fraction(102, 5)
assert Fraction(6, 100) * 102 - Fraction(1, 5) > 0  # derivative proxy: inc. for L>=102
c2 = Fraction(583, 81000)
ratio2 = Fraction(49 * 3, 31 * c2)
assert ratio2 == Fraction(11907000, 18073) and ratio2 > 1
assert 6 * 3 + 13 == 31
ok("Prop 7.1: G=31 at u=3; tau_L/SD_g -> sqrt(11907000/18073) "
   f"(NUMERIC {float(ratio2) ** 0.5:.3f}) > 1; variance bounds hold for L>=102 "
   "by the reductions in the reaudit note (mean covariance term > -1)")

# ---------------------------------------------------------------- [D]
print("== [D] Theorem C at the implemented gate ==")
assert 2 ** 4 < 18 <= 2 ** 5                       # ceil(log2 18)=5
gate18 = 10 ** 7 * 18 * (3 + 5 + 1)
nbad = gate18 - 1
assert gate18 == 1620000000 and nbad == 1619999999
assert nbad > 10 ** 7 * 18 * (3 + xs)              # xs=29/10>ln18: old threshold met
assert nbad < gate18
ok("old Theorem C threshold refuted: L=18,u=3,n=1619999999>=10^7*L*(3+lnL) "
   "(ln18<29/10) but n<gate=1620000000, so Psi_2 rejects")
# gate <= 3*10^7 L(u+lnL): ceil(log2 L)+1 <= log2 L + 2 <= 2 lnL + 2 <= 2 lnL + 2u
# (log2 L = lnL/ln2 <= 2 lnL since ln2>1/2 and lnL>=0), hence
# u+ceil+1 <= 3u+2lnL <= 3(u+lnL).  Coefficient checks:
assert lo > Fraction(1, 2)
assert 3 >= 0 and 2 <= 3  # 3u+2lnL <= 3(u+lnL) coefficientwise (u,lnL>=0)
ok("C_G=3*10^7 sufficient: gate<=10^7*L*3*(u+lnL) via ceil(log2 L)<=log2 L+1, "
   "log2 L<=2lnL (ln2>1/2), 2<=2u")
# Psi_9 at u+2 threshold: 10^7(u+lnL) >= 10^6(u+2+lnL) iff 9*10^6*u+9*10^6*lnL>=2*10^6.
assert 9 * 10 ** 6 * 3 >= 2 * 10 ** 6
ok("Psi_9 gate at u+2: 10^7(u+lnL)>=10^6(u+2+lnL) for u>=3 (9*10^6 u>=2*10^6)")
# Lag completeness.
assert Fraction(64, 10 ** 7 * 18) <= Fraction(1, 250000)     # tau_lag^2<=1/250000
assert 8 + Fraction(4, 3) * Fraction(1, 500) < 9             # Bernstein denominator
assert 577 * 3 >= 630                                        # 64u/9>=7(u+10)/10 at u>=3
ok("lag completeness: tau_lag<=1/500, denominator<9, exponent>=64u/9>=(u+10)ln2 "
   "(577u>=630), per-component<=2^{-(u+9)}, union 128<=2^{-(u+2)}")
# Letter completeness.
assert Fraction(1, 5 * 18) + Fraction(1, 100) <= Fraction(1, 9)   # L/5+L^2/100<=L^2/9, L>=18
assert 416 <= 249 * 3                                               # 8G/(441u)<=1/4 at u=3, slope ok
assert Fraction(2 * 3 + 9, 40) > 0                                  # G/8-(7/10)(u+2)=(2u+9)/40
ok("letter completeness: Var<=L^2/9; group failure 8G/(441u)<=1/4 (416<=249u); "
   "median exp(-G/8)<=(u+2)ln2<=2^{-(u+2)}")
# Group size m>=n/(2G): gate n>=10^7*L*(u+1) and 10^7*18*(u+1)>=2(6u+13) coefficientwise.
assert 10 ** 7 * 18 - 12 > 0 and 10 ** 7 * 18 - 26 > 0
ok("group size: above gate n>=10^7*L*(u+1)>=180000000*(u+1)>=2G, so m>=n/(2G)")
assert 3 * Fraction(1, 4) <= 1
ok("completeness allocation: 3 components <=2^{-(u+2)} each give total <=2^-u")

# ---------------------------------------------------------------- [E]
print("== [E] Theorem S routes: lag integrality scale and letter route ==")
C02 = 5 * 2 ** 40
# tau_lag<1/(4L): tau^2<=64*52500/(5*2^40*L^3) (from n>=C0*c_B*L^3*u, c_B=1/52500)
#   <=1/(16L^2) iff 64*52500*16 <= 5*2^40*L; check at L=18 (RHS increasing in L).
assert 64 * 52500 * 16 <= C02 * 18
ok("lag route threshold: 64*52500*16=53760000<=5*2^40*18, so tau_lag<1/(4L)<=|Delta|/2")
# Bernstein exponent >= n/(144L^2) >= 5*2^40*L*u/7560000 >= (7/10)(u+3) for L>=18,u>=3:
# cross-multiplied at L=18,u=3, with LHS slope in u exceeding RHS slope.
assert Fraction(C02 * 18 * 3, 7560000) >= Fraction(7, 10) * 6
assert Fraction(C02 * 18, 7560000) > Fraction(7, 10)
ok("lag Bernstein exponent >=5*2^40*L*u/7560000>=(u+3)ln2 (ln2<7/10), "
   "two-sided <=2^{-(u+2)}")
# Letter rejection (i): tau_L<=1/(500 sqrtL).
assert 514500 * 250000 <= 2 ** 40
ok("letter (i): tau_L^2<=514500/(2^40*L)<=1/(250000L), so gap>=1/(250 sqrtL)>=2*tau_L")
# Letter rejection (ii) via gap_full>=1/(250 sqrtL): need n>=32*G*L^2*(1+3g)/g^2.
# (1+3g)/g^2 = g^-2+3g^-1 decreasing in g>0; bound at g0=1/(250 sqrtL):
assert 32 * 62500 * Fraction(253, 250) == 2024000
RHScoef = 52500 * 2024000
assert RHScoef == 106260000000
assert C02 - 6 * RHScoef > 0 and C02 * 3 - RHScoef * 31 > 0
ok("letter (ii): need<=2024000*G*L^3<=n since 5*2^40*u>=106260000000*(6u+13) "
   "for u>=3 (value at 3 and slope both positive)")
# gap_full lower bound for L<=11856: lambda^2/(2L)=98/(225L)>=1/(250 sqrtL) iff boundary in [B].
ok("unconditional range: gap_full>=98/(225L)>=1/(250 sqrtL) exactly for L<=11856 "
   "(boundary checked in [B]); Lemma 6.3 then applies without E_9/MI")

# ---------------------------------------------------------------- [F]
print("== [F] composition bookkeeping (conditional, unchanged) ==")
assert 125 * C02 < 2 ** 4148 < 2 ** 4149
ok("125*(5*2^40)<2^4148<2^4149: U_aud''' and C=2^4149 unchanged")
assert Fraction(24, 10) * 10 ** 12 < C02 and 5 * C02 == 25 * 2 ** 40 == 27487790694400
assert 3 * 10 ** 13 > C02 and 5 * 3 * 10 ** 13 == 150000000000000
ok("conditional tags: 5*max(2.4e12,5*2^40)=25*2^40=27487790694400; "
   "5*max(3e13,5*2^40)=1.5e14 (conditional arithmetic, no upgrade)")

print(f"OK: all {NOK} independent guard4-reaudit checks passed")
