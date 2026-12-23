#!/usr/bin/env python3
"""Exact verifier for x10-o5-massbound-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

At F1_140 (L = 400), with
  S_k = sum_{|A|=k} P[O_0 cap bigcap_{a in A} O_a] = E[C(N_A,k) 1_{O_0}],
  f(d) = P[O_d],  J(0,d) = P[O_0 O_d],  P2(x,y) = P[O_x O_y],
  p_loc = P[O_0],  Sigma0 = sum_{d != 0} J(0,d),

this verifier checks:
  [0] constants: p_loc, window bracket, audited displays.
  [M] mass arithmetic: mu* = (19/20)^15/60, 60 mu* = (19/20)^15.
  [E] Lemma 2.1 run criterion against the literal window union, exhaustive
      over the 4096 run triples, with a caught mutation.
  [X] the cyclic trace DP: exact p_loc, Sigma0, S_2, S_3 (the first three
      against audited exact values) and the order-3 window at F1_140.
  [J] J(0,x) on both near sides; sum equals the audited Sigma0_near display;
      sampled three-origin identity P[O_0 O_b O_c] = p_loc P2(b,c).
  [V] far-sum DP validation against Triple_far.
  [A] exact family A mass  sum_{x in [1,30]} J(0,x) FarSum2(x).
  [BC] P2 on every close pair, exact families B and C.
  [L] exact lower bound S_3 >= Triple_far + A + B + C (cross-check of [X]).
  [U] mass-replaced upper bound S_3 <= Triple_far + T1 + T2u + T3u + T4u.
  [P] note pins / semantic mutations.

Standard library only.  No randomness.  One process.  Loads
verify_506_x10_o5_fs.py / verify_506_x10_o5_order3.py as source modules with
numpy-import lines commented out (same pattern as verify_506_x10_o5_s3near.py).
"""
import os
import sys
import types
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def load_no_numpy(module_name, path):
    src = open(path).read()
    src2 = []
    for line in src.splitlines():
        if line.startswith('import numpy') or line.startswith('os.environ.setdefault("OPENBLAS'):
            src2.append('# ' + line)
        else:
            src2.append(line)
    mod = types.ModuleType(module_name)
    mod.__file__ = path
    mod.__dict__['__name__'] = module_name
    exec(compile('\n'.join(src2), path, 'exec'), mod.__dict__)
    sys.modules[module_name] = mod
    return mod


FS = load_no_numpy('verify_506_x10_o5_fs', os.path.join(HERE, 'verify_506_x10_o5_fs.py'))
O3 = load_no_numpy('verify_506_x10_o5_order3', os.path.join(HERE, 'verify_506_x10_o5_order3.py'))

Word = FS.Word
hit_prob = O3.hit_prob
joint_mask = O3.joint_mask

P_LOC = FS.P_LOC
F1_140 = "A" + "C" + "A" * 140 + "G" + "T" * 257

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print('FAIL:', msg)


def cyc(a, b, L):
    return min((a - b) % L, (b - a) % L)


def dec_ok(disp, exact, direction='nearest'):
    d = str(disp)
    if '.' not in d:
        return Fr(d) == exact
    k = len(d.split('.')[1])
    scale = 10 ** k
    lo = Fr(exact.numerator * scale // exact.denominator, scale)
    hi = Fr(exact.numerator * scale // exact.denominator + 1, scale)
    v = Fr(d)
    if direction == 'down':
        return v <= exact and exact - v < Fr(1, scale)
    if direction == 'up':
        return v >= exact and v - exact < Fr(1, scale)
    return lo <= v <= hi


def far_sum_k(fd, L, k):
    """Unordered pairwise-far k-subset sum of the product of fd (exact)."""
    tot = Fr(0)
    for p in range(L):
        dp = {(0, 0): Fr(1)}
        for step in range(1, L):
            pos = (p + step) % L
            ndp = {}
            for (c, dist), val in dp.items():
                key = (c, min(31, dist + 1))
                ndp[key] = ndp.get(key, Fr(0)) + val
                if dist + 1 >= 31 and c < k - 1:
                    key = (c + 1, 0)
                    ndp[key] = ndp.get(key, Fr(0)) + val * fd[pos]
            dp = ndp
        tot += fd[p] * sum(v for (c, d), v in dp.items()
                           if c == k - 1 and d + 1 >= 31)
    return tot / k


# --------------------------------------------------------------- trace DP
def step_state(a, t, req, rho, ch):
    """One-letter geometry update of Lemma 2.1; returns (a,t,req,rho,hit)."""
    hit = None
    if ch == 'A':
        a = min(15, a + 1)
        if req >= 0:
            rho += 1
            if rho >= req:
                hit, req = True, -1
    elif ch == 'T':
        t = 1 if a > 0 else min(15, t + 1)
        a, req = 0, -1
    elif ch == 'G':
        a = t = 0
        req = -1
    else:  # C
        tpp = t if a == 1 else 0
        req = 15 if a == 0 else max(0, 14 - tpp)
        rho, a, t = 0, 0, 0
        if req == 0:
            hit, req = True, -1
    return a, t, req, rho, hit


def cut_support(Z, warm=46):
    """Exact state distribution at the cut (state depends on <= 45 letters)."""
    L = len(Z)
    dp = {(0, 0, -1, 0): 1}
    for u in range(L - warm, L):
        zt = Z[u % L]
        ndp = {}
        for (a, t, req, rho), c in dp.items():
            for ch in "ACGT":
                na, nt, nreq, nrho, hit = step_state(a, t, req, rho, ch)
                key = (na, nt, nreq, nrho if nreq >= 0 else 0)
                ndp[key] = ndp.get(key, 0) + c * (57 if ch == zt else 1)
        dp = ndp
    return dp


def period_from(Z, s0, kmax=3):
    """DP over one period from cut state s0; returns final (state,flag)->moments."""
    L = len(Z)
    dp = {(s0[0], s0[1], s0[2], s0[3], 0): (1, 0, 0, 0)}
    for u in range(L):
        zt = Z[u % L]
        ndp = {}
        for (a, t, req, rho, flag), ms in dp.items():
            for ch in "ACGT":
                na, nt, nreq, nrho, hit = step_state(a, t, req, rho, ch)
                nms = list(ms)
                nflag = flag
                if hit:
                    origin = (u - nrho) % L if ch == 'A' else u
                    if origin == 0:
                        nflag = 1
                    else:
                        for k in range(kmax, 0, -1):
                            nms[k] += nms[k - 1]
                w = 57 if ch == zt else 1
                key = (na, nt, nreq, nrho if nreq >= 0 else 0, nflag)
                prev = ndp.get(key)
                if prev is None:
                    ndp[key] = tuple(x * w for x in nms)
                else:
                    ndp[key] = tuple(prev[i] + nms[i] * w
                                     for i in range(kmax + 1))
        dp = ndp
    return dp


def trace_moments(Z, kmax=3):
    """Exact (p_loc, S_1, ..., S_kmax) by summing diagonal cut-state paths."""
    L = len(Z)
    sup = cut_support(Z)
    tot = [0] * (kmax + 1)
    for s0 in sorted(sup):
        dp = period_from(Z, s0, kmax)
        m = dp.get(tuple(s0) + (1,), (0,) * (kmax + 1))
        for k in range(kmax + 1):
            tot[k] += m[k]
    den = Fr(60) ** L
    return [Fr(x, den) for x in tot]


# audited displays (merged O5 record, repaired forms)
TRIPLE_FAR = Fr('0.006261562929628163581467861521')
FFCLOSE_SUM = Fr('0.077316078224')
FFFAR_SUM = Fr('0.163989460451')
S_FAR = Fr('0.807772652171')
NFCLOSE = Fr('0.017251918822')
NNSUM = Fr('0.004772077715')
T2_DISJOINT = Fr('0.002894131396569749')
T1_EXACT = Fr('0.000011299202894421')
SIGMA0_NEAR_DISP = Fr('0.168674284541')
S2_EXACT = Fr('0.321530983717791')
SIGMA0_AUD = Fr('0.790838285790941')
WINDOW_END_LO = Fr('0.0685823965707651')
WINDOW_END_HI = Fr('0.0685823965707656')


def main():
    wd = Word(F1_140)
    L = wd.L
    assert L == 400
    # ---------------------------------------------------------------- [0]
    check(P_LOC == Fr(19, 20) ** 16 * Fr(7, 4), '[0] p_loc closed form')
    check(P_LOC == Fr(2019089894973348173767, 2621440000000000000000),
          '[0] p_loc exact fraction')
    check(TRIPLE_FAR < S2_EXACT, '[0] Triple_far < S_2')
    check(WINDOW_END_LO < WINDOW_END_HI, '[0] window bracket ordered')
    check(WINDOW_END_HI - WINDOW_END_LO < Fr(1, 10 ** 12), '[0] window bracket tight')
    check(dec_ok('0.068582396570', WINDOW_END_LO), '[0] window end display (R-O5S3N-2)')
    check(WINDOW_END_LO < S2_EXACT, '[0] window end below S_2')
    check(dec_ok('0.252948587147', S2_EXACT - WINDOW_END_LO, 'down'),
          '[0] S_2 - window end display (exact-input K_req)')

    # ---------------------------------------------------------------- [M]
    mu_star = Fr(19, 20) ** 15 / 60
    check(mu_star == Fr(19 ** 15, 20 ** 15 * 60), '[M] mu* exact fraction')
    check(dec_ok('0.007721520502', mu_star), '[M] mu* display')
    check(dec_ok('0.463291230159', 60 * mu_star), '[M] 60 mu* display')
    check(60 * mu_star == Fr(19, 20) ** 15, '[M] 60 mu* = (19/20)^15')
    check(60 * mu_star < 1, '[M] 60 mu* < 1')

    # ---------------------------------------------------------------- [E]
    # PATS[j][i] is the anchor letter at offset i-j (i = 0..15)
    PATS = [("C" + "A" * 15) if j == 0 else ("T" * (j - 1) + "AC" + "A" * (15 - j))
            for j in range(16)]
    check(PATS[0] == "C" + "A" * 15 and PATS[15] == "T" * 14 + "AC",
          '[E] anchor patterns W_0, W_15')

    def literal(r):
        for j in range(16):
            if all(r[15 - j + i] == PATS[j][i] for i in range(16)):
                return True
        return False

    def cond(r):
        if r[15] != 'C':
            return False
        a = 0
        while a < 15 and r[15 - 1 - a] == 'A':
            a += 1
        t = 0
        while t < 15 and r[15 - 1 - a - t] == 'T':
            t += 1
        rho = 0
        while rho < 15 and r[15 + 1 + rho] == 'A':
            rho += 1
        tpp = t if a == 1 else 0  # T-run ending at d-2
        return rho >= 15 or (a >= 1 and rho + tpp >= 14)

    def witness(a, t, rho):
        r = ['G'] * 31
        r[15] = 'C'
        for i in range(a):
            r[14 - i] = 'A'
        for i in range(t):
            r[14 - a - i] = 'T'
        for i in range(rho):
            r[16 + i] = 'A'
        return r

    bad = sum(1 for a in range(16) for t in range(16) for rho in range(16)
              if literal(witness(a, t, rho)) != cond(witness(a, t, rho)))
    check(bad == 0, '[E] Lemma 2.1 equivalent on all 4096 run triples')
    bad2 = sum(1 for a in range(16) for t in range(16) for rho in range(16)
               if literal(witness(a, t, rho))
               != (rho >= 15 or (a >= 1 and rho + (t if a == 1 else 0) >= 15)))
    check(bad2 > 0, '[E] mutation 14 -> 15 caught')

    # ---------------------------------------------------------------- [X]
    Z = wd.Z
    p_loc_x, Sigma0_x, S2_x, S3_x = trace_moments(Z, kmax=3)
    check(p_loc_x == P_LOC, '[X] trace p_loc = p_loc exact')
    check(dec_ok('0.790838285790941', Sigma0_x) and abs(Sigma0_x - SIGMA0_AUD) < Fr(1, 10 ** 15),
          '[X] trace Sigma0 = audited exact value')
    check(dec_ok('0.321530983717791', S2_x) and abs(S2_x - S2_EXACT) < Fr(1, 10 ** 15),
          '[X] trace S_2 = audited exact value')
    check(S3_x >= TRIPLE_FAR, '[X] S_3 >= Triple_far')
    check(S3_x <= S2_x, '[X] S_3 <= S_2')
    check(S3_x < WINDOW_END_LO, '[X] order-3 window holds at F1_140')
    check(dec_ok('0.066372967749', S3_x, 'down'), '[X] S_3 display')
    check(dec_ok('0.002209428821', WINDOW_END_LO - S3_x, 'down'),
          '[X] margin to window end display')

    # ---------------------------------------------------------------- [J]
    cache = {}
    f = {d: hit_prob(wd, d, cache) for d in range(L)}
    S_all = sum(f.values())
    check(dec_ok('1.055170553', sum(f[d] for d in range(1, L))),
          '[J] S_sum matches audited display')
    J = {}
    for x in list(range(1, 31)) + list(range(L - 30, L)):
        num, span = joint_mask(wd, [0, x] if x < 100 else [x - L, 0])
        J[x] = Fr(num, Fr(60) ** span)
    check(all(J[x] <= min(P_LOC, f[x]) for x in J), '[J] J(0,x) <= min(p_loc, f(x))')
    near_sum = sum(J[x] for x in J)
    check(dec_ok('0.168674284541', near_sum), '[J] two-sided near sum = Sigma0_near display')
    for (b, c) in [(100, 116), (50, 66), (200, 216)]:
        check(cyc(b, 0, L) >= 31 and cyc(c, 0, L) >= 31, '[J] sample pair far from 0')
        n3, sp3 = joint_mask(wd, [0, b, c])
        n2, sp2 = joint_mask(wd, [b, c])
        check(Fr(n3, Fr(60) ** sp3) == P_LOC * Fr(n2, Fr(60) ** sp2),
              '[J] P[O_0 O_b O_c] = p_loc P2 at %s' % ((b, c),))
        check(Fr(n2, Fr(60) ** sp2) <= min(f[b], f[c]), '[J] P2 <= min f')

    # ---------------------------------------------------------------- [V]
    check(far_sum_k(f, L, 1) == S_all, '[V] Far1 = sum f (all origins)')
    fd3 = {y: (f[y] if cyc(y, 0, L) >= 31 else Fr(0)) for y in range(L)}
    Far3r = far_sum_k(fd3, L, 3)
    check(dec_ok('0.006261562929628', P_LOC * Far3r, 'down'),
          '[V] p_loc * Far3(restricted) = Triple_far display')
    check(abs(P_LOC * Far3r - TRIPLE_FAR) < Fr(1, 10 ** 12),
          '[V] p_loc * Far3(restricted) = Triple_far (1e-12)')

    # ---------------------------------------------------------------- [A]
    A = Fr(0)
    FarSum2 = {}
    for x in range(1, 31):
        fd = {y: (f[y] if (cyc(y, 0, L) >= 31 and cyc(y, x, L) >= 31) else Fr(0))
              for y in range(L)}
        FarSum2[x] = far_sum_k(fd, L, 2)
        A += J[x] * FarSum2[x]
    check(all(FarSum2[x] >= 0 for x in FarSum2), '[A] FarSum2 nonnegative')
    check(dec_ok('0.016458704943', A, 'down'), '[A] A display (lower bound display)')
    check(dec_ok('0.022720267872', TRIPLE_FAR + A, 'down'),
          '[A] Triple_far + A display')

    # ---------------------------------------------------------------- [BC]
    P2 = {}
    for x in range(L):
        for d in range(1, 31):
            y = (x + d) % L
            key = (min(x, y), max(x, y))
            if key in P2:
                continue
            os2 = list(key)
            if os2[1] - os2[0] > 30:
                os2 = [os2[1], os2[0] + L]
            num, span = joint_mask(wd, os2)
            P2[key] = Fr(num, Fr(60) ** span)
    check(len(P2) == 12000, '[BC] 12000 close pairs')
    check(all(v <= min(f[x], f[y]) for (x, y), v in P2.items()), '[BC] P2 <= min f')
    B = Fr(0)
    for x in range(1, 31):
        inner = sum(v for (y, z), v in P2.items()
                    if cyc(y, 0, L) >= 31 and cyc(z, 0, L) >= 31
                    and cyc(y, x, L) >= 31 and cyc(z, x, L) >= 31)
        B += J[x] * inner
    check(dec_ok('0.009898243675', B, 'down'), '[BC] B display (lower bound display)')
    C = Fr(0)
    for (x, y), v in P2.items():
        if cyc(x, 0, L) < 31 or cyc(y, 0, L) < 31:
            continue
        tail = sum(f[z] for z in range(y + 1, L)
                   if cyc(z, 0, L) >= 31 and cyc(z, x, L) >= 31 and cyc(z, y, L) >= 31)
        C += v * tail
    check(dec_ok('0.010201201999', C, 'down'), '[BC] C display (lower bound display)')
    check(dec_ok('0.077316078224', sum(v for (x, y), v in P2.items()
                                     if cyc(x, 0, L) >= 31 and cyc(y, 0, L) >= 31),
                 'up'), '[BC] far close pair sum matches FFCLOSE display')

    # ---------------------------------------------------------------- [L]
    lower = TRIPLE_FAR + A + B + C
    check(dec_ok('0.042819713547', lower, 'down'), '[L] lower bound display')
    check(lower <= S3_x, '[L] lower bound <= exact S_3')
    check(lower < S2_EXACT, '[L] lower bound below S_2')

    # ---------------------------------------------------------------- [U]
    T2u = T2_DISJOINT + NNSUM * 60 * mu_star
    T3u = SIGMA0_NEAR_DISP * (FFFAR_SUM + FFCLOSE_SUM) + NFCLOSE * (S_FAR + 60 * mu_star)
    T4u = FFCLOSE_SUM * (S_FAR + 60 * mu_star)
    upper = TRIPLE_FAR + T1_EXACT + T2u + T3u + T4u
    check(dec_ok('0.005104993151', T2u, 'down'), '[U] T2 upper display')
    check(dec_ok('0.062630330007', T3u, 'down'), '[U] T3 upper display')
    check(dec_ok('0.098273674553', T4u, 'down'), '[U] T4 upper display')
    check(dec_ok('0.172281859845', upper, 'down'), '[U] total upper display')
    check(upper > WINDOW_END_HI, '[U] upper above window end')
    check(lower < upper, '[U] bracket nonempty')
    check(upper < Fr('5.735236596197'), '[U] upper improves the merged S_3 bound')
    check(dec_ok('5.735236596196', Fr('5.728975033266') + TRIPLE_FAR),
          '[U] merged total bound display parsed')
    gap = upper - WINDOW_END_LO
    check(dec_ok('0.103699463274', gap, 'down'), '[U] gap upper - window end')
    need = WINDOW_END_LO - lower
    check(dec_ok('0.025762683023', need, 'down'), '[U] undecided mass')

    T3prod = SIGMA0_NEAR_DISP * (FFFAR_SUM + FFCLOSE_SUM)
    T4far = FFCLOSE_SUM * S_FAR
    check(dec_ok('0.040702039091', T3prod, 'down'), '[U] T3 product display')
    check(dec_ok('0.062453813562', T4far, 'down'), '[U] T4 exact far display')
    prod = T2_DISJOINT + T3prod + T4far
    check(dec_ok('0.106049984050', prod, 'down'), '[U] product total display')
    check(dec_ok('0.112311546980', TRIPLE_FAR + prod, 'down'),
          '[U] product-only bound display')
    check(dec_ok('0.036558150618', A + B + C, 'down'),
          '[U] certified product lower display')
    check(dec_ok('0.062320833641', WINDOW_END_LO - TRIPLE_FAR, 'down'),
          '[U] window - Triple_far display')
    check(A + B + C < WINDOW_END_LO - TRIPLE_FAR < prod,
          '[U] product part straddles the window budget')

    # ---------------------------------------------------------------- [P]
    note = os.path.join(HERE, 'x10-o5-massbound-506.md')
    if os.path.exists(note):
        text = open(note).read()
        pins = [
            '0.016458704943', '0.009898243675', '0.010201201999',
            '0.042819713547', '0.007721520502', '0.463291230159',
            '0.005104993151', '0.062630330007', '0.098273674553',
            '0.172281859845', '0.103699463274',
            '0.040702039091', '0.062453813562', '0.106049984050',
            '0.112311546980', '0.036558150618', '0.062320833641',
            '0.066372967749', '0.002209428821',
        ]
        for s in pins:
            check(s in text, '[P] note contains %s' % s)
        # semantic mutations: a perturbed display must fail dec_ok
        check(not dec_ok('0.016458704944', A, 'down'), '[P] mutation A digit caught')
        check(not dec_ok('0.009898243674', B, 'down'), '[P] mutation B digit caught')
        check(not dec_ok('0.172281859846', upper, 'down'), '[P] mutation upper digit caught')
        check(not dec_ok('0.007721520513', mu_star), '[P] mutation mu* digit caught')
        check(not dec_ok('0.066372967750', S3_x, 'down'), '[P] mutation S_3 digit caught')
        check('O5 stays **OPEN**' in text, '[P] note keeps O5 OPEN')
        check('window' in text, '[P] note discusses the window')

    print('%d checks, %d failed' % (CHECKS, len(FAILS)))
    if FAILS:
        print('FAILED')
        return 1
    print('ALL CHECKS PASSED (%d checks)' % CHECKS)
    return 0


if __name__ == '__main__':
    sys.exit(main())
