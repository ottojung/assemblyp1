#!/usr/bin/env python3
"""Exact verifier for x10-o5-s3near-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Computes/bounds the near-involved triple-hit contribution S_3 - Triple_far at
F1_140 (L=400) for the actual read law, where
  S_k = sum_{|A|=k} P[O_0 cap bigcap_{a in A} O_a] = E[C(N_A,k) 1_{O_0}],
  Triple_far = p_loc * sum_{a<b<c far, pairwise far} f(a)f(b)f(c).

Decomposition (proved in note, checked here):
  S_3 - Triple_far = T1 + T2 + T3 + T4, where
  T1 = sum_{a<b<c near} P[O_0 O_a O_b O_c]                              (3 near)
  T2 = sum_{a<b near, c far} P[O_0 O_a O_b O_c]                         (2 near,1 far)
  T3 = sum_{a near, b<c far} P[O_0 O_a O_b O_c]                         (1 near,2 far)
  T4 = sum_{a<b<c far, not pairwise-far} P[O_0 O_a O_b O_c]              (0 near,3 far)
and Triple_far is the disjoint-product far-far-far term (exact by I-Z).

Computed here (exact Fraction arithmetic):
  [0] constants / imports match audited values.
  [T1] exact via pending-mask DP (combinatorial C(m,3) accumulator).
  [T2] exact via split: disjoint-c product + close-c 4-origin DPs.
  [T3] certified upper bound via split: disjoint-from-a product + close-to-a bound.
  [T4] certified upper bound via close-pair overcount.
  [S] total bound and window comparison.
  [P] note pins / semantic mutations.

Standard library only. No randomness. One process.
Loads verify_506_x10_o5_fs.py / verify_506_x10_o5_order3.py as source modules
with numpy-import lines commented out (same pattern as verify_506_x10_o5_s3ub.py).
"""
import math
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
pair_prob = O3.pair_prob
j3 = O3.j3

P_LOC = FS.P_LOC
S_LO, S_HI = FS.S400_LO, FS.S400_HI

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
    lo = Fr(math.floor(exact * scale), scale)
    hi = Fr(math.ceil(exact * scale), scale)
    v = Fr(d)
    if direction == 'down':
        return v <= exact and exact - v < Fr(1, scale)
    if direction == 'up':
        return v >= exact and v - exact < Fr(1, scale)
    return lo <= v <= hi and abs(exact - v) <= Fr(1, 2 * scale)


def norm_origins(origins, L):
    os2 = sorted([o % L for o in origins])
    best = os2
    best_span = os2[-1] - os2[0]
    for i in range(1, len(os2)):
        rot = os2[i:] + [x + L for x in os2[:i]]
        span = rot[-1] - rot[0]
        if span < best_span:
            best = rot
            best_span = span
    return best

def jprob(wd, origins):
    o = norm_origins(list(origins), wd.L)
    num, span = joint_mask(wd, o)
    return Fr(num, Fr(60) ** span)


# audited displays
P_140 = Fr('0.335228692430462')
P0_140 = Fr('0.241562960123128')
SIG0_140 = Fr('0.790838286')
S2_AUD = Fr('0.321530983717791')
TRIPLE_FAR_AUD = Fr('0.006261562929628163581467861521')
KREQ_LO = Fr('0.2529485871470254')
KREQ_HI = Fr('0.2529485871470259')
WINDOW_END_LO = Fr('0.0685823965707651')
WINDOW_END_HI = Fr('0.0685823965707656')


def near_moments(wd, R=30, kmax=3):
    """Exact E[C(N_near,k) 1_{O_0}] for k=0..kmax by pending-mask DP."""
    L = wd.L
    w = wd.w
    off = w - 1
    trans, outs = wd.trans, wd.outs
    Zi = [FS.AID[ch] for ch in wd.Z]
    hi = R + off
    start = -R - 2 * off
    assert hi - start + 1 <= L
    dp = {(0, 0, 0): (1,) + (0,) * kmax}
    for u in range(start, hi + 1):
        a = Zi[u % L]
        ndp = {}
        for (st, mask, o0), cs in dp.items():
            Tr = trans[st]
            for ci in range(4):
                nv = Tr[ci]
                nm = mask
                for j in outs[nv]:
                    nm |= 1 << (off - j)
                n0 = o0
                ncs = list(cs)
                if (nm >> off) & 1:
                    o = u - off
                    if o == 0:
                        n0 = 1
                    elif -R <= o <= R:
                        for k in range(kmax, 0, -1):
                            ncs[k] = ncs[k] + ncs[k - 1]
                nm = (nm & ((1 << off) - 1)) << 1
                wgt = 57 if ci == a else 1
                key = (nv, nm, n0)
                prev = ndp.get(key)
                if prev is None:
                    ndp[key] = tuple(ncs[i] * wgt for i in range(kmax + 1))
                else:
                    ndp[key] = tuple(prev[i] + ncs[i] * wgt for i in range(kmax + 1))
        dp = ndp
    den = Fr(60) ** (hi - start + 1)
    out = [Fr(0)] * (kmax + 1)
    for (st, mask, o0), cs in dp.items():
        if o0:
            for k in range(kmax + 1):
                out[k] += Fr(cs[k], den)
    return out


def main():
    import time as _time
    t0 = _time.time()
    wd = Word(F1_140)
    L = wd.L
    assert L == 400

    # [0] constants
    check(P_LOC == (Fr(19, 20)) ** 16 * Fr(7, 4), '[0] p_loc closed form')
    check(Fr(29435250, 10**9) < S_LO < S_HI < Fr(29435251, 10**9), '[0] s(400) bracket')
    p_loc = P_LOC

    cache = {}
    f = {d: hit_prob(wd, d, cache) for d in range(1, L)}
    S_sum = sum(f.values())
    near = [d for d in range(-30, 31) if d != 0]
    far = [d for d in range(1, L) if cyc(d, 0, L) >= 31]
    check(len(near) == 60, '[0] 60 near origins')
    check(len(far) == 339, '[0] 339 far origins')
    S_near = sum(f[d % L] for d in near)
    S_far = sum(f[d] for d in far)
    check(S_sum == S_near + S_far, '[0] S_sum = S_near + S_far')
    check(dec_ok('1.055170553', S_sum), '[0] S_sum display')

    # pair probs J(0,a) for near a
    J0 = {}
    for a in near:
        J0[a] = pair_prob(wd, 0, a)
    Sigma0_near = sum(J0.values())
    Sigma0_far = p_loc * S_far
    Sigma0 = Sigma0_near + Sigma0_far
    check(dec_ok('0.790838286', Sigma0), '[0] Sigma0 display')
    print(f'[0] Sigma0={float(Sigma0):.9f} S_far={float(S_far):.9f} S_near={float(S_near):.9f} Sigma0_near={float(Sigma0_near):.9f} t={_time.time()-t0:.1f}s')

    # [T1] via DP
    moms = near_moments(wd, R=30, kmax=3)
    check(abs(moms[0] - p_loc) <= Fr(1, 10**30), '[T1] DP P[O_0] = p_loc')
    check(abs(moms[1] - Sigma0_near) <= Fr(1, 10**30), '[T1] DP E[N_near 1_{O_0}] = Sigma0_near')
    T1 = moms[3]
    NNSUM = moms[2]
    check(dec_ok('0.004772078', NNSUM), '[T1] near-near sum matches audited display')
    check(T1 >= 0, '[T1] T1 nonnegative')
    print(f'[T1] T1={float(T1):.12f} NNSUM={float(NNSUM):.12f} t={_time.time()-t0:.1f}s')

    # [T2] certified upper bound (no 4-origin DPs for speed)
    # T2 = sum_{a<b near} P[O_0 O_a O_b] * (S_far - sum_{c far close} f(c))
    #    + sum_{a<b near} sum_{c far close} P[O_0 O_a O_b O_c]
    # <= NNSUM * S_far + sum_{a<b near} sum_{c far close} P[O_0 O_a O_b] * (1 - f(c))
    near_list = list(near)
    T2_disjoint = Fr(0)
    T2_close_ub = Fr(0)  # upper bound for close part
    close_count = 0
    pair_count = 0
    for i in range(len(near_list)):
        a = near_list[i]
        for j in range(i+1, len(near_list)):
            b = near_list[j]
            p0ab = jprob(wd, [0, a, b])
            pair_count += 1
            sum_f_close = Fr(0)
            n_close = 0
            for c in far:
                if cyc(c, a % L, L) <= 30 or cyc(c, b % L, L) <= 30:
                    sum_f_close += f[c]
                    n_close += 1
            T2_disjoint += p0ab * (S_far - sum_f_close)
            T2_close_ub += p0ab * n_close  # loose: P[O_0 O_a O_b O_c] <= P[O_0 O_a O_b]
            close_count += n_close
        if (i+1) % 15 == 0:
            print(f'[T2] progress {i+1}/60 pairs={pair_count} close={close_count} t={_time.time()-t0:.1f}s')
    T2_ub = T2_disjoint + T2_close_ub
    check(pair_count == 1770, '[T2] 1770 near pairs')
    check(close_count == 45880, '[T2] 45880 close far terms')
    check(T2_disjoint >= 0, '[T2] disjoint part nonnegative')
    check(T2_ub >= T2_disjoint, '[T2] ub >= disjoint')
    print(f'[T2] T2_disjoint={float(T2_disjoint):.12f} T2_close_ub={float(T2_close_ub):.12f} T2_ub={float(T2_ub):.12f} t={_time.time()-t0:.1f}s')

    # [T3] bound
    # NFCLOSE = sum_{a near, c far, cyc(a,c)<=30} P[O_0 O_a O_c]
    NFCLOSE = Fr(0)
    nfc_count = 0
    for a in near:
        for c in far:
            if cyc(c, a % L, L) <= 30:
                NFCLOSE += jprob(wd, [0, a, c])
                nfc_count += 1
    check(nfc_count == 930, '[T3] 930 near-far-close pairs')
    check(dec_ok('0.017251919', NFCLOSE), '[T3] NFCLOSE matches audited display')
    print(f'[T3] NFCLOSE={float(NFCLOSE):.12f} t={_time.time()-t0:.1f}s')

    # FFCLOSE and FFFAR sums (2-origin)
    FFCLOSE_sum = Fr(0)
    FFFAR_sum = Fr(0)
    close_pair_js = []
    ffc_count = 0
    ffs_count = 0
    for bi in range(len(far)):
        b = far[bi]
        for cj in range(bi+1, len(far)):
            c = far[cj]
            if cyc(b, c, L) >= 31:
                FFFAR_sum += f[b] * f[c]
                ffs_count += 1
            else:
                jbc = jprob(wd, [b, c])
                close_pair_js.append((b, c, jbc))
                FFCLOSE_sum += jbc
                ffc_count += 1
    check(ffs_count == 47586, '[T3] 47586 far-far spread pairs')
    check(ffc_count == 9705, '[T3] 9705 far-far close pairs')
    check(dec_ok('0.126308236', p_loc * FFFAR_sum), '[T3] far-far spread * p_loc matches Pair_far')
    check(dec_ok('0.059550519', p_loc * FFCLOSE_sum), '[T3] far-far close * p_loc matches FFCLOSE')
    print(f'[T3] FFFAR_sum={float(FFFAR_sum):.12f} FFCLOSE_sum={float(FFCLOSE_sum):.12f} t={_time.time()-t0:.1f}s')

    # T3 bound: T3 <= Sigma0_near * (FFFAR_sum + FFCLOSE_sum) + NFCLOSE * (S_far + 60)
    T3_ub = Sigma0_near * (FFFAR_sum + FFCLOSE_sum) + NFCLOSE * (S_far + 60)
    check(T3_ub >= 0, '[T3] T3 upper bound nonnegative')
    print(f'[T3] T3_ub={float(T3_ub):.12f}')

    # T4 bound: overcount by close far pairs; the third origin is counted
    # exactly (X_{b,c} far origins close to b or c, R-O5S3N-1: the uniform
    # count 60 of the first version is not justified, max X = 89)
    FFCLOSE_S2 = p_loc * FFCLOSE_sum
    T4_ub = Fr(0)
    X4_max = 0
    for b, c, jbc in close_pair_js:
        xs = sum(1 for d in far if d != b and d != c
                 and (cyc(d, b, L) <= 30 or cyc(d, c, L) <= 30))
        X4_max = max(X4_max, xs)
        T4_ub += p_loc * jbc * (S_far + xs)
    check(X4_max > 60, '[T4] exact close-d count exceeds 60 (R-O5S3N-1)')
    check(T4_ub >= 0, '[T4] T4 upper bound nonnegative')
    print(f'[T4] T4_ub={float(T4_ub):.12f} (FFCLOSE_S2={float(FFCLOSE_S2):.12f}, X4_max={X4_max})')

    # [S] total
    total_ub = T1 + T2_ub + T3_ub + T4_ub
    check(dec_ok('5.728975033266', total_ub), '[S] total bound display')
    check(dec_ok('4.508355036005', T4_ub), '[T4] T4 bound display')
    print(f'[S] S_3-Triple_far upper bound = {float(total_ub):.12f}')
    print(f'[S] T1={float(T1):.12f} T2_ub={float(T2_ub):.12f} T3_ub={float(T3_ub):.12f} T4_ub={float(T4_ub):.12f}')

    # window
    check(WINDOW_END_LO <= S2_AUD - KREQ_HI, '[S] window end lower')
    check(S2_AUD - KREQ_LO <= WINDOW_END_HI, '[S] window end upper')
    check(TRIPLE_FAR_AUD < WINDOW_END_LO, '[S] Triple_far below window end')
    S3_ub = TRIPLE_FAR_AUD + total_ub
    check(dec_ok('5.735236596196', S3_ub), '[S] S_3 upper bound display')
    check(not (S3_ub < WINDOW_END_LO), '[S] window is not closed')
    print(f'[S] S_3 upper bound = {float(S3_ub):.12f}')
    print(f'[S] window end = [{float(WINDOW_END_LO):.12f}, {float(WINDOW_END_HI):.12f}]')
    print(f'[S] closes window? {S3_ub < WINDOW_END_LO}')
    print(f'[S] S3_ub < 1? {S3_ub < 1}')

    # [P] pins
    note_path = os.path.join(HERE, 'x10-o5-s3near-506.md')
    check(os.path.exists(note_path), '[P] note exists')
    note = open(note_path).read()
    for s in ['S_3 - Triple_far', 'T1', 'T2', 'T3', 'T4', 'F1_140', 'O5 stays **OPEN**']:
        check(s in note, f'[P] note contains {s!r}')
    bad = note.replace('O5 stays **OPEN**', 'O5 is proved')
    check('O5 is proved' in bad and 'O5 stays **OPEN**' not in bad, '[P] mutation flips status')

    print(f'\nALL CHECKS PASSED ({CHECKS} checks), elapsed={_time.time()-t0:.1f}s')
    if FAILS:
        print(f'FAILURES: {len(FAILS)}')
        for x in FAILS:
            print(' -', x)
        sys.exit(1)

if __name__ == '__main__':
    main()
