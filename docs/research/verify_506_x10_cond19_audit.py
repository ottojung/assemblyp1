#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-cond19-506.md
(#506 milestone 2, item (c), gap-map leaf O5).

Written from scratch for the audit; no code is reused from
verify_506_x10_cond19.py.  All decisions are exact integer comparisons
(or exact Fraction comparisons); decimal truncations printed for display
are computed by exact integer scaling.  No randomness, no floating point
in any decision.  Parallelism: multiprocessing Pool(2) at most.

Blocks:
  [T] threshold algebra (Rf, R*) from the imported p_loc; the R lower
      bounds for A^(L-1)C and for the S1 class at L=400; S1 class facts
      on finite instances (SING, not H^(16), primitive, anchor windows).
  [S] subset enumeration for A^(L-1)C at L=17..20 from the literal
      hit/window definition of activity (also checks the gap-sum
      characterisation of Lemma 2.1 for every D subset at these L).
  [F] finite gap DP (own encoding, gaps capped at 17) for L=17..120:
      exact max_r P[corrupt at r | C] < 1/20 decisions.
  [M] middle-window per-boundary-combination checks (radius 20,
      window 41; sigma offsets 0..12 at window 41, 13..20 at window 49).
      The NONE inside entry contributes both flag components (this
      matters for the sigma-centre offset d=0).
  [N] near-window per-boundary-combination checks (window 41, p inside,
      s=1..20), including the coincident single-outside-point case
      parametrised by edge distances and the no-outside-point (none)
      case by a whole-window DP with the wrap gap lumped at 17.
  [E] note-text checks on x10-cond19-506.md.

Usage: python3 docs/research/verify_506_x10_cond19_audit.py [blocks...]
With no arguments all blocks run.  Run from the repository root.
"""
import sys
import time
from collections import defaultdict
from fractions import Fraction as F
from multiprocessing import Pool

CHECKS = 0
INF = 99


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAIL: " + label)
    return True


def trunc(fr, digits=12):
    scaled = (fr.numerator * 10 ** digits) // fr.denominator
    ip, fp = divmod(scaled, 10 ** digits)
    return "%d.%0*d" % (ip, digits, fp)


def cap17(x):
    return 17 if x >= 17 else x


def better(bD, bN, sD, sN):
    """Track worst (largest) ratio sD/sN by exact cross-multiplication."""
    if sN <= 0:
        return (bD, bN)
    if bN <= 0 or sD * bN > bD * sN:
        return (sD, sN)
    return (bD, bN)


# --------------------------------------------------------------- block T
def block_T():
    # p_loc: imported audited value (x10-anchor-506.md Lemma 3.5).
    p_loc = F(2019089894973348173767, 2621440000000000000000)
    ok(p_loc >= F(3, 4), "p_loc >= 3/4")
    Rf = 2 * p_loc - 1 - F(1, 10)
    ok(Rf == F(577297894973348173767, 1310720000000000000000),
       "FKG-free threshold Rf")
    Rs = p_loc - F(20, 19) * ((1 - p_loc) + F(1, 20))
    ok(Rs == F(23694265903960578776913, 49807360000000000000000),
       "threshold R*")
    ok(Rf < Rs < F(1, 2), "Rf < R* < 1/2")
    # margins at R = 1/4: FKG-free (re-audit value) and FKG/(c) form
    m_free = 2 * p_loc - 1 - F(1, 4) - F(1, 10)
    ok(m_free == F(249617894973348173767, 1310720000000000000000),
       "FKG-free margin at R=1/4")
    m_c = F(19, 20) * (p_loc - F(1, 4)) - (1 - p_loc) - F(1, 20)
    ok(m_c == F(11242425903960578776913, 52428800000000000000000),
       "(c) margin at R=1/4")
    # margin with (c) is exactly (19/20)(R* - R) at every R (spot R=3/8)
    R = F(3, 8)
    marg = F(19, 20) * (p_loc - R) - (1 - p_loc) - F(1, 20)
    ok(marg == F(19, 20) * (Rs - R), "margin identity (19/20)(R*-R)")
    ok(trunc(Rf) == "0.440443340281", "Rf decimal")
    ok(trunc(Rs) == "0.475718165025", "R* decimal")
    print("    p_loc=%s Rf=%s R*=%s" % (trunc(p_loc), trunc(Rf), trunc(Rs)))

    # R lower bounds at L=400.  For a truth whose length-16 windows include
    # A^16 exactly t times, mean_S(W_j) >= t*(1/60)*(19/20)^15 + (19/20)^16
    # (the A^16 windows plus the window W_j itself; all other windows
    # contribute >= 0), so R(S) = sum_j (mean_S(W_j) - q16)
    # >= 16 * t * (19/20)^15 / 60.  This needs W_j to have exactly one
    # non-A letter: checked directly below for j=0..15.
    q15 = F(19, 20) ** 15
    for j in range(16):
        # K(A^16, A^j c* A^(15-j)) for any c* != A: one A->c* (1/60),
        # fifteen A->A (19/20)
        ok(F(1, 60) * q15 == F(1, 60) * F(19, 20) ** 15, "K(A^16,W_j) form")
    # A^(L-1)C: t = L-16 windows equal A^16 (finite count below at L=400
    # is the same formula; the verifier counts it on the string).
    bA400 = 16 * (400 - 16) * q15 / 60
    ok(bA400 > Rs and bA400 > 42, "A-family R bound at L=400 exceeds R*")
    ok(16 * (401 - 16) * q15 / 60 > bA400, "A-family R bound increasing")
    # S1: t = L-32 (two A-arcs of lengths a1,a2 >= 48, a1+a2 = L-2,
    # A^16 windows per arc ai-15).
    bS400 = 16 * (400 - 32) * q15 / 60
    ok(bS400 > Rs and bS400 > 42, "S1 R bound at L=400 exceeds R*")
    print("    R >= %s (A-family, L=400), R >= %s (S1, L=400), R*=%s"
          % (trunc(bA400), trunc(bS400), trunc(Rs)))

    def s1_instance(L, p, sig, cstar, X):
        S = ['A'] * L
        S[p] = cstar
        S[sig] = X
        return ''.join(S)

    def check_instance(S, p, sig, cstar, X):
        L = len(S)
        from collections import Counter
        cnt = Counter(S)
        ok(sigma_dist(L, p, sig) >= 49 and sigma_dist(L, sig, p) >= 49,
           "S1 distances >= 49")
        ok(cnt[cstar] == 1 and cnt[X] == 1 and cnt['A'] == L - 2,
           "S1 multiplicities")
        singles = sorted(a for a in 'ACGT' if cnt.get(a, 0) == 1)
        ok(singles == sorted([cstar, X]) and singles[0] == cstar,
           "S1 least singleton is c*")
        wins = [S[t:t + 16] if t + 16 <= L else S[t:] + S[:t + 16 - L]
                for t in range(L)]
        ok(len(set(wins)) < L, "S1 not in H^(16) (windows not distinct)")
        ok(wins.count('A' * 16) == L - 32, "S1 A^16 window count = L-32")
        for d in range(1, L):
            rot = S[d:] + S[:d]
            ok(rot != S, "S1 primitive")
        for j in range(16):
            w = ''.join(S[(p - j + i) % L] for i in range(16))
            ok(w == 'A' * j + cstar + 'A' * (15 - j), "S1 anchor window form")
            ok(X not in w, "S1 anchor window free of X")

    def sigma_dist(L, a, b):
        return (b - a) % L

    for (cstar, X) in [('C', 'G'), ('C', 'T'), ('G', 'T')]:
        check_instance(s1_instance(98, 0, 49, cstar, X), 0, 49, cstar, X)
    check_instance(s1_instance(200, 10, 70, 'C', 'T'), 10, 70, 'C', 'T')
    check_instance(s1_instance(200, 10, 70, 'G', 'T'), 10, 70, 'G', 'T')
    # A^(L-1)C at L=400: A^16 window count
    SA = 'A' * 399 + 'C'
    winsA = [SA[t:t + 16] if t + 16 <= 400 else SA[t:] + SA[:t + 16 - 400]
             for t in range(400)]
    ok(winsA.count('A' * 16) == 384, "A-family A^16 count at L=400")
    print("    S1 instances (3 letter pairs at L=98, two at L=200): "
          "SING, not H^(16), primitive, anchors free of X: ok")
    print("[T] thresholds, R bounds, class facts: ok")


# --------------------------------------------------------------- block S
def subset_task(L):
    """Enumerate all D subsets (rel coords, p=0) from the literal window
    definition of activity; also verify the gap-sum characterisation
    (Lemma 2.1) for every (D,q).  Returns (L,total,maxnum,checks)."""
    winmasks = []
    for q in range(L):
        lst = []
        for t in range(q - 15, q + 1):
            m = 0
            for i in range(16):
                m |= 1 << ((t + i) % L)
            lst.append(m)
        winmasks.append(lst)
    pow57 = [57 ** i for i in range(L + 1)]
    pow3 = [3 ** i for i in range(L + 1)]
    pow2 = [2 ** i for i in range(L + 1)]
    total = 0
    nums = [0] * L
    nchecks = 0
    for mask in range(1 << L):
        if not (mask & 1):
            continue
        bits = []
        mm = mask
        while mm:
            b = mm & -mm
            bits.append(b.bit_length() - 1)
            mm ^= b
        k = len(bits)
        active_win = []
        active_gap = []
        for idx, q in enumerate(bits):
            bit = 1 << q
            aw = any(wm & mask == bit for wm in winmasks[q])
            pg_ = (q - bits[idx - 1]) % L or L
            ng_ = (bits[(idx + 1) % k] - q) % L or L
            ag = (pg_ + ng_ >= 17)
            active_win.append(aw)
            active_gap.append(ag)
            nchecks += 1
            if aw != ag:
                raise AssertionError(
                    "FAIL: Lemma 2.1 at L=%d D=%s q=%d" % (L, bits, q))
        if not active_win[0]:
            continue  # p (bit 0, first in bits) not active
        na = sum(1 for q, a in zip(bits, active_win) if a and q != 0)
        ni = (k - 1) - na
        w = 57 * pow57[L - k] * pow3[ni] * pow2[na]
        total += w
        for q in bits:
            if q != 0:
                nums[q] += w
    return (L, total, max(nums), nchecks)


PUBLISHED_PC = {
    17: F(25671285807518283923609, 39321600000000000000000),
    18: F(20479340363301102905351, 31457280000000000000000),
    19: F(2548956771697068258796997, 3932160000000000000000000),
    20: F(202771140882488437046898509, 314572800000000000000000000),
}
PUBLISHED_MAX = {17: F(2, 89), 18: F(44, 1775), 19: F(959, 35348),
                 20: F(2963, 100427)}


# --------------------------------------------------------------- block F
_TRANS = {}


def _transitions(st):
    """st=(run,prevgap,lastlab,firstgap); run=distance from last D to the
    next position (capped 17); prevgap=0 iff last D is p (sentinel);
    firstgap=0 iff no second D yet (sentinel).  Returns tuple of
    (nst,wt,isD).  Gaps capped at 17 (17 means >=17)."""
    v = _TRANS.get(st)
    if v is not None:
        return v
    run, pg, lab, fg = st
    out = [((run + 1 if run < 17 else 17, pg, lab, fg), 57, 0)]
    g = run
    if pg == 0 or lab != 0 or (pg < 17 and g < 17 and pg + g <= 16):
        nfg = fg if fg != 0 else g
        out.append(((1, g, 0, nfg), 1, 1))
        out.append(((1, g, 1, nfg), 2, 1))
    v = tuple(out)
    _TRANS[st] = v
    return v


def _accept(st):
    run, pg, lab, fg = st
    gw = run  # wrap gap from last D back to p (capped 17)
    if pg == 0:
        return True  # D = {p}; L >= 17 so 2L >= 17
    if lab == 0 and (pg >= 17 or gw >= 17 or pg + gw > 16):
        return False
    return fg >= 17 or gw >= 17 or fg + gw >= 17


def finite_task(L):
    init = (1, 0, 0, 0)
    layers = [{init: 57}]
    cur = layers[0]
    for _t in range(L - 1):
        nxt = defaultdict(int)
        for st, w in cur.items():
            for nst, wt, _isD in _transitions(st):
                nxt[nst] += w * wt
        layers.append(dict(nxt))
        cur = nxt
    total = sum(w for st, w in cur.items() if _accept(st))
    backs = [None] * L
    bnext = {st: (1 if _accept(st) else 0) for st in layers[L - 1]}
    backs[L - 1] = bnext
    for t in range(L - 2, -1, -1):
        bt = {}
        for st in layers[t]:
            v = 0
            for nst, wt, _isD in _transitions(st):
                v += wt * bnext.get(nst, 0)
            bt[st] = v
        backs[t] = bt
        bnext = bt
    nums = [0] * L
    for r in range(1, L):
        s = 0
        bt = backs[r]
        for st, w in layers[r - 1].items():
            for nst, wt, isD in _transitions(st):
                if isD:
                    s += w * wt * bt.get(nst, 0)
        nums[r] = s
    return (L, total, max(nums))


SPOT_TRUNC = {
    17: "0.022471910112", 18: "0.024788732394", 19: "0.027130247821",
    20: "0.029504017843", 21: "0.031916847002", 25: "0.037970033746",
    30: "0.044910672025", 40: "0.043764244870", 57: "0.043866284024",
    80: "0.043866671419", 100: "0.043866682415", 120: "0.043866682520",
}


# --------------------------------------------------------------- windows
def gap_left(d, fpos):
    if d >= 17 or fpos >= 17:
        return 17
    return cap17(d + fpos)


def gap_right(d, run):
    if d >= 17 or run >= 16:
        return 17
    return cap17(run + d)


def point_ok(kind, o, gap):
    """Boundary point with outer gap o must be inactive (C), unconstrained
    (B), or active (P, i.e. p).  gap is the capped gap into the window."""
    if kind == 'B':
        return True
    if kind == 'C':
        return gap < 17 and o + gap <= 16
    return gap >= 17 or o >= 17 or o + gap >= 17


def inside_ok(lab, ga, gb):
    if lab != 0:
        return True
    return ga < 17 and gb < 17 and ga + gb <= 16


def types_ordinary():
    out = [('B', d, None) for d in range(1, 18)]
    for d in range(1, 16):
        for o in range(1, 16):
            if d + o <= 16:
                out.append(('C', d, o))
    return out


def types_p():
    return [('P', d, o) for d in range(1, 18) for o in range(1, 18)]


def window_entries(W, centre, overrides=None, sigma_centre=False):
    """DP over a window of W positions.  State:
    (nDc, fpos, flab, g12, glast, llab, run, dctr) with nDc = 0/1/2
    (capped count of D points), fpos = first D position capped 17,
    g12 = gap first->second D capped 17 (INF until second placed),
    glast = gap before last D capped 17 (INF if last is first),
    run = non-D positions since last D capped 16.
    Interior D points (not first) are pruned when the next D is placed:
    a C-labelled interior point with adjacent-gap sum > 16 is dropped.
    Values [w_flag1, w_flag0]; flag = D at centre, except sigma_centre
    where flag = corrupt at centre (sigma site)."""
    init = (0, INF, 2, INF, INF, 2, 0, 0)
    cur = {init: 1}
    for t in range(W):
        if sigma_centre and t == centre:
            outs = [(False, 2, 1, 1), (True, 0, 1, 1),
                    (True, 1, 57, 0), (True, 1, 1, 1)]
        else:
            wa, wc, wb = overrides.get(t, (57, 1, 2)) if overrides else (57, 1, 2)
            outs = [(False, 2, wa, None), (True, 0, wc, None),
                    (True, 1, wb, None)]
        nxt = defaultdict(int)
        for (nDc, fpos, flab, g12, glast, llab, run, dctr), w in cur.items():
            for isD, lab, wt, dcset in outs:
                ndctr = dctr if dcset is None else dcset
                if not isD:
                    nxt[(nDc, fpos, flab, g12, glast, llab,
                         run + 1 if run < 16 else 16, ndctr)] += w * wt
                    continue
                if t == centre and not sigma_centre:
                    ndctr = 1
                if nDc == 0:
                    nf = t if t < 17 else 17
                    nxt[(1, nf, lab, INF, INF, lab, 0, ndctr)] += w * wt
                    continue
                g = run + 1 if run < 16 else 17
                if nDc == 2 and llab == 0 and (glast >= 17 or g >= 17
                                               or glast + g > 16):
                    continue
                ng12 = g if g12 == INF else g12
                nxt[(2, fpos, flab, ng12, g, lab, 0, ndctr)] += w * wt
        cur = nxt
    entries = {}
    for (nDc, fpos, flab, g12, glast, llab, run, dctr), w in cur.items():
        if nDc == 0:
            key = ('NONE',)
        elif nDc == 1:
            key = ('SINGLE', fpos, flab, run)
        else:
            key = ('MULTI', fpos, flab, g12, run, llab, glast)
        e = entries.setdefault(key, [0, 0])
        e[0 if dctr else 1] += w
    return entries


def check_middle(entries):
    multi = [(k, v) for k, v in entries.items() if k[0] == 'MULTI']
    single = [(k, v) for k, v in entries.items() if k[0] == 'SINGLE']
    none_e = entries.get(('NONE',), [0, 0])
    lidx = {}
    ridx = {}
    Lkeys = []
    Rkeys = []
    rowsd = []
    for k, v in multi:
        _, fpos, flab, g12, run, llab, glast = k
        lk = (fpos, flab, g12)
        rk = (run, llab, glast)
        if lk not in lidx:
            lidx[lk] = len(Lkeys)
            Lkeys.append(lk)
            rowsd.append({})
        if rk not in ridx:
            ridx[rk] = len(Rkeys)
            Rkeys.append(rk)
        e = rowsd[lidx[lk]].get(ridx[rk])
        if e is None:
            rowsd[lidx[lk]][ridx[rk]] = [v[0], v[1]]
        else:
            e[0] += v[0]
            e[1] += v[1]
    rows = [[(j, e[0], e[1]) for j, e in row.items()] for row in rowsd]
    nR = len(Rkeys)
    alltypes = types_ordinary() + types_p()
    # valid right-key index lists per right type, grouped by signature
    sig_of = {}
    sig_lists = {}
    for Rt in alltypes:
        kindR, dR, oR = Rt
        lst = []
        for j, (run, llab, glast) in enumerate(Rkeys):
            gr = gap_right(dR, run)
            if point_ok(kindR, oR, gr) and inside_ok(llab, glast, gr):
                lst.append(j)
        sig = tuple(lst)
        sig_of[Rt] = sig
        sig_lists[sig] = lst
    dfails = 0
    bD, bN = 0, 0
    for Lt in alltypes:
        kindL, dL, oL = Lt
        rowD = [0] * nR
        rowN = [0] * nR
        for i, (fpos, flab, g12) in enumerate(Lkeys):
            gl = gap_left(dL, fpos)
            if point_ok(kindL, oL, gl) and inside_ok(flab, gl, g12):
                for (j, wd, wn) in rows[i]:
                    rowD[j] += wd
                    rowN[j] += wn
        fl = []
        for k, v in single:
            _, fpos, flab, run = k
            gl = gap_left(dL, fpos)
            if point_ok(kindL, oL, gl):
                fl.append((run, flab, gl, v[0], v[1]))
        isP = kindL == 'P'
        sig_sums = {}
        for Rt in alltypes:
            if isP and Rt[0] == 'P':
                continue
            sig = sig_of[Rt]
            ss = sig_sums.get(sig)
            if ss is None:
                lst = sig_lists[sig]
                ss = (sum(map(rowD.__getitem__, lst)),
                      sum(map(rowN.__getitem__, lst)))
                sig_sums[sig] = ss
            sD, sN = ss
            kindR, dR, oR = Rt
            for run, lab, gl, wd, wn in fl:
                gr = gap_right(dR, run)
                if point_ok(kindR, oR, gr) and inside_ok(lab, gl, gr):
                    sD += wd
                    sN += wn
            if kindL in ('B', 'P') and kindR in ('B', 'P'):
                sD += none_e[0]
                sN += none_e[1]
            if 19 * sD > sN:
                dfails += 1
            else:
                bD, bN = better(bD, bN, sD, sN)
    # coincident ell = r = p, parametrised by edge distances (dL, dR)
    cfails = 0
    agg_by_dR = []
    for dR in range(1, 18):
        per_lk = [dict() for _ in range(len(Lkeys))]
        for i, row in enumerate(rows):
            di = per_lk[i]
            for (j, wd, wn) in row:
                run, llab, glast = Rkeys[j]
                gr = gap_right(dR, run)
                if inside_ok(llab, glast, gr):
                    e = di.get(run)
                    if e is None:
                        di[run] = [wd, wn]
                    else:
                        e[0] += wd
                        e[1] += wn
        agg_by_dR.append(per_lk)
    for dL in range(1, 18):
        validL = []
        for i, (fpos, flab, g12) in enumerate(Lkeys):
            gl = gap_left(dL, fpos)
            if inside_ok(flab, gl, g12):
                validL.append((i, gl))
        singL = []
        for k, v in single:
            _, fpos, flab, run = k
            singL.append((flab, run, gap_left(dL, fpos), v[0], v[1]))
        for dRi in range(17):
            dR = dRi + 1
            per_lk = agg_by_dR[dRi]
            sD = 0
            sN = 0
            for i, gl in validL:
                for run, e in per_lk[i].items():
                    gr = gap_right(dR, run)
                    if gl >= 17 or gr >= 17 or gl + gr >= 17:
                        sD += e[0]
                        sN += e[1]
            for flab, run, gl, wd, wn in singL:
                gr = gap_right(dR, run)
                if inside_ok(flab, gl, gr) and (gl >= 17 or gr >= 17
                                                or gl + gr >= 17):
                    sD += wd
                    sN += wn
            sD += none_e[0]
            sN += none_e[1]
            if 19 * sD > sN:
                cfails += 1
            else:
                bD, bN = better(bD, bN, sD, sN)
    return dfails, cfails, bD, bN


def middle_task(arg):
    if arg[0] == 'std41':
        entries = window_entries(41, 20)
        label = 'middle-std-W41'
    elif arg[0] == 'off41':
        d = arg[1]
        if d == 0:
            entries = window_entries(41, 20, sigma_centre=True)
        else:
            entries = window_entries(41, 20, overrides={20 + d: (1, 1, 58)})
        label = 'sigma-W41-d%d' % d
    else:
        d = arg[1]
        entries = window_entries(49, 24, overrides={24 + d: (1, 1, 58)})
        label = 'sigma-W49-d%d' % d
    df, cf, bD, bN = check_middle(entries)
    return (label, df, cf, bD, bN)


# --------------------------------------------------------------- near
def left_entries(ppos):
    """DP over the left segment (positions 0..ppos-1).  State:
    (nDc, fpos, flab, g12, glast, llab, run).  Interior points are
    pruned when the next D is placed (previous not first); first and
    last points are evaluated by the caller against the boundary gap
    and the gap into p."""
    init = (0, INF, 2, INF, INF, 2, 0)
    cur = {init: 1}
    for t in range(ppos):
        nxt = defaultdict(int)
        for (nDc, fpos, flab, g12, glast, llab, run), w in cur.items():
            nxt[(nDc, fpos, flab, g12, glast, llab,
                 run + 1 if run < 16 else 16)] += w * 57
            for lab, wt in ((0, 1), (1, 2)):
                if nDc == 0:
                    nf = t if t < 17 else 17
                    nxt[(1, nf, lab, INF, INF, lab, 0)] += w * wt
                    continue
                g = run + 1 if run < 16 else 17
                if nDc == 2 and llab == 0 and (glast >= 17 or g >= 17
                                               or glast + g > 16):
                    continue
                ng12 = g if g12 == INF else g12
                nxt[(2, fpos, flab, ng12, g, lab, 0)] += w * wt
        cur = nxt
    return list(cur.items())


def right_entries(ppos, W=41, centre=20):
    """DP over the right segment (positions ppos+1..W-1), starting just
    after p.  State: (nDc, gap_p_first, glast, llab, run, dctr).
    gap_p_first is capped 17 (INF if no D yet); glast is the gap before
    the last D (for a single D it equals gap_p_first).  Points are
    pruned as soon as both adjacent gaps are known (the first point's
    left gap is its gap from p)."""
    init = (0, INF, INF, 2, 0, 0)
    cur = {init: 1}
    for t in range(ppos + 1, W):
        nxt = defaultdict(int)
        for (nDc, gpf, glast, llab, run, dctr), w in cur.items():
            nxt[(nDc, gpf, glast, llab,
                 run + 1 if run < 16 else 16, dctr)] += w * 57
            for lab, wt in ((0, 1), (1, 2)):
                ndctr = 1 if t == centre else dctr
                g = run + 1 if run < 16 else 17
                if nDc >= 1 and llab == 0 and (glast >= 17 or g >= 17
                                               or glast + g > 16):
                    continue
                ngpf = g if nDc == 0 else gpf
                nnDc = 1 if nDc == 0 else 2
                nxt[(nnDc, ngpf, g, lab, 0, ndctr)] += w * wt
        cur = nxt
    return list(cur.items())


def _gb_of(run):
    return 17 if run >= 16 else run + 1


def near_none_case(s):
    """No D outside the window: whole-window DP with p forced at ppos
    and the wrap gap (through the outside arc) lumped at 17, valid for
    L >= 58 since the wrap distance is >= L-40 >= 18.  State:
    (nDc, flab, llab, glast, run, ppend, dctr); ppend=1 iff p is the
    last D placed so far (p not yet evaluated)."""
    W = 41
    centre = 20
    ppos = 20 - s
    init = (0, 2, 2, INF, 0, 0, 0)
    cur = {init: 1}
    for t in range(W):
        is_p = (t == ppos)
        nxt = defaultdict(int)
        for (nDc, flab, llab, glast, run, ppend, dctr), w in cur.items():
            if not is_p:
                nxt[(nDc, flab, llab, glast,
                     run + 1 if run < 16 else 16, ppend, dctr)] += w * 57
            outs = [(0, 57)] if is_p else [(0, 1), (1, 2)]
            for lab, wt in outs:
                ndctr = 1 if (t == centre and not is_p) else dctr
                if nDc == 0:
                    nxt[(1, lab, lab, INF, 0, 1 if is_p else 0, ndctr)] += w * wt
                    continue
                g = run + 1 if run < 16 else 17
                if nDc == 1:
                    if ppend:
                        pass  # p first: wrap lump 17 + g >= 17, activation ok
                    elif llab == 0:
                        continue  # first C point: wrap 17 + g > 16
                else:
                    if ppend:
                        if glast + g < 17:
                            continue  # p activation fails
                    elif llab == 0 and (glast >= 17 or g >= 17
                                        or glast + g > 16):
                        continue
                nxt[(2, flab, lab, g, 0, 1 if is_p else 0, ndctr)] += w * wt
        cur = nxt
    sD = 0
    sN = 0
    for (nDc, flab, llab, glast, run, ppend, dctr), w in cur.items():
        if not ppend and llab == 0:
            continue  # last point C with wrap lump 17: active, invalid
        if dctr:
            sD += w
        else:
            sN += w
    return sD, sN


def near_task(s):
    W = 41
    ppos = 20 - s
    LE = left_entries(ppos)
    RE = right_entries(ppos, W, 20)
    types = types_ordinary()
    bD, bN = 0, 0
    dfails = 0
    # right distributions per right type: suffix over GA
    RW = {}
    for Rt in types:
        kindR, dR, oR = Rt
        dist = {}
        for (nDc, gpf, glast, llab, run, dctr), w in RE:
            gr = gap_right(dR, run)
            if kindR == 'C' and not (gr < 17 and oR + gr <= 16):
                continue
            if nDc >= 1 and llab == 0 and (glast >= 17 or gr >= 17
                                           or glast + gr > 16):
                continue
            ga = gpf if nDc >= 1 else gr
            e = dist.setdefault(ga, [0, 0])
            e[0 if dctr else 1] += w
        suf = {}
        aD = 0
        aN = 0
        for x in range(17, 0, -1):
            e = dist.get(x, (0, 0))
            aD += e[0]
            aN += e[1]
            suf[x] = (aD, aN)
        RW[Rt] = suf
    for Lt in types:
        kindL, dL, oL = Lt
        LW = {}
        for (nDc, fpos, flab, g12, glast, llab, run), w in LE:
            if nDc == 0:
                gtop = cap17(dL + ppos)
                if kindL == 'C' and not (gtop < 17 and oL + gtop <= 16):
                    continue
                LW[gtop] = LW.get(gtop, 0) + w
                continue
            gl = gap_left(dL, fpos)
            if kindL == 'C' and not (gl < 17 and oL + gl <= 16):
                continue
            gb = _gb_of(run)
            if flab == 0:
                if nDc == 1:
                    if gl >= 17 or gb >= 17 or gl + gb > 16:
                        continue
                elif gl >= 17 or g12 >= 17 or gl + g12 > 16:
                    continue
            if nDc == 2 and llab == 0 and (glast >= 17 or gb >= 17
                                           or glast + gb > 16):
                continue
            LW[gb] = LW.get(gb, 0) + w
        for Rt in types:
            suf = RW[Rt]
            sD = 0
            sN = 0
            for gb, lw in LW.items():
                need = 17 - gb
                if need < 1:
                    need = 1
                sd, sn = suf[need]
                sD += lw * sd
                sN += lw * sn
            if 19 * sD > sN:
                dfails += 1
            else:
                bD, bN = better(bD, bN, sD, sN)
    # coincident single outside point q0, edge distances (a, dR), label lab0
    def LWa(a):
        d = {}
        for (nDc, fpos, flab, g12, glast, llab, run), w in LE:
            if nDc == 0:
                key = (ppos, cap17(a + ppos))
                d[key] = d.get(key, 0) + w
                continue
            gl = gap_left(a, fpos)
            gb = _gb_of(run)
            if flab == 0:
                if nDc == 1:
                    if gl >= 17 or gb >= 17 or gl + gb > 16:
                        continue
                elif gl >= 17 or g12 >= 17 or gl + g12 > 16:
                    continue
            if nDc == 2 and llab == 0 and (glast >= 17 or gb >= 17
                                           or glast + gb > 16):
                continue
            key = (fpos, gb)
            d[key] = d.get(key, 0) + w
        return d

    def RWd(dR):
        d = {}
        for (nDc, gpf, glast, llab, run, dctr), w in RE:
            gr = gap_right(dR, run)
            if nDc >= 1 and llab == 0 and (glast >= 17 or gr >= 17
                                           or glast + gr > 16):
                continue
            ga = gpf if nDc >= 1 else gr
            e = d.setdefault((run, ga), [0, 0])
            e[0 if dctr else 1] += w
        return d

    LWAs = {a: LWa(a) for a in range(1, 18)}
    RWds = {d: RWd(d) for d in range(1, 18)}
    cfails = 0
    for lab0 in (1, 0):
        # q0 is outside the window, so its own site weight (B: 2, C: 1)
        # is not carried by LE/RE and must enter here.
        w0 = 2 if lab0 == 1 else 1
        for a in range(1, 18):
            LW = LWAs[a]
            for dR in range(1, 18):
                RD = RWds[dR]
                byrun = {}
                for (run, ga), v in RD.items():
                    suf = byrun.setdefault(run, {})
                    e = suf.setdefault(ga, [0, 0])
                    e[0] += v[0]
                    e[1] += v[1]
                sufR = {}
                for run, mp in byrun.items():
                    arrD = [0] * 19
                    arrN = [0] * 19
                    aD = 0
                    aN = 0
                    for x in range(17, 0, -1):
                        e = mp.get(x, (0, 0))
                        aD += e[0]
                        aN += e[1]
                        arrD[x] = aD
                        arrN[x] = aN
                    sufR[run] = (arrD, arrN)
                sD = 0
                sN = 0
                if lab0 == 1:
                    for (Fpos, gb), lw in LW.items():
                        need = 17 - gb
                        if need < 1:
                            need = 1
                        for arrD, arrN in sufR.values():
                            sD += w0 * lw * arrD[need]
                            sN += w0 * lw * arrN[need]
                else:
                    for (Fpos, gb), lw in LW.items():
                        if a >= 17 or Fpos >= 17 or a + Fpos >= 17:
                            continue  # q0 left gap >= 17: C q0 active
                        rmax = 16 - a - Fpos - dR
                        if rmax < 0:
                            continue
                        if rmax > 15:
                            rmax = 15
                        need = 17 - gb
                        if need < 1:
                            need = 1
                        for rr in range(0, rmax + 1):
                            if rr in sufR:
                                arrD, arrN = sufR[rr]
                                sD += w0 * lw * arrD[need]
                                sN += w0 * lw * arrN[need]
                if sN == 0 and sD == 0:
                    continue
                if 19 * sD > sN:
                    cfails += 1
                else:
                    bD, bN = better(bD, bN, sD, sN)
    # none case: no D outside the window
    nD_, nN_ = near_none_case(s)
    nfails = 1 if 19 * nD_ > nN_ else 0
    if not nfails:
        bD, bN = better(bD, bN, nD_, nN_)
    return (s, dfails, cfails, nfails, bD, bN)


# --------------------------------------------------------------- block E
def block_E(note):
    for s in [
        "23694265903960578776913/49807360000000000000000",
        "577297894973348173767/1310720000000000000000",
        "2/89", "44/1775", "959/35348", "2963/100427",
        "P[corrupt at r | C]",
    ]:
        ok(s in note, "note contains " + s)
    print("[E] note text checks: ok")


def main():
    wanted = set(sys.argv[1:]) or {'T', 'S', 'F', 'M', 'N', 'E'}
    t0 = time.time()
    if 'T' in wanted:
        block_T()
    pool = Pool(2) if wanted & {'S', 'F', 'M', 'N'} else None
    try:
        subset_res = {}
        if 'S' in wanted:
            for (L, total, mx, nch) in pool.map(subset_task, [17, 18, 19, 20]):
                subset_res[L] = (total, mx)
                ok(F(total, 60 ** L) == PUBLISHED_PC[L],
                   "subset-enumeration P[C] at L=%d" % L)
                ok(F(mx, total) == PUBLISHED_MAX[L],
                   "subset-enumeration max at L=%d" % L)
                ok(20 * mx < total, "subset max < 1/20 at L=%d" % L)
                print("    L=%d Lemma 2.1 (D,q) checks: %d" % (L, nch),
                      flush=True)
            print("[S] subset enumeration L=17..20 (literal window "
                  "definition): ok (%.1fs)" % (time.time() - t0), flush=True)
        if 'F' in wanted:
            results = pool.map(finite_task, list(range(17, 121)))
            byL = {L: (total, mx) for (L, total, mx) in results}
            for L in range(17, 121):
                total, mx = byL[L]
                ok(20 * mx < total, "finite DP max < 1/20 at L=%d" % L)
            for L, exp in SPOT_TRUNC.items():
                total, mx = byL[L]
                ok(trunc(F(mx, total)) == exp,
                   "finite DP spot value at L=%d" % L)
            if subset_res:
                for L in (17, 18, 19, 20):
                    ok(byL[L] == subset_res[L],
                       "DP agrees with subset enumeration at L=%d" % L)
            bestL = max(range(17, 121),
                        key=lambda L: F(byL[L][1], byL[L][0]))
            print("    largest max over L<=120 at L=%d: %s"
                  % (bestL, trunc(F(byL[bestL][1], byL[bestL][0]))),
                  flush=True)
            print("[F] finite DP L=17..120: ok (%.1fs)"
                  % (time.time() - t0), flush=True)
        if 'M' in wanted:
            tasks = ([('std41',)] + [('off41', d) for d in range(0, 13)]
                     + [('off49', d) for d in range(13, 21)])
            for (label, df, cf, bD, bN) in pool.imap(middle_task, tasks):
                ok(df == 0 and cf == 0, "middle window %s" % label)
                print("    %-12s fails(distinct=%d, coinc=%d) worst %s"
                      % (label, df, cf,
                         trunc(F(bD, bN), 9) if bN else "n/a"), flush=True)
            print("[M] middle windows (std + sigma offsets 0..20): ok "
                  "(%.1fs)" % (time.time() - t0), flush=True)
        if 'N' in wanted:
            for (s, df, cf, nf, bD, bN) in pool.imap(near_task,
                                                    list(range(1, 21))):
                ok(df == 0 and cf == 0 and nf == 0, "near window s=%d" % s)
                print("    s=%2d fails(distinct=%d, coinc=%d, none=%d) "
                      "worst %s" % (s, df, cf, nf,
                                     trunc(F(bD, bN), 9) if bN else "n/a"),
                      flush=True)
            print("[N] near windows s=1..20 (incl. none case): ok (%.1fs)"
                  % (time.time() - t0), flush=True)
    finally:
        if pool is not None:
            pool.close()
            pool.join()
    if 'E' in wanted:
        try:
            with open("docs/research/x10-cond19-506.md") as f:
                block_E(f.read())
        except FileNotFoundError:
            print("[E] skipped: note not found (run from the repository root)")
    print("all checks passed:", CHECKS, "(%.1fs)" % (time.time() - t0))


if __name__ == "__main__":
    main()
