#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-cond19-506.md (#506 milestone 2).

Item (c) of the anchor-off re-audit: the conditional 19/20 inequality
P[corrupt at r | C] <= 1/20, where C = {read located at the true alignment}.
Exactly eps = 1/20 symmetric substitution.  Standard library only; integer
and Fraction arithmetic everywhere a decision is made; no floating point in
any decision (decimal truncations are printed for display only, computed by
exact integer scaling).  Independent check tasks run in a multiprocessing
Pool(4); every task returns exact integers and all pass/fail decisions are
integer comparisons in the main process.

Blocks:
  [A] finite exact DP for S = A^(L-1)C: cross-checks L=17..20 against the
      published P[C] and max_r values; exact max_r < 1/20 for L=17..57
      (decision range) and, as labelled evidence, L=58..120.
  [B] middle-window inequalities (radius R=20, window 41) for A^(L-1)C and
      for the one-defect-plus-one family (sigma site inside the window at
      every offset d=0..20; d=0 uses the sigma-corruption counting).
  [C] near-window inequalities (window 41, p inside) for s=1..20.
  [D] threshold arithmetic (Fm margin roots), the gap-sum characterisation
      of activity (exhaustive small check), and class sanity instances.
  [E] note-text checks.

Usage: python3 docs/research/verify_506_x10_cond19.py [blocks...]
With no arguments all blocks run.  Run from the repository root.
"""
import sys
import time
from collections import defaultdict
from fractions import Fraction as F
from multiprocessing import Pool

CHECKS = 0


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAIL: " + label)
    return True


INF = 99


def cap17(x):
    return 17 if x >= 17 else x


def trunc(fr, digits=9):
    """Decimal truncation of a Fraction by exact integer scaling (display)."""
    scaled = (fr.numerator * 10 ** digits) // fr.denominator
    ip, fp = divmod(scaled, 10 ** digits)
    return "%d.%0*d" % (ip, digits, fp)


# ---------------------------------------------------------------- finite DP
# S = A^(L-1)C, p = L-1, read aligned at x=0; rel coordinates (rel 0 = p).
# State (s, pg, lab, fg): s = min(run since last D,16); pg in 1..17 or
# 0 = only p placed so far; lab of last D (0=C,1=B); fg in 1..17 or
# 0 = gap from p to second D not yet set.  Integer weights x60 per site:
# A=57 (truth A), C=1, B=2; p forced C with weight 57 (initial layer).
def _transitions(st):
    s, pg, lab, fg = st
    out = [((s + 1 if s < 16 else 16, pg, lab, fg), 57, 0)]
    g = s + 1 if s < 16 else 17
    if pg != 0 and lab == 0 and (pg >= 17 or g >= 17 or pg + g > 16):
        return out
    nfg = fg if fg != 0 else g
    out.append(((0, g, 0, nfg), 1, 1))
    out.append(((0, g, 1, nfg), 2, 1))
    return out


def _accept(st):
    s, pg, lab, fg = st
    gw = s + 1 if s < 16 else 17
    if pg == 0:
        return True  # D = {p}: both cyclic gaps are L >= 17
    if lab == 0 and (pg >= 17 or gw >= 17 or pg + gw > 16):
        return False
    return fg >= 17 or gw >= 17 or fg + gw >= 17


def finite_task(L):
    """Exact (total_int, max_num_int, argmax) for S=A^(L-1)C at length L.

    P[C] = total_int / 60^L; P[corrupt at r | C] = num_r / total_int with
    num_r the returned per-r integers (argmax is the argmax list, r=0..L-1
    with r=0 value 0)."""
    init = (0, 0, 0, 0)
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
    Bnext = {st: (1 if _accept(st) else 0) for st in layers[L - 1]}
    backs = [None] * L
    backs[L - 1] = Bnext
    for t in range(L - 2, -1, -1):
        Bt = {}
        for st in layers[t]:
            v = 0
            for nst, wt, _isD in _transitions(st):
                v += wt * Bnext.get(nst, 0)
            Bt[st] = v
        backs[t] = Bt
        Bnext = Bt
    nums = [0] * L
    for r in range(1, L):
        ssum = 0
        Bt = backs[r]
        for st, w in layers[r - 1].items():
            for nst, wt, isD in _transitions(st):
                if isD:
                    ssum += w * wt * Bt.get(nst, 0)
        nums[r] = ssum
    mx = max(nums)
    arg = [r for r in range(L) if nums[r] == mx]
    return (L, total, mx, arg)


PUBLISHED_PC = {
    17: F(25671285807518283923609, 39321600000000000000000),
    18: F(20479340363301102905351, 31457280000000000000000),
    19: F(2548956771697068258796997, 3932160000000000000000000),
    20: F(202771140882488437046898509, 314572800000000000000000000),
}
PUBLISHED_MAX = {17: F(2, 89), 18: F(44, 1775), 19: F(959, 35348),
                 20: F(2963, 100427)}


# ------------------------------------------------------------------- windows
def window_entries_gen(W, center, site_weights=None, sigma_center=False):
    """Window DP over W positions (offsets 0..W-1, rho at `center`).

    Site weights (wA,wC,wB) in x60 units, activity-effective labels
    (A = non-D, 0 = C-D, 1 = B-D).  With sigma_center=True the centre site
    instead has outcomes A(1, corrupt at centre), C(1, corrupt),
    B(57, clean), B(1, corrupt) and the flag tracks corruption at centre
    (part-2 family, rho = sigma).  Entries are keyed by
    ('NONE',) / ('SINGLE', posLcap, posRcap, lab) /
    ('MULTI', fspan, flab, fg2, rspan, llab, lg2p) with caps: fspan<=17
    (17 = >=17), fg2<=17, rspan<=16 (16 = >=16), lg2p<=17; values
    [w_flag1, w_flag0] (flag = D at centre, or corrupt at centre)."""
    init = (0, INF, 2, 18, 2, INF, 0)
    cur = {init: 1}
    for t in range(W):
        nxt = defaultdict(int)
        if sigma_center and t == center:
            for (s, pg, lab, fspan, flab, fg2, dctr), w in cur.items():
                nxt[(s + 1 if s < 16 else 16, pg, lab, fspan, flab, fg2, 1)] += w
                hasD = (fspan != 18)
                if hasD:
                    g = s + 1 if s < 16 else 17
                    if pg != INF and lab == 0 and (pg >= 17 or g >= 17 or pg + g > 16):
                        continue
                else:
                    g = -1
                for nlab, wt, flag in ((0, 1, 1), (1, 57, 0), (1, 1, 1)):
                    if not hasD:
                        nf = t if t < 17 else 17
                        nst = (0, INF, nlab, nf, nlab, INF, flag)
                    else:
                        nfg2 = (g if g < 17 else 17) if fg2 == INF else fg2
                        nst = (0, g, nlab, fspan, flab, nfg2, flag)
                    nxt[nst] += w * wt
            cur = nxt
            continue
        wa, wc, wb = site_weights.get(t, (57, 1, 2)) if site_weights else (57, 1, 2)
        for (s, pg, lab, fspan, flab, fg2, dctr), w in cur.items():
            nxt[(s + 1 if s < 16 else 16, pg, lab, fspan, flab, fg2, dctr)] += w * wa
            hasD = (fspan != 18)
            if hasD:
                g = s + 1 if s < 16 else 17
                if pg != INF and lab == 0 and (pg >= 17 or g >= 17 or pg + g > 16):
                    continue
            else:
                g = -1
            ndctr = 1 if t == center else dctr
            for nlab, wt in ((0, wc), (1, wb)):
                if not hasD:
                    nf = t if t < 17 else 17
                    nst = (0, INF, nlab, nf, nlab, INF, ndctr)
                else:
                    nfg2 = (g if g < 17 else 17) if fg2 == INF else fg2
                    nst = (0, g, nlab, fspan, flab, nfg2, ndctr)
                nxt[nst] += w * wt
        cur = nxt
    entries = {}
    for (s, pg, lab, fspan, flab, fg2, dctr), w in cur.items():
        if fspan == 18:
            key = ('NONE',)
        elif fg2 == INF:
            key = ('SINGLE', fspan, s, flab)
        else:
            key = ('MULTI', fspan, flab, fg2, s, lab, (pg if pg < 17 else 17))
        e = entries.setdefault(key, [0, 0])
        e[0 if dctr else 1] += w
    return entries


def left_valid_multi(Lt, fspan, flab, fg2):
    kind, dL = Lt[0], Lt[1]
    gapL = 17 if fspan >= 17 else cap17(dL + fspan)
    if kind == 'C':
        o = Lt[2]
        if o >= 17 or gapL >= 17 or o + gapL > 16:
            return False
    elif kind == 'P':
        o = Lt[2]
        if not (o >= 17 or gapL >= 17 or o + gapL >= 17):
            return False
    if flab == 0 and (gapL >= 17 or fg2 >= 17 or gapL + fg2 > 16):
        return False
    return True


def right_valid_multi(Rt, rspan, llab, lg2p):
    kind, dR = Rt[0], Rt[1]
    gapR = 17 if rspan >= 16 else cap17(rspan + dR)
    if kind == 'C':
        o = Rt[2]
        if o >= 17 or gapR >= 17 or o + gapR > 16:
            return False
    elif kind == 'P':
        o = Rt[2]
        if not (o >= 17 or gapR >= 17 or o + gapR >= 17):
            return False
    if llab == 0 and (gapR >= 17 or lg2p >= 17 or gapR + lg2p > 16):
        return False
    return True


def types_ordinary():
    out = [('B', d) for d in range(1, 18)]
    for d in range(1, 16):
        for o in range(1, 16):
            if d + o <= 16:
                out.append(('C', d, o))
    return out


def types_p():
    return [('P', d, o) for d in range(1, 18) for o in range(1, 18)]


def _better(bD, bN, sD, sN):
    """Track the maximum ratio sD/sN (exact cross-multiplication)."""
    if sN <= 0:
        return (bD, bN)
    if bN <= 0 or sD * bN > bD * sN:
        return (sD, sN)
    return (bD, bN)


def check_middle_dense(entries):
    """All distinct-boundary combos (skipping P x P) and the coincident
    (ell = r = p) family.  Returns (distinct_fails, coinc_fails, bestD,
    bestN) with best the exact worst passing ratio numerator/denominator."""
    multi = [(k, v) for k, v in entries.items() if k[0] == 'MULTI']
    single = [(k, v) for k, v in entries.items() if k[0] == 'SINGLE']
    none_e = entries.get(('NONE',))
    Lkeys, Rkeys = [], []
    lidx, ridx = {}, {}
    rows_of_lkey = []
    for k, v in multi:
        _, fspan, flab, fg2, rspan, llab, lg2p = k
        lk = (fspan, flab, fg2)
        rk = (rspan, llab, lg2p)
        if lk not in lidx:
            lidx[lk] = len(Lkeys)
            Lkeys.append(lk)
            rows_of_lkey.append([])
        if rk not in ridx:
            ridx[rk] = len(Rkeys)
            Rkeys.append(rk)
        rows_of_lkey[lidx[lk]].append((ridx[rk], v[0], v[1]))
    nR = len(Rkeys)
    Ltypes = types_ordinary() + types_p()
    validR = {Rt: [ridx[rk] for rk in Rkeys if right_valid_multi(Rt, *rk)]
              for Rt in Ltypes}
    # singles pre-filtered by the left type (gl value carried along)
    filt = {}
    for Lt in Ltypes:
        dL = Lt[1]
        lst = []
        for (k2, v) in single:
            _s, posL, posR, lab = k2
            gl = 17 if posL >= 17 else cap17(dL + posL)
            if Lt[0] == 'C':
                o = Lt[2]
                if o >= 17 or gl >= 17 or o + gl > 16:
                    continue
            elif Lt[0] == 'P':
                o = Lt[2]
                if not (o >= 17 or gl >= 17 or o + gl >= 17):
                    continue
            lst.append((posR, lab, gl, v[0], v[1]))
        filt[Lt] = lst
    dfails = 0
    bD, bN = 0, 0
    for Lt in Ltypes:
        rowD = [0] * nR
        rowN = [0] * nR
        for i, lk in enumerate(Lkeys):
            if not left_valid_multi(Lt, *lk):
                continue
            for (j, wd, wn) in rows_of_lkey[i]:
                rowD[j] += wd
                rowN[j] += wn
        isP = Lt[0] == 'P'
        fl = filt[Lt]
        for Rt in Ltypes:
            if isP and Rt[0] == 'P':
                continue  # coincident p case below
            sD = 0
            sN = 0
            for j in validR[Rt]:
                sD += rowD[j]
                sN += rowN[j]
            dR = Rt[1]
            for (posR, lab, gl, wd, wn) in fl:
                gr = 17 if posR >= 16 else cap17(dR + posR)
                if Rt[0] == 'C':
                    o = Rt[2]
                    if o >= 17 or gr >= 17 or o + gr > 16:
                        continue
                elif Rt[0] == 'P':
                    o = Rt[2]
                    if not (o >= 17 or gr >= 17 or o + gr >= 17):
                        continue
                if lab == 0 and (gl >= 17 or gr >= 17 or gl + gr > 16):
                    continue
                sD += wd
                sN += wn
            if none_e is not None and Lt[0] in ('B', 'P') and Rt[0] in ('B', 'P'):
                sN += none_e[1]
            if 19 * sD > sN:
                dfails += 1
            else:
                bD, bN = _better(bD, bN, sD, sN)
    # coincident ell = r = p: params (dL,dR) edge distances from p
    # aggregate per dR: agg[dR][lidx] = dict rspan -> [wD,wN] over Rkeys
    # passing the last-point check (no outer check).
    def rvalid_coinc(dR, rspan, llab, lg2p):
        gapR = 17 if rspan >= 16 else cap17(rspan + dR)
        if llab == 0 and (gapR >= 17 or lg2p >= 17 or gapR + lg2p > 16):
            return False
        return True

    agg = {}
    for dR in range(1, 18):
        tab = [rvalid_coinc(dR, *rk) for rk in Rkeys]
        per = [defaultdict(lambda: [0, 0]) for _ in range(len(Lkeys))]
        for i, row in enumerate(rows_of_lkey):
            pi = per[i]
            for (j, wd, wn) in row:
                if tab[j]:
                    e = pi[Rkeys[j][0]]
                    e[0] += wd
                    e[1] += wn
        agg[dR] = per
    cfails = 0
    for dL in range(1, 18):
        validL = []
        for i, lk in enumerate(Lkeys):
            fspan, flab, fg2 = lk
            gl = 17 if fspan >= 17 else cap17(dL + fspan)
            if flab == 0 and (gl >= 17 or fg2 >= 17 or gl + fg2 > 16):
                continue
            validL.append((i, gl))
        for dR in range(1, 18):
            sD = 0
            sN = 0
            per = agg[dR]
            for (i, gl) in validL:
                for rspan, e in per[i].items():
                    gr = 17 if rspan >= 16 else cap17(rspan + dR)
                    if gl >= 17 or gr >= 17 or gl + gr >= 17:
                        sD += e[0]
                        sN += e[1]
            for (k2, v) in single:
                _s, posL, posR, lab = k2
                gl = 17 if posL >= 17 else cap17(dL + posL)
                gr = 17 if posR >= 16 else cap17(dR + posR)
                if lab == 0 and (gl >= 17 or gr >= 17 or gl + gr > 16):
                    continue
                if not (gl >= 17 or gr >= 17 or gl + gr >= 17):
                    continue
                sD += v[0]
                sN += v[1]
            if none_e is not None:
                sN += none_e[1]  # D = {p}: p active (L >= 17)
            if 19 * sD > sN:
                cfails += 1
            else:
                bD, bN = _better(bD, bN, sD, sN)
    return dfails, cfails, bD, bN


def middle_task(arg):
    """arg: ('std41',) or ('off41', d) 0<=d<=12 or ('off49', d) 13<=d<=20;
    sigma (part-2 family) at window centre+d.  d=0 uses sigma-centre
    corruption counting."""
    if arg[0] == 'std41':
        W = 41
        entries = window_entries_gen(W, 20)
        label = 'middle-std-W41'
    elif arg[0] == 'off41':
        W = 41
        d = arg[1]
        if d == 0:
            entries = window_entries_gen(W, 20, sigma_center=True)
        else:
            entries = window_entries_gen(W, 20,
                                         site_weights={20 + d: (1, 1, 58)})
        label = 'sigma-W41-d%d' % d
    else:
        W = 49
        d = arg[1]
        entries = window_entries_gen(W, 24, site_weights={24 + d: (1, 1, 58)})
        label = 'sigma-W49-d%d' % d
    df, cf, bD, bN = check_middle_dense(entries)
    return (label, df, cf, bD, bN)


# ---------------------------------------------------------------------- near
def _left_entries(ppos):
    init = (0, INF, 2, 18, 2, INF)
    cur = {init: 1}
    for t in range(ppos):
        nxt = defaultdict(int)
        for (s, pg, lab, fspan, flab, fg2), w in cur.items():
            nxt[(s + 1 if s < 16 else 16, pg, lab, fspan, flab, fg2)] += w * 57
            hasD = (fspan != 18)
            if hasD:
                g = s + 1 if s < 16 else 17
                if pg != INF and lab == 0 and (pg >= 17 or g >= 17 or pg + g > 16):
                    continue
            for nlab, wt in ((0, 1), (1, 2)):
                if not hasD:
                    nf = t if t < 17 else 17
                    nst = (0, INF, nlab, nf, nlab, INF)
                else:
                    nfg2 = (g if g < 17 else 17) if fg2 == INF else fg2
                    nst = (0, g, nlab, fspan, flab, nfg2)
                nxt[nst] += w * wt
        cur = nxt
    out = {}
    for (s, pg, lab, fspan, flab, fg2), w in cur.items():
        key = (fspan, flab, fg2, s, (pg if pg != INF else INF), lab)
        out[key] = out.get(key, 0) + w
    return out


def _right_entries(ppos, W, center):
    init = (0, INF, 0, INF, 0, 0)
    cur = {init: 1}
    for t in range(ppos + 1, W):
        nxt = defaultdict(int)
        for (s, pg, lab, gpA, hasR, dctr), w in cur.items():
            nxt[(s + 1 if s < 16 else 16, pg, lab, gpA, hasR, dctr)] += w * 57
            g = s + 1 if s < 16 else 17
            if hasR and pg != INF and lab == 0 and (pg >= 17 or g >= 17 or pg + g > 16):
                continue
            ndctr = 1 if t == center else dctr
            for nlab, wt in ((0, 1), (1, 2)):
                if not hasR:
                    nst = (0, g, nlab, g, 1, ndctr)
                else:
                    nst = (0, g, nlab, gpA, 1, ndctr)
                nxt[nst] += w * wt
        cur = nxt
    out = {}
    for (s, pg, lab, gpA, hasR, dctr), w in cur.items():
        if not hasR:
            key = (INF, s, 2, INF)
        else:
            key = (gpA, s, lab, (pg if pg != INF else INF))
        e = out.setdefault(key, [0, 0])
        e[0 if dctr else 1] += w
    return out


def _junction_ok(lk):
    fspan, flab, fg2, s, pg, lab = lk
    if fspan == 18:
        return True
    if lab == 0 and pg != INF and (pg >= 17 or s >= 16 or pg + (s + 1) > 16):
        return False
    return True


def near_task(s):
    """Near window (W=41) for counter offset s=1..20 from p (p inside window
    at ppos = 20-s; rho at centre, right of p).  Returns
    (s, distinct_fails, coinc_fails, bestD, bestN)."""
    W = 41
    R = 20
    ppos = R - s
    center = R
    LE = {k: v for k, v in _left_entries(ppos).items() if _junction_ok(k)}
    RE = _right_entries(ppos, W, center)
    types = types_ordinary()
    bD, bN = 0, 0
    # RW per right type: suffix sums over GA
    RW = {}
    for Rt in types:
        dR = Rt[1]
        d = {}
        for rk, v in RE.items():
            gpA, ss, llab, lg2p = rk
            gapR = 17 if ss >= 16 else cap17(ss + dR)
            if Rt[0] == 'C':
                o = Rt[2]
                if o >= 17 or gapR >= 17 or o + gapR > 16:
                    continue
            if llab == 0:
                if lg2p == INF:
                    if gpA >= 17 or gapR >= 17 or gpA + gapR > 16:
                        continue
                else:
                    if lg2p >= 17 or gapR >= 17 or lg2p + gapR > 16:
                        continue
            ga = gapR if gpA == INF else gpA
            e = d.setdefault(ga, [0, 0])
            e[0] += v[0]
            e[1] += v[1]
        suf = {}
        aD = aN = 0
        for x in range(17, 0, -1):
            e = d.get(x, [0, 0])
            aD += e[0]
            aN += e[1]
            suf[x] = (aD, aN)
        RW[Rt] = suf
    dfails = 0
    for Lt in types:
        dL = Lt[1]
        LW = {}
        for lk, w in LE.items():
            fspan, flab, fg2, ss, pg, lab = lk
            if fspan == 18:
                gapL = cap17(dL + ppos)
                gb = gapL
                if Lt[0] == 'C':
                    o = Lt[2]
                    if o >= 17 or gapL >= 17 or o + gapL > 16:
                        continue
            else:
                gapL = 17 if fspan >= 17 else cap17(dL + fspan)
                if Lt[0] == 'C':
                    o = Lt[2]
                    if o >= 17 or gapL >= 17 or o + gapL > 16:
                        continue
                if flab == 0:
                    if fg2 == INF:
                        gpB = 17 if ss >= 16 else ss + 1
                        if gapL >= 17 or gpB >= 17 or gapL + gpB > 16:
                            continue
                    else:
                        if gapL >= 17 or fg2 >= 17 or gapL + fg2 > 16:
                            continue
                gb = 17 if ss >= 16 else ss + 1
            LW[gb] = LW.get(gb, 0) + w
        for Rt in types:
            suf = RW[Rt]
            sD = sN = 0
            for gb, lw in LW.items():
                need = max(1, 17 - gb)
                if need > 17:
                    continue
                sd, sn = suf[need]
                sD += lw * sd
                sN += lw * sn
            if 19 * sD > sN:
                dfails += 1
            else:
                bD, bN = _better(bD, bN, sD, sN)
    # coincident single outside point: params (a, dR, label), a = distance
    # from the point to the left window edge, dR = edge-to-point on the right
    def LWa(a):
        d = {}
        for lk, w in LE.items():
            fspan, flab, fg2, ss, pg, lab = lk
            if fspan == 18:
                F = ppos
                gb = cap17(a + ppos)
            else:
                F = fspan
                gapL = 17 if fspan >= 17 else cap17(a + fspan)
                if flab == 0:
                    if fg2 == INF:
                        gpB = 17 if ss >= 16 else ss + 1
                        if gapL >= 17 or gpB >= 17 or gapL + gpB > 16:
                            continue
                    else:
                        if gapL >= 17 or fg2 >= 17 or gapL + fg2 > 16:
                            continue
                gb = 17 if ss >= 16 else ss + 1
            d[(F, gb)] = d.get((F, gb), 0) + w
        return d

    def RWd(dR):
        d = {}
        for rk, v in RE.items():
            gpA, ss, llab, lg2p = rk
            gapR = 17 if ss >= 16 else cap17(ss + dR)
            if llab == 0:
                if lg2p == INF:
                    if gpA >= 17 or gapR >= 17 or gpA + gapR > 16:
                        continue
                else:
                    if lg2p >= 17 or gapR >= 17 or lg2p + gapR > 16:
                        continue
            ga = gapR if gpA == INF else gpA
            e = d.setdefault((ss, ga), [0, 0])
            e[0] += v[0]
            e[1] += v[1]
        return d

    LWAs = {a: LWa(a) for a in range(1, 18)}
    RWds = {d: RWd(d) for d in range(1, 18)}
    cfails = 0
    for lab0 in (0, 1):
        for a in range(1, 18):
            LW = LWAs[a]
            for dR in range(1, 18):
                RD = RWds[dR]
                byR = defaultdict(list)
                for (rr, ga), v in RD.items():
                    byR[rr].append((ga, v[0], v[1]))
                sufR = {}
                for rr, lst in byR.items():
                    arrD = [0] * 19
                    arrN = [0] * 19
                    mp = {ga: (wd, wn) for ga, wd, wn in lst}
                    aD = aN = 0
                    for x in range(17, 0, -1):
                        wd, wn = mp.get(x, (0, 0))
                        aD += wd
                        aN += wn
                        arrD[x] = aD
                        arrN[x] = aN
                    sufR[rr] = (arrD, arrN)
                sD = sN = 0
                if lab0 == 1:
                    for (F, gb), lw in LW.items():
                        need = max(1, 17 - gb)
                        if need > 17:
                            continue
                        for rr, (arrD, arrN) in sufR.items():
                            sD += lw * arrD[need]
                            sN += lw * arrN[need]
                else:
                    K = 16 - a - dR
                    if K < 0:
                        continue
                    for (F, gb), lw in LW.items():
                        if F >= 17:
                            continue
                        need = max(1, 17 - gb)
                        if need > 17:
                            continue
                        rmax = min(K - F, 16)
                        if rmax < 0:
                            continue
                        for rr in range(0, rmax + 1):
                            if rr in sufR:
                                arrD, arrN = sufR[rr]
                                sD += lw * arrD[need]
                                sN += lw * arrN[need]
                if sN <= 0:
                    continue
                if 19 * sD > sN:
                    cfails += 1
                else:
                    bD, bN = _better(bD, bN, sD, sN)
    return (s, dfails, cfails, bD, bN)


# ------------------------------------------------------------------ block D
def block_D():
    p_loc = F(2019089894973348173767, 2621440000000000000000)
    Rf = 2 * p_loc - 1 - F(1, 10)
    ok(Rf == F(577297894973348173767, 1310720000000000000000),
       "FKG-free threshold fraction")
    Rs = p_loc - F(20, 19) * ((1 - p_loc) + F(1, 20))
    ok(Rs == F(23694265903960578776913, 49807360000000000000000),
       "FKG threshold fraction R*")
    ok(Rf < Rs < F(1, 2), "threshold order Rf < R* < 1/2")
    m_fkg = F(19, 20) * (p_loc - F(1, 4)) - (1 - p_loc) - F(1, 20)
    ok(m_fkg == F(11242425903960578776913, 52428800000000000000000),
       "FKG margin at R=1/4")
    print("    p_loc=%s Rf=%s R*=%s" % (trunc(p_loc), trunc(Rf, 12), trunc(Rs, 12)))

    # gap-sum characterisation of activity, exhaustive small check
    import itertools
    def active_by_window(L, D, q):
        ds = set(D)
        for t in range(q - 15, q + 1):
            win = [(t + i) % L for i in range(16)]
            if q in win and all((u == q) or (u not in ds) for u in win):
                return True
        return False

    def gap_sum(L, D, q):
        ds = sorted(D)
        i = ds.index(q)
        prev = ds[i - 1]
        nxt = ds[(i + 1) % len(ds)]
        return (q - prev) % L or L, (nxt - q) % L or L

    for L in (17, 18):
        checked = 0
        for k in range(1, 6):
            for D in itertools.combinations(range(L), k):
                for q in D:
                    a, b = gap_sum(L, D, q)
                    ok(active_by_window(L, D, q) == (a + b >= 17),
                       "gap-sum activity characterisation L=%d" % L)
                    checked += 1
        print("    gap lemma exhaustive L=%d: %d (D,q) pairs" % (L, checked))

    # class sanity: one-defect-plus-one instances with circular distance
    # >= 41 between the two non-A sites
    def sanity(L, posC, posX, X):
        S = ['A'] * L
        S[posC] = 'C'
        S[posX] = X
        lab = ''.join(S)
        # multiplicities / SING / least singleton
        from collections import Counter
        cnt = Counter(lab)
        singles = sorted(a for a in 'ACGT' if cnt.get(a, 0) == 1)
        ok(singles and singles[0] == 'C', "class instance SING, least singleton C")
        # 16-windows: not all distinct (not in H^(16))
        wins = set()
        for t in range(L):
            wins.add(''.join(lab[(t + i) % L] for i in range(16)))
        ok(len(wins) < L, "class instance not in H^(16) (A^16 repeats)")
        # primitive
        for d in range(1, L):
            if L % d == 0 or True:
                rot = ''.join(lab[(t + d) % L] for t in range(L))
                ok(rot != lab, "class instance primitive")
        # anchor windows around C contain no X
        for j in range(16):
            w = ''.join(lab[(posC - j + i) % L] for i in range(16))
            ok(X not in w, "W_j free of the second marker")
        return lab

    sanity(98, 48, 97, 'G')
    sanity(200, 50, 150, 'T')
    print("    class sanity instances L=98,200: SING, not H^(16), primitive,")
    print("    anchor windows free of second marker: ok")
    print("[D] threshold arithmetic, gap lemma, class sanity: ok")


# ------------------------------------------------------------------ block E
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
    wanted = set(sys.argv[1:]) or {'A', 'B', 'C', 'D', 'E'}
    t0 = time.time()
    with Pool(4) as pool:
        if 'A' in wanted:
            Ls = list(range(17, 121))
            results = pool.map(finite_task, Ls)
            for (L, total, mx, arg) in results:
                if L <= 57:
                    ok(20 * mx < total, "finite DP max<1/20 at L=%d" % L)
                if L in PUBLISHED_PC:
                    ok(F(total, 60 ** L) == PUBLISHED_PC[L],
                       "published P[C] at L=%d" % L)
                    ok(F(mx, total) == PUBLISHED_MAX[L],
                       "published max at L=%d" % L)
            ev = {L: F(mx, total) for (L, total, mx, arg) in results}
            for L in (17, 18, 19, 20, 21, 25, 30, 40, 57, 80, 100, 120):
                print("    L=%3d  max_r P[corrupt|C]=%s" % (L, trunc(ev[L], 12)))
            ok(all(20 * {L: mx for (L, total, mx, a) in results}[L]
                   < {L: total for (L, total, mx, a) in results}[L]
                   for L in range(58, 121)),
               "evidence range L=58..120 also exact <1/20")
            print("[A] finite DP: cross-checks + L=17..57 decisions: ok "
                  "(%0.1fs)" % (time.time() - t0))
        if 'B' in wanted:
            tasks = ([('std41',)] + [('off41', d) for d in range(0, 13)]
                     + [('off49', d) for d in range(13, 21)])
            for (label, df, cf, bD, bN) in pool.map(middle_task, tasks):
                ok(df == 0 and cf == 0, "middle window %s" % label)
                print("    %-12s fails(distinct=%d, coinc=%d) worst ratio %s"
                      % (label, df, cf,
                         trunc(F(bD, bN), 9) if bN else "n/a"), flush=True)
            print("[B] middle window (std + sigma offsets 0..20): ok "
                  "(%0.1fs)" % (time.time() - t0))
        if 'C' in wanted:
            for (s, df, cf, bD, bN) in pool.map(near_task, list(range(1, 21))):
                ok(df == 0 and cf == 0, "near window s=%d" % s)
                print("    s=%2d fails(distinct=%d, coinc=%d) worst ratio %s"
                      % (s, df, cf, trunc(F(bD, bN), 9) if bN else "n/a"),
                      flush=True)
            print("[C] near windows s=1..20: ok (%0.1fs)" % (time.time() - t0))
    if 'D' in wanted:
        block_D()
    if 'E' in wanted:
        try:
            with open("docs/research/x10-cond19-506.md") as f:
                note = f.read()
            block_E(note)
        except FileNotFoundError:
            print("[E] skipped: note not found (run from the repository root)")
    print("all checks passed:", CHECKS, "(%0.1fs)" % (time.time() - t0))


if __name__ == "__main__":
    main()
