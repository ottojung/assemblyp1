#!/usr/bin/env python3
"""Independent audit checks for docs/research/x10-o4-info-506.md (#506, O4).

Written from the definitions for the audit; shares no code with the
author's verifier docs/research/verify_506_x10_o4_info.py (different
law-DP formulation, independently structured log bounds, own float DP).
Standard library only; exact integer/rational arithmetic (Fractions)
where exactness is claimed; no randomness.

Read model (exactly eps = 1/20, B = L slice, h = L): a read is a uniform
rotation of S or of its reverse complement (2L equally likely window
starts), then iid symmetric substitution (stay w.p. 57/60, mutate w.p.
1/60 each). Z_e^{T,C} is the lag-e (T,C) pair count.

  [A] Law sanity: every computed law has total weight 2L*60^L; all truths
      at the same (L,e) share support (Lemma BANDIT-KL finiteness premise).
  [B] Exact off-diagonal mean equality: E[count] under H_d equals E under
      H_{D'} (Fractions) for every d != e in the grid.
  [C] Diagonal KL rigorous intervals match the note's quoted table; L*KL
      grows on the exact range (pre-asymptotic).
  [D] Off-diagonal ratios sum_{d<D,d!=e} KL_e / KL_e (written reading) and
      the extended d <= D reading: all far below 1; max at L = 8; at fixed
      e they shrink with L.
  [E] Lemma I1 (e = 1 cycle/mixture identity): per-Y counting step checked
      by exhaustive enumeration over all 4^L noisy reads (L <= 5);
      distributional identity cycle-DP + mixture == rotation-average law
      for L = 2..8 all d, L = 12,16,24,32 (d in {1,D'}), plus non-H_d
      circular truths.
  [F] Float cross-checks (evidence only): float cycle-DP + mixture agrees
      with the exact rational laws at L = 8,16; Section 4 table spot-checks
      at L = 256,512,1024; orientation split; crossover arithmetic.
  [G] Text checks: conjectures labelled, O4 OPEN, seq-note citations,
      truncation repaired (R-AUD1), orientation narrowed (R-AUD2); gap map
      cites the note and both verifiers.
"""

import math
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-info-506.md"
GAPMAP = HERE / "m2-gap-map-506.md"

CHECKS = 0
FAILED = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILED.append(msg)


T, C, G, A = 0, 1, 2, 3
RC_MAP = [3, 2, 1, 0]
STAY = Fraction(57, 60)
MUT = Fraction(1, 60)


def H_word(L, d):
    w = [A] * L
    w[0] = T
    w[d % L] = C
    w[(d + 1) % L] = G
    return w


def revcomp(w):
    return [RC_MAP[x] for x in reversed(w)]


# ---------------------------------------------------------------- laws
# Sliding-window DP over linear reads (independent formulation: the state
# is the trailing e-tuple, not residue classes).

def linear_count_law(truth, e):
    L = len(truth)
    total = {}
    for base in (truth, revcomp(truth)):
        for t in range(L):
            u = [base[(t + i) % L] for i in range(L)]
            # state: (hist, nheld, k) -> weight; hist = base-4 trailing tuple
            cur = {}
            for y in range(4):
                w = 57 if y == u[0] else 1
                cur[(y, 1, 0)] = cur.get((y, 1, 0), 0) + w
            for pos in range(1, L):
                b = u[pos]
                nxt = {}
                mod = 4 ** (e - 1) if e > 1 else 1
                for (hist, nheld, k), w0 in cur.items():
                    for y in range(4):
                        w = w0 * (57 if y == b else 1)
                        if nheld < e:
                            nh = hist * 4 + y
                            inc = 0
                            if pos >= e and nheld == e:
                                pass
                            if pos >= e:
                                # hist holds nheld letters ending at pos-1;
                                # oldest (at pos-e) present iff nheld == e
                                if nheld == e and hist // (4 ** (e - 1)) == T and y == C:
                                    inc = 1
                            key = (nh % (4 ** e), e if nheld + 1 > e else nheld + 1, k + inc)
                            nxt[key] = nxt.get(key, 0) + w
                        else:
                            old = hist // (4 ** (e - 1)) if e > 1 else hist
                            if e == 1:
                                old = hist
                            inc = 1 if (pos >= e and old == T and y == C) else 0
                            nh = (hist % mod) * 4 + y if e > 1 else y
                            key = (nh, e, k + inc)
                            nxt[key] = nxt.get(key, 0) + w
                cur = nxt
            for (hist, nheld, k), w in cur.items():
                total[k] = total.get(k, 0) + w
    return total, 2 * L * (60 ** L)


def cycle_count_law(truth):
    # First-letter-enumerated cycle DP (independent structure).
    L = len(truth)
    total = {}
    for base in (truth, revcomp(truth)):
        a = base[:]
        for y0 in range(4):
            w0 = 57 if y0 == a[0] else 1
            cur = {(y0, 0): w0}
            for j in range(1, L):
                b = a[j]
                nxt = {}
                for (prev, k), w in cur.items():
                    for y in range(4):
                        inc = 1 if (prev == T and y == C) else 0
                        key = (y, k + inc)
                        nxt[key] = nxt.get(key, 0) + w * (57 if y == b else 1)
                cur = nxt
            for (prev, k), w in cur.items():
                wrap = 1 if (prev == T and y0 == C) else 0
                total[k + wrap] = total.get(k + wrap, 0) + w
    return total, 2 * (60 ** L)


def apply_mixture(cyc, W, L):
    out = {}
    for k in range(L + 1):
        v = cyc.get(k, 0) * (L - k) + cyc.get(k + 1, 0) * (k + 1)
        if v:
            out[k] = Fraction(v, L * W)
    return out


# ------------------------------------------------------- rigorous log
def _atanh_series(t, n):
    s = Fraction(0)
    p = t
    for i in range(n):
        s += p / (2 * i + 1)
        p *= t * t
    tail = p / ((2 * n + 1) * (1 - t * t))
    return 2 * s, 2 * (s + tail)


_LN2 = None


def _ln2():
    global _LN2
    if _LN2 is None:
        _LN2 = _atanh_series(Fraction(1, 3), 80)
    return _LN2


def ln_interval(r, n=30):
    assert r > 0
    k = 0
    rr = r
    while rr >= 2:
        rr /= 2
        k += 1
    while rr < 1:
        rr *= 2
        k -= 1
    m = rr
    assert Fraction(1) <= m < 2
    t = (m - 1) / (m + 1)
    if t == 0:
        a = b = Fraction(0)
    else:
        assert Fraction(0) < t <= Fraction(1, 3)
        a, b = _atanh_series(t, n)
    c, d = _ln2()
    return k * c + a, k * d + b


def kl_interval(w1, W1, w2, W2, n=30):
    assert set(w1.keys()) == set(w2.keys()), "support mismatch"
    lo = Fraction(0)
    hi = Fraction(0)
    for k in w1:
        c = Fraction(w1[k], W1)
        r = Fraction(w1[k] * W2, w2[k] * W1)
        l, h = ln_interval(r, n)
        lo += c * l
        hi += c * h
    return lo, hi


def law_mean(w, W):
    return sum(Fraction(k) * v for k, v in w.items()) / W


LAWS = {}


def get_law(L, d, e):
    key = (L, d, e)
    if key not in LAWS:
        LAWS[key] = linear_count_law(H_word(L, d), e)
    return LAWS[key]


GRID = []
for _L in (8, 12, 16, 24, 32):
    _D = _L // 4
    _es = (1, 2) if _L >= 24 else tuple(range(1, _D + 1))
    for _e in _es:
        for _d in list(range(1, _D + 1)) + [_D + 1]:
            GRID.append((_L, _d, _e))


# ---------------------------------------------------------------- [A]
def block_A():
    for (L, d, e) in GRID:
        w, W = get_law(L, d, e)
        check(sum(w.values()) == W == 2 * L * (60 ** L),
              "total weight L=%d d=%d e=%d" % (L, d, e))
    for L in (8, 12, 16, 24, 32):
        D = L // 4
        es = (1, 2) if L >= 24 else tuple(range(1, D + 1))
        for e in es:
            base = None
            for d in list(range(1, D + 1)) + [D + 1]:
                w, W = get_law(L, d, e)
                if base is None:
                    base = set(w.keys())
                else:
                    check(set(w.keys()) == base,
                          "support drift L=%d d=%d e=%d" % (L, d, e))


# ---------------------------------------------------------------- [B]
def block_B():
    for L in (8, 12, 16, 24, 32):
        D = L // 4
        Dp = D + 1
        es = (1, 2) if L >= 24 else tuple(range(1, D + 1))
        for e in es:
            w0, W0 = get_law(L, Dp, e)
            m0 = law_mean(w0, W0)
            for d in range(1, D + 1):
                if d == e:
                    continue
                w, W = get_law(L, d, e)
                check(law_mean(w, W) == m0,
                      "mean gap L=%d d=%d e=%d" % (L, d, e))


# ---------------------------------------------------------------- [C]
QUOTED_DIAG = {
    (8, 1): 0.352030682,
    (8, 2): 0.2340008571,
    (12, 1): 0.424808819,
    (12, 2): 0.3066832798,
    (16, 1): 0.4742302632,
    (16, 2): 0.3653006726,
    (24, 1): 0.5413598654,
    (24, 2): 0.4484139285,
    (32, 1): 0.5884135917,
    (32, 2): 0.5077887696,
}


def block_C():
    prev = {}
    for (L, e), q in sorted(QUOTED_DIAG.items()):
        Dp = L // 4 + 1
        w0, W0 = get_law(L, Dp, e)
        wd, Wd = get_law(L, e, e)
        lo, hi = kl_interval(w0, W0, wd, Wd)
        check(abs(float(lo) - q) < 2e-9 and abs(float(hi) - q) < 2e-9,
              "diag value L=%d e=%d got [%.10g,%.10g] quoted %.10g"
              % (L, e, float(lo), float(hi), q))
        check(hi - lo <= Fraction(1, 10 ** 9),
              "diag interval tight L=%d e=%d" % (L, e))
        check(lo > 0, "diag KL positive L=%d e=%d" % (L, e))
        print("  audit diag L=%d e=%d: KL in [%.10g, %.10g] L*KL=%.4f"
              % (L, e, float(lo), float(hi), float(lo) * L))
        if e in prev:
            check(float(lo) * L > prev[e],
                  "L*KL grows L=%d e=%d" % (L, e))
        prev[e] = float(lo) * L


# ---------------------------------------------------------------- [D]
def block_D():
    worst = 0.0
    worst_at = None
    for L in (8, 12, 16, 24, 32):
        D = L // 4
        Dp = D + 1
        es = (1, 2) if L >= 24 else tuple(range(1, D + 1))
        for e in es:
            w0, W0 = get_law(L, Dp, e)
            wd, Wd = get_law(L, e, e)
            kd_lo, kd_hi = kl_interval(w0, W0, wd, Wd)
            for extended in (False, True):
                ds = [d for d in range(1, D + (1 if extended else 0)) if d != e]
                s_lo = Fraction(0)
                s_hi = Fraction(0)
                for d in ds:
                    wo, Wo = get_law(L, d, e)
                    lo, hi = kl_interval(w0, W0, wo, Wo)
                    s_lo += lo
                    s_hi += hi
                if not ds:
                    check(s_lo == 0 and s_hi == 0, "empty sum L=8 e=1")
                    print("  audit ratio L=8 e=1 (written): empty sum = 0")
                    continue
                ratio = float(s_hi) / float(kd_lo)
                if not extended and ratio > worst:
                    worst, worst_at = ratio, (L, e)
                check(ratio < 1,
                      "ratio below 1 L=%d e=%d ext=%s got %s" % (L, e, extended, ratio))
                print("  audit ratio L=%d e=%d ext=%s: offsum in [%.4g,%.4g] ratio<=%.4g"
                      % (L, e, extended, float(s_lo), float(s_hi), ratio))
    print("  audit max written-reading ratio: %.4g at L=%s e=%s"
          % (worst, worst_at[0], worst_at[1]))
    check(worst <= 0.0023, "max ratio <= 0.0023 across grid")
    # shrinking at fixed e (written reading), L = 8..32 for e = 1, 2
    for e in (1, 2):
        rs = []
        for L in (8, 12, 16, 24, 32):
            D = L // 4
            Dp = D + 1
            w0, W0 = get_law(L, Dp, e)
            wd, Wd = get_law(L, e, e)
            kd_lo, kd_hi = kl_interval(w0, W0, wd, Wd)
            s_hi = Fraction(0)
            for d in [d for d in range(1, D) if d != e]:
                wo, Wo = get_law(L, d, e)
                lo, hi = kl_interval(w0, W0, wo, Wo)
                s_hi += hi
            rs.append((L, float(s_hi) / float(kd_lo)))
        for i in range(1, len(rs)):
            check(rs[i][1] < rs[i - 1][1] or (e == 1 and rs[i - 1][0] == 8),
                  "ratio shrinks L=%s->%s e=%d" % (rs[i - 1][0], rs[i][0], e))


# ---------------------------------------------------------------- [E]
def block_E():
    # E1: per-Y counting step of the Lemma I1 proof, exhaustive over all
    # 4^L noisy circular reads at L <= 5.
    for L in (2, 3, 4, 5):
        d = 1 if L > 2 else 0
        S = H_word(L, d)
        nY = 0
        for code in range(4 ** L):
            Y = [(code // (4 ** s)) % 4 for s in range(L)]
            M = sum(1 for s in range(L) if Y[s] == T and Y[(s + 1) % L] == C)
            nB = 0
            for t in range(L):
                B = 1 if (Y[(t - 1) % L] == T and Y[t] == C) else 0
                Clin = sum(1 for i in range(L - 1)
                           if Y[(t + i) % L] == T and Y[(t + i + 1) % L] == C)
                check(Clin == M - B, "per-Y identity L=%d" % L)
                nB += B
            check(nB == M, "missing-edge count L=%d" % L)
            nY += 1
        check(nY == 4 ** L, "exhaustion L=%d" % L)
        print("  audit per-Y identity: L=%d over all %d noisy reads" % (L, nY))
    # E2: distributional identity on H_d for small L (all d) and the
    # note's grid, plus non-H_d circular truths.
    small = []
    for L in range(2, 9):
        D = L // 4
        for d in range(0, max(2, D + 1)):
            if d < L:
                small.append((L, d))
    for (L, d) in small:
        cyc, W = cycle_count_law(H_word(L, d))
        mix = apply_mixture(cyc, W, L)
        w, W2 = get_law(L, d, 1) if (L, d, 1) in LAWS else linear_count_law(H_word(L, d), 1)
        check(W2 == W * L, "identity denominator L=%d d=%d" % (L, d))
        check({k: Fraction(v, W2) for k, v in w.items()} == mix,
              "identity L=%d d=%d" % (L, d))
    for L in (8, 12, 16, 24, 32):
        Dp = L // 4 + 1
        for d in (1, Dp):
            cyc, W = cycle_count_law(H_word(L, d))
            check(sum(cyc.values()) == W, "cycle total L=%d d=%d" % (L, d))
            mix = apply_mixture(cyc, W, L)
            w, W2 = get_law(L, d, 1)
            check(W2 == W * L, "identity denominator L=%d d=%d" % (L, d))
            check({k: Fraction(v, W2) for k, v in w.items()} == mix,
                  "identity L=%d d=%d" % (L, d))
    print("  audit mixture identity: L=2..8 all d + grid d in {1,D'}")
    for S, lab in [([T] * 6, "all-T"), ([A, T] * 4, "alternating"),
                   ([T, C, G, A, T, C, G, A], "periodic-4")]:
        cyc, W = cycle_count_law(S)
        L = len(S)
        mix = apply_mixture(cyc, W, L)
        w, W2 = linear_count_law(S, 1)
        check(W2 == W * L, "identity denominator " + lab)
        check({k: Fraction(v, W2) for k, v in w.items()} == mix,
              "identity non-H_d " + lab)
    print("  audit mixture identity: 3 non-H_d circular truths")


# ------------------------------------------------------- float tools
def cycle_dist_float(truth, orient):
    L = len(truth)
    a = truth[:] if orient == 0 else revcomp(truth)
    pe_cache = [[1 / 60.0] * 4 for _ in range(L)]
    for j in range(L):
        pe_cache[j][a[j]] = 0.95
    dp = [[[0.0] * (L + 1) for _ in range(2)] for _ in range(2)]
    for y in range(4):
        dp[1 if y == C else 0][1 if y == T else 0][0] += pe_cache[0][y]
    for j in range(1, L):
        pe = pe_cache[j]
        ndp = [[[0.0] * (L + 1) for _ in range(2)] for _ in range(2)]
        for fC in (0, 1):
            for curT in (0, 1):
                row = dp[fC][curT]
                if sum(row) == 0.0:
                    continue
                for y in range(4):
                    w = pe[y]
                    tgt = ndp[fC][1 if y == T else 0]
                    if curT and y == C:
                        for k in range(L - 1, -1, -1):
                            v = row[k]
                            if v:
                                tgt[k + 1] += v * w
                    else:
                        for k in range(L + 1):
                            v = row[k]
                            if v:
                                tgt[k] += v * w
        dp = ndp
    acc = [0.0] * (L + 1)
    for fC in (0, 1):
        for curT in (0, 1):
            row = dp[fC][curT]
            if fC and curT:
                for k in range(L):
                    acc[k + 1] += row[k]
            else:
                for k in range(L + 1):
                    acc[k] += row[k]
    return acc


def mixture_float(cyc, L):
    return [cyc[k] * (L - k) / L + cyc[k + 1] * (k + 1) / L for k in range(L)] + \
           [cyc[L] * 0.0]


def kl_float(p, q):
    s = 0.0
    for a, b in zip(p, q):
        if a > 0.0:
            s += a * math.log(a / b)
    return s


FLOAT_TABLE = {
    256: (0.880489, 225.4),
    512: (0.817741, 418.7),
    1024: (0.673171, 689.3),
}


def block_F():
    # F1: float route agrees with exact laws at small L.
    for L in (8, 16):
        Dp = L // 4 + 1
        for d in (1, Dp):
            exact, W = get_law(L, d, 1)
            fl = mixture_float(cycle_dist_float(H_word(L, d), 0), L)
            fr = mixture_float(cycle_dist_float(H_word(L, d), 1), L)
            favg = [0.5 * (x + y) for x, y in zip(fl, fr)]
            worst = 0.0
            for k, v in exact.items():
                worst = max(worst, abs(Fraction(v, W) - Fraction(favg[k]).limit_denominator(10 ** 16)))
            mad = max(abs(float(Fraction(v, W)) - favg[k]) for k, v in exact.items())
            check(mad <= 1e-12, "float/exact agree L=%d d=%d mad=%g" % (L, d, mad))
            print("  audit float/exact L=%d d=%d: max abs diff %.3g" % (L, d, mad))
    # F2: Section 4 table spot-checks.
    for L, (qkl, qlkl) in sorted(FLOAT_TABLE.items()):
        Dp = L // 4 + 1
        p = [(x + y) * 0.5 for x, y in
             zip(mixture_float(cycle_dist_float(H_word(L, Dp), 0), L),
                 mixture_float(cycle_dist_float(H_word(L, Dp), 1), L))]
        q = [(x + y) * 0.5 for x, y in
             zip(mixture_float(cycle_dist_float(H_word(L, 1), 0), L),
                 mixture_float(cycle_dist_float(H_word(L, 1), 1), L))]
        kl = kl_float(p, q)
        check(abs(kl - qkl) / qkl < 1e-6,
              "float table L=%d got %.6f quoted %.6f" % (L, kl, qkl))
        check(abs(kl * L - qlkl) < 0.2,
              "float L*KL L=%d got %.2f quoted %.1f" % (L, kl * L, qlkl))
        print("  audit float table L=%d: KL=%.6f L*KL=%.1f" % (L, kl, kl * L))
    # F3: orientation split at L = 16 (forward carries; reverse tiny).
    L = 16
    Dp = L // 4 + 1
    pf = mixture_float(cycle_dist_float(H_word(L, Dp), 0), L)
    qf = mixture_float(cycle_dist_float(H_word(L, 1), 0), L)
    pr = mixture_float(cycle_dist_float(H_word(L, Dp), 1), L)
    qr = mixture_float(cycle_dist_float(H_word(L, 1), 1), L)
    kf, kr = kl_float(pf, qf), kl_float(pr, qr)
    check(1.6 <= kf <= 2.0, "forward KL L=16 got %s" % kf)
    check(kr <= 3e-6, "reverse KL L=16 got %s" % kr)
    print("  audit orientation L=16: fwd=%.4f rev=%.3g" % (kf, kr))
    # F4: crossover arithmetic from the heuristic (evidence only).
    sig = Fraction(57, 60) * Fraction(57, 60) - Fraction(1, 3600)
    check(abs(float(sig) - 0.9) < 0.01, "one-pair signal ~0.9")
    lo, hi = 1500 / 3600, 3600 / 3600
    check(lo <= float(sig) <= hi + 0.1, "crossover scale")
    print("  audit crossover: signal=%.4f noise=L/3600 meet near L~%.0f"
          % (float(sig), float(sig) * 3600))


# ---------------------------------------------------------------- [G]
def block_G():
    import re
    text = re.sub(r"\s+", " ", NOTE.read_text(encoding="utf-8"))
    check("**Conjecture (Info-Off).**" in text, "note states Info-Off")
    check("**Conjecture (Info-Upper)" in text, "note states Info-Upper")
    check("conjecture" in text, "note labels conjectures")
    check("O4 stays **OPEN**" in text, "note keeps O4 open")
    check("x10-o4-seq-506.md" in text, "note cites SEQ-TC note")
    check("x10-o4-seq-506-review.md" in text, "note cites SEQ-TC audit")
    check("Corollary 6.2" in text, "note cites conditional corollary")
    check("R-AUD1" in text, "repair note R-AUD1 present")
    check("R-AUD2" in text, "repair note R-AUD2 present")
    check("R-AUD3" in text, "repair note R-AUD3 present")
    check("truncated 47" not in text and "truncated 72" not in text,
          "truncation marker removed")
    check("no general lower bound" in text, "scope sentence present")
    gap = re.sub(r"\s+", " ", GAPMAP.read_text(encoding="utf-8"))
    check("x10-o4-info-506.md" in gap, "gap map cites info note")
    check("verify_506_x10_o4_info.py" in gap, "gap map cites info verifier")
    check("verify_506_x10_o4_info_audit.py" in gap, "gap map cites audit verifier")
    check("x10-o4-info-506-review.md" in gap, "gap map cites this review")


def main():
    print("[A] law sanity")
    block_A()
    print("[B] off-diagonal mean equality")
    block_B()
    print("[C] diagonal KL intervals")
    block_C()
    print("[D] off-diagonal ratios")
    block_D()
    print("[E] e=1 cycle/mixture identity")
    block_E()
    print("[F] float cross-checks (evidence only)")
    block_F()
    print("[G] text checks")
    block_G()
    if FAILED:
        print("FAIL: %d/%d audit checks failed" % (len(FAILED), CHECKS))
        for m in FAILED[:20]:
            print("  - " + m)
        return 1
    print("OK: %d audit checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
