#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o4-info-506.md (#506, O4).

Standard library and fractions.Fraction only; exact integer/rational
arithmetic; no randomness.

Read model (exactly eps = 1/20, B = L slice, h = L): a read is a uniform
rotation of S or of its reverse complement (2L equally likely window starts),
then iid symmetric substitution (stay w.p. 57/60, mutate w.p. 1/60 each).
Z_e^{T,C} is the lag-e (T,C) pair count; its law is computed by exact
integer-weight path DP (weights sum to 2L*60^L). KL values are rigorous
Fraction intervals via a range-reduced atanh series for log with an explicit
geometric tail bound.

  [A] Law sanity: every computed law has total weight 2L*60^L, and all
      truths at the same (L,e) have identical support (the finiteness
      premise used by Lemma BANDIT-KL of the SEQ-TC note).
  [B] Exact off-diagonal mean equality: E[count] under H_d equals
      E[count] under H_{D'} (as Fractions) for every d != e.
  [C] Exact diagonal KL intervals at (L,e) in {8,12,16,24,32}x{1,2}:
      tight hardcoded bounds; L*KL grows (pre-asymptotic regime).
  [D] Exact off-diagonal sums and ratios sum_{d<D,d!=e} KL_e / KL_e
      (the (Info-Off) written-formula reading) at L = 8,12,16 (all e)
      and L = 24,32 (e = 1,2): all far below 1; max 0.0023 at L = 8.
      The extended d <= D reading is also checked.
  [E] The e = 1 cycle/mixture identity (Lemma I1 of the note): the
      cycle-count law from the O(L*K) cycle DP, pushed through the
      mixture formula, exactly equals the rotation-average law, at
      L = 8,12,16,24,32 and d in {1, D'}.
  [F] Text checks: the note states both conjectures as conjectures,
      keeps O4 OPEN, cites the gap map; the gap map cites the note.
"""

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
COMP = [3, 2, 1, 0]


def H(L, d):
    w = [A] * L
    w[0] = T
    w[d % L] = C
    w[(d + 1) % L] = G
    return w


def rc(w):
    return [COMP[x] for x in reversed(w)]


def count_law_rot(truth, e):
    L = len(truth)
    acc = {}
    for orient in (truth, rc(truth)):
        for t in range(L):
            u = [orient[(t + i) % L] for i in range(L)]
            comp = {0: 1}
            for r in range(e):
                verts = list(range(r, L, e))
                dp = {}
                a0 = u[verts[0]]
                for y in range(4):
                    dp[(y, 0)] = dp.get((y, 0), 0) + (57 if y == a0 else 1)
                for j in range(1, len(verts)):
                    b = u[verts[j]]
                    ndp = {}
                    for (yp, k), w0 in dp.items():
                        for y in range(4):
                            w = (57 if y == b else 1) * w0
                            inc = 1 if (yp == T and y == C) else 0
                            ndp[(y, k + inc)] = ndp.get((y, k + inc), 0) + w
                    dp = ndp
                path = {}
                for (y, k), w in dp.items():
                    path[k] = path.get(k, 0) + w
                new = {}
                for k1, w1 in comp.items():
                    for k2, w2 in path.items():
                        new[k1 + k2] = new.get(k1 + k2, 0) + w1 * w2
                comp = new
            for k, w in comp.items():
                acc[k] = acc.get(k, 0) + w
    return acc, 2 * L * (60 ** L)


def cycle_law(truth):
    """Exact integer-weight law of the e=1 CYCLE count (all L cycle edges).
    Returns (dict count -> weight, total = 2*60^L)."""
    L = len(truth)
    acc = {}
    for orient in (truth, rc(truth)):
        a = orient[:]
        dp = {}
        for y in range(4):
            key = (1 if y == C else 0, 1 if y == T else 0)
            row = dp.setdefault(key, {})
            row[0] = row.get(0, 0) + (57 if y == a[0] else 1)
        for j in range(1, L):
            b = a[j]
            ndp = {}
            for (fC, curT), row in dp.items():
                for k, w in row.items():
                    for y in range(4):
                        ww = w * (57 if y == b else 1)
                        inc = 1 if (curT and y == C) else 0
                        key = (fC, 1 if y == T else 0)
                        d2 = ndp.setdefault(key, {})
                        d2[k + inc] = d2.get(k + inc, 0) + ww
            dp = ndp
        for (fC, curT), row in dp.items():
            wrap = 1 if (fC and curT) else 0
            for k, w in row.items():
                acc[k + wrap] = acc.get(k + wrap, 0) + w
    return acc, 2 * (60 ** L)


def mixture(cyc, W, L):
    """Lemma I1 mixture: cycle law -> start-averaged linear law (Fractions)."""
    out = {}
    for k in range(L + 1):
        c0 = cyc.get(k, 0)
        c1 = cyc.get(k + 1, 0)
        val = c0 * (L - k) + c1 * (k + 1)
        if val:
            out[k] = Fraction(val, L * W)
    return out


def atanh_series(t, nterms):
    s = Fraction(0)
    for i in range(nterms):
        s += t ** (2 * i + 1) / (2 * i + 1)
    tail = t ** (2 * nterms + 1) / ((2 * nterms + 1) * (1 - t * t))
    return 2 * s, 2 * (s + tail)


_LOG2 = None


def log2_bounds():
    global _LOG2
    if _LOG2 is None:
        _LOG2 = atanh_series(Fraction(1, 3), 60)
    return _LOG2


def log_bounds_fr(r, nterms=25):
    assert r > 0
    k = 0
    two = Fraction(2)
    rr = r
    while rr >= 2:
        rr /= 2
        k += 1
    while rr < 1:
        rr *= 2
        k -= 1
    m = rr
    assert Fraction(1) <= m < 2, (r, k, m)
    t = (m - 1) / (m + 1)
    if t == 0:
        s_lo = s_hi = Fraction(0)
    else:
        assert Fraction(0) < t < Fraction(1, 3) or t == 0
        s_lo, s_hi = atanh_series(t, nterms)
    l2_lo, l2_hi = log2_bounds()
    return k * l2_lo + s_lo, k * l2_hi + s_hi


def kl_interval(w1, W1, w2, W2, nterms=25):
    assert set(w1.keys()) == set(w2.keys()), "support mismatch"
    lo = Fraction(0)
    hi = Fraction(0)
    for k in w1:
        c = Fraction(w1[k], W1)
        r = Fraction(w1[k] * W2, w2[k] * W1)
        l, h = log_bounds_fr(r, nterms)
        lo += c * l
        hi += c * h
    return lo, hi


def mean_of(w, W):
    return sum(Fraction(k) * v for k, v in w.items()) / W


LAWS = {}


def get_law(L, d, e):
    key = (L, d, e)
    if key not in LAWS:
        w, W = count_law_rot(H(L, d), e)
        LAWS[key] = (w, W)
    return LAWS[key]


# ---------------------------------------------------------------- [A]
def block_A():
    for L in (8, 12, 16, 24, 32):
        D = L // 4
        Dp = D + 1
        es = (1, 2) if L >= 24 else tuple(range(1, D + 1))
        for e in es:
            if e > D:
                continue
            base = None
            for d in list(range(1, D + 1)) + [Dp]:
                if L >= 24 and not (d in (1, 2, D - 1, D, Dp) or (e <= 2 and d == e)):
                    if not (L <= 32 and e <= 2 and d < D):
                        pass
                w, W = get_law(L, d, e)
                check(sum(w.values()) == W == 2 * L * (60 ** L),
                      "total weight L=%d d=%d e=%d" % (L, d, e))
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
            m0 = mean_of(w0, W0)
            for d in range(1, D + 1):
                if d == e:
                    continue
                w, W = get_law(L, d, e)
                check(mean_of(w, W) == m0,
                      "mean gap L=%d d=%d e=%d" % (L, d, e))


# ---------------------------------------------------------------- [C]
DIAG_BOUNDS = {
    # (L, e): (KL_lo_floor, KL_hi_cap) as floats
    (8, 1): (0.3520306, 0.3520307),
    (8, 2): (0.2340008, 0.2340009),
    (12, 1): (0.4248088, 0.4248089),
    (12, 2): (0.3066832, 0.3066833),
    (16, 1): (0.4742302, 0.4742303),
    (16, 2): (0.3653006, 0.3653007),
    (24, 1): (0.5413598, 0.5413599),
    (24, 2): (0.4484139, 0.4484140),
    (32, 1): (0.5884135, 0.5884136),
    (32, 2): (0.5077887, 0.5077888),
}


def block_C():
    for (L, e), (flo, cap) in sorted(DIAG_BOUNDS.items()):
        Dp = L // 4 + 1
        w0, W0 = get_law(L, Dp, e)
        wd, Wd = get_law(L, e, e)
        lo, hi = kl_interval(w0, W0, wd, Wd)
        check(float(lo) >= flo and float(hi) <= cap,
              "diag KL bounds L=%d e=%d got [%.12g,%.12g]" % (L, e, float(lo), float(hi)))
        check(hi - lo <= Fraction(1, 10 ** 9),
              "diag KL interval tight L=%d e=%d" % (L, e))
        print("  diag L=%d e=%d: KL in [%.10g, %.10g] L*KL=%.4f" %
              (L, e, float(lo), float(hi), float(lo) * L))


# ---------------------------------------------------------------- [D]
RATIO_CAPS = {
    # (L, kind): cap on sum_{d<D,d!=e} KL_e / KL_e (written reading)
    (8, 1): 1e-12,   # empty sum
    (8, 2): 0.0023,
    (12, 1): 1e-6,
    (12, 2): 6e-6,
    (12, 3): 2.2e-5,
    (16, 1): 1e-6,
    (16, 2): 3e-6,
    (16, 3): 3e-6,
    (16, 4): 7e-6,
    (24, 1): 1e-6,
    (24, 2): 2e-6,
    (32, 1): 1e-6,
    (32, 2): 2e-6,
}

RATIO_CAPS_EXT = {
    (8, 1): 1.1e-6,
    (8, 2): 0.0023,
    (12, 1): 1e-6,
    (12, 2): 6e-6,
    (12, 3): 2.2e-5,
    (16, 1): 1e-6,
    (16, 2): 3e-6,
    (16, 3): 3e-6,
    (16, 4): 7e-6,
    (24, 1): 1e-6,
    (24, 2): 2e-6,
    (32, 1): 1e-6,
    (32, 2): 2e-6,
}


def block_D():
    for (L, e), cap in sorted(RATIO_CAPS.items()):
        D = L // 4
        Dp = D + 1
        w0, W0 = get_law(L, Dp, e)
        wd, Wd = get_law(L, e, e)
        kd_lo, kd_hi = kl_interval(w0, W0, wd, Wd)
        check(kd_lo > 0, "diag KL positive L=%d e=%d" % (L, e))
        for extended, caps in ((False, RATIO_CAPS), (True, RATIO_CAPS_EXT)):
            ds = [d for d in range(1, D + (1 if extended else 0)) if d != e]
            s_lo = Fraction(0)
            s_hi = Fraction(0)
            for d in ds:
                wo, Wo = get_law(L, d, e)
                lo, hi = kl_interval(w0, W0, wo, Wo)
                s_lo += lo
                s_hi += hi
            if not extended and not ds:
                check(s_lo == 0 and s_hi == 0, "empty sum L=8 e=1")
                print("  ratio L=8 e=1 (written): empty sum = 0")
                continue
            ratio_hi = float(s_hi) / float(kd_lo)
            cap = caps[(L, e)]
            check(ratio_hi <= cap,
                  "ratio cap L=%d e=%d ext=%s got %s" % (L, e, extended, ratio_hi))
            print("  ratio L=%d e=%d ext=%s: offsum in [%.4g,%.4g] ratio<=%.4g (cap %.1g)" %
                  (L, e, extended, float(s_lo), float(s_hi), ratio_hi, cap))


# ---------------------------------------------------------------- [E]
def block_E():
    for L in (8, 12, 16, 24, 32):
        Dp = L // 4 + 1
        for d in (1, Dp):
            cyc, W = cycle_law(H(L, d))
            check(sum(cyc.values()) == W,
                  "cycle total L=%d d=%d" % (L, d))
            mix = mixture(cyc, W, L)
            w, W2 = get_law(L, d, 1)
            check(W2 == W * L, "identity denominator L=%d d=%d" % (L, d))
            got = {k: Fraction(v, W2) for k, v in w.items()}
            check(got == mix, "identity L=%d d=%d" % (L, d))


# ---------------------------------------------------------------- [F]
def block_F():
    text = NOTE.read_text(encoding="utf-8")
    check("**Conjecture (Info-Off).**" in text, "note states Info-Off")
    check("**Conjecture (Info-Upper)" in text, "note states Info-Upper")
    check("conjecture" in text, "note labels conjectures")
    check("O4 stays **OPEN**" in text, "note keeps O4 open")
    check("x10-o4-seq-506.md" in text, "note cites SEQ-TC note")
    check("Cor 6.2" in text or "Corollary 6.2" in text,
          "note cites conditional corollary")
    gap = GAPMAP.read_text(encoding="utf-8")
    check("x10-o4-info-506.md" in gap, "gap map cites info note")
    check("verify_506_x10_o4_info.py" in gap, "gap map cites info verifier")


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
    print("[F] text checks")
    block_F()
    if FAILED:
        print("FAIL: %d/%d checks failed" % (len(FAILED), CHECKS))
        for m in FAILED[:20]:
            print("  - " + m)
        return 1
    print("OK: %d exact checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
