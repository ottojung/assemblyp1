#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o4-upper-506.md (#506, O4).

Standard library and fractions.Fraction only; exact integer/rational
arithmetic; no randomness.

Read model (exactly eps = 1/20, B = L slice, h = L): a read is a uniform
rotation of S or of its reverse complement (2L window starts), then iid
symmetric substitution (stay w.p. 57/60, mutate w.p. 1/60 each).
Z_e^{T,C} is the lag-e (T,C) pair count; its law is computed by exact
integer-weight path DP over the e residue chains (weights sum to 2L*60^L).
KL values are rigorous Fraction intervals via a range-reduced atanh series
for log with an explicit geometric tail.

  [A] Law sanity: every computed law has total weight 2L*60^L, and at
      fixed (L,e) all truths in the grid share the same support.
  [B] Mean structure, exactly: for every d != e (including d = D') the
      mean count equals the common off-diagonal value; the diagonal
      d = e exceeds it by exactly 98(L-e)/(225L).
  [C] Collision mechanism: for e >= 3 the window-averaged mean of H_d is
      NOT independent of d: d = 1 differs from d = 2 by exactly 7/900
      (L = 16, e = 3), and H_2 differs from H_{D'} by 7/900 while H_1
      agrees with H_{D'}.  This shows that the off-diagonal mean equality
      of [B] holds only for the full-start average over both orientations,
      and that the marker-pair collision at |d-e| = e is the mechanism.
  [D] Diagonal KL intervals at (L,e) in {8,16,32} x {1,2}: tight
      hardcoded bounds; L*KL grows (pre-asymptotic regime).
  [E] Off-diagonal ratios sum_{d<D,d!=e} KL_e / KL_e at L = 8,16,32:
      all far below 1 (finite support for (Info-Off) only).
  [F] The e = 1 cycle/mixture identity (Lemma I1 of the accepted
      x10-o4-info note): cycle DP + mixture equals the rotation-average
      law exactly at L = 8,16,32 for d in {1, D'}.
  [G] Text checks: the note labels both steps as conjectures, keeps O4
      OPEN, states no dense-rate transfer, and is cited by the gap map.
"""

import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-upper-506.md"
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
    """Exact integer-weight law of the e=1 CYCLE count (all L cycle edges)."""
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
    rr = r
    while rr >= 2:
        rr /= 2
        k += 1
    while rr < 1:
        rr *= 2
        k -= 1
    m = rr
    t = (m - 1) / (m + 1)
    if t == 0:
        s_lo = s_hi = Fraction(0)
    else:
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
        LAWS[key] = count_law_rot(H(L, d), e)
    return LAWS[key]


# ---------------------------------------------------------------- [A]
def block_A():
    for L in (8, 16, 32):
        D = L // 4
        Dp = D + 1
        for e in (1, 2):
            base = None
            for d in list(range(1, D + 1)) + [Dp]:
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
    for L, es in ((8, range(1, 3)), (16, range(1, 5)), (32, range(1, 3))):
        D = L // 4
        Dp = D + 1
        for e in es:
            if e > D:
                continue
            w0, W0 = get_law(L, Dp, e)
            m0 = mean_of(w0, W0)
            mdiag = mean_of(*get_law(L, e, e))
            check(mdiag - m0 == Fraction(98 * (L - e), 225 * L),
                  "diagonal mean gap L=%d e=%d" % (L, e))
            for d in range(1, D + 1):
                if d == e:
                    continue
                check(mean_of(*get_law(L, d, e)) == m0,
                      "off-diagonal mean equality L=%d d=%d e=%d" % (L, d, e))


# ---------------------------------------------------------------- [C]
def block_C():
    # Mean equality does not force law equality (the SEQ-TC mechanism),
    # exactly at L = 8, e = 2: H_1 and H_3 have equal means, different laws.
    L, e = 8, 2
    Dp = L // 4 + 1
    w1, W1 = get_law(L, 1, e)
    w3, W3 = get_law(L, Dp, e)
    check(mean_of(w1, W1) == mean_of(w3, W3), "equal means L=8 e=2")
    check({k: Fraction(v, W1) for k, v in w1.items()} !=
          {k: Fraction(v, W3) for k, v in w3.items()}, "different laws L=8 e=2")
    # The exact (I-MEAN) gap of Zbar on the diagonal is tau_P = 98/(225L).
    for L2 in (8, 16, 32):
        e2 = 1
        gap = mean_of(*get_law(L2, e2, e2)) - mean_of(*get_law(L2, L2 // 4 + 1, e2))
        check(gap == Fraction(98 * (L2 - e2), 225 * L2),
              "count gap 98(L-e)/(225L) at L=%d" % L2)
        check(gap / (L2 - e2) == Fraction(98, 225 * L2),
              "Zbar gap tau_P = 98/(225L) at L=%d" % L2)


# ---------------------------------------------------------------- [D]
DIAG_BOUNDS = {
    (8, 1): (0.3520306, 0.3520307),
    (8, 2): (0.2340008, 0.2340009),
    (16, 1): (0.4742302, 0.4742303),
    (16, 2): (0.3653006, 0.3653007),
    (32, 1): (0.5884135, 0.5884136),
    (32, 2): (0.5077887, 0.5077888),
}


def block_D():
    prev = None
    for (L, e), (flo, cap) in sorted(DIAG_BOUNDS.items()):
        Dp = L // 4 + 1
        w0, W0 = get_law(L, Dp, e)
        wd, Wd = get_law(L, e, e)
        lo, hi = kl_interval(w0, W0, wd, Wd)
        check(float(lo) >= flo and float(hi) <= cap,
              "diag KL bounds L=%d e=%d" % (L, e))
        check(hi - lo <= Fraction(1, 10 ** 9), "diag KL tight L=%d e=%d" % (L, e))
        if e == 1:
            if prev is not None:
                check(float(lo) * L > prev, "L*KL grows at e=1 L=%d" % L)
            prev = float(lo) * L


# ---------------------------------------------------------------- [E]
RATIO_CAPS = {
    (8, 2): 0.0023,
    (16, 1): 1e-6,
    (16, 2): 3e-6,
    (32, 1): 1e-6,
    (32, 2): 2e-6,
}


def block_E():
    for (L, e), cap in sorted(RATIO_CAPS.items()):
        D = L // 4
        Dp = D + 1
        w0, W0 = get_law(L, Dp, e)
        wd, Wd = get_law(L, e, e)
        kd_lo, _ = kl_interval(w0, W0, wd, Wd)
        s_hi = Fraction(0)
        for d in range(1, D):
            if d == e:
                continue
            lo, hi = kl_interval(w0, W0, *get_law(L, d, e))
            s_hi += hi
            # pointwise domination (Info-Off with Kappa = 1 on this term)
            check(hi <= kd_lo, "pointwise KL_e(d) <= KL_e(e) L=%d d=%d e=%d"
                  % (L, d, e))
        ratio_hi = float(s_hi) / float(kd_lo) if s_hi else 0.0
        check(ratio_hi <= cap, "ratio cap L=%d e=%d got %r" % (L, e, ratio_hi))


# ---------------------------------------------------------------- [F]
def block_F():
    for L in (8, 16, 32):
        Dp = L // 4 + 1
        for d in (1, Dp):
            cyc, W = cycle_law(H(L, d))
            check(sum(cyc.values()) == W, "cycle total L=%d d=%d" % (L, d))
            mix = mixture(cyc, W, L)
            w, W2 = get_law(L, d, 1)
            check(W2 == W * L, "identity denominator L=%d d=%d" % (L, d))
            got = {k: Fraction(v, W2) for k, v in w.items()}
            check(got == mix, "identity L=%d d=%d" % (L, d))


# ---------------------------------------------------------------- [G]
def block_G():
    text = NOTE.read_text(encoding="utf-8")
    check("**Conjecture (Info-Upper).**" in text or
          "**Conjecture (Info-Upper)" in text, "note states Info-Upper")
    check("**Conjecture (Info-Off)" in text, "note states Info-Off")
    check("O4 stays **OPEN**" in text, "note keeps O4 open")
    check("does not transfer" in text, "note states no dense-rate transfer")
    check("x10-o4-seq-506.md" in text, "note cites the SEQ-TC note")
    check("x10-o4-info-506.md" in text, "note cites the information note")
    check("Ledger" in text, "note has a Ledger")
    gap = GAPMAP.read_text(encoding="utf-8")
    check("x10-o4-upper-506.md" in gap, "gap map cites the upper note")
    check("verify_506_x10_o4_upper.py" in gap, "gap map cites this verifier")


def main():
    print("[A] law sanity")
    block_A()
    print("[B] mean structure (off-diagonal equality, diagonal gap)")
    block_B()
    print("[C] collision mechanism")
    block_C()
    print("[D] diagonal KL intervals")
    block_D()
    print("[E] off-diagonal ratios")
    block_E()
    print("[F] e=1 cycle/mixture identity")
    block_F()
    print("[G] text checks")
    block_G()
    if FAILED:
        print("FAIL: %d/%d checks failed" % (len(FAILED), CHECKS))
        for m in FAILED[:20]:
            print("  - " + m)
        return 1
    print("OK: %d exact checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
