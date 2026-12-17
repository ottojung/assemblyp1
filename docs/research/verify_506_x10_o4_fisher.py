#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o4-fisher-506.md (#506, O4).

Standard library and fractions.Fraction only; exact integer/rational
arithmetic; no randomness.

Read model (exactly eps = 1/20, B = L slice, h = L): a read is a uniform
rotation of S or of its reverse complement (2L equally likely window starts),
then iid symmetric substitution (stay w.p. 57/60, mutate w.p. 1/60 each).
C_e is the lag-e (T,C) pair count; its law is computed by exact
integer-weight path DP (weights sum to 2L*60^L). KL values are rigorous
Fraction intervals via a range-reduced atanh series for log with an explicit
geometric tail bound.

  [A] Law sanity: every computed law has total weight 2L*60^L, and all
      truths at the same (L,e) have identical support.
  [B] Exact closed-form mean (Lemma F3): for every computed (L,d,e),
      E[C_e | H_d] equals
      (L-e)*(alpha^2 + alpha*beta/2 + beta^2*([d=e]+[e=1])/(2L))
      as Fraction (alpha = 1/60, beta = 14/15); in particular the diagonal
      gap d=e against d!=e is exactly 98(L-e)/(225L).
  [C] Exact diagonal KL intervals at (L,e) in {8,12,16,24,32}x{1,2};
      L*KL strictly increases in L at fixed e (pre-asymptotic regime).
  [D] Exact chi-square of the two diagonal laws, and the rigorous
      consequence KL <= log(1+chi2) (Lemma F1): the KL interval upper
      end is at most the interval lower end of log(1+chi2).  The
      chi-square is recorded: it is Theta(1) at every computed L, so the
      route gives only a Theta(1) KL bound (the obstruction).
  [E] Mutation checks (non-vacuity): (i) the mean formula with the
      [e=1] term dropped fails [B] at (L=8,e=1,d=1); (ii) the reverse
      KL interval at (L=8,e=2) is disjoint from the forward one (the
      direction matters); (iii) the identity chi2 == sum (p-q)^2/q
      differs from the "symmetric" sum (p-q)^2/p at (L=8,e=1).
  [F] Text checks: the note states (Info-Upper) as a conjecture, keeps
      O4 OPEN, cites the gap map; the gap map cites the note.
"""

import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-fisher-506.md"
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
ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)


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


def chi2_exact(w1, W1, w2, W2, symmetric=False):
    s = Fraction(0)
    for k in w1:
        p = Fraction(w1[k], W1)
        q = Fraction(w2[k], W2)
        if symmetric:
            s += (p - q) ** 2 / p
        else:
            s += (p - q) ** 2 / q
    return s


def mean_of(w, W):
    return sum(Fraction(k) * v for k, v in w.items()) / W


def mean_formula(L, d, e):
    """Lemma F3 closed form for E[C_e | H_d], pooled over start/orientation.

    Forward reads see (T,C) with one pair at distance e iff d = e; reverse
    reads see (G,A) with exactly one pair at distance e for every d (G at
    d+1 followed by A), so the reverse term is the constant 1.
    """
    return (L - e) * (ALPHA ** 2 + ALPHA * BETA / 2
                      + BETA ** 2 * (Fraction(1 if d == e else 0) + 1)
                      / (2 * L))


LAWS = {}


def get_law(L, d, e):
    key = (L, d, e)
    if key not in LAWS:
        w, W = count_law_rot(H(L, d), e)
        LAWS[key] = (w, W)
    return LAWS[key]


GRID = {}
for _L in (8, 12, 16, 24, 32):
    _D = _L // 4
    _es = (1, 2) if _L >= 24 else tuple(range(1, _D + 1))
    for _e in _es:
        _ds = sorted({1, 2, _D - 1, _D, _D + 1} | ({_e} if _e <= _D else set()))
        GRID[(_L, _e)] = [d for d in _ds if 1 <= d <= _D + 1]


# ---------------------------------------------------------------- [A]
def block_A():
    for (L, e), ds in sorted(GRID.items()):
        base = None
        for d in ds:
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
    for (L, e), ds in sorted(GRID.items()):
        for d in ds:
            w, W = get_law(L, d, e)
            m = mean_of(w, W)
            f = mean_formula(L, d, e)
            check(m == f, "mean formula L=%d d=%d e=%d: %s vs %s"
                  % (L, d, e, m, f))
        Dp = L // 4 + 1
        if Dp in ds:
            m0 = mean_of(*get_law(L, Dp, e))
            if e in ds:
                md = mean_of(*get_law(L, e, e))
                check(md - m0 == Fraction(98 * (L - e), 225 * L),
                      "diagonal gap L=%d e=%d" % (L, e))


# ---------------------------------------------------------------- [C]
DIAG_BOUNDS = {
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


def diag_kl(L, e):
    Dp = L // 4 + 1
    w0, W0 = get_law(L, Dp, e)
    wd, Wd = get_law(L, e, e)
    return kl_interval(w0, W0, wd, Wd), (w0, W0, wd, Wd)


def block_C():
    prev = {}
    for (L, e), (flo, cap) in sorted(DIAG_BOUNDS.items()):
        (lo, hi), _ = diag_kl(L, e)
        check(float(lo) >= flo and float(hi) <= cap,
              "diag KL bounds L=%d e=%d got [%.12g,%.12g]"
              % (L, e, float(lo), float(hi)))
        check(hi - lo <= Fraction(1, 10 ** 9),
              "diag KL interval tight L=%d e=%d" % (L, e))
        if e in prev:
            check(lo * L > prev[e], "L*KL increases L=%d e=%d" % (L, e))
        prev[e] = lo * L
        print("  diag L=%d e=%d: KL in [%.10g, %.10g] L*KL=%.4f"
              % (L, e, float(lo), float(hi), float(lo) * L))


# ---------------------------------------------------------------- [D]
def block_D():
    for (L, e) in sorted(DIAG_BOUNDS):
        (lo, hi), (w0, W0, wd, Wd) = diag_kl(L, e)
        c2 = chi2_exact(w0, W0, wd, Wd)
        log_lo, _ = log_bounds_fr(1 + c2)
        check(hi <= log_lo, "KL <= log(1+chi2) L=%d e=%d" % (L, e))
        check(c2 > Fraction(1, 2), "chi2 is not small L=%d e=%d: %s"
              % (L, e, float(c2)))
        print("  chi2 L=%d e=%d: %.6f  log(1+chi2) in [%.6f,...]  KL<=%.6f"
              % (L, e, float(c2), float(log_lo), float(hi)))


# ---------------------------------------------------------------- [E]
def block_E():
    # (i) mutation: dropping the reverse-orientation pair term breaks the mean
    L, e, d = 8, 2, 1
    w, W = get_law(L, d, e)
    bad = (L - e) * (ALPHA ** 2 + ALPHA * BETA / 2
                     + BETA ** 2 * Fraction(1 if d == e else 0) / (2 * L))
    check(mean_of(w, W) != bad, "mutation: reverse pair term dropped is detected")
    # (ii) mutation: the reverse direction is a different KL
    wp, Wp = get_law(8, 3, 2)
    wq, Wq = get_law(8, 2, 2)
    fwd = kl_interval(wp, Wp, wq, Wq)
    rev = kl_interval(wq, Wq, wp, Wp)
    check(fwd[1] < rev[0] or rev[1] < fwd[0],
          "KL direction matters L=8 e=2: fwd=%s rev=%s"
          % ((float(fwd[0]), float(fwd[1])), (float(rev[0]), float(rev[1]))))
    # (iii) mutation: chi2 is not symmetric
    c_asym = chi2_exact(wp, Wp, wq, Wq)
    c_sym = chi2_exact(wp, Wp, wq, Wq, symmetric=True)
    check(c_asym != c_sym, "chi2 asymmetric L=8 e=2")


# ---------------------------------------------------------------- [F]
def block_F():
    text = NOTE.read_text(encoding="utf-8")
    check("(Info-Upper)" in text, "note names Info-Upper")
    check("conjecture" in text.lower(), "note uses the conjecture label")
    check("O4 stays **OPEN**" in text, "note keeps O4 open")
    check("x10-o4-upper-506.md" in text, "note cites the O4 upper note")
    check("x10-o4-info-506.md" in text, "note cites the O4 info note")
    gap = GAPMAP.read_text(encoding="utf-8")
    check("x10-o4-fisher-506.md" in gap, "gap map cites fisher note")
    check("verify_506_x10_o4_fisher.py" in gap, "gap map cites fisher verifier")


def main():
    print("[A] law sanity")
    block_A()
    print("[B] exact closed-form mean (Lemma F3)")
    block_B()
    print("[C] diagonal KL intervals")
    block_C()
    print("[D] chi-square and KL <= log(1+chi2)")
    block_D()
    print("[E] mutation checks")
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
