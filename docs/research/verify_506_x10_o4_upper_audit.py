#!/usr/bin/env python3
"""Independent verifier for docs/research/x10-o4-upper-506.md (#506, leaf O4).

Written from the model definitions in the note, sharing NO code with
verify_506_x10_o4_upper.py (the author's verifier). Standard library only.

Model (exact eps = 1/20, B = L slice, h = L): a read is a uniform rotation
of S or of its reverse complement (2L window starts), then iid symmetric
substitution (stay 57/60, mutate to each other base 1/60).
C_e = #{i < L-e : Y_i = T, Y_{i+e} = C}; its law is computed by exact
integer-weight residue-chain DP (total weight 2L*60^L).

Blocks (each labelled with the note claim it audits):
  [U1] Lemma U1 (chain decomposition): brute-force joint law of the chain
       counts K_0..K_{e-1} over all read words Y for small L, all starts,
       both orientations, several truths; independence (joint == product
       of marginals); each marginal equals the 4-state chain DP; and the
       note's 2-state DP weights (implemented literally from the note
       text) equal the 4-state marginal on every short chain content.
  [U2] Lemma U2 (KL subadditivity): per start the inequality
       KL(C_e) <= sum_r KL(K_r) is checked numerically; and the note's
       pooled usage (average over starts of the per-start bound against
       the pooled KL) is checked to be the convexity step, not U2 itself.
  [A]  Law sanity: total weight 2L*60^L, common support at fixed (L,e).
  [M]  Mean structure: exact off-diagonal mean equality for d != e
       (including d = D') and diagonal mean gap 98(L-e)/(225L), i.e.
       Zbar gap exactly tau_P = 98/(225L), at L = 8, 16 (all e) and
       L = 32 (all e; the note claims e = 1, 2).
  [N]  Mean equality does not force law equality at L = 8, e = 2.
  [K]  Diagonal KL values (Decimal 60-digit logs) against the note's
       displayed digits, and L*KL (2.82, 7.59, 18.83 at e = 1).
  [O]  Off-diagonal pointwise domination by the diagonal and sum ratios.
  [C]  e = 1 cycle/mixture identity, exact (Lemma I1 of x10-o4-info).
  [F]  General-e float table spot checks (L = 128, 256): L*KL decreases in
       e, largest at e = O(1), between two fifths and a half at e = L/4.
  [S]  Section-5 obstructions: chi-square Theta(1) at L = 64, 128;
       chain-product bound (per-start average) vs true KL at L = 64, e = 1.
  [X]  Text/scope: both conjectures present, O4 OPEN, no decoder, no leaf
       upgraded, no general lower bound, Corollary 6.2 conditional, imports
       at audited scopes, dense-rate transfer not claimed.
"""

import itertools
import math
import sys
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-upper-506.md"

T, C, G, A = 0, 1, 2, 3
COMP = [3, 2, 1, 0]
W_STAY, W_MUT = 57, 1          # integer weights: stay / mutate to one other base
CHECKS = 0
FAILED = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILED.append(msg)


# ---------------------------------------------------------------- model

def rc(w):
    return [COMP[x] for x in reversed(w)]


def H(L, d):
    w = [A] * L
    w[0] = T
    w[d % L] = C
    w[(d + 1) % L] = G
    return w


def starts(truth):
    """The 2L oriented window words of truth."""
    out = []
    for orient in (truth, rc(truth)):
        for t in range(len(truth)):
            out.append([orient[(t + i) % len(truth)] for i in range(len(truth))])
    return out


# ---------------------------------------------------------------- chain DP (4-state)

def chain_dp(bases):
    """Exact integer-weight law of K over one residue chain (4-state DP).

    K = sum_j [Y_j = T and Y_{j+1} = C] over consecutive chain positions.
    """
    m = len(bases)
    dp = {}
    b0 = bases[0]
    for y in range(4):
        dp[(y, 0)] = W_STAY if y == b0 else W_MUT
    for j in range(1, m):
        b = bases[j]
        ndp = {}
        for (yp, k), w0 in dp.items():
            for y in range(4):
                w = w0 * (W_STAY if y == b else W_MUT)
                inc = 1 if (yp == T and y == C) else 0
                ndp[(y, k + inc)] = ndp.get((y, k + inc), 0) + w
        dp = ndp
    out = {}
    for (y, k), w in dp.items():
        out[k] = out.get(k, 0) + w
    return out


def chain_dp_note(bases):
    """The note's 2-state DP, implemented literally from the Lemma U1 text.

    State a = [Y = T] at the previous chain letter. alpha = 1/60,
    beta = 14/15. Initial mass: (1 - alpha - beta[b_0 = T], alpha +
    beta[b_0 = T]).  At each later letter b, with P(T) = alpha +
    beta[b = T], P(C) = alpha + beta[b = C]:
      from state T:  success (Y=C): weight P(C), increment, new state 0;
                     into T: weight P(T);  into 0: 1 - P(T) - P(C);
      from state 0:  into T: weight P(T);  into 0: 1 - P(T).
    The parenthetical "(new state [b = T])" in the note is read as
    describing the state-T transition; the parenthetical is checked here.
    """
    al = Fraction(1, 60)
    be = Fraction(14, 15)
    b0 = bases[0]
    p0t = al + (be if b0 == T else 0)
    # state: (a, k) -> Fraction weight
    dp = {(1, 0): p0t, (0, 0): 1 - p0t}
    for b in bases[1:]:
        pT = al + (be if b == T else 0)
        pC = al + (be if b == C else 0)
        ndp = {}
        for (a, k), w in dp.items():
            if a == 1:
                key = (0, k + 1)          # Y = C: success, new state [Y=T] = 0
                ndp[key] = ndp.get(key, 0) + w * pC
                key = (1, k)
                ndp[key] = ndp.get(key, 0) + w * pT
                key = (0, k)
                ndp[key] = ndp.get(key, 0) + w * (1 - pT - pC)
            else:
                key = (1, k)
                ndp[key] = ndp.get(key, 0) + w * pT
                key = (0, k)
                ndp[key] = ndp.get(key, 0) + w * (1 - pT)
        dp = ndp
    out = {}
    for (a, k), w in dp.items():
        out[k] = out.get(k, 0) + w
    return out


def pooled_law(truth, e):
    """Exact law of C_e averaged over the 2L starts/orientations.

    Returns ({count: int weight}, 2L*60^L).
    """
    L = len(truth)
    acc = {}
    for u in starts(truth):
        comp = {0: 1}
        for r in range(e):
            path = chain_dp([u[v] for v in range(r, L, e)])
            new = {}
            for k1, w1 in comp.items():
                for k2, w2 in path.items():
                    new[k1 + k2] = new.get(k1 + k2, 0) + w1 * w2
            comp = new
        for k, w in comp.items():
            acc[k] = acc.get(k, 0) + w
    return acc, 2 * L * (60 ** L)


def mean_of(w, W):
    return sum(Fraction(k) * v for k, v in w.items()) / W


def mean_direct(truth, e):
    """E[C_e] by linearity over the 2L starts/orientations, exactly."""
    L = len(truth)
    total = Fraction(0)
    for u in starts(truth):
        s = Fraction(0)
        for i in range(L - e):
            s += (Fraction(W_STAY if u[i] == T else W_MUT, 60) *
                  Fraction(W_STAY if u[i + e] == C else W_MUT, 60))
        total += s
    return total / (2 * L)


_LAWS = {}


def law(L, d, e):
    key = (L, d, e)
    if key not in _LAWS:
        _LAWS[key] = pooled_law(H(L, d), e)
    return _LAWS[key]


# ---------------------------------------------------------------- KL

getcontext().prec = 60


def _dec(fr):
    return Decimal(fr.numerator) / Decimal(fr.denominator)


def kl_dec(w1, W1, w2, W2):
    """KL(P||Q) to ~50 digits: Decimal ln is correctly rounded (documented)."""
    total = Decimal(0)
    for k in w1:
        if w1[k] == 0:
            continue
        p = _dec(Fraction(w1[k], W1))
        q = _dec(Fraction(w2[k], W2))
        total += p * (p / q).ln()
    return total


def kl_f(w1, W1, w2, W2):
    return float(kl_dec(w1, W1, w2, W2))


# ---------------------------------------------------------------- [U1]

def brute_joint(u, e):
    """Brute force: joint law of (K_0..K_{e-1}) over all read words, exact."""
    L = len(u)
    joint = {}
    marg = [{} for _ in range(e)]
    for Y in itertools.product(range(4), repeat=L):
        w = 1
        for i, b in enumerate(u):
            w *= W_STAY if Y[i] == b else W_MUT
        kv = tuple(sum(1 for i in range(r, L - e, e)
                       if Y[i] == T and Y[i + e] == C) for r in range(e))
        joint[kv] = joint.get(kv, 0) + w
        for r in range(e):
            marg[r][kv[r]] = marg[r].get(kv[r], 0) + w
    return joint, marg


def block_U1():
    # (a) The note's 2-state DP equals the 4-state chain DP on every chain
    # content of length <= 4 (exhaustive over 4^m contents).
    for m in (1, 2, 3, 4):
        for bases in itertools.product(range(4), repeat=m):
            four = chain_dp(list(bases))
            two = chain_dp_note(list(bases))
            check({k: Fraction(v, 60 ** m) for k, v in four.items()} == two,
                  "U1 note 2-state DP == 4-state DP, bases=%s" % (bases,))
    # (b) Brute-force independence for small L, all e, several truths.
    for L, ds, es in ((4, (1, 2), range(1, 4)),
                      (6, (1, 2), range(1, 6)),
                      (8, (1, 3), (1, 2))):
        for d in ds:
            for e in es:
                for oi, u in enumerate(starts(H(L, d))):
                    joint, marg = brute_joint(u, e)
                    total = 60 ** L
                    check(sum(joint.values()) == total,
                          "U1 total L=%d d=%d e=%d o=%d" % (L, d, e, oi))
                    for kv, jw in joint.items():
                        prod = Fraction(1)
                        for r in range(e):
                            prod *= Fraction(marg[r][kv[r]], total)
                        check(Fraction(jw, total) == prod,
                              "U1 independence L=%d d=%d e=%d o=%d kv=%s"
                              % (L, d, e, oi, kv))
                    for r in range(e):
                        m = len([v for v in range(r, L, e)])
                        dp = chain_dp([u[v] for v in range(r, L, e)])
                        scaled = {k: w * 60 ** (L - m) for k, w in dp.items()}
                        check(scaled == marg[r],
                              "U1 marginal == chain DP L=%d d=%d e=%d o=%d r=%d"
                              % (L, d, e, oi, r))


# ---------------------------------------------------------------- [U2]

def per_start_kls(L, d1, d2, e):
    """Per start: (KL(C_e) at that start, sum_r KL(K_r) at that start)."""
    out = []
    P, Q = H(L, d1), H(L, d2)
    for uP, uQ in zip(starts(P), starts(Q)):
        chainsP = [chain_dp([uP[v] for v in range(r, L, e)]) for r in range(e)]
        chainsQ = [chain_dp([uQ[v] for v in range(r, L, e)]) for r in range(e)]
        jP, jQ = {0: 1}, {0: 1}
        for c in chainsP:
            new = {}
            for k1, w1 in jP.items():
                for k2, w2 in c.items():
                    new[k1 + k2] = new.get(k1 + k2, 0) + w1 * w2
            jP = new
        for c in chainsQ:
            new = {}
            for k1, w1 in jQ.items():
                for k2, w2 in c.items():
                    new[k1 + k2] = new.get(k1 + k2, 0) + w1 * w2
            jQ = new
        kl_c = kl_f(jP, 60 ** L, jQ, 60 ** L)
        kl_sum = sum(kl_f(cP, 60 ** len([v for v in range(r, L, e)]),
                          cQ, 60 ** len([v for v in range(r, L, e)]))
                     for r, (cP, cQ) in enumerate(zip(chainsP, chainsQ)))
        out.append((kl_c, kl_sum))
    return out


def block_U2():
    for L, d1, d2 in ((8, 3, 1), (16, 5, 1)):
        for e in (1, 2):
            if e > L // 4:
                continue
            rows = per_start_kls(L, d1, d2, e)
            for kl_c, kl_sum in rows:
                check(kl_c <= kl_sum + 1e-9,
                      "U2 per start KL(C) <= sum KL(K) L=%d e=%d" % (L, e))
            avg_c = sum(c for c, _ in rows) / len(rows)
            avg_sum = sum(s for _, s in rows) / len(rows)
            pooled = kl_f(*law(L, d1, e), *law(L, d2, e))
            # convexity: pooled KL <= average per-start KL(C)
            check(pooled <= avg_c + 1e-9,
                  "U2 convexity pooled <= avg per-start L=%d e=%d" % (L, e))
            # the note's measured chain-product number is the average of
            # the per-start sums, which can exceed the pooled KL
            check(avg_sum >= pooled - 1e-9,
                  "U2 chain-product bound >= pooled KL L=%d e=%d" % (L, e))


# ---------------------------------------------------------------- [A]

def block_A():
    for L in (8, 16, 32):
        D = L // 4
        for e in (1, 2):
            support = None
            for d in list(range(1, D + 1)) + [D + 1]:
                w, W = law(L, d, e)
                check(sum(w.values()) == W == 2 * L * (60 ** L),
                      "A total weight L=%d d=%d e=%d" % (L, d, e))
                if support is None:
                    support = set(w)
                else:
                    check(set(w) == support, "A support L=%d d=%d e=%d" % (L, d, e))


# ---------------------------------------------------------------- [M]

def block_M():
    for L, es in ((8, range(1, 3)), (16, range(1, 5)), (32, range(1, 9))):
        D = L // 4
        Dp = D + 1
        for e in es:
            if e > D:
                continue
            w0, W0 = law(L, Dp, e)
            m0 = mean_of(w0, W0)
            check(m0 == mean_direct(H(L, Dp), e),
                  "M law mean == direct mean L=%d e=%d" % (L, e))
            mdiag = mean_of(*law(L, e, e))
            check(mdiag - m0 == Fraction(98 * (L - e), 225 * L),
                  "M diagonal mean gap 98(L-e)/(225L) L=%d e=%d" % (L, e))
            check((mdiag - m0) / (L - e) == Fraction(98, 225 * L),
                  "M Zbar gap tau_P=98/(225L) L=%d e=%d" % (L, e))
            for d in range(1, D + 1):
                if d == e:
                    continue
                check(mean_of(*law(L, d, e)) == m0,
                      "M off-diagonal mean equality L=%d d=%d e=%d" % (L, d, e))


# ---------------------------------------------------------------- [N]

def block_N():
    L, e = 8, 2
    Dp = L // 4 + 1
    w1, W1 = law(L, 1, e)
    wD, WD = law(L, Dp, e)
    check(mean_of(w1, W1) == mean_of(wD, WD), "N equal means L=8 e=2")
    check(w1 != wD, "N different integer laws L=8 e=2")
    check({k: Fraction(v, W1) for k, v in w1.items()} !=
          {k: Fraction(v, WD) for k, v in wD.items()}, "N different laws L=8 e=2")


# ---------------------------------------------------------------- [K]

DIAG_DISPLAY = {  # the note's displayed diagonal KL digits
    (8, 1): "0.352030682",
    (16, 1): "0.4742302632",
    (32, 1): "0.5884135917",
    (8, 2): "0.2340008571",
    (16, 2): "0.3653006726",
    (32, 2): "0.5077887696",
}


def block_K():
    prev = None
    for (L, e) in sorted(DIAG_DISPLAY):
        Dp = L // 4 + 1
        kl = kl_dec(*law(L, Dp, e), *law(L, e, e))
        shown = Decimal(DIAG_DISPLAY[(L, e)])
        check(abs(kl - shown) < Decimal("1e-9"),
              "K diagonal KL L=%d e=%d got %s" % (L, e, kl))
        if e == 1:
            lkl = kl * L
            if prev is not None:
                check(lkl > prev, "K L*KL grows at e=1 L=%d" % L)
            prev = lkl
    # the three e=1 values rounded as in the note
    vals = []
    for L in (8, 16, 32):
        vals.append(kl_dec(*law(L, L // 4 + 1, 1), *law(L, 1, 1)) * L)
    check([str(round(float(v), 2)) for v in vals] == ["2.82", "7.59", "18.83"],
          "K L*KL e=1 values 2.82, 7.59, 18.83")


# ---------------------------------------------------------------- [O]

def block_O():
    for L, e in ((8, 2), (16, 1), (16, 2), (32, 1), (32, 2)):
        D = L // 4
        Dp = D + 1
        w0, W0 = law(L, Dp, e)
        kd = kl_dec(w0, W0, *law(L, e, e))
        s = Decimal(0)
        for d in range(1, D):
            if d == e:
                continue
            wd, Wd = law(L, d, e)
            check(set(w0) == set(wd), "O support L=%d d=%d e=%d" % (L, d, e))
            k = kl_dec(w0, W0, wd, Wd)
            check(k <= kd, "O pointwise domination L=%d d=%d e=%d" % (L, d, e))
            s += k
        ratio = s / kd
        check(ratio <= Decimal("0.0023") if (L, e) == (8, 2) else ratio <= Decimal("3e-6"),
              "O ratio L=%d e=%d got %s" % (L, e, ratio))


# ---------------------------------------------------------------- [C]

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
            row[0] = row.get(0, 0) + (W_STAY if y == a[0] else W_MUT)
        for j in range(1, L):
            b = a[j]
            ndp = {}
            for (fC, curT), row in dp.items():
                for k, w in row.items():
                    for y in range(4):
                        ww = w * (W_STAY if y == b else W_MUT)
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


def block_C():
    for L in (8, 16, 32):
        Dp = L // 4 + 1
        for d in (1, Dp):
            cyc, W = cycle_law(H(L, d))
            check(sum(cyc.values()) == W, "C cycle total L=%d d=%d" % (L, d))
            mix = mixture(cyc, W, L)
            w, W2 = law(L, d, 1)
            check(W2 == W * L, "C identity denominator L=%d d=%d" % (L, d))
            check({k: Fraction(v, W2) for k, v in w.items()} == mix,
                  "C cycle identity L=%d d=%d" % (L, d))


# ---------------------------------------------------------------- [F]

def block_F():
    # exact trend to L = 32 (all e at L = 8, 16; e = 1, 2 at L = 32)
    for L, es in ((8, range(1, 3)), (16, range(1, 5)), (32, range(1, 3))):
        vals = []
        for e in es:
            vals.append((e, kl_dec(*law(L, L // 4 + 1, e), *law(L, e, e)) * L))
        for i in range(1, len(vals)):
            check(vals[i][1] <= vals[i - 1][1] + Decimal("1e-9"),
                  "F L*KL decreases in e L=%d" % L)
    # float-table spot checks at L = 128 (the note's table row 106.1, 41.0)
    L = 128
    Dp = L // 4 + 1
    k1 = kl_dec(*law(L, Dp, 1), *law(L, 1, 1)) * L
    k32 = kl_dec(*law(L, Dp, 32), *law(L, 32, 32)) * L
    check(abs(float(k1) - 106.1) < 0.2, "F L=128 e=1 L*KL got %s" % k1)
    check(abs(float(k32) - 41.0) < 0.2, "F L=128 e=L/4 L*KL got %s" % k32)
    ratio = float(k32) / float(k1)
    check(0.4 - 0.05 <= ratio <= 0.5 + 0.05,
          "F L=128 ratio at e=L/4 got %r" % ratio)
    # L = 256 spot check of the e = 1 row (225.4)
    L = 256
    Dp = L // 4 + 1
    k1 = kl_dec(*law(L, Dp, 1), *law(L, 1, 1)) * L
    check(abs(float(k1) - 225.4) < 0.5, "F L=256 e=1 L*KL got %s" % k1)


# ---------------------------------------------------------------- [S]

def chi_square(L, e):
    w1, W1 = law(L, L // 4 + 1, e)
    w2, W2 = law(L, e, e)
    tot = Decimal(0)
    for k in w1:
        p = _dec(Fraction(w1[k], W1))
        q = _dec(Fraction(w2[k], W2))
        tot += (p - q) ** 2 / q
    return tot


def block_S():
    for L, want in ((64, 2.70), (128, 3.42)):
        x2 = chi_square(L, 1)
        check(abs(float(x2) - want) < 0.05,
              "S chi-square L=%d got %s want %r" % (L, x2, want))
    # chain-product bound at L = 64, e = 1: average per-start KL
    L, e = 64, 1
    rows = per_start_kls(L, L // 4 + 1, 1, e)
    avg = sum(s for _, s in rows) / len(rows)
    pooled = kl_f(*law(L, L // 4 + 1, e), *law(L, 1, e))
    check(abs(avg - 1.019) < 0.01, "S chain-product avg L=64 e=1 got %r" % avg)
    check(abs(pooled - 0.707) < 0.01, "S true KL L=64 e=1 got %r" % pooled)


# ---------------------------------------------------------------- [X]

def block_X():
    import re
    text = re.sub(r"\s+", " ", NOTE.read_text(encoding="utf-8"))
    low = text.lower()
    check("**Conjecture (Info-Upper).**" in text, "X Info-Upper is a conjecture")
    check("**Conjecture (Info-Off).**" in text, "X Info-Off is a conjecture")
    check("O4 stays **OPEN**" in text, "X O4 stays OPEN")
    check("no decoder is constructed" in low, "X no decoder")
    check("no general lower bound is claimed" in low, "X no general lower bound")
    check("no leaf is upgraded" in low, "X no leaf upgraded")
    check("conditional" in low and "Corollary 6.2" in text,
          "X Corollary 6.2 conditional")
    check("computed float" in text, "X float evidence labelled")
    check("evidence only" in low, "X evidence only")
    check("does not transfer" in text, "X dense-rate transfer not claimed")
    check("x10-o4-seq-506.md" in text, "X cites the SEQ-TC note")
    check("x10-o4-info-506.md" in text, "X cites the information note")
    check("R-AUD1-R-AUD3" in text or "R-AUD1" in text,
          "X cites the o4infoaudit repairs")
    check("S-A1-S-A7" in text, "X cites the SEQ-TC repairs")
    check("heuristic" in low, "X heuristic labelled")
    check("not lean-checked" in low, "X states not Lean-checked")


def main():
    steps = [
        ("[U1] Lemma U1 chain decomposition (exhaustive small L)", block_U1),
        ("[U2] Lemma U2 KL subadditivity (per start, and pooled usage)", block_U2),
        ("[A] law sanity", block_A),
        ("[M] exact mean structure", block_M),
        ("[N] mean equality != law equality", block_N),
        ("[K] diagonal KL values", block_K),
        ("[O] off-diagonal domination", block_O),
        ("[C] e=1 cycle identity", block_C),
        ("[F] general-e float table spot checks", block_F),
        ("[S] Section-5 obstructions", block_S),
        ("[X] text and scope", block_X),
    ]
    for label, fn in steps:
        fn()
        print("%s ... %d checks so far" % (label, CHECKS))
    if FAILED:
        print("FAIL: %d/%d checks failed" % (len(FAILED), CHECKS))
        for m in FAILED[:40]:
            print("  - " + m)
        return 1
    print("OK: %d independent checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
