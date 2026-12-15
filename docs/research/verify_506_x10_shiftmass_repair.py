#!/usr/bin/env python3
"""Exact repair checker for docs/research/x10-shiftmass-506.md (Theorem S).

Packet: #506 milestone 2 repair (exactly eps = 1/20), gap-map leaf O4,
slice h = L (B = L), L >= 400.  This checker verifies the repaired proof
of Theorem S in the shift-mass note; it is standard library only, with
exact integer / Fraction arithmetic and rational series bounds for every
log comparison (no floating point in any decision, no randomness).

Blocks:
  [A] channel and vote constants (q16, p_loc by inclusion-exclusion,
      R_0, the margin at R = 1/4, entropy and ln-2 bounds);
  [B] the uniform E3 exponent: the least-partial-period table h_min(m)
      from exact chain-length subset sums, the thresholds L1(m) at which
      the capped (B = 3/16) Bernstein exponent suffices, and the exact
      exponent K_{m,L} for every integer L in the remaining finite
      ranges [400, L1(m));
  [C] the other concentration boundaries (E2, E4, E5, budget, N_q);
  [D] finite toy instances of the sharper second-moment bound, of the
      FKG-free vote chain, and of the hit-span identity (evidence for
      the displayed instances only; the general statements are proved
      in the note);
  [E] the witness S451 rechecked from the literal word (the definition
      of H_SM is unchanged by the repair);
  [F] note-text, repair-record and gap-map status checks.

Every log upper bound used below is a rigorous rational upper bound, so
an inequality checked against those bounds holds for the true logs.
"""

import itertools
import math
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb
from pathlib import Path

CHECKS = []


def check(cond, label):
    CHECKS.append(bool(cond))
    if not cond:
        raise SystemExit("FAILED: " + label)
    print("[ok] " + label)


def dec(x, digits=6):
    """Exact decimal truncation of a Fraction (no floating point)."""
    x = Fraction(x)
    sign = "-" if x < 0 else ""
    x = abs(x)
    whole = x.numerator // x.denominator
    rest = x - whole
    out = ""
    for _ in range(digits):
        rest *= 10
        d = rest.numerator // rest.denominator
        out += str(d)
        rest -= d
    return "%s%d.%s" % (sign, whole, out)


# ---------------------------------------------------------------- constants
Q = Fraction(19, 20)
P = Fraction(1, 60)
Q16 = Q ** 16
ALPH = "ACGT"
KDIST = [Q ** (16 - d) * P ** d for d in range(17)]


# ------------------------------------------------------- rigorous log bounds
def ln2_bounds(terms=60):
    """ln 2 = sum_{k>=1} 1/(k 2^k); remainder after N terms <= 2^-N/(N+1)."""
    s = sum(Fraction(1, k * 2 ** k) for k in range(1, terms + 1))
    return s, s + Fraction(1, (terms + 1) * 2 ** terms)


LN2_LO, LN2_HI = ln2_bounds()


def ln_int_bounds(x, terms=40):
    """Rigorous [lower, upper] bounds for ln x, x a positive integer."""
    assert x >= 1
    if x == 1:
        return Fraction(0), Fraction(0)
    k = x.bit_length() - 1
    m = Fraction(x, 2 ** k)
    z = (m - 1) / (m + 1)
    part = 2 * sum(z ** (2 * i + 1) / (2 * i + 1) for i in range(terms))
    rem = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return k * LN2_LO + part, k * LN2_HI + part + rem


def ln_frac_bounds(r, terms=40):
    r = Fraction(r)
    assert r > 0
    lo_n, hi_n = ln_int_bounds(r.numerator, terms)
    lo_d, hi_d = ln_int_bounds(r.denominator, terms)
    return lo_n - hi_d, hi_n - lo_d


def entropy_bounds(a, b):
    """[lower, upper] for D(a || b)."""
    a = Fraction(a)
    b = Fraction(b)
    l1, h1 = ln_frac_bounds(a / b)
    l2, h2 = ln_frac_bounds((1 - a) / (1 - b))
    return a * l1 + (1 - a) * l2, a * h1 + (1 - a) * h2


# ------------------------------------------------------------ word helpers
def windows(S, k):
    L = len(S)
    return [S[i:i + k] if i + k <= L else S[i:] + S[:i + k - L]
            for i in range(L)]


def k16(e, w):
    d = sum(1 for a, b in zip(e, w) if a != b)
    return KDIST[d]


def kk(e, w):
    d = sum(1 for a, b in zip(e, w) if a != b)
    return Q ** (len(w) - d) * P ** d


def primitive(S):
    L = len(S)
    return all(not (L % d == 0 and S == S[:d] * (L // d)) for d in range(1, L))


def kstar(S):
    for k in range(9, len(S) + 1):
        ws = windows(S, k)
        if len(set(ws)) == len(ws):
            return k
    return None


def anchor_data(S):
    cnt = Counter(S)
    sing = sorted(a for a, m in cnt.items() if m == 1)
    if not sing:
        return None
    c = sing[0]
    p = S.index(c)
    W = windows(S, 16)
    return c, p, [W[(p - j) % len(S)] for j in range(16)]


def mean_S(S, w, cnt=None):
    if cnt is None:
        cnt = Counter(windows(S, 16))
    return sum(m * k16(e, w) for e, m in cnt.items())


def Rval(S):
    ad = anchor_data(S)
    if ad is None:
        return None
    c, p, W = ad
    cnt = Counter(windows(S, 16))
    return sum(mean_S(S, w, cnt) - Q16 for w in W)


def least_partial_period(w):
    k = len(w)
    for h in range(1, k):
        if all(w[s] == w[s + h] for s in range(k - h)):
            return h
    return k


# --------------------------------------------------- Phi_16 by BEST theorem
def phi16_best(S):
    ws = windows(S, 16)
    out = defaultdict(list)
    inc = defaultdict(list)
    for idx, e in enumerate(ws):
        out[e[:-1]].append(idx)
        inc[e[1:]].append(idx)
    verts = sorted(set(out) | set(inc))
    assert all(len(out[v]) == len(inc[v]) for v in verts)
    branch = sorted(v for v in verts if len(out[v]) != 1 or len(inc[v]) != 1)
    succ = {}
    for v in verts:
        if len(out[v]) == 1 and len(inc[v]) == 1:
            succ[inc[v][0]] = out[v][0]
    condensed = Counter()
    for b in branch:
        for e0 in out[b]:
            cur = e0
            while ws[cur][1:] not in branch:
                cur = succ[cur]
            condensed[(b, ws[cur][1:])] += 1
    root = branch[0]
    others = [v for v in branch if v != root]
    idx = {v: i for i, v in enumerate(others)}
    k = len(others)
    M = [[Fraction(0) for _ in range(k)] for _ in range(k)]
    for v in others:
        M[idx[v]][idx[v]] += sum(m for (a, b), m in condensed.items() if a == v)
        for (a, b), m in condensed.items():
            if a == v and b != root:
                M[idx[v]][idx[b]] -= m
    det = Fraction(1)
    for i in range(k):
        piv = next((r for r in range(i, k) if M[r][i] != 0), None)
        if piv is None:
            det = Fraction(0)
            break
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            det = -det
        det *= M[i][i]
        for r in range(i + 1, k):
            f = M[r][i] / M[i][i]
            for cc in range(i, k):
                M[r][cc] -= f * M[i][cc]
    prod_out = math.prod(math.factorial(len(out[v]) - 1) for v in verts)
    mult = Counter(ws)
    prod_mult = math.prod(math.factorial(mval) for mval in mult.values())
    return det * prod_out / prod_mult, det, prod_out, prod_mult, len(verts), len(mult)


# ------------------------------------------------------------ A_dag weight
def adag_min(S):
    inv60 = [Fraction(1, 60) ** d for d in range(10)]
    w9 = windows(S, 9)
    occ = Counter(w9)
    uniq = [w for w, m in occ.items() if m == 1]
    if not uniq:
        return True, None, 0
    wmin = None
    for a in uniq:
        Wt = sum(inv60[sum(1 for x, y in zip(w, a) if x != y)]
                 for w in w9 if w != a)
        if wmin is None or Wt < wmin:
            wmin = Wt
    return wmin > Fraction(1, 20), wmin, len(uniq)


# --------------------------------------- competing c-word mean upper bound
def cword_mean_bound(S):
    c, p, W = anchor_data(S)
    Wset = set(W)
    cnt = Counter(windows(S, 16))
    score = defaultdict(Fraction)
    for e, mval in cnt.items():
        cands = []
        if c in e:
            cands.append(e)
            for o in range(16):
                if e[o] == c:
                    continue
                for ch in ALPH:
                    if ch == e[o]:
                        continue
                    x = list(e)
                    x[o] = ch
                    cands.append("".join(x))
        else:
            for o in range(16):
                x = list(e)
                x[o] = c
                cands.append("".join(x))
        for x in cands:
            d = sum(1 for a, b in zip(e, x) if a != b)
            score[x] += mval * KDIST[d]
    score = {k: v for k, v in score.items() if k not in Wset}
    best = max(score.items(), key=lambda kv: kv[1])
    tail = len(S) * Q ** 14 * P ** 2
    return best[0], best[1], tail, best[1] + tail


# ------------------------------------------------- literal DNA toy, k = 2
def truth_segment(S, x):
    L = len(S)
    return (S + S)[x:x + L]


def window_at(Y, t, k):
    L = len(Y)
    return Y[t:] + Y[:t + k - L] if t + k > L else Y[t:t + k]


def chan_prob(Y, Sx):
    pr = Fraction(1)
    for a, b in zip(Y, Sx):
        pr *= Q if a == b else P
    return pr


def toy_dna(S, k=2):
    L = len(S)
    cnt = Counter(S)
    c = sorted(a for a, mval in cnt.items() if mval == 1)[0]
    p = S.index(c)
    W = [windows(S, k)[(p - j) % L] for j in range(k)]
    assert len(set(W)) == k
    Pd = {d: Fraction(0) for d in range(L)}
    EG = {r: Fraction(0) for r in range(L)}
    EV = {r: Fraction(0) for r in range(L)}
    EC = Fraction(0)
    EM = {d: Fraction(0) for d in range(L)}
    ploc = Fraction(0)
    for x in range(L):
        Sx = truth_segment(S, x)
        for Yt in itertools.product(ALPH, repeat=L):
            Y = "".join(Yt)
            pr = chan_prob(Y, Sx) / L
            clean = any(all(Y[(p - j - x + s) % L] == W[j][s] for s in range(k))
                        for j in range(k))
            if clean:
                ploc += pr
            hits = []
            for t in range(L):
                win = window_at(Y, t, k)
                for j in range(k):
                    if win == W[j]:
                        hits.append((j, t))
            shifts = {(p - x - t - j) % L for j, t in hits}
            if hits and len(shifts) == 1:
                d = shifts.pop()
                Pd[d] += pr
                if d == 0:
                    EC += pr
                else:
                    EM[d] += pr
                i = (p - x - d) % L
                for r in range(L):
                    if Y[(i + r) % L] == S[(p + r) % L]:
                        EG[r] += pr
                    else:
                        EV[r] += pr
    R = sum(sum(kk(windows(S, k)[(p - j - d) % L], W[j]) for j in range(k))
            for d in range(1, L))
    return dict(L=L, p=p, c=c, W=W, Pd=Pd, EG=EG, EV=EV, EC=EC, EM=EM,
                ploc=ploc, R=R)


# ------------------------------------- corrected exhaustive hit-span toy
def span_toy(S):
    L = len(S)
    ab = sorted(set(S))
    assert L >= 17
    c, p, W = anchor_data(S)
    lookup = {w: j for j, w in enumerate(W)}
    assert len(lookup) == 16
    located = 0
    for letters in itertools.product(ab, repeat=L):
        Y = "".join(letters)
        hits = []
        for t in range(L):
            win = Y[t:] + Y[:t + 16 - L] if t + 16 > L else Y[t:t + 16]
            j = lookup.get(win)
            if j is not None:
                hits.append((j, t))
        if not hits:
            continue
        origins = {(t + j) % L for j, t in hits}
        if len(origins) != 1:
            continue
        located += 1
        i = origins.pop()
        J = [j for j, t in hits]
        lo, hi = min(J), max(J)
        for r in range(-hi, 15 - lo + 1):
            assert Y[(i + r) % L] == S[(p + r) % L], (S, Y, i, r)
    return located


# ------------------------- finite instances of the sharper second moment
def second_moment_toy(S, k):
    """Exact E[X^2] <= (2(k-h)+1) E[X] + (E X)^2 on binary toys.

    Binary channel: match with probability 19/20, mismatch 1/20.  The
    proof in the note uses only conditional independence given the
    start and the partial-period combinatorics, so it applies verbatim
    at window length k; this enumerates the displayed instances.
    """
    Lt = len(S)
    ab = sorted(set(S))
    qb = Fraction(19, 20)
    pb = Fraction(1, 20)
    words = ["".join(t) for t in itertools.product(ab, repeat=k)]
    mu = {w: Fraction(0) for w in words}
    ex2 = {w: Fraction(0) for w in words}
    xmax = {w: 0 for w in words}
    reads = ["".join(t) for t in itertools.product(ab, repeat=Lt)]
    for x in range(Lt):
        Sx = truth_segment(S, x)
        for Y in reads:
            pr = Fraction(1)
            for a, b in zip(Y, Sx):
                pr *= qb if a == b else pb
            pr /= Lt
            wins = [window_at(Y, t, k) for t in range(Lt)]
            for w in words:
                X = wins.count(w)
                if X:
                    mu[w] += pr * X
                    ex2[w] += pr * X * X
                    if X > xmax[w]:
                        xmax[w] = X
    for w in words:
        h = least_partial_period(w)
        bound = (2 * (k - h) + 1) * mu[w] + mu[w] * mu[w]
        assert ex2[w] <= bound, (S, w, h, ex2[w], bound, mu[w])
        assert xmax[w] * h <= Lt, (S, w, h, xmax[w])
    return len(words)


S451 = (
    "AAAAAAACAAAAAAAACGAAAAAAACAAACAAGAAAGAGAAAAGAAGAGAAAAAAGGAAAGAAG"
    "CAAAAAAGAAGCGAAAAAAACAAGAAGAAAGAGAAACAAAGAAGAAAGAGAAACAAGAAGAGAA"
    "GAGAAAGAAGAAACAAGAAAAAACAAAAAAAGAACAAAAAAAGAGAAGACAAAAGAAAGAAAAA"
    "GCAAGAAAACAAAGAGAAAAAACAAAAAAGCAAGAGAAGAAAAAAAGAAACAAAAAAAGAAGAG"
    "ACAAAAAGAGAGAGAAAAAGAAAAACAAGAATAAAAAGAGCAAAAAAAAAAAACAAAGAAAAAG"
    "AGCAAAAAAGAAGACAAAAGAAAAAAGCAACAAAAGAAGCAAAAGAGAAAACAACAAGAAAAAA"
    "AGGAAACAAAAAGAGCAAGAAAGAAAACAAAGGAAAGAAAGAAGGAAAAAAGAAGAAAAAAAAG"
    "CAA"
)


def S_U(L=2000):
    s = ["A"] * L
    s[0] = "T"
    s[100] = "C"
    s[300] = "G"
    return "".join(s)


# =====================================================================  [A]
print("== [A] constants ==")
check(Q16 == Fraction(288441413567621167681, 655360000000000000000),
      "[A] q16 = (19/20)^16 exact")
check(Q16 > Fraction(43, 100), "[A] q16 > 43/100")

PLOC_IE = Fraction(0)
for mask in range(1, 1 << 16):
    js = [j for j in range(16) if mask >> j & 1]
    span = max(js) - min(js)
    sign = 1 if len(js) % 2 == 1 else -1
    PLOC_IE += sign * Q ** (16 + span)
PLOC = Fraction(2019089894973348173767, 2621440000000000000000)
check(PLOC_IE == PLOC, "[A] p_loc by inclusion-exclusion = %s" % PLOC)
check(PLOC >= Fraction(3, 4), "[A] p_loc >= 3/4")
check(PLOC - Fraction(1, 4) >= Fraction(52, 100), "[A] p_loc - 1/4 >= 0.52")

R0 = 2 * PLOC - Fraction(11, 10)
check(R0 == Fraction(577297894973348173767, 1310720000000000000000),
      "[A] R_0 = 2 p_loc - 11/10 exact")
check(R0 > Fraction(1, 4), "[A] R_0 > 1/4")
MARGIN14 = R0 - Fraction(1, 4)
check(MARGIN14 == Fraction(249617894973348173767, 1310720000000000000000),
      "[A] margin at R = 1/4 exact = %s" % dec(MARGIN14))
check(MARGIN14 > Fraction(19, 100), "[A] margin at R = 1/4 > 19/100")
check(LN2_LO > Fraction(2, 3), "[A] ln 2 > 2/3 (rational series)")
check(LN2_HI < Fraction(7, 10), "[A] ln 2 < 7/10 (rational series)")

# =====================================================================  [B]
print("== [B] uniform E3 exponent (sharper second moment) ==")


def chain_lengths(h):
    return [len(list(range(r, 16, h))) for r in range(h)]


def subset_sums(lens):
    s = {0}
    for x in lens:
        s = s | {y + x for y in list(s)}
    return s


HMIN_TABLE = {1: 9, 2: 6, 3: 5, 4: 4, 5: 3, 6: 3, 7: 5, 8: 2,
              9: 5, 10: 3, 11: 3, 12: 4, 13: 5, 14: 6, 15: 9, 16: 1}
for mval in range(1, 17):
    hfound = 16
    for h in range(1, 16):
        if mval in subset_sums(chain_lengths(h)):
            hfound = h
            break
    check(hfound == HMIN_TABLE[mval],
          "[B] h_min(%d) = %d (chain subset sums)" % (mval, hfound))


def Bmean(mval, L):
    """Original note's B_m(L) (m >= 2): an upper bound on mean_S(w)."""
    if mval == 16:
        return 17 * Q * P ** 15 + (L - 16) * P ** 16
    return ((mval + 1) * Q ** (17 - mval) * P ** (mval - 1)
            + (L - mval) * Q ** (16 - mval) * P ** mval)


def K_of(mval, L):
    """K_{m,L}: exponent per unit of n/(32L), worst h = h_min(m)."""
    h = HMIN_TABLE[mval]
    C = 33 - 2 * h
    B = Fraction(3, 16) if mval == 1 else min(Bmean(mval, L), Fraction(3, 16))
    t = Fraction(1, 4) - B
    assert t > 0
    return 16 * L * t * t / (C * B + Fraction(L, h) * t / 3)


def Kcap(mval, L):
    h = HMIN_TABLE[mval]
    C = 33 - 2 * h
    return Fraction(L, 1) / (3 * C + Fraction(L, 3 * h))


L1_TABLE = {1: 400, 2: 489, 3: 601, 4: 768, 5: 1135, 6: 1085, 7: 555,
            8: 2730, 9: 487, 10: 730, 11: 627, 12: 412, 13: 400,
            14: 400, 15: 400, 16: 400}
L1_COMPUTED = {}
for mval in range(1, 17):
    h = HMIN_TABLE[mval]
    Nm = comb(16, mval) * 3 ** (16 - mval)
    need = 10 * LN2_HI + ln_int_bounds(Nm)[1]
    check(15 * h >= need,
          "[B] m=%d: limit 15h = %d >= 10 ln2 + ln N_m (upper bounds)"
          % (mval, 15 * h))
    L1 = 400
    while not (Kcap(mval, L1) >= LN2_HI and 5 * Kcap(mval, L1) >= need):
        L1 += 1
        assert L1 < 100000, ("threshold search overran", mval)
    L1_COMPUTED[mval] = L1
    check(L1 == L1_TABLE[mval],
          "[B] m=%d: L1(m) = %d (smallest >= 400 with the capped exponent "
          "sufficient)" % (mval, L1))
    # Kcap formula equals the capped kappa(3/16) expression.
    tcap = Fraction(1, 16)
    kappa_cap = (16 * L1 * tcap * tcap
                 / ((33 - 2 * h) * Fraction(3, 16) + Fraction(L1, h) * tcap / 3))
    check(kappa_cap == Kcap(mval, L1),
          "[B] m=%d: Kcap(L1) is the kappa(3/16) formula" % mval)

for mval in range(1, 17):
    Nm = comb(16, mval) * 3 ** (16 - mval)
    need = 10 * LN2_HI + ln_int_bounds(Nm)[1]
    worst = None
    for L in range(400, L1_COMPUTED[mval]):
        K = K_of(mval, L)
        assert K >= LN2_HI, (mval, L, "slope")
        assert 5 * K >= need, (mval, L, "u=3 exponent")
        margin = 5 * K - need
        if worst is None or margin < worst[0]:
            worst = (margin, L)
    if L1_COMPUTED[mval] > 400:
        check(True, "[B] m=%d: finite range L=400..%d all pass "
              "(worst u=3 margin %s at L=%d)"
              % (mval, L1_COMPUTED[mval] - 1, dec(worst[0]), worst[1]))
    else:
        check(True, "[B] m=%d: finite range empty (L1 = 400)" % mval)

# =====================================================================  [C]
print("== [C] other concentration boundaries ==")
dlo, dhi = entropy_bounds(Fraction(1, 4), Fraction(43, 100))
check(dlo >= Fraction(7, 100), "[C] D(1/4||43/100) >= 7/100 (lower %s)" % dec(dlo))
# E2: 7n/100 >= (u+7) ln 2 for n >= 12800 (u+2): coefficient check.
check(Fraction(7 * 12800, 100) * 5 >= Fraction(7, 10) * 10
      and Fraction(7 * 12800, 100) >= Fraction(7, 10),
      "[C] E2 boundary: 896(u+2) >= (7/10)(u+7) via u=3 value and slope")
dlo2, dhi2 = entropy_bounds(Fraction(1, 2), Fraction(13, 25))
check(dlo2 >= Fraction(1, 1250),
      "[C] D(1/2||13/25) >= 1/1250 (lower %s)" % dec(dlo2))
check(Fraction(256, 25) * 5 >= Fraction(7, 10) * 6
      and Fraction(256, 25) >= Fraction(7, 10),
      "[C] E4 boundary: (256/25)(u+2) >= (7/10)(u+3) via u=3 value and slope")
# E5: exponent (324/625)L(u+2) >= (u+4) ln2 + ln L; reduction to
# L=400, u=3 by the monotonicity stated in the note.
check(Fraction(324, 625) * 5 > Fraction(1, 400),
      "[C] E5: L-derivative coefficient at u=3 exceeds 1/400")
ln400_hi = ln_int_bounds(400)[1]
check(Fraction(324, 625) * 400 * 5 >= 7 * LN2_HI + ln400_hi,
      "[C] E5 boundary L=400, u=3: exponent >= 7 ln2 + ln 400 (upper bounds)")
check(Fraction(324, 625) * 400 >= LN2_HI,
      "[C] E5 u-slope at L=400 exceeds ln 2 (upper bound)")

budget_coeff = Fraction(1, 2) + Fraction(3, 8) + Fraction(1, 16)
check(budget_coeff == Fraction(15, 16) and budget_coeff <= 1,
      "[C] failure budget (1/2+3/8+1/16) 2^-u = (15/16) 2^-u <= 2^-u")
check(32 * 5 <= 44 * (3 + Fraction(2, 3)) and 32 <= 44,
      "[C] N_q: 32(u+2) <= 44(u+2/3) via u=3 value 160 <= 484/3 and slope")
check(44 * (3 + Fraction(2, 3)) == Fraction(484, 3),
      "[C] 44(3+2/3) = 484/3 exact")

# =====================================================================  [D]
print("== [D] finite toy instances ==")
for Ts in ["ACGT", "AACG"]:
    toy = toy_dna(Ts)
    L = toy["L"]
    rd = [sum(kk(windows(Ts, 2)[(toy["p"] - j - d) % L], toy["W"][j])
              for j in range(2)) for d in range(1, L)]
    check(all(toy["Pd"][d] <= rd[d - 1] for d in range(1, L)),
          "[D] toy %s: P[located at d] <= r_d" % Ts)
    check(toy["EC"] >= toy["ploc"] - toy["R"],
          "[D] toy %s: E[C] >= p_loc - R" % Ts)
    check(sum(toy["EM"].values()) <= 1 - toy["ploc"],
          "[D] toy %s: E[M] <= 1 - p_loc" % Ts)
    check(all(toy["EG"][r] >= toy["EC"] - Fraction(1, 20) for r in range(L)),
          "[D] toy %s: E[G_r] >= E[C] - 1/20 (FKG-free)" % Ts)
    check(all(toy["EG"][r] - toy["EV"][r]
              >= 2 * toy["ploc"] - 1 - toy["R"] - Fraction(1, 10)
              for r in range(L)),
          "[D] toy %s: unconditional vote margin chain" % Ts)

located = span_toy("A" * 16 + "C")
check(located > 0,
      "[D] corrected hit-span toy on A^16 C: %d located reads agree on span"
      % located)

for Ts in ["ACAAAAAC", "ACAACAAC"]:
    nw = second_moment_toy(Ts, 4)
    check(True, "[D] second-moment bound E[X^2] <= (2(4-h)+1)mu + mu^2 and "
          "X <= L/h on all %d words of toy %s (exact enumeration)" % (nw, Ts))

# =====================================================================  [E]
print("== [E] the witness S451 (definition unchanged) ==")
Lw = len(S451)
check(Lw == 451, "[E] L = 451")
check(set(S451) <= set(ALPH), "[E] DNA letters")
cntw = Counter(S451)
check(sorted(cntw.items()) == [("A", 334), ("C", 33), ("G", 83), ("T", 1)],
      "[E] counts A:334 C:33 G:83 T:1")
check(primitive(S451), "[E] primitive")
check(sorted(a for a, mval in cntw.items() if mval == 1) == ["T"],
      "[E] SING with unique singleton T")
cw, pw, Ww = anchor_data(S451)
check(cw == "T" and pw == 287, "[E] c* = T at p = 287")
check(kstar(S451) == 19, "[E] k* = 19")
for k in (16, 17, 18):
    ws = windows(S451, k)
    check(len(set(ws)) < len(ws), "[E] H^(%d) fails" % k)
ws19 = windows(S451, 19)
check(len(set(ws19)) == len(ws19), "[E] H^(19) holds")

w9w = windows(S451, 9)
prefw = Counter(w[:8] for w in w9w)
loopsw = Counter(w[:8] for w in w9w if w[:8] == w[1:])
check(sum(1 for v in prefw if prefw[v] - loopsw.get(v, 0) > 1) == 102,
      "[E] R1mult fails: 102 vertices with non-loop out-multiplicity > 1")

ok_dag, wmin, nuniq = adag_min(S451)
check(ok_dag, "[E] not in A_dag: every unique 9-mer has W > 1/20")
check(nuniq == 155, "[E] 155 unique 9-mers")
check(wmin == Fraction(51023908327, 933120000000),
      "[E] min exact W = 51023908327/933120000000 = %s" % dec(wmin))

phi, trees, prod_out, prod_mult, nverts, nedges = phi16_best(S451)
check(trees == 16, "[E] Matrix-Tree arborescence count t_w = 16")
check(prod_out == 1, "[E] prod_v (outdeg-1)! = 1")
check(prod_mult == 8, "[E] prod_e mult(e)! = 8")
check(phi == 2, "[E] Phi_16 = 16/8 = 2, so S451 not in E_16")
check(nverts == 444 and nedges == 448,
      "[E] de Bruijn graph: 444 vertices, 448 distinct 16-mers")

R451 = Rval(S451)
check(R451 == Fraction(191106613061356235145671, 7255941120000000000000000),
      "[E] R(S451) exact = %s" % dec(R451))
check(R451 <= Fraction(1, 4), "[E] R(S451) <= 1/4 (condition S2)")

bk, bv, btail, btotal = cword_mean_bound(S451)
check(bv == Fraction(15181127029874798299, 983040000000000000000),
      "[E] distance<=1 max = %s" % dec(bv))
check(btail == Lw * Q ** 14 * P ** 2, "[E] distance>=2 tail = L q^14 p^2")
check(btotal <= Fraction(3, 16),
      "[E] sup over competing c-words <= %s <= 3/16 (condition S3)" % dec(btotal))

rd451 = [sum(k16(windows(S451, 16)[(pw - j - d) % Lw], Ww[j]) for j in range(16))
         for d in range(1, Lw)]
check(sum(rd451) == R451, "[E] R(S451) = sum_{d != 0} r_d")
check(all(x >= 0 for x in rd451), "[E] every r_d(S451) >= 0")

# =====================================================================  [F]
print("== [F] note text, repair record and gap map ==")
ROOT = Path(__file__).resolve().parent
NOTE = ROOT / "x10-shiftmass-506.md"
text = " ".join(NOTE.read_text().split())
for needle in ["Theorem S", "H_SM", "R(S) <= 1/4", "N_q = 32 L (u+2)",
               "C_0 = 4.4 x 10^9", "S451", "Phi_16(S451) = 2",
               "33 - 2h", "h_min", "oracle", "unconditional",
               "O4 stays", "as a leaf"]:
    check(needle in text, "[F] note contains %r" % needle)
for mval in range(1, 17):
    check(str(L1_TABLE[mval]) in text,
          "[F] note table contains L1(%d) = %d" % (mval, L1_TABLE[mval]))
check("not a promise-certified" in text,
      "[F] note states ANCHOR-SM is not a promise-certified branch")
check("m = 1` case is **not established**" not in text
      and "concentration step of the proof is open" not in text,
      "[F] note no longer leaves the m=1 concentration open")
check("0.054671" not in text, "[F] note does not print the wrong A_dag decimal")

REC = ROOT / "x10-shiftmass-repair-506.md"
check(REC.is_file(), "[F] repair record exists")
rectext = " ".join(REC.read_text().split())
for needle in ["x10-shiftmass-audit-506.md", "second moment", "4.4",
               "S451", "O4"]:
    check(needle in rectext, "[F] repair record contains %r" % needle)

GAP = ROOT / "m2-gap-map-506.md"
gaptext = GAP.read_text()
check("x10-shiftmass-repair-506.md" in gaptext,
      "[F] gap map cites the repair record")
check("O4 stays **OPEN**" in gaptext, "[F] gap map keeps O4 OPEN")

print()
print("all checks passed (%d recorded checks)" % len(CHECKS))
