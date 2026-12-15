#!/usr/bin/env python3
"""Independent exact audit checker for docs/research/x10-shiftmass-506.md.

Packet: independent audit of #506 milestone 2 (exactly eps = 1/20),
gap-map leaf O4, slice h = L (B = L), L >= 400.

This checker is written from the definitions, not from the author's
verifier.  It re-derives, with exact integers / Fractions only (no floating
point in any decision, no randomness, no external files except the two notes
it reads for text checks):

  [A] channel and vote constants: q16, p_loc by the exact inclusion-exclusion
      over the 16 anchor windows, R_0, the margin at R = 1/4, rational
      ln 2 bounds;
  [B] the shift-mass identity R = sum_{d != 0} r_d (exact, on several words
      including S451 and S_U), the located-mass bound P[located at d] <= r_d
      and the vote chain on a small literal DNA toy (all reads enumerated),
      and the corrected exhaustive hit-span toy on S = A^16 C;
  [C] the vote-margin constants;
  [D] Theorem S's boundary arithmetic, the author's checks at L = 400, u = 3,
      and the audit's counter-checks: the displayed Bernstein exponent is not
      implied by the stated variance bound (m = 1 fails at L = 400, u = 3),
      and even the displayed formula falls below its target at L = 1517;
  [E] the S451 witness: length, counts, primitivity, SING, c*, p, k*, the
      H^(16..19) pattern, R1mult, A_dag exclusion, Phi_16 by BEST plus a
      condensed Matrix-Tree determinant, exact R, the shift identity, and the
      competing c-word mean bound;
  [F] note-text and gap-map status checks.

Every log comparison uses rational atanh series bounds with explicit
remainders; a comparison never trusts a decimal printed in a note.
"""

import itertools
import math
from collections import Counter, defaultdict
from fractions import Fraction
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


# ------------------------------------------------------- rigorous log bounds
def ln2_bounds(terms=60):
    """ln 2 = sum_{k>=1} 1/(k 2^k); remainder after N terms <= 2^-N/(N+1)."""
    s = sum(Fraction(1, k * 2 ** k) for k in range(1, terms + 1))
    return s, s + Fraction(1, (terms + 1) * 2 ** terms)


LN2_LO, LN2_HI = ln2_bounds()


def ln_int_bounds(x, terms=40):
    """Rigorous [lower, upper] bounds for ln x, x a positive integer.

    ln x = k ln 2 + 2 atanh z, z = (m-1)/(m+1), m = x/2^k in [1,2);
    the atanh remainder after I terms is at most
    2 z^(2I+1) / ((2I+1)(1-z^2)).
    """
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
    """[lower, upper] for D(a || b) = a ln(a/b) + (1-a) ln((1-a)/(1-b))."""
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
    return Q ** (16 - d) * P ** d


def kk(e, w):
    """The same channel kernel for short toy words."""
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


# --------------------------------------------------- Phi_16 by BEST theorem
def phi16_best(S):
    """Phi_16 = t_w prod_v (outdeg-1)! / prod_e mult(e)! via Matrix-Tree.

    The arborescence count is computed on the condensed graph of branch
    vertices (all other vertices have in = out = 1), by an exact determinant.
    """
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
    prod_mult = math.prod(math.factorial(m) for m in mult.values())
    return det * prod_out / prod_mult, det, prod_out, prod_mult, len(verts), len(mult)


# ------------------------------------------------------------ A_dag weight
def adag_min(S):
    w9 = windows(S, 9)
    occ = Counter(w9)
    uniq = [w for w, m in occ.items() if m == 1]
    if not uniq:
        return True, None, 0
    wmin = None
    for a in uniq:
        Wt = sum(Fraction(1, 60) ** sum(1 for x, y in zip(w, a) if x != y)
                 for w in w9 if w != a)
        if wmin is None or Wt < wmin:
            wmin = Wt
    return wmin > Fraction(1, 20), wmin, len(uniq)


# --------------------------------------- competing c-word mean upper bound
def cword_mean_bound(S):
    """Rigorous upper bound on sup mean_S(w), w a c-word not one of the W_j.

    Exact contributions of windows at Hamming distance 0 or 1 from w; a
    window at distance d >= 2 contributes at most q^14 p^2.
    """
    c, p, W = anchor_data(S)
    Wset = set(W)
    cnt = Counter(windows(S, 16))
    score = defaultdict(Fraction)
    for e, m in cnt.items():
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
            score[x] += m * Q ** (16 - d) * P ** d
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
    """Exact located / vote statistics for one read of a small DNA truth."""
    L = len(S)
    cnt = Counter(S)
    c = sorted(a for a, m in cnt.items() if m == 1)[0]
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
    """Every read over the read alphabet; every located read agrees on span.

    The author's verifier builds a wrapping window as Y[t:] + Y[:t] (length L,
    not 16); this version uses Y[:t+16-L].
    """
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

# p_loc by exact inclusion-exclusion over the 16 anchor windows (L >= 31):
# P(union of clean windows) = sum_{nonempty J} (-1)^{|J|+1} q^(16+span J).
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
check(1 - PLOC <= Fraction(1, 4), "[A] 1 - p_loc <= 1/4")
check(LN2_LO > Fraction(2, 3), "[A] ln 2 > 2/3 (rational series)")
check(LN2_HI < Fraction(7, 10), "[A] ln 2 < 7/10 (rational series)")

# =====================================================================  [B]
print("== [B] shift-mass identity and located mass ==")
for name, S in [("S451", S451), ("S_U(L=2000)", S_U()),
               ("A^16 C", "A" * 16 + "C")]:
    ad = anchor_data(S)
    c, p, W = ad
    L = len(S)
    rd = [sum(k16(windows(S, 16)[(p - j - d) % L], W[j]) for j in range(16))
          for d in range(1, L)]
    cnt = Counter(windows(S, 16))
    R = sum(mean_S(S, w, cnt) - Q16 for w in W)
    check(sum(rd) == R, "[B] %s: R = sum_{d != 0} r_d" % name)
    check(sum(rd) == sum(mean_S(S, w, cnt) for w in W) - 16 * Q16,
          "[B] %s: R = sum_j mean(W_j) - 16 q16" % name)
    check(all(x >= 0 for x in rd), "[B] %s: every r_d >= 0" % name)

# R(S_U) as displayed by the note (imported exact finite value).
rsu = Rval(S_U())
check(rsu == Fraction(29675907316662099138061, 122880000000000000000),
      "[B] R(S_U) exact = %s" % dec(rsu))
check(dec(rsu).startswith("241.503"), "[B] R(S_U) = 241.503...")

# Literal DNA toy: all reads of a length-4 truth, k = 2.
for Ts in ["ACGT", "AACG", "ACGTAC"]:
    toy = toy_dna(Ts)
    L = toy["L"]
    rd = [sum(kk(windows(Ts, 2)[(toy["p"] - j - d) % L], toy["W"][j])
              for j in range(2)) for d in range(1, L)]
    check(all(toy["Pd"][d] <= rd[d - 1] for d in range(1, L)),
          "[B] toy %s: P[located at d] <= r_d for d != 0" % Ts)
    check(sum(rd) == toy["R"],
          "[B] toy %s: R = sum_{d != 0} r_d" % Ts)
    check(toy["EC"] >= toy["ploc"] - toy["R"],
          "[B] toy %s: E[C] >= p_loc - R" % Ts)
    check(sum(toy["EM"].values()) <= 1 - toy["ploc"],
          "[B] toy %s: E[M] <= 1 - p_loc" % Ts)
    check(all(toy["EV"][r] <= sum(toy["EM"].values()) + Fraction(1, 20)
              for r in range(L)),
          "[B] toy %s: E[V_r] <= E[M] + n/20" % Ts)
    check(all(toy["EG"][r] >= toy["EC"] - Fraction(1, 20)
              for r in range(L)),
          "[B] toy %s: E[G_r] >= E[C] - n/20 (FKG-free)" % Ts)
    check(all(toy["EG"][r] - toy["EV"][r]
              >= 2 * toy["ploc"] - 1 - toy["R"] - Fraction(1, 10)
              for r in range(L)),
          "[B] toy %s: E[G_r]-E[V_r] >= 2 p_loc - 1 - R - 1/10" % Ts)

located = span_toy("A" * 16 + "C")
check(located > 0,
      "[B] corrected hit-span toy on A^16 C over {A,C}: %d located reads, all agree on the span" % located)

# =====================================================================  [C]
print("== [C] vote-margin constants ==")
dlo, dhi = entropy_bounds(Fraction(1, 2), PLOC)
check(dlo >= Fraction(1, 7),
      "[C] D(1/2||p_loc) >= 1/7 (lower bound %s)" % dec(dlo))
check(MARGIN14 > 0, "[C] R_0 - 1/4 > 0, so the margin is positive on R <= 1/4")

# =====================================================================  [D]
print("== [D] Theorem S boundary arithmetic and audit counter-checks ==")
L0, u0 = 400, 3
n0 = 32 * L0 * (u0 + 2)
check(n0 == 64000, "[D] n = 32 L (u+2) at L = 400, u = 3")

check(Fraction(7 * n0, 100) >= (u0 + 7) * Fraction(7, 10),
      "[D] E2: 7n/100 >= (u+7) ln 2")
dlo, dhi = entropy_bounds(Fraction(1, 4), Fraction(43, 100))
check(dlo >= Fraction(7, 100),
      "[D] D(1/4||43/100) >= 7/100 (lower bound %s)" % dec(dlo))

check(Fraction(n0, 7) >= (u0 + 3) * Fraction(7, 10),
      "[D] located tail: n/7 >= (u+3) ln 2")

ln400_lo, ln400_hi = ln_int_bounds(400)
exp_mt = Fraction(n0) * (Fraction(19, 100) - Fraction(1, 100)) ** 2 / 2
check(exp_mt >= (u0 + 4) * LN2_HI + ln400_hi,
      "[D] margin test: n (19/100-1/100)^2/2 >= (u+4) ln 2 + ln L")

exp_maj = Fraction(n0) * MARGIN14 ** 2 / 2
check(exp_maj >= (u0 + 4) * LN2_HI + ln400_hi,
      "[D] majority: n margin^2/2 >= (u+4) ln 2 + ln L")

budget = Fraction(1, 2 ** (u0 + 1)) + 3 * Fraction(1, 2 ** (u0 + 3)) \
    + Fraction(1, 2 ** (u0 + 4))
check(budget == Fraction(15, 16) * Fraction(1, 2 ** u0),
      "[D] failure budget 2^-(u+1)+3 2^-(u+3)+2^-(u+4) = (15/16) 2^-u")
check(budget <= Fraction(1, 2 ** u0),
      "[D] failure budget <= 2^-u (the note's claim; equality is false)")

check(32 * (u0 + 2) <= 44 * (u0 + Fraction(2, 3)),
      "[D] N_q: 32(u+2) <= 44(u+2/3) at u = 3")
check(44 * (u0 + Fraction(2, 3)) == Fraction(484, 3),
      "[D] 44(3+2/3) = 484/3 = %s (the note prints 162.67, which is wrong)"
      % dec(Fraction(484, 3)))
check(32 * (u0 + 2) <= 44 * (u0 + 2),
      "[D] N_q: 32(u+2) <= 44(u+ln L) for L >= e^2")


def Bmean(m, L):
    return (m * Q ** (17 - m) * P ** (m - 1)
            + (16 - m) * Q ** (16 - m) * P ** m
            + (L - 16) * Q ** (16 - m) * P ** m
            + Q ** (17 - m) * P ** (m - 1))


def exp_displayed(B, M, n):
    t = Fraction(1, 4) - B
    return n * t * t / 2 / (B + M * t / 3)


def exp_justified(B, M, n):
    """Bernstein with Var <= M E X and E X <= B."""
    t = Fraction(1, 4) - B
    return n * t * t / (2 * (M * B + M * t / 3))


need1_lo = (u0 + 3) * LN2_LO + ln_int_bounds(16 * 3 ** 15)[0]
need1_hi = (u0 + 3) * LN2_HI + ln_int_bounds(16 * 3 ** 15)[1]

B1 = Fraction(3, 16)
M1 = Fraction(L0, 8)
e1_disp = exp_displayed(B1, M1, n0)
e1_just = exp_justified(B1, M1, n0)
check(e1_disp >= need1_hi,
      "[D] m=1 as displayed: exponent %s >= target %s (author's check passes)"
      % (dec(e1_disp), dec(need1_lo)))
check(e1_just == 12, "[D] m=1 justified exponent is exactly 12 at L = 400, u = 3")
check(e1_just < need1_lo,
      "[D] m=1 FAILS with the stated variance bound: 12 < %s <= target"
      % dec(need1_lo))

B2 = Bmean(2, L0)
M2 = Fraction(L0, 6)
need2_lo = (u0 + 3) * LN2_LO + ln_int_bounds(16 * (4 ** 15 - 3 ** 15))[0]
need2_hi = (u0 + 3) * LN2_HI + ln_int_bounds(16 * (4 ** 15 - 3 ** 15))[1]
e2_disp = exp_displayed(B2, M2, n0)
check(e2_disp >= need2_hi,
      "[D] m>=2 at L = 400: displayed exponent %s >= target %s"
      % (dec(e2_disp), dec(need2_lo)))

L_big = 1600
n_big = 32 * L_big * (u0 + 2)
B2_big = Bmean(2, L_big)
M_big = Fraction(L_big, 6)
e2_big = exp_displayed(B2_big, M_big, n_big)
check(B2_big < Fraction(1, 4), "[D] B_2(1600) = %s < 1/4" % dec(B2_big))
check(e2_big < need2_lo,
      "[D] m>=2 FAILS at L = 1600 even as displayed: %s < %s <= target"
      % (dec(e2_big), dec(need2_lo)))
check(Bmean(2, 1676) <= Fraction(1, 4) < Bmean(2, 1677),
      "[D] B_2(L) crosses 1/4 between L = 1676 and L = 1677")

first_bad = None
for L in range(400, 1600):
    n = 32 * L * (u0 + 2)
    B = Bmean(2, L)
    if B >= Fraction(1, 4):
        break
    if exp_displayed(B, Fraction(L, 6), n) < need2_lo:
        first_bad = L
        break
check(first_bad == 1517,
      "[D] first L with the displayed m=2 exponent below target: L = %s" % first_bad)

# Repair sketch only (not part of the audited theorem): a sharper second
# moment E[X^2] <= (33-2h) E X + (E X)^2 <= 17 E X + (E X)^2 for m = 1
# (h >= 8) and <= 21 E X + (E X)^2 for m >= 2 (h >= 6).
def exp_repair(B, M, n, mu):
    t = Fraction(1, 4) - B
    second = mu * B + B * B
    return n * t * t / (2 * second + Fraction(2, 3) * M * t)


check(exp_repair(B1, M1, n0, 17) >= need1_hi,
      "[D] repair sketch (sharper second moment): m=1 exponent %s >= target"
      % dec(exp_repair(B1, M1, n0, 17)))
check(exp_repair(Fraction(3, 16), Fraction(1600, 6), n_big, 21) >= need2_hi,
      "[D] repair sketch: m>=2 exponent at L = 1600 is %s >= target"
      % dec(exp_repair(Fraction(3, 16), Fraction(1600, 6), n_big, 21)))

# =====================================================================  [E]
print("== [E] the witness S451 ==")
Lw = len(S451)
check(Lw == 451, "[E] L = 451")
check(set(S451) <= set(ALPH), "[E] DNA letters")
cntw = Counter(S451)
check(sorted(cntw.items()) == [("A", 334), ("C", 33), ("G", 83), ("T", 1)],
      "[E] counts A:334 C:33 G:83 T:1")
check(primitive(S451), "[E] primitive")
check(sorted(a for a, m in cntw.items() if m == 1) == ["T"],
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
check(dec(wmin).startswith("0.054680"),
      "[E] min W truncates to 0.054680 (the note prints 0.054671)")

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
check(R451 <= Fraction(1, 4), "[E] R(S451) <= 1/4")

bk, bv, btail, btotal = cword_mean_bound(S451)
check(bv == Fraction(15181127029874798299, 983040000000000000000),
      "[E] distance<=1 max = %s" % dec(bv))
check(btail == Lw * Q ** 14 * P ** 2, "[E] distance>=2 tail = L (19/20)^14 (1/60)^2")
check(btotal <= Fraction(3, 16),
      "[E] sup over competing c-words <= %s <= 3/16" % dec(btotal))

# The literal R identity on S451 (again, with the witness's own c*).
rd451 = [sum(k16(windows(S451, 16)[(pw - j - d) % Lw], Ww[j])
            for j in range(16)) for d in range(1, Lw)]
check(sum(rd451) == R451, "[E] R(S451) = sum_{d != 0} r_d")
check(all(x >= 0 for x in rd451), "[E] every r_d(S451) >= 0")

# =====================================================================  [F]
print("== [F] note text and gap-map status ==")
ROOT = Path(__file__).resolve().parent
NOTE = ROOT / "x10-shiftmass-506.md"
GAP = ROOT / "m2-gap-map-506.md"
if NOTE.is_file():
    text = " ".join(NOTE.read_text().split())
    for needle in ["Theorem S", "H_SM", "R(S) <= 1/4", "N_q = 32 L (u+2)",
                   "C_0 = 4.4 x 10^9", "S451", "Phi_16(S451) = 2",
                   "O4 stays", "as a leaf"]:
        check(needle in text, "[F] note contains %r" % needle)
    check("0.054671" not in text, "[F] note no longer prints 0.054671")
else:
    print("       (note not present; text checks skipped)")
if GAP.is_file():
    gaptext = GAP.read_text()
    check("x10-shiftmass-506.md" in gaptext,
          "[F] gap map cites the shiftmass note")
    check("O4 stays **OPEN**" in gaptext,
          "[F] gap map keeps O4 OPEN")
else:
    print("       (gap map not present; text checks skipped)")

print()
print("all checks passed (%d recorded checks)" % len(CHECKS))
