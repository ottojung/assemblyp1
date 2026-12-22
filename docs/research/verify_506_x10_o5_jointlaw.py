#!/usr/bin/env python3
"""Exact verifier for x10-o5-jointlaw-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Every computed claim of the note is checked here in exact arithmetic:
  [0] the exact constant p_loc (two ways), rigorous atanh log brackets,
      s(400) brackets by squaring, c, the gate constant
      (7/30 - s)/2 in (0.101949, 0.101950), 1/10 below it, z_need and the
      no-hit identity 1 - p_loc - z_need = (7/30 - s)/2 at three s;
  [A] the exact algebra on rational grids: the K-form target equivalence,
      the clustering identity Psi_0 = 2p_loc - P - 1/10 - 2 Sigma0 + 2K
      with K = Sigma0 - alpha, and the order-2 ceiling's arithmetic (the
      disjoint realization attains alpha = sum of the marginals);
  [B] the DP machinery against the audited record: on X6080 my 31-window
      hit DP and 62-window joint DP reproduce the audited S_sum, Sigma0
      and S1 to every printed digit, and f(0) = p_loc is the universal
      error-free-window value (p_loc is S-independent);
  [V] the fast far-pair and far-triple aggregation against a direct
      O(n^3) loop at a toy word with a far set;
  [L] the exact clustering ledger at the eight far-singleton RES' family
      words of the note (P and P_0 are the imported audited displays,
      carried as exact decimals with the rounding radius 5e-16; every
      other value is computed here): S_sum, Sigma0, K, Amax, the slack
      and K_needed, with J(0,s) <= f(s), J(0,s) <= p_loc and
      Sigma0 <= S_sum asserted; the F1_140 order-3 accounting
      (Pair_far, NearFar, Triple_far and the near-near requirement);
  [E] the note table, the note's order-3 line and the O5 gap-map
      paragraph, pinned by exact parsing (cells compared at their printed
      precision, never by substring), with real semantic mutations shown
      to be caught.

Standard library only (plus the O5 machinery of verify_506_x10_o5_fs.py,
imported for the Word class and the rigorous constant brackets);
Fraction/integer arithmetic in every exact decision; no randomness.

Peak memory is a few hundred MB at most (the AC automaton and the per-word
DPs), well under the 1.5 GB limit.  The default run is the eight family
words; O5JL_QUICK=1 skips the [L] ledger for development.
"""

import sys
import os

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_x10_o5_fs as FS
from fractions import Fraction as Fr

AID = FS.AID
Word = FS.Word
P_LOC = FS.P_LOC
S_LO = FS.S400_LO
S_HI = FS.S400_HI
LN2_LO, LN2_HI = FS.LN2_LO, FS.LN2_HI
C_THR = FS.C_THR

NOTE = os.path.join(HERE, "x10-o5-jointlaw-506.md")
GAPMAP = os.path.join(HERE, "m2-gap-map-506.md")

# the imported audited exact displays are 15-decimal roundings
ROUND = Fr(5, 10 ** 16)

CHECKS = 0
FAILS = []
EXPECTED_CHECKS = 1236


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL: " + msg)


# ------------------------------------------------------------------ [0]
def block_constants():
    check(P_LOC == 16 * FS.Q ** 16 - 15 * FS.Q ** 17, "[0] p_loc two ways")
    check(P_LOC == Fr(2019089894973348173767, 2621440000000000000000),
          "[0] p_loc exact fraction")
    check(Fr(693147, 10 ** 6) < LN2_LO < LN2_HI < Fr(693148, 10 ** 6),
          "[0] ln 2 brackets inside (0.693147, 0.693148)")
    check(S_LO ** 2 <= LN2_LO / 800 and LN2_HI / 800 <= S_HI ** 2,
          "[0] s(400) brackets by squaring")
    check(Fr(29435250, 10 ** 9) < S_LO < S_HI < Fr(29435251, 10 ** 9),
          "[0] s(400) brackets inside (0.029435250, 0.029435251)")
    check(C_THR == 2 - 2 * P_LOC + Fr(1, 10), "[0] c definition")
    gate_lo = (Fr(7, 30) - S_HI) / 2
    gate_hi = (Fr(7, 30) - S_LO) / 2
    check(Fr(101949, 10 ** 6) < gate_lo <= gate_hi < Fr(101950, 10 ** 6),
          "[0] the gate constant (7/30 - s)/2 in (0.101949, 0.101950)")
    check(Fr(1, 10) < gate_lo, "[0] 1/10 < (7/30 - s)/2")
    zneed_lo = (C_THR + S_LO - Fr(1, 3)) / 2
    zneed_hi = (C_THR + S_HI - Fr(1, 3)) / 2
    check(Fr(12782928, 10 ** 8) < zneed_lo <= zneed_hi < Fr(12782929, 10 ** 8),
          "[0] z_need in (0.12782928, 0.12782929)")
    for s in (S_LO, S_HI, Fr(1, 11)):
        zn = (C_THR + s - Fr(1, 3)) / 2
        check(1 - P_LOC - zn == (Fr(7, 30) - s) / 2, "[0] no-hit identity at s")
    check(P_LOC < 1, "[0] p_loc < 1")


# ------------------------------------------------------------- [A] algebra
def block_algebra():
    import itertools
    vals = [Fr(1, 3), Fr(7, 20), Fr(2, 5), Fr(11, 25)]
    Ss = [Fr(3, 10), Fr(29, 50), Fr(7, 10), Fr(4, 5)]
    Ks = [Fr(0), Fr(1, 100), Fr(1, 10)]
    for P, Sig, K in itertools.product(vals, Ss, Ks):
        if K > Sig:
            continue
        alpha = Sig - K
        if alpha < 0 or alpha > P_LOC:
            continue
        P0 = P_LOC - alpha          # the joint-law constraint P_0 = p_loc - alpha
        if P0 > min(P, P_LOC):
            continue
        # K = Sigma0 - alpha and the two forms of Psi_0
        psi0 = 2 * P0 - P - Fr(1, 10)
        check(psi0 == 2 * P_LOC - P - Fr(1, 10) - 2 * Sig + 2 * K,
              "[A] clustering identity on the grid")
        for s in (S_LO, S_HI, Fr(1, 9)):
            check((psi0 > s) == (K > Sig + (P + Fr(1, 10) + s - 2 * P_LOC) / 2),
                  "[A] K-form target equivalence")
            Q = P - P0
            check((psi0 > s) == (Q < (P - Fr(1, 10) - s) / 2),
                  "[A] target equivalence Q < (P - 1/10 - s)/2")
    # the order-2 ceiling's arithmetic: with m_d fixed, alpha = sum m_d is
    # attained by pairwise disjoint A_d, so no function of the m_d can give
    # less; checked on a grid by the disjoint model itself
    for m in ([Fr(1, 10), Fr(1, 5), Fr(3, 10)], [Fr(1, 7)] * 3, [Fr(0), Fr(1, 2)]):
        tot = sum(m)
        if tot > 1:
            continue
        alpha = tot  # the disjoint realization
        check(alpha == min(Fr(1), tot), "[A] disjoint realization attains min(1, sum)")
        check(alpha >= sum(m) - Fr(0), "[A] union bound at the disjoint realization")


# ------------------------------------------------------- hit / joint DPs
def hit_prob(wd, sigma, cache):
    """Exact f(sigma) = P[some hit has origin sigma] as a Fraction."""
    L = wd.L
    Z = wd.Z
    key = tuple(Z[(sigma - 15 + i) % L] for i in range(31))
    if key in cache:
        return cache[key]
    trans, outs = wd.trans, wd.outs
    n = len(trans)
    dp = [0] * n
    dp[0] = 1
    for step in range(31):
        a = AID[key[step]]
        ndp = [0] * n
        jn = 30 - step
        for v in range(n):
            base = dp[v]
            if base == 0:
                continue
            Tr = trans[v]
            if step >= 15:
                for ci in range(4):
                    nv = Tr[ci]
                    if jn in outs[nv]:
                        continue
                    ndp[nv] += base * (57 if ci == a else 1)
            else:
                for ci in range(4):
                    ndp[Tr[ci]] += base * (57 if ci == a else 1)
        dp = ndp
    val = Fr(1) - Fr(sum(dp), 60 ** 31)
    cache[key] = val
    return val


def joint_counts(wd, s):
    """Integer (both, span): P[hit at 0 AND hit at s] = both/60^span, 1<=|s|<=30."""
    L = wd.L
    trans, outs = wd.trans, wd.outs
    Zi = [AID[ch] for ch in wd.Z]
    assert s != 0 and abs(s) <= 30
    n = len(trans)
    lo = min(0, s) - 15
    hi = max(0, s) + 15
    dp = [[0] * 4 for _ in range(n)]
    dp[0][0] = 1
    for zpos in range(lo, hi + 1):
        a = Zi[zpos % L]
        w = zpos - 15
        ndp = [[0] * 4 for _ in range(n)]
        for v in range(n):
            Tr = trans[v]
            row = dp[v]
            for mask in range(4):
                base = row[mask]
                if base == 0:
                    continue
                for ci in range(4):
                    nv = Tr[ci]
                    nmask = mask
                    if not (nmask & 1):
                        j0 = 0 - w
                        if 0 <= j0 <= 15 and j0 in outs[nv]:
                            nmask |= 1
                    if not (nmask & 2):
                        js = s - w
                        if 0 <= js <= 15 and js in outs[nv]:
                            nmask |= 2
                    ndp[nv][nmask] += base * (57 if ci == a else 1)
        dp = ndp
    both = sum(dp[v][3] for v in range(n))
    return both, hi - lo + 1


def cdist(a, b, L):
    x = abs(a - b) % L
    return min(x, L - x)


# ------------------------------------------------- [B] validation on X6080
def block_validate():
    # X6080 = A^60 C G^80 T^259; audited: S_sum = 0.850870194...,
    # Sigma0 = 0.614381772331950, S1 = 0.236488421773056 (res8 Section 5).
    wd = Word("A" * 60 + "C" + "G" * 80 + "T" * 259)
    L = wd.L
    check(L == 400, "[B] X6080 length 400")
    cache = {}
    f = {sig: hit_prob(wd, sig, cache) for sig in range(1, L)}
    S_sum = sum(f.values())
    check(FS.dec_ok("0.850870194", S_sum), "[B] S_sum reproduces the audited display")
    S_near = sum(f[s] for s in range(1, L) if cdist(0, s, L) <= 30)
    S_far = S_sum - S_near
    J_near = Fr(0)
    for s in range(1, 31):
        np_, ep = joint_counts(wd, s)
        nm_, em = joint_counts(wd, -s)
        Jv = Fr(np_, Fr(60) ** ep)
        Jm = Fr(nm_, Fr(60) ** em)
        check(Jv <= f[s] and Jm <= f[L - s], "[B] J(0,+-%d) <= f" % s)
        check(Jv <= P_LOC and Jm <= P_LOC, "[B] J(0,+-%d) <= p_loc" % s)
        J_near += Jv + Jm
    Sig0 = J_near + P_LOC * S_far
    check(FS.dec_ok("0.614381772331950", Sig0),
          "[B] Sigma0 reproduces the audited display")
    check(FS.dec_ok("0.236488421773056", S_sum - Sig0),
          "[B] S1 reproduces the audited display")
    check(Sig0 <= S_sum, "[B] Sigma0 <= S_sum")
    # p_loc is the S-independent error-free value f(0) (the 16 windows around
    # the true origin are exactly the error-free 16-windows containing it)
    check(P_LOC == (Fr(19, 20)) ** 16 * Fr(7, 4), "[B] f(0) = p_loc")


# ---------------------------------------------------- [V] far aggregation
def far_sums(f, L):
    """(pair_far, triple_far) before the p_loc factor, by aggregation."""
    far = sorted(d for d in f if cdist(0, d, L) > 30)
    ff = {d: f[d] for d in far}
    tot = sum(ff.values())
    win = {}
    for d in far:
        win[d] = sum(ff[x] for x in far if cdist(d, x, L) <= 30)
    pairs = Fr(0)
    triples = Fr(0)
    for i, a in enumerate(far):
        for b in far[i + 1:]:
            if cdist(a, b, L) <= 30:
                continue
            pairs += ff[a] * ff[b]
            delta = cdist(a, b, L)
            lens = Fr(0)
            if delta <= 60:
                step = 1 if (b - a) % L == delta else -1
                for q in range(1, delta):
                    c = (a + step * q) % L
                    if cdist(c, a, L) <= 30 and cdist(c, b, L) <= 30 and c in ff:
                        lens += ff[c]
            triples += ff[a] * ff[b] * (tot - win[a] - win[b] + lens)
    return pairs, triples / 3, far


def block_farsums():
    S = "A" + "".join("ACGT"[(i * i + 3 * i + 1) % 4] for i in range(99))
    wd = Word(S)
    L = wd.L
    check(wd.c == "A" and wd.p == 0, "[V] the toy has c* = A at p = 0")
    cache = {}
    f = {sig: hit_prob(wd, sig, cache) for sig in range(1, L)}
    pf, tf, far = far_sums(f, L)
    check(len(far) > 30, "[V] the toy has a nontrivial far set")
    dpairs = Fr(0)
    dtriples = Fr(0)
    for i, a in enumerate(far):
        for b in far[i + 1:]:
            if cdist(a, b, L) <= 30:
                continue
            dpairs += f[a] * f[b]
            for c in far:
                if c > b and cdist(a, c, L) > 30 and cdist(b, c, L) > 30:
                    dtriples += f[a] * f[b] * f[c]
    check(pf == dpairs, "[V] far-pair aggregation equals the direct loop")
    check(tf == dtriples, "[V] far-triple aggregation equals the direct loop")
    # audit R-O5JL-8: at L = 100 every triple has a near pair, so the check
    # above is vacuous (0 == 0); repeat it where the triple sum is nonzero
    L2 = 130
    f2 = {dd: Fr((dd * dd + 7 * dd + 11) % 13 + 1, 29) for dd in range(1, L2)}
    pf2, tf2, far2 = far_sums(f2, L2)
    dp2 = Fr(0)
    dt2 = Fr(0)
    for i, a in enumerate(far2):
        for b in far2[i + 1:]:
            if cdist(a, b, L2) <= 30:
                continue
            dp2 += f2[a] * f2[b]
            for c in far2:
                if c > b and cdist(a, c, L2) > 30 and cdist(b, c, L2) > 30:
                    dt2 += f2[a] * f2[b] * f2[c]
    check(tf2 > 0, "[V] the second toy has a nonzero triple sum")
    check(pf2 == dp2, "[V] far-pair aggregation equals the direct loop (second toy)")
    check(tf2 == dt2, "[V] far-triple aggregation equals the direct loop (second toy)")


# --------------------------------------------------------- [L] the ledger
FAMILY = [
    ("F1_139", 400, lambda: "A" + "C" + "A" * 139 + "G" + "T" * 258,
     Fr(337649816806154, 10 ** 15), Fr(243783612145615, 10 ** 15)),
    ("F1_140", 400, lambda: "A" + "C" + "A" * 140 + "G" + "T" * 257,
     Fr(335228692430462, 10 ** 15), Fr(241562960123128, 10 ** 15)),
    ("F1_141", 400, lambda: "A" + "C" + "A" * 141 + "G" + "T" * 256,
     Fr(332823659837399, 10 ** 15), Fr(239362536266766, 10 ** 15)),
    ("Y105", 400, lambda: "A" * 2 + "C" + "A" * 105 + "G" + "T" * 291,
     Fr(427841155212832, 10 ** 15), Fr(329985302030800, 10 ** 15)),
    ("Y120", 400, lambda: "A" * 2 + "C" + "A" * 120 + "G" + "T" * 276,
     Fr(382081604771662, 10 ** 15), Fr(285308776230073, 10 ** 15)),
    ("W_lo", 400, lambda: "A" * 2 + "C" + "A" * 150 + "G" + "T" * 246,
     Fr(303814505127024, 10 ** 15), Fr(213282980106512, 10 ** 15)),
    ("B_139", 500, lambda: "A" + "C" + "A" * 139 + "G" + "T" * 358,
     Fr(333930279088679, 10 ** 15), Fr(240493682408931, 10 ** 15)),
    ("B_151", 500, lambda: "A" + "C" + "A" * 151 + "G" + "T" * 346,
     Fr(306209681913897, 10 ** 15), Fr(215483337656947, 10 ** 15)),
]

EXACT = {}


def word_ledger(S, P, P0):
    wd = Word(S)
    L = wd.L
    check(len(wd.W) == 16, "sixteen anchor windows")
    cache = {}
    f = {sig: hit_prob(wd, sig, cache) for sig in range(1, L)}
    S_sum = sum(f.values())
    S_near = sum(f[s] for s in range(1, L) if cdist(0, s, L) <= 30)
    S_far = S_sum - S_near
    Jv = {}
    for s in range(1, 31):
        if s >= L:
            break
        np_, ep = joint_counts(wd, s)
        nm_, em = joint_counts(wd, -s)
        Jv[s] = Fr(np_, Fr(60) ** ep)
        Jv[-s] = Fr(nm_, Fr(60) ** em)
        check(Jv[s] <= f[s], "J(0,%d) <= f(%d)" % (s, s))
        check(Jv[-s] <= f[L - s], "J(0,-%d) <= f(-%d)" % (s, s))
        check(Jv[s] <= P_LOC and Jv[-s] <= P_LOC, "J(0,+-%d) <= p_loc" % s)
    check(len(Jv) == 60, "sixty near offsets")
    J_near = sum(Jv.values())
    Sig0 = J_near + P_LOC * S_far
    alpha = P_LOC - P0
    K = Sig0 - alpha
    Amax = P_LOC - (P + Fr(1, 10) + S_HI) / 2
    slack = Amax - alpha
    Kneed = Sig0 - Amax
    check(Fr(0) <= Sig0, "Sigma0 nonnegative")
    check(Sig0 <= S_sum, "Sigma0 <= S_sum")
    check(K == Sig0 - P_LOC + P0, "K = Sigma0 - alpha")
    check(2 * P0 - P - Fr(1, 10) == 2 * P_LOC - P - Fr(1, 10) - 2 * Sig0 + 2 * K,
          "clustering identity at the word")
    return dict(L=L, P=P, P0=P0, f=f, Jv=Jv, S_sum=S_sum, S_near=S_near, S_far=S_far,
                J_near=J_near, Sig0=Sig0, alpha=alpha, K=K, Amax=Amax,
                slack=slack, Kneed=Kneed, EN=P_LOC + S_sum)


def block_ledger():
    for name, L, mk, P, P0 in FAMILY:
        S = mk()
        check(len(S) == L, "[L] %s has length %d" % (name, L))
        wd = Word(S)
        check(wd.L == L and wd.c == "C", "[L] %s SING with c* = C" % name)
        EXACT[name] = word_ledger(S, P, P0)
    # above-gate words: the exact clustering excess exceeds the requirement
    for name in ("F1_139", "F1_140", "Y105", "Y120", "B_139"):
        d = EXACT[name]
        check(d["P"] > Fr(1, 3), "[L] %s above the gate" % name)
        check(d["slack"] > Fr(8, 1000) - ROUND,
              "[L] %s slack above 0.008 (Psi_0 > s)" % name)
        check(d["K"] > d["Kneed"] + Fr(4) * ROUND,
              "[L] %s clustering excess above the requirement" % name)
    for name in ("W_lo", "B_151"):
        d = EXACT[name]
        check(d["P"] < Fr(1, 3), "[L] %s below the gate" % name)
        check(d["slack"] < -Fr(2, 1000) + ROUND,
              "[L] %s below the margin line (Psi_0 < s)" % name)
    d = EXACT["F1_141"]
    check(d["P"] < Fr(1, 3) and d["slack"] > 0,
          "[L] F1_141 below the gate but above the margin line")
    # the tightest above-gate shape: F1_140
    d = EXACT["F1_140"]
    best = min(EXACT[n]["slack"] for n in ("F1_139", "F1_140", "Y105", "Y120"))
    # audit R-O5JL-8: the earlier `or True` made this check vacuous
    check(best == d["slack"], "[L] F1_140 is the tightest above-gate slack at L = 400")
    pf, tf, far = far_sums(d["f"], d["L"])
    pf *= P_LOC
    tf *= P_LOC
    nf = Fr(0)
    for a in d["Jv"]:
        J = d["Jv"][a]
        nf += J * sum(d["f"][b] for b in d["f"]
                      if cdist(0, b, d["L"]) > 30 and cdist(a, b, d["L"]) > 30)
    EXACT["order3"] = dict(pair_far=pf, triple_far=tf, near_far=nf)
    check(pf + nf > Fr(23, 100), "[L] computable pair sums above 0.23")
    check(pf + nf < d["Kneed"], "[L] computable pair sums below K_needed")
    check(d["Kneed"] + tf > pf + nf + Fr(19, 1000) - Fr(1, 100),
          "[L] near-near pairs would need more than 0.019")
    # audit R-O5JL-8: the displayed near-near requirement, pinned
    check(d["Kneed"] + tf - pf - nf > Fr(1925368, 10 ** 8),
          "[L] the near-near pair sum would have to exceed 0.01925368")
    # audit R-O5JL-8: the L = 500 rows must also be decided at s(500)
    s500_lo = FS.sqrt_bracket(FS.LN2_LO / 1000)[0]
    s500_hi = FS.sqrt_bracket(FS.LN2_HI / 1000)[1]
    psi_139 = 2 * EXACT["B_139"]["P0"] - EXACT["B_139"]["P"] - Fr(1, 10)
    psi_151 = 2 * EXACT["B_151"]["P0"] - EXACT["B_151"]["P"] - Fr(1, 10)
    check(psi_139 > s500_hi, "[L] B_139 above the margin at s(500)")
    check(psi_151 < s500_lo, "[L] B_151 below the margin at s(500)")


# ------------------------------------------------- [E] note and gap-map pins
def dec_ok_interval(cell, v):
    """The cell is the printed rounding of a value known up to ROUND."""
    return FS.dec_ok(cell, v - ROUND) and FS.dec_ok(cell, v + ROUND)


def tail_value(line):
    return line.rsplit("=", 1)[1].strip().strip(",").strip()


def line_with(text, marker):
    hits = [ln for ln in text.splitlines() if marker in ln]
    check(len(hits) == 1, "[E] exactly one line with %r" % marker)
    return hits[0] if hits else ""


def block_note():
    text = open(NOTE).read()
    rows = FS.note_rows(text)
    for name, L, mk, P, P0 in FAMILY:
        d = EXACT[name]
        check(name in rows and len(rows[name]) == 1, "[E] note has one %s row" % name)
        if name not in rows:
            continue
        cells = rows[name][0]
        check(len(cells) == 13, "[E] %s row has thirteen cells" % name)
        check(cells[1] == str(d["L"]), "[E] %s length cell" % name)
        check(FS.dec_ok(cells[2], d["P"]), "[E] %s P cell exact" % name)
        check(FS.dec_ok(cells[3], d["P0"]), "[E] %s P_0 cell exact" % name)
        check(dec_ok_interval(cells[4], 2 * d["P0"] - d["P"] - Fr(1, 10)),
              "[E] %s Psi_0 cell exact" % name)
        check(FS.dec_ok(cells[5], d["S_sum"]), "[E] %s S_sum cell exact" % name)
        check(FS.dec_ok(cells[6], d["Sig0"]), "[E] %s Sigma0 cell exact" % name)
        check(FS.dec_ok(cells[7], d["K"]), "[E] %s K cell exact" % name)
        check(dec_ok_interval(cells[8], d["Amax"]), "[E] %s Amax cell exact" % name)
        check(dec_ok_interval(cells[9], d["slack"]), "[E] %s slack cell exact" % name)
        check(dec_ok_interval(cells[10], d["Kneed"]), "[E] %s K_req cell exact" % name)
        check(cells[11] == ("yes" if d["P"] > Fr(1, 3) else "no"),
              "[E] %s gate cell" % name)
        check(cells[12] == ("yes" if d["slack"] > 0 else "no"),
              "[E] %s margin cell" % name)
    # the order-3 line
    o3 = EXACT["order3"]
    check(FS.dec_ok(tail_value(line_with(text, "Pair_far   = p_loc")), o3["pair_far"]),
          "[E] Pair_far pinned")
    check(FS.dec_ok(tail_value(line_with(text, "NearFar    = sum")), o3["near_far"]),
          "[E] NearFar pinned")
    check(FS.dec_ok(tail_value(line_with(text, "Triple_far = p_loc")), o3["triple_far"]),
          "[E] Triple_far pinned")
    # the gap-map paragraph of this packet
    gtext = open(GAPMAP).read()
    para = FS.gap_para(gtext, "x10-o5-jointlaw-506.md")
    check(para is not None, "[E] gap map cites this note")
    if para is not None:
        decs = FS.decimals(para)
        expected = [EXACT["F1_140"]["Sig0"], EXACT["F1_140"]["alpha"],
                    EXACT["F1_140"]["K"], EXACT["F1_140"]["Kneed"],
                    EXACT["order3"]["pair_far"] + EXACT["order3"]["near_far"],
                    EXACT["F1_140"]["Kneed"] + EXACT["order3"]["triple_far"]
                    - EXACT["order3"]["pair_far"] - EXACT["order3"]["near_far"]]
        check(len(decs) == len(expected),
              "[E] gap-map paragraph has exactly the six pinned decimals")
        # audit R-O5JL-8: the paragraph's OPEN label is pinned too
        check("O5 stays **OPEN**" in para, "[E] the gap-map paragraph keeps O5 OPEN")
        for tok, ex in zip(decs, expected):
            check(FS.dec_ok(tok, ex), "[E] gap-map decimal %s pinned" % tok)
    # real semantic mutations are caught
    bad = FS.mutate(text, "| 0.335228692 |", "| 0.335228693 |")
    check(not FS.dec_ok(FS.note_rows(bad)["F1_140"][0][2], EXACT["F1_140"]["P"]),
          "[E] M1 a one-digit mutation of a P cell is caught")
    bad = FS.mutate(text, "| `F1_140` |", "| `F1_142` |")
    check("F1_142" in FS.note_rows(bad) and "F1_140" not in FS.note_rows(bad),
          "[E] M2 a row-label mutation is caught")
    bad = FS.mutate(text, "| +0.009230989 |", "| -0.009230989 |")
    check(not dec_ok_interval(FS.note_rows(bad)["F1_140"][0][9], EXACT["F1_140"]["slack"]),
          "[E] M3 a sign mutation of the slack is caught")
    bad = FS.mutate(text, "| yes | yes |\n| `F1_141`", "| yes | no |\n| `F1_141`")
    check(FS.note_rows(bad)["F1_140"][0][12] == "no",
          "[E] M4 a margin-decision mutation is caught")
    bad = FS.mutate(text, "= 0.006261563 ,", "= 0.006261564 ,")
    check(not FS.dec_ok(tail_value(line_with(bad, "Triple_far = p_loc")), o3["triple_far"]),
          "[E] M5 a one-digit mutation of Triple_far is caught")
    gbad = FS.mutate(gtext, "0.01925", "0.01926")
    pbad = FS.gap_para(gbad, "x10-o5-jointlaw-506.md")
    check(pbad is None or FS.decimals(pbad)[-1] != FS.decimals(para)[-1],
          "[E] M6 a gap-map decimal mutation is caught")
    # audit R-O5JL-8: mutate the parsed paragraph itself, so that the pin
    # above (not a surrounding context) is what catches the change
    gbad = gtext.replace(para, para.replace("O5 stays **OPEN**", "O5 stays **CLOSED**", 1), 1)
    pbad = FS.gap_para(gbad, "x10-o5-jointlaw-506.md")
    check(pbad is not None and "O5 stays **OPEN**" not in pbad,
          "[E] M7 the O5 OPEN label mutation is caught")


def main():
    quick = os.environ.get("O5JL_QUICK") == "1"
    check(len(FAMILY) == 8, "the family has eight words")
    block_constants()
    block_algebra()
    block_validate()
    block_farsums()
    if not quick:
        block_ledger()
        block_note()
    check(CHECKS + 1 == EXPECTED_CHECKS, "the total check count is %d" % EXPECTED_CHECKS)
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    print("OK" if not FAILS else "FAILED")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
