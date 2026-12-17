#!/usr/bin/env python3
"""Exact verifier for x10-o5-res2-506.md (#506 M2, eps = 1/20, O5, slice B = L).

Independent implementation (no code shared with any audited verifier):
  * my own Aho-Corasick automaton over anchor windows;
  * my own exact hit/joint DPs in Z coordinates with integer weights
    (57 for a match, 1 for a mismatch; common denominator 60^length);
    SIGNED near offsets only (no position is read twice);
  * my own R/r_d profile from the literal K-product definition;
  * my own F_J pattern DP with integer counts (Lemma 2.2 form);
  * exact Fraction comparisons throughout; rigorous atanh-series
    brackets for every logarithm; no randomness; no floating point in
    any exact decision (floats appear only in display rounding of exact
    values, labelled as such).

Blocks:
  [A] read-model validations against audited family constants
      (p_loc, f_0, f_8, f_e, S(25), T, joint reflection);
  [B] R-profile validations (R(A^399C), r_16, R(A^398CG)) and exact R
      for every candidate;
  [C] F_J validations (F(291)>1/3>=F(292), F(195)^2>1/3>=F(196)^2,
      Fclean(168)>1/3>=Fclean(169), F(80)^2>1/3, Fclean(110)^2>1/3>=
      Fclean(111)^2) and the F values used for SPLIT decisions;
  [D] RES' membership + statistics (S_sum, Phi, Sig0, P0lower, union)
      for every candidate; RED vs RES'' classification;
  [E] coupling-lemma instances + obstruction verdicts (exact);
  [F] note-text and gap-map checks.

Prints a check count and OK on success.
"""
import sys
sys.dont_write_bytecode = True

from fractions import Fraction as Fr

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("[FAIL]", msg)


# ------------------------------------------------------- rigorous log brackets
def _atanh_bounds(z, terms):
    s = Fr(0)
    zp = z
    for i in range(terms):
        s += zp / (2 * i + 1)
        zp *= z * z
    return 2 * s, 2 * (s + zp / ((2 * terms + 1) * (1 - z * z)))


def ln2_bounds(terms=70):
    return _atanh_bounds(Fr(1, 3), terms)


def ln_bounds(x, terms=70):
    x = Fr(x)
    m = 0
    y = x
    while y >= 2:
        y /= 2
        m += 1
    while y < 1:
        y *= 2
        m -= 1
    lo_y, hi_y = _atanh_bounds((y - 1) / (y + 1), terms)
    l2lo, l2hi = ln2_bounds(terms)
    if m == 0:
        return (lo_y, hi_y)
    elif m > 0:
        return (lo_y + m * l2lo, hi_y + m * l2hi)
    else:
        return (lo_y + m * l2hi, hi_y + m * l2lo)


LN2_LO, LN2_HI = ln2_bounds()
check(LN2_LO < LN2_HI, "ln2 bracket ordered")
check(LN2_LO > Fr(693147, 10 ** 6) and LN2_HI < Fr(693148, 10 ** 6),
      "ln2 bracket pins 0.693147")
LN400_LO, LN400_HI = ln_bounds(400)
check(LN400_LO > Fr(5991, 1000) and LN400_HI < Fr(5992, 1000),
      "ln400 bracket pins 5.991...")
P_LOC = Fr(2019089894973348173767, 2621440000000000000000)
check(P_LOC > Fr(77, 100), "p_loc > 77/100 (imported form)")


# ------------------------------------------------------------------ read model
ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}


def K(a, b):
    return Fr(19, 20) if a == b else Fr(1, 60)


def build_ac(patterns):
    """Aho-Corasick over alphabet order ACGT. Returns (trans, outs):
    trans[v][ci] = next state; outs[v] = frozenset of pattern indices
    ending at v (including via failure links)."""
    goto = [dict()]
    out = [set()]
    for idx, pat in enumerate(patterns):
        node = 0
        for ch in pat:
            if ch not in goto[node]:
                goto[node][ch] = len(goto)
                goto.append(dict())
                out.append(set())
            node = goto[node][ch]
        out[node].add(idx)
    n = len(goto)
    fail = [0] * n
    trans = [[0] * 4 for _ in range(n)]
    outs = [set() for _ in range(n)]
    from collections import deque
    dq = deque()
    for ci in range(4):
        w = goto[0].get(ALPH[ci], 0)
        trans[0][ci] = w
        if w:
            fail[w] = 0
            dq.append(w)
    while dq:
        v = dq.popleft()
        outs[v] = set(out[v]) | outs[fail[v]]
        for ci in range(4):
            w = goto[v].get(ALPH[ci])
            if w is not None:
                fail[w] = trans[fail[v]][ci]
                trans[v][ci] = w
                dq.append(w)
            else:
                trans[v][ci] = trans[fail[v]][ci]
    outs[0] = set(out[0])
    return trans, [frozenset(o) for o in outs]


def Zword(S, p):
    L = len(S)
    return "".join(S[(p + t) % L] for t in range(L))


def anchor_windows(S, p):
    L = len(S)
    return ["".join(S[(p - j + i) % L] for i in range(16)) for j in range(16)]


def hit_counts(sigma, L, Zi, trans, outs):
    """Integer (noshit, denom_exp): P[no hit at origin sigma] = noshit/60^31.
    31-step DP over t = sigma-15+step; at step>=15 the window starting at
    t-15 completes with origin (t-15)+j; origin sigma iff j = 30-step."""
    n = len(trans)
    dp = [0] * n
    dp[0] = 1
    for step in range(31):
        t = (sigma - 15 + step) % L
        a = Zi[t]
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
    return sum(dp), 31


def joint_counts(s, L, Zi, trans, outs):
    """Integer (both, denom_exp): P[hit at 0 AND hit at s] = both/60^span.
    s is a SIGNED offset in [-30,-1] U [1,30]; scan zpos over
    [min(0,s)-15, max(0,s)+15] (each physical position once since the
    span is < L); the window starting at w = zpos-15 just completed, so
    origin o is hit iff j = o-w is in 0..15 and in outs[nv]."""
    assert s != 0 and abs(s) <= 30
    n = len(trans)
    lo = min(0, s) - 15
    hi = max(0, s) + 15
    dp = [[0] * 4 for _ in range(n)]
    dp[0][0] = 1
    for zpos in range(lo, hi + 1):
        t = zpos % L
        a = Zi[t]
        w = zpos - 15
        ndp = [[0] * 4 for _ in range(n)]
        for v in range(n):
            Tr = trans[v]
            for mask in range(4):
                base = dp[v][mask]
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


def setup_word(S):
    """Returns (L, p, Zi(list of int), trans, outs, W)."""
    from collections import Counter
    L = len(S)
    cnt = Counter(S)
    ones = sorted(a for a in ALPH if cnt.get(a, 0) == 1)
    assert len(ones) == 1, ("word has no unique singleton", cnt)
    p = S.index(ones[0])
    Z = Zword(S, p)
    Zi = [AID[ch] for ch in Z]
    W = anchor_windows(S, p)
    trans, outs = build_ac(W)
    return L, p, Zi, trans, outs, W


def hit_prob_sigma(sigma, L, Zi, trans, outs):
    num, e = hit_counts(sigma, L, Zi, trans, outs)
    return Fr(1) - Fr(num, Fr(60) ** e)


def joint_signed(s, L, Zi, trans, outs):
    num, e = joint_counts(s, L, Zi, trans, outs)
    return Fr(num, Fr(60) ** e)


# ------------------------------------------------- [A] read-model validations
print("== [A] hit/joint DP vs audited family constants")

FAM25 = ("A" * 15 + "C") * 25
FAM25 = FAM25[:7] + "G" + FAM25[8:]
L25, p25, Zi25, TR25, OUT25, W25 = setup_word(FAM25)
check(L25 == 400 and p25 == 7, "[A] family setup L=400 p=7")
check(len(TR25) == 208, "[A] AC has 208 nodes on the family")
check(len(set(W25)) == 16, "[A] 16 distinct anchor windows")

ploc = hit_prob_sigma(0, L25, Zi25, TR25, OUT25)
check(ploc == P_LOC, "[A] p_loc equals the imported fraction")

f0 = hit_prob_sigma(16, L25, Zi25, TR25, OUT25)
check(f0 == Fr(106267889209123588093, 7864320000000000000000),
      "[A] f_0 equals the audited fraction")
f8 = hit_prob_sigma(8, L25, Zi25, TR25, OUT25)
check(f8 == Fr(128640076411044343481, 353894400000000000000000),
      "[A] f_8 equals the audited fraction")
check(hit_prob_sigma(L25 - 8, L25, Zi25, TR25, OUT25) == f8,
      "[A] f(L-8) = f(8) (exceptional pair)")
fe = hit_prob_sigma(16 * 2 + 3, L25, Zi25, TR25, OUT25)
check(fe == Fr(9125497411309781803, 1061683200000000000000000),
      "[A] f_e equals the audited fraction")
# class uniformity far from the defect: all other residue classes equal f_e
for sig in (16 * 3 + 5, 16 * 4 + 11, 16 * 5 + 15, 16 * 6 + 1):
    check(hit_prob_sigma(sig, L25, Zi25, TR25, OUT25) == fe,
          "[A] class uniformity at sigma=%d" % sig)
# near values in the audited range (28 values other than f_8)
f1 = hit_prob_sigma(1, L25, Zi25, TR25, OUT25)
check(f1 == Fr(7917027465499657897, 3185049600000000000000000),
      "[A] f(1) equals the audited fraction")
f2 = hit_prob_sigma(2, L25, Zi25, TR25, OUT25)
check(f2 == Fr(1657772874380554589, 637009920000000000000000),
      "[A] f(2) equals the audited fraction")
for sig in list(range(1, 16)) + list(range(L25 - 15, L25)):
    if sig in (8, L25 - 8):
        continue
    f = hit_prob_sigma(sig, L25, Zi25, TR25, OUT25)
    check(Fr(2485, 10 ** 9) < f < Fr(8479, 10 ** 9),
          "[A] near f(%d) in the audited range" % sig)

# S(25) and T exact
S25sum = sum(hit_prob_sigma(sig, L25, Zi25, TR25, OUT25)
             for sig in range(1, L25))
check(S25sum == Fr(214234406872718773040899, 637009920000000000000000),
      "[A] S(25) equals the audited fraction")
Tsum = sum(hit_prob_sigma(48 + e, L25, Zi25, TR25, OUT25) for e in range(16))
check(Tsum == Fr(185748027952789429603, 13271040000000000000000),
      "[A] T equals the audited fraction")

# joint reflection symmetry J(0,s) = J(0,-s)
for s in (1, 8, 16, 30):
    check(joint_signed(s, L25, Zi25, TR25, OUT25) ==
          joint_signed(-s, L25, Zi25, TR25, OUT25),
          "[A] joint reflection at s=%d" % s)
# far factorisation is the imported independence (I-Z); the DP covers the
# near range only. No placeholder check.
print("[A] done")

# ------------------------------------------------------ [B] R-profile checks
print("== [B] R-profile vs audited values; exact R for candidates")


def r_profile(S, p, W):
    """r_d = sum_j K(W_j^(d), W_j) with W_j^(d) = S[p-j-d .. +16).
    Returns dict d -> Fraction for d in 0..L-1."""
    L = len(S)
    r = {}
    for d in range(L):
        tot = Fr(0)
        for j in range(16):
            w = W[j]
            prod = Fr(1)
            for i in range(16):
                prod *= K(S[(p - j - d + i) % L], w[i])
            tot += prod
        r[d] = tot
    return r


# audited anchors: A^399C and A^398CG at L = 400
SA = "A" * 399 + "C"
pA = 399
WA = anchor_windows(SA, pA)
rA = r_profile(SA, pA, WA)
check(sum(rA[d] for d in range(1, 400)) ==
      Fr(5833547812900836967421, 122880000000000000000),
      "[B] R(A^399C) equals the audited fraction")
check(rA[16] == Fr(15181127029874798299, 122880000000000000000),
      "[B] r_16(A^399C) equals the audited fraction")
SB = "A" * 398 + "C" + "G"
pB = 398
WB = anchor_windows(SB, pB)
rB = r_profile(SB, pB, WB)
check(sum(rB[d] for d in range(1, 400)) ==
      Fr(24792334186858730067289, 6635520000000000000000),
      "[B] R(A^398CG) equals the audited fraction")
print("[B] anchors done")


def word_props(S):
    """SING/c*, primitivity, H^(16)-failure, adjacent runs, run maxima."""
    from collections import Counter
    L = len(S)
    cnt = Counter(S)
    ones = sorted(a for a in ALPH if cnt.get(a, 0) == 1)
    assert len(ones) == 1
    cstar = ones[0]
    p = S.index(cstar)
    # primitivity: no period d|L, d<L
    prim = True
    for d in range(1, L):
        if L % d == 0 and d < L:
            if all(S[i] == S[i % d] for i in range(L)):
                prim = False
    # H^(16): all 16-windows distinct?
    wins = set()
    h16 = True
    for i in range(L):
        w = "".join(S[(i + k) % L] for k in range(16))
        if w in wins:
            h16 = False
            break
        wins.add(w)
    # adjacent runs at p: left run (ending p-1), right run (starting p+1)
    runs = {}
    for a in ALPH:
        if a == cstar:
            continue
        ll = 0
        while S[(p - 1 - ll) % L] == a:
            ll += 1
        rl = 0
        while S[(p + 1 + rl) % L] == a:
            rl += 1
        runs[a] = (ll, rl)
    # maximal run per letter (cyclic)
    maxrun = {}
    for a in ALPH:
        best = 0
        for i in range(L):
            if S[i] == a:
                ln = 0
                while S[(i + ln) % L] == a:
                    ln += 1
                best = max(best, ln)
        maxrun[a] = best
    return dict(cstar=cstar, p=p, prim=prim, h16=h16, runs=runs,
                maxrun=maxrun, counts=dict(cnt))


# ------------------------------------------------------------ [C] F_J pattern DP
print("== [C] F_J DP validations and SPLIT values")


def F_J(Jset, m):
    """Exact F_J(m): P[#J-active positions in a truth-a segment of length m
    is <= 1]. State (run, pendL, found): run = trailing observed-a count
    capped at 15; pendL = a-run length before the pending observed c*
    capped at 15 (-1 = none); found = J-active count capped at 2.
    Integer counts; returns Fraction(count, 60^m)."""
    J = set(Jset)
    # state index: ((run * 17 + (pendL+1)) * 3 + found)
    def idx(run, pend, found):
        return (run * 17 + (pend + 1)) * 3 + min(found, 2)
    N = 16 * 17 * 3
    dp = [0] * N
    dp[idx(0, -1, 0)] = 1
    for pos in range(m):
        ndp = [0] * N
        for run in range(16):
            for pend in range(-1, 16):
                base0 = idx(run, pend, 0)
                b0 = dp[base0]
                b1 = dp[base0 + 1]
                b2 = dp[base0 + 2]
                if b0 == 0 and b1 == 0 and b2 == 0:
                    continue
                # observe a (weight 57): run extends, pending unchanged
                t = idx(min(15, run + 1), pend, 0)
                ndp[t] += 57 * b0
                ndp[t + 1] += 57 * b1
                ndp[t + 2] += 57 * b2
                # observe non-a: first decide the pending c* (if any) with
                # R = run, then set the new pending/run state
                act = 0
                if pend >= 0:
                    for j in J:
                        if pend >= j and run >= 15 - j:
                            act = 1
                            break
                # observe c* (weight 1): new pending run, run resets
                t = idx(0, run, 0)
                if act:
                    ndp[t + 1] += b0
                    ndp[t + 2] += b1 + b2
                else:
                    ndp[t] += b0
                    ndp[t + 1] += b1
                    ndp[t + 2] += b2
                # observe other letter (weight 2): pending cleared, run resets
                t = idx(0, -1, 0)
                if act:
                    ndp[t + 1] += 2 * b0
                    ndp[t + 2] += 2 * (b1 + b2)
                else:
                    ndp[t] += 2 * b0
                    ndp[t + 1] += 2 * b1
                    ndp[t + 2] += 2 * b2
        dp = ndp
    # segment end: decide any pending c* with R = run
    tot_le1 = 0
    for run in range(16):
        for pend in range(-1, 16):
            b0 = dp[idx(run, pend, 0)]
            b1 = dp[idx(run, pend, 0) + 1]
            b2 = dp[idx(run, pend, 0) + 2]
            if pend >= 0:
                act = 0
                for j in J:
                    if pend >= j and run >= 15 - j:
                        act = 1
                        break
                if act:
                    tot_le1 += b0
                else:
                    tot_le1 += b0 + b1
            else:
                tot_le1 += b0 + b1
    return Fr(tot_le1, Fr(60) ** m)


F15 = lambda m: F_J({15}, m)      # one-sided endpoint pattern
FCLEAN = lambda m: F_J(set(range(16)), m)  # clean neighbourhood

check(F_J({15}, 291) > Fr(1, 3) >= F_J({15}, 292),
      "[C] F(291) > 1/3 >= F(292)")
check(F_J({15}, 195) ** 2 > Fr(1, 3) >= F_J({15}, 196) ** 2,
      "[C] F(195)^2 > 1/3 >= F(196)^2")
check(FCLEAN(168) > Fr(1, 3) >= FCLEAN(169),
      "[C] Fclean(168) > 1/3 >= Fclean(169)")
check(F_J({15}, 80) ** 2 > Fr(1, 3),
      "[C] F(80)^2 > 1/3")
check(FCLEAN(110) ** 2 > Fr(1, 3) >= FCLEAN(111) ** 2,
      "[C] Fclean(110)^2 > 1/3 >= Fclean(111)^2")
print("[C] validations done")


# ------------------------------------------------- [D] candidates: membership
print("== [D] RES' membership and statistics for candidates")

CANDS = {
    "R4030": "A" * 40 + "C" + "G" * 30 + "T" * 329,
    "R4050": "A" * 40 + "C" + "G" * 50 + "T" * 309,
    "R6030": "A" * 60 + "C" + "G" * 30 + "T" * 309,
    "R6050": "A" * 60 + "C" + "G" * 50 + "T" * 289,
    "R8030": "A" * 80 + "C" + "G" * 30 + "T" * 289,
    "X8050": "A" * 80 + "C" + "G" * 50 + "T" * 269,
    "X6080": "A" * 60 + "C" + "G" * 80 + "T" * 259,
    "X10030": "A" * 100 + "C" + "G" * 30 + "T" * 269,
    "XGEN": "A" * 80 + "C" + "G" * 80 + "T" * 239,
}
for _name, _S in CANDS.items():
    check(len(_S) == 400, "[D] %s has length 400" % _name)

F292 = F_J({15}, 292)
F291 = F_J({15}, 291)
M150 = 292  # least m with F_{15}(m) <= 1/3, by F(291) > 1/3 >= F(292)


def res_membership(name, S):
    """Exact RES' membership checks. Returns dict of exact facts."""
    L, p, Zi, trans, outs, W = setup_word(S)
    props = word_props(S)
    a = len(S) - len(S.lstrip("A"))
    check(props["cstar"] == "C" and p == a and L == 400,
          "[D] %s c*=C at p=%d" % (name, a))
    check(props["prim"], "[D] %s primitive" % name)
    check(not props["h16"], "[D] %s outside H^(16)" % name)
    check(props["counts"] == {"A": a, "C": 1, "G": props["counts"].get("G"),
                              "T": props["counts"].get("T")},
          "[D] %s letter counts" % name)
    # R budget status (recorded; classification happens in [E])
    r = r_profile(S, p, W)
    R = sum(r[d] for d in range(1, L))
    print("[D] %s R = %.6f %s 3/8" % (name, float(R),
                                      ">" if R > Fr(3, 8) else "<="))
    # ARC fails: (A:(15,0)), (G:(0,15)) need maxrun < 292; T vacuous.
    # runs[] stores raw runs; alpha/beta cap at 15.
    cap = lambda x: min(15, x)
    check(tuple(map(cap, props["runs"]["A"])) == (15, 0),
          "[D] %s A-adjacency (15,0)" % name)
    check(tuple(map(cap, props["runs"]["G"])) == (0, 15),
          "[D] %s G-adjacency (0,15)" % name)
    check(props["maxrun"]["A"] < M150 and props["maxrun"]["G"] < M150,
          "[D] %s runs below M(15,0)=M(0,15)=292" % name)
    # SPLITF' premise + failure via longest runs
    check(W[15] == "A" * 15 + "C", "[D] %s W_15 = A^15C" % name)
    check(W[0] == "C" + "G" * 15, "[D] %s W_0 = CG^15" % name)
    Fa = F_J({15}, props["maxrun"]["A"])
    Fg = F_J({15}, props["maxrun"]["G"])
    check(Fa * Fg > Fr(1, 3),
          "[D] %s F(maxA)F(maxG) > 1/3 (%.6f)" % (name, float(Fa * Fg)))
    # SPLITCLEAN' vacuous: no letter has capped alpha=beta=15
    check(not any((min(15, props["runs"][z][0]), min(15, props["runs"][z][1])) == (15, 15)
                  for z in "AGT"),
          "[D] %s SPLITCLEAN' premise vacuous" % name)
    return dict(L=L, p=p, Zi=Zi, trans=trans, outs=outs, W=W, props=props,
                R=R, Rbig=(R > Fr(3, 8)), Fa=Fa, Fg=Fg)


INFO = {}
INFO["FAM25"] = dict(L=400, p=7, Zi=Zi25, trans=TR25, outs=OUT25, W=W25,
                     R=None)
for _name, _S in CANDS.items():
    INFO[_name] = res_membership(_name, _S)
print("[D] membership done")


# ------------------------------------------------- [D2] per-word statistics
print("== [D2] S_sum, Phi, Sig0, P0lower, union per word")


def word_stats(name, inf):
    L, Zi, trans, outs = inf["L"], inf["Zi"], inf["trans"], inf["outs"]
    f = {}
    for sig in range(1, L):
        num, e = hit_counts(sig, L, Zi, trans, outs)
        f[sig] = Fr(1) - Fr(num, Fr(60) ** e)
    S_sum = sum(f.values())
    S_near = sum(f[sig] for sig in range(1, L) if min(sig, L - sig) <= 30)
    S_far = S_sum - S_near
    J_near = Fr(0)
    for s in list(range(1, 31)) + list(range(-30, 0)):
        num, e = joint_counts(s, L, Zi, trans, outs)
        J_near += Fr(num, Fr(60) ** e)
    Sig0 = J_near + P_LOC * S_far
    P0l = P_LOC - Sig0
    Phi = P_LOC - S_sum - Fr(1, 10)
    print("[D2] %s S_sum=%.6f S_near=%.6f S_far=%.6f J_near=%.6f Sig0=%.6f P0l=%.6f Phi=%+.6f"
          % (name, float(S_sum), float(S_near), float(S_far), float(J_near),
             float(Sig0), float(P0l), float(Phi)))
    return dict(S_sum=S_sum, S_near=S_near, S_far=S_far, J_near=J_near,
                Sig0=Sig0, P0l=P0l, Phi=Phi)


STATS = {}
STATS["FAM25"] = word_stats("FAM25", INFO["FAM25"])
check(abs(float(STATS["FAM25"]["Sig0"]) - 0.259392) < 5e-7,
      "[D2] family Sig0 rounds to the audited 0.259392")
check(abs(float(STATS["FAM25"]["S_sum"]) - 0.336313) < 5e-7,
      "[D2] family S_sum rounds to the audited 0.336313")
for _name in CANDS:
    STATS[_name] = word_stats(_name, INFO[_name])
print("[D2] stats done")


# ------------------------------------------------- [E] union, coupling, verdicts
print("== [E] union conditions, coupling instances, verdicts")

U3_RHS_LO = LN400_LO + 6 * LN2_LO
U3_RHS_HI = LN400_HI + 6 * LN2_HI


def union_holds_u3(Phi):
    """Exact check of 2L(u+2)Phi^2 >= lnL + (u+3)ln2 at L=400, u=3,
    i.e. 4000 Phi^2 >= ln400 + 6 ln2, using upper log bounds."""
    return Fr(4000) * Phi * Phi >= U3_RHS_HI


# family control certifies the union arithmetic shape (Phi big)
check(union_holds_u3(STATS["FAM25"]["Phi"]), "[E] family union at u=3")
for _name in ("R4050", "R6030", "R6050", "R8030"):
    check(union_holds_u3(STATS[_name]["Phi"]),
          "[E] %s union at u=3 (Phi=%.6f)" % (_name, float(STATS[_name]["Phi"])))
# the two Phi>0 obstruction-free words have Phi<=0: union moot
for _name in ("X8050", "X6080", "X10030", "XGEN"):
    check(STATS[_name]["Phi"] <= 0, "[E] %s Phi <= 0 exact" % _name)

# dominance door: R4030 S_sum <= family S_sum (same L)
check(STATS["R4030"]["S_sum"] <= STATS["FAM25"]["S_sum"],
      "[E] R4030 S_sum <= family S_sum (dominance)")

# coupling instances: P0l > 1/3 forces S_far below the exact bound
for _name in ("FAM25", "R4030", "R4050", "R6030", "R6050", "R8030"):
    st = STATS[_name]
    check(st["P0l"] > Fr(1, 3), "[E] %s gate fails: P0l > 1/3" % _name)
    check(st["S_far"] < (P_LOC - Fr(1, 3) - st["J_near"]) / P_LOC,
          "[E] %s coupling: S_far below the exact bound" % _name)
    check(st["S_far"] < Fr(5673, 10 ** 4),
          "[E] %s S_far < 0.5673" % _name)

# obstruction verdicts: majority margin absent AND gate undecidable
for _name in ("X8050", "X6080", "X10030", "XGEN"):
    st = STATS[_name]
    inf = INFO[_name]
    check(st["P0l"] <= Fr(1, 3), "[E] %s gate undecided: P0l <= 1/3" % _name)
    S1 = st["S_sum"] - st["Sig0"]
    Pupper = P_LOC + S1
    check(Pupper > Fr(1, 3),
          "[E] %s best proved P-upper > 1/3 (%.6f)" % (_name, float(Pupper)))
    check(inf["Rbig"], "[E] %s R > 3/8 (in RES')" % _name)
print("[E] verdicts done")


# ------------------------------------------------- [F] note text and gap map
print("== [F] note text and gap map")
import pathlib
NOTE = pathlib.Path(__file__).with_name("x10-o5-res2-506.md")
MAP = pathlib.Path(__file__).with_name("m2-gap-map-506.md")
check(NOTE.exists(), "[F] note x10-o5-res2-506.md exists")
check(MAP.exists(), "[F] gap map exists")
if NOTE.exists():
    _t = NOTE.read_text()
    check("O5 stays **OPEN**" in _t, "[F] note keeps O5 OPEN")
    check("verify_506_x10_o5_res2.py" in _t, "[F] note cites its verifier")
    check("RES''" in _t, "[F] note defines RES''")
if MAP.exists():
    _m = MAP.read_text()
    check("x10-o5-res2-506.md" in _m, "[F] gap map cites the res2 note")
    check("O5 stays **OPEN**" in _m, "[F] gap map keeps O5 OPEN")

print()
print("%d checks, %d failed" % (CHECKS, len(FAILS)))
if not FAILS:
    print("OK")
else:
    sys.exit(1)
