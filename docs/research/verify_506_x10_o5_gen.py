#!/usr/bin/env python3
"""Exact verifier for x10-o5-gen-506.md (#506 milestone 2, exactly eps=1/20).

Standard library and fractions.Fraction only in the exact blocks [A]-[F];
no randomness and no floating point in any exact decision. Block [G] is a
seeded Monte Carlo sanity block (evidence only; no claim depends on it).

Checks:
 [A] the J-active DP (FJ) thresholds M(alpha,beta) for all 136 intervals,
     the tail values F(291)>1/3>=F(292), Fclean(168)>1/3>=Fclean(169),
     the F split threshold 196 and the Fclean split threshold 111, and
     generalised small-window brute-force cross-checks of the DP;
 [B] the split products F(199)F(200)<=1/3, F(80)^2>1/3, Fclean(130)^2<=1/3;
 [C] the R<=3/8 majority arithmetic (p_loc>77/100, margin>13/200, ln2<7/10
     by an exact atanh series bound, base case and step inequalities);
 [D] exact profiles (R by two routes, membership, runs, clean patterns,
     adjacent runs, class conditions) of the six displayed L=400 words,
     and the uniform lower bounds 169*lambda>3/8 and 384*lambda>3/8;
 [E] a scaled exhaustive two-arc factorisation toy in Z coordinates;
 [F] note-text and gap-map checks;
 [G] seeded Monte Carlo located fractions (evidence only).
"""
import sys
from fractions import Fraction
from itertools import product
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKS = 0
FAILURES = []

def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(msg)
        print("FAIL:", msg)
    return cond

THIRD = Fraction(1, 3)

# ---------- [A] J-active DP ----------
def FJ_values(J, mmax, K=16):
    """P[#J-active Qs <= 1] in a truth-a segment of length m<=mmax.

    Window length K; offsets J subset of 0..K-1. Categories per position:
    a (weight 57), c* (weight 1), other (weight 2), over 60. State
    (run, pendL, found): run = trailing a-count capped at K-1, pendL = the
    a-run length before the pending c* (capped at K-1, -1 = none), found =
    J-active count capped at 2 (2 is an absorbing sink).
    """
    Jset = set(J)
    cap = K - 1
    act = [[any(L >= j and R >= (K - 1 - j) for j in Jset)
            for R in range(K)] for L in range(K)]
    states = {(0, -1, 0): 1}
    out = [Fraction(1)]
    for _pos in range(mmax):
        nxt = {}
        for (run, pend, found), w in states.items():
            if found == 2:
                nxt[(0, -1, 2)] = nxt.get((0, -1, 2), 0) + w * 60
                continue
            key = (run + 1 if run < cap else cap, pend, found)
            nxt[key] = nxt.get(key, 0) + w * 57
            nf = found + (1 if (pend >= 0 and act[pend][run]) else 0)
            if nf >= 2:
                nxt[(0, -1, 2)] = nxt.get((0, -1, 2), 0) + w * 3
            else:
                key = (0, run, nf)
                nxt[key] = nxt.get(key, 0) + w
                key = (0, -1, nf)
                nxt[key] = nxt.get(key, 0) + w * 2
        states = nxt
        ok = 0
        for (run, pend, found), w in states.items():
            if found == 2:
                continue
            if pend >= 0 and act[pend][run] and found + 1 >= 2:
                continue
            ok += w
        out.append(Fraction(ok, 60 ** (_pos + 1)))
    return out

def brute_J(J, m, K):
    Jset = set(J)
    ok = 0
    for seq in product('AQB', repeat=m):
        w = 1
        for c in seq:
            w *= {'A': 57, 'Q': 1, 'B': 2}[c]
        act = 0
        for q, c in enumerate(seq):
            if c != 'Q':
                continue
            good = False
            for j in Jset:
                s = q - j
                if s < 0 or s + K - 1 >= m:
                    continue
                if all(seq[s + t] == 'A' or t == j for t in range(K)):
                    good = True
                    break
            if good:
                act += 1
        if act <= 1:
            ok += w
    return Fraction(ok, 60 ** m)

# M(alpha,beta) table: alpha = min(15,left a-run), beta = min(15,right a-run),
# J = [15-beta, alpha]. Rows alpha=0..15, entries for beta with alpha+beta>=15
# in increasing beta order offset: stored as dict (alpha,beta)->M.
M_TABLE = {
 (0,15):292,
 (1,14):293,(1,15):278,
 (2,13):295,(2,14):279,(2,15):265,
 (3,12):296,(3,13):281,(3,14):267,(3,15):254,
 (4,11):298,(4,12):282,(4,13):268,(4,14):256,(4,15):244,
 (5,10):299,(5,11):284,(5,12):270,(5,13):257,(5,14):245,(5,15):234,
 (6,9):301,(6,10):286,(6,11):272,(6,12):259,(6,13):247,(6,14):236,(6,15):226,
 (7,8):303,(7,9):287,(7,10):273,(7,11):260,(7,12):248,(7,13):237,(7,14):227,(7,15):218,
 (8,7):303,(8,8):289,(8,9):275,(8,10):262,(8,11):250,(8,12):239,(8,13):229,(8,14):219,(8,15):211,
 (9,6):301,(9,7):287,(9,8):275,(9,9):263,(9,10):251,(9,11):240,(9,12):230,(9,13):221,(9,14):212,(9,15):204,
 (10,5):299,(10,6):286,(10,7):273,(10,8):262,(10,9):251,(10,10):241,(10,11):231,(10,12):222,(10,13):213,(10,14):205,(10,15):197,
 (11,4):298,(11,5):284,(11,6):272,(11,7):260,(11,8):250,(11,9):240,(11,10):231,(11,11):223,(11,12):214,(11,13):206,(11,14):198,(11,15):191,
 (12,3):296,(12,4):282,(12,5):270,(12,6):259,(12,7):248,(12,8):239,(12,9):230,(12,10):222,(12,11):214,(12,12):206,(12,13):199,(12,14):192,(12,15):185,
 (13,2):295,(13,3):281,(13,4):268,(13,5):257,(13,6):247,(13,7):237,(13,8):229,(13,9):221,(13,10):213,(13,11):206,(13,12):199,(13,13):192,(13,14):185,(13,15):179,
 (14,1):293,(14,2):279,(14,3):267,(14,4):256,(14,5):245,(14,6):236,(14,7):227,(14,8):219,(14,9):212,(14,10):205,(14,11):198,(14,12):192,(14,13):185,(14,14):180,(14,15):174,
 (15,0):292,(15,1):278,(15,2):265,(15,3):254,(15,4):244,(15,5):234,(15,6):226,(15,7):218,(15,8):211,(15,9):204,(15,10):197,(15,11):191,(15,12):185,(15,13):179,(15,14):174,(15,15):169,
}

_cache = {}
def FJ_cached(J):
    key = tuple(J)
    if key not in _cache:
        _cache[key] = FJ_values(list(J), 400)
    return _cache[key]

F_vals = FJ_cached([15])
Fclean_vals = FJ_cached(list(range(16)))

check(F_vals[291] > THIRD, "F291>1/3")
check(F_vals[292] <= THIRD, "F292<=1/3")
check(Fclean_vals[168] > THIRD, "Fclean168>1/3")
check(Fclean_vals[169] <= THIRD, "Fclean169<=1/3")
check(F_vals[195] ** 2 > THIRD, "F195^2>1/3")
check(F_vals[196] ** 2 <= THIRD, "F196^2<=1/3")
check(Fclean_vals[110] ** 2 > THIRD, "Fclean110^2>1/3")
check(Fclean_vals[111] ** 2 <= THIRD, "Fclean111^2<=1/3")
# strict decrease samples (monotonicity is proved by coupling in the note;
# these are instances)
_mono = all(F_vals[m] > F_vals[m + 1] for m in (100, 200, 291, 350))
check(_mono, "F strictly decreasing on samples")
_mono2 = all(Fclean_vals[m] > Fclean_vals[m + 1] for m in (100, 168, 200))
check(_mono2, "Fclean strictly decreasing on samples")

for (alpha, beta), M in sorted(M_TABLE.items()):
    lo, hi = 15 - beta, alpha
    vals = FJ_cached(list(range(lo, hi + 1)))
    check(vals[M] <= THIRD, f"M({alpha},{beta})={M} gives <=1/3")
    check(vals[M - 1] > THIRD, f"M({alpha},{beta})={M} minimal (M-1 gives >1/3)")
check(len(M_TABLE) == 136, "136 (alpha,beta) pairs")

for K, J, mmax in [(2, [1], 8), (3, [2], 9), (3, [0, 1, 2], 9), (3, [1, 2], 9),
                   (4, [3], 9), (4, [0, 1, 2, 3], 9), (4, [1, 3], 8)]:
    vals = FJ_values(J, mmax, K)
    for m in range(4, mmax + 1):
        check(vals[m] == brute_J(J, m, K), f"FJ brute K={K} J={J} m={m}")

# ---------- [B] split products ----------
check(F_vals[199] * F_vals[200] <= THIRD, "F199*F200<=1/3")
check(F_vals[80] ** 2 > THIRD, "F80^2>1/3")
check(Fclean_vals[130] ** 2 <= THIRD, "Fclean130^2<=1/3")
check(F_vals[180] * F_vals[220] <= THIRD, "F180*F220<=1/3")

# ---------- [C] R<=3/8 arithmetic ----------
p_loc = Fraction(2019089894973348173767, 2621440000000000000000)
check(p_loc > Fraction(77, 100), "p_loc>77/100")
margin38 = 2 * p_loc - 1 - Fraction(3, 8) - Fraction(1, 10)
check(margin38 > Fraction(13, 200), "margin(3/8)>13/200")
m0 = Fraction(13, 200)
# ln2 < 7/10 by atanh series: ln2 = 2*atanh(1/3), tail bound geometric
_x = Fraction(1, 3)
_partial = sum(_x ** (2 * i + 1) / (2 * i + 1) for i in range(8))
_tail = _x ** 17 / (17 * (1 - _x * _x))
check(2 * (_partial + _tail) < Fraction(7, 10), "ln2<7/10 (atanh bound)")
check(2 * 400 * 5 * m0 * m0 > 17 * Fraction(7, 10), "base exponent at (400,3)")
check(2 * 5 * m0 * m0 > Fraction(1, 400), "L-step coefficient")
check(2 * 400 * m0 * m0 > Fraction(7, 10), "u-step coefficient")

# ---------- [D] profiles ----------
K_BY_DIST = [Fraction(19 ** (16 - d), 20 ** (16 - d) * 60 ** d) for d in range(17)]
def hammingK(e, w):
    return K_BY_DIST[sum(1 for a, b in zip(e, w) if a != b)]

def profile(S):
    L = len(S)
    cnt = Counter(S)
    singles = [a for a in 'ACGT' if cnt[a] == 1]
    cstar = min(singles)
    p = S.index(cstar)
    prim = all(S[i:] + S[:i] != S for i in range(1, L))
    wins_list = [''.join(S[(i + t) % L] for t in range(16)) for i in range(L)]
    notH16 = len(set(wins_list)) < L
    W = [''.join(S[(p - j + t) % L] for t in range(16)) for j in range(16)]
    R = Fraction(0)
    for dd in range(1, L):
        for j in range(16):
            e = ''.join(S[(p - j - dd + t) % L] for t in range(16))
            R += hammingK(e, W[j])
    R2 = Fraction(0)
    for j in range(16):
        R2 += sum(hammingK(e, W[j]) for e in wins_list) - K_BY_DIST[0]
    maxrun = {}
    for a in 'ACGT':
        best = cur = 0
        for ch in S + S:
            cur = cur + 1 if ch == a else 0
            best = max(best, cur)
        maxrun[a] = min(best, L)
    clean = [(a, j) for a in 'ACGT' if a != cstar for j in range(16)
             if W[j] == a * j + cstar + a * (15 - j)]
    def adj(step, a):
        n = 0
        i = p + step
        while S[i % L] == a and n < L:
            n += 1
            i += step
        return n
    left = {a: adj(-1, a) for a in 'ACGT'}
    right = {a: adj(1, a) for a in 'ACGT'}
    return dict(L=L, cnt=cnt, cstar=cstar, p=p, prim=prim, notH16=notH16,
                W=W, R=R, R2=R2, maxrun=maxrun, clean=clean, left=left, right=right)

def arc_holds(pr):
    """ARC condition for letter a: alpha+beta>=15 and maxrun[a]>=M(alpha,beta)."""
    out = {}
    for a in 'ACGT':
        if a == pr['cstar']:
            continue
        alpha = min(15, pr['left'][a]); beta = min(15, pr['right'][a])
        if alpha + beta >= 15:
            out[a] = pr['maxrun'][a] >= M_TABLE[(alpha, beta)]
        else:
            out[a] = False
    return out

def splitF_holds(pr):
    W = pr['W']; cstar = pr['cstar']
    for a1 in 'ACGT':
        if a1 == cstar or pr['left'][a1] < 15 or W[15] != a1 * 15 + cstar:
            continue
        for a2 in 'ACGT':
            if a2 == cstar or pr['right'][a2] < 15 or W[0] != cstar + a2 * 15:
                continue
            if F_vals[pr['left'][a1]] * F_vals[pr['right'][a2]] <= THIRD:
                return True
    return False

def splitClean_holds(pr):
    for a in 'ACGT':
        if a == pr['cstar']:
            continue
        if min(15, pr['left'][a]) == 15 and min(15, pr['right'][a]) == 15:
            if Fclean_vals[pr['left'][a]] * Fclean_vals[pr['right'][a]] <= THIRD:
                return True
    return False

WORDS = {
    'ARCclean': 'C' + 'A' * 170 + 'G' + 'A' * 228,
    'SPLITCLEAN130': 'A' * 130 + 'C' + 'A' * 130 + 'G' + 'T' * 138,
    'ARCinter': 'A' * 10 + 'C' + 'A' * 15 + 'G' + 'A' * 197 + 'T' * 176,
    'SPLITF199': 'A' * 199 + 'C' + 'G' * 200,
    'PER': ''.join(list(('A' * 15 + 'C') * 25)[:7] + ['G'] + list(('A' * 15 + 'C') * 25)[8:]),
    'RUNS80': 'A' * 80 + 'C' + 'G' * 80 + 'T' * 239,
}
prs = {}
for name, S in WORDS.items():
    pr = profile(S)
    prs[name] = pr
    check(len(S) == 400, f"{name} L=400")
    check(pr['prim'], f"{name} primitive")
    check(pr['notH16'], f"{name} not in H^16")
    check(pr['R'] == pr['R2'], f"{name} R two routes agree")
    check(pr['R'] > Fraction(3, 8), f"{name} R>3/8")

pr = prs['ARCclean']
check(pr['cstar'] == 'C' and pr['left']['A'] == 228 and pr['right']['A'] == 170, "ARCclean adjacent A runs")
check(pr['maxrun']['A'] == 228 and M_TABLE[(15, 15)] == 169, "ARCclean run>=169, TAIL fails (<292)")
check(arc_holds(pr)['A'], "ARCclean ARC holds for A")
check(all(pr['maxrun'][a] < 292 for a in 'ACGT'), "ARCclean no 292-run (TAIL inapplicable)")

pr = prs['SPLITCLEAN130']
check(pr['cstar'] == 'C' and pr['left']['A'] == 130 and pr['right']['A'] == 130, "SPLITCLEAN adjacent 130/130")
check(pr['maxrun']['A'] == 130 < 169, "SPLITCLEAN maxrun<169 (ARC fails)")
check(splitClean_holds(pr), "SPLITCLEAN130 split-clean holds")
check(not arc_holds(pr)['A'], "SPLITCLEAN130 ARC fails for A")

pr = prs['ARCinter']
check(pr['cstar'] == 'C' and pr['left']['A'] == 10 and pr['right']['A'] == 15, "ARCinter alpha=10 beta=15")
check(pr['maxrun']['A'] == 197 and M_TABLE[(10, 15)] == 197, "ARCinter run=197=M(10,15)")
check(arc_holds(pr)['A'], "ARCinter ARC holds for A")
check(pr['left']['A'] < 15, "ARCinter TAIL premise (A^15 before) fails")

pr = prs['SPLITF199']
check(pr['cstar'] == 'C' and pr['left']['A'] == 199 and pr['right']['G'] == 200, "SPLITF199 adjacent runs")
check(splitF_holds(pr), "SPLITF199 split-F holds")
check(not any(arc_holds(pr).values()), "SPLITF199 ARC fails for every letter")
check(pr['W'][15] == 'A' * 15 + 'C' and pr['W'][0] == 'C' + 'G' * 15, "SPLITF199 endpoint patterns")

pr = prs['PER']
check(pr['cstar'] == 'G' and pr['p'] == 7, "PER c*=G at 7")
check(pr['clean'] == [], "PER no clean pattern for any (a,j)")
check(pr['left']['A'] == 7 and pr['right']['A'] == 7, "PER adjacent A runs 7/7 (alpha+beta=14<15)")
check(pr['maxrun']['A'] == 15, "PER max A run 15")
check(not any(arc_holds(pr).values()), "PER ARC fails for every letter")
check(not splitF_holds(pr), "PER split-F premise/product fails")
check(not splitClean_holds(pr), "PER split-clean fails")
check(pr['R'] > Fraction(3, 8), "PER R>3/8")

pr = prs['RUNS80']
check(not any(arc_holds(pr).values()), "RUNS80 ARC fails for every letter")
check(not splitF_holds(pr), "RUNS80 split-F product fails")
check(not splitClean_holds(pr), "RUNS80 split-clean fails")

lam = K_BY_DIST[1]
check(169 * lam > Fraction(3, 8), "169*lambda>3/8")
check(384 * lam > Fraction(3, 8), "384*lambda>3/8")

# ---------- [E] two-arc factorisation toy (generalised K=3) ----------
def arc_count_dist(J, m, K):
    vals = FJ_values(J, m, K)
    return vals[m]
# enumerate combined category sequences for two arcs of length 5, K=3, J={2}:
_num = 0
_den = 60 ** 10
for seq in product('AQB', repeat=10):
    w = 1
    for c in seq:
        w *= {'A': 57, 'Q': 1, 'B': 2}[c]
    # count occurrences of pattern AAQ wholly inside each arc
    def occ(seg):
        return sum(1 for s in range(len(seg) - 2) if seg[s:s+3] == ('A', 'A', 'Q'))
    if occ(seq[:5]) <= 1 and occ(seq[5:]) <= 1:
        _num += w
check(Fraction(_num, _den) == arc_count_dist([2], 5, 3) ** 2, "two-arc factorisation toy K=3")

# ---------- [F] note text ----------
note = (HERE / 'x10-o5-gen-506.md').read_text()
for needle in ['Fclean(169)', 'M(10,15)', 'R <= 3/8', 'SPLITF', 'RES', 'OPEN',
               '169', '292', 'verify_506_x10_o5_gen.py']:
    check(needle in note, f"note contains {needle!r}")
gap = (HERE / 'm2-gap-map-506.md').read_text()
check('x10-o5-gen-506.md' in gap, "gap map cites gen note")
o5idx = gap.find('### O5.')
o5end = gap.find('### O6.', o5idx)
check('OPEN' in gap[o5idx:o5end], "O5 entry still OPEN")

# ---------- [G] seeded Monte Carlo (evidence only) ----------
import random
def mc_P(S, N, seed):
    L = len(S)
    cnt = Counter(S)
    cstar = min(a for a in 'ACGT' if cnt[a] == 1)
    p = S.index(cstar)
    truth = [S[(p + t) % L] for t in range(L)]
    Wp = [''.join(S[(p - j + t) % L] for t in range(16)) for j in range(16)]
    rng = random.Random(seed)
    loc = 0
    others = {a: [b for b in 'ACGT' if b != a] for a in 'ACGT'}
    for _ in range(N):
        obs = []
        for a in truth:
            if rng.random() < 0.95:
                obs.append(a)
            else:
                obs.append(others[a][int(rng.random() * 3)])
        s = ''.join(obs)
        ss = s + s[:15]
        origins = set()
        for j, w in enumerate(Wp):
            start = 0
            while True:
                t = ss.find(w, start)
                if t < 0 or t >= L:
                    break
                origins.add((t + j) % L)
                start = t + 1
        if len(origins) == 1:
            loc += 1
    return loc / N

pmc = mc_P(WORDS['PER'], 8000, 12345)
print(f"[G] MC (evidence only) PER located fraction ~ {pmc:.4f} (N=8000, seed 12345)")
check(0.5 < pmc < 0.7, "MC PER located fraction in (0.5,0.7) (evidence only)")

print(f"{CHECKS} checks, {len(FAILURES)} failed")
sys.exit(1 if FAILURES else 0)
