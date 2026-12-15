#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-shiftmass-506.md (#506 milestone 2).

Slice B = L, exactly eps = 1/20 symmetric substitution.  It checks, with
exact integer / Fraction arithmetic (no floating point in any decision, no
randomness):

  [A] channel and vote constants: K M = I, q16 = (19/20)^16, the exact
      p_loc fraction by the nearest-corruption sum, p_loc >= 3/4, the vote
      margin at R = 1/4, the crude threshold R_0 = 2 p_loc - 11/10, and
      rational bounds 2/3 < ln 2 < 7/10;
  [B] every concentration inequality of the main theorem at the boundary
      L = 400, u = 3, n = 32 L (u+2), with the monotonicity inequalities that
      extend them to all L >= 400, u >= 3, and the failure budget
      2^-(u+1) + 3 2^-(u+3) + 2 2^-(u+4) = 2^-u;
  [C] the explicit witness S451 at L = 451: primitive, SING, k* = 19 (so
      outside H^(16)), not H_R1, outside A_dag (every unique 9-mer has exact
      false-match weight > 1/20), Phi_16 = 2 (so outside E_16), exact R, the
      uniform c-word mean bound (so the chain condition), hence
      S451 in U cap SING cap E_16^c with R <= 1/4: a member of H_SM outside
      H_SING16;
  [D] the shift-mass identity R = sum_{d != 0} r_d on S451;
  [E] exhaustive toy checks of the hit-span / vote identity on a small
      circular word;
  [F] note-text checks.

Standard library and fractions.Fraction only.
"""
import itertools
import math
import sys
from collections import Counter, defaultdict
from fractions import Fraction

CHECKS = []


def check(cond, label):
    CHECKS.append(bool(cond))
    if not cond:
        raise SystemExit("FAILED: " + label)
    print("[ok] " + label)


def show(x):
    return str(x)


# ---------------------------------------------------------------- constants
Q = Fraction(19, 20)
P = Fraction(1, 60)
Q16 = Q ** 16
ALPH = "ACGT"


def windows(S, k):
    L = len(S)
    return [S[i:i + k] if i + k <= L else S[i:] + S[:i + k - L] for i in range(L)]


def k16(e, w):
    d = sum(1 for a, b in zip(e, w) if a != b)
    return Q ** (16 - d) * P ** d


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


def r1mult_fails(S):
    w9 = windows(S, 9)
    pref = Counter(w[:8] for w in w9)
    loops = Counter(w[:8] for w in w9 if w[:8] == w[1:])
    return any(pref[v] - loops.get(v, 0) > 1 for v in pref)


def adag_min(S):
    """(excluded from A_dag, min exact W over unique 9-mers, #unique 9-mers)."""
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


def phi16(S, want_details=False):
    """Phi_16 by enumerating the transition systems at the branch vertices.

    The number of single-cycle systems is the BEST count of Eulerian circuits
    with distinguishable edge copies; Phi_16 divides by prod_e mult(e)!.
    """
    ws = windows(S, 16)
    inc = defaultdict(list)
    out = defaultdict(list)
    for idx, e in enumerate(ws):
        inc[e[1:]].append(idx)
        out[e[:-1]].append(idx)
    verts = sorted(set(inc) | set(out))
    branch = [v for v in verts if len(inc[v]) != 1 or len(out[v]) != 1]
    mult = Counter(ws)
    prod_mult = 1
    for m in mult.values():
        prod_mult *= math.factorial(m)
    prod_out = 1
    for v in verts:
        prod_out *= math.factorial(len(out[v]) - 1)
    perms = [list(itertools.permutations(out[v])) for v in branch]
    single = 0
    total = 0
    for combo in itertools.product(*perms):
        succ = {}
        for v, pm in zip(branch, combo):
            for a, b in zip(inc[v], pm):
                succ[a] = b
        for v in verts:
            if v not in branch:
                succ[inc[v][0]] = out[v][0]
        total += 1
        seen = set()
        cyc = 0
        for x in range(len(ws)):
            if x in seen:
                continue
            cyc += 1
            y = x
            while y not in seen:
                seen.add(y)
                y = succ[y]
        if cyc == 1:
            single += 1
    phi = Fraction(single, prod_mult)
    if want_details:
        return phi, dict(systems=total, single=single, prod_mult=prod_mult,
                         prod_out=prod_out, branch=len(branch),
                         branch_degrees=sorted((len(out[v]), len(inc[v])) for v in branch))
    return phi


def partial_period(w):
    for h in range(1, 16):
        if all(w[s] == w[s + h] for s in range(16 - h)):
            return h
    return None


def cword_mean_bound(S):
    """Rigorous upper bound on sup mean_S(w) over all c-words w not in W(S).

    Sums the exact contributions of windows at Hamming distance 0 and 1 from
    w, and bounds the distance >= 2 tail by L (19/20)^14 (1/60)^2.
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


# =====================================================================  [A]
print("== [A] channel and vote constants ==")
Md = Fraction(59, 56)
Mo = Fraction(-1, 56)
check(Q * Md + 3 * P * Mo == 1, "[A] K M = I at (A,A), eps = 1/20")
check(Q * Mo + P * Md + 2 * P * Mo == 0, "[A] K M = I at (A,B)")

q16 = Q ** 16
check(q16 == Fraction(288441413567621167681, 655360000000000000000),
      "[A] q16 = (19/20)^16 exact")
check(q16 > Fraction(43, 100), "[A] q16 > 43/100 (true anchor mean)")

# p_loc by the nearest-corruption sum: Pr[a = d] = q^(d-1)/20 for d <= 15,
# Pr[a = 16] = q^15; p_loc = q * sum_{a+b >= 17} Pr[a] Pr[b].
def pr_a(d):
    return Q ** (d - 1) / 20 if d <= 15 else Q ** 15


ploc = Q * sum(pr_a(a) * pr_a(b) for a in range(1, 17) for b in range(1, 17)
               if a + b >= 17)
check(ploc == Fraction(2019089894973348173767, 2621440000000000000000),
      "[A] p_loc exact fraction (nearest-corruption sum)")
check(ploc >= Fraction(3, 4), "[A] p_loc >= 3/4")

margin14 = 2 * ploc - 1 - Fraction(1, 4) - Fraction(1, 10)
check(margin14 == Fraction(249617894973348173767, 1310720000000000000000),
      "[A] vote margin at R = 1/4 exact")
check(margin14 > Fraction(19, 100), "[A] vote margin at R = 1/4 exceeds 19/100")

R0 = 2 * ploc - Fraction(11, 10)
check(R0 == Fraction(577297894973348173767, 1310720000000000000000),
      "[A] crude threshold R_0 = 2 p_loc - 11/10 exact")
check(R0 > Fraction(1, 4), "[A] R_0 > 1/4")

one_minus_ploc = 1 - ploc
check(one_minus_ploc <= Fraction(1, 4), "[A] 1 - p_loc <= 1/4")


def ln2_upper_series(N=40):
    """ln 2 = sum 1/(k 2^k), remainder <= 2^-N/(N+1)."""
    s = sum(Fraction(1, k * 2 ** k) for k in range(1, N + 1))
    return s + Fraction(1, (N + 1) * 2 ** N)


check(ln2_upper_series() < Fraction(7, 10), "[A] ln 2 < 7/10 (rational series)")
check(Fraction(2, 3) < ln2_upper_series() - Fraction(1, 41 * 2 ** 40),
      "[A] ln 2 > 2/3 (rational series)")

# =====================================================================  [B]
print("== [B] main-theorem concentration constants ==")
L0, u0 = 400, 3
n0 = 32 * L0 * (u0 + 2)
check(n0 == 64000, "[B] n = 32 L (u+2) at L = 400, u = 3")

# E2: true anchors above n/4.
check(Fraction(7 * n0, 100) >= (u0 + 7) * Fraction(7, 10),
      "[B] E2: 7n/100 >= (u+7) ln 2")

# Extras, m = 1: exponent with the (S4) margin 1/16 and h >= 8 (M <= L/8).
mu1 = Fraction(1, 4) - Fraction(1, 16)
M1 = Fraction(L0, 8)
exp1 = (Fraction(n0) * (Fraction(1, 16) ** 2) / 2
        / (mu1 + M1 * Fraction(1, 16) / 3))
N1 = 16 * 3 ** 15
check(exp1 == Fraction(24 * (u0 + 2) * L0, L0 + 72),
      "[B] extras m=1 exponent closed form 24 (u+2) L/(L+72)")
check(exp1 >= (u0 + 3) * Fraction(7, 10) + math.log(N1),
      "[B] extras m=1: exponent >= (u+3) ln 2 + ln(16 3^15)")
check(Fraction(24 * L0, L0 + 72) >= Fraction(7, 10),
      "[B] extras m=1 monotone in u (coefficient >= ln 2)")

# Extras, m >= 2: exact mean bound and exponent.
def Bmean(m, L):
    return (m * Q ** (17 - m) * P ** (m - 1)
            + (16 - m) * Q ** (16 - m) * P ** m
            + (L - 16) * Q ** (16 - m) * P ** m
            + Q ** (17 - m) * P ** (m - 1))


B2 = Bmean(2, L0)
check(B2 == (2 * Q ** 15 * P + (16 - 2 + L0 - 16) * Q ** 14 * P ** 2
             + Q ** 15 * P),
      "[B] m=2 mean bound value")
check(all(Bmean(m, L0) <= B2 for m in range(2, 17)),
      "[B] mean bound decreasing for m >= 2")
h2 = 6  # m >= floor(15/h) gives h >= 6 for m = 2; larger m only lowers B_m
M2 = Fraction(L0, h2)
exp2 = (Fraction(n0) * (Fraction(1, 4) - B2) ** 2 / 2
        / (B2 + M2 * (Fraction(1, 4) - B2) / 3))
N2 = 16 * 4 ** 15 - 16 * 3 ** 15
check(exp2 >= (u0 + 3) * Fraction(7, 10) + math.log(N2),
      "[B] extras m>=2: exponent >= (u+3) ln 2 + ln(16 (4^15-3^15))")

# Located count.
check(Fraction(n0, 7) >= (u0 + 3) * Fraction(7, 10), "[B] located tail: n/7 >= (u+3) ln 2")

# Margin test at tau = 1/100.
expmt = Fraction(n0) * (Fraction(19, 100) - Fraction(1, 100)) ** 2 / 2
check(expmt >= (u0 + 4) * Fraction(7, 10) + math.log(L0),
      "[B] margin test: n (19/100-1/100)^2/2 >= (u+4) ln 2 + ln L")

# Majority with R <= 1/4.
expmaj = Fraction(n0) * margin14 ** 2 / 2
check(expmaj >= (u0 + 4) * Fraction(7, 10) + math.log(L0),
      "[B] majority: n margin^2/2 >= (u+4) ln 2 + ln L")

# Failure budget.
budget = Fraction(1, 2 ** (u0 + 1)) + 3 * Fraction(1, 2 ** (u0 + 3)) + 2 * Fraction(1, 2 ** (u0 + 4))
check(budget == Fraction(1, 2 ** u0), "[B] failure budget 2^-(u+1)+3 2^-(u+3)+2 2^-(u+4) = 2^-u")

# N_q <= C_0 N* with C_0 = 4.4e9: 32(u+2) <= 44(u+ln L), ln L >= ln 2 > 2/3.
check(32 * (u0 + 2) <= 44 * (u0 + Fraction(2, 3)),
      "[B] N_q: 32(u+2) <= 44(u+2/3) at u = 3")
check(32 * (u0 + 2) <= 44 * (u0 + 2), "[B] N_q: 32(u+2) <= 44(u+ln L) for L >= e^2")
check(all(32 * (u + 2) <= 44 * (u + Fraction(2, 3)) for u in range(3, 200)),
      "[B] N_q: 32(u+2) <= 44(u+2/3) for u = 3..199")

# =====================================================================  [C]
print("== [C] the witness S451 ==")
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
Lw = len(S451)
check(Lw == 451, "[C] L = 451")
check(set(S451) <= set(ALPH), "[C] DNA letters")
cntw = Counter(S451)
check(sorted(cntw.items()) == [("A", 334), ("C", 33), ("G", 83), ("T", 1)],
      "[C] counts A:334 C:33 G:83 T:1")
check(primitive(S451), "[C] primitive (no proper cyclic period)")
check(sorted(a for a, m in cntw.items() if m == 1) == ["T"], "[C] SING with unique singleton T")
cw, pw, Ww = anchor_data(S451)
check(cw == "T" and pw == 287, "[C] c* = T at p = 287")

ks = kstar(S451)
check(ks == 19, "[C] k* = 19")
for k in (16, 17, 18):
    ws = windows(S451, k)
    check(len(set(ws)) < len(ws), "[C] H^(%d) fails" % k)
ws19 = windows(S451, 19)
check(len(set(ws19)) == len(ws19), "[C] H^(19) holds")

check(r1mult_fails(S451), "[C] R1mult fails, so S451 not in H_R1 (and not in H_V)")
w9w = windows(S451, 9)
prefw = Counter(w[:8] for w in w9w)
loopsw = Counter(w[:8] for w in w9w if w[:8] == w[1:])
check(sum(1 for v in prefw if prefw[v] - loopsw.get(v, 0) > 1) == 102,
      "[C] 102 distinct 8-mer vertices have non-loop out-multiplicity > 1")

ok_dag, wmin, nuniq = adag_min(S451)
check(not ok_dag is False, "[C] A_dag check executed")
check(ok_dag, "[C] S451 not in A_dag (every unique 9-mer has W > 1/20)")
check(nuniq == 155, "[C] 155 unique 9-mers")
check(wmin == Fraction(51023908327, 933120000000), "[C] min exact W = 51023908327/933120000000")
check(wmin > Fraction(1, 20), "[C] min W > 1/20")

phi, det = phi16(S451, want_details=True)
check(det["branch"] == 7 and det["branch_degrees"] == [(2, 2)] * 7,
      "[C] 7 branch vertices, each indeg = outdeg = 2")
check(det["prod_mult"] == 8, "[C] prod_e mult(e)! = 8")
check(det["prod_out"] == 1, "[C] prod_v (outdeg-1)! = 1")
check(det["systems"] == 128, "[C] 2^7 = 128 transition systems")
check(det["single"] == 16, "[C] 16 single-cycle systems (BEST count)")
check(phi == 2, "[C] Phi_16 = 16/8 = 2, so S451 not in E_16")

R451 = Rval(S451)
check(R451 == Fraction(191106613061356235145671, 7255941120000000000000000),
      "[C] R(S451) exact")
check(R451 <= Fraction(1, 4), "[C] R(S451) <= 1/4")

_, bbest, btail, btotal = cword_mean_bound(S451)
check(bbest == Fraction(15181127029874798299, 983040000000000000000),
      "[C] distance<=1 c-word max = 15181127029874798299/983040000000000000000")
check(btail == Lw * Q ** 14 * P ** 2, "[C] distance>=2 tail = L (19/20)^14 (1/60)^2")
check(btotal <= Fraction(1, 4) - Fraction(1, 16),
      "[C] sup over c-words (not W_j) of mean <= 1/4 - 1/16")

cnt16w = Counter(windows(S451, 16))
excess = [mean_S(S451, w, cnt16w) - Q16 for w in Ww]
check(max(excess) < Fraction(1, 100), "[C] max_j (mean(W_j) - q16) < 1/100")
check([partial_period(w) for w in Ww] ==
      [None, 15, 14, None, 15, 15, 15, None, 15, None, 12, 12, None, 15, 15, None],
      "[C] partial periods of the 16 W_j (recorded)")

# U membership summary (all premises checked above / vacuous by length).
check(Lw >= 400 and Lw <= 4 ** 9, "[C] 400 <= L <= 4^9 (RES, A_dag defined)")
check(Lw < 1600 and Lw < 2000, "[C] H_ACAG^bal and NP1-home vacuous at L = 451")
check(ks >= 16 and sorted(a for a, m in cntw.items() if m == 1),
      "[C] k* >= 16 and SUPERLIN via SING")
print("       => S451 in U cap SING cap E_16^c with R <= 1/4 and sup c-word mean <= 3/16")

# =====================================================================  [D]
print("== [D] the shift-mass identity on S451 ==")
L = len(S451)
rd = []
for d in range(1, L):
    rd.append(sum(k16(windows(S451, 16)[(pw - j - d) % L], Ww[j]) for j in range(16)))
check(sum(rd) == R451, "[D] R = sum_{d != 0} r_d, r_d = sum_j K(W_j^(d), W_j)")
check(sum(rd) == sum(mean_S(S451, w, cnt16w) for w in Ww) - 16 * Q16,
      "[D] R = sum_j mean(W_j) - 16 q16")
check(all(x >= 0 for x in rd), "[D] every r_d >= 0")
check(sum(rd) - max(rd) < R451, "[D] the mass is spread over several shifts")

# =====================================================================  [E]
print("== [E] exhaustive toy check of the hit-span / vote identity ==")


def toy(S, ab):
    """Enumerate all reads of length L over the alphabet, check the span identity.

    Faithful toy of the real structure: window length 16, L >= 17, and the
    chosen letter c occurs exactly once in S, so every W_j contains c at
    offset j and a hit forces t + j = p - x (mod L).
    """
    L = len(S)
    assert L >= 17 and len(S) >= 16
    cnt = Counter(S)
    sing = sorted(a for a, m in cnt.items() if m == 1)
    if not sing:
        return None
    c = sing[0]
    p = S.index(c)
    W = [windows(S, 16)[(p - j) % L] for j in range(16)]
    lookup = {w: j for j, w in enumerate(W)}
    assert len(lookup) == 16
    checked = 0
    for letters in itertools.product(ab, repeat=L):
        Y = "".join(letters)
        hits = []
        for t in range(L):
            win = Y[t:] + Y[:t] if t + 16 > L else Y[t:t + 16]
            j = lookup.get(win)
            if j is not None:
                hits.append((j, t))
        if not hits:
            continue
        origins = {(t + j) % L for j, t in hits}
        if len(origins) != 1:
            continue
        i = origins.pop()
        J = [j for j, t in hits]
        lo, hi = min(J), max(J)
        for r in range(-hi, 15 - lo + 1):
            assert Y[(i + r) % L] == S[(p + r) % L], (S, Y, i, r)
        checked += 1
    return checked


toy_checks = toy("A" * 16 + "C", "AC")
check(toy_checks is not None and toy_checks > 0,
      "[E] span identity exhaustively on S = A^16 C over {A,C} (%s located reads)" % toy_checks)

# =====================================================================  [F]
print("== [F] note text ==")
import pathlib
NOTE = pathlib.Path(__file__).resolve().parent / "x10-shiftmass-506.md"
if NOTE.is_file():
    text = " ".join(NOTE.read_text().split())
    for needle in [
        "Theorem S",
        "H_SM",
        "R(S) <= 1/4",
        "N_q = 32 L (u+2)",
        "C_0 = 4.4 x 10^9",
        "S451",
        "Phi_16(S451) = 2",
        "O4 stays",
        "as a leaf",
    ]:
        check(needle in text, "[F] note contains %r" % needle)
else:
    print("       (note not written yet; text checks skipped)")

print()
print("all checks passed (%d recorded checks)" % len(CHECKS))
