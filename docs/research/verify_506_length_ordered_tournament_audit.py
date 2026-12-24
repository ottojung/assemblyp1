#!/usr/bin/env python3
"""Independent audit checks for length-ordered-tournament-506.md (#506, epsilon = 1/20).

Standard library only, no code shared with the target verifier. Run with
`python3 -I`. Prints "OK: N checks passed" and exits 0; with --mutate every
block checks a false variant (the note's literal claim where the audit finds
it wrong, or a weakened rule) and the script must fail (exit 1).

[M]  Lemma 2(a) (Markov) exactly, on members of C_506(2) over ACGT of lengths
     2..4 with laws over all 16 reads, m = 1..3, including rivals of every
     length relative to the truth and imprimitive multiples (ratio 1).
[T]  Type C two-sidedness of the one-marginal sign contest (TOUR4_B) and of a
     Lemma B / Lemma 3.3 Bernstein contest, exactly, under BOTH truths of
     cross-length member pairs, with no class assumption on either word.
[P]  The phase structure of LOTOUR-F (fast relation -> U1, menu -> U2, capped
     exact phase processed by increasing length, abort to the shortest member
     of U2), exhaustively over small abstract instances and over every abort
     point: (i) "resolved through steps 1-3" plus soundness gives S for every
     abort point; (ii) the note's alternative "or the capped exact phase
     completes" is not a property of S: there are instances, sound and with
     the exact relation complete, where the abort outputs a wrong candidate
     (finding R-LO-2); (iii) the repaired item 2 (post-repair update): under the
     deterministic cost condition (the cap is at least the worst-case cost of
     the exact phase over all subsets), the output is S at every such cap.
[B]  Theorem LO-F's error budget with all FOUR soundness events per rival
     (cheap, table, menu, exact): 0.7783 at k = 16, not 0.764 (finding R-LO-3),
     still below 1; the delta/(4k) targets overflow.
[X]  Theorem LO-P's exact-phase constant: the supremum over t >= 3 of
     ((s+10) ln2/2 + ln(8k) + t ln2) / ((t-2) ln2/4), s = ceil(t), is 68.0,
     approached as t -> 3+ (s = 4), not 66.0 at t = 3; "the ratio decreases in
     t" is false (jumps at integers) (finding R-LO-4); 68.0 <= 72 holds.
     Also the table / cheap completeness requirement at C = 72.
[S]  Lemma TS's (formerly Lemma SH) rounding term: with each l^ accurate to 1/(4m) (Lemma EX), the
     difference psi^ is only within 1/(2m), and zeta = ln(1+eta) + 1/(4m)
     fails both the pointwise hypothesis and the soundness bound on an
     explicit two-point instance (finding R-LO-6); zeta = ln(1+eta) + 1/(2m)
     restores both.
[K]  Constants of Proposition 5 and the menu at target delta/(8k): G0', L1',
     (R2) threshold, and the thresholds the note does not restate: Q_B', Q_LC',
     rho_LC', CF1's m-range; the SEP guard constant 2.9e10 (finding R-LO-5).

Post-repair update (integration of the repaired note): [P] gains check (iii)
for the deterministic cost condition that replaced the random clause of
Theorem LO-F item 2 (repair R-LO-2); "Lemma SH" is renamed "Lemma TS" (repair
R-LO-10). No other check changed: [B] already tests the repaired budgets
(0.782, and 0.797 with step 3b), [X] the supremum 68.0, [S] the repaired zeta.
"""
from fractions import Fraction as F
from itertools import product, permutations
from math import log, exp, ceil, sqrt
import random
import sys

MUT = "--mutate" in sys.argv[1:]
N = 0
BAD = []


def ok(cond, msg):
    global N
    N += 1
    if not cond:
        BAD.append(msg)


# ------------------------------------------------------------------ laws
L = 2
AL = "ACGT"
MATCH, MIS = F(19, 20), F(1, 60)
READS = ["".join(p) for p in product(AL, repeat=L)]


def rots(w):
    return [w[i:] + w[:i] for i in range(len(w))]


def canon(w):
    return min(rots(w))


def is_prim(w):
    h = len(w)
    return all(w != w[d:] + w[:d] for d in range(1, h) if h % d == 0)


def spec(w, l):
    h = len(w)
    return tuple(sorted((w + w)[i:i + l] for i in range(h)))


def member_reps(lengths):
    out = []
    for h in lengths:
        fib = {}
        for t in product(AL, repeat=h):
            w = "".join(t)
            fib.setdefault(spec(w, L), set()).add(canon(w))
        for sp, cls in fib.items():
            if len(cls) == 1:
                c = next(iter(cls))
                if is_prim(c):
                    out.append(c)
    return sorted(set(out), key=lambda w: (len(w), w))


def law(w):
    h = len(w)
    ww = w + w
    q = {}
    for y in READS:
        tot = F(0)
        for i in range(h):
            p = F(1)
            for j in range(L):
                p *= MATCH if ww[i + j] == y[j] else MIS
            tot += p
        q[y] = tot / h
    return q


MEM = member_reps([2, 3, 4])
Q = {w: law(w) for w in MEM}
for w in MEM:
    ok(sum(Q[w].values()) == 1, "law mass")


def conv_ratio(qT, qR, m):
    """Distribution under qT of prod qR/qT over m reads."""
    one = {}
    for y in READS:
        r = qR[y] / qT[y]
        one[r] = one.get(r, F(0)) + qT[y]
    d = {F(1): F(1)}
    for _ in range(m):
        nd = {}
        for a, pa in d.items():
            for b, pb in one.items():
                nd[a * b] = nd.get(a * b, F(0)) + pa * pb
        d = nd
    return d


# ------------------------------------------------------------------ [M]
rng = random.Random(11506)
pairs = [(S, g) for S in MEM for g in MEM if S != g]
rng.shuffle(pairs)
sel = pairs[:120]
longer = sum(1 for S, g in sel if len(g) > len(S))
ok(longer >= 20, "[M] sample contains longer rivals")
for S, g in sel:
    for m in (1, 2, 3):
        d = conv_ratio(Q[S], Q[g], m)
        ok(sum(p * r for r, p in d.items()) == 1, "[M] mean one")
        for Qt in (F(1), F(2), F(5), F(16), F(1024)):
            pr = sum(p for r, p in d.items() if r >= Qt)
            bnd = F(1, 2) / Qt if MUT else 1 / Qt
            ok(pr <= bnd, "[M] Markov %s %s m=%d Q=%s" % (S, g, m, Qt))
# imprimitive multiple of the truth: identical law, the ratio is 1, never >= Q > 1
for S in MEM[:8]:
    qq = law(S * 2)
    ok(all(qq[y] == Q[S][y] for y in READS), "[M] multiple has same law")
    d = conv_ratio(Q[S], qq, 2)
    ok(set(d) == {F(1)}, "[M] multiple ratio is 1")


# ------------------------------------------------------------------ [T]
def marg(q, J):
    out = {}
    for y, p in q.items():
        k = "".join(y[j] for j in J)
        out[k] = out.get(k, F(0)) + p
    return out


def bc(p, q):
    return sum(sqrt(float(p[k]) * float(q[k])) for k in p)


def seqdist(pm, score, m):
    """Distribution of the sum of score over m iid draws from pm (score keyed like pm)."""
    d = {0.0: F(1)}
    for _ in range(m):
        nd = {}
        for a, pa in d.items():
            for k, pk in pm.items():
                v = round(a + score[k], 12)
                nd[v] = nd.get(v, F(0)) + pa * pk
        d = nd
    return d


cross = [(a, b) for a in MEM for b in MEM if len(a) < len(b)]
rng.shuffle(cross)
nT = 0
for a, b in cross[:40]:
    qa, qb = Q[a], Q[b]
    for J in ([0], [1], [0, 1]):
        pa, pb = marg(qa, J), marg(qb, J)
        if pa == pb:
            continue
        lr = {k: log(float(pa[k])) - log(float(pb[k])) for k in pa}
        rho = bc(pa, pb)
        for m in (1, 2, 3, 4):
            # sign contest: a wins iff sum lr > 0 (ties against the truth, both ways)
            da = seqdist(pa, lr, m)
            db = seqdist(pb, lr, m)
            fail_a = float(sum(p for v, p in da.items() if v <= 0))
            fail_b = float(sum(p for v, p in db.items() if v >= 0))
            bound = rho ** m * (0.5 if MUT else 1.0)
            ok(fail_a <= bound * (1 + 1e-9), "[T] marginal under shorter truth")
            ok(fail_b <= bound * (1 + 1e-9), "[T] marginal under longer truth")
            nT += 2
    # Bernstein contest on a bounded score: psi = indicator-type contrast on position 0
    psi = {y: (1.0 if y[0] == "A" else 0.0) - (1.0 if y[0] == "C" else 0.0) for y in READS}
    Ea = sum(float(qa[y]) * psi[y] for y in READS)
    Eb = sum(float(qb[y]) * psi[y] for y in READS)
    if abs(Ea - Eb) < 1e-12:
        continue
    sgn = 1.0 if Ea > Eb else -1.0
    ps = {y: sgn * psi[y] for y in READS}
    Ea, Eb = sgn * Ea, sgn * Eb
    Dl = Ea - Eb
    R = 2.0
    va = sum(float(qa[y]) * ps[y] ** 2 for y in READS) - Ea ** 2
    vb = sum(float(qb[y]) * ps[y] ** 2 for y in READS) - Eb ** 2
    e = min(Dl ** 2 / (8 * v + (4 / 3) * R * Dl) for v in (va, vb))
    thr = (Ea + Eb) / 2
    for m in range(1, 7):
        sh = {y: ps[y] - thr for y in READS}
        da = seqdist(qa, sh, m)
        db = seqdist(qb, sh, m)
        fa = float(sum(p for v, p in da.items() if v <= 1e-12))
        fb = float(sum(p for v, p in db.items() if v >= -1e-12))
        eb = exp(-m * e) * (0.3 if MUT else 1.0)
        ok(fa <= eb * (1 + 1e-9), "[T] Bernstein under shorter truth")
        ok(fb <= eb * (1 + 1e-9), "[T] Bernstein under longer truth")
        nT += 2
ok(nT > 300, "[T] enough cases")


# ------------------------------------------------------------------ [P]
def lotour_f(lens, R12, R3, RX, abort_after, extra_rule=False):
    """Phase model of LOTOUR-F. Relations are sets of ordered pairs (winner, loser)
    with len(winner) >= len(loser). Returns the output index (None for A^L)."""
    k = len(lens)
    U1 = [j for j in range(k) if not any((i, j) in R12 for i in range(k) if i != j)]
    U2 = [j for j in U1 if not any((i, j) in R3 for i in U1 if i != j)]
    if not U2:
        return None
    order = sorted(U2, key=lambda j: (lens[j], j))
    work = 0
    for u in order:
        beaten = False
        for g in order:
            if g == u or lens[g] < lens[u]:
                continue
            if work >= abort_after:
                return order[0]          # abort: shortest member of U2
            work += 1
            if (g, u) in RX:
                beaten = True
        if not beaten:
            return u
    return order[0] if extra_rule else None


nP = 0
wrong_on_complete_exact = 0
for k in (2, 3):
    for lens in product((1, 2, 3), repeat=k):
        allowed = [(i, j) for i in range(k) for j in range(k) if i != j and lens[i] >= lens[j]]
        for s in range(k):
            notS = [p for p in allowed if p[1] != s]       # soundness: nobody beats S
            shorter = [j for j in range(k) if j != s and lens[j] <= lens[s]]
            # exact relation: complete for S against shorter-or-equal rivals, otherwise free
            mustX = {(s, j) for j in shorter}
            freeX = [p for p in notS if p not in mustX]
            subsets = list(product((0, 1), repeat=len(notS)))
            if len(subsets) > 64:
                subsets = [tuple(rng.randint(0, 1) for _ in notS) for _ in range(64)]
            for b12 in subsets:
                R12 = {p for p, bt in zip(notS, b12) if bt}
                for b3 in subsets[:16]:
                    R3 = {p for p, bt in zip(notS, b3) if bt}
                    U1 = [j for j in range(k) if not any((i, j) in R12 for i in range(k) if i != j)]
                    U2 = [j for j in U1 if not any((i, j) in R3 for i in U1 if i != j)]
                    resolved_fast = all(j not in U2 for j in shorter)
                    RX = set(mustX) | {p for p in freeX if rng.random() < 0.5}
                    total = 3 * k * k
                    for ab in range(total + 1):
                        out = lotour_f(lens, R12, R3, RX, ab)
                        if resolved_fast:
                            ok(out == s, "[P] resolved-fast output S at every abort point")
                            nP += 1
                        else:
                            # the note's alternative: exact relation complete and sound
                            if out != s:
                                wrong_on_complete_exact += 1
                    if not resolved_fast:
                        out_full = lotour_f(lens, R12, R3, RX, 10 ** 9)
                        ok(out_full == s, "[P] completed exact phase gives S (Lemma 1 on U2)")
                        nP += 1
                    # (iii) repaired item 2: a cap at least the worst-case cost over all
                    # subsets of G (at most k^2 exact contests) never aborts, so S is output
                    for cap in (k * k, 2 * k * k):
                        ok(lotour_f(lens, R12, R3, RX, cap) == s, "[P] deterministic cost condition gives S")
                        nP += 1
ok(nP > 1000, "[P] coverage")
# R-LO-2: with the exact relation sound and complete, an abort can still output a wrong
# candidate when S is not resolved through steps 1-3; the note's "or the capped exact
# phase completes" is therefore not a property of S. MUT asserts the note's reading.
if MUT:
    ok(wrong_on_complete_exact == 0, "[P] abort never wrong when exact relation complete (false)")
else:
    ok(wrong_on_complete_exact > 0, "[P] abort can be wrong unless resolved through steps 1-3")

# ------------------------------------------------------------------ [B]
worst = F(0)
for k in range(1, 17):
    four = F(1, 2) + (k - 1) * (F(1, 64 * k) + F(1, 64 * k) + F(1, 8 * k) + F(1, 64 * k)) + F(k - 1, 8 * k)
    three = F(1, 2) + (k - 1) * (F(1, 64 * k) + F(1, 8 * k) + F(1, 64 * k)) + F(k - 1, 8 * k)
    worst = max(worst, four)
    ok(four < 1, "[B] four-term budget < 1 at k=%d" % k)
    ok(three < four or k == 1, "[B] note's three-term sum omits the table term")
    old = F(1, 2) + (k - 1) * (F(3, 64 * k) + F(1, 4 * k)) + F(k - 1, 4 * k)
    if k == 16:
        ok(old > 1, "[B] delta/(4k) targets overflow at k=16")
k16 = F(1, 2) + 15 * (F(3, 1024) + F(1, 128)) + F(15, 128)
ok(worst == k16, "[B] worst at k=16")
ok(abs(float(k16) - 0.77832) < 1e-4, "[B] 0.7783")
# with the per-rival abort term delta/(16k^2) of the designated menu mechanism (R-LO-3)
# and, after R-LO-1, a fifth soundness event (the shifted ELL item, delta/(64k))
for k in range(1, 17):
    a4 = F(1, 2) + (k - 1) * (F(3, 64 * k) + F(1, 8 * k)) + F(k - 1, 8 * k) + F(k - 1, 16 * k * k)
    a5 = F(1, 2) + (k - 1) * (F(4, 64 * k) + F(1, 8 * k)) + F(k - 1, 8 * k) + F(k - 1, 16 * k * k)
    ok(a4 <= F(782, 1000), "[B] four events + aborts <= 0.782 at k=%d" % k)
    ok(a5 <= F(797, 1000), "[B] five events + aborts <= 0.797 at k=%d" % k)
a5_16 = F(1, 2) + 15 * (F(4, 1024) + F(1, 128)) + F(15, 128) + F(15, 16 * 256)
ok(F(796, 1000) < a5_16 <= F(797, 1000), "[B] 0.7966 at k = 16")
if MUT:
    ok(k16 <= F(764, 1000), "[B] note's 0.764 with all four soundness terms (false)")
else:
    ok(k16 > F(764, 1000) and k16 <= F(779, 1000), "[B] corrected budget 0.779")


# ------------------------------------------------------------------ [X]
LN2 = log(2)


def lhs(t, k):
    s = ceil(t - 1e-15)
    return (s + 10) * LN2 / 2 + log(8 * k) + t * LN2


def ratio(t, k):
    return lhs(t, k) / ((t - 2) * LN2 / 4)


sup = 0.0
tsup = None
grid = [3.0] + [i + d for i in range(3, 300) for d in (1e-9, 0.25, 0.5, 0.75)]
for t in grid:
    for k in (1, 2, 8, 16):
        r = ratio(t, k)
        if r > sup:
            sup, tsup = r, t
ok(abs(sup - 68.0) < 0.01, "[X] sup ratio 68.0 (got %.4f)" % sup)
ok(tsup is not None and 3.0 < tsup < 3.001, "[X] sup approached as t -> 3+")
ok(sup <= 72, "[X] 72 suffices")
ok(abs(ratio(3.0, 16) - 66.0) < 0.01, "[X] value 66.0 at t = 3 exactly")
ok(ratio(3.0 + 1e-9, 16) > ratio(3.0, 16), "[X] ratio jumps up just above t = 3")
if MUT:
    ok(sup <= 66.01, "[X] note: worst value 66.0 (false)")
# cheap / table requirement 1 + ln(64k/delta)/2 + ln(8k/delta) against C (t-2) ln2/4 at C = 72
mint = 1e9
for i in range(0, 297001):
    t = 3 + i / 1000
    need = 1 + 0.5 * (t * LN2 + log(1024)) + (t * LN2 + log(128))
    have = 72 * (t - 2) * LN2 / 4
    mint = min(mint, have - need)
ok(mint > 0, "[X] table completeness at C = 72 (slack %.4f)" % mint)
ok(mint < 0.1, "[X] ... and the slack at t = 3 is only %.4f" % mint)


# ------------------------------------------------------------------ [S]
# Two-point read space under the shorter word g: y = 1 with prob p, y = 0 otherwise.
# beater g' puts mass q1 on y = 1. One-sided approximations: q~_g = q_g/(1+eta) on y=1,
# q~_g' = q_g' (exact); rounding adds +1/(4m) to l^_g' and -1/(4m) to l^_g (each within
# 1/(4m), as Lemma EX allows), so psi^ = psi_true + ln(1+eta) + 1/(2m) on y = 1.
for eta in (0.1, 0.5, 2.0):
    for theta in (1.0, 2.0, 4.0):
        m = 1
        z_note = log(1 + eta) + 1 / (4 * m)
        z_fix = log(1 + eta) + 1 / (2 * m)
        # choose the ratio so that psi^(1) equals the note's threshold exactly
        r = exp(theta + m * z_note - log(1 + eta) - 1 / (2 * m))
        p = min(1.0, 1.0 / r) * (1 - 1e-12)       # q_g'(1) = r p <= 1
        psi_hat_1 = log(r) + log(1 + eta) + 1 / (2 * m)
        win_note = psi_hat_1 >= theta + m * z_note - 1e-12
        pr_note = p if win_note else 0.0
        if MUT:
            ok(pr_note <= exp(-theta), "[S] note's zeta keeps soundness (false)")
        else:
            ok(pr_note > exp(-theta), "[S] note's zeta violates e^-theta: %.4f > %.4f" % (pr_note, exp(-theta)))
        # the pointwise hypothesis psi >= ln(q_g'/q_g) - zeta, with q~_g' deflated and rounding -1/(2m)
        worst_psi = -log(1 + eta) - 1 / (2 * m)    # psi^ - ln(q_g'/q_g) at worst
        ok(worst_psi < -z_note, "[S] pointwise hypothesis fails with 1/(4m)")
        ok(worst_psi >= -z_fix - 1e-15, "[S] pointwise hypothesis holds with 1/(2m)")
        win_fix = psi_hat_1 >= theta + m * z_fix - 1e-12
        # Markov with the fix: E_g e^{psi^} <= (1+eta) e^{1/(2m)} = e^{z_fix} for every instance
        # y = 0: q_g(0) = 1 - p, q_g'(0) = 1 - r p, no deflation, rounding +1/(2m)
        psi_hat_0 = log(max(1e-300, 1 - r * p) / (1 - p)) + 1 / (2 * m)
        Eexp = p * exp(psi_hat_1) + (1 - p) * exp(psi_hat_0)
        ok(Eexp <= exp(z_fix) * (1 + 1e-9), "[S] exponential moment within e^zeta_fix")
        ok((p if win_fix else 0.0) <= exp(-theta) * (1 + 1e-9), "[S] fixed zeta sound")


# ------------------------------------------------------------------ [K]
lam = F(14, 15)
cA = min(float((2 * lam * lam) ** m) / (8 * m * (1 + m * m)) for m in range(1, 60))
ok(abs(cA - 0.015434) < 1e-5, "[K] c_A")
CcB = 5.716e9
C = 3e14


def a8(t):   # ln(8k/delta)/t bound with k = 16
    return (t * LN2 + log(128)) / t


# G0' (Theorem G at target delta/(8k)), worst at t = 3, lcm = 2
G0p = min((t - 2) * LN2 / (4 * ((225 / 98) * (t * LN2 + log(128) + 0.5) + 1 / (2 * lc * lc)))
          for t in [3 + i / 50 for i in range(0, 5000)] for lc in (2, 3, 4, 7, 100))
ok(0.0100 <= G0p < 0.0101, "[K] G0' = %.5f C" % G0p)
L1p = (49 / 225) * CcB / (max((t * LN2 + log(128) + 0.5) / t for t in [3 + i / 100 for i in range(30000)]) + 0.004)
ok(5.0e8 <= L1p < 5.05e8, "[K] L1' = %.4g" % L1p)
# thresholds the note does not restate
QB_old = CcB * cA / (2 * (LN2 + log(64) / 3))
QB_new = CcB * cA / (2 * a8(3))
ok(2.10e7 < QB_old < 2.13e7, "[K] Q_B old %.4g" % QB_old)
ok(1.90e7 < QB_new < 1.92e7, "[K] Q_B' %.4g" % QB_new)
QLC_old = (LN2 * cA) / (4 * (3 * LN2 + log(64)))
QLC_new = (LN2 * cA) / (4 * (3 * LN2 + log(128)))
ok(abs(QLC_old - 4.287e-4) < 2e-7, "[K] Q_LC old %.4g C" % QLC_old)
ok(3.85e-4 < QLC_new < 3.87e-4, "[K] Q_LC' %.4g C" % QLC_new)
rho_old = 4 * (3 * LN2 + log(64) + 0.001) / LN2
rho_new = 4 * (3 * LN2 + log(128) + 0.001) / LN2
ok(abs(rho_old - 36.006) < 0.01, "[K] rho_LC old 36.01/C")
ok(40.0 < rho_new < 40.02, "[K] rho_LC' = %.3f / C" % rho_new)
# rho decreasing in t (so t = 3 is the worst case)
ok(all(4 * (t * LN2 + log(128) + 0.001) / ((t - 2) * LN2) <= rho_new + 1e-9
       for t in [3 + i / 10 for i in range(4000)]), "[K] rho' worst at t = 3")
mmax = log(0.25 * C / rho_new) / (-log(1 - 5.4e-6))
ok(mmax > 5.2e6, "[K] CF1 still holds for m <= 5.2e6 (m up to %.4g)" % mmax)
# SEP guard: 2 m_1 L <= C 1e-8 L (t + ln L), m_1 = ceil(ln(8k/delta)/0.0162)
need = max(2 * ceil((log(128) + t * LN2) / 0.0162) / (1e-8 * t) for t in [3 + i / 100 for i in range(30000)])
ok(2.80e10 < need <= 2.9e10, "[K] SEP guard constant %.4g <= 2.9e10" % need)
# per-read cheap requirement within TOUR2's 4.52 t
wc = max((1 + 0.5 * (t * LN2 + log(1024)) + t * LN2 + log(128)) / t for t in [3 + i / 100 for i in range(30000)])
ok(wc <= 4.2 < 4.52, "[K] cheap 4.146 t")
if MUT:
    ok(QB_new >= 2.1e7 and QLC_new >= 4.2e-4, "[K] Q_B, Q_LC unchanged at delta/(8k) (false)")

# ------------------------------------------------------------------ report
if BAD:
    blocks = {}
    for b in BAD:
        blocks[b[:3]] = blocks.get(b[:3], 0) + 1
    print("failures by block: " + ", ".join("%s %d" % kv for kv in sorted(blocks.items())))
    print("FAIL: %d of %d checks failed; first: %s" % (len(BAD), N, BAD[0]))
    sys.exit(1)
print("OK: %d checks passed (members %d; [P] wrong aborts when only the exact phase resolves: %d; "
      "budget %.4f; sup exact constant %.3f; G0' %.5f C; L1' %.4g; Q_B' %.4g; Q_LC' %.4g C; rho_LC' %.2f/C)"
      % (N, len(MEM), wrong_on_complete_exact, float(k16), sup, G0p, L1p, QB_new, QLC_new, rho_new))
