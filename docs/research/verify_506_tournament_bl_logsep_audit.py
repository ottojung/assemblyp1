#!/usr/bin/env python3
"""Independent audit checks for tournament-bl-logsep-506.md (#506, eps = 1/20).

Standard library only; shares no code with the note's verifier.  Run with python3 -I.

[A] constants, exactly: f = (sqrt57 + 1)/30 bracketed by rationals; E exp(-lambda X) = f
    at e^lambda = sqrt57; f < 0.285; 0.40 - f > 0.115; 1/0.115 < 8.7; ln(1/f) >= 1.255
    (rigorous Taylor upper bound for e^1.255 with geometric remainder).
[B] Chernoff step, exactly: Pr[sum of e iid X <= 0] <= f_lo^e for e <= 80, computed by a
    closed multinomial sum (not by convolution).
[C] Lemma V3, exactly (integer weights): vote error under g and under g' <= beta(g, g')
    (beta evaluated with the LOWER rational bracket of f, so the check is stronger), all
    ordered pairs of distinct rotation classes at L = 2, 3, 4, seeded samples at L = 5, 6.
    Also: profile multiset symmetric, beta rotation-invariant, min profile = d.
[D] Lemma S, exhaustive: every unordered pair of distinct rotation classes at L = 2..6
    whose beta (UPPER bracket of f, plus a relative margin) exceeds 0.40 satisfies
    d < ln(2.5 L)/1.255 and both words have a non-zero shift with fewer than tau_*(L)
    mismatches.  Plus adversarial families at L = 8..64 (periodic backgrounds with
    defects, near-squares, Fibonacci / Thue-Morse words, defect-moved and healed partners),
    plus a hill-climbing attack that, among pairs with beta > 0.40, maximises
    max(sep(g), sep(g')) and separately d, at L = 12, 16, 24, 32.
    Also: the hypothesis "not a rotation" is needed (a separated word paired with itself).
[E] formulas: tau_*(L) and d_0(L) against the real bounds, tau_0(L) >= tau_*(L),
    d_0(L) <= d_1(L), the quoted sample values, and the smallest L at which a
    tau_*-separated word over {A,C,G,T} exists (exhaustive up to that L).
[F] Lemma C against the exact binomial tail Pr[Bin(m, 59/100) <= m/2], m <= 500.
[G] tournament logic of SEPTOUR*_L (abstract predicate), exhaustive for k <= 4: the
    truth is output whenever it wins all its contests, and if every pair containing the
    truth is SEP*, only the truth survives (no exact contest).
[H] section 5 remark: the coset-walk computation of all L mismatch counts
    mm(Y, rot_phi w) agrees with brute force on random near-periodic words.
[I] seeded Monte Carlo at L = 96 and L = 128 (bit-parallel mismatch counts): truths whose
    separation lies in [tau_*, tau_0); several close candidates including "healed"
    (more periodic) ones; checks beta <= 0.40 (so SEP*) and that observed vote errors
    are within a binomial confidence band of beta (5 sd), under both hypotheses.
Prints a line starting with OK: on success; exits 1 on failure.
"""
import sys
import random
from fractions import Fraction as Q
from itertools import product
from math import isqrt, log, ceil, sqrt, exp, comb, factorial

NCHK = 0
BAD = []
INFO = []


def need(cond, what):
    global NCHK
    NCHK += 1
    if not cond:
        BAD.append(what)


# ------------------------------------------------------------------ [A]
SC = 10 ** 15
r57 = isqrt(57 * SC * SC)
SQ_LO, SQ_HI = Q(r57, SC), Q(r57 + 1, SC)
need(SQ_LO * SQ_LO < 57 < SQ_HI * SQ_HI, "A sqrt57 bracket")
FLO, FHI = (SQ_LO + 1) / 30, (SQ_HI + 1) / 30
# E exp(-lambda X) with e^lambda = r: (19/20)/r + (1/60) r + 1/30; at r = sqrt57 it is
# (2 sqrt57/60) + 1/30 = (sqrt57 + 1)/30.  Check with r = sqrt57 symbolically: write
# value = a + b sqrt57 with rationals a, b.
# (19/20)/sqrt57 = (19/20) sqrt57 / 57 = sqrt57/60
b_coef = Q(19, 20) / 57 + Q(1, 60)
a_coef = Q(1, 30)
need(b_coef == Q(1, 30) and a_coef == Q(1, 30), "A mgf equals (sqrt57+1)/30")
need(FHI < Q(285, 1000), "A f < 0.285")
need(Q(40, 100) - FHI > Q(115, 1000), "A 0.40 - f > 0.115")
need(1 / Q(115, 1000) < Q(87, 10), "A 1/0.115 < 8.7")


def exp_upper(x, N=60):
    """rigorous upper bound on e^x for 0 <= x < N+2."""
    s, t = Q(0), Q(1)
    for k in range(N + 1):
        s += t
        t = t * x / (k + 1)          # t = x^(k+1)/(k+1)!
    return s + t / (1 - x / (N + 2))


need(FHI * exp_upper(Q(1255, 1000)) < 1, "A ln(1/f) >= 1.255")
FLOAT_F_HI = float(FHI) * (1 + 1e-12)
FLOAT_F_LO = float(FLO) * (1 - 1e-12)
LN1F = 1.255

# ------------------------------------------------------------------ [B]
for e in range(1, 81):
    num = 0
    for a in range(e + 1):          # a = number of +1
        for b in range(a, e - a + 1):   # b = number of -1, need a - b <= 0
            c = e - a - b
            num += factorial(e) // (factorial(a) * factorial(b) * factorial(c)) * 57 ** a * 2 ** c
    need(Q(num, 60 ** e) <= FLO ** e, "B Chernoff e=%d" % e)

# ------------------------------------------------------------------ helpers
AL = "ACGT"


def rot(w, s):
    s %= len(w)
    return w[s:] + w[:s]


def ham(x, y):
    return sum(1 for a, b in zip(x, y) if a != b)


def rep(w):
    return min(rot(w, s) for s in range(len(w)))


def prof(g, h):
    return [ham(rot(h, t), g) for t in range(len(g))]


def sep(w):
    return min(ham(w, rot(w, s)) for s in range(1, len(w)))


def tau_star(L):
    return ceil((log(2.5 * L) + log(8.7 * L)) / 1.255)


def d0(L):
    return ceil(log(8 * L) / 1.255)


def d1(L):
    return ceil(sqrt(L * log(4 * L + 4) / 0.4355))


def tau0(L):
    return d1(L) + ceil(log(8 * L) / 1.255)


def beta_hi(es):
    return sum(FLOAT_F_HI ** e for e in es) * (1 + 1e-9)


# ------------------------------------------------------------------ [C]
rs = random.Random(424242)
vpairs = 0
worst_ratio = 0.0
for L in (2, 3, 4, 5, 6):
    reads = ["".join(t) for t in product(AL, repeat=L)]
    cls = sorted({rep(w) for w in reads})
    if L == 5:
        cls = sorted(rs.sample(cls, 60))
    elif L == 6:
        cls = sorted(rs.sample(cls, 22))
    total = L * 60 ** L
    W, M = {}, {}
    for w in cls:
        rr = [rot(w, s) for s in range(L)]
        mm = [[ham(y, r) for r in rr] for y in reads]
        W[w] = [sum(57 ** (L - m) for m in row) for row in mm]
        M[w] = [min(row) for row in mm]
        need(sum(W[w]) == total, "C weights sum")
    flo_pow = [FLO ** e for e in range(L + 1)]
    for g in cls:
        for h in cls:
            if g == h:
                continue
            vpairs += 1
            es = prof(g, h)
            need(sorted(es) == sorted(prof(h, g)), "C profile symmetric")
            need(sorted(es) == sorted(prof(rot(g, 1), rot(h, L - 1))), "C rotation invariance")
            need(min(es) == min(ham(h, rot(g, r)) for r in range(L)), "C min profile = d")
            b = sum(flo_pow[e] for e in es)
            err_g = sum(W[g][i] for i in range(len(reads)) if M[g][i] > M[h][i])
            err_h = sum(W[h][i] for i in range(len(reads)) if M[g][i] <= M[h][i])
            need(Q(err_g, total) <= b, "C V3 under g L=%d %s %s" % (L, g, h))
            need(Q(err_h, total) <= b, "C V3 under g' L=%d %s %s" % (L, g, h))
            worst_ratio = max(worst_ratio, max(err_g, err_h) / total / float(b))
INFO.append("[C] %d ordered pairs, max(err/beta) = %.3f" % (vpairs, worst_ratio))

# ------------------------------------------------------------------ [D]


def lemma_s(g, h, tag):
    """returns 1 if the pair is not SEP* (beta > 0.40 possible) and checks the lemma."""
    L = len(g)
    es = prof(g, h)
    if beta_hi(es) <= 0.40:
        return 0, None
    d = min(es)
    need(d >= 1, "D d>=1 " + tag)
    need(1.255 * d < log(2.5 * L), "D conclusion 1 %s L=%d d=%d" % (tag, L, d))
    t = tau_star(L)
    sg, sh = sep(g), sep(h)
    need(sg < t and sh < t, "D conclusion 2 %s L=%d %s %s sep=%d,%d tau*=%d" % (tag, L, g, h, sg, sh, t))
    return 1, (max(sg, sh), d)


nonsep = 0
spairs = 0
closest = {}
for L in range(2, 7):
    cls = sorted({rep("".join(t)) for t in product(AL, repeat=L)})
    seps = {w: sep(w) for w in cls}
    for i, g in enumerate(cls):
        for h in cls[i + 1:]:
            spairs += 1
            es = [ham(rot(h, t), g) for t in range(L)]
            if beta_hi(es) <= 0.40:
                continue
            nonsep += 1
            d = min(es)
            need(d >= 1, "D exh d>=1")
            need(1.255 * d < log(2.5 * L), "D exh concl 1 L=%d" % L)
            need(max(seps[g], seps[h]) < tau_star(L), "D exh concl 2 L=%d %s %s" % (L, g, h))
            closest[L] = max(closest.get(L, 0), max(seps[g], seps[h]))
INFO.append("[D] exhaustive L=2..6: %d pairs, %d non-SEP*; max separation seen among them by L: %s"
            " (tau_* = %s)" % (spairs, nonsep, closest, {L: tau_star(L) for L in range(2, 7)}))

# the "not a rotation" hypothesis is needed
w7 = "AACGCTG"
need(sep(w7) >= tau_star(7), "D tau_*-separated word at L=7")
need(beta_hi(prof(w7, w7)) > 0.40 and sep(w7) >= tau_star(7),
     "D Lemma S needs g' not a rotation of g (counterexample g'=g)")

fr = random.Random(5060506)


def mut(w, k, r, avoid=None):
    w = list(w)
    for p in r.sample(range(len(w)), k):
        w[p] = r.choice([c for c in AL if c != w[p]])
    return "".join(w)


def fib(L):
    a, b = "A", "AC"
    while len(b) < L:
        a, b = b, b + a
    return b[:L]


def thue(L):
    return "".join("AC"[bin(i).count("1") % 2] for i in range(L))


fam_ns = 0
fam_pairs = 0
for L in (8, 10, 12, 16, 20, 24, 32, 40, 48, 64):
    for trial in range(40):
        kind = trial % 6
        if kind == 0:
            p = fr.choice([1, 2, 3, 4, 5, 6])
            u = "".join(fr.choice(AL) for _ in range(p))
            base = (u * (L // p + 2))[:L]
            g = mut(base, fr.randrange(0, 5), fr)
        elif kind == 1:
            hl = L // 2
            u = "".join(fr.choice(AL) for _ in range(hl))
            g = mut(u + u + u[:L - 2 * hl], fr.randrange(0, 5), fr)
        elif kind == 2:
            g = mut(fib(L), fr.randrange(0, 3), fr)
        elif kind == 3:
            g = mut(thue(L), fr.randrange(0, 3), fr)
        elif kind == 4:
            p = fr.choice([2, 3, 4])
            u = "".join(fr.choice(AL) for _ in range(p))
            g = (u * L)[:L]
            g = mut(g, 1, fr)
        else:
            g = "".join(fr.choice(AL) for _ in range(L))
        partners = [mut(g, k, fr) for k in (1, 1, 2, 3)]
        # move a defect by one near-period / heal toward the background
        for s in range(1, min(L, 7)):
            gl = list(g)
            for j in range(L):
                if g[j] != g[(j + s) % L]:
                    gl[j] = g[(j + s) % L]
                    partners.append("".join(gl))
                    break
        partners.append(rot(mut(g, 1, fr), fr.randrange(L)))
        for h in partners:
            if rep(h) == rep(g):
                continue
            fam_pairs += 1
            a, _ = lemma_s(g, h, "fam")
            fam_ns += a
INFO.append("[D] families L=8..64: %d pairs, %d non-SEP*" % (fam_pairs, fam_ns))


def climb(L, steps, seed, target):
    """hill-climb over pairs with beta > 0.40, maximising target(g, h, es)."""
    r = random.Random(seed)
    p = r.choice([1, 2, 3])
    u = "".join(r.choice(AL) for _ in range(p))
    g = (u * L)[:L]
    h = mut(g, 1, r)
    while rep(h) == rep(g):
        h = mut(g, 1, r)
    best = target(g, h, prof(g, h))
    for _ in range(steps):
        if r.random() < 0.5:
            g2, h2 = mut(g, 1, r), h
        else:
            g2, h2 = g, mut(h, 1, r)
        if rep(g2) == rep(h2):
            continue
        es = prof(g2, h2)
        if beta_hi(es) <= 0.40:
            continue
        lemma_s(g2, h2, "climb")
        val = target(g2, h2, es)
        if val >= best:
            g, h, best = g2, h2, val
    return best


clim = {}
for L, steps in ((12, 2500), (16, 2500), (24, 1500), (32, 1000)):
    bsep = max(climb(L, steps, 100 * L + j, lambda g, h, es: max(sep(g), sep(h))) for j in range(3))
    bd = max(climb(L, steps, 900 * L + j, lambda g, h, es: min(es)) for j in range(3))
    clim[L] = (bsep, tau_star(L), bd, round(log(2.5 * L) / 1.255, 2))
    need(bsep < tau_star(L), "D climb sep L=%d" % L)
    need(1.255 * bd < log(2.5 * L), "D climb d L=%d" % L)
INFO.append("[D] hill-climb (best max-separation, tau_*, best d, d bound): %s" % clim)

# ------------------------------------------------------------------ [E]
grid = list(range(2, 5000)) + sorted({int(1.07 ** k) for k in range(126, 205)})
minmarg = 9.0
for L in grid:
    real = (log(L / 0.40) + log((L - 1) / 0.115)) / 1.255
    minmarg = min(minmarg, tau_star(L) - real)
    need(tau_star(L) > real, "E tau_* > real L=%d" % L)
    need(log(8 * L) <= 1.255 * d0(L), "E d_0 L=%d" % L)
    need(tau0(L) >= tau_star(L), "E tau_0 >= tau_* L=%d" % L)
    need(d0(L) <= d1(L), "E d_0 <= d_1 L=%d" % L)
need(minmarg > 1e-6, "E rounding margin")
need((tau_star(64), tau_star(10 ** 6), tau0(64), tau0(10 ** 6)) == (10, 25, 34, 5922), "E sample values")
first = None
for L in range(2, 9):
    t = tau_star(L)
    for wt in product(range(4), repeat=L - 1):
        w = (0,) + wt
        if all(sum(w[i] != w[(i + s) % L] for i in range(L)) >= t for s in range(1, L)):
            first = L
            break
    if first:
        break
need(first == 7, "E smallest L with a tau_*-separated word")
INFO.append("[E] grid up to %d, min rounding margin %.5f; tau_*-separated words exist from L=%s"
            % (grid[-1], minmarg, first))

# ------------------------------------------------------------------ [F]
for m in range(1, 501):
    tail = sum(comb(m, j) * 59 ** j * 41 ** (m - j) for j in range(m // 2 + 1))
    need(Q(tail, 100 ** m) <= Q(exp(-0.0162 * m)) * (1 + Q(1, 10 ** 12)), "F Lemma C m=%d" % m)

# ------------------------------------------------------------------ [G]
gcases = 0
for k in range(1, 5):
    pairs = [(i, j) for i in range(k) for j in range(i + 1, k)]
    P = len(pairs)
    for sepmask in range(1 << P):
        for outmask in range(1 << P):
            win = {}
            ok = True
            for idx, (i, j) in enumerate(pairs):
                w = i if (outmask >> idx) & 1 else j
                if i == 0 and w != 0:
                    ok = False      # truth (candidate 0) wins every contest it plays
                win[(i, j)] = w
            if not ok:
                continue
            gcases += 1
            issep = {pr: (sepmask >> idx) & 1 for idx, pr in enumerate(pairs)}
            surv = [c for c in range(k)
                    if all(win[pr] == c for pr in pairs if issep[pr] and c in pr)]
            exact = [pr for pr in pairs if not issep[pr] and pr[0] in surv and pr[1] in surv]
            winners = [c for c in surv if all(win[pr] == c for pr in exact if c in pr)]
            need(winners == [0], "G output rule k=%d" % k)
            if all(issep[pr] for pr in pairs if 0 in pr):
                need(surv == [0] and exact == [], "G speed k=%d" % k)
INFO.append("[G] %d abstract tournament cases" % gcases)

# ------------------------------------------------------------------ [H]
hr = random.Random(77)
for trial in range(60):
    L = hr.choice([30, 36, 48, 60])
    s = hr.choice([x for x in range(1, L)])
    q = 1
    a, b = s, L
    while b:
        a, b = b, a % b
    q = a
    u = "".join(hr.choice(AL) for _ in range(q))
    w = mut((u * (L // q))[:L], hr.randrange(0, 4), hr)
    y = mut(rot(w, hr.randrange(L)), hr.randrange(0, 8), hr)
    brute = [ham(y, rot(w, ph)) for ph in range(L)]
    defects = [i for i in range(L) if w[i] != w[(i + s) % L]]
    got = [None] * L
    for start in range(q):            # coset representatives 0..q-1 of <s> = <q>
        ph = start
        val = ham(y, rot(w, ph))
        for _ in range(L // q):
            got[ph] = val
            nxt = (ph + s) % L
            # mm(Y, rot_{ph+s} w) - mm(Y, rot_ph w): only j with (ph + j) in defects
            for i in defects:
                j = (i - ph) % L
                val += (y[j] != w[(i + s) % L]) - (y[j] != w[i])
            ph = nxt
    need(got == brute, "H coset walk L=%d s=%d" % (L, s))

# ------------------------------------------------------------------ [I]
mcr = random.Random(20261224)


def planes(w):
    a = b = 0
    for i, c in enumerate(w):
        v = AL.index(c)
        a |= (v & 1) << i
        b |= (v >> 1) << i
    return a, b


def rotplanes(w):
    return [planes(rot(w, s)) for s in range(len(w))]


def minmm(yp, rp):
    ya, yb = yp
    return min(((ya ^ a) | (yb ^ b)).bit_count() for a, b in rp)


def noisy(w):
    out = []
    for c in w:
        if mcr.random() < 0.05:
            out.append(mcr.choice([x for x in AL if x != c]))
        else:
            out.append(c)
    return "".join(out)


mc_lines = []
NR = 3000
for L, ndef in ((96, 6), (128, 7)):
    while True:
        hl = L // 2
        u = "".join(mcr.choice(AL) for _ in range(hl))
        S = u + mut(u, ndef, mcr)
        sS = sep(S)
        if tau_star(L) <= sS < tau0(L):
            break
    need(tau_star(L) <= sS < tau0(L), "I truth separation in [tau_*, tau_0)")
    defects = [j for j in range(hl) if S[j] != S[j + hl]]
    cands = [mut(S, 1, mcr), mut(S, 2, mcr), mut(S, 3, mcr)]
    healed = list(S)
    healed[hl + defects[0]] = S[defects[0]]
    cands.append("".join(healed))                       # one defect healed: d = 1
    healed2 = list(S)
    for j in defects[:ndef - 1]:
        healed2[hl + j] = S[j]
    cands.append("".join(healed2))                      # all but one healed: nearly a square
    rS = rotplanes(S)
    for gp in cands:
        es = prof(S, gp)
        b = beta_hi(es)
        need(b <= 0.40, "I beta <= 0.40 (SEP*) L=%d" % L)
        rg = rotplanes(gp)
        e1 = e2 = 0
        for _ in range(NR):
            y = planes(noisy(rot(S, mcr.randrange(L))))
            e1 += minmm(y, rS) > minmm(y, rg)
            y = planes(noisy(rot(gp, mcr.randrange(L))))
            e2 += minmm(y, rS) <= minmm(y, rg)
        p1, p2 = e1 / NR, e2 / NR
        band = 5 * sqrt(max(b * (1 - b), 1e-4) / NR) + 3.0 / NR
        need(p1 <= b + band and p2 <= b + band, "I vote error within band of beta L=%d" % L)
        mc_lines.append("L=%d sep(S)=%d tau_*=%d tau_0=%d: d=%d sep(g')=%d beta=%.4f err_S=%.4f err_g'=%.4f"
                        % (L, sS, tau_star(L), tau0(L), min(es), sep(gp), b, p1, p2))

# ------------------------------------------------------------------ report
for line in INFO:
    print(line)
for line in mc_lines:
    print("[I] " + line)
if BAD:
    for x in BAD[:25]:
        print("FAIL:", x)
    print("FAILED: %d of %d checks" % (len(BAD), NCHK))
    sys.exit(1)
print("OK: %d audit checks passed (%d exact vote pairs; %d+%d Lemma S pairs, %d+%d non-SEP*)"
      % (NCHK, vpairs, spairs, fam_pairs, nonsep, fam_ns))
