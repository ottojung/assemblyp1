#!/usr/bin/env python3
"""Exact checks for length-ordered-tournament-506.md (#506, epsilon = 1/20).

[A] Markov step (Lemma 2(a)): Pr_S[P_g'^m >= Q P_S^m] <= 1/Q, exactly, for every
    ordered pair of a small family of C_506(2) members of different lengths.
[B] Chernoff completeness step (Lemma 2(b)): Pr_S[P_S^m < A P_g^m] <= sqrt(A) BC^m,
    and the two-point inequality sum min(P^m, Q^m) >= BC^(2m)/2 used by Lemma LC.
[C] The shortest-unbeaten rule (Lemma 1): exhaustive over abstract instances
    (k <= 4 candidates, lengths in {1,2,3}, every directional relation that is
    sound and complete for the truth), and a phase model of LOTOUR-F steps 1-4
    (U1 from the fast relation, U2 from the menu, the exact phase by increasing
    length with an abort at every possible point; repair R-LO-9).
[D] End-to-end exact check of Theorem LO's union bound on small instances: the
    exact failure probability of the exact length-ordered rule is at most the
    sum of the Markov terms (longer-or-equal rivals) and the completeness terms
    (shorter-or-equal rivals); no term for longer rivals' completeness.
[E] Lemma TS (threshold shift) on one-sided approximate likelihoods, with the
    worst-case rounding term +-1/(2m) of psi (repair R-LO-6).
[F] Constants: error budget (five soundness events and the abort term,
    repair R-LO-3), Q, cheap-phase requirement, exact-phase constant with its
    supremum at t -> 3+ (repair R-LO-4), menu-threshold values.
[G] Step 3b's monotonicity (repair R-LO-1): the ELL parameter grid grows with B,
    Delta_T and the fallback tail do not increase with eta, and eta_p >= eta_B'/2
    for every B' >= B_p.

Standard library only; exact Fractions where it matters. Prints "OK: ..." and
exits 0 on success. With --mutate, false stronger variants of five claims are
checked instead and the script must fail (exit 1). Repaired after the
independent audit (length-ordered-tournament-506-review.md, R-LO-1..R-LO-10).
"""
from fractions import Fraction as Fr
from itertools import product
from math import log, sqrt, ceil, exp, gcd
import random
import sys

MUTATE = "--mutate" in sys.argv[1:]
checks = 0
fails = []


def check(c, msg):
    global checks
    checks += 1
    if not c:
        fails.append(msg)


SIG = "ACGT"
L = 2
KS = Fr(19, 20)
KD = Fr(1, 60)


def cyc_windows(w, l):
    h = len(w)
    return tuple(sorted("".join(w[(i + j) % h] for j in range(l)) for i in range(h)))


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def primitive(w):
    h = len(w)
    return all(w != w[d:] + w[:d] for d in range(1, h) if h % d == 0)


def members(alpha, hs, l):
    """Members of C_506(l) over alpha with lengths in hs (one per rotation class),
    by brute-force fibres."""
    out = []
    for h in hs:
        groups = {}
        for t in product(alpha, repeat=h):
            w = "".join(t)
            groups.setdefault(cyc_windows(w, l), []).append(w)
        seen = set()
        for spec, ws in groups.items():
            classes = {min(rotations(w)) for w in ws}
            if len(classes) == 1:
                rep = classes.pop()
                if primitive(rep) and rep not in seen:
                    seen.add(rep)
                    out.append(rep)
    return out


READS = ["".join(t) for t in product(SIG, repeat=L)]


def law(g):
    h = len(g)
    P = {}
    for y in READS:
        s = Fr(0)
        for i in range(h):
            p = Fr(1)
            for j in range(L):
                p *= KS if g[(i + j) % h] == y[j] else KD
            s += p
        P[y] = s / h
    return P


FAM = members("ACG", [2, 3, 4], L)
LAW = {g: law(g) for g in FAM}
for g in FAM:
    check(sum(LAW[g].values()) == 1, "law sums to 1 " + g)


def ratio_dist(PS, Pg, m):
    """Distribution under PS of prod_r Pg(Y_r)/PS(Y_r) over m iid reads."""
    base = {}
    for y in READS:
        r = Pg[y] / PS[y]
        base[r] = base.get(r, Fr(0)) + PS[y]
    dist = {Fr(1): Fr(1)}
    for _ in range(m):
        nd = {}
        for a, pa in dist.items():
            for b, pb in base.items():
                nd[a * b] = nd.get(a * b, Fr(0)) + pa * pb
        dist = nd
    return dist


def bc(P, Q):
    return sum(sqrt(float(P[y]) * float(Q[y])) for y in READS)


# ---------- [A] Markov ----------
rng = random.Random(50610)
pairs = [(S, g) for S in FAM for g in FAM if S != g]
rng.shuffle(pairs)
nA = 0
for (S, g) in pairs[:160]:
    for m in (1, 2, 3):
        d = ratio_dist(LAW[S], LAW[g], m)
        check(sum(d.values()) == 1, "dist mass")
        mean = sum(r * p for r, p in d.items())
        check(mean == 1, "E_S[ratio] = 1 for %s %s" % (S, g))
        for Q in (Fr(1), Fr(3, 2), Fr(2), Fr(4), Fr(8)):
            pr = sum(p for r, p in d.items() if r >= Q)
            bound = (Fr(1, 2) / Q) if MUTATE else (1 / Q)
            check(pr <= bound, "[A] Markov %s %s m=%d Q=%s" % (S, g, m, Q))
            nA += 1

# ---------- [B] Chernoff and two-point inequality ----------
nB = 0
for (S, g) in pairs[:160]:
    b = bc(LAW[S], LAW[g])
    for m in (1, 2, 3):
        d = ratio_dist(LAW[S], LAW[g], m)   # ratio = P_g^m / P_S^m
        for A in (Fr(1), Fr(2), Fr(4), Fr(16)):
            # event P_S^m < A P_g^m  <=>  ratio > 1/A
            pr = sum(p for r, p in d.items() if r > 1 / A)
            check(float(pr) <= sqrt(float(A)) * b ** m * (1 + 1e-12),
                  "[B] Chernoff %s %s m=%d A=%s" % (S, g, m, A))
            nB += 1
        # sum min(P_S^m, P_g^m) = E_S[min(1, ratio)]
        smin = sum(p * min(Fr(1), r) for r, p in d.items())
        check(float(smin) >= b ** (2 * m) / 2 * (1 - 1e-12), "[B] two-point %s %s" % (S, g))
        nB += 1


# ---------- [C] shortest-unbeaten rule, abstract exhaustive ----------
def rule(lens, R, order=None):
    """Shortest candidate not beaten by any longer-or-equal candidate."""
    k = len(lens)
    unbeaten = [j for j in range(k) if not any((i, j) in R for i in range(k) if i != j)]
    if not unbeaten:
        return None
    return min(unbeaten, key=lambda j: (lens[j], j))


def all_beater(lens, R):
    """Old rule: the unique candidate beating every other one (needs S to beat longer ones)."""
    k = len(lens)
    win = [i for i in range(k) if all((i, j) in R for j in range(k) if j != i)]
    return win[0] if len(win) == 1 else None


nC = 0
bad_old = 0
for k in range(1, 5):
    for lens in product((1, 2, 3), repeat=k):
        allowed = [(i, j) for i in range(k) for j in range(k) if i != j and lens[i] >= lens[j]]
        for s in range(k):
            must = {(s, j) for j in range(k) if j != s and lens[j] <= lens[s]}
            banned = {(i, s) for i in range(k) if i != s}
            free = [p for p in allowed if p not in must and p not in banned]
            for bits in product((0, 1), repeat=len(free)):
                R = set(must) | {p for p, bt in zip(free, bits) if bt}
                out = all_beater(lens, R) if MUTATE else rule(lens, R)
                check(out == s, "[C] rule lens=%s s=%d R=%s" % (lens, s, sorted(R)))
                nC += 1
                if all_beater(lens, R) != s:
                    bad_old += 1
check(bad_old > 0, "[C] old all-beater rule should fail on some sound+complete instance")


def phase_model(lens, R12, R3, RX, abort_after):
    """LOTOUR-F steps 1-4: U1 = not beaten by the fast relation R12, U2 = members of
    U1 not beaten inside U1 by the menu relation R3, then the exact phase on U2 by
    increasing length; an abort after `abort_after` exact contests outputs the
    shortest member of U2."""
    k = len(lens)
    U1 = [j for j in range(k) if not any((i, j) in R12 for i in range(k) if i != j)]
    U2 = [j for j in U1 if not any((i, j) in R3 for i in U1 if i != j)]
    if not U2:
        return None, U2
    order = sorted(U2, key=lambda j: (lens[j], j))
    work = 0
    for u in order:
        beaten = False
        for g in order:
            if g == u or lens[g] < lens[u]:
                continue
            if work >= abort_after:
                return order[0], U2
            work += 1
            if (g, u) in RX:
                beaten = True
        if not beaten:
            return u, U2
    return None, U2


rngC = random.Random(50611)
nP_res = 0
nP_unres = 0
for k in range(2, 4):
    for lens in product((1, 2, 3), repeat=k):
        allowed = [(i, j) for i in range(k) for j in range(k) if i != j and lens[i] >= lens[j]]
        for s in range(k):
            sound = [p for p in allowed if p[1] != s]          # nobody beats S
            le = [j for j in range(k) if j != s and lens[j] <= lens[s]]
            shorter = [j for j in le if lens[j] < lens[s]]
            mustX = {(s, j) for j in le}                       # exact relation complete
            for trial in range(48):
                R12 = {p for p in sound if rngC.random() < 0.4}
                R3 = {p for p in sound if rngC.random() < 0.4}
                RX = set(mustX) | {p for p in sound if p not in mustX and rngC.random() < 0.5}
                out_full, U2 = phase_model(lens, R12, R3, RX, 10 ** 9)
                # a completed exact phase gives S (Lemma 1 on U2), the deterministic
                # cost condition of Theorem LO-F item 2
                check(out_full == s, "[C] completed exact phase gives S")
                nC += 1
                resolved = all(j not in U2 for j in le)
                worst = k * k
                for ab in range(worst + 1):
                    out, _ = phase_model(lens, R12, R3, RX, ab)
                    if resolved:
                        check(out == s, "[C] resolved through steps 1-3: S at every abort point")
                        nP_res += 1
                    nC += 1 if resolved else 0
                if any(j in U2 for j in shorter):
                    # a strictly shorter rival left in U2: the abort at once outputs it
                    out0, _ = phase_model(lens, R12, R3, RX, 0)
                    check((out0 != s) if not MUTATE else (out0 == s),
                          "[C] unresolved truth: an abort can output a wrong candidate")
                    nC += 1
                    nP_unres += 1
check(nP_res > 1000 and nP_unres > 100, "[C] phase-model coverage")

# ---------- [D] end-to-end union bound, exact ----------
SEQS = {}


def seq_probs(g, m):
    key = (g, m)
    if key not in SEQS:
        P = LAW[g]
        SEQS[key] = {ys: _prod(P[y] for y in ys) for ys in product(READS, repeat=m)}
    return SEQS[key]


def _prod(it):
    r = Fr(1)
    for x in it:
        r *= x
    return r


rngD = random.Random(5061)
nD = 0
strict = 0
for trial in range(40):
    m = 2 if trial % 4 else 3
    kk = rngD.randint(2, 4)
    G = rngD.sample(FAM, kk)
    G.sort(key=lambda w: (len(w), w))
    S = rngD.choice(G)
    Q = rngD.choice([Fr(2), Fr(4), Fr(8)])
    tabs = {g: seq_probs(g, m) for g in G}
    fail = Fr(0)
    for ys, pS in tabs[S].items():
        U = [j for j in G if not any(len(i) >= len(j) and i != j and tabs[i][ys] >= Q * tabs[j][ys]
                                     for i in G)]
        out = min(U, key=lambda w: (len(w), G.index(w))) if U else None
        if out != S:
            fail += pS
    bound = Fr(0)
    for g in G:
        if g == S:
            continue
        if len(g) >= len(S):     # soundness (Markov) term
            bound += sum(p for ys, p in tabs[S].items() if tabs[g][ys] >= Q * tabs[S][ys])
        if len(g) <= len(S):     # completeness term
            bound += sum(p for ys, p in tabs[S].items() if not (tabs[S][ys] >= Q * tabs[g][ys]))
    if MUTATE:
        # drop the soundness terms (pretend longer rivals never beat S)
        bound = sum(sum(p for ys, p in tabs[S].items() if not (tabs[S][ys] >= Q * tabs[g][ys]))
                    for g in G if g != S and len(g) <= len(S))
    check(fail <= bound, "[D] union bound trial %d" % trial)
    if fail < bound:
        strict += 1
    nD += 1

# ---------- [E] Lemma SH: shifted threshold ----------
nE = 0
rngE = random.Random(5062)
for (g, gp) in pairs[:60]:      # g = beaten (truth for soundness), gp = beater
    Pg, Pgp = LAW[g], LAW[gp]
    for eta in (Fr(1, 10), Fr(1, 2), Fr(2)):
        # adversarial one-sided approximations q~ in [q/(1+eta), q]:
        # deflate the beaten word, keep the beater exact (maximises the bias)
        ug = {y: (1 if rngE.random() < 0.9 else 0) for y in READS}
        ugp = {y: 0 for y in READS}
        qg = {y: Pg[y] / (1 + eta) ** ug[y] for y in READS}
        qgp = {y: Pgp[y] / (1 + eta) ** ugp[y] for y in READS}
        for m in (1, 2, 3):
            # each l^ within 1/(4m), so psi^ within 1/(2m); zeta = ln(1+eta) + 1/(2m)
            zeta = log(1 + float(eta)) + 1 / (2 * m)
            rnd = 1 / (2 * m)       # worst-case rounding of psi^, per read
            # distribution of sum psi under g, psi = ln(qgp/qg); work with ratios
            base = {}
            for y in READS:
                r = qgp[y] / qg[y]
                base[r] = base.get(r, Fr(0)) + Pg[y]
            dist = {Fr(1): Fr(1)}
            for _ in range(m):
                nd = {}
                for a, pa in dist.items():
                    for b2, pb in base.items():
                        nd[a * b2] = nd.get(a * b2, Fr(0)) + pa * pb
                dist = nd
            for theta in (0.5, 1.0, 2.0):
                shift = 0.0 if MUTATE else m * zeta
                # win iff sum psi^ = ln(prod) + m rnd >= theta + shift
                thr = exp(theta + shift - m * rnd)
                pr = sum(float(p) for r, p in dist.items() if float(r) >= thr * (1 - 1e-12))
                check(pr <= exp(-theta) * (1 + 1e-9), "[E] SH soundness %s %s eta=%s m=%d" % (g, gp, eta, m))
                nE += 1
            # completeness under gp: worst one-sided approximation the other way
            qg2 = {y: Pg[y] for y in READS}
            qgp2 = {y: Pgp[y] / (1 + eta) for y in READS}
            b = bc(Pgp, Pg)
            for theta in (0.5, 1.0):
                # rounding against the beater: psi^ = ln(qgp2/qg2) - rnd per read
                thr = exp(theta + m * zeta + m * rnd)
                # Pr_gp[ sum psi^ < theta + m zeta ]
                base2 = {}
                for y in READS:
                    r = qgp2[y] / qg2[y]
                    base2[r] = base2.get(r, Fr(0)) + Pgp[y]
                d2 = {Fr(1): Fr(1)}
                for _ in range(m):
                    nd = {}
                    for a, pa in d2.items():
                        for b2, pb in base2.items():
                            nd[a * b2] = nd.get(a * b2, Fr(0)) + pa * pb
                    d2 = nd
                pr = sum(float(p) for r, p in d2.items() if float(r) < thr)
                bound = exp((theta + 2 * m * zeta) / 2) * b ** m
                check(pr <= bound * (1 + 1e-9), "[E] SH completeness")
                nE += 1

# ---------- [F] constants ----------
LN2_LO, LN2_HI = Fr(6931471, 10 ** 7), Fr(6931472, 10 ** 7)


def ln_hi(x):
    return log(x) * (1 + 1e-12) + 1e-15


nF = 0
worstC2 = 0.0
worst_cheap = 0.0
for k in range(1, 17):
    # error budget (Theorem LO-F, repair R-LO-3): first half 1/2; soundness per rival
    # cheap, table, step 3b, exact 1/(64k) each + menu 1/(8k); completeness per rival
    # 1/(8k); abort of the deciding item 1/(16k^2) per rival
    tot5 = Fr(1, 2) + Fr(k - 1) * (Fr(4, 64 * k) + Fr(1, 8 * k)) + Fr(k - 1, 8 * k) + Fr(k - 1, 16 * k * k)
    tot4 = Fr(1, 2) + Fr(k - 1) * (Fr(3, 64 * k) + Fr(1, 8 * k)) + Fr(k - 1, 8 * k) + Fr(k - 1, 16 * k * k)
    if MUTATE:
        tot5 = Fr(1, 2) + Fr(k - 1) * (Fr(4, 32 * k) + Fr(1, 4 * k)) + Fr(k - 1, 4 * k) + Fr(k - 1, 8 * k * k)
    check(tot5 <= Fr(797, 1000), "[F] budget (five events) k=%d: %s" % (k, tot5))
    check(tot4 <= Fr(782, 1000), "[F] budget (four events) k=%d: %s" % (k, tot4))
    nF += 2
    tgrid = [ti / 10.0 for ti in range(30, 3001)] + [i + 1e-9 for i in range(3, 301)]
    for t in tgrid:
        s = ceil(t - 1e-12)              # 2^-s <= delta = 2^-t
        # Q = 2^(s+10): 1/Q <= delta/1024 <= delta/(64k)
        check(2.0 ** (-(s + 10)) <= 2.0 ** (-t) / (64 * k) * (1 + 1e-12), "[F] Q")
        # cheap completeness: m' D_B >= 1 + (1/2) ln(64k/delta) + ln(8k/delta) <= 4.2 t
        need = 1 + 0.5 * (t * log(2) + ln_hi(64 * k)) + (t * log(2) + ln_hi(8 * k))
        worst_cheap = max(worst_cheap, need / t)
        check(need <= 4.2 * t, "[F] cheap requirement t=%s k=%d" % (t, k))
        # exact/table completeness via Lemma LC: sqrt(Q) e^{-n2 D_B} <= delta/(8k)
        # needs (s+10) ln2/2 + ln(8k) + t ln2 <= C2 (t-2) ln2/4
        lhs = (s + 10) * log(2) / 2 + ln_hi(8 * k) + t * log(2)
        worstC2 = max(worstC2, lhs / ((t - 2) * log(2) / 4))
        nF += 2
C2 = 72
check(worstC2 <= C2, "[F] exact-phase constant %.3f <= %d" % (worstC2, C2))
check(abs(worstC2 - 68.0) < 0.01, "[F] supremum 68.0 of the exact-phase constant (t -> 3+)")
check(worst_cheap <= 4.2, "[F] cheap requirement <= 4.2 t")
nF += 3
# Theorem G's floor with the menu target delta/(8k): Gamma <= G0' C, worst at t = 3
G0p = min((t - 2) * log(2) / (4 * ((225 / 98) * (t * log(2) + log(128) + 0.5) + 1 / (2 * lc * lc)))
          for t in [3 + i / 10 for i in range(0, 300)] for lc in (2, 3, 10))
check(G0p >= 0.0100, "[F] G0' = %.5f C" % G0p)
# one-marginal automatic range: ln(8k/delta)+1/2 <= 2.478 t (t >= 3, k <= 16)
a8 = max((t * log(2) + log(128) + 0.5) / t for t in [3 + i / 100 for i in range(0, 30000)])
check(a8 <= 2.478, "[F] ln(8k/delta)+1/2 <= 2.478 t (%.4f)" % a8)
CcB = 5.716e9
L1p = (49 / 225) * CcB / (2.478 + 0.004)
check(L1p >= 5.0e8, "[F] L1' = %.4g" % L1p)
nF += 3

# ---------- [G] step 3b monotonicity ----------
nG = 0


def delta_T(h, eta):
    """least Delta >= 0 with h 57^-(Delta+1) <= eta (exact)."""
    d = 0
    while Fr(h, 57 ** (d + 1)) > eta:
        d += 1
    return d


def binom_pmf(n, p):
    out = [Fr(0)] * (n + 1)
    for j in range(n + 1):
        c = 1
        for i in range(j):
            c = c * (n - i) // (i + 1)
        out[j] = c * p ** j * (1 - p) ** (n - j)
    return out


def tail_gt(Ln, dd, thr):
    # Pr[Bin(Ln - dd, 1/20) + Bin(dd, 59/60) > thr], exact
    a = binom_pmf(Ln - dd, Fr(1, 20))
    b = binom_pmf(dd, Fr(59, 60))
    return sum(pa * pb for i, pa in enumerate(a) for j, pb in enumerate(b) if i + j > thr)


def grid(Bv, Lv, W, V):
    """ELL grid points (l, e, R_cl) at bound Bv: 4^l <= Bv^3, gate s W V(l, e) <= Bv^3."""
    pts = set()
    l = 1
    while 4 ** l <= Bv ** 3 and l <= Lv:
        s = Lv // l
        for e in range(0, l + 1):
            if s * W * V(l, e) <= Bv ** 3:
                r = 0
                while r <= Lv:
                    pts.add((l, e, r))
                    r = 1 if r == 0 else 2 * r
        l += 1
    return pts


def Vfun(l, e):
    tot = 0
    for j in range(e + 1):
        c = 1
        for i in range(j):
            c = c * (l - i) // (i + 1)
        tot += c * 3 ** j
    return tot


for h in (3, 7, 40, 500, 10 ** 6):
    etas = [Fr(49, 225) / Fr(x) ** 2 for x in (h * h, 6 * h, 2 * h, h)] + [Fr(1, 10), Fr(1, 2)]
    etas.sort()
    ds = [delta_T(h, e) for e in etas]
    check(all(ds[i] >= ds[i + 1] for i in range(len(ds) - 1)), "[G] Delta_T non-increasing in eta")
    nG += 1
for Ln in (6, 12):
    for dd in (0, 2, 5):
        for R in (3, 6, 9):
            vals = [tail_gt(Ln, dd, R - D) for D in range(0, 4)]
            # a smaller Delta_T (larger eta) gives a smaller fallback tail
            check(all(vals[i] <= vals[i + 1] for i in range(3)), "[G] fallback tail monotone in Delta")
            nG += 1
for Lv in (8, 20):
    for W in (3, 10):
        for (B1, B2) in ((9, 12), (12, 40), (20, 20), (25, 300)):
            g1, g2 = grid(B1, Lv, W, Vfun), grid(B2, Lv, W, Vfun)
            if MUTATE:
                check(g2 <= g1, "[G] grid monotone downward (false)")
            else:
                check(g1 <= g2, "[G] grid at B' contained in grid at B_n for B' <= B_n")
            nG += 1
for h in range(3, 30):
    for hp in range(3, h):
        lcm = h * hp // gcd(h, hp)
        etap = Fr(49, 225) / Fr(lcm) ** 2
        for Bp in (h, h + 1, 2 * h, 10 * h):
            check(etap >= Fr(49, 225) / Fr(Bp) ** 4, "[G] eta_p >= eta_B'/2 for B' >= B_p")
            nG += 1

print_counts = "A=%d B=%d C=%d (phase model: resolved %d, unresolved %d) D=%d (strict %d) E=%d F=%d G=%d; family %d words" % (
    nA, nB, nC, nP_res, nP_unres, nD, strict, nE, nF, nG, len(FAM))
if fails:
    blocks = {}
    for f in fails:
        blocks[f[:3]] = blocks.get(f[:3], 0) + 1
    print("failures by block: " + ", ".join("%s %d" % kv for kv in sorted(blocks.items())))
    print("FAIL: %d of %d checks failed (%s); first: %s" % (len(fails), checks, print_counts, fails[0]))
    sys.exit(1)
print("OK: %d checks passed (%s); worst exact-phase constant %.2f, worst cheap ratio %.3f t, G0' %.5f C, L1' %.4g"
      % (checks, print_counts, worstC2, worst_cheap, G0p, L1p))
