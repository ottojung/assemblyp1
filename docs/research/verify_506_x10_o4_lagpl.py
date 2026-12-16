#!/usr/bin/env python3
"""Exact finite checks for x10-o4-lagpl-506.md (DS+ position-list obstruction).

Standard library only; integer/Fraction arithmetic; no randomness
(deterministic LCG patterns only).  Blocks:
  [A] constants: K_PL <= 10^9, min-side quadratic bound, E[count] values;
  [B] literal H_d facts at L=20000 (primitive, present sets);
  [C] position-list identity toys (forward/min-side counts = full loop);
  [D] T-conditioned exact means (heuristic arithmetic, labelled);
  [E] note-text and gap-map tokens.
"""
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------- [A] constants ----------
alpha = F(1, 60)
beta = F(14, 15)

# K_PL = 15000 * 200 * (12500/49) * (7/6)  <= 10^9
K_PL = F(15000) * 200 * F(12500, 49) * F(7, 6)
ok(K_PL == F(6250000000, 7), "K_PL value")
ok(K_PL <= 10**9, "K_PL <= 10^9")
# forward-only factor 80: K_fwd = 15000*80*(12500/49)*(7/6) <= 4*10^8
K_fwd = F(15000) * 80 * F(12500, 49) * F(7, 6)
ok(K_fwd == F(2500000000, 7) and K_fwd <= 4 * 10**8, "K_fwd")
# fixed-u coefficient: 15000*200*12500/49
K_u = F(15000) * 200 * F(12500, 49)
ok(K_u == F(37500000000, 49), "K_u value")
ok(F(49, 12500) == F(1, 250) * F(49, 50), "E[r_d] coefficient identity")

# min-side sufficient inequality: 3L/400 >= sqrt(L/2+1/2)/2 for L>=20000
# squared: 9L^2 >= 20000L + 20000 ; increasing for L >= 20000 (deriv 18L-20000 > 0)
for L in (20000, 20001, 100000, 10**6):
    ok(9 * L * L >= 20000 * L + 20000, f"quad at {L}")
ok(18 * 20000 - 20000 > 0, "quad increasing at threshold")

# E[count_a^d] = (L-d)(alpha + beta/L) at L=20000, d=5000
L = 20000
ok(F(L - 5000) * (alpha + beta / L) == F(2507, 10), "Ecount_T at d=5000")
ok(F(L - 5000) * (alpha + beta / L) >= F(L, 80), "Ecount >= L/80 at d=L/4")
# Var bound pieces: range of E[count|x] is beta (m_a=1) -> Var <= beta^2/4 <= 1/4
ok(beta * beta / 4 <= F(1, 4), "beta^2/4 <= 1/4")
# E[min] >= L/200 chain ingredients at L=20000: EX - sqrt(L/2+1/2)/2 >= L/200
# checked via the squared sufficient inequality above plus (L-d)/60 >= L/80.
ok(F(3 * L, 400) == F(L, 80) - F(L, 200), "3L/400 = L/80 - L/200")

# work algebra symbolically: B * (49/12500) * L * u * (L/200) <= Cw*cq*15000*L*(u+lnL)*L
# => B <= Cw cq * 15000*200*12500/49 * (u+lnL)/u ; with (u+lnL)/u <= 7/6 (u>=6 lnL)
ok(F(7, 6) >= 1 + F(1, 6), "7/6 factor")
# ratio DS vs DS+: (3L/4)/(L/200) = 150
ok(F(3, 4) / F(1, 200) == 150, "DS/DS+ cost ratio 150")

# ---------- [B] literal H_d at L=20000 ----------
def word_H(L, d):
    # T at 0, C at d, G at d+1, A elsewhere
    s = ["A"] * L
    s[0] = "T"
    s[d] = "C"
    s[d + 1] = "G"
    return "".join(s)


def is_primitive(s):
    L = len(s)
    for p in range(1, L):
        if L % p == 0 and s == s[:p] * (L // p):
            return False
    return True


def present_TC(s, dmax):
    L = len(s)
    out = []
    for d in range(1, dmax + 1):
        n = sum(1 for i in range(L - d) if s[i] == "T" and s[(i + d) % L] == "C")
        if n >= 1:
            out.append(d)
    return out


for d in (1, 2, 5000):
    s = word_H(20000, d)
    ok(is_primitive(s), f"H_{d} primitive")
    ok(s.count("T") == 1 and s.count("C") == 1 and s.count("G") == 1
       and s.count("A") == 19997, f"H_{d} multiplicities A*")
    ok(present_TC(s, 5000) == [d], f"H_{d} (T,C) present set over [1,5000]")

# ---------- [C] position-list identity toys (deterministic) ----------
def lcg_reads(n, L, seed):
    # deterministic pseudo-random DNA reads
    letters = "ACGT"
    x = seed
    reads = []
    for _ in range(n):
        r = []
        for _i in range(L):
            x = (1103515245 * x + 12345) % (2**31)
            r.append(letters[(x >> 16) % 4])
        reads.append("".join(r))
    return reads


def full_pair_count(read, d, a, c):
    return sum(1 for i in range(len(read) - d)
               if read[i] == a and read[i + d] == c)


def forward_list_count(read, d, a, c):
    # iterate only over positions of a with i < L-d
    pos = [i for i in range(len(read) - d) if read[i] == a]
    return sum(1 for i in pos if read[i + d] == c), len(pos)


def backward_list_count(read, d, a, c):
    L = len(read)
    pos = [j for j in range(d, L) if read[j] == c]
    return sum(1 for j in pos if read[j - d] == a), len(pos)


for (n, L, seed) in ((3, 60, 7), (2, 200, 99), (1, 20000, 12345)):
    reads = lcg_reads(n, L, seed)
    for d in (1, 17, L // 4):
        for (a, c) in (("T", "C"), ("C", "G")):
            tot_full = sum(full_pair_count(r, d, a, c) for r in reads)
            fwd = [forward_list_count(r, d, a, c) for r in reads]
            bwd = [backward_list_count(r, d, a, c) for r in reads]
            ok(sum(v for v, _ in fwd) == tot_full, "forward list = full loop")
            ok(sum(v for v, _ in bwd) == tot_full, "backward list = full loop")
            # min-side cost <= forward cost <= L-d per read; statistic identical
            ok(all(min(cf, cb) <= cf <= L - d
                   for (_, cf), (_, cb) in zip(fwd, bwd)), "min-side <= forward <= L-d")
            # full-loop cost (L-d per read) >= forward cost
            ok(all(cf <= L - d for (_, cf) in fwd), "forward cost <= full-loop cost")

# ---------- [D] T-conditioned exact means (heuristic input) ----------
L = 20000
d = 5000
P_T = alpha + beta / L
P11 = {}
for Nd in (0, 1):
    # (I-MEAN): P11 = alpha^2 + alpha*beta*(m_T+m_C)/L + beta^2*N_d/L, m=1,1
    P11[Nd] = alpha * alpha + alpha * beta * 2 / L + beta * beta * Nd / L
cond = {k: v / P_T for k, v in P11.items()}
ok(cond[1] - cond[0] == F(98, 37605), "delta_cond exact")
ok(cond[0] > alpha and cond[1] > alpha, "cond means above alpha")
# heuristic (normal approx, LABELLED in note): exams ~ u*sigma^2/delta^2
# sigma^2 = cond0*(1-cond0); exact rational value:
sig2 = cond[0] * (1 - cond[0])
ok(sig2 < F(1, 50), "sigma^2 < 1/50")
need = 3 * sig2 / (cond[1] - cond[0]) ** 2  # u=3 heuristic only
ok(F(7000) < need < F(8000), "heuristic exams at u=3 in (7000,8000)")

# ---------- [E] note-text / gap-map tokens ----------
note = (HERE / "x10-o4-lagpl-506.md").read_text()
for tok in ("GROW-IMP-PL", "kind DS+", "position-list", "10^9",
            "O4 stays **OPEN**", "unaudited", "## Ledger"):
    ok(tok in note, f"note token {tok!r}")
gap = (HERE / "m2-gap-map-506.md").read_text()
ok("x10-o4-lagpl-506.md" in gap, "gap map cites lagpl note")
o4 = gap.split("### O4.")[1].split("### O5.")[0]
ok("OPEN" in o4 and "GROW-IMP-PL" in o4, "O4 entry records GROW-IMP-PL, still OPEN")

print(f"OK ({CHECKS} checks)")
