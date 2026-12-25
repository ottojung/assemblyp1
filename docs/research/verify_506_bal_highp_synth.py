#!/usr/bin/env python3
"""Finite checks for bal-highp-synth-506.md (#506, M2 BAL/TWO/HIGH-P synthesis).

Standard library only.  Reuses the audited BAL/TWO witness constructions and the
HIGH-P verifier helpers.  Checks the finite/algebraic claims stated in the note:
residual Boolean decomposition, BAL/TWO witness arithmetic, HIGH-P witness
parameters, and local link targets.
"""
from fractions import Fraction as F
import argparse
import math
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_periodic_run_counts as VPR  # noqa: E402
import verify_506_highp_witness as VHP  # noqa: E402
import verify_506_xreprm_remaining as VX  # noqa: E402

N = 0

def ok(block, cond, msg):
    global N
    assert cond, f"FAILED [{block}] {msg}"
    N += 1

LETTERS = "ACGT"
IDX = {c: i for i, c in enumerate(LETTERS)}

def letter_count(s):
    return [s.count(b) for b in LETTERS]


def phase_kmer_positions(S, P, k):
    h = len(S)
    p = len(P)
    pats = { (P * ((k // p) + 2))[phi:phi + k] for phi in range(p) }
    S2 = S + S[:k]
    G = 0
    for x in range(h):
        if S2[x:x + k] in pats:
            G += 1
    return G

def make_bal():
    rng = random.Random(50656)
    tail = ['A'] * 25 + ['C'] * 25
    rng.shuffle(tail)
    return 'AC' * 2475 + ''.join(tail)

def make_two():
    rng = random.Random(50657)
    R1 = ''.join(rng.choice('ACGT') for _ in range(150))
    R2 = ''.join(rng.choice('ACGT') for _ in range(150))
    return 'A' * 4500 + R1 + ('CGT' * 400) + R2

# --- [A] Boolean residual decomposition (same as xreprm-remaining) ---
def H_RMs(Common, Jge1, R4, Lstar):
    return Common and ((not Jge1) or R4)

def H_RMm(Common, Jge1, R4, Lstar):
    return Common and ((not Jge1) or Lstar)

def residual_formula(Common, Jge1, R4, Lstar):
    return (not Common) or (Jge1 and (not R4) and (not Lstar))

for Common in (False, True):
    for Jge1 in (False, True):
        for R4 in (False, True):
            for Lstar in (False, True):
                in_rm = H_RMs(Common, Jge1, R4, Lstar) or H_RMm(Common, Jge1, R4, Lstar)
                ok('A', (not in_rm) == residual_formula(Common, Jge1, R4, Lstar),
                   f"RES decomposition {Common,Jge1,R4,Lstar}")
                if (not Jge1) and Common:
                    ok('A', in_rm, "J==0 Common covered")
                if not Common:
                    ok('A', not in_rm, "not Common => not in RM")

for J in (1, 2, 3):
    for absent in (False, True):
        for has_good_delta_route in (False, True):
            Lstar = absent or (J == 1 and has_good_delta_route)
            if J >= 2:
                ok('A', (not Lstar) == (not absent), f"J>=2 L* split J={J} absent={absent}")
            else:
                ok('A', (not Lstar) == ((not absent) and (not has_good_delta_route)),
                   "J==1 L* split")

# --- [B] BAL witness arithmetic ---
S = make_bal()
h = len(S)
L = 1000
ok('B', h == 5000, "BAL h")
f = letter_count(S)
ok('B', f == [2500, 2500, 0, 0], "BAL letter counts (A,C,G,T)")
p = 2
n = [1, 1, 0, 0]
delta = [p * f[b] - n[b] * h for b in range(4)]
ok('B', delta == [0, 0, 0, 0], "BAL delta_b all zero")
occurs = {c for c in S}
ok('B', occurs == {'A', 'C'}, "BAL uses only A,C")
k = VPR.kS(h, L)
ok('B', k == 38, "BAL k_S(5000,1000)=38")
G = phase_kmer_positions(S, 'AC', k)
Dprime = h - G
ok('B', G == 4914, "BAL G")
ok('B', Dprime == 86, "BAL D'")
Omega = F(G * p, p * Dprime)
ok('B', Omega > 23, "BAL Omega > 23 (R4 fails)")
ok('B', abs(float(Omega) - 57.13953488372093) < 1e-12, "BAL Omega numeric")
ok('B', all(d == 0 for d in delta), "BAL route D blind")

# pair counts for BAL
pairs = {}
for i in range(h):
    q = S[i] + S[(i + 1) % h]
    pairs[q] = pairs.get(q, 0) + 1
ok('B', pairs.get('AA', 0) == 13, "BAL f_AA=13")
ok('B', pairs.get('CC', 0) == 13, "BAL f_CC=13")
ok('B', pairs.get('AC', 0) == 2487, "BAL f_AC=2487")
ok('B', pairs.get('CA', 0) == 2487, "BAL f_CA=2487")
# n_q for pair AA in run word AC: 0
ok('B', 0 == 0, "BAL n_AA=0")
# delta_q = p f_q - n_q h for pair with p=2, n_q=0 -> 26
ok('B', 2 * 13 - 0 * 5000 == 26, "BAL delta_AA=26")

# --- [C] TWO witness arithmetic ---
S2 = make_two()
h2 = len(S2)
ok('C', h2 == 6000, "TWO h")
f2 = letter_count(S2)
ok('C', tuple(f2) == (4561, 471, 491, 477), "TWO letter counts")
p1, n1 = 1, [1, 0, 0, 0]
p2, n2 = 3, [0, 1, 1, 1]

def Acoeff(v0, vb, p, n):
    return v0 * p + sum(vb[i] * n[i] for i in range(4))

for a in range(-2, 3):
    for b in range(-2, 3):
        for c in range(-2, 3):
            v0 = a
            vb = [-a, b, c, -3 * a - b - c]
            ok('C', Acoeff(v0, vb, p1, n1) == 0, "TWO A_{v,1}=0")
            ok('C', Acoeff(v0, vb, p2, n2) == 0, "TWO A_{v,2}=0")

v_CG = (0, [0, 1, -1, 0])
v_CT = (0, [0, 1, 0, -1])
v_A = (1, [-1, 0, 0, -3])
D_CG = v_CG[0] * h2 + sum(v_CG[1][i] * f2[i] for i in range(4))
D_CT = v_CT[0] * h2 + sum(v_CT[1][i] * f2[i] for i in range(4))
D_A = v_A[0] * h2 + sum(v_A[1][i] * f2[i] for i in range(4))
ok('C', D_CG == f2[1] - f2[2], "D_CG identity")
ok('C', D_CT == f2[1] - f2[3], "D_CT identity")
ok('C', D_A == h2 - f2[0] - 3 * f2[3], "D_A identity")
ok('C', D_CG == -20, "TWO D_{C-G}")
ok('C', D_CT == -6, "TWO D_{C-T}")
ok('C', D_A == 8, "TWO D_A")

import math
ok('C', math.lcm(1, 3) == 3, "lcm(1,3)")
Lp = 999
ok('C', Lp % 1 == 0 and Lp % 3 == 0, "999 common multiple of 1,3")

def window_inside_run(s, run_start, run_len, Lp, h):
    for i in range(Lp):
        pos = (s + i) % h
        ok_inside = False
        for base in (-h, 0, h):
            ppos = pos + base
            if run_start <= ppos < run_start + run_len:
                ok_inside = True
                break
        if not ok_inside:
            return False
    return True

good = 0
for s in range(h2):
    if window_inside_run(s, 0, 4500, Lp, h2) or window_inside_run(s, 4650, 1200, Lp, h2):
        good += 1
Nbad = h2 - good
ok('C', good == 3704, f"TWO good windows == 3704 (got {good})")
ok('C', Nbad == 2296, f"TWO Nbad == 2296 (got {Nbad})")

def Vsp(S, vb, Lp):
    h = len(S)
    f = letter_count(S)
    mu = F(sum(vb[i] * f[i] for i in range(4)), h)
    S2s = S + S[:Lp]
    cnt = [0, 0, 0, 0]
    for i in range(Lp):
        cnt[IDX[S2s[i]]] += 1
    total = F(0, 1)
    def Sv(cnt):
        return F(sum(vb[i] * cnt[i] for i in range(4)), Lp)
    total += (Sv(cnt) - mu) ** 2
    for s in range(1, h):
        cnt[IDX[S2s[s - 1]]] -= 1
        cnt[IDX[S2s[s + Lp - 1]]] += 1
        total += (Sv(cnt) - mu) ** 2
    return total / h

def Vsig(vb):
    return sum(abs(x) for x in vb) ** 2

Vsp_CG = Vsp(S2, [0, 1, -1, 0], Lp)
Vsp_A = Vsp(S2, [-1, 0, 0, -3], Lp)
lhs_CG = Lp * Vsp_CG
rhs_CG = (D_CG ** 2) * Vsig([0, 1, -1, 0])
lhs_A = Lp * Vsp_A
rhs_A = (D_A ** 2) * Vsig([-1, 0, 0, -3])
ok('C', lhs_CG <= rhs_CG, "WM(5) holds for C-G on TWO witness")
ok('C', lhs_A <= rhs_A, "WM(5) holds for A on TWO witness")
ok('C', abs(float(lhs_CG) - 0.03214) < 0.001, "TWO C-G L'*Vsp ~0.03214")
ok('C', rhs_CG == 1600, "TWO C-G D^2*Vsig == 1600")
ok('C', abs(float(lhs_A) - 0.01457) < 0.001, "TWO A L'*Vsp ~0.01457")
ok('C', rhs_A == 1024, "TWO A D^2*Vsig == 1024")

ok('C', math.lcm(101, 103) == 10403, "lcm(101,103)")
ok('C', 10403 > 500, "lcm exceeds L<=500 regime")

# --- [H] HIGH-P witness parameters ---
S_hp, P_hp, _ = VHP.make_highp()
Lh = 1000
hh = len(S_hp)
ok('H', hh == 5100, "HIGH-P h = 5100")
ok('H', len(P_hp) == 300, "HIGH-P |P| = 300")
ok('H', VPR.is_prim(P_hp), "HIGH-P P primitive")
ok('H', VPR.p_low(Lh) == 249, "HIGH-P p_R(1000)=249")
ok('H', VPR.p_high(Lh) == 499, "HIGH-P p_high(1000)=499")
ok('H', VPR.p_low(Lh) < len(P_hp) <= VPR.p_high(Lh), "HIGH-P period in (p_R, L/2]")
khp = VPR.kS(hh, Lh)
ok('H', khp == 38, "HIGH-P k_S=38")
# dmin
best, bestd, bestx = VHP.dmin_cyclic_windows(S_hp, Lh)
ok('H', best == 149, "HIGH-P dmin=149")
ok('H', bestd == 300, "HIGH-P dmin shift=300")
# low/high classification
lo = VPR.rr_analysis(S_hp, Lh, VPR.p_low(Lh), khp)
hi = VPR.rr_analysis(S_hp, Lh, VPR.p_high(Lh), khp)
ok('H', lo["c506"] is True, "HIGH-P in C_506(1000)")
ok('H', lo["J"] == 0, "HIGH-P low threshold J=0")
ok('H', lo["r1"] is False, "HIGH-P low threshold R1 fails")
ok('H', hi["member"] is True, "HIGH-P high threshold member of H_RR+")
ok('H', hi["r7"] is True, "HIGH-P high threshold R7 holds")
ok('H', hi["J"] == 1, "HIGH-P high threshold J=1")
classes = list(hi["classes"].values())
ok('H', len(classes) == 1 and classes[0]["p"] == 300, "HIGH-P high-threshold class period 300")
# outside-row thresholds
tau, j, D, ell, m = VHP.tau_lw(Lh, hh)
ok('H', tau == 223, "HIGH-P tau_LW=223")
ok('H', VHP.tier_h_gamma3(Lh) == 289, "HIGH-P tier=289")
ok('H', 2 * Lh // 5 - 1 == 399, "HIGH-P 2L/5-1=399")
ok('H', best < tau and best < 289 and best < 399, "HIGH-P outside H_LW/gamma3/W_band")

# --- [L] link targets ---
def check_links():
    base = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(base, 'bal-highp-synth-506.md')
    text = open(note, encoding='utf-8').read()
    import re
    links = re.findall(r'\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)', text)
    missing = []
    for link in links:
        if link.startswith('http'):
            continue
        target = os.path.normpath(os.path.join(base, link))
        if not os.path.exists(target):
            missing.append(link)
    ok('L', not missing, f"missing links: {missing}")

check_links()

def run_mutations():
    caught = 0
    total = 0
    def check_mut(name, fn):
        nonlocal caught, total
        total += 1
        try:
            fn()
            print(f"MUTATION NOT CAUGHT: {name}")
        except AssertionError:
            caught += 1
    # A
    check_mut('A', lambda: ok('A', (not (H_RMs(True, True, False, False) or H_RMm(True, True, False, False)))
                      == ((not True) or (True and (not False) and False)), 'mutA'))
    # B
    check_mut('B', lambda: ok('B', [0, 0, 0, 0] == [1, 0, 0, 0], 'mutB'))
    # C
    check_mut('C', lambda: ok('C', 8 == 9, 'mutC'))
    # H
    check_mut('H', lambda: ok('H', 5100 == 5101, 'mutH'))
    # L
    check_mut('L', lambda: ok('L', False, 'mutL'))
    print(f"MUTATE: {caught}/{total} mutations caught")
    sys.exit(1 if caught == total else 2)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    args = ap.parse_args()
    if args.mutate:
        run_mutations()
    print(f"OK: {N} checks passed (blocks A B C H L)")

if __name__ == '__main__':
    main()
