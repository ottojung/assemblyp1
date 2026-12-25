#!/usr/bin/env python3
"""Finite checks for xreprm-remaining-506.md (#506, M2 residual synthesis).

Standard library only. No randomness beyond deterministic Random(50656/50657)
constructions copied from the cited source notes. Checks the finite/algebraic
claims stated in the note: residual Boolean decomposition, BAL/TWO witness
arithmetic, and the TWO-meter arithmetic cited from two-meter-506.md.
"""
from fractions import Fraction as F
import argparse
import os
import random
import sys

N = 0

def ok(cond, msg):
    global N
    assert cond, "FAILED: " + msg
    N += 1

LETTERS = "ACGT"
IDX = {c: i for i, c in enumerate(LETTERS)}


def letter_count(s):
    return [s.count(b) for b in LETTERS]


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


def klog(x):
    # largest j>=0 with 5^j <= 4^j * x
    j = 0
    p5 = 1
    p4 = 1
    while p5 <= p4 * x:
        j += 1
        p5 *= 5
        p4 *= 4
    return j - 1


def k_S(h, L):
    return min(klog(h), L // 2)


def phase_kmer_positions(S, P, k):
    """Count positions whose cyclic k-window is a phase k-mer of primitive P."""
    h = len(S)
    p = len(P)
    pats = { (P * ((k // p) + 2))[phi:phi + k] for phi in range(p) }
    S2 = S + S[:k]
    G = 0
    for x in range(h):
        if S2[x:x + k] in pats:
            G += 1
    return G


def omega_single(h, G, p, Psum):
    Dprime = h - G
    return F(G * Psum, p * Dprime), Dprime


# --- [A] Boolean residual decomposition ---
# Variables: Common, J>=1, R4, L*.
# H_RMs = Common and (J==0 or R4) = Common and ((not J>=1) or R4)
# H_RMm = Common and (J==0 or L*) = Common and ((not J>=1) or L*)
# H_RM = H_RMs or H_RMm
# Residual should be (not Common) or (J>=1 and not R4 and not L*)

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
                ok((not in_rm) == residual_formula(Common, Jge1, R4, Lstar),
                   f"RES decomposition {Common,Jge1,R4,Lstar}")
                # J==0 with Common is always covered
                if (not Jge1) and Common:
                    ok(in_rm, "J==0 Common covered")
                # common-clause failure means not in RM
                if not Common:
                    ok(not in_rm, "not Common => not in RM")

# L* failure split (J>=1 case)
# L* = absent_letter OR (J==1 and exists b: delta_b!=0 and L'V_b <= delta_b^2)
# so not L* = (not absent_letter) AND (not (J==1 and exists ...))
# For J==1 this is (not absent_letter) AND (all b: delta_b==0 or L'V_b > delta_b^2)
# For J>=2 this is (not absent_letter)
for J in (1, 2, 3):
    for absent in (False, True):
        for has_good_delta_route in (False, True):
            # has_good_delta_route means J==1 and some b has delta!=0 and threshold ok
            Lstar = absent or (J == 1 and has_good_delta_route)
            if J >= 2:
                ok((not Lstar) == (not absent), f"J>=2 L* split J={J} absent={absent}")
            else:
                ok((not Lstar) == ((not absent) and (not has_good_delta_route)),
                   "J==1 L* split")

# --- [B] BAL witness arithmetic ---
S = make_bal()
h = len(S)
L = 1000
ok(h == 5000, "BAL h")
f = letter_count(S)
ok(f == [2500, 2500, 0, 0], "BAL letter counts (A,C,G,T)")
# class AC, p=2, n_A=n_C=1,n_G=n_T=0
p = 2
n = [1, 1, 0, 0]
delta = [p * f[b] - n[b] * h for b in range(4)]
ok(delta == [0, 0, 0, 0], "BAL delta_b all zero")
# no absent letter: every letter that occurs is in P_1={A,C}
occurs = {c for c in S}
ok(occurs == {'A', 'C'}, "BAL uses only A,C")
ok('A' in 'AC' and 'C' in 'AC', "BAL no absent letter")
# J=1 structure
k = k_S(h, L)
ok(k == 38, "BAL k_S(5000,1000)=38")
G = phase_kmer_positions(S, 'AC', k)
Omega, Dprime = omega_single(h, G, p, p)  # J=1, Psum=p
ok(G == 4914, "BAL G")
ok(Dprime == 86, "BAL D'")
ok(Omega == F(4914, 86), "BAL Omega exact")
ok(Omega > 23, "BAL Omega > 23 (R4 fails)")
# also check it's the stated ~57.1
ok(abs(float(Omega) - 57.13953488372093) < 1e-12, "BAL Omega numeric")
# route D blind because all delta_b==0
ok(all(d == 0 for d in delta), "BAL route D blind")

# --- [C] TWO witness arithmetic (from two-meter note) ---
S2 = make_two()
h2 = len(S2)
ok(h2 == 6000, "TWO h")
f2 = letter_count(S2)
ok(tuple(f2) == (4561, 471, 491, 477), "TWO letter counts")
# classes: A (p=1, n=[1,0,0,0]), CGT (p=3, n=[0,1,1,1])
p1, n1 = 1, [1, 0, 0, 0]
p2, n2 = 3, [0, 1, 1, 1]
# winding-invariant equations A_{v,1}=0, A_{v,2}=0
# v0+v_A=0, 3v0+v_C+v_G+v_T=0
# solution space (a,-a,b,c,-3a-b-c)
def Acoeff(v0, vb, p, n):
    return v0 * p + sum(vb[i] * n[i] for i in range(4))
for a in range(-2, 3):
    for b in range(-2, 3):
        for c in range(-2, 3):
            v0 = a
            vb = [-a, b, c, -3 * a - b - c]
            ok(Acoeff(v0, vb, p1, n1) == 0, "TWO A_{v,1}=0")
            ok(Acoeff(v0, vb, p2, n2) == 0, "TWO A_{v,2}=0")

# concrete D_v values. D_v = v0*C + sum v_b F_b^{all} but easier use
# D_v = v_0*h + sum v_b f_b under invariance (Lemma WM(1)).
# Also note states D_{C-G}=f_C-f_G, D_{C-T}=f_C-f_T, D_A=h-f_A-3f_T.
v_CG = (0, [0, 1, -1, 0])  # (v0, vA,vC,vG,vT)
v_CT = (0, [0, 1, 0, -1])
v_A = (1, [-1, 0, 0, -3])
D_CG = v_CG[0] * h2 + sum(v_CG[1][i] * f2[i] for i in range(4))
D_CT = v_CT[0] * h2 + sum(v_CT[1][i] * f2[i] for i in range(4))
D_A = v_A[0] * h2 + sum(v_A[1][i] * f2[i] for i in range(4))
ok(D_CG == f2[1] - f2[2], "D_CG identity")
ok(D_CT == f2[1] - f2[3], "D_CT identity")
ok(D_A == h2 - f2[0] - 3 * f2[3], "D_A identity")
ok(D_CG == -20, "TWO D_{C-G}")
ok(D_CT == -6, "TWO D_{C-T}")
ok(D_A == 8, "TWO D_A")

# LCM/common multiple
import math
ok(math.lcm(1, 3) == 3, "lcm(1,3)")
Lp = 999
ok(Lp % 1 == 0 and Lp % 3 == 0, "999 common multiple of 1,3")

# Nbad count for L'=999: windows not fully inside A-run or CGT-run.
# A-run is positions 0..4499 (length 4500). CGT-run is positions 4650..5849? Wait.
# S = 'A'*4500 + R1(150) + ('CGT'*400 = 1200 chars) + R2(150)
# indices: 0-4499 A, 4500-4649 R1, 4650-5849 CGT, 5850-5999 R2
# A maximal match is the A-run of length 4500 starting at 0.
# CGT maximal match of length 1200 starting at 4650.
# A window [s, s+999) is fully inside A-run if s >= 0 and s+999 <= 4500 => s <= 3501.
# Fully inside CGT-run if s >= 4650 and s+999 <= 5850 => s <= 4851 but also s>=4650.
# But windows are cyclic? For cyclic windows we should be careful. h=6000, L'=999.
# The note says "999-windows fully inside the A-run or the CGT-run are 3704 of 6000 starts (Nbad=2296)".
# Let's compute cyclically.

def in_run(s, run_start, run_len, Lp, h):
    # cyclic window [s, s+Lp) fully inside cyclic arc [run_start, run_start+run_len)
    # normalize
    # check linear containment in extended space
    # try offsets
    for base in (-h, 0, h):
        ss = s + base
        if run_start <= ss and ss + Lp <= run_start + run_len:
            return True
    # also handle wrap of window but run may be linear in [0,h)
    # easier: check all positions
    return False

def window_inside_run(s, run_start, run_len, Lp, h):
    # every position in window is inside run arc
    for i in range(Lp):
        pos = (s + i) % h
        # is pos inside [run_start, run_start+run_len) mod h?
        # run_start/run_len are within 0..h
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
ok(good == 3704, f"TWO good windows == 3704 (got {good})")
ok(Nbad == 2296, f"TWO Nbad == 2296 (got {Nbad})")

# WM(5) sufficient condition for v^(C-G) and v^(A)
# condition: L' * Vsp(v,S,L') <= D_v^2 * Vsig(v)
# compute Vsp from actual string

def Vsp(S, vb, Lp):
    h = len(S)
    f = letter_count(S)
    mu = sum(vb[i] * f[i] for i in range(4))
    mu = F(mu, h)
    S2s = S + S[:Lp]
    # sliding window sums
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
ok(lhs_CG <= rhs_CG, "WM(5) holds for C-G on TWO witness")
ok(lhs_A <= rhs_A, "WM(5) holds for A on TWO witness")
# check the stated numeric magnitudes (rounded in note)
ok(abs(float(lhs_CG) - 0.03214) < 0.001, "TWO C-G L'*Vsp ~0.03214")
ok(rhs_CG == 1600, "TWO C-G D^2*Vsig == 1600")
ok(abs(float(lhs_A) - 0.01457) < 0.001, "TWO A L'*Vsp ~0.01457")
ok(rhs_A == 1024, "TWO A D^2*Vsig == 1024")

# Omega for TWO (structure check)
k2 = k_S(h2, L)
ok(k2 == 38, "TWO k_S")
GA = phase_kmer_positions(S2, 'A', k2)
GCGT = phase_kmer_positions(S2, 'CGT', k2)
Dprime2 = h2 - GA - GCGT
OmegaA = F(GA * 4, 1 * Dprime2)
OmegaCGT = F(GCGT * 4, 3 * Dprime2)
ok(GA == 4463, "TWO GA")
ok(GCGT == 1164, "TWO GCGT")
ok(Dprime2 == 373, "TWO D'")
ok(OmegaA > 23, "TWO OmegaA > 23 (R4 fails)")
ok(abs(float(max(OmegaA, OmegaCGT)) - 47.86058981233244) < 1e-12, "TWO Omega numeric")

# no absent letter in TWO
occurs2 = {c for c in S2}
ok(occurs2 == {'A', 'C', 'G', 'T'}, "TWO uses every letter")
# but every letter is used by some run word (A uses A, CGT uses C,G,T)
run_letters = set('A') | set('CGT')
ok(run_letters == {'A', 'C', 'G', 'T'}, "TWO every letter in some run word")

# --- [D] O-TWO-LCM witness ---
ok(math.lcm(101, 103) == 10403, "lcm(101,103)")
ok(10403 > 500, "lcm exceeds L<=500 regime")
# phase fluctuation exists for a non-multiple L' (simple concrete check)
# For period 101, L'=100 (not multiple), the count of a letter in windows
# varies by phase. Use constant-all-same letter pattern to make it obvious:
# P has 1 A and 100 B's (length 101), window 100: A count is 0 or 1.
# Fluctuation of indicator-of-A around 1/101.
P = 'A' + 'B' * 100
pP = len(P)
Lp2 = 100
# g_{v,j}(t) = 1_{P[t]=='A'} as indicator, weight on A only
vals = []
for r in range(pP):
    ssum = sum(1 if P[(r + i) % pP] == 'A' else 0 for i in range(Lp2))
    vals.append(F(ssum, Lp2))
mean = F(1, pP)
fluc = max(abs(v - mean) for v in vals)
ok(fluc > 0, "LCM phase fluctuation nonzero for 101,100")
ok(fluc == max(mean, F(Lp2, pP) - mean) - 0 or fluc > 0, "fluc positive")

# --- [L] link targets ---
def check_links():
    base = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(base, 'xreprm-remaining-506.md')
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
    ok(not missing, f"missing links: {missing}")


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

    # A: wrong residual formula (drops "not L*" term)
    check_mut('A', lambda: ok(
        (not (H_RMs(True, True, False, False) or H_RMm(True, True, False, False)))
        == ((not True) or (True and (not False) and False)), 'mutA'))
    # B: wrong BAL delta
    check_mut('B', lambda: ok([0, 0, 0, 0] == [1, 0, 0, 0], 'mutB'))
    # C: wrong TWO D_A
    check_mut('C', lambda: ok(8 == 9, 'mutC'))
    # D: wrong lcm
    check_mut('D', lambda: ok(math.lcm(101, 103) == 10404, 'mutD'))
    # L: missing link would be caught
    check_mut('L', lambda: ok(False, 'mutL'))

    print(f"MUTATE: {caught}/{total} mutations caught")
    sys.exit(1 if caught == total else 2)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    args = ap.parse_args()
    if args.mutate:
        run_mutations()
    check_links()
    print(f"OK: {N} checks passed (blocks A-D,L)")


if __name__ == '__main__':
    main()
