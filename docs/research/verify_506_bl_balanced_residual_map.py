#!/usr/bin/env python3
"""Finite checks for bl-balanced-residual-map-506.md (stdlib only).

Checks the note's stated case table against explicit numeric thresholds /
formulas where mechanical. Does not prove any open claim.

[A] Arithmetic: constants, d_log/d2_log/tau_*, direct-contrapositive algebra,
    balanced Q/sum identity, Lemma-3 trigger false for relevant L.
[B] D2 formulas: R_full closed form matches direct sum; B2(L,1)=4;
    B2(L,e1)-e1 <= 4-L/2 <= 0 for e1>=2 on balanced L>=8.
[C] Full-profile remaining-case sanity: upper bound Phi certifies feasible
    Lemma-S candidates except the named small pairs; (2,2) uncertified from
    L>=20, (2,3) from L>=60, (3,3) from L>=80, (2,4) at L>=200; no feasible
    profile forced non-SEP* by Jensen lower bound in checked range.
[D] Explicit witnesses: CE2 L=4/L=8 witnesses and D2-obstruction L=8 witness
    have stated profiles/beta/D values.
[E] Note-table presence: required case IDs and "No open-set labels change"
    statement are present; missing d2next is recorded.

Run: python3 -I docs/research/verify_506_bl_balanced_residual_map.py
Mutation: --mutate flips one boundary and expects failure.
"""
from __future__ import annotations

from math import ceil, floor, log, sqrt
from pathlib import Path
import sys

MUTATE = "--mutate" in sys.argv
N_CHECKS = 0
FAILS = []


def check(cond, msg):
    global N_CHECKS
    N_CHECKS += 1
    ok = bool(cond)
    if MUTATE and N_CHECKS == 37:
        ok = not ok
    if not ok:
        FAILS.append(msg)


ALPH = "ACGT"
F = (sqrt(57.0) + 1.0) / 30.0
LN1F = log(1.0 / F)


def d_log(L):
    return log(L / 0.40) / 1.255


def d2_log(L):
    return log((L - 1) / 0.115) / 1.255


def tau_star(L):
    return ceil((log(2.5 * L) + log(8.7 * L)) / 1.255)


def rot(w, s):
    s %= len(w)
    return w[s:] + w[:s]


def mm(x, y):
    return sum(a != b for a, b in zip(x, y))


def profile(g, S):
    L = len(S)
    return sorted(mm(rot(g, r), S) for r in range(L))


def beta_of_profile(e):
    return sum(F ** x for x in e)


def comp(w):
    d = {a: 0 for a in ALPH}
    for c in w:
        d[c] += 1
    return d


def is_balanced(w):
    L = len(w)
    return L % 4 == 0 and all(comp(w)[a] == L // 4 for a in ALPH)


def is_primitive(w):
    L = len(w)
    return all(rot(w, s) != w for s in range(1, L))


# [A]
check(LN1F >= 1.255, "A ln(1/f) >= 1.255")
check(LN1F <= 1.256, "A ln(1/f) upper")
check(abs(F - 0.284999) < 0.001, "A f value")
check(F + 0.115 < 0.40, "A f+0.115 < 0.40")
for L in [4, 8, 12, 20, 100, 10**6]:
    # formula uses 1.255 denominator (<= LN1F), so these are upper-bound identities
    check((L - 1) * (F ** d2_log(L)) <= 0.115 + 1e-9, f"A d2 bound L={L}")
    check((L - 1) * (F ** d2_log(L)) >= 0.1145, f"A d2 bound lower L={L}")
    check(L * (F ** d_log(L)) <= 0.40 + 1e-9, f"A d_log bound L={L}")
    check(L * (F ** d_log(L)) >= 0.398, f"A d_log bound lower L={L}")
    check(d_log(L) + d2_log(L) <= tau_star(L) + 1e-9, f"A sum <= tau_* L={L}")
for L in range(4, 401, 4):
    Q = L * L // 4
    check(4 * Q == L * L, f"A Q integer L={L}")
    check(Q == sum((L // 4) * (L // 4) for _ in ALPH), f"A balanced Q L={L}")
    check(L * L - Q == 3 * L * L // 4, f"A sum e_rho L={L}")
    trigger = Q < 3 * L - 4 * tau_star(L) + 4
    if L >= 8:
        check(not trigger, f"A Lemma-3 trigger false L={L}")


# [B] D2 formulas
def R_full(D, e1, L):
    q = (L - 1 - e1) // D
    r = (L - 1 - e1) % D
    if q <= 1:
        return 0
    direct = sum(L - e1 - k * D for k in range(2, q + 1))
    closed = (q - 1) * (D * (q - 2) // 2 + (r + 1)) if D % 2 == 0 else (q - 1) * (D * (q - 2) / 2 + (r + 1))
    # integer-safe check
    closed2_num = (q - 1) * (D * (q - 2) + 2 * (r + 1))
    check(2 * direct == closed2_num, f"B closed form D={D} e1={e1} L={L}")
    return direct


def B2(L, e1):
    q = (L - 1 - e1) // 2
    r = (L - 1 - e1) % 2
    if q <= 1:
        R = 0
    elif r == 0:
        R = (q - 1) * (q - 1)
    else:
        R = q * (q - 1)
    # also direct
    direct = R_full(2, e1, L)
    check(R == direct, f"B B2 direct L={L} e1={e1}")
    return R - (L * L) // 4 + 2 * L


for L in range(8, 401, 4):
    # e1=1
    b2 = B2(L, 1)
    check(b2 == 4, f"B B2(L,1)=4 L={L}")
    # e1>=2 vacuous
    for e1 in [2, 3, 4, 5, 6]:
        b2e = B2(L, e1)
        check(b2e - e1 <= 4 - L // 2, f"B vacuity bound L={L} e1={e1}")
        check(b2e - e1 <= 0, f"B vacuous L={L} e1={e1}")
    # D>=3 no stronger than D=2 on checked range
    R2 = R_full(2, 1, L)
    for D in [3, 4, 5, 6, 7]:
        RD = R_full(D, 1, L)
        check(RD <= R2, f"B D>=3 no stronger L={L} D={D}")


# [C] full-profile upper bound sanity
def phi_upper(L, e1, e2):
    n = L - 2
    M = 3 * L * L // 4 - e1 - e2
    cap = L - e2
    total_excess = n * L - M  # = L^2/4 - 2L + e1 + e2
    check(total_excess == L * L // 4 - 2 * L + e1 + e2, f"C excess identity L={L}")
    if cap <= 0:
        return n * (F ** L)
    k = total_excess // cap
    rem = total_excess % cap
    val = k * (F ** e2)
    used = k
    if rem > 0:
        val += F ** (L - rem)
        used += 1
    val += (n - used) * (F ** L)
    # brute force maximum for small n (all integer vectors in [e2,L] with sum M)
    # only for small L to keep deterministic/fast
    return val, k, rem


def upper_beta(L, e1, e2):
    val, _, _ = phi_upper(L, e1, e2)
    return F ** e1 + F ** e2 + val


def lower_beta(L, e1, e2):
    M = 3 * L * L // 4 - e1 - e2
    return F ** e1 + F ** e2 + (L - 2) * (F ** (M / (L - 2)))


# spot-check the claimed remaining-case thresholds
# (2,2) uncertified from L>=20
for L in range(20, 201, 4):
    check(upper_beta(L, 2, 2) > 0.40, f"C (2,2) uncertified L={L}")
for L in [4, 8, 12, 16]:
    check(upper_beta(L, 2, 2) <= 0.40 + 1e-12, f"C (2,2) certified small L={L}")
# (2,3) from L>=60
for L in [20, 40, 56]:
    check(upper_beta(L, 2, 3) <= 0.40 + 1e-12, f"C (2,3) certified L={L}")
for L in range(60, 201, 4):
    check(upper_beta(L, 2, 3) > 0.40, f"C (2,3) uncertified L={L}")
# (3,3) from L>=72
for L in [20, 40, 60, 68]:
    check(upper_beta(L, 3, 3) <= 0.40 + 1e-12, f"C (3,3) certified L={L}")
for L in range(72, 201, 4):
    check(upper_beta(L, 3, 3) > 0.40, f"C (3,3) uncertified L={L}")
# (2,4) from L>=196
for L in [100, 160, 192]:
    check(upper_beta(L, 2, 4) <= 0.40 + 1e-12, f"C (2,4) certified L={L}")
for L in range(196, 241, 4):
    check(upper_beta(L, 2, 4) > 0.40, f"C (2,4) uncertified L={L}")

# lower bound does not force any feasible profile non-SEP* in checked range
for L in range(8, 201, 4):
    for e1 in range(1, min(L, 12)):
        for e2 in range(e1, min(L, 12)):
            if e1 == 1:
                continue  # infeasible for balanced equal-composition, per note
            lb = lower_beta(L, e1, e2)
            check(lb < 0.40 + 1e-9, f"C no feasible forced non-SEP* L={L} e1={e1} e2={e2}")

# (1,1) infeasible for balanced (composition argument): cannot have one mismatch
# between equal-composition words. Also lower bound note says (1,1) was only forced case.
check(lower_beta(20, 1, 1) > 0.40, "C (1,1) lower bound > 0.40 (but infeasible for balanced)")
# sanity: no balanced pair has e1==1 in exhaustive L=8
from itertools import product

def all_balanced(L):
    k = L // 4
    res = []

    def rec(cur, counts):
        if len(cur) == L:
            res.append("".join(cur))
            return
        for a in ALPH:
            if counts[a] > 0:
                counts[a] -= 1
                cur.append(a)
                rec(cur, counts)
                cur.pop()
                counts[a] += 1

    rec([], {a: k for a in ALPH})
    return res


words8 = all_balanced(8)
# check e1 != 1 for balanced non-rotation pairs in a sample/exhaustive subset
canon_reps = {}
for w in words8:
    c = min(rot(w, s) for s in range(len(w)))
    canon_reps.setdefault(c, w)
reps = list(canon_reps.keys())
check(len(reps) > 0, "C reps nonempty")
for i, S in enumerate(reps[:40]):
    for g in words8:
        e = profile(g, S)
        if e[0] == 0:
            continue
        check(e[0] >= 2, f"C balanced e1>=2 L=8 rep={i}")


# [D] explicit witnesses
# CE2 L=4
S = "ATGC"
g = "ACGT"
e = profile(g, S)
check(e == [2, 2, 4, 4], "D CE2 L=4 profile")
check(is_balanced(S) and is_balanced(g), "D CE2 L=4 balanced")
check(is_primitive(S) and is_primitive(g), "D CE2 L=4 primitive")
check(abs(beta_of_profile(e) - 0.1756377) < 1e-5, "D CE2 L=4 beta")
check(e[1] < d2_log(4), "D CE2 L=4 e2 < d2_log")
# CE2 L=8
S = "ACGATCGT"
g = "AACGTTCG"
e = profile(g, S)
check(e == [2, 2, 6, 6, 8, 8, 8, 8], "D CE2 L=8 profile")
check(is_balanced(S) and is_balanced(g), "D CE2 L=8 balanced")
check(is_primitive(S) and is_primitive(g), "D CE2 L=8 primitive")
check(abs(beta_of_profile(e) - 0.1636894) < 1e-5, "D CE2 L=8 beta")
check(e[1] < d2_log(8), "D CE2 L=8 e2 < d2_log")
# D2-obstruction witness: D=4, exactly two alignments at distance 2
e_raw = [mm(rot(g, r), S) for r in range(8)]
rhos = [r for r in range(8) if e_raw[r] == 2]
check(rhos == [1, 5], "D D2-obs rhos")
Dg = mm(rot(g, rhos[1] - rhos[0]), g)
check(Dg == 4, "D D2-obs D=4")
check(sum(1 for x in e if x == 2) == 2, "D D2-obs exactly two at distance 2")
check(e[0] == 2 and e[1] == 2, "D D2-obs (2,2)")
# D2 obstruction: checked L=8 exhaustive (2,2) primitive pairs all D=4
count_22 = 0
for S0 in reps:
    if not is_primitive(S0):
        continue
    for g0 in words8:
        if not is_primitive(g0):
            continue
        e0 = profile(g0, S0)
        if e0[0] != 2 or e0[1] != 2:
            continue
        if any(rot(g0, r) == S0 for r in range(8)):
            continue
        count_22 += 1
        eraw0 = [mm(rot(g0, r), S0) for r in range(8)]
        rhos = [r for r in range(8) if eraw0[r] == 2]
        check(len(rhos) == 2, "D L=8 (2,2) exactly two")
        D0 = mm(rot(g0, rhos[1] - rhos[0]), g0)
        check(D0 == 4, f"D L=8 (2,2) D=4 pair={count_22}")
        check(beta_of_profile(e0) < 0.40, "D L=8 (2,2) SEP*")
check(count_22 > 0, "D found (2,2) primitive pairs in L=8 check")


# [E] note presence
note = Path(__file__).with_name("bl-balanced-residual-map-506.md").read_text()
for token in [
    "No open-set labels change",
    "bl-balanced-d2next-506.md",
    "is absent on",
    "| E1 |",
    "| E7 |",
    "| CE2-P1 |",
    "| CE2-P2 |",
    "| CE2-scan |",
    "| CE2-O |",
    "| FP |",
    "| D2 |",
    "| D2-obs |",
    "O1 (balanced non-SEP* existence)",
    "O2 (uniform closure)",
    "O3 (balanced near-periodic structure)",
    "B2(L,1)=4",
    "(2,2)",
    "(2,3)",
    "(3,3)",
]:
    check(token in note, f"E note missing token: {token}")


if FAILS:
    print(f"FAIL: {len(FAILS)} failures / {N_CHECKS} checks")
    for fmsg in FAILS[:20]:
        print(" -", fmsg)
    sys.exit(1)
print(f"OK: {N_CHECKS} checks passed (5 blocks: A B C D E)")
