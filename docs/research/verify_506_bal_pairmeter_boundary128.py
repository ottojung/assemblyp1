#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary128-506.md (exact rational arithmetic)."""

from __future__ import annotations

import itertools
from fractions import Fraction
from pathlib import Path

NOTE = "bal-pairmeter-boundary128-506.md"

# Exact channel and Bernoulli constants at epsilon = 1/20.
K_CH = Fraction(59, 56)
Q0 = Fraction(-1, 56)
PMATCH = Fraction(19, 20)
PERR = Fraction(1, 60)
ALPH = "ACGT"
R_CONST = Fraction(59, 56)
C_B = Fraction(1, 52500)
L_READ = 1000
P = 2
M_WIN = P * ((L_READ - 1) // P)  # 998
PAIRS = ["AA", "AC", "CA", "CC"]

# Family S_{q*u,u}, q=10.
Q_FAM = 10
H_PER_U = 2 * Q_FAM  # 20


# ln2 = 2*sum_{j>=0} 1/((2j+1)*3^(2j+1)).
# Tail bound: remainder < 2/((2n+1)*3^(2n+1)) * sum_{k>=0} 1/9^k = 2/((2n+1)*3^(2n+1)) * 9/8.
def ln8192_bracket(n_terms: int) -> tuple[Fraction, Fraction]:
    partial = sum(Fraction(2, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(n_terms))
    tail = Fraction(2, (2 * n_terms + 1) * 3 ** (2 * n_terms + 1)) * Fraction(9, 8)
    return 13 * partial, 13 * (partial + tail)


LN8192_LOWER_4, LN8192_UPPER_4 = ln8192_bracket(4)
LN8192_LOWER_5, LN8192_UPPER_5 = ln8192_bracket(5)


def Mval(out: str, x: str) -> Fraction:
    return K_CH if out == x else Q0


def chan(y: str, x: str) -> Fraction:
    return PMATCH if y == x else PERR


def v2_for_set(Q: tuple[str, ...]) -> Fraction:
    """Exact V2(Q) = max_r E[G_Q(Y,c)^2 | pair r]."""
    worst = Fraction(-1)
    for r1 in ALPH:
        for r2 in ALPH:
            val = Fraction(0)
            for y1 in ALPH:
                py1 = chan(y1, r1)
                for y2 in ALPH:
                    py2 = chan(y2, r2)
                    g = sum(Mval(qp[0], y1) * Mval(qp[1], y2) for qp in Q)
                    val += py1 * py2 * g * g
            if val > worst:
                worst = val
    return worst


# --- Family S_{10u,u} ---
# w=10u, h=20u, r=9u, S = A^{u+1} C^{u+1} (AC)^{9u-1}
# AA count u, CC count u, AC count 9u, CA count 9u
# deltas: AA=2u, CC=2u, AC=-2u, CA=-2u

def family_word(u: int) -> str:
    r = (Q_FAM - 1) * u
    return ("A" * (u + 1)) + ("C" * (u + 1)) + ("AC" * (r - 1))


def pair_list(s: str) -> list[str]:
    h = len(s)
    return [s[i] + s[(i + 1) % h] for i in range(h)]


def counts(u: int) -> dict[str, int]:
    r = (Q_FAM - 1) * u
    return {"AA": u, "AC": r, "CA": r, "CC": u}


def delta_q(Q: tuple[str, ...], u: int) -> int:
    d = {"AA": 2 * u, "CC": 2 * u, "AC": -2 * u, "CA": -2 * u}
    return sum(d[qp] for qp in Q)


def actual_vq_exact_from_pairs(pairs: list[str], Q: tuple[str, ...], mwin: int) -> Fraction:
    """Exact V_Q(S) using integer window counts and one rational division."""
    h = len(pairs)
    b = [1 if qp in Q else 0 for qp in pairs]
    b2 = b + b
    pref = [0]
    for x in b2:
        pref.append(pref[-1] + x)
    fQ = sum(b)
    num = 0
    for start in range(h):
        c = pref[start + mwin] - pref[start]
        d = c * h - fQ * mwin
        num += d * d
    return Fraction(num, (mwin * mwin) * (h ** 3))


def block_variance(u: int) -> Fraction:
    """General contiguous-block variance for AA/CC in S_{10u,u}, h=20u, block size u."""
    h = H_PER_U * u
    t = u
    return Fraction(t, h) * (1 - Fraction(t, h)) - Fraction(M_WIN * M_WIN - 1, 3 * M_WIN * h)


def ac_ca_bound() -> Fraction:
    """Proved bound for AC and CA in S_{10u,u}: ((q-1)/(2q))^2 = (9/20)^2 = 81/400."""
    return (Fraction(Q_FAM - 1, 2 * Q_FAM)) ** 2


def budget(u: int) -> Fraction:
    return C_B * (H_PER_U ** 4) * (u ** 4) / L_READ


def b4() -> Fraction:
    return C_B * (H_PER_U ** 4) / L_READ


def vq_bound(Q: tuple[str, ...], u: int) -> Fraction:
    c = counts(u)
    h = H_PER_U * u
    fQ = sum(c[qp] for qp in Q)
    rhoQ = Fraction(fQ, h)
    if Q == ("AA",) or Q == ("CC",):
        return block_variance(u)
    if Q == ("AC",) or Q == ("CA",):
        return ac_ca_bound()
    return max(rhoQ, 1 - rhoQ) ** 2


def eps_margin(Q: tuple[str, ...], margin: str, u: int) -> Fraction | None:
    c = counts(u)
    h = H_PER_U * u
    fQ = sum(c[qp] for qp in Q)
    rhoQ = Fraction(fQ, h)
    if margin == "count":
        return rhoQ / (3 * h)
    dq = abs(delta_q(Q, u))
    if dq == 0:
        return None
    return Fraction(dq, 3 * h * h)


def prefactor(Q: tuple[str, ...], margin: str, u: int) -> Fraction | None:
    eps = eps_margin(Q, margin, u)
    if eps is None:
        return None
    v2 = v2_for_set(Q)
    vq = vq_bound(Q, u)
    return 2 * (3 * v2 / M_WIN + vq) / (eps * eps) + 2 * (len(Q) * R_CONST * R_CONST + 1) / (3 * eps)


def ratio_upper(Q: tuple[str, ...], margin: str, u: int) -> Fraction | None:
    pref = prefactor(Q, margin, u)
    if pref is None:
        return None
    return pref * LN8192_UPPER_5 / budget(u)


def ratio_lower(Q: tuple[str, ...], margin: str, u: int) -> Fraction | None:
    pref = prefactor(Q, margin, u)
    if pref is None:
        return None
    return pref * LN8192_LOWER_5 / budget(u)


def coeffs(Q: tuple[str, ...], margin: str) -> tuple[Fraction, Fraction] | None:
    """Return (A_prime, B_prime) with prefactor = A_prime*u^2 + B_prime*u."""
    v2 = v2_for_set(Q)
    c = counts(1)
    h1 = H_PER_U
    fQ = sum(c[qp] for qp in Q)
    rhoQ = Fraction(fQ, h1)
    if margin == "count":
        E = rhoQ / (3 * H_PER_U)
    else:
        dq = abs(delta_q(Q, 1))
        if dq == 0:
            return None
        E = Fraction(dq, 3 * H_PER_U * H_PER_U)
    if Q == ("AA",) or Q == ("CC",):
        V0 = rhoQ * (1 - rhoQ)
        K = Fraction(M_WIN * M_WIN - 1, 3 * M_WIN * H_PER_U)
        A_prime = Fraction(2 * (3 * v2 / M_WIN + V0), E * E)
        B_prime = Fraction(-2 * K, E * E) + Fraction(2 * (len(Q) * R_CONST * R_CONST + 1), 3 * E)
    elif Q == ("AC",) or Q == ("CA",):
        V0 = ac_ca_bound()
        A_prime = Fraction(2 * (3 * v2 / M_WIN + V0), E * E)
        B_prime = Fraction(2 * (len(Q) * R_CONST * R_CONST + 1), 3 * E)
    else:
        V0 = max(rhoQ, 1 - rhoQ) ** 2
        A_prime = Fraction(2 * (3 * v2 / M_WIN + V0), E * E)
        B_prime = Fraction(2 * (len(Q) * R_CONST * R_CONST + 1), 3 * E)
    return A_prime, B_prime


def instances() -> list[tuple[str, tuple[str, ...]]]:
    out: list[tuple[str, tuple[str, ...]]] = []
    for rsz in range(1, 4):
        for Q in itertools.combinations(PAIRS, rsz):
            Q = tuple(Q)
            out.append(("count", Q))
            if delta_q(Q, 1) != 0:
                out.append(("delta", Q))
    return out


def main() -> None:
    inst = instances()
    assert len(inst) == 24

    # [0] ln8192 bracket
    lo4, hi4 = LN8192_LOWER_4, LN8192_UPPER_4
    lo5, hi5 = LN8192_LOWER_5, LN8192_UPPER_5
    assert lo4 < lo5 < hi5 < hi4
    # Coarse anchors: 2^13=8192, and ln8192 is between 9.0108 and 9.0110
    assert lo5 > Fraction(90108, 10000)
    assert hi5 < Fraction(90110, 10000)
    # n=4/n=5 numeric display sanity
    assert float(lo5) > 9.010898
    assert float(hi5) < 9.010914
    print("[0] ln8192 bracket OK")

    # [A] family structural identities
    for u in [1, 2, 3, 5, 17, M_WIN, M_WIN + 1]:
        s = family_word(u)
        h = H_PER_U * u
        assert len(s) == h
        pairs = pair_list(s)
        c = counts(u)
        # counts
        got = {qp: 0 for qp in PAIRS}
        for qp in pairs:
            got[qp] += 1
        assert got == c
        # deltas
        for Q in [("AA",), ("CC",), ("AC",), ("CA",), ("AA", "AC", "CA"), ("AC", "CA", "CC")]:
            dq = delta_q(Q, u)
            # direct delta from definition: delta_q = p*f_q - n_q*h
            n_q = sum(1 for qp in Q if qp in ("AC", "CA"))
            f_q = sum(c[qp] for qp in Q)
            assert dq == P * f_q - n_q * h
        # constant densities
        assert Fraction(c["AA"], h) == Fraction(1, 20)
        assert Fraction(c["CC"], h) == Fraction(1, 20)
        assert Fraction(c["AC"], h) == Fraction(9, 20)
        assert Fraction(c["CA"], h) == Fraction(9, 20)
    print("[A] family identities OK")

    # [B] bounds and direct window-sum consistency
    # Block variance exact formula sanity (valid when m <= t=u <= h-m, i.e. u>=m)
    for u in [M_WIN, M_WIN + 1, 43912, 43913]:
        bv = block_variance(u)
        # direct check via formula components
        h = H_PER_U * u
        t = u
        assert M_WIN <= t <= h - M_WIN
        bv2 = Fraction(t, h) * (1 - Fraction(t, h)) - Fraction(M_WIN * M_WIN - 1, 3 * M_WIN * h)
        assert bv == bv2
        # positive and less than 1/4
        assert bv > 0
        assert bv < Fraction(1, 4)
    # algebraic identity still matches formula form for any u (sanity)
    for u in [1, 2, 5, 17]:
        h = H_PER_U * u
        t = u
        bv2 = Fraction(t, h) * (1 - Fraction(t, h)) - Fraction(M_WIN * M_WIN - 1, 3 * M_WIN * h)
        assert block_variance(u) == bv2

    # direct V_Q consistency at sampled u (small and boundary-adjacent)
    # include odd u to exercise AC singleton parity branch
    for u in [M_WIN, M_WIN + 1, M_WIN + 3, 43912, 43913]:
        pairs = pair_list(family_word(u))
        # AA/CC exact
        vAA = actual_vq_exact_from_pairs(pairs, ("AA",), M_WIN)
        vCC = actual_vq_exact_from_pairs(pairs, ("CC",), M_WIN)
        assert vAA == block_variance(u)
        assert vCC == block_variance(u)
        # AC/CA within proved bound
        vAC = actual_vq_exact_from_pairs(pairs, ("AC",), M_WIN)
        vCA = actual_vq_exact_from_pairs(pairs, ("CA",), M_WIN)
        assert vAC <= ac_ca_bound()
        assert vCA <= ac_ca_bound()
        assert vAC >= 0
        assert vCA >= 0
        # generic range bound sanity for a mixed subset
        for Q in [("AA", "AC"), ("AA", "AC", "CA"), ("AC", "CA", "CC")]:
            vq = actual_vq_exact_from_pairs(pairs, Q, M_WIN)
            c = counts(u)
            h = H_PER_U * u
            fQ = sum(c[qp] for qp in Q)
            rhoQ = Fraction(fQ, h)
            assert vq <= max(rhoQ, 1 - rhoQ) ** 2
            assert vq >= 0
    print("[B] bounds/direct consistency OK")

    # [C] algebraic monotonicity of ratio for every instance for u>=m
    for margin, Q in inst:
        ab = coeffs(Q, margin)
        assert ab is not None
        A_prime, B_prime = ab
        assert A_prime > 0
        # derivative condition for (A_prime/u^2 + B_prime/u^3) decreasing: 2*A_prime*u + 3*B_prime > 0
        assert 2 * A_prime * M_WIN + 3 * B_prime > 0
        # also confirm at threshold neighborhood
        assert 2 * A_prime * 43912 + 3 * B_prime > 0
    print("[C] monotonicity OK")

    # [D] threshold / bottleneck
    bottleneck = ("delta", ("AA", "AC", "CA"))
    sym_bottleneck = ("delta", ("AC", "CA", "CC"))

    # bottleneck identity at boundaries
    for u in [M_WIN, 43912, 43913]:
        r_b = ratio_upper(bottleneck[1], bottleneck[0], u)
        r_s = ratio_upper(sym_bottleneck[1], sym_bottleneck[0], u)
        assert r_b == r_s
        # bottleneck is maximal among all instances at these points
        for margin, Q in inst:
            ru = ratio_upper(Q, margin, u)
            assert ru is not None
            assert ru <= r_b

    # obstruction side: n=4 lower does NOT resolve at 43912
    r43912_n4_lo = prefactor(bottleneck[1], bottleneck[0], 43912) * LN8192_LOWER_4 / budget(43912)
    assert r43912_n4_lo < 1
    # but n=5 lower DOES resolve obstruction at 43912
    r43912_n5_lo = ratio_lower(bottleneck[1], bottleneck[0], 43912)
    r43912_n5_hi = ratio_upper(bottleneck[1], bottleneck[0], 43912)
    assert r43912_n5_lo > 1
    assert r43912_n5_hi > 1
    # certified side at 43913
    r43913_n5_hi = ratio_upper(bottleneck[1], bottleneck[0], 43913)
    r43913_n5_lo = ratio_lower(bottleneck[1], bottleneck[0], 43913)
    assert r43913_n5_hi < 1
    # every instance certified at 43913 (upper bound)
    for margin, Q in inst:
        ru = ratio_upper(Q, margin, 43913)
        assert ru is not None
        assert ru < 1

    # exact-ln-free rational-threshold comparisons for bottleneck
    p43912 = prefactor(bottleneck[1], bottleneck[0], 43912)
    p43913 = prefactor(bottleneck[1], bottleneck[0], 43913)
    assert budget(43912) / p43912 < LN8192_LOWER_5
    assert LN8192_UPPER_5 < budget(43913) / p43913

    print("[D] threshold/bottleneck OK")
    print(f"  bottleneck = {bottleneck}")
    print(f"  r_lower(43912) = {float(r43912_n5_lo):.12f} ({r43912_n5_lo})")
    print(f"  r_upper(43912) = {float(r43912_n5_hi):.12f}")
    print(f"  r_lower(43913) = {float(r43913_n5_lo):.12f}")
    print(f"  r_upper(43913) = {float(r43913_n5_hi):.12f} ({r43913_n5_hi})")
    print(f"  n4 lower at 43912 = {float(r43912_n4_lo):.12f} (<1, fails obstruction side)")

    # [E] infinite-tail sanity: since decreasing and certified at 43913, spot check larger u
    for u in [43914, 50000, 100000]:
        for margin, Q in inst:
            ru = ratio_upper(Q, margin, u)
            assert ru is not None
            assert ru < 1
    # and obstruction below threshold
    for u in [M_WIN, 1000, 10000, 43912]:
        rl = ratio_lower(bottleneck[1], bottleneck[0], u)
        assert rl > 1
    print("[E] tail/obstruction sanity OK")

    # [L] local links / no-closure markers
    note = (Path(__file__).resolve().parent / NOTE).read_text(encoding="utf-8")
    for token in [
        "BOUNDARY-128",
        "S_{10u,u}",
        "LN8192_LOWER_5 < ln8192 < LN8192_UPPER_5",
        "u=43912",
        "u=43913",
        "No closure claim",
        "B128-Bounds",
    ]:
        assert token in note, token
    # no closure / no promotion language checks (basic)
    lowered = note.lower()
    for bad in ["closes milestone 2", "proves milestone 2", "global closure"]:
        assert bad not in lowered, bad
    print("[L] note markers OK")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
