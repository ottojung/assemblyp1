#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary127-506.md (exact rational arithmetic)."""

from __future__ import annotations

import itertools
from fractions import Fraction
from pathlib import Path

NOTE = "bal-pairmeter-boundary127-506.md"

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

# Family S_{q*u,u}, q=9.
Q_FAM = 9
H_PER_U = 2 * Q_FAM  # 18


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


# --- Family S_{9u,u} ---
# w=9u, h=18u, r=8u, S = A^{u+1} C^{u+1} (AC)^{8u-1}
# AA count u, CC count u, AC count 8u, CA count 8u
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
    """General contiguous-block variance for AA/CC in S_{9u,u}, h=18u, block size u."""
    h = H_PER_U * u
    t = u
    return Fraction(t, h) * (1 - Fraction(t, h)) - Fraction(M_WIN * M_WIN - 1, 3 * M_WIN * h)


def ac_ca_bound() -> Fraction:
    """Proved bound for AC and CA in S_{9u,u}: ((q-1)/(2q))^2 = (8/18)^2 = 16/81."""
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
        assert Fraction(c["AA"], h) == Fraction(1, 18)
        assert Fraction(c["CC"], h) == Fraction(1, 18)
        assert Fraction(c["AC"], h) == Fraction(4, 9)
        assert Fraction(c["CA"], h) == Fraction(4, 9)
    print("[A] family identities OK")

    # [B] bounds and direct window-sum consistency
    assert ac_ca_bound() == Fraction(16, 81)
    assert block_variance(1) == Fraction(17, 324) - Fraction(M_WIN * M_WIN - 1, 54 * M_WIN * 1)
    # direct window-sum consistency (u >= m so window fits; includes odd u)
    for u in [M_WIN, M_WIN + 1, M_WIN + 3]:
        s = family_word(u)
        pairs = pair_list(s)
        h = H_PER_U * u
        assert M_WIN <= h
        # AA/CC exact
        v_aa = actual_vq_exact_from_pairs(pairs, ("AA",), M_WIN)
        v_cc = actual_vq_exact_from_pairs(pairs, ("CC",), M_WIN)
        assert v_aa == block_variance(u)
        assert v_cc == block_variance(u)
        # AC/CA bounds
        v_ac = actual_vq_exact_from_pairs(pairs, ("AC",), M_WIN)
        v_ca = actual_vq_exact_from_pairs(pairs, ("CA",), M_WIN)
        assert v_ac <= ac_ca_bound()
        assert v_ca <= ac_ca_bound()
        # range bound for other subsets
        c = counts(u)
        for rsz in range(1, 4):
            for Q in itertools.combinations(PAIRS, rsz):
                Q = tuple(Q)
                fQ = sum(c[qp] for qp in Q)
                rhoQ = Fraction(fQ, h)
                vq = actual_vq_exact_from_pairs(pairs, Q, M_WIN)
                assert vq <= max(rhoQ, 1 - rhoQ) ** 2
    print("[B] bounds and direct consistency OK")

    # [C] monotonicity
    B4 = b4()
    assert B4 == Fraction(2187, 1093750)
    for margin, Q in inst:
        ab = coeffs(Q, margin)
        assert ab is not None
        Ap, Bp = ab
        assert Ap > 0
        assert 2 * Ap * M_WIN + 3 * Bp > 0
        # coefficient matches direct prefactor
        for u in [M_WIN, M_WIN + 1, 5000]:
            pref_direct = prefactor(Q, margin, u)
            assert pref_direct == Ap * u * u + Bp * u
    print("[C] monotonicity and coeffs OK")

    # [D] true-N boundary
    u_obst = 43656
    u_cert = 43657
    bottleneck = ("delta", ("AA", "AC", "CA"))
    sym = ("delta", ("AC", "CA", "CC"))

    # bottleneck identity at boundaries
    for u in [u_obst, u_cert]:
        vals = []
        for margin, Q in inst:
            ru = ratio_upper(Q, margin, u)
            assert ru is not None
            vals.append((ru, margin, Q))
        vals.sort(reverse=True)
        assert vals[0][1:] == bottleneck or vals[0][1:] == sym
        # top two are the symmetric pair
        top = {vals[0][1:], vals[1][1:]}
        assert top == {bottleneck, sym}

    # obstruction at u_obst for bottleneck (true N lower bound)
    p_obst = prefactor(bottleneck[1], bottleneck[0], u_obst)
    p_cert = prefactor(bottleneck[1], bottleneck[0], u_cert)
    assert p_obst is not None and p_cert is not None
    rlow_obst = p_obst * LN8192_LOWER_5 / budget(u_obst)
    rup_obst = p_obst * LN8192_UPPER_5 / budget(u_obst)
    rup_cert = p_cert * LN8192_UPPER_5 / budget(u_cert)
    assert rlow_obst > 1
    assert rup_obst > 1
    assert rup_cert < 1
    # stated decimal bounds
    assert rlow_obst > Fraction(1000006773, 1000000000)
    assert rup_cert < Fraction(999962629, 1000000000)

    # symmetric bottleneck same numbers
    p_obst2 = prefactor(sym[1], sym[0], u_obst)
    p_cert2 = prefactor(sym[1], sym[0], u_cert)
    assert p_obst2 == p_obst
    assert p_cert2 == p_cert

    # all 24 certified at u_cert
    for margin, Q in inst:
        ru = ratio_upper(Q, margin, u_cert)
        assert ru is not None
        assert ru < 1

    # exact-ln-free reformulation
    assert budget(u_obst) / p_obst < LN8192_LOWER_5
    assert LN8192_UPPER_5 < budget(u_cert) / p_cert

    # n=4 does not resolve obstruction side, n=5 does
    r4_obst = p_obst * LN8192_LOWER_4 / budget(u_obst)
    r5_obst = p_obst * LN8192_LOWER_5 / budget(u_obst)
    assert r4_obst < 1
    assert r5_obst > 1
    assert r4_obst < Fraction(999990486, 1000000000)

    print("[D] true-N boundary OK")

    # [E] infinite tail sanity: check a few larger u values
    for u in [u_cert, u_cert + 1, u_cert + 100, 10**6]:
        for margin, Q in inst:
            ru = ratio_upper(Q, margin, u)
            assert ru is not None
            assert ru < 1
    # obstruction side for all m <= u <= u_obst would be expensive to loop fully;
    # monotonicity + boundary check is the proof. Spot check a few.
    for u in [M_WIN, M_WIN + 1, 20000, u_obst - 1, u_obst]:
        rlow = ratio_lower(bottleneck[1], bottleneck[0], u)
        assert rlow is not None
        assert rlow > 1
    print("[E] tail sanity OK")

    # [L] local links / no-closure markers
    note = (Path(__file__).resolve().parent / NOTE).read_text(encoding="utf-8")
    for ref in [
        "bal-pairmeter-boundary126-506.md",
        "bal-pairmeter-boundary99-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary127.py",
    ]:
        assert ref in note, ref
    for marker in [
        "No closure claim for milestone 2",
        "No closure of BAL, R_BAL, XREP-RM, or milestone 2",
        "No Lean proof",
        "n=4 bracket does not resolve the obstruction side",
        "n=5 bracket does",
    ]:
        assert marker in note, marker
    print("[L] local links and no-closure markers OK")

    print("PASS")


if __name__ == "__main__":
    main()
