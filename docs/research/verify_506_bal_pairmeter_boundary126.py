#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary126-506.md (exact rational arithmetic)."""

from __future__ import annotations

import itertools
from fractions import Fraction
from pathlib import Path

NOTE = "bal-pairmeter-boundary126-506.md"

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

# Family S_{q*u,u}, q=8.
Q_FAM = 8
H_PER_U = 2 * Q_FAM  # 16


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


# --- Family S_{8u,u} ---
# w=8u, h=16u, r=7u, S = A^{u+1} C^{u+1} (AC)^{7u-1}
# AA count u, CC count u, AC count 7u, CA count 7u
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
    """General contiguous-block variance for AA/CC in S_{8u,u}, h=16u, block size u."""
    h = H_PER_U * u
    t = u
    return Fraction(t, h) * (1 - Fraction(t, h)) - Fraction(M_WIN * M_WIN - 1, 3 * M_WIN * h)


def ac_ca_bound() -> Fraction:
    """Proved bound for AC and CA in S_{8u,u}: ((q-1)/(2q))^2 = (7/16)^2 = 49/256."""
    return (Fraction(Q_FAM - 1, 2 * Q_FAM)) ** 2


def budget(u: int) -> Fraction:
    h = H_PER_U * u
    return C_B * Fraction(h) ** 4 / L_READ


def eps_for(margin: str, Q: tuple[str, ...], u: int) -> Fraction:
    h = H_PER_U * u
    f = counts(u)
    fQ = sum(f[qp] for qp in Q)
    if margin == "count":
        return Fraction(fQ, 3 * h * h)
    dQ = delta_q(Q, u)
    assert dQ != 0
    return Fraction(abs(dQ), 3 * h * h)


def vbound_for(Q: tuple[str, ...], u: int) -> Fraction:
    h = H_PER_U * u
    if Q in [("AA",), ("CC",)]:
        assert u >= M_WIN
        return block_variance(u)
    if Q in [("AC",), ("CA",)]:
        return ac_ca_bound()
    f = counts(u)
    fQ = sum(f[qp] for qp in Q)
    rho = Fraction(fQ, h)
    return max(rho, 1 - rho) ** 2


def prefactor(V2Q: Fraction, VQ: Fraction, qsize: int, eps: Fraction) -> Fraction:
    return (
        2 * (3 * V2Q / M_WIN + VQ) / (eps * eps)
        + 2 * (qsize * R_CONST * R_CONST + 1) / (3 * eps)
    )


def N_value(V2Q: Fraction, VQ: Fraction, qsize: int, eps: Fraction, ln_bound: Fraction) -> Fraction:
    return prefactor(V2Q, VQ, qsize, eps) * ln_bound


def all_instances() -> list[tuple[str, tuple[str, ...]]]:
    out = []
    for k in range(1, 4):
        for Q in itertools.combinations(PAIRS, k):
            out.append(("count", Q))
            dQ = delta_q(Q, 1)
            if dQ != 0:
                out.append(("delta", Q))
    return out


def ratio(margin: str, Q: tuple[str, ...], u: int, ln_bound: Fraction) -> Fraction:
    eps = eps_for(margin, Q, u)
    return N_value(v2_cache[Q], vbound_for(Q, u), len(Q), eps, ln_bound) / budget(u)


# Precompute V2 cache.
v2_cache: dict[tuple[str, ...], Fraction] = {}
for k in range(1, 4):
    for Q in itertools.combinations(PAIRS, k):
        v2_cache[Q] = v2_for_set(Q)


def main() -> None:
    inst = all_instances()
    assert len(inst) == 24
    assert sum(1 for m, _ in inst if m == "count") == 14
    assert sum(1 for m, _ in inst if m == "delta") == 10

    # [0] Rational ln(8192) bounds.
    s4 = sum(Fraction(2, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(4))
    tail4 = Fraction(2, (2 * 4 + 1) * 3 ** (2 * 4 + 1)) * Fraction(9, 8)
    assert LN8192_LOWER_4 == 13 * s4
    assert LN8192_UPPER_4 == 13 * (s4 + tail4)
    s5 = sum(Fraction(2, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(5))
    tail5 = Fraction(2, (2 * 5 + 1) * 3 ** (2 * 5 + 1)) * Fraction(9, 8)
    assert LN8192_LOWER_5 == 13 * s5
    assert LN8192_UPPER_5 == 13 * (s5 + tail5)
    assert LN8192_LOWER_4 < LN8192_LOWER_5 < LN8192_UPPER_5 < LN8192_UPPER_4
    LN2_PARTIAL_3 = sum(Fraction(2, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(3))
    assert LN2_PARTIAL_3 == Fraction(842, 1215)
    assert Fraction(2, 3) < LN2_PARTIAL_3
    assert 13 * (LN2_PARTIAL_3 + Fraction(1, 6804)) < Fraction(91, 10)
    assert Fraction(26, 3) < LN8192_LOWER_4
    assert LN8192_UPPER_4 < Fraction(91, 10)

    # [A] Structural family identities.
    for u in [998, 43336, 43337, 50000]:
        h = H_PER_U * u
        pairs = pair_list(family_word(u))
        assert len(pairs) == h
        cnt = {qp: 0 for qp in PAIRS}
        for qp in pairs:
            cnt[qp] += 1
        assert cnt == {"AA": u, "AC": 7 * u, "CA": 7 * u, "CC": u}
        assert delta_q(("AA",), u) == 2 * u
        assert delta_q(("CC",), u) == 2 * u
        assert delta_q(("AC",), u) == -2 * u
        assert delta_q(("CA",), u) == -2 * u
        for k in range(1, 4):
            for Q in itertools.combinations(PAIRS, k):
                fQ = sum(counts(u)[qp] for qp in Q)
                assert Fraction(fQ, h) == Fraction(sum(1 if qp in ("AA", "CC") else 7 for qp in Q), 16)

    assert v2_cache[("AA",)] == v2_cache[("CC",)] == v2_cache[("AC",)] == v2_cache[("CA",)]
    assert v2_cache[("AA",)] == Fraction(10936249, 9834496)

    # [B] Bound identities and direct window-sum consistency checks.
    for u in [998, 43336, 43337, 10**6]:
        bv = block_variance(u)
        h = H_PER_U * u
        assert bv == Fraction(u, h) * (1 - Fraction(u, h)) - Fraction(M_WIN * M_WIN - 1, 3 * M_WIN * h)
        assert bv == Fraction(15, 256) - Fraction(M_WIN * M_WIN - 1, 48 * M_WIN * u)
        assert bv < Fraction(15, 256)
        assert bv > 0

    for u in [998, 1501, 43336]:  # include odd u
        pairs = pair_list(family_word(u))
        h = len(pairs)
        assert h == H_PER_U * u
        for Q in [("AA",), ("CC",)]:
            assert actual_vq_exact_from_pairs(pairs, Q, M_WIN) == block_variance(u)
        for Q in [("AC",), ("CA",)]:
            v = actual_vq_exact_from_pairs(pairs, Q, M_WIN)
            assert v <= ac_ca_bound()
            assert v >= 0

    # Structural check for CA pure-odd-block and AC singleton+even-block.
    for u in [998, 999, 43336]:
        pairs = pair_list(family_word(u))
        h = H_PER_U * u
        ca_pos = [i for i, qp in enumerate(pairs) if qp == "CA"]
        assert ca_pos == list(range(2 * u + 1, h, 2))
        ac_pos = [i for i, qp in enumerate(pairs) if qp == "AC"]
        assert ac_pos == [u] + list(range(2 * u + 2, h, 2))
        assert [i for i, qp in enumerate(pairs) if qp == "AA"] == list(range(0, u))
        assert [i for i, qp in enumerate(pairs) if qp == "CC"] == list(range(u + 1, 2 * u + 1))

    # [C] Algebraic monotonicity for every instance for u >= m.
    B4 = C_B * Fraction(H_PER_U ** 4, 1) / L_READ
    assert B4 == Fraction(2048, 1640625)
    assert B4 == C_B * (16 ** 4) / L_READ
    for margin, Q in inst:
        V2Q = v2_cache[Q]
        qsize = len(Q)
        f = counts(1)
        h1 = H_PER_U
        fQ = sum(f[qp] for qp in Q)
        if margin == "count":
            E = Fraction(fQ, 3 * h1 * h1)
        else:
            E = Fraction(abs(delta_q(Q, 1)), 3 * h1 * h1)
        if Q in [("AA",), ("CC",)]:
            V0 = Fraction(15, 256)
            V1 = -Fraction(M_WIN * M_WIN - 1, 3 * M_WIN * H_PER_U)
        elif Q in [("AC",), ("CA",)]:
            V0 = ac_ca_bound()
            V1 = Fraction(0)
        else:
            rho = Fraction(fQ, h1)
            V0 = max(rho, 1 - rho) ** 2
            V1 = Fraction(0)
        A = 2 * (3 * V2Q / M_WIN + V0) / (E * E)
        Bcoef = 2 * (qsize * R_CONST * R_CONST + 1) / (3 * E) + 2 * V1 / (E * E)
        assert A > 0
        assert 2 * A * M_WIN + 3 * Bcoef > 0
        # Confirm the ratio formula matches direct ratio at sample points.
        for u in [998, 43336, 43337]:
            r_direct = ratio(margin, Q, u, LN8192_UPPER_5)
            r_formula = (LN8192_UPPER_5 / B4) * (A / (u * u) + Bcoef / (u * u * u))
            assert r_direct == r_formula

    # [D] True-N boundary.
    u_obst = 43336
    u_cert = 43337
    bottleneck = ("delta", ("AA", "AC", "CA"))
    bottleneck_sym = ("delta", ("AC", "CA", "CC"))

    # Obstruction at u_obst: lower-bound ratio > 1 for bottleneck (and sym) with n=5.
    for margin, Q in [bottleneck, bottleneck_sym]:
        r_lo = ratio(margin, Q, u_obst, LN8192_LOWER_5)
        r_hi = ratio(margin, Q, u_obst, LN8192_UPPER_5)
        assert r_lo > 1
        assert r_hi > 1
        assert r_lo > Fraction(1000015257, 1000000000)  # > 1.000015257

    # Certification at u_cert: upper-bound ratio < 1 for all 24 instances.
    worst_cert = None
    for margin, Q in inst:
        r = ratio(margin, Q, u_cert, LN8192_UPPER_5)
        if worst_cert is None or r > worst_cert[0]:
            worst_cert = (r, margin, Q)
        assert r < 1
    assert worst_cert[1:] == bottleneck or worst_cert[1:] == bottleneck_sym
    assert worst_cert[0] < Fraction(999970774, 1000000000)  # < 0.999970774

    # Bottleneck identity at both boundary points.
    for u in [u_obst, u_cert]:
        top = sorted(((ratio(margin, Q, u, LN8192_UPPER_5), margin, Q) for margin, Q in inst), reverse=True)
        assert top[0][1:] in (bottleneck, bottleneck_sym)
        assert top[1][1:] in (bottleneck, bottleneck_sym)
        # third is well below 1 (q=8 gives count ('AA','CC') at ~0.8716)
        assert top[2][0] < Fraction(88, 100)

    # Exact-ln-free rational-threshold comparisons (bottleneck).
    margin, Q = bottleneck
    V2Q = v2_cache[Q]
    eps_obst = eps_for(margin, Q, u_obst)
    eps_cert = eps_for(margin, Q, u_cert)
    pf_obst = prefactor(V2Q, vbound_for(Q, u_obst), len(Q), eps_obst)
    pf_cert = prefactor(V2Q, vbound_for(Q, u_cert), len(Q), eps_cert)
    # N_lower/B > 1 <=> LN8192_LOWER_5 > B/pf
    assert LN8192_LOWER_5 > budget(u_obst) / pf_obst
    # N_upper/B < 1 <=> LN8192_UPPER_5 < B/pf
    assert LN8192_UPPER_5 < budget(u_cert) / pf_cert
    # n=4 does NOT resolve the obstruction side (lower bound too weak), but n=4 upper
    # does certify the certification side.
    assert LN8192_LOWER_4 * pf_obst < budget(u_obst)
    assert ratio(bottleneck[0], bottleneck[1], u_obst, LN8192_LOWER_4) < Fraction(999998969, 1000000000)
    assert LN8192_UPPER_4 * pf_cert < budget(u_cert)

    # [E] Infinite-tail sanity checks.
    # At larger u, upper bound remains certified (monotonicity).
    for u in [u_cert, u_cert + 1, 10**6]:
        for margin, Q in inst:
            assert ratio(margin, Q, u, LN8192_UPPER_5) < 1
    # At smaller u (down to m), obstruction remains for bottleneck.
    for u in [M_WIN, 1000, 20000, u_obst]:
        assert ratio(bottleneck[0], bottleneck[1], u, LN8192_LOWER_5) > 1

    # [L] Local links and no-closure markers.
    note = (Path(__file__).resolve().parent / NOTE).read_text(encoding="utf-8")
    for ref in [
        "bal-pairmeter-boundary125-506.md",
        "bal-pairmeter-boundary124-506.md",
        "bal-pairmeter-boundary123-506.md",
        "bal-pairmeter-boundary122-506.md",
        "bal-pairmeter-boundary121-506.md",
        "bal-pairmeter-boundary120-506.md",
        "bal-pairmeter-boundary119-506.md",
        "bal-pairmeter-boundary117-506.md",
        "bal-pairmeter-boundary116-506.md",
        "bal-pairmeter-boundary99-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary126.py",
    ]:
        assert ref in note, ref
    low = note.lower()
    for marker in ["no closure claim", "does not show"]:
        assert marker in low
    assert "M2" in note

    print("verify_506_bal_pairmeter_boundary126: ok")
    print(f"instances={len(inst)} (count=14, delta=10)")
    print(f"ln8192 in [{float(LN8192_LOWER_5)}, {float(LN8192_UPPER_5)}] (n=5 bracket)")
    print(f"bottleneck={bottleneck} (sym {bottleneck_sym})")
    print(f"u_obstruction={u_obst} lower_ratio={float(ratio(bottleneck[0], bottleneck[1], u_obst, LN8192_LOWER_5))}")
    print(f"u_cert={u_cert} upper_ratio={float(ratio(bottleneck[0], bottleneck[1], u_cert, LN8192_UPPER_5))}")
    print(f"n4_obstruction_lower_ratio={float(ratio(bottleneck[0], bottleneck[1], u_obst, LN8192_LOWER_4))} (insufficient)")


if __name__ == "__main__":
    main()
