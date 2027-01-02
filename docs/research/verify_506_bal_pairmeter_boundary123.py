#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary123-506.md (exact rational arithmetic)."""

from __future__ import annotations

import itertools
from fractions import Fraction
from pathlib import Path

NOTE = "bal-pairmeter-boundary123-506.md"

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

# Family S_{q*u,u}, q=5.
Q_FAM = 5
H_PER_U = 2 * Q_FAM  # 10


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


# --- Family S_{5u,u} ---
# w=5u, h=10u, S = A^{u+1} C^{u+1} (AC)^{4u-1}
# AA count u, CC count u, AC count 4u, CA count 4u
# deltas: AA=2u, CC=2u, AC=-2u, CA=-2u

def family_word(u: int) -> str:
    return ("A" * (u + 1)) + ("C" * (u + 1)) + ("AC" * (4 * u - 1))


def pair_list(s: str) -> list[str]:
    h = len(s)
    return [s[i] + s[(i + 1) % h] for i in range(h)]


def counts(u: int) -> dict[str, int]:
    return {"AA": u, "AC": 4 * u, "CA": 4 * u, "CC": u}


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
    """General contiguous-block variance for AA/CC in S_{5u,u}, h=10u, block size u."""
    h = 10 * u
    t = u
    return Fraction(t, h) * (1 - Fraction(t, h)) - Fraction(M_WIN * M_WIN - 1, 3 * M_WIN * h)


def ac_ca_bound() -> Fraction:
    """Proved bound for AC and CA in S_{5u,u}: (4/10)^2 = 4/25."""
    return Fraction(4, 25)


def budget(u: int) -> Fraction:
    h = 10 * u
    return C_B * Fraction(h) ** 4 / L_READ


def eps_for(margin: str, Q: tuple[str, ...], u: int) -> Fraction:
    h = 10 * u
    f = counts(u)
    fQ = sum(f[qp] for qp in Q)
    if margin == "count":
        return Fraction(fQ, 3 * h * h)
    dQ = delta_q(Q, u)
    assert dQ != 0
    return Fraction(abs(dQ), 3 * h * h)


def vbound_for(Q: tuple[str, ...], u: int) -> Fraction:
    h = 10 * u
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
    for u in [998, 41609, 41610, 50000]:
        h = 10 * u
        pairs = pair_list(family_word(u))
        assert len(pairs) == h
        cnt = {qp: 0 for qp in PAIRS}
        for qp in pairs:
            cnt[qp] += 1
        assert cnt == {"AA": u, "AC": 4 * u, "CA": 4 * u, "CC": u}
        assert delta_q(("AA",), u) == 2 * u
        assert delta_q(("CC",), u) == 2 * u
        assert delta_q(("AC",), u) == -2 * u
        assert delta_q(("CA",), u) == -2 * u
        for k in range(1, 4):
            for Q in itertools.combinations(PAIRS, k):
                fQ = sum(counts(u)[qp] for qp in Q)
                assert Fraction(fQ, h) == Fraction(sum(1 if qp in ("AA", "CC") else 4 for qp in Q), 10)

    assert v2_cache[("AA",)] == v2_cache[("CC",)] == v2_cache[("AC",)] == v2_cache[("CA",)]
    assert v2_cache[("AA",)] == Fraction(10936249, 9834496)

    # [B] Bound identities and direct window-sum consistency checks.
    for u in [998, 41609, 41610, 10**6]:
        bv = block_variance(u)
        h = 10 * u
        assert bv == Fraction(u, h) * (1 - Fraction(u, h)) - Fraction(M_WIN * M_WIN - 1, 3 * M_WIN * h)
        assert bv == Fraction(9, 100) - Fraction(M_WIN * M_WIN - 1, 30 * M_WIN * u)
        assert bv < Fraction(9, 100)
        assert bv > 0

    for u in [998, 1501, 41609]:  # include odd u
        pairs = pair_list(family_word(u))
        h = len(pairs)
        assert h == 10 * u
        for Q in [("AA",), ("CC",)]:
            assert actual_vq_exact_from_pairs(pairs, Q, M_WIN) == block_variance(u)
        for Q in [("AC",), ("CA",)]:
            v = actual_vq_exact_from_pairs(pairs, Q, M_WIN)
            assert v <= ac_ca_bound()
            assert v >= 0

    # Structural check for CA pure-odd-block and AC singleton+even-block.
    for u in [998, 999, 41609]:
        pairs = pair_list(family_word(u))
        h = 10 * u
        ca_pos = [i for i, qp in enumerate(pairs) if qp == "CA"]
        assert ca_pos == list(range(2 * u + 1, h, 2))
        ac_pos = [i for i, qp in enumerate(pairs) if qp == "AC"]
        assert ac_pos == [u] + list(range(2 * u + 2, h, 2))
        assert [i for i, qp in enumerate(pairs) if qp == "AA"] == list(range(0, u))
        assert [i for i, qp in enumerate(pairs) if qp == "CC"] == list(range(u + 1, 2 * u + 1))

    # [C] Algebraic monotonicity for every instance for u >= m.
    B4 = C_B * Fraction(H_PER_U ** 4, 1) / L_READ
    assert B4 == Fraction(1, 5250)
    assert B4 == C_B * (10 ** 4) / L_READ
    for margin, Q in inst:
        V2Q = v2_cache[Q]
        qsz = len(Q)
        fQ = sum(counts(1)[qp] for qp in Q)
        h1 = H_PER_U
        rhoQ = Fraction(fQ, h1)
        if margin == "count":
            k_eps = Fraction(fQ, 3 * h1 * h1)
        else:
            dQ = delta_q(Q, 1)
            assert dQ != 0
            k_eps = Fraction(abs(dQ), 3 * h1 * h1)

        if Q in [("AA",), ("CC",)]:
            VQ_const_term = Fraction(9, 100)
            A_coef = 2 * (Fraction(3 * V2Q, M_WIN) + VQ_const_term) / (k_eps * k_eps)
            B_lin = -2 * Fraction(M_WIN * M_WIN - 1, 30 * M_WIN) / (k_eps * k_eps) + 2 * (
                qsz * R_CONST * R_CONST + 1
            ) / (3 * k_eps)
        elif Q in [("AC",), ("CA",)]:
            VQ_const = Fraction(4, 25)
            A_coef = 2 * (Fraction(3 * V2Q, M_WIN) + VQ_const) / (k_eps * k_eps)
            B_lin = 2 * (qsz * R_CONST * R_CONST + 1) / (3 * k_eps)
        else:
            VQ_const = max(rhoQ, 1 - rhoQ) ** 2
            A_coef = 2 * (Fraction(3 * V2Q, M_WIN) + VQ_const) / (k_eps * k_eps)
            B_lin = 2 * (qsz * R_CONST * R_CONST + 1) / (3 * k_eps)

        assert A_coef > 0
        assert 2 * A_coef * M_WIN + 3 * B_lin > 0

        for u in [M_WIN, 41609, 41610]:
            r1 = ratio(margin, Q, u, LN8192_UPPER_5)
            r2 = (LN8192_UPPER_5 / B4) * (A_coef / Fraction(u * u) + B_lin / Fraction(u * u * u))
            assert r1 == r2

    # [D] True-N boundary.
    u_ob = 41609
    u_cert = 41610
    bottleneck = ("delta", ("AA", "AC", "CA"))
    bottleneck_sym = ("delta", ("AC", "CA", "CC"))

    r_lower_ob = ratio(bottleneck[0], bottleneck[1], u_ob, LN8192_LOWER_5)
    r_upper_ob = ratio(bottleneck[0], bottleneck[1], u_ob, LN8192_UPPER_5)
    assert r_lower_ob > 1
    assert r_upper_ob > 1
    assert ratio(bottleneck_sym[0], bottleneck_sym[1], u_ob, LN8192_LOWER_5) == r_lower_ob
    assert ratio(bottleneck_sym[0], bottleneck_sym[1], u_ob, LN8192_UPPER_5) == r_upper_ob

    worst_margin, worst_Q, worst_val = None, None, Fraction(-1)
    for margin, Q in inst:
        r = ratio(margin, Q, u_cert, LN8192_UPPER_5)
        if r > worst_val:
            worst_margin, worst_Q, worst_val = margin, Q, r
        assert r < 1, (margin, Q, float(r))
    assert (worst_margin, worst_Q) in (bottleneck, bottleneck_sym)
    assert worst_val < 1

    worst_ob_margin, worst_ob_Q, worst_ob_val = None, None, Fraction(-1)
    for margin, Q in inst:
        r = ratio(margin, Q, u_ob, LN8192_UPPER_5)
        if r > worst_ob_val:
            worst_ob_margin, worst_ob_Q, worst_ob_val = margin, Q, r
    assert (worst_ob_margin, worst_ob_Q) in (bottleneck, bottleneck_sym)

    def pref(margin, Q, u):
        e = eps_for(margin, Q, u)
        return prefactor(v2_cache[Q], vbound_for(Q, u), len(Q), e)

    p_ob = pref(bottleneck[0], bottleneck[1], u_ob)
    p_cert = pref(bottleneck[0], bottleneck[1], u_cert)
    assert budget(u_ob) / p_ob < LN8192_LOWER_5
    assert LN8192_UPPER_5 < budget(u_cert) / p_cert

    # n=4 also resolves this q=5 threshold (documentary).
    assert ratio(bottleneck[0], bottleneck[1], u_ob, LN8192_LOWER_4) > 1
    assert ratio(bottleneck[0], bottleneck[1], u_cert, LN8192_UPPER_4) < 1

    # [E] Infinite-tail sanity checks.
    for u in [u_cert, u_cert + 1, 10**5, 10**6]:
        for margin, Q in inst:
            assert ratio(margin, Q, u, LN8192_UPPER_5) < 1

    for u in [M_WIN, 10000, 30000, 41609]:
        assert ratio(bottleneck[0], bottleneck[1], u, LN8192_LOWER_5) > 1

    # [L] Local links and no-closure markers.
    note_path = Path(__file__).resolve().parent / NOTE
    note = note_path.read_text(encoding="utf-8")
    for ref in [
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
        "verify_506_bal_pairmeter_boundary123.py",
    ]:
        assert ref in note, ref
    for marker in [
        "No closure claim for milestone 2",
        "No closure of BAL, R_BAL, XREP-RM, or milestone 2",
        "No Lean proof",
        "does not show",
    ]:
        assert marker in note

    print("verify_506_bal_pairmeter_boundary123: OK")
    print(f"  instances={len(inst)}")
    print(f"  n=5 ln bracket: [{float(LN8192_LOWER_5):.12f}, {float(LN8192_UPPER_5):.12f}]")
    print(f"  obstruction u={u_ob} bottleneck {bottleneck} lower/B={float(r_lower_ob):.12f} upper/B={float(r_upper_ob):.12f}")
    print(f"  certified   u={u_cert} bottleneck {worst_margin, worst_Q} upper/B={float(worst_val):.12f}")
    print(f"  n=4 also resolves: lower@ob={float(ratio(bottleneck[0], bottleneck[1], u_ob, LN8192_LOWER_4)):.12f} upper@cert={float(ratio(bottleneck[0], bottleneck[1], u_cert, LN8192_UPPER_4)):.12f}")


if __name__ == "__main__":
    main()
