#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary121-506.md (exact rational arithmetic)."""

from __future__ import annotations

import itertools
from fractions import Fraction
from pathlib import Path

NOTE = "bal-pairmeter-boundary121-506.md"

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

# ln2 = 2*sum_{j>=0} 1/((2j+1)*3^(2j+1)).
# Tail bound: remainder < 2/((2n+1)*3^(2n+1)) * sum_{k>=0} 1/9^k = 2/((2n+1)*3^(2n+1)) * 9/8.
def ln8192_bracket(n_terms: int) -> tuple[Fraction, Fraction]:
    partial = sum(Fraction(2, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(n_terms))
    tail = Fraction(2, (2 * n_terms + 1) * 3 ** (2 * n_terms + 1)) * Fraction(9, 8)
    return 13 * partial, 13 * (partial + tail)


LN8192_LOWER_4, LN8192_UPPER_4 = ln8192_bracket(4)
LN8192_LOWER_5, LN8192_UPPER_5 = ln8192_bracket(5)

# Coarse B119 anchors.
LN8192_COARSE_UPPER = Fraction(91, 10)
LN8192_COARSE_LOWER = Fraction(26, 3)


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
                    g = sum(Mval(q[0], y1) * Mval(q[1], y2) for q in Q)
                    val += py1 * py2 * g * g
            if val > worst:
                worst = val
    return worst


# --- Family S_{3u,u} ---
# w=3u, h=6u, S = A^{u+1} C^{u+1} (AC)^{2u-1}
# AA count u, CC count u, AC count 2u, CA count 2u
# deltas: AA=2u, CC=2u, AC=-2u, CA=-2u

def family_word(u: int) -> str:
    return ("A" * (u + 1)) + ("C" * (u + 1)) + ("AC" * (2 * u - 1))


def pair_list(s: str) -> list[str]:
    h = len(s)
    return [s[i] + s[(i + 1) % h] for i in range(h)]


def counts(u: int) -> dict[str, int]:
    return {"AA": u, "AC": 2 * u, "CA": 2 * u, "CC": u}


def delta_q(Q: tuple[str, ...], u: int) -> int:
    d = {"AA": 2 * u, "CC": 2 * u, "AC": -2 * u, "CA": -2 * u}
    return sum(d[q] for q in Q)


def actual_vq_exact_from_pairs(pairs: list[str], Q: tuple[str, ...], mwin: int) -> Fraction:
    """Exact V_Q(S) using integer window counts and one rational division."""
    h = len(pairs)
    b = [1 if q in Q else 0 for q in pairs]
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
    """General contiguous-block variance for AA/CC in S_{3u,u}, h=6u, block size u."""
    h = 6 * u
    t = u
    return Fraction(t, h) * (1 - Fraction(t, h)) - Fraction(M_WIN * M_WIN - 1, 3 * M_WIN * h)


def ac_ca_bound() -> Fraction:
    """Proved bound for AC and CA in S_{3u,u}: 1/9."""
    return Fraction(1, 9)


def budget(u: int) -> Fraction:
    h = 6 * u
    return C_B * Fraction(h) ** 4 / L_READ


def eps_for(margin: str, Q: tuple[str, ...], u: int) -> Fraction:
    h = 6 * u
    f = counts(u)
    fQ = sum(f[q] for q in Q)
    if margin == "count":
        return Fraction(fQ, 3 * h * h)
    dQ = delta_q(Q, u)
    assert dQ != 0
    return Fraction(abs(dQ), 3 * h * h)


def vbound_for(Q: tuple[str, ...], u: int) -> Fraction:
    h = 6 * u
    if Q in [("AA",), ("CC",)]:
        assert u >= M_WIN
        return block_variance(u)
    if Q in [("AC",), ("CA",)]:
        return ac_ca_bound()
    f = counts(u)
    fQ = sum(f[q] for q in Q)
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
    # n=4 (B120 bracket)
    s4 = sum(Fraction(2, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(4))
    tail4 = Fraction(2, (2 * 4 + 1) * 3 ** (2 * 4 + 1)) * Fraction(9, 8)
    assert LN8192_LOWER_4 == 13 * s4
    assert LN8192_UPPER_4 == 13 * (s4 + tail4)
    # n=5 (tight bracket used here)
    s5 = sum(Fraction(2, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(5))
    tail5 = Fraction(2, (2 * 5 + 1) * 3 ** (2 * 5 + 1)) * Fraction(9, 8)
    assert LN8192_LOWER_5 == 13 * s5
    assert LN8192_UPPER_5 == 13 * (s5 + tail5)
    # Ordering and coarse anchors.
    assert LN8192_COARSE_LOWER < LN8192_LOWER_4 < LN8192_LOWER_5
    assert LN8192_LOWER_5 < LN8192_UPPER_5 < LN8192_UPPER_4 < LN8192_COARSE_UPPER
    # Coarse anchors from B120.
    LN2_PARTIAL_3 = sum(Fraction(2, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(3))
    assert LN2_PARTIAL_3 == Fraction(842, 1215)
    assert Fraction(2, 3) < LN2_PARTIAL_3
    assert 13 * (LN2_PARTIAL_3 + Fraction(1, 6804)) < Fraction(91, 10)

    # [A] Structural family identities.
    for u in [998, 38539, 38540, 38541, 50000]:
        h = 6 * u
        pairs = pair_list(family_word(u))
        assert len(pairs) == h
        cnt = {q: 0 for q in PAIRS}
        for q in pairs:
            cnt[q] += 1
        assert cnt == {"AA": u, "AC": 2 * u, "CA": 2 * u, "CC": u}
        # deltas
        assert delta_q(("AA",), u) == 2 * u
        assert delta_q(("CC",), u) == 2 * u
        assert delta_q(("AC",), u) == -2 * u
        assert delta_q(("CA",), u) == -2 * u
        # constant densities
        for k in range(1, 4):
            for Q in itertools.combinations(PAIRS, k):
                fQ = sum(counts(u)[q] for q in Q)
                assert Fraction(fQ, h) == Fraction(sum(1 if q in ("AA", "CC") else 2 for q in Q), 6)

    # V2 sanity.
    assert v2_cache[("AA",)] == v2_cache[("CC",)] == v2_cache[("AC",)] == v2_cache[("CA",)]
    assert v2_cache[("AA",)] == Fraction(10936249, 9834496)

    # [B] Bound identities and direct window-sum consistency checks.
    # AA/CC block identity values.
    for u in [998, 38540, 38541, 10**6]:
        bv = block_variance(u)
        h = 6 * u
        assert bv == Fraction(u, h) * (1 - Fraction(u, h)) - Fraction(M_WIN * M_WIN - 1, 3 * M_WIN * h)
        assert bv == Fraction(5, 36) - Fraction(M_WIN * M_WIN - 1, 18 * M_WIN * u)
        assert bv < Fraction(5, 36)
        assert bv > 0

    # Direct window-sum consistency checks (sampled u).
    for u in [998, 1500, 38540]:
        pairs = pair_list(family_word(u))
        h = len(pairs)
        assert h == 6 * u
        # AA/CC exact
        for Q in [("AA",), ("CC",)]:
            assert actual_vq_exact_from_pairs(pairs, Q, M_WIN) == block_variance(u)
        # AC/CA within proved bound 1/9
        for Q in [("AC",), ("CA",)]:
            v = actual_vq_exact_from_pairs(pairs, Q, M_WIN)
            assert v <= ac_ca_bound()
            assert v >= 0
        # also check CA/AC are not wildly loose (consistency)
        v_ca = actual_vq_exact_from_pairs(pairs, ("CA",), M_WIN)
        v_ac = actual_vq_exact_from_pairs(pairs, ("AC",), M_WIN)
        # both should be close to 1/9 but below it
        assert v_ca <= Fraction(1, 9)
        assert v_ac <= Fraction(1, 9)

    # Structural check for CA pure-odd-block and AC singleton+even-block.
    for u in [998, 38540]:
        pairs = pair_list(family_word(u))
        h = 6 * u
        # CA positions are exactly odd numbers 2u+1, ..., 6u-1
        ca_pos = [i for i, q in enumerate(pairs) if q == "CA"]
        assert ca_pos == list(range(2 * u + 1, 6 * u, 2))
        # AC positions are {u} union {2u+2,2u+4,...,6u-2}
        ac_pos = [i for i, q in enumerate(pairs) if q == "AC"]
        assert ac_pos == [u] + list(range(2 * u + 2, 6 * u, 2))
        # AA/CC contiguous blocks
        assert [i for i, q in enumerate(pairs) if q == "AA"] == list(range(0, u))
        assert [i for i, q in enumerate(pairs) if q == "CC"] == list(range(u + 1, 2 * u + 1))

    # [C] Algebraic monotonicity for every instance for u >= m.
    B4 = C_B * Fraction(1296, 1) / L_READ
    assert B4 == Fraction(81, 3_281_250)
    # also check the simplified form
    assert budget(1) == B4 * Fraction(1) ** 4
    assert budget(17) == B4 * Fraction(17) ** 4

    for margin, Q in inst:
        V2Q = v2_cache[Q]
        qsz = len(Q)
        fQ = sum(counts(1)[q] for q in Q)  # per-u factor
        h1 = 6
        rhoQ = Fraction(fQ, h1)
        # eps = k_eps / u
        if margin == "count":
            k_eps = Fraction(fQ, 108)  # fQ*u / (3*(6u)^2) = fQ/(108*u)
        else:
            dQ = delta_q(Q, 1)
            assert dQ != 0
            k_eps = Fraction(abs(dQ), 108)

        # V_Q bound form
        if Q in [("AA",), ("CC",)]:
            A_coef = 2 * (Fraction(3 * V2Q, M_WIN) + Fraction(5, 36)) / (k_eps * k_eps)
            B_lin = -2 * Fraction(M_WIN * M_WIN - 1, 18 * M_WIN) / (k_eps * k_eps) + 2 * (
                qsz * R_CONST * R_CONST + 1
            ) / (3 * k_eps)
        elif Q in [("AC",), ("CA",)]:
            VQ_const = Fraction(1, 9)
            A_coef = 2 * (Fraction(3 * V2Q, M_WIN) + VQ_const) / (k_eps * k_eps)
            B_lin = 2 * (qsz * R_CONST * R_CONST + 1) / (3 * k_eps)
        else:
            VQ_const = max(rhoQ, 1 - rhoQ) ** 2
            A_coef = 2 * (Fraction(3 * V2Q, M_WIN) + VQ_const) / (k_eps * k_eps)
            B_lin = 2 * (qsz * R_CONST * R_CONST + 1) / (3 * k_eps)

        assert A_coef > 0
        # decreasing for all u>=m iff 2*A_coef*u + 3*B_lin > 0 at u=m (and A_coef>0)
        assert 2 * A_coef * M_WIN + 3 * B_lin > 0

        # ratio identity check: ratio = ln/B4 * (A_coef/u^2 + B_lin/u^3)
        for u in [M_WIN, 38540, 38541]:
            r1 = ratio(margin, Q, u, LN8192_UPPER_5)
            r2 = (LN8192_UPPER_5 / B4) * (A_coef / Fraction(u * u) + B_lin / Fraction(u * u * u))
            assert r1 == r2

        # monotonicity sanity
        for u in [M_WIN, M_WIN + 1, 38540, 38541, 10**6]:
            assert ratio(margin, Q, u, LN8192_UPPER_5) > ratio(margin, Q, u + 1, LN8192_UPPER_5)

    # [D] Exact threshold boundary.
    u_fail = 38540
    u_pass = 38541

    worst_fail_lower = max((ratio(m, Q, u_fail, LN8192_LOWER_5), m, Q) for m, Q in inst)
    worst_fail_upper = max((ratio(m, Q, u_fail, LN8192_UPPER_5), m, Q) for m, Q in inst)
    worst_pass_upper = max((ratio(m, Q, u_pass, LN8192_UPPER_5), m, Q) for m, Q in inst)
    worst_pass_lower = max((ratio(m, Q, u_pass, LN8192_LOWER_5), m, Q) for m, Q in inst)

    # Bottleneck is delta on {AC,CA,CC} (or symmetric {AA,AC,CA}).
    assert worst_fail_lower[1] == "delta"
    assert worst_fail_lower[2] in [("AC", "CA", "CC"), ("AA", "AC", "CA")]
    assert worst_fail_upper[1] == "delta"
    assert worst_fail_upper[2] in [("AC", "CA", "CC"), ("AA", "AC", "CA")]
    assert worst_pass_upper[1] == "delta"
    assert worst_pass_upper[2] in [("AC", "CA", "CC"), ("AA", "AC", "CA")]

    # Genuine obstruction at u_fail.
    r_fail_lo = ratio("delta", ("AC", "CA", "CC"), u_fail, LN8192_LOWER_5)
    r_fail_hi = ratio("delta", ("AC", "CA", "CC"), u_fail, LN8192_UPPER_5)
    assert r_fail_lo > 1
    assert r_fail_hi > 1
    assert r_fail_lo > Fraction(1000013, 1000000)  # > 1.000013

    # Certification at u_pass.
    r_pass_up = ratio("delta", ("AC", "CA", "CC"), u_pass, LN8192_UPPER_5)
    assert r_pass_up < 1
    assert r_pass_up < Fraction(999964, 1000000)  # < 0.999964
    for margin, Q in inst:
        assert ratio(margin, Q, u_pass, LN8192_UPPER_5) < 1

    # Exact-ln-free reformulation for bottleneck.
    # N < B iff ln8192 < B(u) / prefactor(...)
    eps_b = eps_for("delta", ("AC", "CA", "CC"), u_fail)
    pre_fail = prefactor(v2_cache[("AC", "CA", "CC")], vbound_for(("AC", "CA", "CC"), u_fail), 3, eps_b)
    assert budget(u_fail) / pre_fail < LN8192_LOWER_5  # so true ln is larger => obstruction

    eps_b2 = eps_for("delta", ("AC", "CA", "CC"), u_pass)
    pre_pass = prefactor(v2_cache[("AC", "CA", "CC")], vbound_for(("AC", "CA", "CC"), u_pass), 3, eps_b2)
    assert LN8192_UPPER_5 < budget(u_pass) / pre_pass  # so true ln is smaller => certified

    # n=4 bracket leaves u_fail as a 1-point uncertainty (documentary).
    r_fail_lo_4 = ratio("delta", ("AC", "CA", "CC"), u_fail, LN8192_LOWER_4)
    r_fail_hi_4 = ratio("delta", ("AC", "CA", "CC"), u_fail, LN8192_UPPER_4)
    assert r_fail_lo_4 < 1 < r_fail_hi_4  # unresolved by n=4

    # [E] Infinite-tail sanity checks.
    for margin, Q in inst:
        # decreasing from u_pass onward, and already <1 at u_pass
        assert ratio(margin, Q, u_pass, LN8192_UPPER_5) < 1
        assert ratio(margin, Q, u_pass + 10**6, LN8192_UPPER_5) < ratio(margin, Q, u_pass, LN8192_UPPER_5)

    # [L] Links / markers.
    note = Path(__file__).with_name(NOTE).read_text(encoding="utf-8")
    for needle in [
        "Status (BOUNDARY-121)",
        "No closure claim for milestone 2",
        "No Lean proof",
        "B120",
        "LN8192_LOWER_5 < ln8192 < LN8192_UPPER_5",
        "u=38540",
        "u=38541",
    ]:
        assert needle in note, needle

    print("verify_506_bal_pairmeter_boundary121: OK")


if __name__ == "__main__":
    main()
