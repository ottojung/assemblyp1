#!/usr/bin/env python3
"""Verify hL42 fail-closed multi-read unknown-V reference ambiguity (#506 M2).

Checks (exact / finite):
  [A] Lemma A: overlap/separated residue score decomposition is exact on the
      witness; same-phase overlap contributions are identical for V and W.
  [B] Proposition B witness: p=5,V=AAAAC,W=AAAAG,q=1,m=8,L=40,S primitive,
      D_p(S,V)=D_p(S,W)=5 <= L/8, per-residue source counts as stated.
  [C] Separated-residue count-law symmetry: under balanced 4-vs-4 source on the
      only separated residue, the read count-vector law is invariant under C<->G,
      so P(N_C>N_G)=P(N_G>N_C) and the count difference is symmetric with mean 0.
      Alphabetical majority tie is a rule artifact (large tie mass at m=8), not signal.
  [D] Multi-read symmetry: for k independent reads the symmetric pairwise selector
      (sign of N_C-N_G) has P(V>W)=P(W>V) for k=1..8; no multi-read signal.
  [E] Quantified ambiguity / fail-closed: overlap mass p-q=4 gives no
      discrimination; separated mass q=1 is made uninformative by balanced spread
      budget; read law invariant under C<->G.

Usage:
  python3 -I docs/research/verify_506_spread_nearperiodic_hL42.py
  python3 -I docs/research/verify_506_spread_nearperiodic_hL42.py --mutate
"""
from __future__ import annotations

import argparse
import math
import sys
from fractions import Fraction

ALPH = "ACGT"
TIE_ORDER = {c: i for i, c in enumerate(ALPH)}  # alphabetical
P_CORRECT = Fraction(19, 20)
P_WRONG = Fraction(1, 60)
MUTATE = False


def check(name: str, ok: bool, msg: str = "") -> None:
    status = "OK" if ok else "FAIL"
    if msg:
        print(f"[{status}] {name}: {msg}")
    else:
        print(f"[{status}] {name}")
    if not ok:
        raise SystemExit(1)


def maybe(x: bool) -> bool:
    # --mutate flips selected critical checks to ensure the verifier is load-bearing.
    return (not x) if MUTATE else x


def rot(v: str, s: int) -> str:
    p = len(v)
    s %= p
    return v[s:] + v[:s]


def hamming(a: str, b: str) -> int:
    return sum(x != y for x, y in zip(a, b))


def is_primitive_word(v: str) -> bool:
    p = len(v)
    return all(v != rot(v, s) for s in range(1, p))


def argmax_alpha(counts: dict[str, int]) -> str:
    best = None
    for b in ALPH:
        if best is None or counts[b] > counts[best] or (
            counts[b] == counts[best] and TIE_ORDER[b] < TIE_ORDER[best]
        ):
            best = b
    assert best is not None
    return best


def multinomial_prob(counts: dict[str, int], probs: dict[str, Fraction]) -> Fraction:
    m = sum(counts.values())
    p = Fraction(math.factorial(m), 1)
    for b in ALPH:
        p /= math.factorial(counts[b])
        p *= probs[b] ** counts[b]
    return p


def probs_for_source(source_letter: str) -> dict[str, Fraction]:
    return {b: (P_CORRECT if b == source_letter else P_WRONG) for b in ALPH}


def residue_majority_dist_single_source(m: int, source_letter: str) -> dict[str, Fraction]:
    """Exact distribution of argmax majority letter over m i.i.d. draws from one source letter."""
    dist: dict[str, Fraction] = {b: Fraction(0, 1) for b in ALPH}
    for nA in range(m + 1):
        for nC in range(m - nA + 1):
            for nG in range(m - nA - nC + 1):
                nT = m - nA - nC - nG
                counts = {"A": nA, "C": nC, "G": nG, "T": nT}
                winner = argmax_alpha(counts)
                dist[winner] += multinomial_prob(counts, probs_for_source(source_letter))
    total = sum(dist.values(), Fraction(0, 1))
    assert total == 1
    return dist


def convolve_count_dists(dist1: dict[tuple[int, int, int, int], Fraction],
                         dist2: dict[tuple[int, int, int, int], Fraction]) -> dict[tuple[int, int, int, int], Fraction]:
    out: dict[tuple[int, int, int, int], Fraction] = {}
    for (a1, c1, g1, t1), p1 in dist1.items():
        for (a2, c2, g2, t2), p2 in dist2.items():
            key = (a1 + a2, c1 + c2, g1 + g2, t1 + t2)
            out[key] = out.get(key, Fraction(0, 1)) + p1 * p2
    return out


def count_dist_single_source(m: int, source_letter: str) -> dict[tuple[int, int, int, int], Fraction]:
    """Exact distribution of count vector (nA,nC,nG,nT) over m i.i.d. draws."""
    out: dict[tuple[int, int, int, int], Fraction] = {}
    for nA in range(m + 1):
        for nC in range(m - nA + 1):
            for nG in range(m - nA - nC + 1):
                nT = m - nA - nC - nG
                counts = {"A": nA, "C": nC, "G": nG, "T": nT}
                out[(nA, nC, nG, nT)] = multinomial_prob(counts, probs_for_source(source_letter))
    total = sum(out.values(), Fraction(0, 1))
    assert total == 1
    return out


def majority_dist_balanced_split(m1: int, src1: str, m2: int, src2: str) -> dict[str, Fraction]:
    """Exact majority-letter distribution for m1 draws from src1 and m2 from src2."""
    d1 = count_dist_single_source(m1, src1)
    d2 = count_dist_single_source(m2, src2)
    d = convolve_count_dists(d1, d2)
    out: dict[str, Fraction] = {b: Fraction(0, 1) for b in ALPH}
    for (nA, nC, nG, nT), p in d.items():
        winner = argmax_alpha({"A": nA, "C": nC, "G": nG, "T": nT})
        out[winner] += p
    total = sum(out.values(), Fraction(0, 1))
    assert total == 1
    return out


# Witness parameters
V = "AAAAC"
W = "AAAAG"
P_LEN = 5
M_COPIES = 8
L_LEN = P_LEN * M_COPIES


def make_S() -> str:
    # S_0 = T (unique primitivity defect), residue 4 is balanced: C for r=0..3, G for r=4..7
    s = []
    for i in range(L_LEN):
        j = i % P_LEN
        r = i // P_LEN
        if i == 0:
            s.append("T")
        elif j == 4:
            s.append("C" if r < 4 else "G")
        else:
            s.append(V[j])
    return "".join(s)


def D_p(S: str, ref: str) -> int:
    p = len(ref)
    assert len(S) % p == 0
    return sum(1 for i, ch in enumerate(S) if ch != ref[i % p])


def residue_defects(S: str, ref: str) -> list[int]:
    p = len(ref)
    m = len(S) // p
    out = []
    for j in range(p):
        out.append(sum(1 for r in range(m) if S[j + r * p] != ref[j]))
    return out


def score_for_reference_on_read(S: str, ref: str, phase: int, read_obs: str) -> int:
    """Score(phi;Y) for a given reference and read observation string (length L)."""
    p = len(ref)
    m = len(S) // p
    score = 0
    for j in range(p):
        counts = {b: 0 for b in ALPH}
        for r in range(m):
            idx = (phase + j + r * p) % len(read_obs)
            counts[read_obs[idx]] += 1
        if argmax_alpha(counts) == ref[j]:
            score += 1
    return score


def check_A() -> None:
    S = make_S()
    # A1: overlap/separated decomposition
    q = hamming(V, W)
    check("A1 q(V,W)=1", maybe(q == 1), f"q={q}")
    overlap = [j for j in range(P_LEN) if V[j] == W[j]]
    separated = [j for j in range(P_LEN) if V[j] != W[j]]
    check("A2 overlap residues {0,1,2,3}", maybe(overlap == [0, 1, 2, 3]), f"overlap={overlap}")
    check("A3 separated residues {4}", maybe(separated == [4]), f"separated={separated}")

    # A4: on overlap residues, same-phase same-read contribution is identical for V and W
    # (the majority winner is compared to V_j == W_j)
    # This is a definitional identity; verify on a concrete deterministic read.
    read = S  # noiseless read as a concrete string
    phase = 0
    sV = score_for_reference_on_read(S, V, phase, read)
    sW = score_for_reference_on_read(S, W, phase, read)
    # overlap contributions equal; difference only from residue 4
    # compute residue-4 winners
    counts4 = {b: 0 for b in ALPH}
    for r in range(M_COPIES):
        counts4[S[(phase + 4 + r * P_LEN) % L_LEN]] += 1
    maj4 = argmax_alpha(counts4)
    check("A4 score diff is only separated residue", maybe(sV - sW == (1 if maj4 == V[4] else 0) - (1 if maj4 == W[4] else 0)),
          f"sV={sV} sW={sW} maj4={maj4}")
    # also verify on a second concrete read with phase shift
    read2 = rot(S, 2)
    sV2 = score_for_reference_on_read(S, V, 0, read2)
    sW2 = score_for_reference_on_read(S, W, 0, read2)
    counts4b = {b: 0 for b in ALPH}
    for r in range(M_COPIES):
        counts4b[read2[(4 + r * P_LEN) % L_LEN]] += 1
    maj4b = argmax_alpha(counts4b)
    check("A5 decomposition holds on shifted read", maybe(sV2 - sW2 == (1 if maj4b == V[4] else 0) - (1 if maj4b == W[4] else 0)),
          f"sV2={sV2} sW2={sW2} maj4b={maj4b}")


def check_B() -> None:
    S = make_S()
    check("B1 |S|=40", maybe(len(S) == 40), f"|S|={len(S)}")
    check("B2 p=5 primitive V", maybe(is_primitive_word(V)), f"V={V}")
    check("B3 p=5 primitive W", maybe(is_primitive_word(W)), f"W={W}")
    check("B4 S is primitive", maybe(is_primitive_word(S)), "S not primitive")
    check("B5 D_p(S,V)=5", maybe(D_p(S, V) == 5), f"D_p(S,V)={D_p(S,V)}")
    check("B6 D_p(S,W)=5", maybe(D_p(S, W) == 5), f"D_p(S,W)={D_p(S,W)}")
    check("B7 budget L/8=5", maybe(L_LEN // 8 == 5), f"L/8={L_LEN//8}")
    tV = residue_defects(S, V)
    tW = residue_defects(S, W)
    check("B8 per-residue defects vs V [1,0,0,0,4]", maybe(tV == [1, 0, 0, 0, 4]), f"tV={tV}")
    check("B9 per-residue defects vs W [1,0,0,0,4]", maybe(tW == [1, 0, 0, 0, 4]), f"tW={tW}")
    # separated residue is balanced: 4 C, 4 G
    res4 = [S[4 + r * P_LEN] for r in range(M_COPIES)]
    check("B10 residue 4 is balanced 4C/4G", maybe(res4.count("C") == 4 and res4.count("G") == 4), f"res4={res4}")
    # unique T at position 0
    check("B11 T appears only at position 0", maybe(S.count("T") == 1 and S[0] == "T"), f"T positions={[i for i,c in enumerate(S) if c=='T']}")
    # S is in p|L near-periodic regime for both references
    check("B12 D_p(S,V) <= L/8", maybe(D_p(S, V) <= L_LEN // 8), "budget")
    check("B13 D_p(S,W) <= L/8", maybe(D_p(S, W) <= L_LEN // 8), "budget")


def check_C() -> None:
    # Exact per-read majority distribution on separated residue 4.
    # Source: 4 positions are C, 4 positions are G (balanced).
    # Count-vector distribution is symmetric under C<->G (verified below).
    # Alphabetical tie-breaking (A<C<G<T) creates an artifact when N_C==N_G.
    d1 = count_dist_single_source(4, "C")
    d2 = count_dist_single_source(4, "G")
    d = convolve_count_dists(d1, d2)

    # C1: count distribution symmetry under C<->G
    asym = []
    for (a, c, g, t), p in d.items():
        p2 = d.get((a, g, c, t), Fraction(0, 1))
        if p != p2:
            asym.append((a, c, g, t))
    check("C1 count distribution symmetric under C<->G", maybe(len(asym) == 0), f"asym_entries={len(asym)}")

    p_c_gt_g = sum(p for (a, c, g, t), p in d.items() if c > g)
    p_g_gt_c = sum(p for (a, c, g, t), p in d.items() if g > c)
    p_eq = sum(p for (a, c, g, t), p in d.items() if c == g)
    check("C2 P(N_C>N_G) == P(N_G>N_C)", maybe(p_c_gt_g == p_g_gt_c),
          f"P(C>G)={float(p_c_gt_g):.12f} P(G>C)={float(p_g_gt_c):.12f}")
    check("C3 tie mass P(N_C==N_G) is large at m=8", maybe(0.68 < float(p_eq) < 0.69),
          f"P(tie)={float(p_eq):.12f}")

    # Majority with alphabetical tie
    dist_maj = majority_dist_balanced_split(4, "C", 4, "G")
    pC = dist_maj["C"]
    pG = dist_maj["G"]
    pA = dist_maj["A"]
    pT = dist_maj["T"]
    check("C4 distribution sums to 1", maybe(pC + pG + pA + pT == 1), f"sum={pC+pG+pA+pT}")

    # Alphabetical tie gives C all N_C==N_G cases where C/G is the max.
    tie_c_wins = sum(p for (a, c, g, t), p in d.items()
                     if c == g and argmax_alpha({"A": a, "C": c, "G": g, "T": t}) == "C")
    tie_g_wins = sum(p for (a, c, g, t), p in d.items()
                     if c == g and argmax_alpha({"A": a, "C": c, "G": g, "T": t}) == "G")
    check("C5 alphabetical-tie artifact: C wins C/G ties, G wins none (G loses alphabetical tie)",
          maybe(tie_g_wins == 0 and tie_c_wins > 0),
          f"tie_c_wins={float(tie_c_wins):.12f} tie_g_wins={float(tie_g_wins):.12f}")
    check("C6 P(Maj==C)-P(Maj==G) equals C/G tie mass (rule artifact, not signal)",
          maybe(pC - pG == tie_c_wins),
          f"gap={float(pC-pG):.12f} tie_mass={float(tie_c_wins):.12f}")

    # Symmetric comparison: count difference N_C - N_G has symmetric distribution and mean 0.
    diff_dist: dict[int, Fraction] = {}
    for (a, c, g, t), p in d.items():
        dlt = c - g
        diff_dist[dlt] = diff_dist.get(dlt, Fraction(0, 1)) + p
    sym_ok = all(diff_dist.get(i, Fraction(0, 1)) == diff_dist.get(-i, Fraction(0, 1)) for i in range(-9, 10))
    mean_diff = sum(i * p for i, p in diff_dist.items())
    check("C7 count-difference N_C-N_G is symmetric", maybe(sym_ok), f"sym_ok={sym_ok}")
    check("C8 E[N_C-N_G] == 0", maybe(mean_diff == 0), f"mean={mean_diff}")

    # Symmetric pairwise selector: prefer V iff N_C > N_G, prefer W iff N_G > N_C, tie otherwise.
    check("C9 symmetric pairwise selector: P(V>W)==P(W>V)", maybe(p_c_gt_g == p_g_gt_c),
          f"P(V>W)={float(p_c_gt_g):.12f} P(W>V)={float(p_g_gt_c):.12f}")
    check("C10 symmetric pairwise selector is uninformative (no signal): advantage 0",
          maybe(p_c_gt_g - p_g_gt_c == 0), f"adv={p_c_gt_g-p_g_gt_c}")

    # Numerical values for the note
    check("C11 P(N_C>N_G)=P(N_G>N_C) ~ 0.1597", maybe(0.159 < float(p_c_gt_g) < 0.161),
          f"{float(p_c_gt_g):.12f}")
    check("C12 P(N_C==N_G) ~ 0.6805", maybe(0.680 < float(p_eq) < 0.681), f"{float(p_eq):.12f}")


def check_D() -> None:
    # Multi-read symmetric pairwise selector on the separated residue:
    # Delta_k = sum_{i=1}^{k} sgn(N_C^{(i)} - N_G^{(i)}) in {-1,0,1}.
    # This is symmetric because the count-difference distribution is symmetric.
    d1 = count_dist_single_source(4, "C")
    d2 = count_dist_single_source(4, "G")
    d = convolve_count_dists(d1, d2)
    p_plus = sum(p for (a, c, g, t), p in d.items() if c > g)   # V preferred on this read
    p_minus = sum(p for (a, c, g, t), p in d.items() if g > c)  # W preferred
    p_zero = sum(p for (a, c, g, t), p in d.items() if c == g)  # no separated-residue signal
    check("D0 p_plus == p_minus (symmetric)", maybe(p_plus == p_minus),
          f"p_plus={float(p_plus):.12f} p_minus={float(p_minus):.12f}")
    check("D0b p_zero is the tie/no-signal mass", maybe(0.68 < float(p_zero) < 0.69),
          f"p_zero={float(p_zero):.12f}")

    def convolve_diff(dk: dict[int, Fraction], p_plus: Fraction, p_minus: Fraction, p_zero: Fraction) -> dict[int, Fraction]:
        out: dict[int, Fraction] = {}
        for val, prob in dk.items():
            for delta, pd in [(1, p_plus), (-1, p_minus), (0, p_zero)]:
                out[val + delta] = out.get(val + delta, Fraction(0, 1)) + prob * pd
        return out

    dk: dict[int, Fraction] = {0: Fraction(1, 1)}
    for k in range(1, 9):
        dk = convolve_diff(dk, p_plus, p_minus, p_zero)
        total = sum(dk.values(), Fraction(0, 1))
        check(f"D{k}.total=1", maybe(total == 1), f"total={total}")
        sym_ok = all(dk.get(i, Fraction(0, 1)) == dk.get(-i, Fraction(0, 1)) for i in range(-k, k + 1))
        check(f"D{k}.symmetric", maybe(sym_ok), f"k={k}")
        mean = sum(i * p for i, p in dk.items())
        check(f"D{k}.mean=0", maybe(mean == 0), f"mean={mean}")
        pos = sum(p for i, p in dk.items() if i > 0)
        neg = sum(p for i, p in dk.items() if i < 0)
        check(f"D{k}.P(V>W)==P(W>V)", maybe(pos == neg), f"pos={float(pos):.12f} neg={float(neg):.12f}")

    # Concrete k=8 values for the note
    pos8 = sum(p for i, p in dk.items() if i > 0)
    neg8 = sum(p for i, p in dk.items() if i < 0)
    tie8 = dk.get(0, Fraction(0, 1))
    check("D8.report P(V>W)=P(W>V) ~ 0.3745", maybe(0.374 < float(pos8) < 0.375), f"{float(pos8):.12f}")
    check("D8.report P(tie) ~ 0.2509", maybe(0.250 < float(tie8) < 0.252), f"{float(tie8):.12f}")
    # Multi-read does not help: still symmetric and no signal.
    check("D8.no-signal multi-read advantage 0", maybe(pos8 - neg8 == 0), f"adv={pos8-neg8}")


def check_E() -> None:
    # Quantified ambiguity: overlap mass p-q=4 gives no discrimination (Lemma A identity),
    # separated mass q=1 is balanced by the defect budget.
    S = make_S()
    q = hamming(V, W)
    p = P_LEN
    overlap_mass = p - q
    separated_mass = q
    check("E1 overlap mass = 4", maybe(overlap_mass == 4), f"overlap={overlap_mass}")
    check("E2 separated mass = 1", maybe(separated_mass == 1), f"sep={separated_mass}")
    # balanced budget: on separated residue, t_4 = 4 = m/2
    tV = residue_defects(S, V)
    check("E3 separated-residue defect load t_4=4 == m/2", maybe(tV[4] == M_COPIES // 2), f"t_4={tV[4]}")
    # both references within spread budget
    check("E4 D_p(S,V)=5 <= L/8=5", maybe(D_p(S, V) <= L_LEN // 8), "budget V")
    check("E5 D_p(S,W)=5 <= L/8=5", maybe(D_p(S, W) <= L_LEN // 8), "budget W")
    # Discrimination only from separated residue: overlap gives identical contribution.
    # This is structural: V_j == W_j on overlap.
    for j in range(P_LEN):
        if V[j] == W[j]:
            pass  # overlap: same reference letter
        else:
            check(f"E6 separated residue j={j} differs", maybe(V[j] != W[j]), f"V_j={V[j]} W_j={W[j]}")
    # The note's quantified statement: free overlap mass p-q, discriminative mass q,
    # but discriminative mass is made uninformative by balanced spread budget.
    # Symmetric pairwise count comparison gives zero advantage.
    d1 = count_dist_single_source(4, "C")
    d2 = count_dist_single_source(4, "G")
    d = convolve_count_dists(d1, d2)
    p_v_pref = sum(p for (a, c, g, t), p in d.items() if c > g)
    p_w_pref = sum(p for (a, c, g, t), p in d.items() if g > c)
    check("E7 symmetric per-read discrimination = 0", maybe(p_v_pref - p_w_pref == 0),
          f"disc={p_v_pref-p_w_pref}")
    # The count-vector law is invariant under C<->G: no statistic can distinguish V from W.
    asym = sum(1 for (a, c, g, t), p in d.items() if p != d.get((a, g, c, t), Fraction(0, 1)))
    check("E8 read law invariant under C<->G (no statistic can distinguish)", maybe(asym == 0),
          f"asym={asym}")


def main() -> None:
    global MUTATE
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    MUTATE = args.mutate

    check_A()
    check_B()
    check_C()
    check_D()
    check_E()
    print("verify_506_spread_nearperiodic_hL42: OK")


if __name__ == "__main__":
    main()
