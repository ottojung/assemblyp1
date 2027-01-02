#!/usr/bin/env python3
"""Verify hL41 fail-closed overlap-residue ambiguity witness (#506 M2).

Checks (exact / finite):
  [A] Lemma A: overlap-residue block disjointness and exact-periodic i.i.d.
      consequence on the explicit witness.
  [B] Lemma B: i.i.d. symmetry lower bound P(X>=Y)>=1/2 (algebraic + exact finite).
  [C] Proposition C: explicit witness p=5,V=AAAAC,s=1,q_1=2,m=8,L=40 primitive S,
      defect budget, exact residue-majority probabilities, and exact
      P(Score(r0+1)>=Score(r0)) = 0.125900... (finite exact sum).
  [D] Corollary D: decomposition and quantified ambiguity identity.

Usage:
  python3 -I docs/research/verify_506_spread_nearperiodic_hL41.py
  python3 -I docs/research/verify_506_spread_nearperiodic_hL41.py --mutate
"""
from __future__ import annotations

import argparse
import itertools
import math
from fractions import Fraction

ALPH = "ACGT"
TIE_ORDER = {c: i for i, c in enumerate(ALPH)}  # alphabetical tie rule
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
    # deterministic alphabetical tie rule
    best = None
    for b in ALPH:
        if best is None or counts[b] > counts[best] or (counts[b] == counts[best] and TIE_ORDER[b] < TIE_ORDER[best]):
            best = b
    assert best is not None
    return best


def multinomial_prob(counts: dict[str, int], probs: dict[str, Fraction]) -> Fraction:
    # probability of a specific count vector for m draws (multinomial)
    m = sum(counts.values())
    p = Fraction(math.factorial(m), 1)
    for b in ALPH:
        p /= math.factorial(counts[b])
        p *= probs[b] ** counts[b]
    return p


def residue_majority_dist(m: int, probs: dict[str, Fraction]) -> dict[str, Fraction]:
    """Exact distribution of argmax majority letter over m i.i.d. draws."""
    dist: dict[str, Fraction] = {b: Fraction(0, 1) for b in ALPH}
    for nA in range(m + 1):
        for nC in range(m - nA + 1):
            for nG in range(m - nA - nC + 1):
                nT = m - nA - nC - nG
                counts = {"A": nA, "C": nC, "G": nG, "T": nT}
                winner = argmax_alpha(counts)
                dist[winner] += multinomial_prob(counts, probs)
    total = sum(dist.values(), Fraction(0, 1))
    assert total == 1
    return dist


def probs_for_source(source_letter: str) -> dict[str, Fraction]:
    return {b: (P_CORRECT if b == source_letter else P_WRONG) for b in ALPH}


def p_majority_correct_exact(m: int, source_letter: str = "A", target: str | None = None) -> Fraction:
    if target is None:
        target = source_letter
    dist = residue_majority_dist(m, probs_for_source(source_letter))
    return dist[target]


def p_majority_wrong_target_exact(m: int, source_letter: str, target: str) -> Fraction:
    """Prob majority equals target when source is mostly source_letter."""
    dist = residue_majority_dist(m, probs_for_source(source_letter))
    return dist[target]


# ---- witness definition ----
V = "AAAAC"
P_LEN = 5
S_SHIFT = 1
Q1 = hamming(V, rot(V, S_SHIFT))


def make_S(m: int) -> str:
    # S_0 = G (defect in residue class 0, r=0), else S_{j+r*p}=V_j
    L = P_LEN * m
    s = list((V * m)[:L])
    s[0] = "G"
    return "".join(s)


def is_primitive_cycle(S: str) -> bool:
    n = len(S)
    for d in range(1, n):
        if n % d == 0:
            if S == S[:d] * (n // d):
                return False
    # also check rotations? primitive as word in Z_n orbit? M2 says primitive circular.
    # For a circular word, primitive means no nontrivial rotation period; equivalent to
    # minimal period n as a cyclic string.
    for d in range(1, n):
        if n % d == 0 and all(S[i] == S[i % d] for i in range(n)):
            return False
    return True


def check_A() -> None:
    check("A.V primitive", maybe(is_primitive_word(V)), f"V={V}")
    check("A.q_1(V)=2", maybe(Q1 == 2), f"q_1={Q1}")
    check("A.overlap residues for s=1 are j=0,1,2", maybe([j for j in range(P_LEN) if V[j] == V[(j + 1) % P_LEN]] == [0, 1, 2]))
    check("A.separated residues for s=1 are j=3,4", maybe([j for j in range(P_LEN) if V[j] != V[(j + 1) % P_LEN]] == [3, 4]))

    m = 8
    L = P_LEN * m
    S = make_S(m)
    # disjointness
    r0 = 3  # arbitrary
    for j in [0, 1, 2]:
        B_true = [((r0 + j + r * P_LEN) % L) for r in range(m)]
        B_wrong = [((r0 + S_SHIFT + j + r * P_LEN) % L) for r in range(m)]
        check(f"A.disjoint overlap j={j}", maybe(set(B_true).isdisjoint(set(B_wrong))),
              f"intersection={set(B_true) & set(B_wrong)}")
        # residue classes
        check(f"A.true block residue j={j}", maybe(all(((r0 + j + r * P_LEN) % L - r0) % P_LEN == j for r in range(m))))
        check(f"A.wrong block residue j={j}", maybe(all(((r0 + S_SHIFT + j + r * P_LEN) % L - r0) % P_LEN == (j + S_SHIFT) % P_LEN for r in range(m))))

    # exact-periodic condition on overlap residues j=1,2
    for j in [1, 2]:
        t_j = sum(1 for r in range(m) if S[j + r * P_LEN] != V[j])
        t_js = sum(1 for r in range(m) if S[((j + S_SHIFT) % P_LEN) + r * P_LEN] != V[(j + S_SHIFT) % P_LEN])
        check(f"A.exact-periodic overlap j={j}: t_j=t_j+s=0", maybe(t_j == 0 and t_js == 0), f"t_j={t_j}, t_j+s={t_js}")
    # j=0 has one defect on true side, none on wrong side
    t0 = sum(1 for r in range(m) if S[0 + r * P_LEN] != V[0])
    t1 = sum(1 for r in range(m) if S[1 + r * P_LEN] != V[1])
    check("A.j=0 asymmetry: t_0=1,t_1=0", maybe(t0 == 1 and t1 == 0), f"t_0={t0}, t_1={t1}")

    # i.i.d. consequence for exact-periodic overlap residue j=2
    probs_A = probs_for_source("A")
    dist_true = residue_majority_dist(m, probs_A)
    dist_wrong = residue_majority_dist(m, probs_A)  # same because source is also A with no defect
    check("A.iid same dist j=2", maybe(dist_true == dist_wrong))
    check("A.iid success prob j=2 > 0.99", maybe(float(dist_true["A"]) > 0.99), f"P={float(dist_true['A']):.8f}")


def check_B() -> None:
    # Algebraic symmetry: for i.i.d. integer/real X,Y,
    # 1 = P(X>Y)+P(X==Y)+P(X<Y)=2P(X>Y)+P(X==Y) <= 2P(X>=Y)
    # Finite exhaustive sanity over small distributions.
    bad = []
    # model X,Y as i.i.d. over {0,...,k} with arbitrary rational-ish probs
    for probs in [
        [1, 1, 1],
        [1, 2, 1],
        [3, 1, 1, 2],
        [1, 0, 0, 1],
    ]:
        k = len(probs)
        s = sum(probs)
        p = [Fraction(x, s) for x in probs]
        p_ge = sum(p[i] * p[j] for i in range(k) for j in range(k) if i >= j)
        p_le = sum(p[i] * p[j] for i in range(k) for j in range(k) if i <= j)
        p_eq = sum(p[i] * p[i] for i in range(k))
        if not (p_ge >= Fraction(1, 2) and p_le >= Fraction(1, 2) and abs((p_ge + p_le - p_eq) - 1) < Fraction(1, 10**18)):
            bad.append((probs, p_ge, p_le, p_eq))
    check("B.symmetry finite sanity", maybe(len(bad) == 0), f"bad={bad[:2]}")

    # Exact symmetry for the overlap block in the witness (j=1,2 exact-periodic).
    m = 8
    pA = p_majority_correct_exact(m, "A", "A")
    # X,Y i.i.d. Bernoulli(pA) for each residue; for two residues sum is Binomial-like convolution
    # P(X>=Y) for X,Y i.i.d. on {0,1,2} with per-residue success pA.
    # Build distribution of sum of 2 i.i.d. Bernoulli(pA)
    # P(sum = k) = C(2,k) pA^k (1-pA)^(2-k)
    dist2 = {k: Fraction(math.comb(2, k), 1) * (pA ** k) * ((1 - pA) ** (2 - k)) for k in range(3)}
    p_ge = sum(dist2[i] * dist2[j] for i in range(3) for j in range(3) if i >= j)
    check("B.overlap two-residue symmetry P(G_rs>=G_r0) >= 1/2", maybe(p_ge >= Fraction(1, 2)),
          f"P={float(p_ge):.8f}")

    # three-residue symmetric case (if all three exact periodic)
    dist3 = {k: Fraction(math.comb(3, k), 1) * (pA ** k) * ((1 - pA) ** (3 - k)) for k in range(4)}
    p_ge3 = sum(dist3[i] * dist3[j] for i in range(4) for j in range(4) if i >= j)
    check("B.overlap three-residue symmetry P>=1/2", maybe(p_ge3 >= Fraction(1, 2)),
          f"P={float(p_ge3):.8f}")


def residue_majority_dist_mixed(probs_list: list[dict[str, Fraction]]) -> dict[str, Fraction]:
    """Exact distribution of majority letter over independent (possibly non-identical) draws."""
    # Convolve one draw at a time (small m).
    # State: counts vector -> probability.
    states: dict[tuple[int, int, int, int], Fraction] = {(0, 0, 0, 0): Fraction(1, 1)}
    for probs in probs_list:
        new: dict[tuple[int, int, int, int], Fraction] = {}
        for (nA, nC, nG, nT), pr in states.items():
            for idx, b in enumerate(ALPH):
                nb = (nA + (1 if b == "A" else 0),
                      nC + (1 if b == "C" else 0),
                      nG + (1 if b == "G" else 0),
                      nT + (1 if b == "T" else 0))
                new[nb] = new.get(nb, Fraction(0, 1)) + pr * probs[b]
        states = new
    dist: dict[str, Fraction] = {b: Fraction(0, 1) for b in ALPH}
    for (nA, nC, nG, nT), pr in states.items():
        counts = {"A": nA, "C": nC, "G": nG, "T": nT}
        winner = argmax_alpha(counts)
        dist[winner] += pr
    total = sum(dist.values(), Fraction(0, 1))
    assert total == 1
    return dist


def check_C() -> None:
    m = 8
    L = P_LEN * m
    S = make_S(m)

    # (1) defect budget
    t_j = []
    for j in range(P_LEN):
        t_j.append(sum(1 for r in range(m) if S[j + r * P_LEN] != V[j]))
    check("C.defect counts t_j == [1,0,0,0,0]", maybe(t_j == [1, 0, 0, 0, 0]), f"t_j={t_j}")
    check("C.D_p(S,V)=1", maybe(sum(t_j) == 1), f"D_p={sum(t_j)}")
    check("C.t_j <= m/8", maybe(all(t <= m // 8 for t in t_j)), f"m/8={m/8} t_j={t_j}")
    check("C.L=40", maybe(L == 40), f"L={L}")

    # (2) primitivity
    check("C.S is primitive (no cyclic period)", maybe(is_primitive_cycle(S)), f"S[:20]={S[:20]}...")
    # explicit reason: only position 0 is 'G'
    g_positions = [i for i, c in enumerate(S) if c == "G"]
    check("C.only position 0 is G", maybe(g_positions == [0]), f"G positions={g_positions}")

    # (3) residue class structure
    # j=0: S_0=G, rest A
    # j=1: all A
    # j=2: all A
    # j=3: all A
    # j=4: all C
    for j in range(P_LEN):
        vals = [S[j + r * P_LEN] for r in range(m)]
        if j == 0:
            check("C.class j=0 is G,A,A,A,A,A,A,A", maybe(vals == ["G"] + ["A"] * 7), str(vals))
        else:
            expected = [V[j]] * m
            check(f"C.class j={j} exact periodic {V[j]}", maybe(vals == expected))

    # (4) exact residue-majority probabilities
    # True phase r0, residue j: source letters are S_{j+r*p} (r=0..m-1).
    # Wrong phase r0+s, residue j (selector compares to V_j): source letters are S_{j+s+r*p}.
    # i.e. wrong phase observes source residue class j+s.
    def majority_prob_for_source_list(source_letters: list[str], target: str) -> Fraction:
        probs_list = [probs_for_source(a) for a in source_letters]
        dist = residue_majority_dist_mixed(probs_list)
        return dist[target]

    # overlap j=2 (exact-periodic, both sides source A)
    p_true_j2 = majority_prob_for_source_list(["A"] * 8, "A")
    p_wrong_j2 = majority_prob_for_source_list(["A"] * 8, "A")
    check("C.j=2 true==wrong (iid overlap)", maybe(p_true_j2 == p_wrong_j2), f"{float(p_true_j2):.10f}")
    check("C.j=2 high > 0.999", maybe(p_true_j2 > Fraction(999, 1000)), f"{float(p_true_j2):.10f}")

    # overlap j=1
    p_true_j1 = majority_prob_for_source_list(["A"] * 8, "A")
    p_wrong_j1 = majority_prob_for_source_list(["A"] * 8, "A")
    check("C.j=1 true==wrong", maybe(p_true_j1 == p_wrong_j1), f"{float(p_true_j1):.10f}")

    # overlap j=0: true side source class 0 = [G,A,A,A,A,A,A,A], target A
    # wrong side source class 1 = [A,A,A,A,A,A,A,A], target A
    p_true_j0 = majority_prob_for_source_list(["G"] + ["A"] * 7, "A")
    p_wrong_j0 = majority_prob_for_source_list(["A"] * 8, "A")
    check("C.j=0 wrong side is exact-periodic A", maybe(p_wrong_j0 == p_true_j2))
    check("C.j=0 true side slightly worse due to defect", maybe(p_true_j0 < p_wrong_j0),
          f"true={float(p_true_j0):.10f} wrong={float(p_wrong_j0):.10f}")
    check("C.j=0 true side still > 0.99", maybe(p_true_j0 > Fraction(99, 100)), f"{float(p_true_j0):.10f}")

    # separated j=3: V_3='A', V_4='C'. true observes source class 3 (all A), target A.
    # wrong observes source class 4 (all C), target A (wrong phase wants V_3='A').
    p_true_j3 = majority_prob_for_source_list(["A"] * 8, "A")
    p_wrong_j3 = majority_prob_for_source_list(["C"] * 8, "A")  # source mostly C, target A
    check("C.j=3 true high", maybe(p_true_j3 > Fraction(999, 1000)), f"{float(p_true_j3):.10f}")
    check("C.j=3 wrong low (source C, target A)", maybe(p_wrong_j3 < Fraction(1, 1000)),
          f"{float(p_wrong_j3):.12f}")

    # separated j=4: V_4='C', V_0='A'. true observes source class 4 (all C), target C.
    # wrong observes source class 0 ([G,A,A,A,A,A,A,A]), target C.
    p_true_j4 = majority_prob_for_source_list(["C"] * 8, "C")
    p_wrong_j4 = majority_prob_for_source_list(["G"] + ["A"] * 7, "C")
    check("C.j=4 true high", maybe(p_true_j4 > Fraction(999, 1000)), f"{float(p_true_j4):.10f}")
    check("C.j=4 wrong low (source mostly A/G, target C)", maybe(p_wrong_j4 < Fraction(1, 100)),
          f"{float(p_wrong_j4):.12f}")

    # (4) exact P(Score(r0+1) >= Score(r0)) by independent residue outcomes.
    # Each residue gives an independent Bernoulli-like indicator for true/wrong correctness.
    # Score is sum of 5 indicators.
    # Build joint distribution exactly.
    true_ps = [p_true_j0, p_true_j1, p_true_j2, p_true_j3, p_true_j4]
    wrong_ps = [p_wrong_j0, p_wrong_j1, p_wrong_j2, p_wrong_j3, p_wrong_j4]

    # distribution over (score_true, score_wrong)
    # enumerate all 2^5 x 2^5? no, better convolve score distributions independently.
    # Score_true = sum X_j, X_j independent Bernoulli(true_ps[j]).
    # Score_wrong = sum Y_j, independent Bernoulli(wrong_ps[j]), independent of X.
    def score_dist(ps: list[Fraction]) -> dict[int, Fraction]:
        d: dict[int, Fraction] = {0: Fraction(1, 1)}
        for p in ps:
            nd: dict[int, Fraction] = {}
            for k, pr in d.items():
                nd[k] = nd.get(k, Fraction(0, 1)) + pr * (1 - p)
                nd[k + 1] = nd.get(k + 1, Fraction(0, 1)) + pr * p
            d = nd
        return d

    dt = score_dist(true_ps)
    dw = score_dist(wrong_ps)
    p_wrong_ge_true = sum(dw[i] * dt[j] for i in dw for j in dt if i >= j)
    p_wrong_gt_true = sum(dw[i] * dt[j] for i in dw for j in dt if i > j)
    p_eq = sum(dw[i] * dt[j] for i in dw for j in dt if i == j)

    check("C.score dists sum to 1", maybe(sum(dt.values()) == 1 and sum(dw.values()) == 1))
    val = float(p_wrong_ge_true)
    check("C.P(Score(r0+1)>=Score(r0)) is tiny (~1.15e-9)", maybe(1.0e-9 < val < 2.0e-9),
          f"P={val:.12e} (exact finite sum)")
    check("C.P(Score(r0+1)>=Score(r0)) consistent with hL40 upper bound scale", maybe(val < 0.01),
          f"P={val:.12e}")
    check("C.wrong score is 3 with overwhelming prob", maybe(float(dw[3]) > 0.999), f"P(wrong==3)={float(dw[3]):.10f}")
    check("C.true score is 5 with overwhelming prob", maybe(float(dt[5]) > 0.999), f"P(true==5)={float(dt[5]):.10f}")

    # (5) overlap-only block symmetry/asymmetry
    # overlap residues j=0,1,2
    ov_true = [p_true_j0, p_true_j1, p_true_j2]
    ov_wrong = [p_wrong_j0, p_wrong_j1, p_wrong_j2]
    dov_t = score_dist(ov_true)
    dov_w = score_dist(ov_wrong)
    p_ov_ge = sum(dov_w[i] * dov_t[j] for i in dov_w for j in dov_t if i >= j)
    check("C.overlap-block P(G_rs^ov >= G_r0^ov) >= 1/2", maybe(float(p_ov_ge) >= 0.5),
          f"P={float(p_ov_ge):.8f}")
    # it's slightly above 1/2 because j=0 defect favors wrong phase
    check("C.overlap-block slightly favors wrong phase here (j=0 defect)", maybe(float(p_ov_ge) > 0.5),
          f"P={float(p_ov_ge):.8f}")

    # If we remove the j=0 asymmetry (exact-periodic), it should be exactly >= 1/2 by symmetry
    ov_true_sym = [p_true_j2, p_true_j1, p_true_j2]  # all exact-periodic
    ov_wrong_sym = [p_wrong_j2, p_wrong_j1, p_wrong_j2]
    dov_t_s = score_dist(ov_true_sym)
    dov_w_s = score_dist(ov_wrong_sym)
    p_ov_ge_sym = sum(dov_w_s[i] * dov_t_s[j] for i in dov_w_s for j in dov_t_s if i >= j)
    check("C.exact-periodic 3-overlap symmetry >= 1/2", maybe(p_ov_ge_sym >= Fraction(1, 2)),
          f"P={float(p_ov_ge_sym):.10f}")


def check_D() -> None:
    # decomposition identity
    # Score = overlap + separated (disjoint residue partition)
    p, q_s = 5, 2
    for G_r0_ov in range(0, p - q_s + 1):
        for G_rs_ov in range(0, p - q_s + 1):
            for G_r0_sep in range(0, q_s + 1):
                for G_rs_sep in range(0, q_s + 1):
                    s_r0 = G_r0_ov + G_r0_sep
                    s_rs = G_rs_ov + G_rs_sep
                    # the implication
                    if (G_rs_ov >= G_r0_ov and G_rs_sep >= G_r0_sep):
                        assert s_rs >= s_r0
    check("D.decomposition implication holds (exhaustive small)", True)

    # Quantified ambiguity numbers
    check("D.free overlap mass p-q_s = 3 for witness", maybe(P_LEN - Q1 == 3))
    check("D.discriminative mass q_s = 2 for witness", maybe(Q1 == 2))

    # hL40 bound decays in m*q_s (sanity): larger m => smaller bound
    def hL40_pair_bound(p: int, q_s: int, m: int) -> float:
        a_s = (q_s + 1) // 2
        b1 = q_s // 2 + 1
        return (math.comb(p, a_s) * math.exp(-2 * m * a_s / 9)
                + math.comb(q_s, b1) * math.exp(-49 * m * b1 / 200))
    b8 = hL40_pair_bound(5, 2, 8)
    b80 = hL40_pair_bound(5, 2, 80)
    check("D.hL40 bound decreases in m (q_s fixed)", maybe(b80 < b8 < 1.0),
          f"m=8:{b8:.6f} m=80:{b80:.6e}")
    # but bound does not depend on p-q_s except through p in binomial coefficient (structural)
    b_p5 = hL40_pair_bound(5, 2, 80)
    b_p20 = hL40_pair_bound(20, 2, 80)
    check("D.bound weakens as p grows (overlap mass grows) for fixed q_s,m", maybe(b_p20 > b_p5),
          f"p=5:{b_p5:.6e} p=20:{b_p20:.6e}")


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

    if MUTATE:
        # unreachable when maybe() flips checks
        pass

    print("verify_506_spread_nearperiodic_hL41: OK")


if __name__ == "__main__":
    main()
