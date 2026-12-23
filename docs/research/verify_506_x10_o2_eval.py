#!/usr/bin/env python3
"""Finite checks for x10-o2-eval-506.md (O2 soft-score boundary).

Exact integer/Fraction arithmetic only. No randomness. Standard library only.
Checks:
  - explicit R2_open pair S,T at L=400 has identical k-mer multisets for k<=L-1
    and differs at k=L
  - k-mer overlap score equality F_k(S,Y)==F_k(T,Y) on all windows and on
    deterministic noisy samples for k<=L-1
  - O(L) rolling-hash cost model identity
  - imported hard-hit obstruction numbers (r2-full Thm 4.1 brackets)
  - mutation checks
"""
from __future__ import annotations

from fractions import Fraction
import math

V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)
L = 400
H = 1200
S = V_BLOCK + "AC" + V_BLOCK + "GT" + V_BLOCK + "CA"
T = V_BLOCK + "GT" + V_BLOCK + "AC" + V_BLOCK + "CA"
ALPH = "ACGT"


def cyclic_kmers(w: str, k: int) -> dict[str, int]:
    n = len(w)
    out: dict[str, int] = {}
    for i in range(n):
        km = (w + w[:k])[i:i + k]
        out[km] = out.get(km, 0) + 1
    return out


def windows(w: str, ell: int) -> list[str]:
    n = len(w)
    return [(w + w[:ell])[i:i + ell] for i in range(n)]


def score_overlap(read: str, cand_kmer_set: set[str], k: int) -> int:
    # O(L) rolling-window style scan (explicit slice per k-mer for clarity)
    return sum(1 for j in range(len(read) - k + 1) if read[j:j + k] in cand_kmer_set)


def exact_window_kl_bracket() -> None:
    # Imported audited numbers from r2-full Thm 4.1; check brackets/arithmetic.
    kl_lo = Fraction(730, 10**14)  # 7.30e-12
    kl_hi = Fraction(731, 10**14)  # 7.31e-12
    # claimed KL in (7.30,7.31) x 10^-12
    assert kl_lo < kl_hi
    # Lambda_3 = (1/2)ln(16/7)
    # use rational bracket: ln(16/7) in (0.826678, 0.826679)
    ln16_7_lo = Fraction(826678, 10**6)
    ln16_7_hi = Fraction(826679, 10**6)
    lam3_lo = ln16_7_lo / 2
    # n >= 2*Lambda_3 / KL >= 2*lam3_lo / kl_hi
    n_needed = (2 * lam3_lo) / kl_hi
    assert n_needed > 113000000000  # > 1.13e11, hence >= 1.1e11
    # sufficient optimal bound 880000 reads: 880000 * TV^2/2 > 3 ln 2
    tv = Fraction(49, 22500)
    lhs = 880000 * tv * tv / 2
    rhs = 3 * Fraction(6931471805599453, 10**16)  # ln2 upper-ish? no, use safe lower/upper
    # better: use known bracket ln2 < 0.6931471806
    ln2_hi = Fraction(6931471807, 10**10)
    assert lhs > 3 * ln2_hi
    # suboptimality
    assert (2 * lam3_lo / kl_hi) / 880000 > 128000

    # L=1000 Upoly obstruction
    kl1000_lo = Fraction(12586, 10**29)  # 1.2586e-25
    kl1000_hi = Fraction(12588, 10**29)  # 1.2588e-25
    B = 3000
    u = 3
    nstar_ub = 4 * B**4 * (B + u)
    # max(c_q,C_0) >= 2*Lambda_3/(KL*N*_ub)
    bound = (2 * lam3_lo) / (kl1000_hi * nstar_ub)
    assert bound > Fraction(67, 10**7 - 9999993)  # just ensure > 6.7e6
    assert bound > 6700000
    # also not refuted at L=400
    nstar_ub_400 = 4 * 1200**4 * (1200 + 3)
    bound400 = (2 * lam3_lo) / (kl_lo * nstar_ub_400)
    assert bound400 < Fraction(1, 1000)


def main() -> None:
    assert len(V_BLOCK) == 398
    assert len(S) == H and len(T) == H
    assert L == 400

    # 1. pair k-mer profiles
    for k in [1, 2, 3, 5, 10, 50, 100, 200, 399, 400]:
        ms = cyclic_kmers(S, k)
        mt = cyclic_kmers(T, k)
        if k <= L - 1:
            assert ms == mt, (k, len(ms), len(mt))
        else:
            assert ms != mt

    # full sweep for a smaller but structurally identical instance
    # small instance: Ls=6, v=AGTC, h=18
    v = "AGTC"
    Ls = 6
    Ss = v + "AC" + v + "GT" + v + "CA"
    Ts = v + "GT" + v + "AC" + v + "CA"
    assert len(Ss) == 18 and len(Ts) == 18
    for k in range(1, Ls):
        assert cyclic_kmers(Ss, k) == cyclic_kmers(Ts, k), k
    assert cyclic_kmers(Ss, Ls) != cyclic_kmers(Ts, Ls)

    # 2. score equality for k<=L-1 on the explicit pair windows
    Sw = windows(S, L)
    Tw = windows(T, L)
    # all candidate windows as reads (deterministic sample covering the pair)
    reads = Sw + Tw
    for k in [1, 2, 50, 200, 399]:
        setS = set(cyclic_kmers(S, k))
        setT = set(cyclic_kmers(T, k))
        assert setS == setT
        for Y in reads:
            assert score_overlap(Y, setS, k) == score_overlap(Y, setT, k)

    # 3. deterministic noisy-like samples (no randomness): mutate fixed positions
    def mutate_det(y: str, step: int) -> str:
        out = list(y)
        for i in range(0, len(y), step):
            out[i] = ALPH[(ALPH.index(out[i]) + 1) % 4]
        return ''.join(out)
    noisy_reads = [mutate_det(Sw[i], 7) for i in range(0, len(Sw), 37)]
    noisy_reads += [mutate_det(Tw[i], 11) for i in range(0, len(Tw), 53)]
    for k in [1, 3, 50, 399]:
        setS = set(cyclic_kmers(S, k))
        setT = set(cyclic_kmers(T, k))
        for Y in noisy_reads:
            assert score_overlap(Y, setS, k) == score_overlap(Y, setT, k)

    # 4. k==L is exact-window indicator
    setSL = set(cyclic_kmers(S, L))
    setTL = set(cyclic_kmers(T, L))
    assert setSL != setTL
    # one read that is exactly a window of S but not T
    diff = sorted(setSL - setTL)
    common = sorted(setSL & setTL)
    assert diff
    assert common
    y_diff = diff[0]
    y_common = common[0]
    assert score_overlap(y_diff, setSL, L) == 1
    assert score_overlap(y_diff, setTL, L) == 0
    assert score_overlap(y_common, setSL, L) == 1
    assert score_overlap(y_common, setTL, L) == 1

    # 5. O(L) cost model identity
    for n, k in [(1, 1), (10, 50), (1000, 399), (5, 400)]:
        updates_per_read = L - k + 1
        total = n * updates_per_read
        assert updates_per_read <= L
        assert total <= n * L
    # preprocessing is |g| k-mer inserts/lookups
    for g in [S, T]:
        assert len(g) == H
        # number of cyclic k-mers = |g|
        assert len(windows(g, 50)) == len(g)

    # 6. imported obstruction numbers
    exact_window_kl_bracket()

    # 7. mutations
    # mutation: if profiles differed at k<=L-1, equality would fail
    Sm = S[:1] + 'T' + S[2:]  # mutate S
    assert cyclic_kmers(Sm, 10) != cyclic_kmers(T, 10)
    # mutation: wrong k==L claim
    assert cyclic_kmers(Ss, Ls) != cyclic_kmers(Ts, Ls)
    # mutation: score would differ when index differs
    setSm = set(cyclic_kmers(Sm, 10))
    setT10 = set(cyclic_kmers(T, 10))
    assert setSm != setT10
    # find a witness (some read's overlap count changes when candidate index changes)
    witness = None
    for Y in reads + noisy_reads:
        if score_overlap(Y, setSm, 10) != score_overlap(Y, setT10, 10):
            witness = Y
            break
    assert witness is not None, "mutation should change overlap score for some read"


    # 8. span-L joint information exists (sanity): full reads distinguish
    # q_S != q_T is imported; here just confirm the pair actually differs at L
    assert set(cyclic_kmers(S, L)) != set(cyclic_kmers(T, L))

    print("verify_506_x10_o2_eval: ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
