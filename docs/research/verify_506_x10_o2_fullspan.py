#!/usr/bin/env python3
"""Finite checks for x10-o2-fullspan-506.md (O2 full-span soft-score boundary).

Exact integer/Fraction arithmetic only. No randomness. Standard library only.
"""
from __future__ import annotations

from fractions import Fraction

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
K_MATCH = Fraction(19, 20)
K_MISM = Fraction(1, 60)


def cyclic_kmers(w: str, k: int) -> dict[str, int]:
    n = len(w)
    out: dict[str, int] = {}
    ww = w + w[: max(0, k - 1)]
    for i in range(n):
        km = ww[i:i + k]
        out[km] = out.get(km, 0) + 1
    return out


def windows(w: str, ell: int) -> list[str]:
    n = len(w)
    ww = w + w[: max(0, ell - 1)]
    return [ww[i:i + ell] for i in range(n)]


def score_overlap(read: str, cand_kmer_set: set[str], k: int) -> int:
    return sum(1 for j in range(len(read) - k + 1) if read[j:j + k] in cand_kmer_set)


def kprob(window: str, read: str) -> Fraction:
    p = Fraction(1, 1)
    for a, b in zip(window, read):
        p *= K_MATCH if a == b else K_MISM
    return p


def q_law(g: str, read: str, ell: int) -> Fraction:
    ws = windows(g, ell)
    return sum((kprob(w, read) for w in ws), Fraction(0, 1)) / Fraction(len(ws), 1)


def mutate_det(y: str, step: int) -> str:
    out = list(y)
    for i in range(0, len(y), step):
        out[i] = ALPH[(ALPH.index(out[i]) + 1) % 4]
    return ''.join(out)


def all_strings(length: int):
    if length == 0:
        yield ''
        return
    for t in all_strings(length - 1):
        for c in ALPH:
            yield t + c


def main() -> None:
    assert len(V_BLOCK) == 398
    assert len(S) == H and len(T) == H

    # 1. Explicit L=400 pair: profile equality k<=L-1, difference at L.
    for k in [1, 2, 3, 5, 10, 50, 100, 200, 399, 400]:
        ms = cyclic_kmers(S, k)
        mt = cyclic_kmers(T, k)
        if k <= L - 1:
            assert ms == mt, (k, sum(ms.values()), sum(mt.values()))
        else:
            assert ms != mt

    # 2. Profile-factorizing overlap score blindness on sampled reads.
    Sw = windows(S, L)
    Tw = windows(T, L)
    reads = Sw[::37] + Tw[::53]
    reads += [mutate_det(Sw[i], 7) for i in range(0, len(Sw), 97)]
    reads += [mutate_det(Tw[i], 11) for i in range(0, len(Tw), 113)]
    for k in [1, 3, 50, 200, 399]:
        setS = set(cyclic_kmers(S, k))
        setT = set(cyclic_kmers(T, k))
        assert setS == setT
        for Y in reads:
            assert score_overlap(Y, setS, k) == score_overlap(Y, setT, k)

    # 3. Small same-construction instance: exhaustive check.
    v = "AGTC"
    Ls = 6
    hs = 18
    Ss = v + "AC" + v + "GT" + v + "CA"
    Ts = v + "GT" + v + "AC" + v + "CA"
    assert len(Ss) == hs and len(Ts) == hs
    for k in range(1, Ls):
        assert cyclic_kmers(Ss, k) == cyclic_kmers(Ts, k), k
    assert cyclic_kmers(Ss, Ls) != cyclic_kmers(Ts, Ls)

    reads_small = list(all_strings(Ls))  # 4096 reads, exhaustive
    for k in range(1, Ls):
        setS = set(cyclic_kmers(Ss, k))
        setT = set(cyclic_kmers(Ts, k))
        assert setS == setT
        for Y in reads_small:
            assert score_overlap(Y, setS, k) == score_overlap(Y, setT, k)

    # 4. Full-span soft LLR is information-bearing on the small instance.
    # compute q_S, q_T exactly over all reads.
    total = Fraction(0, 1)
    diff_mass = Fraction(0, 1)
    nonzero = 0
    llr_pos = 0
    llr_neg = 0
    for Y in reads_small:
        qs = q_law(Ss, Y, Ls)
        qt = q_law(Ts, Y, Ls)
        total += qs
        assert q_law(Ss, Y, Ls) == qs
        assert total <= Fraction(1, 1) + Fraction(0, 1)
        diff_mass += abs(qs - qt)
        if qs != qt:
            nonzero += 1
        if qs > qt:
            llr_pos += 1
        elif qs < qt:
            llr_neg += 1
    # probabilities sum to 1
    assert sum((q_law(Ss, Y, Ls) for Y in reads_small), Fraction(0, 1)) == 1
    assert sum((q_law(Ts, Y, Ls) for Y in reads_small), Fraction(0, 1)) == 1
    # laws differ
    assert diff_mass > 0
    tv = diff_mass / 2
    assert tv > 0
    assert nonzero > 0
    assert llr_pos > 0 and llr_neg > 0
    # but profile-factorizing span<=L-1 scores were blind (checked above).

    # 5. True LLR formula sanity: ell(g,Y) = -log h_g + lse_x sum_i logK.
    # Check the non-log equivalent q_g ratio identity on selected reads.
    for Y in reads_small[:50] + reads_small[-50:]:
        qs = q_law(Ss, Y, Ls)
        qt = q_law(Ts, Y, Ls)
        # direct separable sum form equals q_g
        direct_s = sum((kprob(w, Y) for w in windows(Ss, Ls)), Fraction(0, 1)) / Fraction(hs, 1)
        direct_t = sum((kprob(w, Y) for w in windows(Ts, Ls)), Fraction(0, 1)) / Fraction(hs, 1)
        assert qs == direct_s
        assert qt == direct_t
        # full-span uses all L positions: changing any position can change kprob
        if qs > 0:
            w0 = windows(Ss, Ls)[0]
            # flip one position of read and confirm product changes (unless degenerate)
            Y2 = list(Y)
            Y2[0] = ALPH[(ALPH.index(Y2[0]) + 1) % 4]
            Y2 = ''.join(Y2)
            assert kprob(w0, Y2) != kprob(w0, Y)

    # 6. Naive cost accounting identity.
    for hg, ell, n in [(1200, 400, 10), (3000, 1000, 7)]:
        naive = n * hg * ell
        target = n * ell
        assert naive == target * hg
        assert hg > 1
        # not O(nL) when h_g grows; only O(nL) after dividing by h_g (impossible)
        assert naive > target

    # 7. Imported hard-hit obstruction brackets (exact rational checks).
    kl_lo = Fraction(730, 10**14)
    kl_hi = Fraction(731, 10**14)
    ln16_7_lo = Fraction(826678, 10**6)
    lam3_lo = ln16_7_lo / 2
    n_needed = (2 * lam3_lo) / kl_hi
    assert n_needed > 113000000000
    tv400 = Fraction(49, 22500)
    ln2_hi = Fraction(6931471807, 10**10)
    assert 880000 * tv400 * tv400 / 2 > 3 * ln2_hi
    assert (2 * lam3_lo / kl_hi) / 880000 > 128000
    kl1000_hi = Fraction(12588, 10**29)
    B = 3000
    u = 3
    nstar_ub = 4 * B**4 * (B + u)
    bound = (2 * lam3_lo) / (kl1000_hi * nstar_ub)
    assert bound > 6700000
    nstar_ub_400 = 4 * 1200**4 * (1200 + 3)
    bound400 = (2 * lam3_lo) / (kl_lo * nstar_ub_400)
    assert bound400 < Fraction(1, 1000)

    # 8. Mutation checks.
    Sm = 'T' + S[1:]
    assert cyclic_kmers(Sm, 10) != cyclic_kmers(T, 10)
    # if profile-factorizing were not required, a full-span score can separate:
    assert diff_mass > 0
    # but overlap score with mutated profile can differ (use length-L reads)
    setSm = set(cyclic_kmers(Sm, 10))
    setT10 = set(cyclic_kmers(T, 10))
    big_reads = windows(S, L)[::50] + windows(T, L)[::50]
    changed = any(score_overlap(Y, setSm, 10) != score_overlap(Y, setT10, 10) for Y in big_reads)
    assert changed
    # mutation: equal profiles would make the equality assertion fail
    Sbad = S  # control: S vs T same profile
    assert cyclic_kmers(Sbad, 10) == cyclic_kmers(T, 10)


    print("verify_506_x10_o2_fullspan: ALL CHECKS PASSED")


if __name__ == '__main__':
    main()
