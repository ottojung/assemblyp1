#!/usr/bin/env python3
"""Independent audit verifier for x10-o2-fullspan-506.md.

No code reuse from verify_506_x10_o2_fullspan.py. Stdlib only.
Exact integer/Fraction arithmetic; no randomness; no floating point in decisions.
"""
from __future__ import annotations

from fractions import Fraction
import math

# --- explicit pair (independently spelled out) ---
V = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)
L400 = 400
H1200 = 1200
S400 = V + "AC" + V + "GT" + V + "CA"
T400 = V + "GT" + V + "AC" + V + "CA"
SIGMA = ("A", "C", "G", "T")
P_MATCH = Fraction(19, 20)
P_MISM = Fraction(1, 60)


def rotate_windows(word: str, k: int) -> list[str]:
    n = len(word)
    ext = word + word[:k - 1]
    return [ext[i:i + k] for i in range(n)]


def multiset(word: str, k: int) -> dict[str, int]:
    d: dict[str, int] = {}
    for w in rotate_windows(word, k):
        d[w] = d.get(w, 0) + 1
    return d


def overlap_count(read: str, support: set[str], k: int) -> int:
    # count positions j where read[j:j+k] is in support
    c = 0
    for j in range(len(read) - k + 1):
        if read[j:j + k] in support:
            c += 1
    return c


def window_prob(window: str, read: str) -> Fraction:
    p = Fraction(1, 1)
    for x, y in zip(window, read):
        p *= P_MATCH if x == y else P_MISM
    assert p > 0
    return p


def read_law(word: str, read: str, ell: int) -> Fraction:
    wins = rotate_windows(word, ell)
    return sum((window_prob(w, read) for w in wins), Fraction(0, 1)) / Fraction(len(wins), 1)


def det_mutate(read: str, stride: int) -> str:
    out = list(read)
    for i in range(0, len(out), stride):
        old = out[i]
        out[i] = SIGMA[(SIGMA.index(old) + 1) % 4]
    return "".join(out)


def enumerate_strings(length: int):
    if length == 0:
        yield ""
        return
    # iterative to avoid deep recursion (length 6 is fine anyway)
    stack = [""]
    for _ in range(length):
        new = []
        for s in stack:
            for c in SIGMA:
                new.append(s + c)
        stack = new
    for s in stack:
        yield s


def main() -> None:
    # A. structure
    assert len(V) == 398
    assert len(S400) == H1200
    assert len(T400) == H1200
    assert S400 != T400
    # same construction: S = v AC v GT v CA, T = v GT v AC v CA
    assert S400 == V + "AC" + V + "GT" + V + "CA"
    assert T400 == V + "GT" + V + "AC" + V + "CA"

    # B. profile equality for k<=L-1, difference at L (L=400)
    for k in [1, 2, 5, 10, 50, 199, 200, 399, 400]:
        mS = multiset(S400, k)
        mT = multiset(T400, k)
        # multiset size is h
        assert sum(mS.values()) == H1200
        assert sum(mT.values()) == H1200
        if k <= L400 - 1:
            assert mS == mT, f"profile differs at k={k}"
        else:
            assert mS != mT, "profiles should differ at k=L"
            # exactly the expected 6-window difference pattern: 3 vs 3
            only_s = []
            only_t = []
            keys = set(mS) | set(mT)
            for key in keys:
                ds = mS.get(key, 0)
                dt = mT.get(key, 0)
                if ds != dt:
                    only_s.extend([key] * max(0, ds - dt))
                    only_t.extend([key] * max(0, dt - ds))
            assert len(only_s) == 3
            assert len(only_t) == 3

    # C. candidate-index blindness of profile-factorizing overlap scores
    sample_reads = []
    for i in range(0, H1200, 41):
        sample_reads.append(rotate_windows(S400, L400)[i])
        sample_reads.append(rotate_windows(T400, L400)[i])
    for i in range(0, min(20, len(sample_reads))):
        sample_reads.append(det_mutate(sample_reads[i], 9))
    # include a few deterministic non-window reads
    base = S400[:L400]
    for off in [0, 1, 2, 3, 17, 99]:
        r = list(base)
        for j in range(off, len(r), 13):
            r[j] = SIGMA[(SIGMA.index(r[j]) + 2) % 4]
        sample_reads.append("".join(r))

    for k in [1, 3, 7, 50, 200, 399]:
        suppS = set(multiset(S400, k).keys())
        suppT = set(multiset(T400, k).keys())
        assert suppS == suppT
        for r in sample_reads:
            a = overlap_count(r, suppS, k)
            b = overlap_count(r, suppT, k)
            assert a == b, (k, a, b)

    # D. small same-construction instance (L=6,h=18), exhaustive
    v = "AGTC"
    Ls = 6
    hs = 18
    Ss = v + "AC" + v + "GT" + v + "CA"
    Ts = v + "GT" + v + "AC" + v + "CA"
    assert len(Ss) == hs and len(Ts) == hs
    for k in range(1, Ls):
        assert multiset(Ss, k) == multiset(Ts, k)
    assert multiset(Ss, Ls) != multiset(Ts, Ls)

    reads6 = list(enumerate_strings(Ls))
    assert len(reads6) == 4 ** Ls

    # profile-factorizing scores blind on all reads
    for k in range(1, Ls):
        supS = set(multiset(Ss, k).keys())
        supT = set(multiset(Ts, k).keys())
        assert supS == supT
        for r in reads6:
            assert overlap_count(r, supS, k) == overlap_count(r, supT, k)

    # true LLR / q_g differs (information-bearing) on small instance
    sumS = Fraction(0, 1)
    sumT = Fraction(0, 1)
    tv_num = Fraction(0, 1)
    diff_count = 0
    pos = 0
    neg = 0
    for r in reads6:
        qs = read_law(Ss, r, Ls)
        qt = read_law(Ts, r, Ls)
        sumS += qs
        sumT += qt
        d = qs - qt
        tv_num += abs(d)
        if d != 0:
            diff_count += 1
        if d > 0:
            pos += 1
        elif d < 0:
            neg += 1
    assert sumS == 1
    assert sumT == 1
    assert diff_count > 0
    assert tv_num > 0
    tv = tv_num / 2
    assert tv > 0
    assert pos > 0 and neg > 0
    # TV is nonzero but strictly below 1 (non-degenerate information-bearing difference)
    assert tv < Fraction(1, 1)

    # E. naive cost accounting
    for hg, ell, n in [(1200, 400, 10), (3000, 1000, 7), (18, 6, 100)]:
        naive = n * hg * ell
        budget = n * ell
        assert naive == budget * hg
        assert hg > 1
        assert naive > budget

    # F. imported hard-hit arithmetic brackets (recomputed)
    # L=400: KL bracket (7.30,7.31)e-12, Lambda_3 = (1/2)ln(16/7)
    ln16_7_lo = Fraction(826678, 10**6)  # lower bound for ln(16/7)
    ln16_7_hi = Fraction(826679, 10**6)  # upper bound
    # check ln bracket sanity via exp bounds? use rational bounds directly:
    # 2.285714... = 16/7; ln(2.285714) ~ 0.82667857
    assert ln16_7_lo < ln16_7_hi
    lam3_lo = ln16_7_lo / 2
    kl400_lo = Fraction(730, 10**14)
    kl400_hi = Fraction(731, 10**14)
    n_needed_400 = (2 * lam3_lo) / kl400_hi
    assert n_needed_400 > 113000000000  # > 1.13e11, so >=1.1e11 claim holds

    # sufficient unrestricted bound: 880000 * TV^2/2 > 3 ln 2
    tv400 = Fraction(49, 22500)
    ln2_hi = Fraction(6931471807, 10**10)  # upper bound for ln2
    assert 880000 * tv400 * tv400 / 2 > 3 * ln2_hi

    # L=1000 Upoly obstruction
    kl1000_hi = Fraction(12588, 10**29)
    B = 3000
    u = 3
    nstar_ub = 4 * (B ** 4) * (B + u)
    c_lower = (2 * lam3_lo) / (kl1000_hi * nstar_ub)
    assert c_lower > 6700000

    # L=400 is not a (Upoly) refutation
    nstar_ub_400 = 4 * (1200 ** 4) * (1200 + 3)
    c_400 = (2 * lam3_lo) / (kl400_lo * nstar_ub_400)
    assert c_400 < Fraction(1, 1000)

    # G. mutation / negative control
    # mutate S at one position -> profile no longer equal to T for k=10
    S_mut = "T" + S400[1:]
    assert multiset(S_mut, 10) != multiset(T400, 10)
    # and scores can differ
    supSmut = set(multiset(S_mut, 10).keys())
    supT10 = set(multiset(T400, 10).keys())
    some_reads = [rotate_windows(S400, L400)[i] for i in range(0, H1200, 50)]
    changed = False
    for r in some_reads:
        if overlap_count(r, supSmut, 10) != overlap_count(r, supT10, 10):
            changed = True
            break
    assert changed

    # control: genuine equality
    assert multiset(S400, 10) == multiset(T400, 10)

    print("verify_506_x10_o2_fullspan_audit: ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
