#!/usr/bin/env python3
"""Independent finite verifier for near-periodic-final-audit-506.md.

Written from the definitions; imports nothing from the audited verifier.
Standard library only. Exact Fraction/integer arithmetic except lines
labelled numeric. Finite evidence only.
"""

from __future__ import annotations

import math
import random
from collections import Counter
from fractions import Fraction
from itertools import product

ALPH = 4
K_DIAG = Fraction(19, 20)
K_OFF = Fraction(1, 60)
ALPHA = Fraction(59, 56)
BETA = Fraction(-1, 56)


def Mch(a: int, u: int) -> Fraction:
    return ALPHA if a == u else BETA


def D_of(S, h):
    L = len(S)
    return sum(1 for x in range(L) if S[x] != S[(x + h) % L])


def folded(S, h):
    L = len(S)
    M = L // h
    V = []
    for c in range(h):
        cnt = Counter(S[c + k * h] for k in range(M))
        # deterministic tie-break: most frequent, then smallest letter
        V.append(sorted(cnt.items(), key=lambda kv: (-kv[1], kv[0]))[0][0])
    V = tuple(V)
    r = sum(1 for x in range(L) if S[x] != V[x % h])
    return V, r


def min_linear_period(W):
    p = len(W)
    for d in range(1, p + 1):
        if p % d == 0 and all(W[i] == W[i % d] for i in range(p)):
            return d
    return p


def cyclic_stabiliser_min(W):
    """Smallest s>0 with W shifted by s equal to W (cyclic), or len(W)."""
    h = len(W)
    for s in range(1, h + 1):
        if all(W[c] == W[(c + s) % h] for c in range(h)):
            return s
    return h


def check_channel_and_f():
    # K inverse: Mch(.,u) sums to 1; f(u,v) exact table.
    for u in range(ALPH):
        assert sum(Mch(a, u) for a in range(ALPH)) == 1
    f = {}
    for u in range(ALPH):
        for v in range(ALPH):
            f[(u, v)] = sum(
                Mch(a, u) * Mch(b, v) for a in range(ALPH) for b in range(ALPH) if a != b
            )
    assert f[(0, 0)] == Fraction(-87, 784), f[(0, 0)]
    assert f[(0, 1)] == Fraction(813, 784), f[(0, 1)]
    # note's crude per-term bound contains the exact values
    lo = 12 * ALPHA * BETA
    hi = 12 * ALPHA * ALPHA
    assert lo <= min(f.values()) and max(f.values()) <= hi
    assert float(hi) < 13.33 and float(hi * hi) < 178  # second-moment bound valid
    # E[f(Y,Y')] = 1[clean pair differs], exact over the channel
    for cu in range(ALPH):
        for cv in range(ALPH):
            e = Fraction(0)
            for yu in range(ALPH):
                for yv in range(ALPH):
                    p = K_DIAG if yu == cu else K_OFF
                    p *= K_DIAG if yv == cv else K_OFF
                    e += p * f[(yu, yv)]
            want = Fraction(0) if cu == cv else Fraction(1)
            assert e == want, (cu, cv, e)
    print("[ok] single-lag statistic: exact f values -87/784 (equal) and "
          "813/784 (unequal); note's crude range/second-moment bounds valid; "
          "E[f]=1[clean letters differ] exactly")


def check_Z_unbiased():
    # E[Z_h] = D_h exactly, by full enumeration at L=3 over rotations+noise.
    L = 3
    words = [(0, 1, 2), (0, 0, 1), (1, 2, 0)]
    for S in words:
        for h in (1, 2):
            tot = Fraction(0)
            for read in product(range(3), repeat=L):  # ternary sub-alphabet check
                pass  # placeholder replaced below by DNA enumeration on 2 letters
            # full DNA enumeration would be 4^3=64 reads x 3 rotations: cheap
            grand = Fraction(0)
            for R in range(L):
                for read in product(range(ALPH), repeat=L):
                    p = Fraction(1)
                    for i in range(L):
                        p *= K_DIAG if read[i] == S[(i + R) % L] else K_OFF
                    z = sum(
                        sum(Mch(a, read[x]) * Mch(b, read[(x + h) % L])
                            for a in range(ALPH) for b in range(ALPH) if a != b)
                        for x in range(L)
                    )
                    grand += p * z
            grand /= L  # average over uniform R
            assert grand == D_of(S, h), (S, h, grand, D_of(S, h))
    print("[ok] E[Z_h]=D_h exactly (full enumeration, L=3 DNA, all rotations)")


def greedy_colour(L, h):
    Mh = L // h
    col = [None] * L
    for c0 in range(h):
        cyc = [(c0 + k * h) % L for k in range(Mh)]
        for i, x in enumerate(cyc):
            banned = set()
            if i > 0:
                banned.add(col[cyc[i - 1]])
            if i == Mh - 1 and Mh > 1:
                banned.add(col[cyc[0]])
            col[x] = next(c for c in range(3) if c not in banned)
    return col


def check_colouring():
    for L in (12, 30, 60, 200, 2000):
        for h in [d for d in range(1, L) if L % d == 0]:
            col = greedy_colour(L, h)
            for x in range(L):
                assert col[x] != col[(x + h) % L], (L, h, x)  # proper
            sizes = Counter(col)
            # even cycles 2-colour to M/2 per cycle; total <= L/2 + h (note claims <=L/2 per read)
            assert max(sizes.values()) <= L // 2 + h, (L, h, sizes)
            # disjoint pairs within a colour class
            for c in range(3):
                seen = set()
                for x in range(L):
                    if col[x] == c:
                        pr = {x, (x + h) % L}
                        assert not (pr & seen), (L, h, c, x)
                        seen |= pr
    print("[ok] greedy colouring of h-cycles is proper, each class <=L/2+h per "
          "read (even cycles 2-colour to L/2), same-colour lag pairs disjoint (finite)")


def check_theoremF_union():
    # Note's formula: Pr[|Dhat_h-D_h|>=M/4] <= 6 exp(-m M^2/(288(89L+0.4M))).
    # Exponent ratio increasing in M: derivative numerator 2M(89L+0.4M)-0.4M^2>0.
    # Union over D'<=2 sqrt(L) must be <= delta/3: e >= t ln2 + ln(18 D').
    worst = None
    for L in (2000, 3000, 5000, 20000, 100000, 1000000):
        lnL = math.log(L)
        Mmin = math.sqrt(L * lnL)
        for t in (3, 10, 100, 1000, 30000):
            s = t + lnL
            m = math.ceil(7000 * s)
            e = m * Mmin * Mmin / (288 * (89 * L + 0.4 * Mmin))
            need = t * math.log(2) + math.log(18 * 2 * math.sqrt(L))
            assert e >= need, (L, t, e, need)
            margin = e - need
            if worst is None or margin < worst[0]:
                worst = (margin, L, t)
    print(f"[ok] Theorem F union exponent closes with C0=7000 on grid "
          f"(numeric; smallest margin {worst[0]:.2f} nats at L={worst[1]}, t={worst[2]})")


def check_selection_reads():
    # n_sel = D' * ceil(C0 s) <= 314 L s using D' <= 2 sqrt(L) (ceil included).
    for L in (2000, 2016, 3000, 5000, 20000, 100000, 1000000):
        for t in (3, 10, 100, 1000):
            s = t + math.log(L)
            m = math.ceil(7000 * s)
            assert 2 * math.sqrt(L) * m <= 314 * L * s, (L, t)
            # total blocks fit in n = ceil(350 L s)
            total = 2 * math.sqrt(L) * m + math.ceil(s) + math.ceil(16 * L * s)
            assert total <= math.ceil(350 * L * s), (L, t, total)
    print("[ok] selection reads D'*ceil(C0 s) <= 314 L s and all blocks fit "
          "in ceil(350 L s), ceil included (numeric grid)")


def check_L200_and_scaled():
    # L=200 instance from the note.
    L = 200
    S = [0] * L
    for k in range(24):
        S[5 * k] = 1
    S = tuple(S)
    assert min_linear_period(S) == L
    Hmax = math.sqrt(L / math.log(L))
    divs = sorted(d for d in range(1, L) if L % d == 0 and d <= Hmax)
    Ds = {h: D_of(S, h) for h in divs}
    assert divs == [1, 2, 4, 5] and Ds[5] == 2 and Ds[5] < min(Ds[h] for h in divs if h != 5)
    _, r5 = folded(S, 5)
    assert r5 == 16 and r5 > (L // 5) / 4
    # Scaled in-range analogue (this audit): L=2000, defects 0,5,...,995.
    L = 2000
    S = [0] * L
    for k in range(200):
        S[5 * k] = 1
    S = tuple(S)
    assert min_linear_period(S) == L
    Hmax = math.sqrt(L / math.log(L))
    divs = sorted(d for d in range(1, L) if L % d == 0 and d <= Hmax)
    Ds = {h: D_of(S, h) for h in divs}
    assert Ds[5] == 2 and Ds[5] < min(Ds[h] for h in divs if h != 5), Ds
    _, r5 = folded(S, 5)
    assert r5 == 200 and r5 > (L // 5) / 4  # 200 > 100, tie in residue 0 mod 5
    print("[ok] D-only counterexample recomputed: L=200 (note) D_5=2 unique "
          "min, r_5=16>10; scaled L=2000 analogue (audit) D_5=2 unique min, r_5=200>100")


def check_bias_arithmetic():
    # Exact fractions from the note's alignment-fraction paragraph.
    bias7 = Fraction(7, 16)          # K_* M_h / N with K_* = 7 h s
    thresh = Fraction(7, 15)         # (7/15) N threshold
    assert bias7 < thresh            # bias below full threshold...
    assert not (bias7 < thresh / 2)  # ...but NOT below half of it, as printed
    remaining = thresh - bias7
    assert remaining == Fraction(7, 240)
    shrink = (remaining / thresh) ** 2
    assert shrink == Fraction(1, 256)
    # Repaired allowance K_* = ceil(h s): bias ratio 1/16.
    bias1 = Fraction(1, 16)
    assert bias1 < thresh / 2
    a = thresh - bias1
    assert a == Fraction(97, 240)
    print("[ok] alignment bias arithmetic exact: note's 7/16 is NOT < (7/15)/2 "
          "(remaining threshold 7/240 N, exponent shrink 1/256); "
          "repaired K_*=hs gives bias 1/16 N < half-threshold")


def check_repaired_perletter():
    # Repaired Lemma 3.4(b): deviation s' = a N, a=97/240, summands in [-1,1],
    # variance <= N Mh. Bernstein exponent E = a^2 N / (2(Mh + a/3)), N=16 L s.
    # Need 6h exp(-E) <= 2^-t/6, i.e. E >= t ln2 + ln(36h). (numeric)
    a = 97 / 240
    for L in (2000, 5000, 20000, 100000):
        Hmax = math.sqrt(L / math.log(L))
        for h in [d for d in range(1, int(Hmax) + 1) if L % d == 0] or [1]:
            Mh = L / h
            for t in (3, 10, 100, 1000, 30000):
                s = t + math.log(L)
                if s > 16 * L - 3:
                    continue
                E = a * a * (16 * L * s) / (2 * (Mh + a / 3))
                need = t * math.log(2) + math.log(36 * h)
                assert E >= need, (L, h, t, E, need)
    print("[ok] repaired per-letter exponent (K_*=hs, a=97/240) closes on "
          "grid incl. extreme t (numeric)")


def check_eta_and_alignment_tail():
    assert Fraction(49, 295) > Fraction(1, 8)
    # 3 exp(-49M/295) <= exp(-M/8) iff M >= 27 (numeric boundary check)
    assert 3 * math.exp(-(49 / 295) * 27) <= math.exp(-27 / 8) + 1e-12
    prev = None
    for L in (2000, 5000, 20000, 100000, 1000000):
        Mmin = math.sqrt(L * math.log(L))
        Hmax = math.sqrt(L / math.log(L))
        eta = 3 * Hmax * math.exp(-(49 / 295) * Mmin)
        assert eta <= 1e-5, (L, eta)
        tail = L * math.exp(-(1681 / 4420) * Mmin)
        assert tail <= 1e-17, (L, tail)
        if prev is not None:
            assert tail < prev
        prev = tail
    print("[ok] eta<=1e-5 and L*exp(-0.38*Mmin)<=1e-17 on grid, decreasing (numeric)")


def min_shift_dist(X, Y):
    h = len(X)
    return h - max(sum(1 for c in range(h) if X[c] == Y[(c + s) % h]) for s in range(h))


def check_medoid_metric():
    # Exhaustive binary triples h<=4: triangle inequality for min-shift Hamming.
    for h in (3, 4):
        words = list(product((0, 1), repeat=h))
        for X in words:
            for Y in words:
                for Z in words:
                    assert min_shift_dist(X, Z) <= min_shift_dist(X, Y) + min_shift_dist(Y, Z)
    # Medoid comparison on random template multisets: exact fraction q>1/2 => medoid exact.
    rng = random.Random(506)
    for _ in range(300):
        h = rng.choice([4, 5, 6, 8])
        V = tuple(rng.randint(0, 3) for _ in range(h))
        K = rng.randint(3, 9)
        nbad = rng.randint(0, (K - 1) // 2)
        tmpl = []
        for i in range(K):
            if i < K - nbad:
                sh = rng.randrange(h)
                tmpl.append(tuple(V[(c + sh) % h] for c in range(h)))
            else:
                w = tuple(rng.randint(0, 3) for _ in range(h))
                tmpl.append(w if min_shift_dist(w, V) > 0 else tuple((x + 1) % 4 for x in w))
        scores = [sum(h - min_shift_dist(tmpl[i], tmpl[j]) for j in range(K)) for i in range(K)]
        best = max(range(K), key=lambda i: scores[i])
        assert min_shift_dist(tmpl[best], V) == 0
    print("[ok] min-shift Hamming triangle inequality exhaustive (binary h<=4); "
          "medoid exact whenever exact fraction >1/2 (300 random multisets)")


def check_normalisation():
    # Cyclic minimal period divides h (binary exhaustive h<=8).
    for h in range(1, 9):
        for bits in range(1 << h):
            W = tuple((bits >> i) & 1 for i in range(h))
            assert h % cyclic_stabiliser_min(W) == 0
    print("[ok] cyclic minimal period divides h (binary h<=8 exhaustive)")


def check_L2000_family():
    L = 2000
    S = [0] * L  # 0=A, 1=C background AC: positions odd are C
    for i in range(L):
        S[i] = i % 2
    E = [1 + 8 * k for k in range(249)]
    for y in E:
        assert S[y] == 1
        S[y] = 0
    S = tuple(S)
    assert min_linear_period(S) == L
    assert folded(S, 2)[1] == 249 and folded(S, 4)[1] == 249 and folded(S, 8)[1] == 1
    assert D_of(S, 2) == 498 and D_of(S, 8) == 2
    assert 8 <= math.sqrt(L / math.log(L))
    print("[ok] L=2000 family recomputed: r_2=r_4=249, r_8=1, D_2=498, D_8=2, 8<=Hmax")


def check_work_and_constants():
    assert Fraction(350, 1) / Fraction(1, 100000000) == Fraction(35000000000, 1)
    # c_q = 350 / 10^-8 = 3.5e10 exactly
    for L in (2000, 5000, 20000, 100000, 1000000):
        Hmax = math.sqrt(L / math.log(L))
        assert Hmax <= L / 6
        for h in [d for d in range(1, int(Hmax) + 1) if L % d == 0]:
            assert h * math.log(max(h, 2)) <= L or h <= 2
        for t in (3, 100):
            s = t + math.log(L)
            if s <= 16 * L - 3:
                K = math.ceil(s)
                assert K * K <= math.ceil(16 * L * s) or (s + 1) ** 2 <= 16 * L * s + 1
    # top-frequency gate mean at r_c=1: 19/20 - (14/15)/Mh > 3/4 for Mh>=123 (exact)
    assert Fraction(19, 20) - Fraction(14, 15) / 123 > Fraction(3, 4)
    print("[ok] c_q=3.5e10 exact; Hmax<=L/6, h log h<=L, K^2<=Nfold in range "
          "(numeric); top-freq mean >3/4 at r_c=1, Mh>=123 (exact)")


def main():
    check_channel_and_f()
    check_Z_unbiased()
    check_colouring()
    check_theoremF_union()
    check_selection_reads()
    check_L200_and_scaled()
    check_bias_arithmetic()
    check_repaired_perletter()
    check_eta_and_alignment_tail()
    check_medoid_metric()
    check_normalisation()
    check_L2000_family()
    check_work_and_constants()
    print("OK: all near-periodic final audit checks passed")


if __name__ == "__main__":
    main()
