#!/usr/bin/env python3
"""Verifier for docs/research/logdet-crosslength-506.md.

Stdlib only. Exit 0 on success.
"""
from __future__ import annotations

import itertools
import math
from fractions import Fraction

LAMBDA = Fraction(14, 15)
LAMBDA_F = 14.0 / 15.0


def is_primitive(s: str) -> bool:
    n = len(s)
    return all(s != s[:d] * (n // d) for d in range(1, n) if n % d == 0)


def rotations(s: str):
    return [s[i:] + s[:i] for i in range(len(s))]


def necklace_min(s: str) -> str:
    return min(rotations(s))


def primitive_necklaces(n: int, alphabet: str):
    seen = set()
    for t in itertools.product(alphabet, repeat=n):
        s = ''.join(t)
        if not is_primitive(s):
            continue
        m = necklace_min(s)
        if m not in seen:
            seen.add(m)
            yield m


def window_counts(w: str, L: int):
    h = len(w)
    ww = w + w[:L - 1]
    counts = {}
    for i in range(h):
        x = ww[i:i + L]
        counts[x] = counts.get(x, 0) + 1
    return counts


def all_windows(alphabet: str, L: int):
    return [''.join(t) for t in itertools.product(alphabet, repeat=L)]


def marginal_counts(counts: dict, L: int, J: tuple):
    # J is a tuple of 0-based positions in increasing order
    out = {}
    for x, c in counts.items():
        key = ''.join(x[j] for j in J)
        out[key] = out.get(key, 0) + c
    return out


def diff_vector(counts_s, h, counts_g, hp, alphabet, L, J=None):
    # returns dict key -> Fraction difference p_S-p_g on marginal J (or full)
    if J is None:
        keys = all_windows(alphabet, L)
        def get(c, k):
            return c.get(k, 0)
    else:
        m = len(J)
        keys = [''.join(t) for t in itertools.product(alphabet, repeat=m)]
        counts_s = marginal_counts(counts_s, L, J)
        counts_g = marginal_counts(counts_g, L, J)
        def get(c, k):
            return c.get(k, 0)
    return {k: Fraction(get(counts_s, k), h) - Fraction(get(counts_g, k), hp) for k in keys}


def l1(vec):
    return sum(abs(v) for v in vec.values())


def support(vec):
    return [k for k, v in vec.items() if v != 0]


def first_nonzero_marginal_order(counts_s, h, counts_g, hp, alphabet, L):
    # returns (m, J, D_J) for first nonzero marginal order, or None
    for m in range(1, L + 1):
        for J in itertools.combinations(range(L), m):
            D = diff_vector(counts_s, h, counts_g, hp, alphabet, L, J)
            if any(v != 0 for v in D.values()):
                # verify lower marginals vanish
                for r in range(1, m):
                    for K in itertools.combinations(range(m), r):
                        # marginal of D_J over K
                        DK = {}
                        for key, v in D.items():
                            kk = ''.join(key[j] for j in K)
                            DK[kk] = DK.get(kk, Fraction(0)) + v
                        assert all(v == 0 for v in DK.values()), (m, J, r, K, DK)
                return m, J, D
    return None


def noisy_read_law(counts, h, alphabet, L):
    # q_w = K^{⊗L} p_w as dict over windows, floats for KL/TV/D_B check
    # compute via tensor application by coordinates
    q = alphabet
    s = len(q)
    # start with p_w
    p = {}
    for x in all_windows(q, L):
        p[x] = counts.get(x, 0) / h
    # apply K on each coordinate
    cur = p
    for j in range(L):
        nxt = {}
        for x, prob in cur.items():
            if prob == 0.0:
                continue
            for b in q:
                # replace x[j] by b with K(b|x[j])
                match = 1.0 if b == x[j] else 0.0
                k = LAMBDA_F * match + (1.0 - LAMBDA_F) / s
                y = x[:j] + b + x[j + 1:]
                nxt[y] = nxt.get(y, 0.0) + prob * k
        cur = nxt
    # normalize small drift
    total = sum(cur.values())
    for k in cur:
        cur[k] /= total
    return cur


def tv(p, q):
    keys = set(p) | set(q)
    return 0.5 * sum(abs(p.get(k, 0.0) - q.get(k, 0.0)) for k in keys)


def d_bhat(p, q):
    # D_B = -ln BC
    keys = set(p) | set(q)
    bc = sum(math.sqrt(max(p.get(k, 0.0), 0.0) * max(q.get(k, 0.0), 0.0)) for k in keys)
    bc = min(max(bc, 1e-300), 1.0)
    return -math.log(bc)


def kl(p, q):
    s = 0.0
    for k, pv in p.items():
        if pv <= 0.0:
            continue
        qv = q.get(k, 0.0)
        if qv <= 0.0:
            return float('inf')
        s += pv * math.log(pv / qv)
    return s


def check_quantization_and_bounds():
    checks = 0
    for alphabet, max_h, max_L in [('AC', 7, 4), ('ACG', 6, 3)]:
        # collect primitive necklaces by length
        by_h = {}
        for h in range(2, max_h + 1):
            by_h[h] = list(primitive_necklaces(h, alphabet))
        lengths = sorted(by_h)
        for i, h in enumerate(lengths):
            for j, hp in enumerate(lengths):
                if j <= i:
                    continue
                g0 = math.gcd(h, hp)
                lcm = h * hp // g0
                a = h // g0
                b = hp // g0
                for L in range(2, min(h, hp, max_L) + 1):
                    for s in by_h[h]:
                        cs = window_counts(s, L)
                        for t in by_h[hp]:
                            ct = window_counts(t, L)
                            Dfull = diff_vector(cs, h, ct, hp, alphabet, L)
                            if all(v == 0 for v in Dfull.values()):
                                continue
                            # Lemma Q: every entry is integer multiple of 1/lcm
                            for v in Dfull.values():
                                # v = (b*cs - a*ct)/lcm
                                num = v * lcm
                                assert num == Fraction(int(num), 1), (s, t, L, v, lcm)
                                checks += 1
                            # minimum nonzero mass
                            nonzero = [abs(v) for v in Dfull.values() if v != 0]
                            assert min(nonzero) >= Fraction(1, lcm)
                            checks += 1
                            # first nonzero marginal
                            res = first_nonzero_marginal_order(cs, h, ct, hp, alphabet, L)
                            assert res is not None
                            m, J, DJ = res
                            # lower marginals vanish (asserted inside)
                            # l1 bound
                            assert l1(DJ) >= Fraction(2 ** m, lcm)
                            checks += 1
                            # support >= 2^m
                            assert len(support(DJ)) >= 2 ** m
                            checks += 1
                            # Proposition X / Lemma S on noisy full laws
                            qs = noisy_read_law(cs, h, alphabet, L)
                            qg = noisy_read_law(ct, hp, alphabet, L)
                            tvv = tv(qs, qg)
                            db = d_bhat(qs, qg)
                            # TV >= lambda^m / lcm (marginal gives >= lambda^m/lcm but full >= marginal)
                            # Actually Lemma S uses m(D) as min marginal order; TV >= lambda^m / lcm
                            assert tvv >= LAMBDA_F ** m / lcm - 1e-12, (tvv, m, lcm, s, t, L)
                            assert db >= (LAMBDA_F ** (2 * m)) / (2 * lcm * lcm) - 1e-12, (db, m, lcm)
                            checks += 1
                            # KL via Pinsker on noisy J-marginal
                            # compute noisy marginal directly
                            # marginal of q on J
                            def marginal_q(qdist, Jset, alpha, Lfull):
                                out = {}
                                for x, prob in qdist.items():
                                    key = ''.join(x[jj] for jj in Jset)
                                    out[key] = out.get(key, 0.0) + prob
                                return out
                            qJ_s = marginal_q(qs, J, alphabet, L)
                            qJ_g = marginal_q(qg, J, alphabet, L)
                            klJ = kl(qJ_s, qJ_g)
                            bound = 0.5 * ((4 * LAMBDA_F * LAMBDA_F) ** m) / (lcm * lcm)
                            assert klJ >= bound - 1e-10, (klJ, bound, m, lcm, s, t, L)
                            checks += 1
    return checks


def check_witness_family():
    checks = 0
    alphabet = 'AC'
    for L in range(2, 9):
        for h in range(L, 21):
            hp = h + 1
            lcm = h * hp  # coprime
            s = 'A' * (h - 1) + 'C'
            t = 'A' * h + 'C'
            cs = window_counts(s, L)
            ct = window_counts(t, L)
            Dfull = diff_vector(cs, h, ct, hp, alphabet, L)
            # exact differences
            aL = 'A' * L
            assert Dfull[aL] == Fraction(-L, h * hp)
            # all L windows containing the single C carry +1/lcm
            for j in range(L):
                key = 'A' * (L - 1 - j) + 'C' + 'A' * j
                assert Dfull.get(key, Fraction(0)) == Fraction(1, h * hp), (L, h, j, key)
            assert sum(1 for v in Dfull.values() if v != 0) == L + 1
            checks += 1
            # minimum nonzero mass exactly 1/lcm
            nonzero = [abs(v) for v in Dfull.values() if v != 0]
            assert min(nonzero) == Fraction(1, lcm)
            checks += 1
            # m == 1 (one-letter marginal differs)
            res = first_nonzero_marginal_order(cs, h, ct, hp, alphabet, L)
            assert res is not None
            m, J, DJ = res
            assert m == 1
            # the one-letter marginal on last position gives C/A difference
            assert l1(DJ) == Fraction(2, lcm)
            checks += 1
            # Proposition X bounds
            qs = noisy_read_law(cs, h, alphabet, L)
            qg = noisy_read_law(ct, hp, alphabet, L)
            assert tv(qs, qg) >= LAMBDA_F / lcm - 1e-12
            assert d_bhat(qs, qg) >= LAMBDA_F * LAMBDA_F / (2 * lcm * lcm) - 1e-12
            checks += 1
    return checks


def check_mutation():
    # replacing lcm by h in cross-length bound fails on a coprime pair
    alphabet = 'AC'
    L = 2
    s = 'A' * 4 + 'C'  # h=5
    t = 'A' * 5 + 'C'  # h'=6
    h, hp = 5, 6
    lcm = 30
    cs = window_counts(s, L)
    ct = window_counts(t, L)
    Dfull = diff_vector(cs, h, ct, hp, alphabet, L)
    # actual minimum nonzero mass is 1/lcm, not 1/h
    nonzero = [abs(v) for v in Dfull.values() if v != 0]
    actual = min(nonzero)
    assert actual == Fraction(1, lcm)
    # wrong bound using h would claim >=1/h
    assert not (actual >= Fraction(1, h))
    # and the induced wrong TV bound fails
    qs = noisy_read_law(cs, h, alphabet, L)
    qg = noisy_read_law(ct, hp, alphabet, L)
    tvv = tv(qs, qg)
    wrong = LAMBDA_F / h
    assert tvv < wrong  # wrong bound is violated
    return 1


def main():
    checks = 0
    checks += check_quantization_and_bounds()
    checks += check_witness_family()
    checks += check_mutation()
    print(f"verify_506_logdet_crosslength: OK ({checks} checks)")


if __name__ == '__main__':
    main()
