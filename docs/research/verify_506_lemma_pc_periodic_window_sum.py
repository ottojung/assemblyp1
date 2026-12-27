#!/usr/bin/env python3
"""Verifier for Lemma PC-sum (coefficient mass identity), #506.

Standard library only.  Run from docs/research/:
    python3 -I verify_506_lemma_pc_periodic_window_sum.py
    python3 -I verify_506_lemma_pc_periodic_window_sum.py --mutate

Checks:
  (1) row sum:    sum_psi a(phi,psi) = lambda-k
  (2) column sum: sum_phi a(phi,psi) = lambda-k
  (3) diagonal invariance: a(phi+t,psi+t) == a(phi,psi)
  (4) closed form matches brute count
  (5) under GAP_P(k): sum_phi (N_phi - c(F_phi)) == (lambda-k) * T_total
      and equivalently sum_phi c(F_phi) == sum_phi N_phi - (lambda-k)*T_total
on an explicit arithmetic grid and by brute force on primitive circular words.
Infinite P-matches (never broken) are excluded, as in the Lemma PC verifier.
"""

from __future__ import annotations

import random
import sys

MUTATE = "--mutate" in sys.argv
CAP = 10 ** 9


def is_primitive(w: str) -> bool:
    n = len(w)
    for d in range(1, n):
        if n % d == 0 and w == w[:d] * (n // d):
            return False
    return True


def cyclic_occurrences(S: str, Q: str) -> int:
    h = len(S)
    m = len(Q)
    if m == 0:
        return h
    if m > h:
        return 0
    cnt = 0
    for x in range(h):
        ok = True
        for i in range(m):
            if S[(x + i) % h] != Q[i]:
                ok = False
                break
        if ok:
            cnt += 1
    return cnt


def match_len(S: str, P: str, x: int, phi: int):
    h, p = len(S), len(P)
    i = 0
    limit = h + p
    while i < limit and S[(x + i) % h] == P[(phi + i) % p]:
        i += 1
    if i >= limit:
        return None
    return i


def left_len(S: str, P: str, e: int, psi: int):
    h, p = len(S), len(P)
    i = 0
    limit = h + p
    while i < limit and S[(e - 1 - i) % h] == P[(psi - 1 - i) % p]:
        i += 1
    if i >= limit:
        return None
    return i


def a_brute(phi: int, psi: int, k: int, lam: int, p: int) -> int:
    return sum(1 for d in range(k, lam) if d % p == (psi - phi) % p)


def a_closed(phi: int, psi: int, k: int, lam: int, p: int) -> int:
    delta = (psi - phi - k) % p
    if delta <= lam - 1 - k:
        return (lam - 1 - k - delta) // p + 1
    return 0


def check_arithmetic_grid(checks: list[int]) -> None:
    for p in range(1, 8):
        for lam in range(2, 16):
            for k in range(1, lam):
                target = lam - k
                if MUTATE:
                    target = lam - k + 1  # wrong row sum
                # (4) closed form == brute, and (1),(2),(3)
                for phi in range(p):
                    row = 0
                    for psi in range(p):
                        ab = a_brute(phi, psi, k, lam, p)
                        ac = a_closed(phi, psi, k, lam, p)
                        assert ab == ac, (p, lam, k, phi, psi, ab, ac)
                        row += ab
                        # (3) diagonal invariance
                        for t in range(p):
                            assert a_brute((phi + t) % p, (psi + t) % p, k, lam, p) == ab
                        checks[0] += 1
                    assert row == target, ("row", p, lam, k, phi, row, target)
                    checks[0] += 1
                for psi in range(p):
                    col = sum(a_brute(phi, psi, k, lam, p) for phi in range(p))
                    assert col == target, ("col", p, lam, k, psi, col, target)
                    checks[0] += 1


def check_word(S: str, P: str, L: int, k: int, checks: list[int]) -> None:
    h = len(S)
    p = len(P)
    lam = L - 1
    if lam < 2 or k < 1 or k > lam - 1 or lam > h:
        return
    if not is_primitive(S) or not is_primitive(P) or p >= h:
        return

    # compute match lengths; exclude infinite matches
    ell = {}
    for x in range(h):
        for phi in range(p):
            v = match_len(S, P, x, phi)
            if v is None:
                return
            ell[(x, phi)] = v

    # maximal P-matches (by left break)
    max_matches = []  # (start, end_phase, length)
    for x in range(h):
        for psi in range(p):
            r = left_len(S, P, x, psi)
            if r is None:
                return
            # left break at x-r
            start = (x - r) % h
            phi0 = (psi - r) % p
            prev = S[(start - 1) % h]
            prev_expected = P[(phi0 - 1) % p]
            if prev == prev_expected:
                continue
            # right break at x
            cur = S[x % h]
            cur_expected = P[psi % p]
            if cur == cur_expected:
                continue
            # sanity: the match really holds
            ok = True
            for i in range(r):
                if S[(start + i) % h] != P[(phi0 + i) % p]:
                    ok = False
                    break
            if not ok:
                continue
            max_matches.append((start, psi, r))

    gap = all(not (k <= r <= lam - 1) for (_, _, r) in max_matches)

    # N_phi, c(F_phi)
    N = []
    C = []
    for phi in range(p):
        Fphi = ''.join(P[(phi + i) % p] for i in range(lam))
        cF = cyclic_occurrences(S, Fphi)
        nphi = sum(1 for x in range(h) if ell[(x, phi)] >= k)
        cphi = sum(1 for x in range(h) if ell[(x, phi)] >= lam)
        assert cphi == cF, (S, P, L, k, phi, cphi, cF)
        N.append(nphi)
        C.append(cphi)
        checks[0] += 1

    # T_psi
    T = [0] * p
    for (_, psi, r) in max_matches:
        if r >= lam:
            T[psi] += 1
    T_total = sum(T)

    # (1)-(4) arithmetic identities on this instance's parameters
    for phi in range(p):
        row = sum(a_brute(phi, psi, k, lam, p) for psi in range(p))
        assert row == lam - k
        checks[0] += 1
    for psi in range(p):
        col = sum(a_brute(phi, psi, k, lam, p) for phi in range(p))
        assert col == lam - k
        checks[0] += 1

    # (5) total-mass corollary under GAP
    if gap:
        lhs = sum(N[phi] - C[phi] for phi in range(p))
        rhs = (lam - k) * T_total
        assert lhs == rhs, ("mass", S, P, L, k, lhs, rhs, N, C, T)
        # equivalent form
        assert sum(C) == sum(N) - (lam - k) * T_total
        checks[0] += 2
    else:
        # necessity witness exists for some phi (Lemma PC(3)); mass may differ.
        # We only record that we saw a non-GAP case.
        checks[0] += 1


def enumerate_words(alpha: str, n: int):
    if n == 0:
        yield ''
        return
    # iterative product
    idx = [0] * n
    while True:
        yield ''.join(alpha[i] for i in idx)
        j = n - 1
        while j >= 0 and idx[j] == len(alpha) - 1:
            idx[j] = 0
            j -= 1
        if j < 0:
            return
        idx[j] += 1


def main() -> None:
    checks = [0]
    check_arithmetic_grid(checks)

    # brute force small primitive circular words (bounded for speed)
    cases = []
    for alpha in ["01", "012"]:
        max_h = 8 if len(alpha) == 2 else 6
        for h in range(4, max_h + 1):
            S_count = 0
            for S in enumerate_words(alpha, h):
                if not is_primitive(S):
                    continue
                S_count += 1
                if S_count > 40:
                    break
                for p_len in range(1, min(h - 1, 4) + 1):
                    P_count = 0
                    for P in enumerate_words(alpha, p_len):
                        if not is_primitive(P):
                            continue
                        P_count += 1
                        if P_count > 12:
                            break
                        if len(P) >= h:
                            continue
                        for L in range(3, min(h, 7) + 1):
                            lam = L - 1
                            for k in range(1, lam):
                                cases.append((S, P, L, k))

    # deterministic planted 4-letter cases
    rng = random.Random(506251)
    alphabet = "ACGT"
    for _ in range(120):
        h = rng.randint(5, 10)
        S = ''.join(rng.choice(alphabet) for _ in range(h))
        if not is_primitive(S):
            continue
        p_len = rng.randint(1, min(4, h - 2))
        P = ''.join(rng.choice(alphabet) for _ in range(p_len))
        if not is_primitive(P):
            continue
        L = rng.randint(3, min(h, 8))
        lam = L - 1
        if lam < 2:
            continue
        k = rng.randint(1, lam - 1)
        cases.append((S, P, L, k))

    # include some explicit GAP/non-GAP friendly cases
    cases.extend([
        ("AAAABAAA", "A", 4, 1),
        ("AAAABAAA", "A", 5, 2),
        ("ABABABAC", "AB", 5, 2),
        ("ABABABAC", "AB", 6, 2),
        ("ABCABCABD", "ABC", 6, 2),
        ("AABCAABCAAD", "AABC", 7, 3),
        ("010010001", "01", 5, 2),
    ])

    seen = set()
    for S, P, L, k in cases:
        key = (S, P, L, k)
        if key in seen:
            continue
        seen.add(key)
        check_word(S, P, L, k, checks)

    print(f"OK: {checks[0]} checks passed (Lemma PC-sum: coefficient mass identity)")


if __name__ == "__main__":
    main()
