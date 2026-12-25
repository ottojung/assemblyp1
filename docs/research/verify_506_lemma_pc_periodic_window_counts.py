#!/usr/bin/env python3
"""Verifier for Lemma PC (periodic window counts): combinatorics-on-words lemma, #506.

Standard library only.  Run from docs/research/:
    python3 -I verify_506_lemma_pc_periodic_window_counts.py
    python3 -I verify_506_lemma_pc_periodic_window_counts.py --mutate

Checks, by brute force on small circular words:
  * position forms N_phi = #{x: l_phi(x) >= k}, c(F_phi) = #{x: l_phi(x) >= lambda};
  * closed form of a(phi, psi) (brute count vs. floor formula);
  * the count formula c(F_phi) = N_phi - sum_psi a(phi,psi) T_psi under GAP_P(k);
  * necessity: without GAP_P(k) the right side differs from c(F_phi) for some phi;
  * end patterns: T_psi = sum_{b != P[psi]} c(kappa_{psi-k} b) = sum_{b != P[psi]} c(F_{psi-lambda} b);
  * start patterns: starts with phase phi = sum_{b != P[phi-1]} c(b kappa_phi) = sum_{b != P[phi-1]} c(b F_phi).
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


def match_len(S: str, P: str, x: int, phi: int, cap: int = 10 ** 9) -> int:
    h, p = len(S), len(P)
    i = 0
    limit = h + p  # cap for "infinite"
    while i < limit and S[(x + i) % h] == P[(phi + i) % p]:
        i += 1
    if i >= limit:
        return None  # type: ignore
    return i


def left_len(S: str, P: str, e: int, psi: int) -> int:
    h, p = len(S), len(P)
    i = 0
    limit = h + p
    while i < limit and S[(e - 1 - i) % h] == P[(psi - 1 - i) % p]:
        i += 1
    if i >= limit:
        return None  # type: ignore
    return i


def a_closed(phi: int, psi: int, k: int, lam: int, p: int) -> int:
    delta = (psi - phi - k) % p
    if delta <= lam - 1 - k:
        return (lam - 1 - k - delta) // p + 1
    return 0


def a_brute(phi: int, psi: int, k: int, lam: int, p: int) -> int:
    cnt = 0
    for d in range(k, lam):
        if d % p == (psi - phi) % p:
            cnt += 1
    return cnt


def check_case(S: str, P: str, L: int, k: int, checks: list[int]) -> None:
    h = len(S)
    p = len(P)
    lam = L - 1
    if lam < 2 or k < 1 or k > lam - 1:
        return
    if lam > h:
        return
    if not is_primitive(S) or not is_primitive(P):
        return
    if len(P) >= h:
        return

    # precompute match_len and left_len
    ell = {}
    lft = {}
    inf = False
    for x in range(h):
        for phi in range(p):
            v = match_len(S, P, x, phi)
            w = left_len(S, P, x, phi)
            if v is None or w is None:
                inf = True
            ell[(x, phi)] = CAP if v is None else v
            lft[(x, phi)] = CAP if w is None else w
    if inf:
        return

    # maximal match lengths (left breaks)
    rs = []
    for x in range(h):
        for phi in range(p):
            if S[(x - 1) % h] != P[(phi - 1) % p] and ell[(x, phi)] >= 1:
                rs.append(ell[(x, phi)])

    gap = all(not (k <= r <= lam - 1) for r in rs)

    # T_psi: ends e with S[e]!=P[psi] and left_len >= lam
    T = [0] * p
    for e in range(h):
        for psi in range(p):
            if S[e] != P[psi] and lft[(e, psi)] >= lam:
                T[psi] += 1

    # N_phi, cF_phi
    def Nphi(phi):
        return sum(1 for x in range(h) if ell[(x, phi)] >= k)

    def cFphi(phi):
        return sum(1 for x in range(h) if ell[(x, phi)] >= lam)

    # closed form a
    for phi in range(p):
        for psi in range(p):
            assert a_closed(phi, psi, k, lam, p) == a_brute(phi, psi, k, lam, p)
            checks[0] += 1

    # formula
    rhs_list = []
    for phi in range(p):
        rhs = Nphi(phi)
        for psi in range(p):
            a = a_closed(phi, psi, k, lam, p)
            if MUTATE:
                a = a + 1  # deliberate false mutation in one term (will mismatch)
            rhs -= a * T[psi]
        rhs_list.append(rhs)

    if gap:
        for phi in range(p):
            expected = cFphi(phi)
            assert rhs_list[phi] == expected, (S, P, L, k, phi, rhs_list[phi], expected)
            checks[0] += 1

        # end patterns
        letters = sorted(set(S) | set(P))
        for psi in range(p):
            # kappa_{psi-k} length k
            kappa = "".join(P[(psi - k + i) % p] for i in range(k))
            s1 = 0
            for b in letters:
                if b == P[psi]:
                    continue
                s1 += cyclic_occurrences(S, kappa + b)
            F = "".join(P[(psi - lam + i) % p] for i in range(lam))
            s2 = 0
            for b in letters:
                if b == P[psi]:
                    continue
                s2 += cyclic_occurrences(S, F + b)
            target = T[psi]
            if MUTATE:
                target = target + 1
            assert T[psi] == s1, (S, P, L, k, psi, "end1", T[psi], s1)
            assert T[psi] == s2, (S, P, L, k, psi, "end2", T[psi], s2)
            checks[0] += 2

        # start patterns
        for phi in range(p):
            starts = sum(1 for x in range(h) if S[(x - 1) % h] != P[(phi - 1) % p] and ell[(x, phi)] >= lam)
            kappa = "".join(P[(phi + i) % p] for i in range(k))
            s1 = 0
            for b in letters:
                if b == P[(phi - 1) % p]:
                    continue
                s1 += cyclic_occurrences(S, b + kappa)
            F = "".join(P[(phi + i) % p] for i in range(lam))
            s2 = 0
            for b in letters:
                if b == P[(phi - 1) % p]:
                    continue
                s2 += cyclic_occurrences(S, b + F)
            assert starts == s1, (S, P, L, k, phi, "start1", starts, s1)
            assert starts == s2, (S, P, L, k, phi, "start2", starts, s2)
            checks[0] += 2

    else:
        # necessity: without GAP, rhs differs from cF for some phi
        found = False
        for phi in range(p):
            if rhs_list[phi] != cFphi(phi):
                found = True
                break
        assert found, (S, P, L, k, "necessity")
        checks[0] += 1


def main() -> int:
    checks = [0]
    rng = random.Random(506)

    # binary words
    for h in range(4, 10):
        for code in range(1 << h):
            S = "".join("01"[(code >> i) & 1] for i in range(h))
            if not is_primitive(S):
                continue
            for plen in range(2, min(4, h)):
                for pcode in range(1 << plen):
                    P = "".join("01"[(pcode >> i) & 1] for i in range(plen))
                    if not is_primitive(P):
                        continue
                    for L in range(3, h + 1):
                        lam = L - 1
                        if lam > h:
                            break
                        for k in range(1, lam):
                            check_case(S, P, L, k, checks)

    # ternary words
    for h in range(4, 7):
        for code in range(3 ** h):
            S = ""
            x = code
            for _ in range(h):
                S = "012"[x % 3] + S
                x //= 3
            if not is_primitive(S):
                continue
            for plen in range(2, min(3, h)):
                for pcode in range(3 ** plen):
                    P = ""
                    x = pcode
                    for _ in range(plen):
                        P = "012"[x % 3] + P
                        x //= 3
                    if not is_primitive(P):
                        continue
                    for L in range(3, h + 1):
                        lam = L - 1
                        if lam > h:
                            break
                        for k in range(1, lam):
                            check_case(S, P, L, k, checks)

    # planted random words over 4 letters
    alpha = "0123"
    for _ in range(20):
        h = rng.randint(8, 14)
        S = "".join(rng.choice(alpha) for _ in range(h))
        if not is_primitive(S):
            continue
        plen = rng.randint(2, 4)
        P = "".join(rng.choice(alpha) for _ in range(plen))
        if not is_primitive(P) or len(P) >= h:
            continue
        L = rng.randint(4, h)
        lam = L - 1
        if lam < 2:
            continue
        k = rng.randint(1, lam - 1)
        check_case(S, P, L, k, checks)

    # arithmetic check: a_closed matches brute
    for p in range(2, 8):
        for lam in range(3, 12):
            for k in range(1, lam):
                for phi in range(p):
                    for psi in range(p):
                        assert a_closed(phi, psi, k, lam, p) == a_brute(phi, psi, k, lam, p)
                        checks[0] += 1

    if checks[0] == 0:
        print("ERROR: no checks run", file=sys.stderr)
        return 1

    if MUTATE:
        print("MUTATION: not caught", file=sys.stderr)
        return 2

    print(f"OK: {checks[0]} checks passed (Lemma PC: periodic window counts)")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except AssertionError as e:
        if MUTATE:
            print("MUTATION: caught", file=sys.stderr)
            raise SystemExit(1)
        print(f"ASSERTION FAILED: {e}", file=sys.stderr)
        raise SystemExit(1)
    except Exception as e:
        print(f"ERROR: {e}", file=sys.stderr)
        raise SystemExit(1)
PY