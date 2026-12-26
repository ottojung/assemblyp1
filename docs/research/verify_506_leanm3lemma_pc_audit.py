#!/usr/bin/env python3
"""Finite audit checks for the Lean Lemma PC formalization (leanm3lemma-pc-506).

Checks the Lean statement's arithmetic/definition choices against the source
note (lemma-pc-periodic-window-counts-506.md): aClosed closed form equals the
brute definition, modular delta matches the note, and the Gap/start/end
counting conventions are consistent on small exhaustive cases.
"""
from __future__ import annotations

import argparse


def a_closed(phi: int, psi: int, k: int, lam: int, p: int) -> int:
    delta = (psi + p - ((phi + k) % p)) % p
    n = lam - 1 - k
    if delta <= n:
        return (n - delta) // p + 1
    return 0


def a_brute(phi: int, psi: int, k: int, lam: int, p: int) -> int:
    return sum(1 for t in range(lam - k) if (phi + k + t) % p == psi % p)


def rmatch(S: str, P: str, h: int, p: int, x: int, phi: int, l: int) -> bool:
    return all(S[(x + i) % h] == P[(phi + i) % p] for i in range(l))


def lmatch(S: str, P: str, h: int, p: int, e: int, psi: int, l: int) -> bool:
    start = (e + h - (l % h)) % h
    phase = (psi + p - (l % p)) % p
    return rmatch(S, P, h, p, start, phase, l)


def break_after(S: str, P: str, h: int, p: int, e: int, psi: int) -> bool:
    return S[e % h] != P[psi % p]


def break_before(S: str, P: str, h: int, p: int, x: int, phi: int) -> bool:
    return S[(x + h - 1) % h] != P[(phi + p - 1) % p]


def gap_end(S: str, P: str, h: int, p: int, k: int, lam: int) -> bool:
    # Lean Gap: break-ending match of length >=k implies length >=lam.
    for e in range(h):
        for psi in range(p):
            if break_after(S, P, h, p, e, psi) and lmatch(S, P, h, p, e, psi, k):
                if not lmatch(S, P, h, p, e, psi, lam):
                    return False
    return True


def gap_maximal(S: str, P: str, h: int, p: int, k: int, lam: int) -> bool:
    # Source GAP_P(k): no maximal P-match has length in [k, lam-1].
    for a in range(h):
        for phi in range(p):
            if not break_before(S, P, h, p, a, phi):
                continue
            # maximal length r from (a,phi)
            r = 0
            while r < h + lam + p + 2 and rmatch(S, P, h, p, a, phi, r + 1):
                r += 1
            e = (a + r) % h
            psi = (phi + r) % p
            if break_after(S, P, h, p, e, psi) and k <= r <= lam - 1:
                return False
    return True


def N_count(S: str, P: str, h: int, p: int, k: int, phi: int) -> int:
    return sum(1 for x in range(h) if rmatch(S, P, h, p, x, phi, k))


def c_count(S: str, P: str, h: int, p: int, lam: int, phi: int) -> int:
    return sum(1 for x in range(h) if rmatch(S, P, h, p, x, phi, lam))


def T_count(S: str, P: str, h: int, p: int, lam: int, psi: int) -> int:
    return sum(1 for e in range(h) if break_after(S, P, h, p, e, psi) and lmatch(S, P, h, p, e, psi, lam))


def start_count(S: str, P: str, h: int, p: int, lam: int, phi: int) -> int:
    return sum(1 for x in range(h) if break_before(S, P, h, p, x, phi) and rmatch(S, P, h, p, x, phi, lam))


def maximal_start_count(S: str, P: str, h: int, p: int, lam: int, phi: int) -> int:
    # Source-style maximal (both-side break) starts of length >= lam.
    total = 0
    for x in range(h):
        if not (break_before(S, P, h, p, x, phi) and rmatch(S, P, h, p, x, phi, lam)):
            continue
        # check that there is some maximal match length >=lam starting here
        # actual maximal length:
        r = 0
        while r < h + lam + p + 2 and rmatch(S, P, h, p, x, phi, r + 1):
            r += 1
        e = (x + r) % h
        psi = (phi + r) % p
        if break_after(S, P, h, p, e, psi) and r >= lam:
            total += 1
    return total


def check(mutate: bool = False) -> None:
    checks = 0

    # aClosed == aBrute
    for p in range(1, 8):
        for lam in range(1, 10):
            for k in range(0, lam):
                for phi in range(p):
                    for psi in range(p):
                        lhs = a_closed(phi, psi, k, lam, p)
                        rhs = a_brute(phi, psi, k, lam, p)
                        if mutate and (phi, psi, k, lam, p) == (0, 0, 0, 2, 1):
                            lhs += 1
                        assert lhs == rhs, (phi, psi, k, lam, p, lhs, rhs)
                        checks += 1

    # delta formula matches note: (psi-phi-k) mod p
    for p in range(1, 8):
        for phi in range(p):
            for psi in range(p):
                for k in range(0, 12):
                    delta_lean = (psi + p - ((phi + k) % p)) % p
                    delta_note = (psi - phi - k) % p
                    if mutate and (p, phi, psi, k) == (2, 0, 1, 3):
                        delta_note = (delta_note + 1) % p
                    assert delta_lean == delta_note
                    checks += 1

    # Gap equivalence and counting conventions on small words.
    words = [
        ("0001", "01"),
        ("001011", "01"),
        ("0120120", "012"),
        ("0010011", "001"),
        ("0101011", "01"),
        ("000111", "001"),
        ("abcaabc", "abc"),
    ]
    for S, P in words:
        h, p = len(S), len(P)
        for lam in range(2, min(h, 7) + 1):
            for k in range(1, lam):
                g_end = gap_end(S, P, h, p, k, lam)
                g_max = gap_maximal(S, P, h, p, k, lam)
                if mutate and (S, P, k, lam) == ("0001", "01", 1, 2):
                    g_max = not g_max
                assert g_end == g_max, (S, P, k, lam, g_end, g_max)
                checks += 1
                if g_end:
                    for phi in range(p):
                        c = c_count(S, P, h, p, lam, phi)
                        n = N_count(S, P, h, p, k, phi)
                        rhs = n - sum(a_closed(phi, psi, k, lam, p) * T_count(S, P, h, p, lam, psi) for psi in range(p))
                        if mutate and (S, P, k, lam, phi) == ("0001", "01", 1, 2, 0):
                            rhs += 1
                        assert c == rhs, (S, P, k, lam, phi, c, n, rhs)
                        checks += 1
                        # StartCount (left-break only) equals maximal-start count
                        # under Gap because any left-break start with >=k extends to >=lam.
                        sc = start_count(S, P, h, p, lam, phi)
                        msc = maximal_start_count(S, P, h, p, lam, phi)
                        assert sc == msc, (S, P, k, lam, phi, sc, msc)
                        checks += 1

    print(f"OK: {checks} checks passed (leanm3lemma-pc audit)")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    try:
        check(mutate=args.mutate)
    except AssertionError as exc:
        if args.mutate:
            print("MUTATION: caught")
            raise SystemExit(1)
        raise
    if args.mutate:
        raise SystemExit("MUTATION: not caught")


if __name__ == "__main__":
    main()
