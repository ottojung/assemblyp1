#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-phizero-506.md (O3 phizero).

No code reuse from the target verifier. Standard library only, exact integers
and Fractions, no randomness, no floating point in any decision. Every
concrete claim is checked against pinned values; a failure raises AuditError.

Checks:
  A  refutation witnesses (exact M, Phi, span/primitive/start-run properties)
  B  pinned q=12 census / max-lag / no-primitive-start-run / start-run counts
  C  identities at pinned pairs: 2*sum M = cut_k, Phi(0)=cut_k, sum Phi=0,
     and start-run words have all-zero M and Phi=0
  D  per-entry M_j equals the Theorem MID-ID right-hand side (2224 cases)
  E  span membership cross-check by direct periodic decomposition
"""
from __future__ import annotations

import itertools
import math
import resource
import sys
import time
from fractions import Fraction

CHECKS = 0

# Pins copied from the note (audited against).
PIN_PAIRS = ((2, 30), (2, 32), (10, 28), (10, 30))
PIN_CENSUS = ((100, 24), (100, 24), (100, 24), (100, 24))  # (span, primitive)
PIN_MAXLAG = (2, 4, 4, 2)
PIN_STARTRUN = (64, 16, 16, 64)
PIN_I_CASES = 2224
PIN_REFUTATIONS = (
    # (q,rho,k, word, expected_M, expected_Phi, primitive?)
    (7, 6, 13, "0000010", (0, 0, 0, 0, 0, 0, 1), (2, -1, 0, 0, 0, 0, -1), True),
    (8, 1, 13, "00010001", (0, 0, 0, 1, -2, 1, 0, 2), (4, -2, 0, -2, 4, -2, 0, -2), False),
)


class AuditError(Exception):
    pass


def ok(cond: bool, msg: str) -> None:
    global CHECKS
    if not cond:
        raise AuditError(msg)
    CHECKS += 1


# ----------------------------- basic sequence utilities

def modq(p: tuple[int, ...], i: int) -> int:
    q = len(p)
    return p[i % q]


def min_period(p: tuple[int, ...]) -> int:
    q = len(p)
    for d in range(1, q + 1):
        if q % d == 0 and all(p[i] == p[i % d] for i in range(q)):
            return d
    return q


def cut_k(p: tuple[int, ...], k: int) -> int:
    q = len(p)
    return sum((p[c] - modq(p, c + k)) ** 2 for c in range(q))


def f_seq(p: tuple[int, ...], k: int) -> list[int]:
    q = len(p)
    return [modq(p, c + k) - p[c] for c in range(q)]


def h_seq(p: tuple[int, ...], rho: int, k: int) -> list[int]:
    q = len(p)
    return [modq(p, c + k - rho) - p[c] for c in range(q)]


def delta_seq(p: tuple[int, ...], rho: int) -> list[int]:
    q = len(p)
    return [modq(p, c + rho) - p[c] for c in range(q)]


def phi_of_f(f: list[int]) -> list[int]:
    q = len(f)
    return [sum(f[c] * f[(c + t) % q] for c in range(q)) for t in range(q)]


# ----------------------------- direct pair-count / defect

def n11_direct(word: list[int], shift: int) -> int:
    """n_11(X, shift) on the circle by direct counting."""
    n = len(word)
    s = shift % n
    return sum(1 for i in range(n) if word[i] == 1 and word[(i + s) % n] == 1)


def limit_g(q: int, rho: int, k: int) -> int:
    G = rho % q
    while G < 2 * k + 2 * q:
        G += q
    return G


def defect_E(q: int, rho: int, k: int, p: tuple[int, ...]) -> list[int]:
    """Definitional E_s on the 2m circle at the d=q limit instance."""
    G = limit_g(q, rho, k)
    m = G + q
    w = [p[i % q] for i in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]  # rot_k(P)
    S = w + v + z
    T = w + w
    n = 2 * m
    ok(len(S) == n and len(T) == n, "defect length")
    D = [n11_direct(S, s) - n11_direct(T, s) for s in range(n)]
    E = [D[(s + q) % n] - D[s] for s in range(n)]
    return E


def middle_block(q: int, rho: int, k: int, p: tuple[int, ...]) -> list[int]:
    E = defect_E(q, rho, k, p)
    return [E[k - q + j] for j in range(q)]


# ----------------------------- MID-ID RHS (independent transcription)

def midid_rhs(q: int, rho: int, k: int, p: tuple[int, ...], j: int) -> int:
    r = q - j
    s = k - r
    f = f_seq(p, k)
    h = h_seq(p, rho, k)
    dl = delta_seq(p, rho)
    Phi_s = sum(f[c] * f[(c + s) % q] for c in range(q))
    C_s = sum(dl[c] * f[(c + s) % q] for c in range(q))
    term1 = sum(dl[u] * h[(rho - r + u) % q] for u in range(r))
    term2 = sum(dl[jj] * f[(rho + r + jj - k) % q] for jj in range(q - r))
    term3 = sum(dl[jj] * h[(rho + r + jj - k) % q] for jj in range(q - r, q))
    return -Phi_s + C_s + term1 - term2 - term3


# ----------------------------- span membership

def span_kernel_basis(q: int, g1: int, g2: int) -> list[list[int]]:
    """Integer basis of (V_{g1}+V_{g2})^perp by rational row reduction."""
    rows: list[list[Fraction]] = []
    for g in (g1, g2):
        for i in range(g):
            rows.append([Fraction(1 if (j % g) == i else 0, 1) for j in range(q)])
    piv_cols: list[int] = []
    r0 = 0
    for col in range(q):
        piv = None
        for r in range(r0, len(rows)):
            if rows[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        rows[r0], rows[piv] = rows[piv], rows[r0]
        lead = rows[r0][col]
        rows[r0] = [x / lead for x in rows[r0]]
        for r in range(len(rows)):
            if r != r0 and rows[r][col] != 0:
                factor = rows[r][col]
                rows[r] = [rows[r][c] - factor * rows[r0][c] for c in range(q)]
        piv_cols.append(col)
        r0 += 1
    basis: list[list[int]] = []
    for free in range(q):
        if free in piv_cols:
            continue
        vec = [Fraction(0, 1)] * q
        vec[free] = Fraction(1, 1)
        for i, pc in enumerate(piv_cols):
            vec[pc] = -rows[i][free]
        den = 1
        for x in vec:
            den = den * x.denominator // math.gcd(den, x.denominator)
        basis.append([int(x * den) for x in vec])
    return basis


def in_span_kernel(basis: list[list[int]], p: tuple[int, ...]) -> bool:
    return all(sum(v[c] * p[c] for c in range(len(p))) == 0 for v in basis)


def in_span_decompose(q: int, g1: int, g2: int, p: tuple[int, ...]) -> bool:
    """Independent test: p = a+b with a g1-periodic, b g2-periodic (rationals)."""
    nvars = g1 + g2
    mat: list[list[Fraction]] = []
    for i in range(q):
        row = [Fraction(0, 1)] * (nvars + 1)
        row[i % g1] = Fraction(1, 1)
        row[g1 + (i % g2)] = Fraction(1, 1)
        row[nvars] = Fraction(p[i], 1)
        mat.append(row)
    r0 = 0
    for col in range(nvars):
        piv = None
        for r in range(r0, len(mat)):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[r0], mat[piv] = mat[piv], mat[r0]
        lead = mat[r0][col]
        mat[r0] = [x / lead for x in mat[r0]]
        for r in range(len(mat)):
            if r != r0 and mat[r][col] != 0:
                factor = mat[r][col]
                mat[r] = [mat[r][c] - factor * mat[r0][c] for c in range(nvars + 1)]
        r0 += 1
    for r in range(r0, len(mat)):
        if all(mat[r][c] == 0 for c in range(nvars)) and mat[r][nvars] != 0:
            return False
    return True


def enumerate_span_words(q: int, g1: int, g2: int) -> list[tuple[int, ...]]:
    basis = span_kernel_basis(q, g1, g2)
    out = []
    for p in itertools.product((0, 1), repeat=q):
        if in_span_kernel(basis, p):
            out.append(p)
    return out


# ----------------------------- checks

def check_A() -> None:
    # Refutation witnesses
    for (q, rho, k, word, exp_M, exp_Phi, prim) in PIN_REFUTATIONS:
        g1 = math.gcd(q, k)
        g2 = math.gcd(q, k - rho)
        p = tuple(int(c) for c in word)
        ok(len(p) == q, "witness length")
        # span membership both ways
        basis = span_kernel_basis(q, g1, g2)
        ok(in_span_kernel(basis, p), "witness not in span (kernel)")
        ok(in_span_decompose(q, g1, g2, p), "witness not in span (decompose)")
        # primitivity
        is_prim = (min_period(p) == q)
        ok(is_prim == prim, "witness primitivity mismatch")
        # middle block
        M = middle_block(q, rho, k, p)
        ok(tuple(M) == exp_M, f"witness M mismatch: got {M}")
        # start zero run
        L = g2 - 1
        ok(L >= 1, "start run length")
        ok(all(M[j] == 0 for j in range(L)), "witness missing start zero run")
        ok(M[L] != 0, "witness should be nonzero at g2-1")
        # Phi
        f = f_seq(p, k)
        Ph = phi_of_f(f)
        ok(tuple(Ph) == exp_Phi, f"witness Phi mismatch: got {Ph}")
        ok(Ph[0] == cut_k(p, k), "Phi(0) != cut_k at witness")
        ok(sum(Ph) == 0, "sum Phi != 0 at witness")
        ok(any(v != 0 for v in Ph), "Phi unexpectedly zero at witness")
        ok(Ph[0] != 0, "Phi(0) unexpectedly zero at witness")
    # the note's second witness also has M_{g2}.. end as stated
    q, rho, k, word, exp_M, exp_Phi, prim = PIN_REFUTATIONS[1]
    p = tuple(int(c) for c in word)
    M = middle_block(q, rho, k, p)
    ok(tuple(M) == (0, 0, 0, 1, -2, 1, 0, 2), "second witness exact M")
    ok(cut_k(p, k) == 4, "second witness cut_k")


def check_BC() -> None:
    for idx, (rho, k) in enumerate(PIN_PAIRS):
        q = 12
        g1 = math.gcd(q, k)
        g2 = math.gcd(q, k - rho)
        sw = enumerate_span_words(q, g1, g2)
        prim = [p for p in sw if min_period(p) == q]
        # B: census
        ok((len(sw), len(prim)) == PIN_CENSUS[idx], f"census mismatch at {rho,k}")
        # B: max lag over primitive span words, and no primitive start-run word
        worst = None
        for p in prim:
            M = middle_block(q, rho, k, p)
            # find first nonzero
            j0 = None
            for j, v in enumerate(M):
                if v != 0:
                    j0 = j
                    break
            ok(j0 is not None, "primitive span word has all-zero middle block")
            ok(j0 <= g2 - 2, "primitive first-nonzero beyond g2-2")
            ok(not all(M[j] == 0 for j in range(g2 - 1)), "primitive has start zero run")
            worst = j0 if worst is None else max(worst, j0)
        ok(worst == PIN_MAXLAG[idx], f"maxlag mismatch at {rho,k}: {worst}")
        # C: identities and start-run count
        start_run_count = 0
        for p in sw:
            # span decomposition cross-check
            ok(in_span_decompose(q, g1, g2, p), "span word fails decomposition")
            M = middle_block(q, rho, k, p)
            ok(2 * sum(M) == cut_k(p, k), "2*sum(M) != cut_k")
            f = f_seq(p, k)
            Ph = phi_of_f(f)
            ok(Ph[0] == cut_k(p, k), "Phi(0) != cut_k")
            ok(sum(Ph) == 0, "sum Phi != 0")
            if g2 - 1 >= 1 and all(M[j] == 0 for j in range(g2 - 1)):
                start_run_count += 1
                ok(all(v == 0 for v in M), "start-run word has nonzero M")
                ok(all(v == 0 for v in Ph), "start-run word has nonzero Phi")
        ok(start_run_count == PIN_STARTRUN[idx], f"startrun count mismatch at {rho,k}: {start_run_count}")


def check_D() -> None:
    total = 0
    instances = ((7, 6, 13), (8, 1, 13), (12, 2, 30))
    for (q, rho, k) in instances:
        g1 = math.gcd(q, k)
        g2 = math.gcd(q, k - rho)
        sw = enumerate_span_words(q, g1, g2)
        for p in sw:
            ok(in_span_decompose(q, g1, g2, p), "span decomposition failed in D")
            M = middle_block(q, rho, k, p)
            for j in range(q):
                rhs = midid_rhs(q, rho, k, p, j)
                ok(M[j] == rhs, f"MID-ID mismatch at {(q,rho,k,p,j)}: {M[j]} != {rhs}")
                total += 1
    ok(total == PIN_I_CASES, f"I cases mismatch: {total}")


def main(argv: list[str]) -> int:
    start = time.time()
    check_A()
    check_BC()
    check_D()
    peak_mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0
    print(f"OK {CHECKS} checks in {time.time() - start:.1f} s, peak {peak_mb:.1f} MB")
    # print a small breakdown for the audit record
    print("  witnesses: 2 (1 primitive, 1 non-primitive span)")
    print(f"  pinned pairs: {PIN_PAIRS}")
    print(f"  MID-ID cases: {PIN_I_CASES}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main(sys.argv[1:]))
    except AuditError as e:
        print(f"FAILED: {e}")
        raise SystemExit(1)
