#!/usr/bin/env python3
"""Exact independent audit verifier for docs/research/x10-pe16-506.md.

Standard library only; integers and fractions.Fraction only in every decision
and printed value. No randomness, no floating point.

It re-derives the channel arithmetic and the break-rate mean under the read
model, checks the acceptance/rejection arithmetic and the concentration budget
(including the union-bound factors the note's [B] omits), searches exhaustively
at small L for a counterexample to the deterministic one-defect step, exhibits
the anagram case the note's norm line misses, checks Lemma 0.1 on instances,
and checks the L = 4000 instance S_0 by its own code (primitivity, structure,
Phi_16 by the BEST count, non-membership in A_dag/H_R1/H_ACAG^bal, the D_16
collision, and the letter-count defect of the note's step 3).

Finite evidence only; it does not prove the general statements.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial
import sys

F = Fraction


# --------------------------------------------------------------------------
# small helpers
# --------------------------------------------------------------------------

def primitive(w: str) -> bool:
    L = len(w)
    for d in range(1, L):
        if L % d == 0 and all(w[i] == w[(i + d) % L] for i in range(L)):
            return False
    return True


def proper_divisors(n: int) -> list[int]:
    return [d for d in range(1, n) if n % d == 0]


def Dp(w: str, p: int) -> int:
    L = len(w)
    return sum(1 for i in range(L) if w[i] != w[(i + p) % L])


def cyclic_counts(w: str, k: int) -> Counter:
    L = len(w)
    ww = w + w[:k - 1]
    return Counter(ww[i:i + k] for i in range(L))


def canon(w: str) -> str:
    return min(w[i:] + w[:i] for i in range(len(w)))


def build_Sa(L: int, a: int, period: int = 20) -> str:
    """V = A^(period-1) C repeated, plus one extra C at position a."""
    w = ['A'] * L
    for j in range(L // period):
        w[period - 1 + period * j] = 'C'
    w[a] = 'C'
    return ''.join(w)


def exp_lower(x: int, terms: int = 40) -> F:
    """Rational lower bound of e^x (all terms positive)."""
    s = F(0)
    fact = 1
    for n in range(terms):
        if n:
            fact *= n
        s += F(x ** n, fact)
    return s


def bareiss_det(M: list[list[int]]) -> int:
    M = [row[:] for row in M]
    n = len(M)
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    M[k], M[i] = M[i], M[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def phi_k(w: str, k: int) -> int:
    """BEST count Phi_k(S) = T_w prod_v (outdeg(v)-1)! / prod_e mult(e)!.

    Exact integer; the order-k de Bruijn multigraph of w has at most a few
    dozen vertices for the periodic instances used here.
    """
    D = cyclic_counts(w, k)
    verts = sorted({c[:k - 1] for c in D} | {c[1:] for c in D})
    idx = {v: i for i, v in enumerate(verts)}
    m = len(verts)
    A = [[0] * m for _ in range(m)]
    for c, cnt in D.items():
        A[idx[c[:k - 1]]][idx[c[1:]]] += cnt
    outdeg = [sum(row) for row in A]
    root = 0
    keep = [i for i in range(m) if i != root]
    Lap = [[(outdeg[i] if i == j else 0) - A[i][j] for j in keep] for i in keep]
    t = bareiss_det(Lap)
    num = t
    for d in outdeg:
        num *= factorial(d - 1)
    den = 1
    for cnt in D.values():
        den *= factorial(cnt)
    assert num % den == 0
    return num // den


# --------------------------------------------------------------------------
# [A] channel arithmetic and exact break-rate means
# --------------------------------------------------------------------------

def check_channel() -> list[str]:
    out = []
    letters = 'ACGT'
    # per-pair break probabilities, enumerated over the noisy pair
    def pair_probs(s: str, t: str) -> tuple[F, F]:
        same = F(0)
        diff = F(0)
        for y1 in letters:
            for y2 in letters:
                pr = (F(19, 20) if y1 == s else F(1, 60)) * (
                    F(19, 20) if y2 == t else F(1, 60))
                if y1 == y2:
                    same += pr
                else:
                    diff += pr
        return same, diff

    p_same, p_break_same = pair_probs('A', 'A')
    q_same, q_break_diff = pair_probs('A', 'C')
    assert p_same == F(271, 300) and p_break_same == F(29, 300)
    assert q_same == F(29, 900) and q_break_diff == F(871, 900)
    gap = q_break_diff - p_break_same
    assert gap == F(196, 225)
    out.append("[A] per-pair break probs re-enumerated: same 29/300, diff 871/900; gap 196/225")

    # exact mean under the full read law q_S(y) = (1/L) sum_r prod_i K(S_{i+r},y_i)
    def mean_br_direct(S: str, p: int) -> F:
        L = len(S)
        letters = 'ACGT'
        total = F(0)
        for y in product(letters, repeat=L):
            q = F(0)
            for r in range(L):
                pr = F(1)
                for i in range(L):
                    pr *= F(19, 20) if S[(i + r) % L] == y[i] else F(1, 60)
                q += pr
            q /= L
            br = F(sum(1 for i in range(L) if y[i] != y[(i + p) % L]), L)
            total += q * br
        return total

    tested = 0
    for L in (2, 3):
        for S in (''.join(t) for t in product('ACGT', repeat=L)):
            for p in proper_divisors(L):
                assert mean_br_direct(S, p) == F(29, 300) + gap * F(Dp(S, p), L)
                tested += 1
    for S in ('ACAC', 'AACC', 'ACGT', 'AAAA', 'ACCA'):
        for p in proper_divisors(4):
            assert mean_br_direct(S, p) == F(29, 300) + gap * F(Dp(S, p), 4)
            tested += 1
    out.append(f"[A] exact mean E[br_p] = 29/300 + (196/225) D_p/L by direct read-law enumeration ({tested} cases)")

    # one-defect truth: D_p = 2 => mu_1
    assert F(29, 300) + gap * F(2, 4000) == F(29, 300) + F(392, 225 * 4000)
    out.append("[A] one-defect D_p=2 gives mu_1 = 29/300 + 392/(225L) exactly")
    return out


# --------------------------------------------------------------------------
# [B] acceptance forces D_p = 2; rejection when D_p != 2
# --------------------------------------------------------------------------

def check_acceptance() -> list[str]:
    out = []
    gap = F(196, 225)
    tol = F(1, 2)
    eps = F(1, 4)
    bound = (tol + eps) / gap
    assert bound == F(675, 784) and bound < 1
    out.append("[B] acceptance + 1/(4L) concentration => |D_p-2| <= 675/784 < 1")
    assert gap - eps == F(559, 900) > tol
    out.append("[B] D_p != 2: gap - 1/4 = 559/900 > 1/2, so step 2 rejects w.h.p.")
    return out


# --------------------------------------------------------------------------
# [C] concentration budget, with the union-bound factors
# --------------------------------------------------------------------------

def check_concentration() -> list[str]:
    out = []
    # n = 3150 L (u+2) at the internal exponent u' = u+2 (L cancels)
    for u in range(3, 60):
        n = 3150 * (u + 2)
        # break rate: 2 exp(-n/32) <= 2^-(u+2) iff n/32 >= (u+3) ln 2
        assert F(n, 32) >= F(7 * (u + 3), 10)          # ln 2 <= 7/10
        # letter counts: 8 exp(-3n/8) <= 2^-(u+2) iff 3n/8 >= (u+5) ln 2
        assert F(3 * n, 8) >= F(7 * (u + 5), 10)
        # the note's recorded [B] only checks the (u+3) inequality for this one
        assert F(3 * n, 8) >= F(7 * (u + 3), 10)
    out.append("[C] u=3..59: n/32 >= (u+3)ln2 and 3n/8 >= (u+5)ln2 at n=3150(u+2) (ln2<=7/10)")
    out.append("[C] note [B] checks only the (u+3) form for the letter counts; the factor 8 needs (u+5)")
    # the note's displayed 98(u+2), 1181(u+2)
    assert F(3150, 32) >= 98 and F(3 * 3150, 8) >= 1181
    out.append("[C] n/32 >= 98(u+2) and 3n/8 >= 1181(u+2) exactly")
    return out


# --------------------------------------------------------------------------
# [D] exhaustive small-L search: D_p=2 + counts of a one-defect g => one-defect
# --------------------------------------------------------------------------

def majority_cycles(w: str, p: int) -> str:
    return ''.join(Counter(w[c::p]).most_common(1)[0][0] for c in range(p))


def defect_count(w: str, p: int) -> int:
    V = majority_cycles(w, p)
    return sum(1 for i in range(len(w)) if w[i] != V[i % p])


def check_deterministic_search() -> list[str]:
    out = []
    for alphabet, Ls in (('AC', range(6, 17)), ('ACG', range(6, 10))):
        tested = 0
        for L in Ls:
            words = [''.join(t) for t in product(alphabet, repeat=L)]
            prim = [w for w in words if primitive(w)]
            for p in proper_divisors(L):
                if 2 * p > L:
                    continue
                gcounts = set()
                for w in words:
                    if defect_count(w, p) == 1:
                        V = majority_cycles(w, p)
                        if primitive(V):
                            gcounts.add(tuple(Counter(w)[b] for b in alphabet))
                for S in prim:
                    if Dp(S, p) != 2:
                        continue
                    if tuple(Counter(S)[b] for b in alphabet) in gcounts:
                        assert defect_count(S, p) == 1, (alphabet, L, p, S)
                        tested += 1
        out.append(f"[D] exhaustive {alphabet!r} L={Ls.start}..{Ls.stop - 1}: no counterexample ({tested} matching cases)")
    return out


# --------------------------------------------------------------------------
# [E] the anagram case in the note's norm argument
# --------------------------------------------------------------------------

def check_anagram_case() -> list[str]:
    V, C, D = 'AC', 'CA', 'CG'
    M = 3
    S = C * (M - 1) + D
    g = list(V * M)
    g[0] = 'G'
    g = ''.join(g)
    assert V != C and Counter(V) == Counter(C)
    assert Counter(S) == Counter(g) and Dp(S, 2) == 2
    assert defect_count(S, 2) == 1
    # the note's line "||M(counts(V)-counts(C))|| >= 2M" evaluates to 0 here
    diff = sum(abs(Counter(V)[b] - Counter(C)[b]) for b in 'ACGT')
    assert diff == 0
    return ["[E] anagram V=AC, C=CA (V!=C, equal counts): the 2M norm bound is 0, but s=1 still gives one defect"]


# --------------------------------------------------------------------------
# [F] Lemma 0.1 on instances: k = 9..15 always has a repeated window
# --------------------------------------------------------------------------

def repeated_k(w: str, k: int) -> bool:
    L = len(w)
    ww = w + w[:k - 1]
    return len({ww[i:i + k] for i in range(L)}) < L


def check_lemma01() -> list[str]:
    out = []
    tested = 0
    for L in range(31, 81):
        for p in proper_divisors(L):
            if 2 * p > L:
                continue
            vs = []
            for x in range(1 << min(p, 8)):
                V = ''.join('AC'[(x >> j) & 1] for j in range(p))
                if primitive(V):
                    vs.append(V)
            for V in vs[:3]:
                base = (V * (L // p))[:L]
                ws = set()
                for d in range(L):
                    for a in 'AC':
                        if a != base[d]:
                            w = list(base)
                            w[d] = a
                            ws.add(''.join(w))
                for w in list(ws)[:5]:
                    if not primitive(w):
                        continue
                    assert all(repeated_k(w, k) for k in range(9, 16)), (L, p, V, w)
                    tested += 1
    out.append(f"[F] Lemma 0.1 instance check on {tested} one-defect words (L=31..80): every k=9..15 repeats")
    S0 = build_Sa(4000, 0)
    assert all(repeated_k(S0, k) for k in range(9, 16))
    out.append("[F] S_0: every k=9..15 has a repeated window, so k* >= 16")
    return out


# --------------------------------------------------------------------------
# [G] the L = 4000 instance S_0 by our own code
# --------------------------------------------------------------------------

def check_instance() -> list[str]:
    out = []
    L = 4000
    S0 = build_Sa(L, 0)
    S18 = build_Sa(L, 18)
    assert len(S0) == L
    assert primitive(S0) and primitive(S18)
    out.append("[G] S_0, S_18 primitive => singleton own-length fibre (I-SPEC)")

    # one defect from the 20-periodic V = A^19 C
    V = 'A' * 19 + 'C'
    assert primitive(V)
    Y = {19 + 20 * j for j in range(L // 20)}
    assert {i for i, c in enumerate(S0) if c == 'C'} == Y | {0}
    assert Dp(S0, 20) == 2 == Dp(S18, 20)
    assert 2 * 20 <= L and 20 < L
    out.append("[G] S_0 = (A^19 C)^200 with a C defect at 0; V=A^19 C minimal period 20, 2p <= L, D_20 = 2")

    # p = 20 <= H_max = sqrt(L/ln L): 20^2 ln L <= L; ln 4000 < 9 since e^9 > 4000
    assert exp_lower(9, 40) > 4000
    assert 20 * 20 * 9 <= L
    out.append("[G] 20^2 ln 4000 < 400*9 = 3600 <= 4000, so p=20 <= H_max")

    # D_16 collision and distinct classes (instance of the imported Theorem A)
    d16_0, d16_18 = cyclic_counts(S0, 16), cyclic_counts(S18, 16)
    assert d16_0 == d16_18
    assert canon(S0) != canon(S18)
    out.append("[G] D_16(S_0) = D_16(S_18) literally; classes differ")

    # Phi_16 by the BEST count (own code, exact)
    phi0 = phi_k(S0, 16)
    phi18 = phi_k(S18, 16)
    assert phi0 != 1 and phi18 != 1 and phi0 == phi18
    out.append(f"[G] Phi_16(S_0) = Phi_16(S_18) != 1 (exact BEST count, {len(str(phi0))} digits), so not E_16")

    # not H_R1: non-loop out-multiplicity of A^8 C is 200 > 1
    mult = cyclic_counts(S0, 9)['A' * 8 + 'C']
    assert mult == 200 > 1
    out.append("[G] R1mult fails at A^8 C (multiplicity 200), so not H_R1 and not H_V")

    # not H_ACAG^bal: no G at all, but its G block must be >= ceil(L/8)
    assert Counter(S0)['G'] == 0
    out.append("[G] no G letter, so not H_ACAG^bal (G block would be >= 500)")

    # not A_dag: every unique 9-mer has false-match weight > 1/20
    # (the class sums 60^-d over the L windows with multiplicity, anchor note §2)
    c9 = cyclic_counts(S0, 9)
    uniques = [m for m, c in c9.items() if c == 1]
    assert uniques
    min_mult = None
    min_dist = None
    for a in uniques:
        w_mult = sum(F(c, 60 ** sum(x != y for x, y in zip(a, m)))
                     for m, c in c9.items() if m != a)
        w_dist = sum(F(1, 60 ** sum(x != y for x, y in zip(a, m)))
                     for m in c9 if m != a)
        assert w_mult > F(1, 20), (a, w_mult)
        min_mult = w_mult if min_mult is None else min(min_mult, w_mult)
        min_dist = w_dist if min_dist is None else min(min_dist, w_dist)
    out.append(f"[G] {len(uniques)} unique 9-mers; min W = {min_mult} > 1/20 (multiplicity reading) => not A_dag")
    out.append(f"[G] reading note: the distinct-window sum would be {min_dist} <= 1/20, so the named multiplicity reading matters")

    # exact letter counts
    counts0 = Counter(S0)
    assert counts0['A'] == 3799 and counts0['C'] == 201
    out.append("[G] letter counts A=3799, C=201, G=T=0")

    # step 3 as written (centre m_b(g), g = S_0) rejects the correct candidate
    for b in 'ACGT':
        expected = F(14, 15) * counts0[b] + F(L, 60)
        assert abs(expected - counts0[b]) > F(1, 4)
    out.append("[G] step 3 as written rejects g=S_0: |E[C_b/n]-m_b| = 933/5, 799/15, 200/3, 200/3 > 1/4")
    # repaired centre: accepts
    for b in 'ACGT':
        expected = F(14, 15) * counts0[b] + F(L, 60)
        assert abs(expected - (F(14, 15) * counts0[b] + F(L, 60))) <= F(1, 4)
    out.append("[G] with the channel-image centre mhat_b(g) = (14/15)m_b + L/60, g=S_0 passes exactly")
    return out


# --------------------------------------------------------------------------
# [H] L = 400 witness and the wrap/N* arithmetic
# --------------------------------------------------------------------------

def check_wrap_and_witness() -> list[str]:
    out = []
    # wrap: 3 * 2^-(u+2) <= 2^-u
    assert 3 * F(1, 4) == F(3, 4) <= 1
    out.append("[H] 3*2^-(u+2) = (3/4)2^-u <= 2^-u")
    # N*: N_q(u+2) = 3150 L(u+2+ln L) <= 15750 L(u+ln L) for u >= 3
    for u in range(3, 60):
        assert 3150 * (u + 2) <= 15750 * u
        assert 3150 * 10 ** 8 == 315 * 10 ** 9
        assert 5 * 315 * 10 ** 9 == 1575 * 10 ** 9
    out.append("[H] 3150(u+2) <= 15750u (u>=3); c_q = 3.15e11, C_0 = 5c_q = 1.575e12")
    # L = 400 witness: one-defect 2-periodic, primitive; NP1-home is defined only for L >= 2000
    L = 400
    base = 'AC' * (L // 2)
    w = list(base)
    w[0] = 'C'
    W = ''.join(w)
    assert primitive(W) and Dp(W, 2) == 2 and 2 * 2 <= L
    out.append("[H] L=400 witness: primitive one-defect 2-periodic (a structural witness only; NP1-home needs L>=2000)")
    return out


# --------------------------------------------------------------------------

def main() -> int:
    try:
        lines = []
        lines += check_channel()
        lines += check_acceptance()
        lines += check_concentration()
        lines += check_deterministic_search()
        lines += check_anagram_case()
        lines += check_lemma01()
        lines += check_instance()
        lines += check_wrap_and_witness()
    except AssertionError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    for line in lines:
        print(line)
    print(f"all checks passed ({len(lines)} recorded checks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
