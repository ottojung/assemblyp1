#!/usr/bin/env python3
"""Independent exact verifier for the re-audit of x10-pe16-506.md (#506 M2).

Written for docs/research/x10-pe16-reaudit-506.md.  It shares no code with
the branch verifier (verify_506_x10_pe16.py) or with the first audit
(verify_506_x10_pe16_audit.py).

Exact parts use only fractions.Fraction and the standard library; there is
no floating point in any decision or printed exact value.  Two sections are
explicitly labelled Monte Carlo evidence: a seeded pseudo-random simulation
of the corrected letter-count centre and of the break-rate mean on small L.
The simulation is deterministic (fixed seed) but is evidence only.

Checks:
  [A] channel break/same probabilities from K, gap 196/225;
  [B] both population means re-derived from the literal read law
      q_S(y) = (1/L) sum_r prod_i K(S_{i+r}, y_i) by exact enumeration;
  [C] acceptance arithmetic (D_p forced to 2, rejection of D_p != 2);
  [D] Bernstein exponent for the letter-count test: exact recomputation
      gives 3n/(32L), not the 3n/(8L) printed in the note; budgets;
  [E] the equal-count ("anagram") case of the deterministic step;
  [F] exhaustive small-L search for a non-one-defect truth passing the
      deterministic step (binary L=6..16, ternary L=6..9);
  [G] Lemma 0.1 instance checks and S_0 structure;
  [H] thresholds C_0, L >= 2000, H_max <= L/2;
  [I] Monte Carlo sanity check of the corrected centre (evidence only).
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction as F
from itertools import product
import random
import sys

ALPHA = "ACGT"


# --------------------------------------------------------------------------
# basic word utilities
# --------------------------------------------------------------------------
def K(a: str, b: str) -> F:
    return F(19, 20) if a == b else F(1, 60)


def min_period(w: str) -> int:
    L = len(w)
    for d in range(1, L + 1):
        if L % d == 0 and all(w[i] == w[i % d] for i in range(L)):
            return d
    return L


def primitive(w: str) -> bool:
    return min_period(w) == len(w)


def Dp(w: str, p: int) -> int:
    L = len(w)
    return sum(1 for i in range(L) if w[i] != w[(i + p) % L])


def counts(w: str) -> tuple[int, ...]:
    c = Counter(w)
    return tuple(c[a] for a in ALPHA)


def majority_cycles(w: str, p: int) -> str:
    return "".join(Counter(w[r::p]).most_common(1)[0][0] for r in range(p))


def minority_count(w: str, p: int) -> int:
    """Number of positions differing from their residue class's majority.

    For a two-element class (M = 2) the minority is 1 either way.
    """
    L = len(w)
    tot = 0
    for r in range(p):
        c = Counter(w[r::p])
        M = len(w[r::p])
        if len(c) == 1:
            continue
        if M == 2 and len(c) == 2:
            tot += 1
        else:
            tot += M - max(c.values())
    return tot


def is_one_defect(w: str, p: int) -> bool:
    return minority_count(w, p) == 1


# --------------------------------------------------------------------------
# [A] channel constants
# --------------------------------------------------------------------------
def channel_checks() -> list[str]:
    out = []
    p_same = F(19, 20) ** 2 + 3 * F(1, 60) ** 2
    p_break_same = 1 - p_same
    p_same_diff = 2 * F(19, 20) * F(1, 60) + 2 * F(1, 60) ** 2
    p_break_diff = 1 - p_same_diff
    assert p_same == F(271, 300) and p_break_same == F(29, 300)
    assert p_same_diff == F(29, 900) and p_break_diff == F(871, 900)
    gap = p_break_diff - p_break_same
    assert gap == F(196, 225)
    out.append("[A] from K: Pr[break|same]=29/300, Pr[break|diff]=871/900, gap=196/225")
    return out


# --------------------------------------------------------------------------
# [B] literal read law: q_S(y) = (1/L) sum_r prod_i K(S_{i+r}, y_i)
# --------------------------------------------------------------------------
def read_law(S: str) -> dict[tuple[str, ...], F]:
    L = len(S)
    q: dict[tuple[str, ...], F] = {}
    for y in product(ALPHA, repeat=L):
        tot = F(0)
        for r in range(L):
            pr = F(1)
            for i in range(L):
                pr *= K(S[(i + r) % L], y[i])
            tot += pr
        q[y] = tot / L
    assert sum(q.values()) == 1
    return q


def literal_law_checks() -> list[str]:
    out = []
    cases = 0
    for L in (2, 3):
        for S in ("".join(t) for t in product(ALPHA, repeat=L)):
            q = read_law(S)
            for p in range(1, L):
                if L % p:
                    continue
                e_br = sum(q[y] * F(sum(1 for i in range(L) if y[i] != y[(i + p) % L]), L)
                           for y in q)
                assert e_br == F(29, 300) + F(196, 225) * F(Dp(S, p), L), (S, p, e_br)
                cases += 1
            for b in ALPHA:
                e_b = sum(q[y] * sum(1 for i in range(L) if y[i] == b) for y in q)
                assert e_b == F(14, 15) * Counter(S)[b] + F(L, 60), (S, b)
    # a deterministic sample at L = 4 (all 4^4 truths x 4^4 reads is ~1M
    # Fraction products; eight truths already exercise non-uniform counts)
    L = 4
    sample = ["ACGT", "AAAA", "AACC", "ACAC", "AGGT", "AAAC", "CCCC", "ACGT"]
    for S in sample:
        q = read_law(S)
        for p in (1, 2):
            e_br = sum(q[y] * F(sum(1 for i in range(L) if y[i] != y[(i + p) % L]), L)
                       for y in q)
            assert e_br == F(29, 300) + F(196, 225) * F(Dp(S, p), L), (S, p)
            cases += 1
        for b in ALPHA:
            e_b = sum(q[y] * sum(1 for i in range(L) if y[i] == b) for y in q)
            assert e_b == F(14, 15) * Counter(S)[b] + F(L, 60), (S, b)
    out.append(f"[B] E[br_p] and E[C_b] re-derived from the literal read law ({cases} break-rate cases)")
    # one-defect D_p = 2 and mu_1
    for L, p in ((10, 5), (12, 4), (2000, 20), (4000, 20)):
        V = "A" * (p - 1) + "C"
        w = list(V * (L // p))
        w[3] = "C" if w[3] != "C" else "A"
        S = "".join(w)
        assert Dp(S, p) == 2
        assert F(29, 300) + F(196, 225) * F(Dp(S, p), L) == F(29, 300) + F(392, 225 * L)
    out.append("[B] one-defect D_p=2 => mu_1 = 29/300 + 392/(225L) exactly")
    return out


# --------------------------------------------------------------------------
# [C] acceptance arithmetic
# --------------------------------------------------------------------------
def acceptance_checks() -> list[str]:
    out = []
    gap = F(196, 225)
    tol = F(1, 2)
    dev = F(1, 4)
    bound = (tol + dev) / gap
    assert bound == F(675, 784) and bound < 1
    assert gap - dev == F(559, 900) and gap - dev > tol
    out.append("[C] acceptance + 1/(4L) deviation => |D_p-2| <= 675/784 < 1 => D_p=2")
    out.append("[C] D_p != 2: |E-mu_1| >= 196/(225L), and 559/900 > 1/2 => step 2 rejects")
    return out


# --------------------------------------------------------------------------
# [D] Bernstein exponent and budgets
# --------------------------------------------------------------------------
def bernstein_checks() -> list[str]:
    out = []
    # exponent with t = n/4, Var <= nL/4, range L:
    #   t^2 / 2 / (Var + range*t/3)
    n, L = F(7), F(5)  # generic values; the expression is homogeneous
    t = n / 4
    expo = t * t / 2 / (n * L / 4 + L * t / 3)
    assert expo == 3 * n / (32 * L)
    assert expo != 3 * n / (8 * L)
    out.append("[D] Bernstein exponent = (n/4)^2/2/(nL/4+(n/4)L/3) = 3n/(32L), NOT 3n/(8L)")
    # sharper variance Var(X_b) <= 19L/400 (p(1-p) <= 19/400 since p in {19/20,1/60})
    assert max(q * (1 - q) for q in (F(19, 20), F(1, 60))) == F(19, 400)
    expo2 = t * t / 2 / (n * L * F(19, 400) + L * t / 3)
    assert expo2 == F(75) * n / (314 * L)
    out.append("[D] sharper Var bound 19L/400 gives 75n/(314L); the crude L/4 bound gives 3n/(32L)")
    # budgets at n = 3150 L (u+2), ln2 <= 7/10
    for u in range(3, 60):
        x = F(3150, 32) * (u + 2)
        assert x >= F(7, 10) * (u + 3)          # break-rate: factor 2
        y = F(3 * 3150, 32) * (u + 2)
        assert y >= F(7, 10) * (u + 5)          # letter counts: factor 8 = 2^3
    out.append("[D] n/(32L) >= (u+3)ln2 and 3n/(32L) >= (u+5)ln2 for u=3..59 (ln2<=7/10)")
    return out


# --------------------------------------------------------------------------
# [E] the equal-count (anagram) case
# --------------------------------------------------------------------------
def anagram_checks() -> list[str]:
    out = []
    # vector level: s(e_x - e_y) = e_x' - e_y' with distinct letters forces s = 1
    for x, y, x2, y2 in product(ALPHA, repeat=4):
        if x == y or x2 == y2:
            continue
        for s in range(1, 11):
            lhs = tuple(s * ((1 if a == x else 0) - (1 if a == y else 0)) for a in ALPHA)
            rhs = tuple((1 if a == x2 else 0) - (1 if a == y2 else 0) for a in ALPHA)
            if lhs == rhs:
                assert s == 1, (x, y, x2, y2, s)
    out.append("[E] vector level: s(e_a-e_b)=e_a'-e_b' with a!=b, a'!=b' forces s=1")
    # word level on binary/ternary alphabets: V, C anagrams with V != C,
    # D = C with one letter changed, S = C^(M-s) D^s, g = V^M with one defect;
    # if counts(S) == counts(g) then s in {1, M-1} and S is one-defect.
    tested = 0
    for alpha, maxp, maxM in (("AC", 4, 4), ("ACG", 3, 3)):
        for p in range(2, maxp + 1):
            words = ["".join(t) for t in product(alpha, repeat=p)]
            for V in words:
                if min_period(V) != p:
                    continue
                for C in words:
                    if C == V or counts(C) != counts(V):
                        continue
                    for c0 in range(p):
                        for a1 in alpha:
                            if a1 == V[c0]:
                                continue
                            g = list(V * maxM)
                            g[c0] = a1
                            g = "".join(g)
                            gc = counts(g)
                            for pos in range(p):
                                for b in alpha:
                                    if b == C[pos]:
                                        continue
                                    D = list(C)
                                    D[pos] = b
                                    D = "".join(D)
                                    for M in range(2, maxM + 1):
                                        for s in range(1, M):
                                            S = C * (M - s) + D * s
                                            if counts(S) != gc:
                                                continue
                                            assert s in (1, M - 1), (V, C, s, M)
                                            assert is_one_defect(S, p), (V, C, s, M)
                                            tested += 1
    out.append(f"[E] word level: every equal-count anagram match has s in {{1,M-1}} and S one-defect ({tested} cases)")
    return out


# --------------------------------------------------------------------------
# [F] exhaustive search for a non-one-defect truth passing the deterministic step
# --------------------------------------------------------------------------
def gcount_vectors(L: int, p: int, alpha: str) -> set[tuple[int, ...]]:
    gs = set()
    for t in product(alpha, repeat=L):
        w = "".join(t)
        if not is_one_defect(w, p):
            continue
        V = majority_cycles(w, p)
        if min_period(V) != p:
            continue
        gs.add(counts(w))
    return gs


def exhaustive_checks() -> list[str]:
    out = []
    for alpha, Ls, label in (("AC", range(6, 17), "binary"), ("ACG", range(6, 10), "ternary")):
        tested = 0
        for L in Ls:
            words = ["".join(t) for t in product(alpha, repeat=L)]
            for p in range(1, L):
                if L % p or 2 * p > L:
                    continue
                gs = gcount_vectors(L, p, alpha)
                if not gs:
                    continue
                for S in words:
                    if Dp(S, p) != 2 or counts(S) not in gs:
                        continue
                    assert is_one_defect(S, p), (L, p, S)
                    tested += 1
        assert tested > 0
        out.append(f"[F] exhaustive {label}: D_p=2 + counts of a one-defect g => S one-defect ({tested} cases)")
    return out


# --------------------------------------------------------------------------
# [G] Lemma 0.1 and the S_0 instance
# --------------------------------------------------------------------------
def lemma01_checks() -> list[str]:
    out = []
    tested = 0
    for L in (31, 32, 40, 60, 80):
        for p in range(1, L + 1):
            if L % p or 2 * p > L:
                continue
            V = "A" * (p - 1) + "C"
            for d in (0, L // 2):
                w = list(V * (L // p))
                w[d] = "G" if w[d] != "G" else "T"
                S = "".join(w)
                for k in range(9, 16):
                    if 2 * k >= L:
                        continue
                    I = {(d - j) % L for j in range(k)}  # starts whose k-window meets d
                    i = next(i for i in range(L) if i not in I and (i + p) % L not in I)
                    assert all(S[(i + j) % L] == S[(i + p + j) % L] for j in range(k))
                    tested += 1
    out.append(f"[G] Lemma 0.1: repeated k-window found for k=9..15 on {tested} (word,k) instances")
    # S_0 at L = 4000
    L = 4000
    w = ["A"] * L
    for j in range(L // 20):
        w[19 + 20 * j] = "C"
    w[0] = "C"
    S0 = "".join(w)
    assert primitive(S0) and Dp(S0, 20) == 2
    assert Counter(S0)["A"] == 3799 and Counter(S0)["C"] == 201
    for k in range(9, 16):
        I = {(0 - j) % L for j in range(k)}
        i = next(i for i in range(L) if i not in I and (i + 20) % L not in I)
        assert all(S0[(i + j) % L] == S0[(i + 20 + j) % L] for j in range(k))
    mhat = {b: F(14, 15) * Counter(S0)[b] + F(L, 60) for b in ALPHA}
    for b in ALPHA:
        assert abs(mhat[b] - Counter(S0)[b]) > F(1, 4) or b in "GT"
    # order-16 collision with S_18 (the reflected defect) and R1mult failure
    w18 = ["A"] * L
    for j in range(L // 20):
        w18[19 + 20 * j] = "C"
    w18[18] = "C"
    S18 = "".join(w18)

    def dmer(w: str, k: int) -> Counter:
        ww = w + w[:k - 1]
        return Counter(ww[i:i + k] for i in range(len(w)))

    assert dmer(S0, 16) == dmer(S18, 16)
    assert min(S0[i:] + S0[:i] for i in range(L)) != min(S18[i:] + S18[:i] for i in range(L))
    assert dmer(S0, 9)["A" * 8 + "C"] == 200
    assert "G" not in S0 and "T" not in S0
    out.append("[G] S_0=(A^19 C)^200 + C at 0: primitive, D_20=2, counts 3799/201, k*>=16")
    out.append("[G] D_16(S_0)=D_16(S_18), distinct classes, R1mult fails (A^8C x200), no G")
    out.append("[G] mhat_b(S_0)=(14/15)m_b+L/60; the old centre m_b rejects S_0 (|mhat-m|>1/4 for A,C)")
    return out


# --------------------------------------------------------------------------
# [H] thresholds
# --------------------------------------------------------------------------
def exp_upper(x: int, N: int) -> F:
    """Rational upper bound for e^x: partial sum + geometric tail bound."""
    s = F(0)
    fact = 1
    for n in range(N + 1):
        if n:
            fact *= n
        s += F(x ** n, fact)
    # tail <= x^(N+1)/(N+1)! * 1/(1 - x/(N+2)) for N+2 > x
    assert N + 2 > x
    factN = fact * (N + 1)
    tail = F(x ** (N + 1), factN) / (1 - F(x, N + 2))
    return s + tail


def threshold_checks() -> list[str]:
    out = []
    C0 = 1575 * 10 ** 9
    assert C0 == 5 * 3150 * 10 ** 8
    assert C0 == 5 * 315 * 10 ** 9
    for u in range(3, 60):
        assert F(3150) * (u + 2) <= F(C0, 10 ** 8) * u
        assert 2 <= 4 * u
    out.append("[H] C_0 = 5*3.15e11 = 1.575e12; 3150(u+2) <= C_0*1e-8*u for u=3..59")
    for u in range(3, 60):
        assert 3 * F(1, 2 ** (u + 2)) <= F(1, 2 ** u)
    out.append("[H] 3*2^-(u+2) = (3/4)2^-u <= 2^-u")
    assert exp_upper(7, 40) < 2000  # e^7 < 2000, hence ln L > 7 for L >= 2000
    out.append("[H] e^7 < 2000 => ln L > 7 (L>=2000) => L ln L >= 14000 > 4 => H_max <= L/2")
    return out


# --------------------------------------------------------------------------
# [I] Monte Carlo sanity check of the corrected centre (evidence only)
# --------------------------------------------------------------------------
def monte_carlo_checks() -> list[str]:
    out = []
    rng = random.Random(506)
    for L, S, p in ((4, "ACGT", 1), (4, "AAAA", 1), (5, "AACAC", 2), (6, "ACGTAC", 2)):
        n = 4000
        sum_c = Counter()
        sum_br = 0
        for _ in range(n):
            r = rng.randrange(L)
            y = []
            for i in range(L):
                a = S[(i + r) % L]
                if rng.random() < 0.95:
                    y.append(a)
                else:
                    others = [c for c in ALPHA if c != a]
                    y.append(others[rng.randrange(3)])
            y = "".join(y)
            sum_c.update(y)
            sum_br += sum(1 for i in range(L) if y[i] != y[(i + p) % L])
        old_rejected = 0
        for b in ALPHA:
            mean = F(sum_c[b], n)
            exact = F(14, 15) * Counter(S)[b] + F(L, 60)
            dev = mean - exact
            assert dev * dev <= 25 * F(L, 4 * n), (L, b, dev)  # 5 sigma, Var <= L/(4n)
            old = Counter(S)[b]
            dev_old = mean - old
            if dev_old * dev_old > 25 * F(L, 4 * n):
                old_rejected += 1
        mean_br = F(sum_br, n * L)
        exact_br = F(29, 300) + F(196, 225) * F(Dp(S, p), L)
        dev = mean_br - exact_br
        assert dev * dev <= F(25, 4 * n), (L, dev)
        out.append(f"[I] Monte Carlo (seed 506, n={n}) L={L} S={S}: corrected centre and break mean within 5 sigma; old centre rejected for {old_rejected} letters (evidence only)")
    return out


def main() -> int:
    try:
        lines: list[str] = []
        lines += channel_checks()
        lines += literal_law_checks()
        lines += acceptance_checks()
        lines += bernstein_checks()
        lines += anagram_checks()
        lines += exhaustive_checks()
        lines += lemma01_checks()
        lines += threshold_checks()
        lines += monte_carlo_checks()
    except AssertionError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    for line in lines:
        print(line)
    print(f"all checks passed ({len(lines)} recorded checks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
