#!/usr/bin/env python3
"""Exact companion verifier for docs/research/x10-pe16-506.md.

Standard library and fractions.Fraction only. No randomness, no floating point
in any decision or printed value. All printed numbers are exact integers or
exact Fractions. This script checks the channel arithmetic, the concentration
and N* comparisons, and the explicit P \\ E_16 instances at L = 4000 and the
singleton-fibre witness at L = 400. Finite evidence only; it does not prove the
general statements of the note.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
import sys

F = Fraction


def canon(w: str) -> str:
    """Lexicographically least rotation (rotation class representative)."""
    return min(w[i:] + w[:i] for i in range(len(w)))


def primitive(w: str) -> bool:
    L = len(w)
    for d in range(1, L):
        if L % d == 0 and all(w[i] == w[(i + d) % L] for i in range(L)):
            return False
    return True


def proper_divisors(n: int) -> list[int]:
    return [d for d in range(1, n) if n % d == 0]


def dmer_counts(w: str, k: int) -> Counter:
    L = len(w)
    return Counter(w[i:i + k] for i in range(L))  # cyclic via doubled below


def dmer_counts_cyclic(w: str, k: int) -> Counter:
    L = len(w)
    ww = w + w[:k - 1]
    return Counter(ww[i:i + k] for i in range(L))


def Dp(w: str, p: int) -> int:
    L = len(w)
    return sum(1 for i in range(L) if w[i] != w[(i + p) % L])


def build_Sa(L: int, a: int, period: int = 20) -> str:
    """V = A^(period-1) C (period p); S_a = V with position a -> C."""
    w = ['A'] * L
    for j in range(L // period):
        w[period - 1 + period * j] = 'C'
    w[a] = 'C'
    return ''.join(w)


def exp_lower_9() -> Fraction:
    """Partial sum of e^9 through n = 30 (a rational lower bound)."""
    s = F(0)
    fact = 1
    for n in range(0, 31):
        if n:
            fact *= n
        s += F(9 ** n, fact)
    return s


def checks() -> list[str]:
    out: list[str] = []

    # [A] channel break probabilities and mu_1
    P_same = F(19, 20) ** 2 + 3 * F(1, 60) ** 2
    P_diff = 1 - P_same
    Q_same = F(19, 20) * F(1, 60) + F(1, 60) * F(19, 20) + 2 * F(1, 60) ** 2
    Q_diff = 1 - Q_same
    assert P_same == F(271, 300) and P_diff == F(29, 300)
    assert Q_same == F(29, 900) and Q_diff == F(871, 900)
    out.append("[A] channel: Pr[break|same]=29/300, Pr[break|diff]=871/900 exact")
    gap = Q_diff - P_diff
    assert gap == F(196, 225)
    out.append("[A] gap = 196/225 exact; mu_1 = 29/300 + (196/225)*(2/L)")
    eps = F(1, 4)  # concentration deviation eps/L ; acceptance tol = 1/(2L)
    # acceptance => gap*|D_p-2|/L <= TOL+eps = 3/(4L) => |D_p-2| <= 675/784 < 1
    bound = F(3, 4) / gap
    assert bound < 1
    out.append(f"[A] acceptance => |D_p-2| <= (3/4)/(196/225) = {bound} < 1, so D_p=2")
    for L in (2000, 4000):
        mu1 = F(29, 300) + F(392, 225 * L)
        tol = F(1, 2 * L)
        # D_p != 2 : |br - mu1| >= gap/L - eps/L = 559/(900L) > tol = 1/(2L)
        assert gap - eps > F(1, 2)  # 559/900 > 450/900
        for Dp_ in (0, 1, 3, 4, 6):
            Ebr = F(29, 300) + gap * F(Dp_, L)
            assert abs(Ebr - mu1) - eps / L > tol
        out.append(f"[A] L={L}: D_p!=2 rejected: gap-eps = 559/900 > 1/2 = 2*tol/2")

    # [B] concentration at u' = u+2: eps = 1/(4L) =>
    # Pr[|br-E|>1/(4L)] <= 2 exp(-nL (1/(4L))^2/2) = 2 exp(-n/(32L)).
    # sufficient: n/(32L) >= (u+3) ln2, ln2 <= 7/10; n >= 3150 L(u+2).
    for u in range(3, 60):
        x = F(3150 * (u + 2), 32)
        assert x >= F(7 * (u + 3), 10)  # ln2 <= 7/10
        y = F(3 * 3150 * (u + 2), 32)  # 3n/(32L) for letter counts
        # the letter-count union has factor 8 = 2^3, so it needs (u+5) ln2
        assert y >= F(7 * (u + 5), 10)
    out.append("[B] n/(32L) >= (u+3)ln2 and 3n/(32L) >= (u+5)ln2 for u=3..59 (ln2<=7/10)")

    # [C] N* comparison: N_q(u+2) <= C_0 * 10^-8 L(u+ln L), C_0 = 1.575e12
    C0 = F(1575 * 10**9)
    for u in range(3, 60):
        # 3150 (u+2+ln L) <= 15750 (u+ln L)  iff 2 <= 4u + 4 ln L
        assert F(3150) * (u + 2) <= C0 * F(1, 10**8) * u  # drop ln L >= 0 both sides
        # exact sufficient inequality without ln L:
        assert 2 <= 4 * u  # 2 <= 4u + 4 ln L since ln L >= 0
    out.append("[C] N_q(u+2) <= 1.575e12 * 10^-8 L(u+ln L) for u=3..59 (exact)")

    # [D] instance S_0 at L = 4000, in P \ E_16
    L = 4000
    S0 = build_Sa(L, 0)
    S18 = build_Sa(L, 18)
    assert len(S0) == L
    assert primitive(S0), "S_0 must be primitive (singleton fibre)"
    out.append("[D] L=4000 S_0 primitive => singleton own-length fibre (I-SPEC)")
    # one defect from the 20-periodic V = A^19 C
    Cset0 = {i for i, c in enumerate(S0) if c == 'C'}
    Y = {19 + 20 * j for j in range(L // 20)}
    assert Cset0 == (Y | {0})
    assert Dp(S0, 20) == 2
    out.append("[D] S_0 = (A^19 C)^200 with one C-defect at 0; D_20 = 2 (NP1-home)")
    # p = 20 <= H_max: 20^2 * ln 4000 <= 4000, and ln 4000 < 9
    assert exp_lower_9() > 4000  # e^9 > 4000 => ln 4000 < 9
    assert 20 * 20 * 9 <= L
    out.append("[D] p=20 <= H_max(4000): 400*ln(4000) < 400*9 = 3600 <= 4000")
    # R1mult failure: A^8 C 9-mer occurs 200 times (one per periodic C)
    c9 = dmer_counts_cyclic(S0, 9)
    mult_A8C = c9['A' * 8 + 'C']
    assert mult_A8C == 200 and mult_A8C > 1
    out.append(f"[D] R1mult fails at A^8: non-loop out-multiplicity {mult_A8C} > 1 => not H_R1")
    # exact order-16 spectrum collision and distinct classes (Theorem A of P packet)
    d16_0 = dmer_counts_cyclic(S0, 16)
    d16_18 = dmer_counts_cyclic(S18, 16)
    assert d16_0 == d16_18
    assert canon(S0) != canon(S18)
    out.append("[D] D_16(S_0)=D_16(S_18) exactly, distinct rotation classes")
    out.append("[D] => S_0, S_18 not in E_16 (imported Theorem A of P packet); S_0 in P \\ E_16")
    # letter counts and verifier acceptance on the population (correct case)
    counts0 = Counter(S0)
    assert counts0['A'] == L - 201 and counts0['C'] == 201
    out.append(f"[D] exact letter counts of S_0: A={counts0['A']}, C={counts0['C']}, G=0, T=0")
    mu1 = F(29, 300) + F(392, 225 * L)
    tol = F(1, 2 * L)
    Ebr_correct = F(29, 300) + gap * F(Dp(S0, 20), L)
    assert Ebr_correct == mu1 and abs(Ebr_correct - mu1) <= tol
    for b in 'ACGT':
        # the mean noisy count is mhat_b = (14/15) m_b + L/60, not m_b
        noisy_mean = sum(F(counts0[a]) * (F(19, 20) if a == b else F(1, 60))
                         for a in 'ACGT')
        assert noisy_mean == F(14, 15) * counts0[b] + F(L, 60)
        assert abs(noisy_mean - counts0[b]) > F(1, 4)
    out.append("[D] step 2 accepts S_0; E[X_b] = (14/15)m_b + L/60, so the centre m_b(g) rejects S_0 and mhat_b(g) is exact")
    # non-NP1-home truth: D_20 large => step 2 rejects
    R = ''.join('C' if i % 3 == 0 else 'A' for i in range(L))
    DpR = Dp(R, 20)
    EbrR = F(29, 300) + gap * F(DpR, L)
    assert abs(EbrR - mu1) > tol
    out.append(f"[D] non-NP1-home word: D_20={DpR}, step 2 rejects (gap > tol)")
    # a two-cycle block has D_20 = 2 but its counts cannot match a one-defect g
    wbl = ['A'] * L
    for j in range(L // 20):
        wbl[19 + 20 * j] = 'C'
    wbl[0] = wbl[20] = 'C'  # a block of two cycles
    Sblk = ''.join(wbl)
    assert Dp(Sblk, 20) == 2
    cblk = Counter(Sblk)
    assert abs(F(cblk['C'] - counts0['C'])) > F(1, 4)
    out.append("[D] two-cycle block: D_20=2 but C-count 202 vs 201, so no one-defect g matches: step 3 rejects")

    # [F] exhaustive finite validation of the norm argument (binary, small L):
    # if D_p(S)=2 and counts(S)=counts(g) for a one-defect p-periodic g, then S
    # is one-defect at p (differs from its p-majority cycle in exactly 1 place).
    def majority_cycles(w: str, pp: int) -> str:
        Lw = len(w)
        return ''.join(Counter(w[c::pp]).most_common(1)[0][0] for c in range(pp))

    def defect_count(w: str, pp: int) -> int:
        V = majority_cycles(w, pp)
        return sum(1 for i in range(len(w)) if w[i] != V[i % pp])

    tested = 0
    for Lw in range(6, 13):
        words = [format(x, '0%db' % Lw).replace('0', 'A').replace('1', 'C')
                 for x in range(1 << Lw)]
        words = [w for w in words if primitive(w)]
        for pp in proper_divisors(Lw):
            if 2 * pp > Lw:
                continue
            # count vectors of one-defect p-periodic g
            gcounts = set()
            for y in range(1 << Lw):
                gy = format(y, '0%db' % Lw).replace('0', 'A').replace('1', 'C')
                if defect_count(gy, pp) == 1:
                    V = majority_cycles(gy, pp)
                    if primitive(V):
                        gcounts.add(tuple(Counter(gy)[b] for b in 'AC'))
            if not gcounts:
                continue
            for S in words:
                if Dp(S, pp) != 2:
                    continue
                if tuple(Counter(S)[b] for b in 'AC') in gcounts:
                    assert defect_count(S, pp) == 1, (Lw, pp, S)
                    tested += 1
    assert tested > 0
    out.append(f"[F] exhaustive binary L=6..12: D_p=2 + counts of a one-defect g => S one-defect ({tested} cases)")

    # [E] L = 400 singleton-fibre witness: search a one-defect p-periodic primitive word
    L400 = 400
    found = None
    for p in (1, 2, 4, 5, 8):
        if L400 % p:
            continue
        base = ['A'] * p
        base[p - 1] = 'C'
        for a in range(p):
            w = list(''.join(base) * (L400 // p))
            a_pos = a
            if w[a_pos] == 'C':
                continue
            w[a_pos] = 'C'
            cand = ''.join(w)
            if primitive(cand):
                found = (p, a, cand)
                break
        if found:
            break
    assert found is not None
    p400, a400, W400 = found
    assert primitive(W400)
    out.append(f"[E] L=400 singleton-fibre witness: p={p400}, defect at {a400}, primitive")
    out.append("[E] finite evidence only; imported folding branch needs L >= 2000")

    return out


def main() -> int:
    try:
        lines = checks()
    except AssertionError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    for line in lines:
        print(line)
    print(f"all checks passed ({len(lines)} recorded checks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
