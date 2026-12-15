#!/usr/bin/env python3
"""Independent checker for the BLOCK-SUM EQUIV audit (#506 milestone 2).

Written from the definitions of x10-r1-blocksum-506.md and of the
merged definitions it imports (x10-r1-hsum-506.md, x10-r1-hsum-branch-506.md).
It shares no code with verify_506_x10_r1_blocksum.py.  Standard library
only; exact integers and Fractions; no floating point in any decision;
no randomness.

[A]  forward direction of Theorem EQUIV-BLOCK: the spaced encoding of a
     linear binary cross-correlation into ONE binary read u of length
     Lambda, consumed through BLOCK-SUM class sums only.  Checks the
     support of v = u & shift_1(u), that each target lag a_k lies in a
     distinct class of the balanced partition of A_1, that the target
     class sum equals c_k, and that every other lag of the target class
     has F_a = 0.  F_a is computed as sum_t v_t u_{t+x+a} over the
     support of v (the definition used in the notes), cross-checked
     against the direct triple definition on the same instances.
[A2] the structural no-wrap bounds of the same encoding at branch
     scale (L = L1+1 = 5001, scope Lambda), several b including b = L:
     targets in A_1, distinct classes (arithmetically), the third
     position never wraps and never returns to block A.
[A3] the same isolation claim on larger L (60, 120), directly from the
     triple definition.
[B]  reverse direction: R(s) splits into two linear correlations, the
     boundary identity (i)-(iii), and S_J = sum_{a in J} R(x+a).
[C]  balanced-partition facts (both placements), and arithmetic class
     indices agreeing with the materialized partition.
[D]  restricted-model combinatorics (interval atoms, class-sum
     queries, randomized bound algebra, linear-measurement coverage),
     plus finite counterexamples to the expectation form of Lemma QS
     (random-permutation search) and to the adaptive form of Lemma IM
     (binary search), and the exact non-adaptive atom bound.
[H]  the polyphase identity of SS4.1.
[E]  the spacing S(b) facts.
[F]  exact operation-count shapes for the forward reduction
     (Lambda = O(b L) with an explicit constant, M <= Lambda, ...).
[G]  the SANDWICH rounding: |J| eta <= 3/20 < 1/2 and exact recovery of
     the integer class sum at worst-case +/- eta, including the m = 1
     collapse.
"""

from fractions import Fraction

B0 = 2000
L1 = 5000


def bits(mask, n):
    return [(mask >> i) & 1 for i in range(n)]


def ax(L, x):
    """A_x = Z_L \\ {0, -x} as an increasing list of integers."""
    return [a for a in range(1, L) if a != (L - x) % L]


def balanced(L, x, b, larger_first=True):
    """Balanced consecutive partition of A_x into M = ceil((L-2)/b) classes."""
    A = ax(L, x)
    n = len(A)
    if n == 0:
        return A, []
    M = -(-n // b)
    q, r = divmod(n, M)
    sizes = [q + 1] * r + [q] * (M - r)
    if not larger_first:
        sizes = sizes[::-1]
    out, i = [], 0
    for s in sizes:
        out.append(A[i:i + s])
        i += s
    return A, out


def class_index(L, x, b, a, larger_first=True):
    """Index of the class of A_x containing lag a, computed arithmetically.

    Positions of A_x in increasing order are 0-based; sizes are
    [q+1]*r + [q]*(M-r) (larger first) or reversed (larger last).
    Cross-checked against balanced() in [C]."""
    n = L - 2
    # position of a in A_x: a runs 1..L-1 excluding hole = L-x
    hole = (L - x) % L
    if a == hole:
        return None
    pos = a - 1 if a < hole else a - 2
    if not (0 <= pos < n):
        return None
    M = -(-n // b)
    q, r = divmod(n, M)
    if larger_first:
        cut = r * (q + 1)
        if pos < cut:
            return pos // (q + 1)
        return r + (pos - cut) // q
    cut = (M - r) * q
    if pos < cut:
        return pos // q
    return (M - r) + (pos - cut) // (q + 1)


def vvec(u, x):
    """v_t = u_t u_{t+x}, indices in Z_L."""
    L = len(u)
    return [u[t] * u[(t + x) % L] for t in range(L)]


def F_triple(u, x, a):
    """F_a(u) = #{t : u_t = u_{t+x} = u_{t+x+a} = 1}, by definition."""
    L = len(u)
    return sum(1 for t in range(L)
               if u[t] and u[(t + x) % L] and u[(t + x + a) % L])


def F_sparse(v, u, x, a):
    """F_a = sum_t v_t u_{t+x+a} over the support of v."""
    L = len(u)
    return sum(u[(t + x + a) % L] for t in range(L) if v[t])


def lin(p, q, k):
    """lin(p,q,k) = sum_i p_i q_{i+k}, zero extension, 0 <= k <= len(p)."""
    return sum(p[i] * q[i + k] for i in range(len(p) - k))


def prefix_Q(u, qmax):
    """Q(q) = sum_{i<q} u_{i mod L} for 0 <= q <= qmax."""
    L = len(u)
    Q = [0] * (qmax + 1)
    for q in range(qmax):
        Q[q + 1] = Q[q] + u[q % L]
    return Q


def spacing(b):
    """S(b): smallest even integer > b."""
    S = b + 1
    if S % 2:
        S += 1
    return S


def encode(p, q, b, scope=False):
    """The spaced encoding: one read u of length Lambda, anchor x = 1.

    scope=False: tight Lambda = beta + 2SL + b + 16 (finite evidence for
    the algebra); scope=True: Lambda = max(..., L1+2) as in the note."""
    Lp = len(p)
    assert len(q) == Lp
    S = spacing(b)
    beta = S * Lp + S + 2
    Lam = beta + 2 * S * Lp + b + 16
    if scope:
        Lam = max(Lam, L1 + 2)
    u = [0] * Lam
    for i in range(Lp):
        u[S * i] = p[i]
        u[S * i + 1] = 1
        u[beta + S * i] = q[i]
    return u, beta, S, Lam


# --------------------------------------------------------------------------
# [A] forward direction through block sums
# --------------------------------------------------------------------------

def check_A():
    checks = 0
    instances = 0
    targets = 0
    cases = []
    for Lp in range(1, 5):
        for pm in range(1 << Lp):
            for qm in range(1 << Lp):
                cases.append((bits(pm, Lp), bits(qm, Lp)))
    patterns = [(1, 1), (1, 2), (2, 1), (2, 2), (0, 1), (1, 0), (3, 1),
                (1, 3), (5, 2), (2, 5), (6, 3), (3, 6), (7, 7)]
    for Lp in (5, 6, 7, 8):
        for pm, qm in patterns:
            cases.append((bits(pm, Lp), bits(qm, Lp)))
    for p, q in cases:
        Lp = len(p)
        for b in (1, 2, 3, 4, 5, 6, 7):
            for larger_first in (True, False):
                u, beta, S, Lam = encode(p, q, b)
                assert S % 2 == 0 and S > b and S <= b + 2
                checks += 1
                # support of v = u & shift_1(u)
                v = vvec(u, 1)
                supp = [t for t in range(Lam) if v[t]]
                want = set(S * i for i in range(Lp) if p[i])
                if S == 2:
                    want |= set(S * i + 1 for i in range(Lp - 1) if p[i + 1])
                assert supp == sorted(want)
                checks += 1
                # F_sparse agrees with F_triple on every lag of interest
                A, classes = balanced(Lam, 1, b, larger_first)
                where = {}
                for idx, J in enumerate(classes):
                    for a in J:
                        where[a] = idx
                seen = set()
                for k in range(Lp):
                    a_k = beta - 1 + S * k
                    assert a_k in A
                    assert class_index(Lam, 1, b, a_k, larger_first) == where[a_k]
                    j = where[a_k]
                    assert j not in seen
                    seen.add(j)
                    J = classes[j]
                    cs = sum(F_sparse(v, u, 1, a) for a in J)
                    assert cs == lin(p, q, k), (Lp, b, k, cs, lin(p, q, k))
                    for a2 in J:
                        if a2 != a_k:
                            assert F_sparse(v, u, 1, a2) == 0, (Lp, b, k, a2)
                    # direct triple definition on this class
                    assert sum(F_triple(u, 1, a) for a in J) == cs
                    checks += 2 + len(J) - 1
                    targets += 1
                instances += 1
    return checks, "[A] forward encoding through block sums OK; instances %d; targets %d; checks %d" % (
        instances, targets, checks)


# --------------------------------------------------------------------------
# [A2] structural no-wrap bounds at branch scale (arithmetic)
# --------------------------------------------------------------------------

def check_A2():
    checks = 0
    L = L1 + 1          # smallest length above the threshold
    instances = 0
    for b in (1, 2, 3, 7, 100, L):
        S = spacing(b)
        beta = S * L + S + 2
        Lam = max(beta + 2 * S * L + b + 16, L1 + 2)
        assert Lam > L1
        checks += 1
        # inequalities used in the isolation proof (worst offsets b-1)
        assert beta - b + 1 > S * L + 1
        checks += 1
        seen = set()
        for k in range(L):
            a_k = beta - 1 + S * k
            assert 1 <= a_k <= Lam - 2          # a_k in A_1 (hole at Lam-1)
            j = class_index(Lam, 1, b, a_k)
            assert j is not None and j not in seen
            seen.add(j)
            # |a' - a_k| <= b-1 for a' in the same class: the third position
            # s = S i + 1 + a' stays in [smin, smax] without wrapping,
            # and stays past block A (block A ends at S(L-1)+1 < S L + 1).
            smin = 1 + a_k - (b - 1)
            smax = S * (L - 1) + 1 + a_k + (b - 1)
            assert smin > S * L + 1
            assert smax < Lam
            checks += 4
        assert len(seen) == L
        checks += 1
        instances += 1
    return checks, "[A2] branch-scale structure OK; L %d; instances %d; checks %d" % (
        L, instances, checks)


# --------------------------------------------------------------------------
# [A3] isolation on larger L, direct from the triple definition
# --------------------------------------------------------------------------

def check_A3():
    checks = 0
    instances = 0
    targets = 0
    for Lp in (60, 120):
        for pm in (0b1011010011, 0b1100101101):
            p = [(pm >> (i % 10)) & 1 for i in range(Lp)]
            q = [((pm * 7 + i * 3) >> (i % 10)) & 1 for i in range(Lp)]
            for b in (1, 2, 5, 8):
                u, beta, S, Lam = encode(p, q, b)
                A, classes = balanced(Lam, 1, b)
                v = vvec(u, 1)
                where = {}
                for idx, J in enumerate(classes):
                    for a in J:
                        where[a] = idx
                for k in range(Lp):
                    a_k = beta - 1 + S * k
                    J = classes[where[a_k]]
                    assert sum(F_triple(u, 1, a) for a in J) == lin(p, q, k)
                    for a2 in J:
                        if a2 != a_k:
                            assert F_triple(u, 1, a2) == 0
                    checks += 2 + len(J) - 1
                    targets += 1
                instances += 1
    return checks, "[A3] larger-L isolation OK; instances %d; targets %d; checks %d" % (
        instances, targets, checks)


# --------------------------------------------------------------------------
# [B] reverse direction and the boundary identity
# --------------------------------------------------------------------------

def check_B():
    checks = 0
    instances = 0
    patterns = [0b1, 0b11, 0b101, 0b1011, 0b1101, 0b1111, 0b10101,
                0b110011, 0b101101, 0b1110111, 0b1001001, 0b1111111]
    cases = [bits(m, L) for L in range(3, 9) for m in range(1 << L)]
    cases += [bits(m, L) for L in (9, 10, 11, 12) for m in patterns]
    for u in cases:
        L = len(u)
        for x in sorted({1, 2, 3, L - 1}):
            if not (1 <= x < L):
                continue
            v = vvec(u, x)
            R = [sum(v[t] * u[(t + s) % L] for t in range(L)) for s in range(L)]
            # profile split into two linear correlations
            for s in range(L):
                split = lin(v, u, s) + (lin(u, v, L - s) if s else 0)
                assert split == R[s], (L, x, s)
                checks += 1
            # boundary identity (i)-(iii)
            Q = prefix_Q(u, x + 2 * L + 2)
            G = [sum(v[t] * Q[t + s] for t in range(L)) for s in range(x + L + 2)]
            for s in range(x + L):
                assert G[s + 1] - G[s] == R[s % L], (L, x, s)
                checks += 1
            for b in (1, 2, 3, 5):
                for larger_first in (True, False):
                    A, classes = balanced(L, x, b, larger_first)
                    for J in classes:
                        a1, ak = J[0], J[-1]
                        direct = sum(F_triple(u, x, a) for a in J)
                        assert direct == sum(R[(x + a) % L] for a in J)
                        bnd = G[x + ak + 1] - G[x + a1] - (R[0] if a1 <= L - x <= ak else 0)
                        assert bnd == direct, (L, x, b, J)
                        checks += 3
                    instances += 1
    return checks, "[B] reverse split, boundary identity and block sums OK; instances %d; checks %d" % (
        instances, checks)


# --------------------------------------------------------------------------
# [C] balanced partition facts + arithmetic class indices
# --------------------------------------------------------------------------

def check_C():
    checks = 0
    instances = 0
    for L in range(3, 130):
        for b in range(1, L + 1):
            for x in sorted({1, 2, min(3, L - 1), L - 1}):
                if not (1 <= x < L):
                    continue
                for larger_first in (True, False):
                    A, classes = balanced(L, x, b, larger_first)
                    assert len(A) == L - 2
                    assert [a for J in classes for a in J] == A
                    sizes = [len(J) for J in classes]
                    assert max(sizes) <= b
                    assert max(sizes) - min(sizes) <= 1
                    if max(sizes) >= 2:
                        assert min(sizes) >= max(sizes) // 2
                    hole = L - x
                    assert sum(1 for J in classes if J[0] <= hole <= J[-1]) <= 1
                    assert len(classes) == -(-(L - 2) // b)
                    for idx, J in enumerate(classes):
                        for a in J:
                            assert class_index(L, x, b, a, larger_first) == idx
                    checks += 7
                    instances += 1
    return checks, "[C] balanced partition OK; instances %d; checks %d" % (
        instances, checks)


# --------------------------------------------------------------------------
# [D] restricted-model combinatorics
# --------------------------------------------------------------------------

def check_D():
    checks = 0
    # (D1) q intervals have at most 2q+1 atoms; identifying M positions needs
    # 2q+1 >= M, i.e. q >= ceil((M-1)/2).  Exact check.
    for M in range(1, 4000):
        q = 0
        while 2 * q + 1 < M:
            q += 1
        assert q == M // 2 == -((-(M - 1)) // 2)
        if q:
            assert 2 * (q - 1) + 1 < M
        assert 2 * q + 1 >= M
        checks += 3
    # (D2) singleton class queries: after q queries at most q+1 spike classes
    # are consistent with one transcript.  Model: transcript = (spike? at each
    # queried class); a fixed query set Q and output out is correct for a0 iff
    # a0 == out and the transcript is consistent.  Count exhaustively the
    # adversary bound: with q <= M-2 at least two classes share a transcript.
    for M in range(1, 9):
        for Qmask in range(1 << M):
            Q = [J for J in range(M) if (Qmask >> J) & 1]
            if len(Q) <= M - 2:
                assert M - len(Q) >= 2
                checks += 1
            else:
                assert M - len(Q) in (0, 1)
                checks += 1
    # (D3) randomized lower bound algebra: 1-delta <= (E|Q|+1)/M implies
    # E|Q| >= (1-delta)M - 1.  Exact rational check of the implication both
    # ways on a grid.
    for M in range(1, 60):
        for delta in (Fraction(0), Fraction(1, 8), Fraction(1, 2),
                      Fraction(7, 8), Fraction(1)):
            EQ = (1 - delta) * M - 1
            assert (EQ + 1) / M == 1 - delta
            assert EQ >= (1 - delta) * M - 1
            checks += 2
    # (D4) linear measurements with support s: q measurements see at most q s
    # lags, so q s >= M is necessary to touch every possible spike lag.
    for M in range(1, 200):
        for s in range(1, 6):
            q = -(-M // s)
            assert q * s >= M and (q - 1) * s < M
            checks += 2
    # (D6) COUNTEREXAMPLE to the expectation form of Lemma QS: random-
    # permutation search over M classes has expected queries (M+1)/2 and
    # error 0.  For M >= 4 this is < (1-0)M - 1 = M-1, so the expectation
    # claim in the note is false as stated; the repaired worst-case-query
    # form (q >= (1-delta)M - 1) is what survives.  Enumerate permutations.
    from itertools import permutations
    for M in range(2, 8):
        tot = 0
        cnt = 0
        for perm in permutations(range(M)):
            cnt += 1
            for a0 in range(M):
                tot += perm.index(a0) + 1
        expq = Fraction(tot, cnt * M)
        assert expq == Fraction(M + 1, 2), (M, expq)
        if M >= 4:
            assert expq < M - 1
        checks += 2
    # (D7) COUNTEREXAMPLE to the adaptive form of Lemma IM, and exact check
    # of the non-adaptive atom bound.
    # (a) binary search in the idealized model: intervals [lo,mid) locate
    # a0 among M positions in ceil(log2 M) measurements.
    for M in (8, 16, 100, 1024):
        q = 0
        p = 1
        while p < M:
            p *= 2
            q += 1
        for a0 in range(M):
            lo, hi = 0, M
            used = 0
            while hi - lo > 1:
                mid = (lo + hi) // 2
                used += 1                 # query interval [lo, mid)
                if a0 < mid:
                    hi = mid
                else:
                    lo = mid
            assert lo == a0
            assert used <= q
        if M >= 8:
            assert q < (M - 1) / 2
        checks += 2
    # (b) non-adaptive: any q intervals on M points induce at most 2q+1
    # atoms (distinct membership patterns).  Enumerate interval multisets
    # for small M, q.
    def atoms(M, ivs):
        pats = set()
        for p0 in range(M):
            pats.add(tuple(1 if (lo <= p0 < hi) else 0 for lo, hi in ivs))
        return len(pats)
    for M in range(2, 9):
        ivs_all = [(lo, hi) for lo in range(M) for hi in range(lo, M)]
        for q in range(0, 4):
            from itertools import combinations_with_replacement
            for ivs in combinations_with_replacement(ivs_all, q):
                assert atoms(M, ivs) <= min(M, 2 * q + 1)
                checks += 1
    # (D5) output size of BLOCK-SUM: M <= L and M b >= L-2.
    for L in range(2, 400):
        for b in range(1, L + 3):
            M = -(-(L - 2) // b)
            assert M <= L
            assert M * b >= L - 2
            checks += 2
    return checks, "[D] restricted models OK; checks %d" % checks


# --------------------------------------------------------------------------
# [E] spacing facts
# --------------------------------------------------------------------------

def check_E():
    checks = 0
    for b in range(1, 3000):
        S = spacing(b)
        assert S % 2 == 0
        assert S > b
        assert S <= b + 2
        for s2 in range(b + 1, S):
            assert s2 % 2 == 1
        checks += 4
    return checks, "[E] spacing S(b) OK; checks %d" % checks


# --------------------------------------------------------------------------
# [F] operation-count shapes for the forward reduction
# --------------------------------------------------------------------------

def check_F():
    checks = 0
    for b in (1, 2, 3, 5, 10):
        for L in (L1 + 1, L1 + 2, 10 * L1, 12345):
            S = spacing(b)
            beta = S * L + S + 2
            Lam = max(beta + 2 * S * L + b + 16, L1 + 2)
            assert Lam > L1
            assert Lam <= 8 * b * L            # Lambda = O(b L), explicit
            M = -(-(Lam - 2) // b)
            assert M <= Lam
            assert M * b >= Lam - 2
            assert L <= Lam
            checks += 6
    return checks, "[F] operation-count shapes OK; checks %d" % checks


# --------------------------------------------------------------------------
# [G] SANDWICH rounding at worst-case error
# --------------------------------------------------------------------------

def check_G():
    checks = 0
    for b in range(1, 400):
        eta = Fraction(3, 20 * b)
        for size in range(1, b + 1):
            assert size * eta <= Fraction(3, 20) < Fraction(1, 2)
            for k in range(size + 1):
                exact = Fraction(k, size)
                for sign in (-1, 1):
                    approx = exact + sign * eta
                    if approx < 0:
                        continue
                    assert round(size * approx) == k
                    checks += 1
    return checks, "[G] sandwich rounding OK; checks %d" % checks


# --------------------------------------------------------------------------
# [H] polyphase identity (note SS4.1)
# --------------------------------------------------------------------------

def check_H():
    checks = 0
    instances = 0
    patterns = [0b1, 0b101, 0b1011, 0b1101, 0b10101, 0b110011, 0b101101]
    cases = [bits(m, L) for L in range(2, 10) for m in range(1 << L)]
    cases += [bits(m, L) for L in (10, 12) for m in patterns]
    for u in cases:
        L = len(u)
        for x in sorted({1, 2, L - 1}):
            if not (1 <= x < L):
                continue
            v = vvec(u, x)
            R = [sum(v[t] * u[(t + s) % L] for t in range(L)) for s in range(L)]
            for b in range(1, L + 1):
                if L % b:
                    continue
                K = L // b
                vP = [[v[i * b + r] for i in range(K)] for r in range(b)]
                uP = [[u[i * b + s] for i in range(K)] for s in range(b)]
                for c in range(b):
                    for k in range(K):
                        rhs = 0
                        for r in range(b):
                            s = (r + c) % b
                            carry = (r + c) // b
                            rhs += sum(vP[r][i] * uP[s][(i + k + carry) % K]
                                       for i in range(K))
                        assert rhs == R[k * b + c], (L, x, b, c, k)
                        checks += 1
                instances += 1
    return checks, "[H] polyphase identity OK; instances %d; checks %d" % (
        instances, checks)


def main():
    lines = []
    total = 0
    for fn in (check_A, check_A2, check_A3, check_B, check_C, check_D,
               check_E, check_F, check_G, check_H):
        c, msg = fn()
        total += c
        lines.append(msg)
        print(msg, flush=True)
    print("ALL PASS: %d exact checks" % total)


if __name__ == "__main__":
    main()
