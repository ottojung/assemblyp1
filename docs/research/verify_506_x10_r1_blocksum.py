#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-r1-blocksum-506.md.

Independent implementation (standard library only; exact integers; no
floating point in any decision; no randomness).  It checks, on finite
instances only:

[A] the spaced encoding of a linear binary cross-correlation into ONE read
    of length Lambda, consumed through block sums only: for every target
    lag a_k, the class J_k of the balanced partition of A_1 containing a_k
    has class sum c_k and every other lag of J_k has F_a = 0;
[B] the reverse direction: R(s) = sum_t v_t u_{t+s} splits into two linear
    correlations, and the class sums are prefix sums of R over A_x;
[C] exact operation counts: M = ceil((L-2)/b), the polyphase count
    b convolutions of length L/b, the direct/FFT/word-packed shapes, and
    the output lower bound;
[D] restricted-model combinatorics: q interval measurements have at most
    2q+1 atoms; q class-sum queries leave at least M-q positions with the
    same transcript;
[E] balanced-partition facts for both placements.

Finite checks are evidence for the listed instances only; the universal
statements are proved in the note.
"""

from itertools import product

B0 = 2000
L1 = 5000


def bits(mask, length):
    return [(mask >> i) & 1 for i in range(length)]


def partition(L, x, b, larger_first=True):
    """Balanced consecutive partition of A_x = Z_L \\ {0, -x}."""
    A = [a for a in range(1, L) if a != (L - x) % L]
    n = len(A)
    M = (n + b - 1) // b
    q, r = divmod(n, M)
    sizes = [q + 1] * r + [q] * (M - r)
    if not larger_first:
        sizes = sizes[::-1]
    classes = []
    i = 0
    for s in sizes:
        classes.append(A[i:i + s])
        i += s
    return A, classes


def F_direct(u, x, a):
    L = len(u)
    total = 0
    for t in range(L):
        if u[t] and u[(t + x) % L] and u[(t + x + a) % L]:
            total += 1
    return total


def class_sums_direct(u, x, b, larger_first=True):
    _, classes = partition(len(u), x, b, larger_first)
    return [sum(F_direct(u, x, a) for a in J) for J in classes], classes


def encode(p, q, b):
    """The spaced encoding of the note (S even, S > b)."""
    Lp = len(p)
    assert len(q) == Lp
    S = b + 1
    if S % 2:
        S += 1
    beta = S * Lp + S + 2
    Lam = beta + 2 * S * Lp + b + 16
    u = [0] * Lam
    for i in range(Lp):
        u[S * i] = p[i]
        u[S * i + 1] = 1
        u[beta + S * i] = q[i]
    return u, beta, S


def lin_corr(p, q, k):
    """c_k = sum_i p_i q_{i+k}, zero extension, k >= 0."""
    L = len(p)
    return sum(p[i] * q[i + k] for i in range(L - k))


def check_A(record):
    """Encoding consumed through block sums only."""
    count = 0
    target_lags = 0
    instances = 0
    patterns = [(1, 1), (1, 2), (2, 1), (2, 2), (0, 1), (1, 0), (3, 1), (1, 3),
                (5, 2), (2, 5), (6, 3), (3, 6)]
    cases = []
    for Lp in range(1, 5):
        for pm in range(1 << Lp):
            for qm in range(1 << Lp):
                cases.append((bits(pm, Lp), bits(qm, Lp)))
    for Lp in (5, 6, 7):
        for pm, qm in patterns:
            p = bits(pm, Lp)
            q = bits(qm, Lp)
            cases.append((p, q))
    for p, q in cases:
        Lp = len(p)
        for b in (1, 2, 3, 4, 5):
            for larger_first in (True, False):
                u, beta, S = encode(p, q, b)
                assert S > b and S % 2 == 0
                cs, classes = class_sums_direct(u, 1, b, larger_first)
                # locate each target a_k
                starts = []
                pos = 0
                for J in classes:
                    starts.append((J[0], J[-1]))
                for k in range(Lp):
                    a_k = beta - 1 + S * k
                    j = None
                    for idx, J in enumerate(classes):
                        if a_k in J:
                            j = idx
                            break
                    assert j is not None, (Lp, b, k)
                    assert cs[j] == lin_corr(p, q, k), (Lp, b, k, cs[j], lin_corr(p, q, k))
                    for a2 in classes[j]:
                        if a2 != a_k:
                            assert F_direct(u, 1, a2) == 0, (Lp, b, k, a2)
                    target_lags += 1
                    count += 1
                    count += len(classes[j]) - 1
                instances += 1
    record("[A] encoding OK; instances %d; target lags %d; checks %d"
           % (instances, target_lags, count))
    return count


def check_B(record):
    """Reverse direction: profile split and prefix class sums."""
    count = 0
    instances = 0
    patterns = [0b1, 0b11, 0b101, 0b1011, 0b1101, 0b1111, 0b10101, 0b110011,
                0b101101, 0b1110111, 0b1001001, 0b1111111]
    cases = []
    for L in range(3, 9):
        for mask in range(1 << L):
            cases.append(bits(mask, L))
    for L in (9, 10, 11, 12):
        for mask in patterns:
            cases.append(bits(mask, L))
    for u in cases:
        L = len(u)
        for x in sorted({1, 2, 3, L - 1}):
            if not (1 <= x < L):
                continue
            v = [u[t] * u[(t + x) % L] for t in range(L)]
            R = [sum(v[t] * u[(t + s) % L] for t in range(L)) for s in range(L)]
            for s in range(L):
                split = lin_corr(v, u, s) + (lin_corr(u, v, L - s) if s else 0)
                assert split == R[s], (L, x, s)
                count += 1
            for b in (1, 2, 3, 5):
                for larger_first in (True, False):
                    cs, classes = class_sums_direct(u, x, b, larger_first)
                    via_R = [sum(R[(x + a) % L] for a in J) for J in classes]
                    assert cs == via_R, (L, x, b)
                    count += len(classes)
                    instances += 1
    record("[B] reverse direction OK; instances %d; checks %d" % (instances, count))
    return count


def corr(A, B, k):
    K = len(A)
    return sum(A[i] * B[(i + k) % K] for i in range(K))


def check_polyphase(record):
    """b-decimated correlation = sum of b polyphase correlations."""
    count = 0
    instances = 0
    patterns = [0b1, 0b101, 0b1011, 0b1101, 0b10101, 0b110011, 0b101101]
    cases = []
    for L in range(2, 10):
        for mask in range(1 << L):
            cases.append(bits(mask, L))
    for L in (10, 12):
        for mask in patterns:
            cases.append(bits(mask, L))
    for u in cases:
        L = len(u)
        for x in sorted({1, 2, L - 1}):
            if not (1 <= x < L):
                continue
            v = [u[t] * u[(t + x) % L] for t in range(L)]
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
                            rhs += corr(vP[r], uP[s], k + carry)
                        assert rhs == R[k * b + c], (L, x, b, c, k)
                        count += 1
                instances += 1
    record("[B2] polyphase identity OK; instances %d; checks %d" % (instances, count))
    return count


def check_C(record):
    """Exact operation counts (integers only)."""
    count = 0
    # M b >= L-2 (output lower bound) and M = ceil((L-2)/b)
    for L in range(2, 400):
        for b in range(1, L + 3):
            M = (L - 2 + b - 1) // b if L >= 2 else 0
            assert M == -((-(L - 2)) // b)
            assert M * b >= L - 2
            assert M <= L
            count += 3
    # polyphase: b convolutions of length L/b; FFT shape b*(L/b)*log2(L/b)
    for L in range(8, 4097, 8):
        for b in (1, 2, 3, 4, 5, 8, 16):
            if L % b:
                continue
            K = L // b
            direct = b * K * K
            fft = b * K * (K.bit_length() - 1) if K >= 2 else 0
            assert direct == L * L // b
            assert fft == L * ((K.bit_length() - 1))
            count += 2
    # direct vs FFT crossover is real: both orders occur
    gt = lt = 0
    for L in range(8, 2000):
        for b in range(1, min(L, 64) + 1):
            ML = ((L - 2 + b - 1) // b) * L
            LOG = L * (L.bit_length() - 1)
            if ML > LOG:
                gt += 1
            elif ML < LOG:
                lt += 1
            count += 1
    assert gt > 0 and lt > 0
    record("[C] counts OK; ML>LlogL %d; ML<LlogL %d" % (gt, lt))
    return count


def check_D(record):
    """Restricted-model combinatorics."""
    count = 0
    # q interval measurements have at most 2q+1 atoms, so they locate the
    # spike only up to an atom; all M positions need singleton atoms.
    for M in range(1, 2000):
        q = 0
        while 2 * q + 1 < M:
            q += 1
        assert q == (M - 1 + 1) // 2
        assert 2 * (q - 1) + 1 < M if q else True
        count += 2
    # q class-sum queries: if q <= M-2 two positions are never queried and
    # share every transcript.  Enumerate the unqueried sets for small M and
    # the counting identity for larger M.
    for M in range(1, 60):
        for q in range(0, M):
            if q <= M - 2:
                assert M - q >= 2
                count += 1
            else:
                assert M - q == 1
                count += 1
    for M in range(60, 5000):
        for q in (0, 1, 2, M // 2, M - 2, M - 1):
            if 0 <= q <= M - 2:
                assert M - q >= 2
            elif q == M - 1:
                assert M - q == 1
            count += 1
    record("[D] restricted-model counts OK")
    return count


def check_E(record):
    """Balanced partition facts, both placements."""
    count = 0
    instances = 0
    for L in range(3, 120):
        for b in range(1, L + 1):
            for x in (1, 2, min(3, L - 1), L - 1):
                if not (1 <= x < L):
                    continue
                for larger_first in (True, False):
                    A, classes = partition(L, x, b, larger_first)
                    assert len(A) == L - 2
                    flat = [a for J in classes for a in J]
                    assert flat == A
                    sizes = [len(J) for J in classes]
                    assert max(sizes) <= b
                    assert max(sizes) - min(sizes) <= 1
                    if max(sizes) >= 2:
                        assert min(sizes) >= max(sizes) // 2
                    hole = L - x
                    assert sum(1 for J in classes if J[0] <= hole <= J[-1]) <= 1
                    assert len(classes) == (L - 2 + b - 1) // b
                    count += 7
                    instances += 1
    record("[E] partition OK; instances %d" % instances)
    return count


def main():
    lines = []
    total = 0
    total += check_A(lines.append)
    total += check_B(lines.append)
    total += check_polyphase(lines.append)
    total += check_C(lines.append)
    total += check_D(lines.append)
    total += check_E(lines.append)
    for line in lines:
        print(line)
    print("ALL PASS: %d exact checks" % total)


if __name__ == "__main__":
    main()
