#!/usr/bin/env python3
"""Reference for the budgeted tensor algorithm of joint-budgeted-tensor-506.md.

Common L is a runtime parameter. No D-by-D channel matrix is allocated.
The Python rational/log routines are proof-check references for the
bounded-word implementation in the note, not a machine-level benchmark.
"""
from collections import deque
from fractions import Fraction
from length_blind_fixed_L import (
    DNA, validate_L_epsilon, inverse_channel_1, log_prob_interval,
    _ceil, _dyadic_sqrt_upper, _round
)


def tensor_integer(values, L, diag, off):
    """Apply tensor of symmetric integer 4x4 matrix in O(L*4**L)."""
    values = list(values)
    stride = len(values)
    for _ in range(L):
        stride //= 4
        for j in range(0, len(values), 4 * stride):
            for k in range(stride):
                ids = [j + k + r * stride for r in range(4)]
                old = [values[i] for i in ids]
                total = off * sum(old)
                for i, v in zip(ids, old):
                    values[i] = total + (diag - off) * v
    return values


def inverse_histogram(m, L, e):
    """Exact signed deconvolution using a common integer denominator."""
    from math import lcm
    row = inverse_channel_1(e)[0]
    b = lcm(row[0].denominator, row[1].denominator)
    v = tensor_integer(m, L, int(row[0] * b), int(row[1] * b))
    den = sum(m) * b**L
    return [Fraction(x, den) for x in v]


def numerators(c, L, e):
    return tensor_integer(c, L, 3 * (e.denominator - e.numerator), e.numerator)


def balanced_connected(c, L):
    """Graph operations on base-four edge codes; no word strings."""
    V = len(c) // 4
    bal = [0] * V
    adj = [[] for _ in range(V)]
    root = None
    for i, k in enumerate(c):
        if k < 0:
            return False
        if k:
            a, b = i // 4, i % V
            bal[a] += k
            bal[b] -= k
            adj[a].append(b)
            adj[b].append(a)
            root = a
    if root is None or any(bal):
        return False
    seen = [False] * V
    seen[root] = True
    q = deque([root])
    while q:
        for b in adj[q.popleft()]:
            if not seen[b]:
                seen[b] = True
                q.append(b)
    return all(not es or seen[i] for i, es in enumerate(adj))


def spell(c, L):
    V = len(c) // 4
    remaining = list(c)
    root = next((i // 4 for i, k in enumerate(c) if k), None)
    if root is None:
        return None
    stack = [(root, None)]
    rev = []
    while stack:
        v, prev = stack[-1]
        edge = next((i for i in range(4*v, 4*v+4) if remaining[i]), None)
        if edge is None:
            stack.pop()
            if prev is not None:
                rev.append(prev)
        else:
            remaining[edge] -= 1
            stack.append((edge % V, edge))
    if any(remaining):
        return None
    return "".join(DNA[i // V] for i in reversed(rev))


def approximate_score(nums, h, L, e, m):
    if any(k and not N for N, k in zip(nums, m)):
        return None
    p = 4
    while True:
        lo = hi = Fraction(0)
        for N, k in zip(nums, m):
            if k:
                a, b = log_prob_interval(N, h, L, e, p)
                lo += k * a
                hi += k * b
        if hi - lo <= Fraction(1, 4):
            return (hi + lo) / 2
        p *= 2


def assemble_histograms(m1, m2, L, epsilon, t):
    """Dense histogram entry point, for exact expected-histogram tests."""
    e = validate_L_epsilon(L, epsilon)
    if not e or t < 1:
        raise ValueError("positive informative noise and positive confidence exponent required")
    n1, n2 = sum(m1), sum(m2)
    n = n1 + n2
    fallback = "A" * L
    if n < 4 or t > n:
        return fallback
    D = 1
    for _ in range(L):
        if D > n // 4:
            return fallback
        D *= 4
    if len(m1) != D or len(m2) != D or not n1 or not n2:
        raise ValueError("invalid histograms")
    phat = inverse_histogram(m1, L, e)
    lam = abs(1 - 4 * e / 3)
    u = lam**(-L) * _dyadic_sqrt_upper(Fraction(t + 2*L + 5, n1))
    return select_from_estimate(phat,u,m2,L,e,n)


def select_from_estimate(phat,u,m2,L,e,n):
    D = len(phat)
    fallback = "A" * L
    E = [i for i, p in enumerate(phat) if p > 2*u]
    if not E:
        return fallback
    m = min(phat[i] for i in E)
    # Direct certified-length fast path: on the sufficient-sample good
    # event E is the true support and |m - 1/G| <= u.
    if m > u:
        a = max(L, _ceil(1/(m+u)))
        b = min(n, int(1/(m-u)))
        if a == b and a*u < Fraction(1, 2):
            c = [0] * D
            for i in E:
                c[i] = _round(a*phat[i])
            if min(c[i] for i in E) == 1 and sum(c) == a and balanced_connected(c,L):
                return spell(c,L) or fallback
    lo = max(L, _ceil(Fraction(9, 10)/m))
    hi = min(n, int(Fraction(11, 10)/m))
    if hi < lo:
        return fallback
    if D * (hi-lo+1) * (L+(n+1).bit_length()) > n*L:
        return fallback
    best = best_score = None
    for h in range(lo, hi+1):
        c = [0] * D
        for i in E:
            c[i] = _round(h*phat[i])
        if min(c[i] for i in E) != 1 or sum(c) != h or not balanced_connected(c, L):
            continue
        score = approximate_score(numerators(c,L,e), h,L,e,m2)
        if score is not None and (best_score is None or score > best_score):
            best, best_score = c, score
    return fallback if best is None else (spell(best,L) or fallback)


def assemble_range(reads, L, epsilon, t):
    """Explicit input, guarded before allocating dense storage."""
    e = validate_L_epsilon(L,epsilon)
    n = len(reads)
    if not e or t < 1:
        raise ValueError("positive informative noise and positive confidence exponent required")
    if n < 4 or t > n:
        return "A" * L
    D = 1
    for _ in range(L):
        if D > n // 4:
            return "A" * L
        D *= 4
    m1, m2 = [0]*D, [0]*D
    for j, read in enumerate(reads):
        if len(read) != L:
            raise ValueError("inconsistent read length")
        i = 0
        for a in read:
            i = 4*i + DNA.index(a)
        (m1 if j < n//2 else m2)[i] += 1
    return assemble_histograms(m1,m2,L,e,t)

def variance_base(e):
    lam = 1-4*e/3
    return max(1+e*(1-e)/lam**2,(e/3)*(1-e/3)/lam**2)


def block_count(t,L):
    return 2*(t+2*L+5)+1


def assemble_block_histograms(blocks,m2,L,epsilon,t,total_n=None):
    """Median-of-means inverse estimates, with the joint runtime guards.

    The reference sorts median columns; a bounded-word implementation
    uses linear selection instead. Equal block sizes are required.
    """
    e=validate_L_epsilon(L,epsilon)
    if not e or t<1:
        raise ValueError("positive informative noise and confidence exponent required")
    k=block_count(t,L)
    if len(blocks)!=k:
        raise ValueError("incorrect block count")
    m=sum(blocks[0])
    n=k*m+sum(m2) if total_n is None else total_n
    if n<4 or t>n or not m:
        return "A"*L
    D=1
    for _ in range(L):
        if D>n//4:
            return "A"*L
        D*=4
    if k*D>n or n//2<2*k:
        return "A"*L
    if len(m2)!=D or any(len(b)!=D or sum(b)!=m for b in blocks):
        raise ValueError("invalid equal-size blocks")
    estimates=[inverse_histogram(b,L,e) for b in blocks]
    phat=[sorted(col)[k//2] for col in zip(*estimates)]
    u=4*_dyadic_sqrt_upper(variance_base(e)**L/m)
    return select_from_estimate(phat,u,m2,L,e,n)


def assemble(reads,L,epsilon,t):
    """Variance-aware explicit read entry point, with no dense allocation
    unless all block histograms fit within the input budget."""
    e=validate_L_epsilon(L,epsilon)
    if not e or t<1:
        raise ValueError("positive informative noise and confidence exponent required")
    n=len(reads)
    k=block_count(t,L)
    if n<4 or t>n or n//2<2*k:
        return "A"*L
    D=1
    for _ in range(L):
        if D>n//4:
            return "A"*L
        D*=4
    if k*D>n:
        return "A"*L
    blocks=[[0]*D for _ in range(k)]
    m2=[0]*D
    m=(n//2)//k
    for j,read in enumerate(reads):
        if len(read)!=L:
            raise ValueError("inconsistent read length")
        i=0
        for a in read:
            i=4*i+DNA.index(a)
        if j<k*m:
            blocks[j//m][i]+=1
        elif j>=n//2:
            m2[i]+=1
    return assemble_block_histograms(blocks,m2,L,e,t,n)
