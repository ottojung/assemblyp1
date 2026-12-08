#!/usr/bin/env python3
"""Length-blind fixed-L exact-asymptotic estimator for primitive singleton spectra.

Reference implementation of the unified and pointwise-reliability estimators
in docs/research/fixed-L-unified-estimator-506.md and
docs/research/fixed-L-pointwise-reliability-506.md. Fixed read length L only.
The comparator/noise model is the fixed-L independent substitution model with
known exact rational rate epsilon != 3/4 (including 0). The estimator does not
use genome length G or a length ceiling B. Confidence is optional; the
stronger uniform all-confidence guarantee requires it under positive noise.

This is a reference/proof-check implementation, not an optimized assembler.
All decisions use integer/rational arithmetic. Log-likelihoods are approximated
with absolute error <= 1/n^2 per term, giving total score error <= 1/n.
"""
from __future__ import annotations

from collections import defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, isqrt

DNA = "ACGT"


def validate_L_epsilon(L: int, epsilon) -> Fraction:
    if not isinstance(L, int) or L < 2:
        raise ValueError("L must be an integer >= 2")
    if isinstance(epsilon, float):
        raise TypeError("epsilon must be an exact rational, e.g. Fraction(1,4)")
    e = Fraction(epsilon)
    if not (Fraction(0, 1) <= e <= Fraction(1, 1)):
        raise ValueError("epsilon must be in [0,1]")
    if e == Fraction(3, 4):
        raise ValueError("epsilon=3/4 is singular for the substitution channel")
    return e


@lru_cache(maxsize=8)
def words(L: int) -> tuple[str, ...]:
    return tuple("".join(w) for w in product(DNA, repeat=L))


def histogram(reads, L: int) -> tuple[tuple[int, ...], int]:
    idx = {w: i for i, w in enumerate(words(L))}
    m = [0] * len(idx)
    n = 0
    for r in reads:
        if r not in idx:
            raise ValueError(f"not a length-{L} DNA read: {r!r}")
        m[idx[r]] += 1
        n += 1
    return tuple(m), n


@lru_cache(maxsize=8)
def endpoints(L: int):
    v = {w: i for i, w in enumerate(words(L - 1))}
    return tuple((v[w[:-1]], v[w[1:]]) for w in words(L))


def spelling_from_counts(c: tuple[int, ...], L: int) -> str | None:
    """Return a canonical-start Eulerian spelling or None if invalid/disconnected."""
    G = sum(c)
    if G < L:
        return None
    ep = endpoints(L)
    V = 4 ** (L - 1)
    bal = [0] * V
    adj = [[] for _ in range(V)]
    for i, ((a, b), count) in enumerate(zip(ep, c)):
        if count < 0:
            return None
        bal[a] += count
        bal[b] -= count
        if count:
            adj[a].append(i)
    if any(bal):
        return None
    start = next((i for i in range(V) if adj[i]), None)
    if start is None:
        return None
    remaining = list(c)
    stack = [(start, None)]
    rev = []
    while stack:
        a, inc = stack[-1]
        while adj[a] and remaining[adj[a][-1]] == 0:
            adj[a].pop()
        if adj[a]:
            i = adj[a][-1]
            remaining[i] -= 1
            stack.append((ep[i][1], i))
        else:
            stack.pop()
            if inc is not None:
                rev.append(inc)
    if len(rev) != G or any(remaining):
        return None
    ws = words(L)
    # First symbol of each traversed edge spells the genome.
    return "".join(ws[i][0] for i in reversed(rev))


def is_positive_balanced_connected(c: tuple[int, ...], L: int) -> bool:
    if any(x < 0 for x in c) or sum(c) < L:
        return False
    ep = endpoints(L)
    V = 4 ** (L - 1)
    bal = [0] * V
    active = [False] * V
    adj = [[] for _ in range(V)]
    for i, ((a, b), count) in enumerate(zip(ep, c)):
        if count:
            bal[a] += count
            bal[b] -= count
            active[a] = active[b] = True
            adj[a].append(b)
            adj[b].append(a)
    if any(bal):
        return False
    start = next((i for i, on in enumerate(active) if on), None)
    if start is None:
        return False
    seen = {start}
    q = deque([start])
    while q:
        a = q.popleft()
        for b in adj[a]:
            if b not in seen:
                seen.add(b)
                q.append(b)
    return all((not active[i]) or (i in seen) for i in range(V))


def compressed_singleton(c: tuple[int, ...], L: int) -> bool:
    """Exact primitive-singleton support/count test via compressed cactus.

    Accepts a full length-4^L vector; zero counts mean absent.
    """
    if not c or any(x < 0 for x in c) or not any(c):
        return False
    G = sum(c)
    if G < L:
        return False
    ws = words(L)
    cdict = {ws[i]: c[i] for i in range(len(ws)) if c[i]}
    # Basic graph.
    outs = defaultdict(list)
    ins = defaultdict(list)
    for w in cdict:
        outs[w[:-1]].append(w)
        ins[w[1:]].append(w)
    vs = set(outs) | set(ins)
    if any((not ins[v]) or (not outs[v]) or
           sum(cdict[w] for w in ins[v]) != sum(cdict[w] for w in outs[v])
           for v in vs):
        return False
    root = next(iter(vs))
    for adj, endpoint in [(outs, lambda w: w[1:]), (ins, lambda w: w[:-1])]:
        seen = {root}
        stack = [root]
        while stack:
            for w in adj[stack.pop()]:
                u = endpoint(w)
                if u not in seen:
                    seen.add(u)
                    stack.append(u)
        if seen != vs:
            return False
    B = {v for v in vs if len(outs[v]) > 1}
    if not B:
        return all(k == 1 for k in cdict.values())
    if any(len(outs[v]) != 2 or min(cdict[w] for w in outs[v]) != 1 for v in B):
        return False
    terminal = {v: v for v in B}
    for v in vs:
        if v in terminal:
            continue
        path = []
        cur = v
        while cur not in terminal:
            path.append(cur)
            if len(path) > len(vs):
                return False
            cur = outs[cur][0][1:]
        for u in path:
            terminal[u] = terminal[cur]
    inc = {v: set() for v in B}
    out = {v: set() for v in B}
    arcs = {}
    next_id = 0

    def add(v, w, k):
        nonlocal next_id
        i = next_id
        next_id += 1
        arcs[i] = (v, w, k)
        out[v].add(i)
        inc[w].add(i)
        return i

    def remove(i):
        v, w, k = arcs.pop(i)
        out[v].remove(i)
        inc[w].remove(i)

    for v in B:
        for w in outs[v]:
            t = terminal[w[1:]]
            if t != v and cdict[w] != 1:
                return False
            add(v, t, cdict[w])
    if any(len(inc[v]) != 2 for v in B):
        return False
    q = deque(v for v, w, k in arcs.values() if v == w)
    while len(out) > 1:
        if not q:
            return False
        v = q.popleft()
        if v not in out:
            continue
        loops = out[v] & inc[v]
        if not loops:
            continue
        if len(loops) != 1:
            return False
        a = next(iter(loops))
        i = next(iter(inc[v] - {a}))
        j = next(iter(out[v] - {a}))
        u, _, ki = arcs[i]
        _, w, kj = arcs[j]
        if not (u != v and w != v and ki == kj == 1):
            return False
        for z in (a, i, j):
            remove(z)
        del inc[v]
        del out[v]
        add(u, w, 1)
        if u == w:
            q.append(u)
    v = next(iter(out))
    return len(out[v]) == 2 and out[v] == inc[v] and min(arcs[i][2] for i in out[v]) == 1


def best_singleton(c: tuple[int, ...], L: int) -> bool:
    """Exact fixed-L factorial-free BEST validator.

    The integer comparison is the weighted type-arborescence sum
    versus the product of capacities at forced vertices, as in
    SingletonBESTValidation.lean. Enumerating type choices costs a
    constant depending on L, not on genome length. In particular
    we never enumerate copies of a repeated read type.
    """
    if len(c) != 4**L or not is_positive_balanced_connected(c, L):
        return False
    if gcd(*c) != 1:
        return False
    ep = endpoints(L)
    outs = defaultdict(list)
    for i, k in enumerate(c):
        if k:
            outs[ep[i][0]].append(i)
    if any(len(es) > 2 or (len(es) == 2 and min(c[e] for e in es) != 1)
           for es in outs.values()):
        return False
    root = min(outs)
    vertices = tuple(sorted(v for v in outs if v != root))
    forced = 1
    for es in outs.values():
        if len(es) == 1:
            forced *= c[es[0]]
    total = 0
    for edges in product(*(outs[v] for v in vertices)):
        succ = {v: ep[e][1] for v, e in zip(vertices, edges)}
        # Each selected path must reach the root, excluding cycles.
        reached = {root}
        good = True
        for v in vertices:
            path = set()
            while v not in reached:
                if v in path:
                    good = False
                    break
                path.add(v)
                v = succ[v]
            if not good:
                break
            reached.update(path)
        if good:
            weight = 1
            for e in edges:
                weight *= c[e]
            total += weight
            if total > forced:
                return False
    return total == forced


@lru_cache(maxsize=32)
def inverse_channel_1(epsilon: Fraction) -> tuple[tuple[Fraction, ...], ...]:
    """Exact inverse of 4x4 substitution matrix K_1 over rationals."""
    # K_1 has (1-e) on diagonal, e/3 off diagonal.
    # For e != 3/4, inverse has diagonal a, off-diagonal b with
    # a + 3b = 1 and (1-4e/3)(a-b)=1.
    lam = Fraction(1, 1) - Fraction(4, 3) * epsilon
    if lam == 0:
        raise ValueError("singular channel")
    d = Fraction(1, 1) / lam  # a-b
    b = (Fraction(1, 1) - d) / 4
    a = d + b
    return tuple(tuple(a if i == j else b for j in range(4)) for i in range(4))


def apply_inverse_tensor(L: int, epsilon: Fraction, y: list[Fraction]) -> list[Fraction]:
    """Apply (K^{-1})^{⊗L} to vector y indexed by words(L) in product order."""
    inv1 = inverse_channel_1(epsilon)
    # y is length 4^L.
    out = list(y)
    block = 4 ** L
    for pos in range(L):
        block //= 4
        new = [Fraction(0, 1)] * (4 ** L)
        for outer in range(0, 4 ** L, block * 4):
            for inner in range(block):
                # gather 4 entries
                idxs = [outer + a * block + inner for a in range(4)]
                vals = [out[i] for i in idxs]
                for r in range(4):
                    s = Fraction(0, 1)
                    row = inv1[r]
                    for c in range(4):
                        if vals[c]:
                            s += row[c] * vals[c]
                    new[idxs[r]] = s
        out = new
    return out


@lru_cache(maxsize=32)
def channel_matrix(L: int, epsilon: Fraction) -> tuple[tuple[Fraction, ...], ...]:
    """Exact row-stochastic tensor substitution matrix K indexed by words."""
    # Build K_1
    p = epsilon / 3
    q = Fraction(1, 1) - epsilon
    K1 = tuple(tuple(q if i == j else p for j in range(4)) for i in range(4))
    # Tensor power.
    size = 4 ** L
    ws = words(L)
    # Map chars to indices
    cmap = {c: i for i, c in enumerate(DNA)}
    mat = []
    for x in ws:
        row = []
        xi = [cmap[ch] for ch in x]
        for y in ws:
            yi = [cmap[ch] for ch in y]
            prob = Fraction(1, 1)
            for a, b in zip(xi, yi):
                prob *= K1[a][b]
            row.append(prob)
        mat.append(tuple(row))
    return tuple(mat)


def apply_channel(L: int, epsilon: Fraction, p: list[Fraction]) -> list[Fraction]:
    """Compute q = p * K for row vector p (exact rational)."""
    K = channel_matrix(L, epsilon)
    out = []
    for j in range(len(K)):
        s = Fraction(0, 1)
        for i, pi in enumerate(p):
            if pi:
                s += pi * K[i][j]
        out.append(s)
    return out


@lru_cache(maxsize=32)
def integer_kernel(L: int, epsilon: Fraction) -> tuple[tuple[int, ...], ...]:
    """Unnormalised substitution kernel M[x][w] = (3(b-a))^(L-d) a^d, epsilon=a/b.

    The read law of spectrum c of length h is q_c(w) = N_w / (h (3b)^L)
    with N_w = sum_x c_x M[x][w].
    """
    a, b = epsilon.numerator, epsilon.denominator
    ws = words(L)
    cmap = {c: i for i, c in enumerate(DNA)}
    idx = [[cmap[ch] for ch in w] for w in ws]
    mat = []
    for x in idx:
        row = []
        for y in idx:
            d = sum(u != v for u, v in zip(x, y))
            row.append((3 * (b - a)) ** (L - d) * a ** d)
        mat.append(tuple(row))
    return tuple(mat)


def candidate_numerators(c: tuple[int, ...], L: int, epsilon: Fraction) -> tuple[int, ...]:
    """Integer numerators N_w of the read law of spectrum c, same denominator."""
    M = integer_kernel(L, epsilon)
    out = []
    for w in range(len(M[0])):
        s = 0
        for x, cx in enumerate(c):
            if cx:
                s += cx * M[x][w]
        out.append(s)
    return tuple(out)


def _atanh_interval(t: Fraction, p: int, scale: int) -> tuple[int,int]:
    """Enclose log((1+t)/(1-t)) by scaled integers, 0 <= t <= 1/3."""
    def ceildiv(a,b):
        return (a+b-1)//b
    zlo = t.numerator*scale//t.denominator
    zhi = ceildiv(t.numerator*scale,t.denominator)
    slo,shi = zlo*zlo//scale,ceildiv(zhi*zhi,scale)
    plo,phi = zlo,zhi
    lo=hi=0
    for j in range(p):
        d=2*j+1
        lo+=2*plo//d
        hi+=ceildiv(2*phi,d)
        plo,phi=plo*slo//scale,ceildiv(phi*shi,scale)
    # Analytic tail <= 9**(-p); all fixed-point operations round outward.
    hi+=ceildiv(scale,9**p)
    return lo,hi


@lru_cache(maxsize=1024)
def log_int_interval(a: int, p: int) -> tuple[Fraction, Fraction]:
    """Certified interval via outward fixed-point rounding and range reduction."""
    if a<1 or p<1:
        raise ValueError("invalid log interval")
    h=a.bit_length()-1
    k=1<<h
    scale=1<<(4*p+4*(h+p+2).bit_length()+16)
    l2,u2=_atanh_interval(Fraction(1,3),p,scale)
    lm,um=_atanh_interval(Fraction(a-k,a+k),p,scale)
    return Fraction(h*l2+lm,scale),Fraction(h*u2+um,scale)


def log_prob_interval(N: int, h: int, L: int, epsilon: Fraction,
                      p: int) -> tuple[Fraction, Fraction]:
    """Enclosure of log(N / (h (3b)^L)) for a positive integer numerator N."""
    base = 3 * epsilon.denominator
    nlo, nhi = log_int_interval(N, p)
    hlo, hhi = log_int_interval(h, p)
    blo, bhi = log_int_interval(base, p)
    return nlo - hhi - L * bhi, nhi - hlo - L * blo


def _m2_zero_conflict(nums: tuple[int, ...], m2: tuple[int, ...]) -> bool:
    return any(N == 0 and cnt > 0 for N, cnt in zip(nums, m2))


def score_bounds(c: tuple[int, ...], h: int, m2: tuple[int, ...], L: int,
                 epsilon: Fraction, target_width: Fraction):
    """Certified [lo, hi] for the histogram log likelihood, or None (-inf).

    Precision is doubled until the enclosure width is at most target_width.
    """
    nums = candidate_numerators(c, L, epsilon)
    if _m2_zero_conflict(nums, m2):
        return None
    p = 4
    while True:
        lo = hi = Fraction(0)
        for N, cnt in zip(nums, m2):
            if cnt == 0:
                continue
            plo, phi = log_prob_interval(N, h, L, epsilon, p)
            lo += cnt * plo
            hi += cnt * phi
        if hi - lo <= target_width:
            return lo, hi
        p *= 2


def _ceil(x: Fraction) -> int:
    return -((-x.numerator) // x.denominator)


def _dyadic_sqrt_upper(x: Fraction) -> Fraction:
    if x <= 0:
        raise ValueError("positive square required")
    u = Fraction(1)
    while u*u < x:
        u *= 2
    while (u/2)**2 >= x:
        u /= 2
    return u


def _fifth_root(n: int) -> int:
    lo, hi = 0, 1 << ((n.bit_length()+4)//5)
    while lo < hi:
        mid = (lo+hi+1)//2
        if mid**5 <= n:
            lo = mid
        else:
            hi = mid-1
    return lo


def _round(x: Fraction) -> int:
    return (2*x.numerator+x.denominator)//(2*x.denominator)


def assemble_histogram(counts, L: int, epsilon, confidence_bits: int | None = None) -> str:
    """Estimate a primitive circular genome up to rotation.

    confidence_bits=k requests error at most 2**(-k) under the sample-size
    condition in the analytical proof. None selects the pointwise-reliability
    estimator. Neither mode knows G or B. Scores use certified outward-rounded fixed-point logarithm intervals.
    Python is a reference implementation, not a wall-clock benchmark.
    """
    e = validate_L_epsilon(L, epsilon)
    counts = tuple(counts)
    D = 4**L
    if len(counts) != D or any(not isinstance(x,int) or x<0 for x in counts):
        raise ValueError("expected a nonnegative integer histogram")
    n = sum(counts)
    fallback = "A"*(L-1)+"C"
    if confidence_bits is not None and (
        not isinstance(confidence_bits,int) or confidence_bits < 1
    ):
        raise ValueError("confidence_bits must be a positive integer or None")
    if n == 0:
        return fallback
    observed = {i for i,x in enumerate(counts) if x}
    if not e:
        w = words(L)[min(observed)]
        rots = {w[j:]+w[:j] for j in range(L)}
        if len(rots)==L and all(words(L)[i] in rots for i in observed):
            return w
    phat = apply_inverse_tensor(L,e,[Fraction(x,n) for x in counts])
    aware = bool(e) and confidence_bits is not None
    if aware:
        if confidence_bits > n:
            return fallback
        norm = sum(abs(x) for x in inverse_channel_1(e)[0])**L
        u = _dyadic_sqrt_upper(norm**2 * Fraction(
            confidence_bits+(n+2).bit_length()+2*L+5,n))
        E = {i for i,x in enumerate(phat) if x>2*u}
        if not E:
            return fallback
        m = min(phat[i] for i in E)
        lo = max(L,_ceil(Fraction(9,10)/m))
        hi = min(L+isqrt(n)+1,int(Fraction(11,10)/m))
    else:
        E = set(range(D))
        lo,hi = L,L+_fifth_root(n*n)
    best_score = None
    best = None
    for h in range(lo,hi+1):
        c = tuple(_round(h*x) if i in E else 0 for i,x in enumerate(phat))
        if sum(c)!=h or min(c)<0 or (aware and any(c[i]==0 for i in E)):
            continue
        if not best_singleton(c,L):
            continue
        nums = candidate_numerators(c,L,e)
        if not aware and {i for i,x in enumerate(nums) if x} != observed:
            continue
        interval = score_bounds(c,h,counts,L,e,Fraction(2,n))
        if interval is None:
            continue
        score = sum(interval)/2
        if best_score is None or score > best_score:
            best_score,best = score,c
    if best is None:
        return fallback
    return spelling_from_counts(best,L) or fallback


def assemble(reads, L: int, epsilon, confidence_bits: int | None = None) -> str:
    validate_L_epsilon(L,epsilon)
    counts,_ = histogram(reads,L)
    return assemble_histogram(counts,L,epsilon,confidence_bits)
