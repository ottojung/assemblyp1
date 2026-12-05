#!/usr/bin/env python3
"""Reference algorithms for fixed-L, known-G circular DNA assembly.

Only the standard library is required. All decisions use integer/rational
arithmetic. The exact algorithm is a constructive fixed-dimension proof,
NOT a practical assembler: its L-dependent constants are enormous.
See docs/fixed-length-algorithms.md for the runtime model and proofs.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import factorial, gcd
import argparse
import sys

DNA = "ACGT"


def sgn(x):
    return (x > 0) - (x < 0)


@lru_cache(maxsize=8)
def words(L):
    return tuple("".join(w) for w in product(DNA, repeat=L))


def histogram(reads, L):
    """Validate and count explicit reads in one pass."""
    if L < 2:
        raise ValueError("L must be at least 2")
    index = {w: i for i, w in enumerate(words(L))}
    m = [0] * len(index)
    for r in reads:
        if r not in index:
            raise ValueError(f"not a length-{L} oriented DNA read: {r!r}")
        m[index[r]] += 1
    return tuple(m)


def spectrum(genome, L):
    if not 2 <= L <= len(genome) or set(genome) - set(DNA):
        raise ValueError("invalid circular DNA genome or L")
    circular = genome + genome[:L-1]
    return histogram((circular[i:i+L] for i in range(len(genome))), L)


def validate(G, L, epsilon):
    if not 2 <= L <= G:
        raise ValueError("require 2 <= L <= G")
    # Reject binary floating-point rates: the theorem assumes exact rationals.
    if isinstance(epsilon, float):
        raise TypeError("supply an exact rational, e.g. Fraction(3,1000)")
    e = Fraction(epsilon)
    if not 0 <= e <= 1:
        raise ValueError("rate outside [0,1]")
    return e


@lru_cache(maxsize=8)
def endpoints(L):
    v = {w:i for i,w in enumerate(words(L-1))}
    return tuple((v[w[:-1]], v[w[1:]]) for w in words(L))


def spelling(c, G, L):
    """Validate spectrum and return a spelling by Hierholzer, or None."""
    k = 4**L
    if len(c) != k or sum(c) != G or min(c) < 0:
        return None
    ep = endpoints(L)
    v = 4**(L-1)
    bal = [0]*v
    adj = [[] for _ in range(v)]
    for i, ((a,b), count) in enumerate(zip(ep,c)):
        bal[a] += count
        bal[b] -= count
        if count:
            adj[a].append(i)
    if any(bal):
        return None
    start = next((i for i in range(v) if adj[i]), None)
    if start is None:
        return None
    remaining = list(c)
    stack = [(start, None)]
    reverse_edges = []
    while stack:
        a, incoming = stack[-1]
        while adj[a] and not remaining[adj[a][-1]]:
            adj[a].pop()
        if adj[a]:
            i = adj[a][-1]
            remaining[i] -= 1
            stack.append((ep[i][1], i))
        else:
            stack.pop()
            if incoming is not None:
                reverse_edges.append(incoming)
    if len(reverse_edges) != G:
        return None  # balanced but disconnected positive support
    # The first symbol of each traversed edge spells the circular genome.
    return "".join(words(L)[i][0] for i in reversed(reverse_edges))


@lru_cache(maxsize=8)
def channel(L, epsilon):
    """M[y,x] = H K(x,y), where H=(3b)^L, epsilon=a/b."""
    a,b = epsilon.numerator,epsilon.denominator
    H = (3*b)**L
    w = words(L)
    def entry(y,x):
        d = sum(i != j for i,j in zip(x,y))
        return (3*(b-a))**(L-d) * a**d
    M = tuple(tuple(entry(y,x) for x in w) for y in w)
    return H,M


def matvec(M, c):
    return tuple(sum(a*b for a,b in zip(row,c)) for row in M)


def direct_assemble(reads, G, L, epsilon=0):
    """Inverse-channel + nearest-integer spectrum + Eulerian traversal.

    Return an explicit length-G word even for empty, singular, or
    infeasible observations (deterministic fallback A^G).
    """
    e = validate(G,L,epsilon)
    m = histogram(reads,L)
    n = sum(m)
    a,b = e.numerator,e.denominator
    if n == 0 or 3*b == 4*a:
        return "A"*G
    den = n*(3*b-4*a)**L
    # Signed scaled inverse coordinate statistic:
    # B(y,x)=(3b-a) if equal, else -a, per nucleotide.
    w = words(L)
    c = []
    for x in w:
        num = 0
        for y, count in zip(w,m):
            if count:
                d = sum(i != j for i,j in zip(x,y))
                num += count*(3*b-a)**(L-d)*(-a)**d
        num *= G
        if den < 0:
            c.append((2*(-num)+(-den))//(2*(-den)))
        else:
            c.append((2*num+den)//(2*den))
    result = spelling(c,G,L)
    return result if result is not None else "A"*G


def _merge_factor(factors, a, e):
    if a > 1 and e:
        e += factors.get(a,0)
        if e:
            factors[a] = e
        else:
            factors.pop(a,None)


def powers_equal(terms):
    """Exact equality to one, using gcd-free refinement, no factorization.

    Split distinct noncoprime bases until pairwise coprime. Product of
    distinct active bases decreases by at least a factor two each split.
    """
    f = {}
    for a,e in terms:
        if a < 1:
            raise ValueError("positive bases required")
        _merge_factor(f,a,e)
    while f:
        pair = None
        for i,a in enumerate(f):
            for b in tuple(f)[i+1:]:
                d = gcd(a,b)
                if d > 1:
                    pair = a,b,d
                    break
            if pair:
                break
        if pair is None:
            return False
        a,b,d = pair
        ea,eb = f.pop(a),f.pop(b)
        _merge_factor(f,d,ea+eb)
        _merge_factor(f,a//d,ea)
        _merge_factor(f,b//d,eb)
    return True


def _atanh_series(t, p):
    """Lower bound for log((1+t)/(1-t)), 0 <= t <= 1/3."""
    power = t
    t2 = t*t
    value = Fraction(0)
    for j in range(p):
        value += 2*power/(2*j+1)
        power *= t2
    return value


@lru_cache(maxsize=256)
def log_interval(a,p):
    """Rational enclosure of log(a); error <= (floor(log2 a)+1)/9^p."""
    if a < 1 or p < 1:
        raise ValueError("invalid log interval")
    h = a.bit_length()-1
    k = 1 << h
    low = h*_atanh_series(Fraction(1,3),p)
    low += _atanh_series(Fraction(a-k,a+k),p)
    return low, low+Fraction(h+1,9**p)


def compare_powers(terms, small_bits=4096):
    """Sign of log(product a^e), with signed integer e.

    Equality is exact via gcds; nonzero signs via certified rational
    intervals. Fixed factor count implies polynomial bit complexity
    by the Baker--Wuestholz bound. Tiny expanded products are optional.
    """
    terms = tuple((a,e) for a,e in terms if e and a != 1)
    if any(a < 1 for a,_ in terms):
        raise ValueError("positive bases required")
    if not terms:
        return 0
    if sum(a.bit_length()*abs(e) for a,e in terms) <= small_bits:
        pos = neg = 1
        for a,e in terms:
            if e > 0:
                pos *= a**e
            else:
                neg *= a**(-e)
        return sgn(pos-neg)
    if powers_equal(terms):
        return 0
    p = 4
    while True:
        low = high = Fraction(0)
        for a,e in terms:
            l,h = log_interval(a,p)
            if e < 0:
                l,h = h,l
            low += e*l
            high += e*h
        if low > 0:
            return 1
        if high < 0:
            return -1
        p *= 2


def compare_scores(z,w,m):
    """Compare ordered likelihood numerators, without forming huge powers."""
    zzero = any(a == 0 and e > 0 for a,e in zip(z,m))
    wzero = any(a == 0 and e > 0 for a,e in zip(w,m))
    if zzero or wzero:
        return sgn(wzero-zzero)
    terms = []
    for a,b,e in zip(z,w,m):
        if e and a != b:
            terms.extend(((a,e),(b,-e)))
    return compare_powers(terms)


@lru_cache(maxsize=8)
def support_seeds(G,L):
    """One feasible spectrum per realizable exact positive support.

    Layered closed-walk DP: state (start, current, support-mask) plus
    a representative integer spectrum. Number of states depends only on L;
    G layers. Retain one representative per state, not all walks.
    """
    k = 4**L
    v = 4**(L-1)
    ep = endpoints(L)
    outgoing = [[] for _ in range(v)]
    for i,(a,b) in enumerate(ep):
        outgoing[a].append((i,b))
    zero = (0,)*k
    states = {(s,s,0):zero for s in range(v)}
    for _ in range(G):
        nxt = {}
        for (s,a,mask),c in states.items():
            for i,b in outgoing[a]:
                key = s,b,mask|(1<<i)
                if key not in nxt:
                    c1 = list(c)
                    c1[i] += 1
                    nxt[key] = tuple(c1)
        states = nxt
    seeds = {}
    for (s,a,mask),c in states.items():
        if a == s:
            seeds.setdefault(mask,c)
    return tuple(seeds.values())


def _directions(G,L,H,M,active):
    """All sufficiently small integer-kernel directions (a Graver superset).

    In x=(c,z), equations are incidence*c=0, sum(c)=G, z=M*c.
    With d=|active|+4^L and max coefficient H, the orthant-cone
    determinant bound d*d!*max(1,H)^d bounds every Graver coordinate.
    Enumerate only c parts, because z changes are determined by M*c.
    Actual c changes also cannot exceed G-|active|. This pruning is
    essential even for tiny test cases, and does not alter the proof.
    """
    k = 4**L
    d = len(active)+k
    B = d*factorial(d)*max(1,H)**d
    cap = min(B,G-len(active))
    if cap <= 0:
        return
    ep = endpoints(L)
    v = 4**(L-1)
    # Generate with zero total; prune partial sums that cannot return to 0.
    def rec(prefix,total,plus,minus):
        left = len(active)-len(prefix)
        if left == 1:
            t = -total
            if abs(t) <= cap and plus+max(t,0) <= G-len(active) and minus+max(-t,0) <= G-len(active):
                yield (*prefix,t)
            return
        lo = max(-cap,-total-(left-1)*cap,minus-(G-len(active)))
        hi = min(cap,-total+(left-1)*cap,G-len(active)-plus)
        for t in range(lo,hi+1):
            yield from rec((*prefix,t),total+t,plus+max(t,0),minus+max(-t,0))
    for h in rec((),0,0,0):
        if not any(h):
            continue
        bal = [0]*v
        for i,t in zip(active,h):
            a,b = ep[i]
            bal[a] += t
            bal[b] -= t
        if any(bal):
            continue
        dc = [0]*k
        for i,t in zip(active,h):
            dc[i] = t
        dz = matvec(M,dc)
        # Retaining extra directions is safe; this filter contains all Graver directions.
        if all(abs(t) <= B for t in dz):
            yield tuple(dc),dz


@lru_cache(maxsize=256)
def directions(G,L,e,active):
    H,M = channel(L,e)
    return tuple(_directions(G,L,H,M,active))


def _best_step(c,z,dc,dz,m,G):
    """Exact concave line search in a positive support, using O(log G) comparisons."""
    hi = min((a-1)//(-b) for a,b in zip(c,dc) if b < 0)
    lo = 0
    def at(t):
        return tuple(a+t*b for a,b in zip(z,dz))
    # Positivity of every observed z is automatic for fixed support and M>=0.
    while lo < hi:
        mid = (lo+hi)//2
        if compare_scores(at(mid+1),at(mid),m) > 0:
            lo = mid+1
        else:
            hi = mid
    return lo,at(lo)


def optimize_support(seed,G,L,e,m):
    """Greedy best augmentation until global optimum in this support."""
    _,M = channel(L,e)
    z = matvec(M,seed)
    if any(a == 0 and n > 0 for a,n in zip(z,m)):
        return seed,z  # all candidates in this support have zero score
    active = tuple(i for i,a in enumerate(seed) if a)
    ds = directions(G,L,e,active)
    c = seed
    while True:
        best = z
        move = None
        for dc,dz in ds:
            t,zt = _best_step(c,z,dc,dz,m,G)
            if compare_scores(zt,best,m) > 0:
                best,move = zt,(t,dc)
        if move is None:
            return c,z
        t,dc = move
        c = tuple(a+t*b for a,b in zip(c,dc))
        z = best


def exact_assemble(reads,G,L,epsilon=0):
    """Exact maximum-likelihood circular assembly in the fixed-L model."""
    e = validate(G,L,epsilon)
    m = histogram(reads,L)
    if not any(m) or e == Fraction(3,4):
        return "A"*G
    best_c = best_z = None
    for seed in support_seeds(G,L):
        c,z = optimize_support(seed,G,L,e,m)
        if best_c is None or compare_scores(z,best_z,m) > 0:
            best_c,best_z = c,z
    result = spelling(best_c,G,L)
    assert result is not None
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("algorithm",choices=("direct","exact"))
    parser.add_argument("G",type=int)
    parser.add_argument("L",type=int)
    parser.add_argument("--error-rate",default="0",help="exact fraction or decimal")
    args = parser.parse_args()
    alg = direct_assemble if args.algorithm == "direct" else exact_assemble
    print(alg((line.strip() for line in sys.stdin),args.G,args.L,Fraction(args.error_rate)))


if __name__ == "__main__":
    main()
