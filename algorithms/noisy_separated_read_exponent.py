#!/usr/bin/env python3
"""Certified bounds on the exact asymptotic strict-ML failure base (#517).

Circular, oriented, fixed known length; independent symmetric substitutions.
The cluster certificate needs a separated unit-count true read spectrum.
It bounds the maximum Chernoff base, NOT the finite-n error by itself.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import comb, isqrt
from clean_long_read_error import shortest_unique_k, unique_kmers


def sqrt_interval(x: F, bits: int = 80) -> tuple[F,F]:
    """Exact dyadic enclosure, no floating arithmetic in the certificate."""
    if x < 0 or bits < 1:
        raise ValueError("invalid square root input")
    d = 1 << bits
    a = isqrt((x.numerator*d*d)//x.denominator)
    lo = F(a,d)
    return lo, lo if lo*lo == x else F(a+1,d)


def channel_affinity(e: F, bits: int = 80) -> tuple[F,F]:
    e = F(e)
    if not 0 <= e <= 1:
        raise ValueError("invalid substitution rate")
    a,b = sqrt_interval((1-e)*e/3,bits)
    return 2*a+2*e/3,min(F(1),2*b+2*e/3)


def binomial_tail(L: int, e: F, r: int) -> F:
    """Pr[Bin(L,e)>r] exactly."""
    e = F(e)
    if not 0 <= e <= 1 or L < 0:
        raise ValueError("invalid binomial parameters")
    if r < 0:
        return F(1)
    if r >= L:
        return F(0)
    d=e.denominator; a=e.numerator; b=d-a
    return F(sum(comb(L,j)*a**j*b**(L-j) for j in range(r+1,L+1)),d**L)


def minimum_circular_read_distance(s: str,L: int) -> int:
    """Exact O(G^2) pair count using packed 2-bit Hamming distances."""
    if len(s)<2 or not 1<=L<=len(s) or not set(s)<={"A","C","G","T"}:
        raise ValueError("require DNA, 2<=G, 1<=L<=G")
    chars={a:i for i,a in enumerate("ACGT")}
    t=s+s[:L-1]; mask=(1<<(2*L))-1
    low=mask//3
    v=0; words=[]
    for ch in t:
        v=((v<<2)|chars[ch])&mask
        words.append(v)
    words=words[L-1:]
    best=L
    for i,x in enumerate(words):
        for j in range(i):
            z=x^words[j]
            h=((z|(z>>1))&low).bit_count()
            if h<best:
                best=h
                if not best:
                    return 0
    return best


@dataclass(frozen=True)
class ExponentBaseBounds:
    lower: F
    upper: F
    k: int
    minimum_distance: int
    missing_reads_lower: int
    cluster_radius: int
    assignment_radius: int
    leakage: F
    affinity_gap: F


def cluster_affinity_upper(G: int, L: int, h: int, distance: int, e: F,
                           *, a: int|None=None, b: int|None=None,
                           bits: int=80) -> tuple[F,int,int,F,F]:
    """Upper bound on P,Q Hellinger affinity for h missing true read words.

    Assumes G distinct true reads, pairwise Hamming distance >= distance,
    and a competitor multiset of exactly G read words. A caller-supplied
    distance must be a certified lower bound on the actual minimum.
    """
    if not 1<=h<=G or not 1<=distance<=L:
        raise ValueError("invalid support or distance")
    e=F(e)
    rho_lo,rho_hi=channel_affinity(e,bits)
    _,sqrt2_hi=sqrt_interval(F(2),bits)
    c=max(sqrt2_hi-1,rho_hi)
    if b is None:
        b=(distance-1)//2
    if a is None:
        a=b//2
    if not 0<=a<=b or not 2*b<distance:
        raise ValueError("require 0<=a<=b and 2b<distance")
    # Binomial survival is convex in these far tails; we simply enumerate
    # possible a for the default b to avoid assuming an optimization rule.
    alphas=binomial_tail(L,e,a); deltas=binomial_tail(L,e,b-a)
    leak=sqrt_interval(alphas,bits)[1]+sqrt_interval(deltas,bits)[1]
    gap=max(F(0),(1-c)*F(h,G)-leak)
    return 1-gap,a,b,leak,gap


def separated_genome_base_bounds(s: str,L: int,e: F,*,k: int|None=None,
                                 bits: int=80) -> ExponentBaseBounds:
    """All-competitor exact-root-limit bracket, no enumeration of D.

    For the lower bound, use the single-site-change comparison with hidden
    start labels. Its one-sided base is usual Chernoff only for 0<e<1.
    The upper bound is the disjoint-cluster affinity certificate.
    """
    e=F(e); G=len(s)
    if not 0<e<1 or e==F(3,4):
        raise ValueError("requires informative full-support substitution noise")
    if k is None:
        k=shortest_unique_k(s)
    if k is None or not 1<=k<L<=G or not unique_kmers(s,k):
        raise ValueError("requires distinct circular k-mers and k<L")
    h=min(L,2*(L-k))
    if L==G:
        h=G
    distance=minimum_circular_read_distance(s,L)
    rho_lo,_=channel_affinity(e,bits)
    lower=1-F(L,G)*(1-rho_lo)
    # largest admissible assignment ball; enumerate split, minimize leakage.
    b=(distance-1)//2
    cert=min((cluster_affinity_upper(G,L,h,distance,e,a=a,b=b,bits=bits)
              for a in range(b+1)),key=lambda t:t[0])
    upper,a,b,leak,gap=cert
    assert lower<=upper
    return ExponentBaseBounds(lower,upper,k,distance,h,a,b,leak,gap)


def localized_cluster_base_bounds(G: int,L: int,k: int,distance: int,
                                  deleted_distance: int,w: int,e: F,
                                  *,bits: int=80) -> ExponentBaseBounds:
    """Refined all-competitor bracket using a certified deleted-block distance.

    Caller must verify unique circular k-mers and both distance inputs.
    deleted_distance is min over pairs of distinct true L-reads and deletion
    of any contiguous w coordinates. The same proof allows conservative
    lower bounds on both distances. Require G >= L+w and 2k<L.
    """
    e=F(e)
    if not (0<e<1 and e!=F(3,4) and 1<=k and 2*k<L and
            0<=w<=L and L+w<=G and 1<=distance<=L and
            0<=deleted_distance<=L-w):
        raise ValueError("invalid localized certificate premises")
    rho_lo,rho_hi=channel_affinity(e,bits)
    _,sqrt2_hi=sqrt_interval(F(2),bits)
    eta=1-max(sqrt2_hi-1,rho_hi)
    h0=min(2*(L-k),L+w,G)
    # Close competitors: all assigned starts have the correct original index.
    # Distant competitors: at least h0 missing true words, so use the general
    # mixture multiplicity bound. The smaller of these gaps is uniform.
    raw=min((1-rho_hi)*F(L,G),eta*F(h0,G))
    b=min((distance-1)//2,deleted_distance-1)
    if b<0:
        raise ValueError("deleted distance must be positive")
    a,leak=min(((a,sqrt_interval(binomial_tail(L,e,a),bits)[1]+
                  sqrt_interval(binomial_tail(L,e,b-a),bits)[1])
                 for a in range(b+1)),key=lambda t:t[1])
    gap=max(F(0),raw-leak)
    lower=1-F(L,G)*(1-rho_lo)
    upper=1-gap
    assert lower<=upper
    return ExponentBaseBounds(lower,upper,k,distance,L,a,b,leak,gap)


@dataclass(frozen=True)
class SingleMutationCertificate:
    dominant_only: bool
    base_lower: F
    base_upper: F
    non_single_base_upper: F
    single_leakage: F
    general_leakage: F
    exclusion_margin: F


def single_mutation_certificate(G: int,L: int,k: int,distance: int,
                                deleted_distance: int,w: int,e: F,
                                *,bits: int=160) -> SingleMutationCertificate:
    """If dominant_only, every maximizing competitor is a one-base mutant.

    Same certified geometric premises as localized_cluster_base_bounds;
    requires L<G. Compare an all-non-single Hellinger upper to the labelled
    single-mutation Chernoff lower. The resulting base_upper is valid only
    if dominant_only, else use the ordinary localized bound.
    """
    e=F(e)
    loc=localized_cluster_base_bounds(G,L,k,distance,deleted_distance,w,e,bits=bits)
    if L>=G:
        raise ValueError("requires L<G for the two-site separation bound")
    rho_lo,rho_hi=channel_affinity(e,bits)
    eta=1-max(sqrt_interval(F(2),bits)[1]-1,rho_hi)
    h0=min(2*(L-k),L+w,G)
    # Two different changed sites affect two sets of L starts, intersection <=L-1.
    two_cost=(L-1)*(1-rho_hi*rho_hi)+2*(1-rho_hi)
    raw=min(two_cost/G,eta*F(h0,G))
    non_single=1-max(F(0),raw-loc.leakage)
    # Directly truncate aligned single-mutant components in disjoint balls
    # of maximum radius a. Their distance from true centers is <=1.
    a=(distance-1)//2
    leak=(sqrt_interval(binomial_tail(L,e,a),bits)[1]+
          sqrt_interval(binomial_tail(L,e,a-1),bits)[1])
    single_lo=1-F(L,G)*(1-rho_lo)
    single_hi=min(F(1),1-F(L,G)*(1-rho_hi)+leak)
    margin=single_lo-non_single
    only=margin>0
    hi=min(loc.upper,single_hi) if only else loc.upper
    assert single_lo<=hi
    return SingleMutationCertificate(only,single_lo,hi,non_single,leak,loc.leakage,margin)
