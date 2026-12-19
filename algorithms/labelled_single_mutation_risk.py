#!/usr/bin/env python3
"""Certified finite-n bounds for the single-mutation competitor family.

The labelled model reveals read starts. Marginal ML does not receive these
labels. Under a certified separation premise we sandwich the marginal union
event between labelled strict wins and labelled ties-or-wins, plus an explicit
probability of bad reads. No claim of identical tie-breaking is made.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import comb
from noisy_separated_read_exponent import binomial_tail,channel_affinity


def alt_count(m: int,cap: int,partial: list[list[int]]) -> int:
    """Number of strings of length m on 3 symbols with counts <=cap."""
    if cap<0 or 3*cap<m:
        return 0
    if cap>=m:
        return 3**m
    out=0
    for x in range(max(0,m-2*cap),min(cap,m)+1):
        r=m-x
        lo=max(0,r-cap); hi=min(cap,r)
        if lo<=hi:
            out+=comb(m,x)*(partial[r][hi+1]-partial[r][lo])
    return out


def site_given_coverage(cap: int,e: F) -> tuple[list[F],list[F]]:
    """Exact site failure conditioned on c covering reads, c=0..cap."""
    e=F(e)
    if cap<0 or not 0<e<F(3,4):
        raise ValueError("require cap>=0 and 0<eps<3/4")
    partial=[]
    for r in range(cap+1):
        p=[0]
        for j in range(r+1):
            p.append(p[-1]+comb(r,j))
        partial.append(p)
    a=e.numerator; d=e.denominator
    match=3*(d-a); mismatch=a
    strict=[]; tie=[]
    for c in range(cap+1):
        den=(3*d)**c
        good_strict=good_tie=0
        for t in range(c+1):
            w=comb(c,t)*match**t*mismatch**(c-t)
            good_strict+=w*alt_count(c-t,t,partial)
            good_tie+=w*alt_count(c-t,t-1,partial)
        strict.append(1-F(good_strict,den))
        tie.append(1-F(good_tie,den))
    return strict,tie


@dataclass(frozen=True)
class SiteBounds:
    strict_lower: F
    strict_upper: F
    tie_lower: F
    tie_upper: F
    omitted_coverage: F


def site_probability(G: int,L: int,n: int,e: F,cap: int=80) -> SiteBounds:
    """Exact if cap>=n; otherwise bound the omitted binomial tail."""
    if not 1<=L<=G or n<1 or cap<0:
        raise ValueError("invalid experiment")
    cap=min(n,cap)
    s,t=site_given_coverage(cap,e)
    den=G**n
    mass=0; a=F(0); b=F(0)
    for c in range(cap+1):
        w=comb(n,c)*L**c*(G-L)**(n-c)
        mass+=w; a+=w*s[c]; b+=w*t[c]
    tail=F(den-mass,den)
    rho=channel_affinity(F(e),bits=48)[1]
    omitted_risk=min(tail,3*rho**(cap+1)*tail)
    return SiteBounds(a/den,a/den+omitted_risk,b/den,b/den+omitted_risk,tail)


def intersection_moment_sum(G: int,L: int,n: int,e: F,*,strict: bool=False) -> F:
    """Upper bound on sum of all unordered site-event intersections.

    Three substitutions per site; union over the nine pairs. Under labels,
    overlap of the two sets of covering starts at circular distance d equals
    max(0,L-d)+max(0,L-(G-d)). Counts of pairs grouped by overlap.
    """
    if not 1<=L<G or n<1:
        raise ValueError("require L<G,n>=1")
    rho=channel_affinity(F(e),bits=48)[1]
    r,s=rho.numerator,rho.denominator
    den=G*s*s
    total=0
    counts={}
    for d in range(1,G):
        v=max(0,L-d)+max(0,L-(G-d))
        counts[v]=counts.get(v,0)+1
    for v,freq in counts.items():
        base_num=den-2*L*(s-r)*s+v*(s-r)**2
        total+=freq*base_num**n
    result=F(9*G*total,2*den**n)
    if strict:
        # Under the half-tilt, the joint scores are invariant under either
        # coordinate's sign flip (conditional on the covering categories).
        # Both strictly positive has tilted probability <=1/4. Its
        # change-of-measure factor is at most 1/K.
        K=3*(1-F(e))/F(e)
        result/=4*K
    return result


def alignment_error_bound(G: int,L: int,n: int,distance: int,e: F) -> tuple[int,F]:
    """Choose radius certifying simultaneous signs of all nonzero labelled scores.

    p_i(y)/p_j(y) is bounded from below on a true-start ball by
    K^(distance-2a). Posterior off-start mass <= u. Every single mutant
    per-read ratio lies in [1/K,K], so the relative change of a product is
    between (1-u)^n and (1+u*K^2)^n. Sufficient rational tests use Bernoulli
    and the geometric-series upper. No numerical logs.
    """
    e=F(e)
    if not 0<e<F(3,4) or not 1<=distance<=L:
        raise ValueError("requires informative low noise and certified distance")
    K=3*(1-e)/e
    best=None
    for a in range((distance-1)//2+1):
        u=F(G-1)/K**(distance-2*a)
        if n*u<1 and K*(1-n*u)>1 and n*u*K*K<1 and 1/(1-n*u*K*K)<K:
            best=(a,min(F(1),n*binomial_tail(L,e,a)))
    if best is None:
        return 0,F(1)
    return best


@dataclass(frozen=True)
class SingleFamilyBounds:
    lower: F
    upper: F
    site: SiteBounds
    pair_intersection_upper: F
    alignment_radius: int
    alignment_error: F


def single_family_bounds(G: int,L: int,n: int,distance: int,e: F,
                         cap: int=80) -> SingleFamilyBounds:
    """Certified interval for marginal ML's single-site competitor event.

    It is a lower bound on the full all-competitor risk. For a full-family
    upper, separately account for every non-single competitor, e.g. with
    the dominance certificate and a cardinality bound.
    """
    site=site_probability(G,L,n,e,cap)
    inter=intersection_moment_sum(G,L,n,e,strict=True)
    a,bad=alignment_error_bound(G,L,n,distance,e)
    low=max(F(0),site.strict_lower-bad,G*site.strict_lower-inter-bad)
    high=min(F(1),G*site.tie_upper+bad)
    assert low<=high
    return SingleFamilyBounds(low,high,site,inter,a,bad)


def exact_labelled_family(G: int,L: int,n: int,e: F) -> tuple[F,F]:
    """Exact strict and tie-or-win probabilities in the labelled experiment.

    Enumerates start histograms, not read outcomes. Intended for small
    instances only: there are binom(n+G-1,G-1) histograms.
    """
    if not 1<=L<=G or n<1:
        raise ValueError("invalid experiment")
    f,t=site_given_coverage(n,e)
    success=[F(0),F(0)]
    def visit(xs: list[int],remaining: int,weight: int) -> None:
        if len(xs)==G-1:
            counts=xs+[remaining]
            coverage=sum(counts[(-j)%G] for j in range(L))
            a=b=F(1)
            for i in range(G):
                a*=1-f[coverage]
                b*=1-t[coverage]
                coverage+=counts[(i+1)%G]-counts[(i+1-L)%G]
            success[0]+=weight*a
            success[1]+=weight*b
            return
        for v in range(remaining+1):
            visit(xs+[v],remaining-v,weight*comb(remaining,v))
    visit([],n,1)
    return 1-success[0]/G**n,1-success[1]/G**n
