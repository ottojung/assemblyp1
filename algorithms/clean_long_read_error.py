#!/usr/bin/env python3
"""Certified strict-ML error bounds for circular, known-length clean reads.

Research #517. No candidate-genome enumeration. The truth must have unique
circular k-mers, with k < L. The tight leading asymptotic requires 2*k < L < G.
The probability arithmetic is exact, including for large n.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import comb
from typing import Sequence


def unique_kmers(s: str, k: int) -> bool:
    if not 1 <= k <= len(s):
        raise ValueError("require 1 <= k <= G")
    t = s + s[:k-1]
    return len({t[i:i+k] for i in range(len(s))}) == len(s)


def shortest_unique_k(s: str) -> int | None:
    """Return None for a periodic word, not an assumed primitive truth."""
    if not s:
        raise ValueError("empty genome")
    if not unique_kmers(s, len(s)):
        return None
    lo, hi = 0, len(s)
    while hi-lo > 1:
        k = (lo+hi)//2
        if unique_kmers(s,k):
            hi = k
        else:
            lo = k
    return hi


def _validate(g: int, L: int, n: int) -> None:
    if not all(isinstance(x,int) for x in (g,L,n)) or not 1 <= L <= g or n < 1:
        raise ValueError("require integers 1 <= L <= G and n >= 1")


def _required_mass(g: int, n: int, absent: int, present: int) -> int:
    """Number of ordered n-tuples avoiding absent labels and visiting present."""
    if absent < 0 or present < 0 or absent+present > g:
        raise ValueError("disjoint required/forbidden labels exceed G")
    if n < present:
        return 0
    v = sum((-1)**j * comb(present,j) * (g-absent-j)**n
            for j in range(present+1))
    assert v >= 0
    return v


def coverage_failure_fast(g: int, L: int, n: int) -> Fraction:
    """Exact uncovered-position probability, O((G/(L+1))^2) big-int terms.

    Inclusion-exclusion over anchored gaps: anchor i visited, next L starts
    not visited. Distinct compatible anchors must be >=L+1 apart cyclically.
    """
    _validate(g,L,n)
    num = 0
    for j in range(1,min(n,g//(L+1))+1):
        a = g*comb(g-j*L-1,j-1)
        assert a%j == 0
        num += (-1)**(j+1)*(a//j)*_required_mass(g,n,j*L,j)
    den = g**n
    assert 0 <= num <= den
    return Fraction(num,den)


def long_gap_pair_bound(g: int, L: int, k: int, n: int) -> Fraction:
    """First-moment upper bound for two actual gaps, each <=L, sum >=2(L-k+1).

    Count unordered pairs of gaps between consecutive distinct visited starts.
    At least two distinct anchors are required. Each pair has a+b forbidden
    interior starts and 2, 3 or 4 required endpoints. This is sharper than
    counting pairs of arbitrary missing subintervals.
    """
    _validate(g,L,n)
    if not 1 <= k < L:
        raise ValueError("require 1 <= k < L")
    t = 2*(L-k)
    num2 = 0 # ordered pairs, divide by 2
    for s in range(t,min(2*(L-1),g-2)+1):
        choices = max(0,min(L-1,s)-max(0,s-(L-1))+1)
        slack = g-s-2
        if slack == 0:
            per = _required_mass(g,n,s,2)
        else:
            per = 2*_required_mass(g,n,s,3)
            if slack > 1:
                per += (slack-1)*_required_mass(g,n,s,4)
        num2 += g*choices*per
    assert num2%2 == 0
    return Fraction(num2//2,g**n)


def missing_interval_pair_bound(g: int, L: int, k: int, n: int) -> Fraction:
    """Alternative anchored subinterval bound; combine by minimum."""
    _validate(g,L,n)
    if not 1 <= k < L:
        raise ValueError("require 1 <= k < L")
    t = 2*(L-k)
    if t > g-2:
        return Fraction(0)
    choices = max(0,min(L-1,t)-max(0,t-(L-1))+1)
    num2 = g*(g-t-1)*choices*_required_mass(g,n,t,2)
    assert num2%2 == 0
    return Fraction(num2//2,g**n)


@dataclass(frozen=True)
class CleanGapBounds:
    lower: Fraction
    upper: Fraction
    k: int
    coverage: Fraction
    gap_pair_upper: Fraction

    @property
    def exact(self) -> bool:
        return self.lower == self.upper


def long_read_bounds(s: str, L: int, n: int, k: int | None = None) -> CleanGapBounds:
    """Actual all-genome strict ML risk bracket, not a shortlist certificate."""
    g = len(s)
    _validate(g,L,n)
    if len(set(s)) < 2:
        raise ValueError("this certificate requires a nonconstant primitive truth")
    if k is None:
        k = shortest_unique_k(s)
    if k is None or not 1 <= k < L or not unique_kmers(s,k):
        raise ValueError("unique circular k-mer premise not satisfied for k<L")
    c = coverage_failure_fast(g,L,n)
    if L == g:
        return CleanGapBounds(Fraction(0),Fraction(0),k,Fraction(0),Fraction(0))
    extra = min(long_gap_pair_bound(g,L,k,n),missing_interval_pair_bound(g,L,k,n))
    # Independently, all true gaps <= L-k implies unique reconstruction.
    short_gap = coverage_failure_fast(g,L-k,n)
    return CleanGapBounds(c,min(Fraction(1),c+extra,short_gap),k,c,extra)


def gaps(g: int, starts: Sequence[int]) -> tuple[int,...]:
    if not starts or any(not 0 <= x < g for x in starts):
        raise ValueError("nonempty valid starts required")
    x = sorted(set(starts))
    return tuple(b-a for a,b in zip(x,x[1:]+[x[0]+g]))
