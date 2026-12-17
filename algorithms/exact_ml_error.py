#!/usr/bin/env python3
"""Exact / certified finite-sample strict-ML risk for finite rational laws.

Research reference for AssemblyP1 #517. Not a practical large-genome assembler.
The caller supplies the complete competitor family for a full-risk certificate.
A restricted family gives a lower bound on full risk, not an upper bound.
All comparisons, including likelihood ties, use exact integer/rational arithmetic.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import count, product
from math import comb, prod, isqrt, lcm
from typing import Iterable, Iterator, Sequence

DNA = 'ACGT'


@dataclass(frozen=True)
class Bounds:
    lower: F
    upper: F
    expanded: int
    pending: int
    columns: int
    competitors: int

    @property
    def exact(self) -> bool:
        return self.lower == self.upper


def necklaces(alphabet: str, length: int) -> Iterator[str]:
    """Generate one lexicographically minimal word per rotation class (FKM)."""
    if length < 1 or not alphabet or len(set(alphabet)) != len(alphabet):
        raise ValueError('positive length, nonempty alphabet with distinct symbols required')
    a = [0] * (length + 1)

    def gen(t: int, p: int) -> Iterator[str]:
        if t > length:
            if length % p == 0:
                yield ''.join(alphabet[a[i]] for i in range(1, length + 1))
            return
        a[t] = a[t-p]
        yield from gen(t+1, p)
        for j in range(a[t-p]+1, len(alphabet)):
            a[t] = j
            yield from gen(t+1, t)

    yield from gen(1, 1)


def canonical(word: str) -> str:
    if not word:
        raise ValueError('empty circular genome')
    return min(word[i:] + word[:i] for i in range(len(word)))


def spectrum(word: str, length: int) -> Counter[str]:
    if not 1 <= length <= len(word):
        raise ValueError('require 1 <= L <= genome length')
    text = word + word[:length-1]
    return Counter(text[i:i+length] for i in range(len(word)))


def _prepare(p: Sequence[int], alternatives: Iterable[Sequence[int]],
             dominance: bool) -> tuple[list[int], list[tuple[F, ...]]]:
    if not p or any(x <= 0 or not isinstance(x, int) for x in p):
        raise ValueError('p must be positive integer masses on true support')
    d = sum(p)
    rows = set()
    for q in alternatives:
        if len(q) != len(p) or any(x < 0 or not isinstance(x, int) for x in q) or sum(q) > d:
            raise ValueError('q must use the same denominator on true support')
        rows.add(tuple(F(y, x) for x, y in zip(p, q)))
    # A row with all ratios < 1 cannot tie or win on a nonempty sample.
    rows = {row for row in rows if max(row) >= 1}
    rr = sorted(rows)
    if dominance:
        # Componentwise domination implies event containment for every n >= 1.
        rr = [a for a in rr if not any(a != b and all(x <= y for x,y in zip(a,b))
                                      for b in rr)]
    if not rr:
        return list(p), []
    # Merge read symbols having exactly the same complete likelihood-ratio signature.
    columns: Counter[tuple[F, ...]] = Counter()
    for j, w in enumerate(p):
        columns[tuple(row[j] for row in rr)] += w
    ordered = sorted(columns, key=lambda col: (-columns[col], col))
    return [columns[col] for col in ordered], [tuple(col[i] for col in ordered)
                                               for i in range(len(rr))]


def strict_error_bounds(p: Sequence[int], alternatives: Iterable[Sequence[int]], n: int,
                        *, node_budget: int | None = None, abs_tol: F = F(0),
                        rel_tol: F = F(0), dominance: bool = True,
                        intersection: bool = False) -> Bounds:
    """Certified probability interval for ANY (or ALL) candidate ties/wins.

    p and q use one integer denominator sum(p); q is restricted to p>0,
    so its mass may sum to less than sum(p). For intersection=True, all
    alternatives must tie/win (including the empty family's vacuous truth).
    The intersection path deliberately disables union-specific domination.
    A finite node_budget counts expanded ambiguous prefix nodes, not leaves.
    An unlimited search returns the exact multinomial probability. The interval
    is monotone under additional expansion, for fixed deterministic ordering.
    """
    if not isinstance(n, int) or n < 0 or (node_budget is not None and node_budget < 0):
        raise ValueError('nonnegative integer sample size and budget required')
    if abs_tol < 0 or rel_tol < 0:
        raise ValueError('nonnegative tolerances required')
    qs = [tuple(q) for q in alternatives]
    # Validate even when n=0; every valid likelihood is 1 for the empty sample.
    weights, rows = _prepare(p, qs, dominance and not intersection)
    if n == 0:
        z = F(int(bool(qs) or intersection))
        return Bounds(z,z,0,0,len(weights),len(qs))
    if intersection and any(max(F(y,x) for x,y in zip(p,q)) < 1 for q in qs):
        return Bounds(F(0),F(0),0,0,len(weights),len(qs))
    if not rows:
        z = F(int(intersection))
        return Bounds(z,z,0,0,len(weights),0)
    m, k = len(weights), len(rows)
    suffix = [0] * (m+1)
    for j in range(m-1,-1,-1):
        suffix[j] = suffix[j+1] + weights[j]
    den = suffix[0] ** n
    minima, maxima = [], []
    for row in rows:
        lo, hi = list(row), list(row)
        for j in range(m-2,-1,-1):
            lo[j] = min(lo[j],lo[j+1])
            hi[j] = max(hi[j],hi[j+1])
        minima.append(lo); maxima.append(hi)
    # State: (column index j, number of reads left r, integer prefix weight,
    #         active (candidate row, likelihood ratio of fixed prefix) pairs).
    heap = []
    serial = count()
    lo_mass = unresolved = expanded = 0

    def classify(j: int, r: int, pref: int, active: tuple[tuple[int,F], ...]) -> None:
        nonlocal lo_mass, unresolved
        mass = pref * suffix[j] ** r  # includes 0**0 = 1
        if not mass:
            return
        unknown = []
        for a, ratio in active:
            if r == 0:
                win, lose = ratio >= 1, ratio < 1
            else:
                win = ratio * minima[a][j] ** r >= 1
                lose = ratio * maxima[a][j] ** r < 1
            if intersection:
                if lose:
                    return
                if not win:
                    unknown.append((a,ratio))
            else:
                if win:
                    lo_mass += mass
                    return
                if not lose:
                    unknown.append((a,ratio))
        if not unknown:
            if intersection:
                lo_mass += mass
            return
        if j == m or r == 0:
            raise AssertionError('a leaf must be classified')
        heappush(heap,(-mass,next(serial),j,r,pref,tuple(unknown)))
        unresolved += mass

    classify(0,n,1,tuple((a,F(1)) for a in range(k)))
    while heap:
        if node_budget is not None and expanded >= node_budget:
            break
        if unresolved * abs_tol.denominator <= den * abs_tol.numerator:
            break
        if unresolved * rel_tol.denominator <= lo_mass * rel_tol.numerator:
            break
        neg_mass, _, j, r, pref, active = heappop(heap)
        unresolved += neg_mass
        expanded += 1
        # All suffix reads equal the final symbol if j == m-1; the extrema
        # would already have classified this state. Hence j+1 <= m-1 here.
        for c in range(r+1):
            branch = pref * comb(r,c) * weights[j] ** c
            changed = tuple((a,ratio*rows[a][j]**c) for a,ratio in active)
            classify(j+1,r-c,branch,changed)
    assert 0 <= lo_mass <= lo_mass + unresolved <= den
    return Bounds(F(lo_mass,den), F(lo_mass+unresolved,den), expanded, len(heap), m, k)


def support_union_probability(p: Sequence[int], supports: Iterable[Iterable[int]], n: int) -> F:
    """Exact probability that all n draws lie in one of the supplied supports.

    Incremental inclusion-exclusion over distinct intersections, with integer
    coefficients; no enumeration of ordered samples or read histograms.
    """
    if not p or any(x <= 0 or not isinstance(x,int) for x in p) or n < 0:
        raise ValueError('invalid p or n')
    ss = {frozenset(s) for s in supports}
    if any(any(not 0 <= j < len(p) for j in s) for s in ss):
        raise ValueError('support coordinate outside alphabet')
    if n == 0:
        return F(bool(ss))
    ss.discard(frozenset())
    maximal = sorted((s for s in ss if not any(s < t for t in ss)),
                     key=lambda s: (-len(s),tuple(sorted(s))))
    coeff: Counter[frozenset[int]] = Counter()
    for s in maximal:
        update = Counter({s:1})
        for t,c in coeff.items():
            if s & t:
                update[s & t] -= c
        coeff.update(update)
        coeff = Counter({t:c for t,c in coeff.items() if c})
    num = sum(c * sum(p[j] for j in t)**n for t,c in coeff.items())
    return F(num,sum(p)**n)


def clean_unit_spectrum_error(p: Sequence[int], alternatives: Iterable[Sequence[int]], n: int) -> F:
    """Special exact solver when every true read type occurs exactly once."""
    if not p or any(x != 1 for x in p):
        raise ValueError('truth spectrum is not unit-count')
    qs = [tuple(q) for q in alternatives]
    _prepare(p,qs,False)  # validate, including q projections
    return support_union_probability(p,([j for j,x in enumerate(q) if x] for q in qs),n)


def coupon_failure(g: int, n: int) -> F:
    """Uniform-start probability of not observing every distinct start."""
    if g < 1 or n < 0:
        raise ValueError('invalid g or n')
    return 1-F(sum((-1)**j * comb(g,j) * (g-j)**n for j in range(g+1)),g**n)


def coverage_failure(g: int, length: int, n: int) -> F:
    """Exact probability that some circular genome site is uncovered."""
    if not 1 <= length <= g or n < 0:
        raise ValueError('invalid lengths or sample size')
    # f[k] counts ordered n-tuples onto k specified distinct starts.
    # recurrence from Stirling numbers: f_n(k)=k*f_{n-1}(k)+k*f_{n-1}(k-1).
    f = [0]*(min(g,n)+1); f[0] = 1
    for i in range(1,n+1):
        for k in range(min(g,i),0,-1):
            f[k] = k*(f[k]+f[k-1])
        f[0] = 0
    success = 0
    for k in range(1,len(f)):
        # positive gap compositions bounded by L, by inclusion-exclusion
        gap = sum((-1)**j * comb(k,j) * comb(g-1-j*length,k-1)
                  for j in range(min(k,(g-k)//length)+1))
        assert (g*gap) % k == 0
        success += (g*gap//k)*f[k]
    return 1-F(success,g**n)


@dataclass(frozen=True)
class GenomeProblem:
    truth: str
    length: int
    epsilon: F
    words: tuple[str, ...]
    p: tuple[int, ...]
    q: tuple[tuple[int, ...], ...]
    candidates: tuple[str, ...]
    complete: bool


def genome_problem(truth: str, length: int, epsilon: F = F(0), *,
                   alphabet: str = DNA, candidates: Iterable[str] | None = None,
                   max_classes: int = 100_000, max_read_types: int = 65_536) -> GenomeProblem:
    """Explicit known-length genome reference problem, exact rational channel.

    Alphabet is DNA for positive noise; a smaller alphabet is allowed in clean
    tests only. Default exhaustive universe is all rotation classes of length G.
    Caps raise rather than silently truncate. Explicit candidates yield a
    shortlist problem (complete=False), unless externally proved exhaustive.
    """
    if not truth or not 1 <= length <= len(truth) or not set(truth) <= set(alphabet):
        raise ValueError('invalid truth/read length/alphabet')
    epsilon = F(epsilon)
    if not 0 <= epsilon <= 1 or (epsilon and set(alphabet) != set(DNA)):
        raise ValueError('symmetric substitution requires full DNA alphabet and epsilon in [0,1]')
    truth = canonical(truth); g = len(truth)
    complete = candidates is None
    source = necklaces(alphabet,g) if complete else iter(candidates)
    gs = []
    seen = {truth}
    for s in source:
        if len(s) != g or not set(s) <= set(alphabet):
            raise ValueError('invalid candidate')
        s = canonical(s)
        if s in seen:
            continue
        if len(gs) >= max_classes:
            raise ValueError('competitor cap exceeded; use a shortlist or raise cap')
        seen.add(s); gs.append(s)
    c = spectrum(truth,length)
    if epsilon == 0:
        words = tuple(sorted(c)); p = tuple(c[w] for w in words)
        qs = tuple(tuple(v[w] for w in words) for v in (spectrum(s,length) for s in gs))
        return GenomeProblem(truth,length,epsilon,words,p,qs,tuple(gs),complete)
    if len(alphabet)**length > max_read_types:
        raise ValueError('noisy read-alphabet cap exceeded')
    all_words = tuple(''.join(w) for w in product(alphabet,repeat=length))
    match = 3*(epsilon.denominator-epsilon.numerator)
    mismatch = epsilon.numerator
    def mass(c: Counter[str],y: str) -> int:
        return sum(v*prod(match if a==b else mismatch for a,b in zip(x,y))
                   for x,v in c.items())
    pairs = [(w,mass(c,w)) for w in all_words]
    words = tuple(w for w,v in pairs if v)
    p = tuple(v for w,v in pairs if v)
    assert sum(p) == g*(3*epsilon.denominator)**length
    qs = tuple(tuple(mass(v,w) for w in words) for v in (spectrum(s,length) for s in gs))
    return GenomeProblem(truth,length,epsilon,words,p,qs,tuple(gs),complete)


def clean_exchange_relaxation(counts: Sequence[int], *, outside: bool = True) -> Iterator[tuple[int,...]]:
    """All one-unit transfers from a positive true integer spectrum.

    With outside=True, one aggregate zero-true-mass destination is allowed.
    The union of these events equals strict-ML failure in the relaxed
    integer-simplex problem (excluding the true count vector, ignoring graph
    constraints). It upper-bounds genome risk ONLY under singleton-fibre
    identifiability; an identical-spectrum wrong genome is otherwise missed.
    """
    if not counts or any(x < 1 or not isinstance(x,int) for x in counts):
        raise ValueError('positive true counts required')
    for i in range(len(counts)):
        for j in range(len(counts)+int(outside)):
            if i == j:
                continue
            row = list(counts); row[i] -= 1
            if j < len(counts):
                row[j] += 1
            yield tuple(row)


def clean_exchange_pair_probability(counts: Sequence[int], donor: int,
                                    receiver: int | None, n: int) -> F:
    """Exact relaxed transfer-event probability using conditional binomials.

    receiver=None represents the aggregate zero-true-probability bucket.
    No graph feasibility is assumed. For a single donor (or c_i=1), the
    event is simply the donor being absent. Otherwise condition on the
    total number of donor/receiver reads and find the exact integer cutoff.
    """
    if not counts or any(x < 1 or not isinstance(x,int) for x in counts) or n < 0:
        raise ValueError('invalid counts or sample size')
    if not 0 <= donor < len(counts) or (receiver is not None and
        (not 0 <= receiver < len(counts) or receiver == donor)):
        raise ValueError('invalid donor/receiver')
    g = sum(counts); a = counts[donor]
    if receiver is None or a == 1:
        return F((g-a)**n,g**n)
    b = counts[receiver]
    other = g-a-b
    # For K readings from these two symbols, solve
    #   (a-1)^k (b+1)^(K-k) >= a^k b^(K-k).
    # The largest permitted donor count k is found by binary search.
    # Sum the multinomial weight, with all other types aggregated.
    num = 0
    for k_total in range(n+1):
        lo, hi = 0, k_total+1
        while hi-lo > 1:
            k = (lo+hi)//2
            if (a-1)**k*(b+1)**(k_total-k) >= a**k*b**(k_total-k):
                lo = k
            else:
                hi = k
        pair_num = sum(comb(k_total,k)*a**k*b**(k_total-k) for k in range(lo+1))
        num += comb(n,k_total)*other**(n-k_total)*pair_num
    return F(num,g**n)


def _ratio_masses(p: Sequence[int], q: Sequence[int]) -> tuple[int,Counter[F]]:
    if (not p or len(p)!=len(q) or any(not isinstance(x,int) or x<=0 for x in p)
        or any(not isinstance(x,int) or x<0 for x in q) or sum(q)>sum(p)):
        raise ValueError('invalid integer laws on true support')
    masses: Counter[F] = Counter()
    for x,y in zip(p,q):
        if y:
            masses[F(y,x)] += x
    return sum(p),masses


def _floor_log(x: F, base: F) -> tuple[int,bool]:
    """floor(log_base(x)), and exact equality, by rational comparisons only."""
    if not (x>0 and base>1):
        raise ValueError('positive argument and base > 1 required')
    if x < 1:
        k, exact = _floor_log(1/x,base)
        return -k-int(not exact), exact
    lo,hi=0,1
    while base**hi<=x:
        lo,hi=hi,2*hi
    while hi-lo>1:
        mid=(lo+hi)//2
        if base**mid<=x:lo=mid
        else:hi=mid
    return lo,base**lo==x


def _packed_score_tail(weights: Counter[int], n: int, threshold: int,
                       denominator: int, max_packed_bits: int) -> int:
    """Exact unnormalized mass of a sum of integer scores >= threshold.

    Kronecker substitution: each polynomial coefficient occupies a block
    of bits wide enough for all n-fold coefficients, hence no carries.
    Modular summation of the high blocks gives the tail without unpacking.
    """
    if n==0:return int(threshold<=0)
    if not weights:return 0
    a,b=min(weights),max(weights)
    mass=sum(weights.values())
    if threshold<=n*a:return mass**n
    if threshold>n*b:return 0
    # Handle two distinct steps without a dense polynomial range.
    if len(weights)==2:
        k=(threshold-n*a+b-a-1)//(b-a)
        term=comb(n,k)*weights[b]**k*weights[a]**(n-k)
        total=term
        for j in range(k,n):
            term=term*(n-j)*weights[b]//((j+1)*weights[a])
            total+=term
        return total
    total=denominator**n
    width=total.bit_length()+1
    if width*(n*(b-a)+1)>max_packed_bits:
        raise ValueError('integer score convolution exceeds max_packed_bits')
    polynomial=sum(v << (width*(s-a)) for s,v in weights.items())
    expanded=polynomial**n
    return (expanded >> (width*(threshold-n*a))) % ((1 << width)-1)


def quantized_pair_bounds(p: Sequence[int], q: Sequence[int], n: int,
                          *, base: F = F(2), resolution: int = 1,
                          max_packed_bits: int = 64_000_000) -> tuple[F,F]:
    """Certified lower/upper pairwise tie-or-win probabilities, no float logs.

    k=floor(M log_base(q/p)), u=ceil(...). Sum k>=0 implies error;
    error implies sum u>=0. Zero-q observations automatically fail the pair.
    Refining resolution by an integer multiple gives nested intervals.
    In a nonaligned rational tie the lower limit need not equal the upper;
    use exact_product_pair_probability or strict_error_bounds for exact ties.
    """
    if n<0 or not isinstance(resolution,int) or resolution<1 or base<=1 or max_packed_bits<1:
        raise ValueError('invalid n, grid or budget')
    d,masses=_ratio_masses(p,q)
    if n==0:return F(1),F(1)
    if not masses or max(masses)<1:return F(0),F(0)
    if max(masses)==1:
        z=F(masses[1]**n,d**n);return z,z
    if min(masses)>=1:
        z=F(sum(masses.values())**n,d**n);return z,z
    lo,hi=Counter(),Counter()
    for ratio,mass in masses.items():
        k,exact=_floor_log(ratio**resolution,base)
        lo[k]+=mass;hi[k+int(not exact)]+=mass
    den=d**n
    a=_packed_score_tail(lo,n,0,d,max_packed_bits)
    b=_packed_score_tail(hi,n,0,d,max_packed_bits)
    assert 0<=a<=b<=den
    return F(a,den),F(b,den)


def exact_lattice_pair_probability(p: Sequence[int], q: Sequence[int], n: int,
                                   *, base: F | None = None,
                                   max_packed_bits: int = 64_000_000) -> F | None:
    """Exact if all positive ratios lie in a verified affine rational lattice.

    Write ratios as a*b^k with integer k; one checks a^n*b^K>=1 exactly.
    The default base is the ratio of the smallest two distinct ratios. This
    recognizes all binary-score problems but may miss a finer lattice span.
    A caller may supply another rational b>1. Return None if not recognized.
    """
    if n<0:raise ValueError('invalid n')
    d,masses=_ratio_masses(p,q)
    if n==0:return F(1)
    if not masses or max(masses)<1:return F(0)
    if max(masses)==1:return F(masses[1]**n,d**n)
    if min(masses)>=1:return F(sum(masses.values())**n,d**n)
    rs=sorted(masses);a=rs[0]
    if base is None:base=rs[1]/a
    if base<=1:raise ValueError('base must be >1')
    scores=Counter()
    for r in rs:
        k,exact=_floor_log(r/a,base)
        if not exact:return None
        scores[k]+=masses[r]
    k,exact=_floor_log((1/a)**n,base)
    return F(_packed_score_tail(scores,n,k+int(not exact),d,max_packed_bits),d**n)


def exact_product_pair_probability(p: Sequence[int], q: Sequence[int], n: int,
                                   *, max_states: int = 100_000,
                                   tie_only: bool = False) -> F:
    """Exact pair risk or exact tie mass using a multiplicative-score DP.

    At step i combine all paths having equal rational product. This can be
    much smaller than the histogram tree when ratios share prime factors.
    The explicit cap raises rather than returning an uncertified approximation.
    """
    if n<0 or max_states<1:raise ValueError('invalid sample size or state cap')
    d,masses=_ratio_masses(p,q)
    states={F(1):1}
    for _ in range(n):
        new: Counter[F] = Counter()
        for old,weight in states.items():
            for r,m in masses.items():
                new[old*r]+=weight*m
                if len(new)>max_states:
                    raise ValueError('multiplicative score state cap exceeded')
        states=new
    num=states.get(F(1),0) if tie_only else sum(v for r,v in states.items() if r>=1)
    return F(num,d**n)


def _root_round_up(num: int, den: int, degree: int) -> int:
    if degree==1:
        return (num+den-1)//den
    if degree==2:
        lo=isqrt(num//den)
    else:
        lo=0;hi=1 << ((max(1,(num//den).bit_length())+degree-1)//degree)
        while hi**degree*den<=num:hi*=2
        while hi-lo>1:
            mid=(lo+hi)//2
            if mid**degree*den<=num:lo=mid
            else:hi=mid
    return lo+int(lo**degree*den!=num)


def certified_moment_upper(p: Sequence[int], q: Sequence[int], n: int,
                           tilt: F, *, bits: int = 64) -> F:
    """Rational upper bound M(t)^n using exact root rounding.

    tilt=0 denotes the common-support right limit. At positive t=a/b,
    upper-round each ratio power at precision 2^-bits by integer arithmetic.
    The certificate is valid even if t was selected by floating heuristics.
    """
    if n<0 or tilt<0 or bits<1:raise ValueError('invalid n, tilt or precision')
    d,masses=_ratio_masses(p,q)
    if n==0:return F(1)
    if not masses or max(masses)<1:return F(0)
    if max(masses)==1:return F(masses[1]**n,d**n)
    if tilt==0:return F(sum(masses.values())**n,d**n)
    a,b=tilt.numerator,tilt.denominator
    scale=1<<bits
    total=sum(w*_root_round_up(r.numerator**a << (bits*b), r.denominator**a, b)
              for r,w in masses.items())
    return min(F(1),F(total,d*scale)**n)


def pair_chernoff_upper(p: Sequence[int], q: Sequence[int], n: int,
                         *, bits: int = 64, tilt_denominator: int = 64,
                         max_tilt: int = 32) -> F:
    """Numerically choose a rational tilt, certify the resulting moment exactly.

    This is an upper bound, not a certified computation of the true infimum.
    Include t=0,1/2,1 and both neighboring grid points of the heuristic optimum.
    """
    import math
    if tilt_denominator<1 or max_tilt<1:raise ValueError('invalid tilt grid')
    _,masses=_ratio_masses(p,q)
    if n==0:return F(1)
    if not masses or max(masses)<=1:
        return certified_moment_upper(p,q,n,F(0),bits=bits)
    logs=[(math.log(w),math.log(r.numerator)-math.log(r.denominator))
          for r,w in masses.items()]
    def slope(t):
        z=[a+t*b for a,b in logs];m=max(z)
        return sum(math.exp(v-m)*b for v,(_,b) in zip(z,logs))
    lo,hi=0.,float(max_tilt)
    if slope(lo)>=0:hi=0.
    elif slope(hi)<0:lo=hi
    else:
        for _ in range(60):
            m=(lo+hi)/2
            if slope(m)<0:lo=m
            else:hi=m
    k=max(0,min(max_tilt*tilt_denominator,int(lo*tilt_denominator)))
    tilts={F(0),F(1,2),F(1),F(k,tilt_denominator),F(k+1,tilt_denominator)}
    return min(certified_moment_upper(p,q,n,t,bits=bits) for t in tilts)


def joint_moment_upper(p: Sequence[int], alternatives: Sequence[Sequence[int]], n: int,
                       tilts: Sequence[F], *, bits: int = 48) -> F:
    """Certified multivariate Markov upper bound for ALL candidate events.

    Restrict to positive common support (necessary for a true-positive
    likelihood to be tied/beaten). Even zero tilts may exploit that restriction.
    """
    if n<0 or bits<1 or len(tilts)!=len(alternatives) or any(t<0 for t in tilts):
        raise ValueError('invalid n, precision or joint tilt')
    for q in alternatives:_ratio_masses(p,q)
    if n==0 or not alternatives:return F(1)
    d=sum(p); degree=lcm(*(t.denominator for t in tilts));total=0
    exponents=[int(t*degree) for t in tilts]
    for j,w in enumerate(p):
        if any(q[j]==0 for q in alternatives):continue
        r=prod((F(q[j],w)**a for q,a in zip(alternatives,exponents)),start=F(1))
        total+=w*_root_round_up(r.numerator << (bits*degree),r.denominator,degree)
    return min(F(1),F(total,d*(1<<bits))**n)


@dataclass(frozen=True)
class PairwiseFamilyBounds:
    lower: F
    upper: F
    competitors: int
    refined: int
    intersections: int
    pairwise_lower: F
    pairwise_upper: F


def pairwise_family_bounds(p: Sequence[int], alternatives: Iterable[Sequence[int]], n: int,
                           *, refine_pairs: int = 16, pair_budget: int = 100,
                           intersection_candidates: int = 6, intersection_budget: int = 100,
                           resolution: int = 8, max_packed_bits: int = 8_000_000,
                           bits: int = 48, dominance: bool = True) -> PairwiseFamilyBounds:
    """Overlap-aware certified finite-family interval using pair computations.

    All pair events first get a favorable-mass lower bound and certified
    Hellinger upper bound. Refine the most dangerous by exact lattice scores,
    rational Chernoff, quantized convolution and a bounded exact prefix tree.
    For a short list of largest remaining pair probabilities, use certified
    intersections to improve lower (Bonferroni) and upper (Hunter forest).
    A shortlist of competitors is not the complete-genome upper bound.
    """
    if (n<0 or min(refine_pairs,pair_budget,intersection_candidates,intersection_budget)<0
        or resolution<1 or intersection_candidates>12):
        raise ValueError('invalid budget; at most 12 intersection candidates')
    qs=[tuple(q) for q in alternatives]
    weights,rows=_prepare(p,qs,dominance)
    if n==0 or not rows:
        z=F(int(n==0 and bool(qs)))
        return PairwiseFamilyBounds(z,z,len(rows),0,0,z,z)
    # Preserve exactly the event after signature aggregation and domination.
    p=weights
    qs=[]
    for row in rows:
        vals=[w*r for w,r in zip(p,row)]
        assert all(v.denominator==1 for v in vals)
        qs.append(tuple(int(v) for v in vals))
    d=sum(p)
    lower=[];upper=[]
    for q in qs:
        lower.append(F(sum(x for x,y in zip(p,q) if y>=x)**n,d**n))
        upper.append(min(certified_moment_upper(p,q,n,F(1,2),bits=bits),
                         certified_moment_upper(p,q,n,F(0),bits=bits)))
    if max(lower)==1:
        return PairwiseFamilyBounds(F(1),F(1),len(qs),0,0,F(1),F(1))
    order=sorted(range(len(qs)),key=lambda i:(-upper[i],i))
    for i in order[:refine_pairs]:
        if lower[i]==upper[i]:continue
        q=qs[i]
        try:
            exact=exact_lattice_pair_probability(p,q,n,max_packed_bits=max_packed_bits)
        except ValueError:
            exact=None
        if exact is not None:
            lower[i]=upper[i]=exact;continue
        upper[i]=min(upper[i],pair_chernoff_upper(p,q,n,bits=bits))
        try:
            a,b=quantized_pair_bounds(p,q,n,resolution=resolution,max_packed_bits=max_packed_bits)
            lower[i]=max(lower[i],a);upper[i]=min(upper[i],b)
        except ValueError:
            pass
        if lower[i]<upper[i] and pair_budget:
            z=strict_error_bounds(p,[q],n,node_budget=pair_budget,dominance=False)
            lower[i]=max(lower[i],z.lower);upper[i]=min(upper[i],z.upper)
        assert lower[i]<=upper[i]
    lo=max(lower);hi=min(F(1),sum(upper))
    initial_lo,initial_hi=lo,hi
    top=sorted(range(len(qs)),key=lambda i:(-upper[i],i))[:intersection_candidates]
    il,iu={},{}
    for x,i in enumerate(top):
        for j in top[x+1:]:
            key=tuple(sorted((i,j)))
            both=[qs[i],qs[j]]
            a=F(sum(w for k,w in enumerate(p) if all(q[k]>=w for q in both))**n,d**n)
            b=min(upper[i],upper[j])
            for t,s in [(F(1,2),F(1,2)),(F(1,4),F(1,4)),(F(1,4),F(1,2)),(F(1,2),F(1,4))]:
                b=min(b,joint_moment_upper(p,both,n,[t,s],bits=bits))
            if intersection_budget and a<b:
                z=strict_error_bounds(p,both,n,node_budget=intersection_budget,intersection=True)
                a=max(a,z.lower);b=min(b,z.upper)
            assert a<=b
            il[key],iu[key]=a,b
    # Strongest second-order Bonferroni lower over the short list's subsets.
    for mask in range(1,1<<len(top)):
        ids=[i for j,i in enumerate(top) if mask>>j&1]
        v=sum((lower[i] for i in ids),F(0))-sum((iu[tuple(sorted((i,j)))]
              for k,i in enumerate(ids) for j in ids[k+1:]),F(0))
        lo=max(lo,v)
    # Maximum-weight forest using known lower intersection bounds. Root each
    # tree, order parent before child; union increment <= P(A_i)-P(A_i∩parent).
    parent={i:i for i in top}
    def root(i):
        while i!=parent[i]:
            parent[i]=parent[parent[i]];i=parent[i]
        return i
    subtract=F(0)
    for (i,j),v in sorted(il.items(),key=lambda kv:-kv[1]):
        a,b=root(i),root(j)
        if a!=b:parent[a]=b;subtract+=v
    hi=min(hi,sum(upper)-subtract)
    assert 0<=lo<=hi<=1
    return PairwiseFamilyBounds(lo,hi,len(qs),min(refine_pairs,len(qs)),len(il),initial_lo,initial_hi)
