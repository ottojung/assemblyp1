#!/usr/bin/env python3
"""Exact-arithmetic reference/checker for the variance-guided #506 generator.

This implements the per-proposed-length generation step, not the minimax
prefix selector. It uses histograms of noisy samples, rational inverse
statistics and median-of-means; the tests also use population oracles to
check the deterministic integer peeling and conditional-moment algebra.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

ALPH = "ACGT"

def channel(x, y, e):
    return 1-e if x == y else e/3

def singleton(a, e):
    lam = 1-4*e/3
    return tuple((int(y == a)-e/3)/lam for y in ALPH)

def contrasts(active, e):
    active = sorted(active)
    if len(active) == 2:
        a, b = active
        lam = 1-4*e/3
        za = tuple((1+(int(y == a)-int(y == b))/lam)/2 for y in ALPH)
        return {a: za, b: tuple(1-z for z in za)}
    return {a: singleton(a, e) for a in active}

def moments(z, e):
    means = {x: sum(channel(x,y,e)*z[i] for i,y in enumerate(ALPH))
             for x in ALPH}
    seconds = {x: sum(channel(x,y,e)*z[i]**2 for i,y in enumerate(ALPH))
               for x in ALPH}
    return means, seconds

def choose_isolator(parent, remaining, e, alpha, stats):
    """Choose a product that is 1 on one remaining parent and 0 on all others."""
    h = sum(parent.values())
    active = sorted(remaining)
    clean = {x: F(1) for x in parent}
    sq = {x: F(1) for x in parent}
    total = F(1)
    terms = []
    num, den = alpha.numerator, alpha.denominator
    initial = len(active)
    while len(active) > 1:
        i = next(i for i in range(len(active[0]))
                 if len({x[i] for x in active}) > 1)
        options = contrasts({x[i] for x in active}, e)
        chosen = None
        for a, z in sorted(options.items()):
            m, v = moments(z, e)
            group = [x for x in active if x[i] == a]
            ms = sum(parent[x]*sq[x]*v[x[i]] for x in parent)/h
            if ms**den * len(group)**num <= total**den * len(active)**num:
                chosen = (z, m, v, group, ms)
                break
        assert chosen is not None, (parent, active, e, alpha, total)
        z, m, v, active, total = chosen
        terms.append((i,z))
        clean = {x: clean[x]*m[x[i]] for x in parent}
        sq = {x: sq[x]*v[x[i]] for x in parent}
    xstar = active[0]
    assert all(clean[x] == int(x == xstar) for x in remaining)
    assert total**den <= initial**num
    stats["isolations"] += 1
    stats["max_depth"] = max(stats["max_depth"], len(terms))
    if terms:
        stats["nonempty"] += 1
    return xstar, terms, clean

def recover(h, l, e, alpha, mean, stats):
    """Recover integer spectrum; None on invalid attempted length."""
    if h < l:
        return None
    parent = {"": h}
    for j in range(l):
        left = set(parent)
        result = {}
        while left:
            x, terms, clean = choose_isolator(parent, left, e, alpha, stats)
            for a in ALPH:
                z = singleton(a, e)
                mu = mean(terms+[(j,z)])
                known = sum(clean[y[:-1]]*k for y,k in result.items() if y[-1] == a)
                count = round(h*mu - known)
                stats["queries"] += 1
                if count < 0 or count > parent[x]:
                    return None
                if count:
                    result[x+a] = count
            if sum(result.get(x+a,0) for a in ALPH) != parent[x]:
                return None
            left.remove(x)
        if sum(result.values()) != h or len(result) > h:
            return None
        parent = result
    return parent

def population_mean(truth, e):
    h = sum(truth.values())
    def mean(terms):
        mm = [(i,moments(z,e)[0]) for i,z in terms]
        return sum(c*prod(m[x[i]] for i,m in mm) for x,c in truth.items())/h
    return mean

def explicit_law(truth, e):
    h = sum(truth.values())
    l = len(next(iter(truth)))
    return {"".join(y): sum(c*prod(channel(a,b,e) for a,b in zip(x,y))
                             for x,c in truth.items())/h
            for y in product(ALPH,repeat=l)}

def hist_mean(hists):
    """Median over equal-size or unequal-size independent blocks."""
    def mean(terms):
        coeff = {}
        for hist in hists:
            for y in hist:
                if y not in coeff:
                    coeff[y] = prod(z[ALPH.index(y[i])] for i,z in terms)
        means = sorted(sum(c*coeff[y] for y,c in hist.items())/sum(hist.values())
                       for hist in hists)
        return means[len(means)//2]
    return mean

def spec(s,l):
    return dict(Counter((s+s)[i:i+l] for i in range(len(s))))

def exact_tests():
    rng = Random(506)
    stats = Counter()
    cases = 0
    # At eps=1/2, alpha=5/6 is strictly in the new regime.
    for e, alpha in [(F(1,2), F(5,6)), (F(13,25), F(999,1000)),
                     (F(1,4), F(1,10)), (F(0), F(1,10))]:
        # Verify conditional moments pointwise, including inactive letters.
        lam = 1-4*e/3
        v = 1+e*(1-e)/lam**2
        u = (e/3)*(1-e/3)/lam**2
        q2 = F(1,4)+(1-2*e/3)/(4*lam**2)
        for a in ALPH:
            m, s = moments(singleton(a,e),e)
            assert all(m[x] == int(x == a) and s[x] == (v if x==a else u)
                       for x in ALPH)
        for active in ["AC", "AGT", ALPH]:
            opts = contrasts(active, e)
            bound = 2*q2 if len(active)==2 else v+(len(active)-1)*u
            assert all(sum(moments(z,e)[1][x] for z in opts.values()) <= bound
                       for x in ALPH)
        for _ in range(60):
            h = rng.randrange(2,17)
            l = rng.randrange(2,min(h,8)+1)
            # General sparse integer distributions, not only realizable genomes.
            truth = dict(Counter("".join(rng.choices(ALPH,k=l)) for _ in range(h)))
            assert recover(h,l,e,alpha,population_mean(truth,e),stats) == truth
            cases += 1
        for _ in range(30):
            h = rng.randrange(2,17)
            l = rng.randrange(2,h+1)
            truth = spec("".join(rng.choices(ALPH,k=h)),l)
            assert recover(h,l,e,alpha,population_mean(truth,e),stats) == truth
            cases += 1
    print("EXACT conditional-moment/peeling cases",cases,"stats",dict(stats))
    # Explicit full noisy tensor laws; check means via independent summation.
    for s,l in [("AAAC",2),("ACGTAC",3),("AACAAG",4),("AACCGGTT",3)]:
        truth = spec(s,l)
        e=F(1,2); alpha=F(5,6)
        q=explicit_law(truth,e)
        assert sum(q.values())==1
        den=1
        from math import lcm
        for a in q.values():
            den=lcm(den,a.denominator)
        hist={y:int(p*den) for y,p in q.items()}
        assert recover(len(s),l,e,alpha,hist_mean([hist]),stats)==truth
    print("EXPLICIT tensor cases 4 PASS")

def empirical_tests():
    rng=Random(20261207)
    stats=Counter()
    e=F(1,2); alpha=F(5,6)
    # Actual iid noisy sampling, histogrammed in independent blocks.
    for s,l in [("AAAC",2),("ACGTAC",3),("AACAAG",4),("AACCGGTT",3)]:
        truth=spec(s,l)
        q=explicit_law(truth,e)
        ys=list(q)
        weights=list(map(float,q.values()))
        hists=[Counter(rng.choices(ys,weights=weights,k=2048)) for _ in range(19)]
        got=recover(len(s),l,e,alpha,hist_mean(hists),stats)
        assert got==truth,(s,l,got,truth)
        print("EMPIRICAL",s,l,"n",19*2048,"PASS",flush=True)
    print("ALL CHECKS PASS",dict(stats))

if __name__=="__main__":
    exact_tests()
    empirical_tests()
