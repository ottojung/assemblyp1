"""Finite scan of the rigid spacing families after the marker permutation lemma."""

from itertools import product, combinations
from random import Random
from verify_506_x10_o3_rotation_spectrum import spectrum, prefix

def bitword(x):
    return sum(a<<i for i,a in enumerate(x))

def lag_count(x, n, i):
    return (x & ((x >> i) | (x << (n-i)))).bit_count()

def min_period(x):
    return next(i for i in range(1,len(x)+1) if x[i:]+x[:i]==x)

def distinct_markers(s,w,L,c):
    n=len(s)
    m=len(w)
    ss=s+s
    ww=w+w
    for r in (1,2,3):
        for v in combinations(range(1,19*L//20+1),r-1):
            offsets=(0,*v)
            occ={}
            for i in range(m):
                pattern=tuple(ww[i+j] for j in offsets)
                occ.setdefault(pattern,[]).append(i)
            for pat, anchors in occ.items():
                if len(anchors)!=1:
                    continue
                start=anchors[0]
                ms=[i for i in range(n) if all(ss[i+j]==label for j,label in zip(offsets,pat))]
                if len(ms)==c and all(ss[i:i+m]==ww[start:start+m] for i in ms):
                    return offsets,pat,ms
    return None

def case(p, G, c, single_gap, counts):
    d=len(p)
    m=d+G
    q=min_period(p)
    Lmin=max(5*m//6+1,(20*G+18)//19,2)
    Lmax=min(m,G+q)
    if Lmax<Lmin or m%q==0:
        return
    w=prefix(p,m)
    P=prefix(p,G)
    if single_gap:
        E=c-1
        s=p*(c-1)+w+P*E
    else:
        if G%(c-1):
            return
        E=G//(c-1)
        z=P[:E]
        if z*(c-1)!= P:
            return
        s=p+(w+z)*(c-1)
    t=w*c
    n=len(t)
    assert len(s)==n and sum(s)==sum(t)
    a,b=bitword(s),bitword(t)
    for lag in range(1,Lmax):
        if lag_count(a,n,lag)!=lag_count(b,n,lag):
            Lmax=lag
            break
    counts['tested']+=1
    if Lmax<Lmin:
        return
    counts['lag-valid']+=1
    if spectrum(s,Lmax)==spectrum(t,Lmax):
        return
    counts['bad-spectrum']+=1
    found=distinct_markers(s,w,Lmax,c)
    if found:
        counts['marked']+=1
        print('MARKED',d,G,c,single_gap,Lmax,p,found, flush=True)
    elif counts['bad-spectrum']<=8:
        print('BAD',d,G,c,single_gap,Lmax,p, flush=True)

def checked_first_difference():
    """Cross-check the one-overlap formula on four-letter periodic words."""
    from math import lcm

    rng = Random(517)
    checks = 0
    for _ in range(4000):
        copies = rng.randrange(2, 8)
        E = rng.randrange(1, 7)
        G = copies * E
        d = rng.randrange(G, G + 30)
        gap = tuple(rng.randrange(4) for _ in range(E))
        period = gap * copies + tuple(rng.randrange(4) for _ in range(d - G))
        m = d + G
        w = prefix(period, m)
        candidate = period + (w + gap) * copies
        target = w * (copies + 1)
        common_period = lcm(d, E)
        mismatch = lambda i: period[i % d] != gap[i % E]
        left = next((i for i in range(1, common_period + 1) if mismatch(-i)), None)
        right = next((i for i in range(common_period) if mismatch(i)), None)
        expected = left + right if left is not None else m
        observed = next((s for s in range(1, m)
                         if set_pair_counts(candidate, s) != set_pair_counts(target, s)), m)
        assert observed == min(expected, m), (period, gap, copies)
        width = min(expected, m)
        assert spectrum(candidate, width) == spectrum(target, width)
        if expected < m:
            assert spectrum(candidate, width + 1) != spectrum(target, width + 1)
        checks += 1
    print(f"{checks} four-letter first-difference checks passed")


def set_pair_counts(word, lag):
    from collections import Counter

    return Counter(zip(word, word[lag:] + word[:lag]))


def main():
    counts=dict.fromkeys(('tested','lag-valid','bad-spectrum','marked'),0)
    for d in range(1,12):
        for p in product((0,1),repeat=d):
            for G in range(1,2*d+1):
                for c in range(3,7):
                    for single_gap in (True, False):
                        case(p, G, c, single_gap, counts)
        print('d',d,counts,flush=True)
    rng=Random(506)
    for _ in range(8000):
        d=rng.randrange(3,31)
        p=tuple(rng.randrange(2) for _ in range(d))
        G=rng.randrange(1,3*d)
        c=rng.randrange(3,10)
        for single_gap in (True, False):
            case(p, G, c, single_gap, counts)
    print('total',counts,flush=True)
if __name__ == "__main__":
    main()
    checked_first_difference()
