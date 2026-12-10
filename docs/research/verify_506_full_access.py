#!/usr/bin/env python3
"""Exact bounded checks for the genuine-reference adaptive probe bound."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random
K=tuple(tuple(F(19,20) if x==y else F(1,60) for y in range(4)) for x in range(4))
R=tuple(K[1][y]/K[0][y] for y in range(4))
Z=tuple(x-1 for x in R)
rho=min(R)
zmax=max(map(abs,Z))
v=sum(K[0][y]*Z[y]**2 for y in range(4))
U=2+2*zmax
C=v/rho*(4*U**2*zmax**4/rho**8+16*zmax**2/rho**4)

def dist(i,j,L): return min((i-j)%L,(j-i)%L)
def predictive(T,ys,defects):
    w=[prod(K[int(i in p)][y] for i,y in zip(T,ys)) for p in defects]
    return tuple(sum(weight*K[int(0 in p)][y] for p,weight in zip(defects,w))/sum(w)
                 for y in range(4))


def marginal_density(mask, values, defects):
    return sum(
        prod(R[y] for i, y in zip(mask, values) if i in pair)
        for pair in defects
    ) / F(len(defects))


def check_fixed_masks(length, truths, reference):
    middle = length // 2
    masks = ((), (0,), (0, middle), (0, 1, middle), (0, 1, middle, length - 1))
    pair_weight = F(2, length - 1)
    for mask in masks:
        pairs = list(combinations(mask, 2))
        norm = F(0)
        chi_squared = F(0)
        for values in product(range(4), repeat=len(mask)):
            base_mass = prod(K[0][y] for y in values)
            reference_density = marginal_density(mask, values, reference)
            squared_difference = sum(
                (marginal_density(mask, values, defects) - reference_density)**2
                for defects in truths.values()
            )
            norm += base_mass * squared_difference
            chi_squared += base_mass * squared_difference / reference_density
        coefficient_norm = sum(
            (int(dist(i, j, length) == d) - pair_weight)**2
            for i, j in pairs
            for d in truths
        )
        assert norm == v**2 * coefficient_norm / length**2
        assert chi_squared <= v**2 * len(pairs) / (rho**2 * length**2)
    return len(masks)


def check_interleaving(truths, reference):
    """Compare adaptive transcript probabilities to direct two-read enumeration."""
    def next_probe(trace):
        if len(trace) == 0:
            return 0, 0
        if len(trace) == 1:
            return 1, (1 if trace[-1][2] == 0 else 3)
        if len(trace) == 2:
            return 0, (2 if trace[-1][2] < 2 else 3)
        if len(trace) == 3 and trace[-1][2] < 3:
            return 1, 4
        return None

    checked = 0
    for spacing, mixture in [(None, reference), *truths.items()]:
        latent_pairs = list(product(mixture, repeat=2))

        def joint(trace):
            return sum(
                prod(K[int(i in latent[read])][y] for read, i, y in trace)
                for latent in latent_pairs
            ) / F(len(latent_pairs))

        def coefficient(i, j):
            return F(1, 2) if spacing is None else F(dist(i, j, 5) == spacing)

        agenda = [()]
        leaf_mass = F(0)
        while agenda:
            trace = agenda.pop()
            mass = joint(trace)
            probe = next_probe(trace)
            if probe is None:
                leaf_mass += mass
                continue
            read, position = probe
            observed = {i: Z[y] for index, i, y in trace if index == read}
            pair_sum = sum(coefficient(i, j) * observed[i] * observed[j]
                           for i, j in combinations(observed, 2))
            density = 1 + F(2, 5) * sum(observed.values()) + F(1, 5) * pair_sum
            new_pairs = sum(coefficient(position, i) * value
                            for i, value in observed.items())
            for y in range(4):
                child = trace + ((read, position, y),)
                prediction = K[0][y] * (1 + (2 + new_pairs) * Z[y] / (5 * density))
                assert joint(child) / mass == prediction
                agenda.append(child)
            checked += 1
        assert leaf_mass == 1
    return checked


rng=Random(506)
count=0
conds=0
fixed_masks = 0
interleaved = 0
for L in range(5,10):
    ds=range(1,(L-1)//2+1)
    allpairs=list(combinations(range(L),2))
    truth={d: [frozenset((x,(x+d)%L)) for x in range(L)] for d in ds}
    fixed_masks += check_fixed_masks(L, truth, allpairs)
    if L == 5:
        interleaved = check_interleaving(truth, allpairs)
    cases=[]
    for s in range(min(2,L-1)+1):
        for T in combinations(range(1,L),s):
            cases.extend((T,ys) for ys in product(range(4),repeat=s))
    # Include every size, particularly > L/2 and the last unread symbol.
    for s in range(3,L):
        for _ in range(20):
            T=tuple(sorted(rng.sample(range(1,L),s)))
            ys=tuple(rng.randrange(4) for _ in T)
            cases.append((T,ys))
        cases.extend((tuple(range(1,s+1)),tuple([y]*s)) for y in range(4))
    for T,ys in cases:
        s=len(T); zz=[Z[y] for y in ys]
        A=1+F(2,L)*sum(zz)
        pairs=list(combinations(range(s),2))
        Fs=F(2,L-1)*sum(zz[i]*zz[j] for i,j in pairs)
        Hs=F(2,L-1)*sum(zz)
        Bs=A+Fs/L
        assert Bs>=rho**2
        pstar=tuple(K[0][y]*(Bs+F(1,L)*(2+Hs)*Z[y])/Bs for y in range(4))
        assert pstar==predictive(T,ys,allpairs)
        fd={d:sum((zz[i]*zz[j] for i,j in pairs if dist(T[i],T[j],L)==d),F(0)) for d in ds}
        hd={d:sum((zz[i] for i in range(s) if dist(0,T[i],L)==d),F(0)) for d in ds}
        assert sum((h-Hs)**2 for h in hd.values())<=8*s*zmax**2
        assert sum((f-Fs)**2 for f in fd.values())<=2*s**3*zmax**4
        chi=F(0)
        for d in ds:
            B=A+fd[d]/L
            assert B>=rho**2
            p=tuple(K[0][y]*(B+F(1,L)*(2+hd[d])*Z[y])/B for y in range(4))
            assert p==predictive(T,ys,truth[d])
            assert all(p[y]>=rho*K[0][y] for y in range(4))
            chi+=sum((a-b)**2/b for a,b in zip(pstar,p))
            conds+=1
        assert chi<=C*s/L**2
        count+=1
print(f"exact full-access checks: {count} local transcripts; {conds} true posterior-predictive laws")
print(f"exact fixed-mask checks: {fixed_masks} forward chi-square comparisons")
print(f"exact interleaved checks: {interleaved} adaptive transcript transitions")
print(f"C_full={C}")
