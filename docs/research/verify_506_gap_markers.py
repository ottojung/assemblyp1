"""Exact bounded checks for the gap-elimination marker candidate."""
from itertools import product, combinations
from fractions import Fraction as F
from collections import Counter

def patterns(L):
    s=9*L//10
    for r in range(1,4):
        for ds in combinations(range(1,s+1),r-1):
            off=(0,)+ds
            for letters in product(range(4),repeat=r):
                yield off,letters

def matching(w,p):
    ds,letters=p
    return [j for j in range(len(w)) if all(w[(j+d)%len(w)]==a for d,a in zip(ds,letters))]

def placement(h,L,offsets):
    # Constant-size interval construction, independently cross-checked.
    k=h-L
    intervals=[]
    for x in offsets:
        a=(L-x)%h
        b=a+k
        if b<=h: intervals.append((a,b))
        else: intervals.extend(((a,h),(0,b-h)))
    t=0
    for a,b in sorted(intervals):
        if a>t: break
        t=max(t,b)
    assert t<h
    assert all((t+x)%h<L for x in offsets)
    return t

def check_gap():
    cases=0
    for L in range(2,181):
        for h in range(L,(4*L-1)//3+1):
            for c in range(h+1):
                p=F(c,h)
                for z in (p-F(1,16*L),p,p+F(1,16*L)):
                    assert (F(11,16*L)<=z<=F(5,4*L))==(c==1)
                    cases+=1
            q=L-(9*L//10)
            assert q>=F(L,10)
            R=8; V=90*R*R+100
            assert F(9*R*R,q)+F(1,q*q)<=F(V,L)
            assert F(1,16*L*L)<F(1,8*h*h)
            for z in (F(1,h)-F(1,16*L*L), F(1,h)+F(1,16*L*L)):
                assert round(1/z)==h
    return cases

def check_halving():
    cases=0
    for k in range(2,11):
        cap=(k+1)//2
        for labels in product(range(4),repeat=k):
            # 0 bad fail, 1 bad pass, 2 good fail, 3 good pass
            passing=[x for x in labels if x%2]
            if 3 in passing and passing.count(1)<cap:
                assert 3 in passing[:cap]
                cases+=1
    return cases

def check_sparse_and_oracle():
    cases=0; sparse=0; placement_cases=0
    for h in range(2,11):
        for L in range(2,h+1):
            if 3*h>=4*L: continue
            # Test all binary words and all quaternary sparse words (<=3 defects).
            words=set(product(range(2),repeat=h))
            for r in range(1,min(3,h)+1):
                for idx in combinations(range(h),r):
                    for a in product((1,2,3),repeat=r):
                        w=[0]*h
                        for i,x in zip(idx,a): w[i]=x
                        words.add(tuple(w))
            for w in words:
                if len({w[i:]+w[:i] for i in range(h)})!=h: continue
                # Scan only observed letter tuples; all other marker arms have zero count.
                found=None
                s=9*L//10
                for r in range(1,4):
                    for ds in combinations(range(1,s+1),r-1):
                        offsets=(0,)+ds
                        counts=Counter(tuple(w[(j+d)%h] for d in offsets) for j in range(h))
                        a=next((a for a,c in counts.items() if c==1),None)
                        if a is not None:
                            found=(offsets,a)
                            break
                    if found: break
                is_sparse=h-max(Counter(w).values())<=3
                if is_sparse:
                    assert found is not None
                    sparse+=1
                if not found: continue
                x0,=matching(w,found)
                ds,a=found
                out=[]
                for x in range(h):
                    if x in ds:
                        out.append(a[ds.index(x)])
                        continue
                    off=ds+(x,)
                    t=placement(h,L,off)
                    counts=[len(matching(w,(off,a+(v,)))) for v in range(4)]
                    assert sorted(counts)==[0,0,0,1]
                    out.append(counts.index(1))
                    # Count is unchanged by translation.
                    assert len(matching(w,(tuple((v+t)%h for v in off),a+(out[-1],))))==1
                    placement_cases+=1
                assert tuple(out)==w[x0:]+w[:x0]
                cases+=1
    return sparse,cases,placement_cases

def check_overlap():
    cases=0
    for L in range(2,41):
        s=9*L//10
        for r in range(1,4):
            for ds in combinations(range(1,s+1),r-1):
                off=(0,)+ds
                q=L-off[-1]
                diff={a-b for a in off for b in off}
                assert len(diff)<=r*r
                for j in (0,q//2,q-1):
                    assert sum(0<=j+x<q for x in diff)<=r*r
                cases+=1
    return cases

def channel(a,y): return F(19,20) if a==y else F(1,60)
def inverse(a,y): return F(59,56) if a==y else F(-1,56)

def check_exact_channel():
    cases=0
    for r in range(1,5):
        for clean in product(range(2),repeat=r):
            for a in product(range(2),repeat=r):
                z=F(0)
                for y in product(range(4),repeat=r):
                    term=F(1)
                    for c,x,b in zip(clean,y,a): term*=channel(c,x)*inverse(b,x)
                    z+=term
                assert z==int(clean==a)
                cases+=1
    return cases

if __name__=='__main__':
    print('gap and rounding cases:',check_gap(),flush=True)
    print('deterministic halving survival cases:',check_halving(),flush=True)
    print('sparse, oracle reconstruction, placement cases:',check_sparse_and_oracle(),flush=True)
    print('overlap cases:',check_overlap(),flush=True)
    print('exact inverse cases:',check_exact_channel(),flush=True)
