"""Finite exact checks for the block-histogram compression bound."""
from collections import Counter,defaultdict
from itertools import combinations,product
from fractions import Fraction as F
from random import Random
from math import prod

rho=F(1,57)
v=F(45472,855)
Z=(-56,3192,0,0) # 57*(K_C/K_A-1)
p0=(57,1,1,1) # reference probabilities with denominator 60

def partitions(n):
    a=[0]*n
    def go(i,m):
        if i==n:
            yield tuple(a)
            return
        for j in range(m+2):
            a[i]=j
            yield from go(i+1,max(m,j))
    yield from go(1,0)

def lag_edges(L,d):
    edges={tuple(sorted((i,(i+d)%L))) for i in range(L)}
    assert len(edges)==L
    return edges

def pair_key(a,b):return tuple(sorted((a,b)))

def norms(L,P):
    b=max(P)+1; sizes=Counter(P)
    Ns={pair_key(a,c):(sizes[a]*sizes[c] if a!=c else sizes[a]*(sizes[a]-1)//2)
        for a in sizes for c in sizes if a<=c}
    Ns={k:n for k,n in Ns.items() if n}
    ms=[]
    for d in range(1,(L-1)//2+1):
        edges=lag_edges(L,d)
        m=Counter(pair_key(P[i],P[j]) for i,j in edges)
        assert sum(m.values())==L
        for (a,c),k in m.items():
            assert k<=(2*min(sizes[a],sizes[c]) if a!=c else sizes[a])
        norm=sum((F(k*k,Ns[key]) for key,k in m.items()),F(0))
        assert norm<=4*b
        ms.append(m)
    for d,e in combinations(ms,2):
        norm=sum((F((d[k]-e[k])**2,N) for k,N in Ns.items()),F(0))
        assert norm<=8*b
    return Ns,ms

def check_partitions():
    cases=lags=0
    for L in range(3,10):
        for P in partitions(L):
            _,ms=norms(L,P)
            cases+=1;lags+=len(ms)
    return cases,lags

def hist(y,P):
    b=max(P)+1
    out=[[0]*4 for _ in range(b)]
    for a,x in zip(P,y):out[a][x]+=1
    return tuple(tuple(c) for c in out)

def check_exact(L,P):
    Ns,ms=norms(L,P); b=max(P)+1
    ds=list(range(1,(L-1)//2+1))
    edges=[lag_edges(L,d) for d in ds]
    # Group full outcomes by histograms. Weights are exact integers.
    W=defaultdict(int); fsum=defaultdict(lambda:[0]*len(ds))
    # B_d denominator = L*57^2, because Z values here scaled by 57.
    den=L*57*57
    qsum=defaultdict(lambda:[0]*len(ds))
    for y in product(range(4),repeat=L):
        H=hist(y,P); wt=prod(p0[x] for x in y)
        z=[Z[x] for x in y]
        A=den+2*57*sum(z)
        W[H]+=wt
        for d,E in enumerate(edges):
            f=sum(z[i]*z[k] for i,k in E)
            fsum[H][d]+=wt*f
            assert A+f>=L # rho^2*den = L
            qsum[H][d]+=wt*(A+f)
    assert sum(W.values())==60**L
    exact_proj={}; vscaled=v*57**2
    for H,weight in W.items():
        sums=[sum(k*z for k,z in zip(c,Z)) for c in H]
        sqs=[sum(k*z*z for k,z in zip(c,Z)) for c in H]
        U={k:(F(sums[a]*sums[c],N) if a!=c else F(sums[a]**2-sqs[a],2*N))
           for k,N in Ns.items() for a,c in (k,)}
        f=[sum((m[k]*u for k,u in U.items()),F(0)) for m in ms]
        assert f==[F(x,weight) for x in fsum[H]]
        exact_proj[H]=f
        for d in range(len(ds)):
            assert qsum[H][d]==weight*(den+2*57*sum(sums)+f[d])
    for d,e in combinations(range(len(ds)),2):
        proj_norm=sum((F(w,60**L)*(exact_proj[H][d]-exact_proj[H][e])**2
                       for H,w in W.items()),F(0))
        formula=vscaled**2*sum((F((ms[d][k]-ms[e][k])**2,N)
                                 for k,N in Ns.items()),F(0))
        assert proj_norm==formula
        # compressed chi-square of P_d vs P_e
        chi=sum((F((qsum[H][d]-qsum[H][e])**2,qsum[H][e]*den*60**L)
                 for H in W),F(0))
        assert chi<=rho**(-2)*proj_norm/den**2
        assert chi<=8*rho**(-2)*v**2*b/L**2
    return len(W),qsum

def check_exact_small():
    rng=Random(506)
    cells=0;cases=0;folds=0
    for L in (5,6,7):
        ps={tuple(range(L)),(0,)*L,tuple(i%2 for i in range(L))}
        for _ in range(4):
            raw=[rng.randrange(3) for _ in range(L)]
            names={}
            ps.add(tuple(names.setdefault(x,len(names)) for x in raw))
        for P in ps:
            count,_=check_exact(L,P);cells+=count;cases+=1
    # For L=6, b=1 and b=2, spacings 1,2; b=1 has a genuine collision.
    # For L=8, b=2, d=1 and d=3 have same folded distance.
    for L,b in ((6,1),(8,2)):
        count,qs=check_exact(L,tuple(i%b for i in range(L)))
        for d,e in combinations(range(1,(L-1)//2+1),2):
            if (d-e)%b==0 or (d+e)%b==0:
                assert all(q[d-1]==q[e-1] for q in qs.values())
                folds+=1
        cells+=count;cases+=1
    return cases,cells,folds


def check_uniform_shuffle():
    """Average within each block-size profile over every set partition."""
    cases = 0
    for L in range(5, 9):
        probe_sums = defaultdict(Counter)
        contrast_sums = defaultdict(Counter)
        lag_pairs = list(combinations(range((L - 1) // 2), 2))
        for P in partitions(L):
            sizes = tuple(sorted(Counter(P).values()))
            cell_sizes, lag_counts = norms(L, P)
            # Sum the probes weighted by the reciprocal size of their cell.
            # Summing over cells avoids assigning labels to equal-size blocks.
            first_cell = pair_key(P[0], P[1])
            cell_weight = F(1, cell_sizes[first_cell])
            probes = probe_sums[sizes]
            probes['partitions'] += 1
            probes['same'] += cell_weight
            if first_cell == pair_key(P[0], P[2]):
                probes['shared'] += cell_weight
            if first_cell == pair_key(P[2], P[3]):
                probes['disjoint'] += cell_weight
            for d, e in lag_pairs:
                contrast_sums[sizes][d, e] += sum(
                    F((lag_counts[d][key] - lag_counts[e][key]) ** 2, size)
                    for key, size in cell_sizes.items()
                )

        for sizes, probes in probe_sums.items():
            blocks = len(sizes)
            nonempty_cells = blocks * (blocks - 1) // 2 + sum(size >= 2 for size in sizes)
            assert probes['same'] == F(nonempty_cells * probes['partitions'], L * (L - 1) // 2)
            expected_sum = 2 * L * (probes['same'] - 2 * probes['shared'] + probes['disjoint'])
            for contrast in contrast_sums[sizes].values():
                assert contrast == expected_sum
                assert contrast / probes['partitions'] <= F(4 * blocks * (blocks + 1), L - 1)
                cases += 1
    return cases


if __name__=='__main__':
    print('all small partitions and lag counts:',check_partitions(),flush=True)
    print('exact noisy partitions, histogram cells, fold collisions:',check_exact_small(),flush=True)
    print('uniform shuffle, exact size profile and lag-pair cases:', check_uniform_shuffle())
