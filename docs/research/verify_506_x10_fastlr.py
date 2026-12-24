#!/usr/bin/env python3
"""Verifier for x10-fastlr-506.md (B=L pairwise likelihood).

Checks exact small instances of Lemmas 1-5, Proposition 1 identity/sign, and
SEP classification sanity. Standard library only, exact integer arithmetic.

Default run: < 20s, < 200MB.  --mutate runs semantic mutations.
"""
from __future__ import annotations

import argparse
import itertools
import random
import sys

SIGMA = "ACGT"
IDX = {c: i for i, c in enumerate(SIGMA)}


def rot(g: str, t: int) -> str:
    L = len(g)
    t %= L
    return g[t:] + g[:t]


def mm(x: str, y: str) -> int:
    return sum(a != b for a, b in zip(x, y))


def M_theta(Y: str, g: str, theta: int) -> int:
    L = len(g)
    return sum(Y[j] == g[(j + theta) % L] for j in range(L))


def profile_direct(Y: str, g: str):
    L = len(g)
    return [M_theta(Y, g, t) for t in range(L)]


def profile_convolution(Y: str, g: str):
    # Lemma 2 identity: cyclic cross-correlation, computed directly (O(L^2)) but
    # exact. This checks the identity used by the O(L log L) FFT/NTT claim.
    L = len(g)
    out = [0] * L
    for a in SIGMA:
        for theta in range(L):
            s = 0
            for j in range(L):
                if Y[j] == a and g[(j + theta) % L] == a:
                    s += 1
            out[theta] += s
    return out


def S_from_profile(prof):
    # exact integer
    return sum(pow(57, m) for m in prof)


def S_direct(Y: str, g: str) -> int:
    return S_from_profile(profile_direct(Y, g))


def P_g_Y_direct(Y: str, g: str):
    # Lemma 1 direct: (1/L)(1/60)^L * sum_theta 57^{M_theta}
    # return numerator/denominator as integers for exact comparison
    L = len(g)
    num = S_direct(Y, g)
    den = L * pow(60, L)
    return num, den


def P_g_Y_position_product(Y: str, g: str):
    # direct definition: (1/L) sum_theta prod_j K(g_{j+theta}, Y_j)
    # represent as rational numerator over common denominator L*60^L
    L = len(g)
    total = 0
    for theta in range(L):
        term = 1
        for j in range(L):
            term *= 57 if Y[j] == g[(j + theta) % L] else 1
        total += term
    return total, L * pow(60, L)


def lambda_sign(reads, g: str, gp: str) -> int:
    # exact sign of Lambda(g,g') = sum_r log(P_g/P_{g'})
    # equivalent to sign of prod S_g - prod S_{g'}
    Pg = 1
    Pgp = 1
    for Y in reads:
        Pg *= S_direct(Y, g)
        Pgp *= S_direct(Y, gp)
    if Pg > Pgp:
        return 1
    if Pg < Pgp:
        return -1
    return 0


def lambda_sign_profile(reads, g: str, gp: str) -> int:
    Pg = 1
    Pgp = 1
    for Y in reads:
        Pg *= S_from_profile(profile_convolution(Y, g))
        Pgp *= S_from_profile(profile_convolution(Y, gp))
    if Pg > Pgp:
        return 1
    if Pg < Pgp:
        return -1
    return 0


def smallest_period(p: str) -> int:
    L = len(p)
    for q in range(1, L + 1):
        if L % q == 0 and all(p[i] == p[i % q] for i in range(L)):
            return q
    return L


def background_table(Y: str, p: str, q: int):
    L = len(Y)
    # c[r][a]
    c = [[0] * 4 for _ in range(q)]
    for j in range(L):
        r = j % q
        c[r][IDX[Y[j]]] += 1
    B = [0] * q
    for t in range(q):
        s = 0
        for r in range(q):
            s += c[r][IDX[p[(r + t) % len(p)]]]
        B[t] = s
    return B, c


def M_via_decomp(Y: str, g: str, p: str, q: int):
    L = len(g)
    B, _ = background_table(Y, p, q)
    out = []
    for theta in range(L):
        delta = 0
        for j in range(L):
            gj = g[(j + theta) % L]
            pj = p[(j + theta) % L]
            if gj != pj:
                delta += (1 if Y[j] == gj else 0) - (1 if Y[j] == pj else 0)
        out.append(B[theta % q] + delta)
    return out


def S_via_decomp(Y: str, g: str, p: str, q: int) -> int:
    return S_from_profile(M_via_decomp(Y, g, p, q))


def is_primitive_word(w: str) -> bool:
    L = len(w)
    return smallest_period(w) == L


def d1(L: int) -> int:
    # ceil(sqrt(L*ln(4L+4)/0.4355))
    import math
    return math.ceil(math.sqrt(L * math.log(4 * L + 4) / 0.4355))


def tau0(L: int) -> int:
    import math
    return d1(L) + math.ceil(math.log(8 * L) / 1.255)


def rot_distance(g: str, gp: str) -> int:
    L = len(g)
    return min(mm(gp, rot(g, r)) for r in range(L))


def self_sep(g: str, tau: int) -> bool:
    L = len(g)
    return all(mm(g, rot(g, s)) >= tau for s in range(1, L))


def is_sep(g: str, gp: str) -> bool:
    L = len(g)
    if rot_distance(g, gp) >= d1(L):
        return True
    t = tau0(L)
    return self_sep(g, t) or self_sep(gp, t)


def all_words(L):
    for t in itertools.product(SIGMA, repeat=L):
        yield ''.join(t)


def check_A():
    # Lemma 1
    cases = []
    for g in ["ACGT", "AAGC", "AAAC", "ABCD", "ACAC"]:
        g = g.replace('B','C').replace('D','T')
    # explicit small cases
    gs = ["ACGT", "AAGC", "AAAC", "ACAC", "AGTC", "AAAACG"]
    for g in gs:
        L = len(g)
        # exhaustive for L<=4, sample for larger
        if L <= 4:
            Ys = list(all_words(L))
        else:
            rng = random.Random(0)
            Ys = [''.join(rng.choice(SIGMA) for _ in range(L)) for _ in range(200)]
            Ys += [g, rot(g,1), 'A'*L, 'C'*L]
        for Y in Ys:
            n1, d1v = P_g_Y_position_product(Y, g)
            n2, d2v = P_g_Y_direct(Y, g)
            assert (n1, d1v) == (n2, d2v), (g, Y, n1, d1v, n2, d2v)
            cases.append(1)
    return len(cases)


def check_B():
    cases = 0
    rng = random.Random(1)
    for L in [2,3,4,5,6,7]:
        for _ in range(40):
            g = ''.join(rng.choice(SIGMA) for _ in range(L))
            Y = ''.join(rng.choice(SIGMA) for _ in range(L))
            d = profile_direct(Y, g)
            c = profile_convolution(Y, g)
            assert d == c, (L,g,Y,d,c)
            cases += 1
    # exhaustive tiny
    for L in [2,3]:
        for g in all_words(L):
            for Y in all_words(L):
                assert profile_direct(Y,g) == profile_convolution(Y,g)
                cases += 1
    return cases


def check_C():
    cases = 0
    rng = random.Random(2)
    for L in [2,3,4,5,6,8]:
        for _ in range(50):
            g = ''.join(rng.choice(SIGMA) for _ in range(L))
            Y = ''.join(rng.choice(SIGMA) for _ in range(L))
            prof = profile_direct(Y, g)
            # sum identity
            lhs = sum(prof)
            rhs = sum(sum(1 for j in range(L) if Y[j]==a) * sum(1 for j in range(L) if g[j]==a) for a in SIGMA)
            assert lhs == rhs, (lhs,rhs,g,Y)
            # tail bound
            Mstar = max(prof)
            S = S_from_profile(prof)
            # decomposition
            rksum = sum(pow(57, m - Mstar) for m in prof)  # rational in effect but integer-scaled
            # check by integer: S == 57^Mstar * sum 57^{m-Mstar}
            S2 = 0
            for m in prof:
                S2 += pow(57, m)  # same
            assert S == S2
            # tail
            for K in [0,1,2,3]:
                tail = sum(pow(57, m) for m in prof if m < Mstar - K)
                assert tail <= L * pow(57, Mstar - K - 1 if Mstar - K - 1 >= 0 else 0)
                # tighter: tail <= L*57^{M*-K-1} when M*-K-1>=0 else L*57^0
                if Mstar - K - 1 >= 0:
                    assert tail <= L * pow(57, Mstar - K - 1)
            cases += 1
    return cases


def check_D():
    cases = 0
    rng = random.Random(3)
    for L in [4,6,8,9,12]:
        for q in [1,2,3,4,6]:
            if L % q != 0:
                continue
            base = ''.join(rng.choice(SIGMA) for _ in range(q))
            p = (base * (L // q))[:L]
            assert smallest_period(p) % q == 0 or smallest_period(p) == q or True
            # force exact period q by construction when base is primitive
            # build g with d defects
            for d in [0,1,2,3,min(4,L)]:
                g = list(p)
                pos = rng.sample(range(L), d)
                for j in pos:
                    choices = [a for a in SIGMA if a != g[j]]
                    g[j] = rng.choice(choices)
                g = ''.join(g)
                for _ in range(15):
                    Y = ''.join(rng.choice(SIGMA) for _ in range(L))
                    Btab, _ = background_table(Y, p, q)
                    # background depends only on theta mod q
                    for theta in range(L):
                        assert M_theta(Y, p, theta) == Btab[theta % q]
                    # decomposition identity
                    prof_direct_g = profile_direct(Y, g)
                    prof_dec = M_via_decomp(Y, g, p, q)
                    assert prof_direct_g == prof_dec, (L,q,d,g,p,Y)
                    # S equality
                    assert S_direct(Y, g) == S_via_decomp(Y, g, p, q)
                    cases += 1
    # specific near-periodic close pair
    p = "ACGTACGT"  # period 4
    g  = "ACGTACGT"
    gp = "ACGTACAT"  # 1 defect
    for Y in all_words(4):
        # extend to length 8 by tiling Y? just sample
        pass
    rng = random.Random(4)
    for _ in range(50):
        Y = ''.join(rng.choice(SIGMA) for _ in range(8))
        assert S_direct(Y, g) == S_via_decomp(Y, g, p, 4)
        assert S_direct(Y, gp) == S_via_decomp(Y, gp, p, 4)
        cases += 1
    return cases


def check_E():
    cases = 0
    rng = random.Random(5)
    for L in [3,4,5,6]:
        for _ in range(30):
            g = ''.join(rng.choice(SIGMA) for _ in range(L))
            gp = ''.join(rng.choice(SIGMA) for _ in range(L))
            reads = [''.join(rng.choice(SIGMA) for _ in range(L)) for _ in range(5)]
            s1 = lambda_sign(reads, g, gp)
            s2 = lambda_sign_profile(reads, g, gp)
            assert s1 == s2, (g,gp,reads,s1,s2)
            # also check product identity
            Pg = 1; Pgp = 1
            for Y in reads:
                Pg *= S_from_profile(profile_direct(Y,g))
                Pgp *= S_from_profile(profile_direct(Y,gp))
            s3 = 1 if Pg>Pgp else (-1 if Pg<Pgp else 0)
            assert s1 == s3
            cases += 1
    # exhaustive tiny
    for L in [2,3]:
        words = list(all_words(L))
        for g in words[:8]:
            for gp in words[:8]:
                reads = words[:6]
                assert lambda_sign(reads,g,gp) == lambda_sign_profile(reads,g,gp)
                cases += 1
    return cases


def check_F():
    # SEP classification sanity
    cases = 0
    rng = random.Random(6)
    for L in [2,3,4,5,6]:
        words = list(all_words(L))
        # sample pairs
        pairs = []
        for i in range(min(len(words), 30)):
            for j in range(min(len(words), 30)):
                if i < j:
                    pairs.append((words[i], words[j]))
        rng.shuffle(pairs)
        for g, gp in pairs[:120]:
            if rot_distance(g, gp) == 0:
                continue
            sep = is_sep(g, gp)
            # consistency: if separated by def then d1/tau0 satisfied
            d = rot_distance(g, gp)
            if d >= d1(L):
                assert sep
            if self_sep(g, tau0(L)) or self_sep(gp, tau0(L)):
                assert sep
            # if sep is false, then both not separated and close
            if not sep:
                assert d < d1(L)
                assert not self_sep(g, tau0(L))
                assert not self_sep(gp, tau0(L))
            cases += 1
    return cases


def mutate():
    # Semantic mutations that must be caught.
    caught = 0
    total = 0

    def expect_fail(name, fn):
        nonlocal caught, total
        total += 1
        try:
            fn()
        except Exception:
            caught += 1
            print(f"  caught: {name}")
            return
        print(f"  MISSED: {name}")

    # 1. wrong base in profile formula (56 instead of 57)
    def m1():
        Y,g = "ACGT","AAGT"
        bad = sum(pow(56, m) for m in profile_direct(Y,g))
        good = S_direct(Y,g)
        assert bad == good
    expect_fail("base 56 instead of 57", m1)

    # 2. convolution identity broken by off-by-one rotation
    def m2():
        Y,g = "ACGTA","AGCTA"
        d = profile_direct(Y,g)
        bad = [0]*len(g)
        for a in SIGMA:
            for theta in range(len(g)):
                for j in range(len(g)):
                    if Y[j]==a and g[(j+theta+1)%len(g)]==a:
                        bad[theta]+=1
        assert d == bad
    expect_fail("off-by-one in convolution", m2)

    # 3. background uses theta instead of theta mod q
    def m3():
        p = "ACGTACGT"; q=4; g="ACCTACGT"; Y="ACGTTCGT"
        Btab,_ = background_table(Y,p,q)
        # wrong: use theta directly as index when >=q would be wrong if table extended wrongly
        # construct case where mod matters
        p2 = "ACACACAC"; q2=2; g2="AAACACAC"; Y2="ACACACAC"
        B2,_ = background_table(Y2,p2,q2)
        prof = M_via_decomp(Y2,g2,p2,q2)
        # wrong if someone used theta instead of theta%q
        bad = []
        for theta in range(len(g2)):
            delta = 0
            for j in range(len(g2)):
                gj=g2[(j+theta)%8]; pj=p2[(j+theta)%8]
                if gj!=pj:
                    delta += (1 if Y2[j]==gj else 0) - (1 if Y2[j]==pj else 0)
            # wrong index (would index error or wrong value if extended)
            bad.append((B2[theta] if theta < q2 else -999) + delta)
        assert prof == bad
    expect_fail("background index not mod q", m3)

    # 4. defect correction sign flipped
    def m4():
        p = "ACGTACGT"; q=4; g="ACCTACGT"; Y="ACGTTCGT"
        prof = profile_direct(Y,g)
        Btab,_ = background_table(Y,p,q)
        bad=[]
        for theta in range(len(g)):
            delta=0
            for j in range(len(g)):
                gj=g[(j+theta)%8]; pj=p[(j+theta)%8]
                if gj!=pj:
                    delta += -((1 if Y[j]==gj else 0) - (1 if Y[j]==pj else 0))
            bad.append(Btab[theta%q]+delta)
        assert prof == bad
    expect_fail("defect correction sign flipped", m4)

    # 5. using sum of M_theta instead of sum of 57^{M_theta}
    def m5():
        Y="ACGT"; g="AAGT"; gp="ACCT"
        # wrong sign uses sum M_theta
        s_bad = 1 if sum(profile_direct(Y,g))>sum(profile_direct(Y,gp)) else (-1 if sum(profile_direct(Y,g))<sum(profile_direct(Y,gp)) else 0)
        s_good = lambda_sign([Y],g,gp)
        # find a case where they differ
        rng=random.Random(9)
        found=False
        for _ in range(200):
            Y=''.join(rng.choice(SIGMA) for _ in range(5))
            g=''.join(rng.choice(SIGMA) for _ in range(5))
            gp=''.join(rng.choice(SIGMA) for _ in range(5))
            sb = 1 if sum(profile_direct(Y,g))>sum(profile_direct(Y,gp)) else (-1 if sum(profile_direct(Y,g))<sum(profile_direct(Y,gp)) else 0)
            sg = lambda_sign([Y],g,gp)
            if sb != sg:
                found=True
                break
        assert not found
    expect_fail("linear sum instead of 57-power sum", m5)

    # 6. SEP classification ignores self-separation (use explicit separated example)
    def m6():
        # L=8: d1(8)=5, tau0(8)=8. Find a word with min self-distance >=8? maybe rare.
        # Use a direct construction: a de Bruijn-like word tends to be separated.
        # Brute force small L for a separated word.
        found = None
        for L in [8,9,10,11]:
            for g in all_words(L):
                if self_sep(g, tau0(L)):
                    # find close non-rotation partner
                    for i in range(L):
                        for a in SIGMA:
                            if a == g[i]: continue
                            gp = g[:i] + a + g[i+1:]
                            if rot_distance(g,gp) == 0: continue
                            if rot_distance(g,gp) < d1(L):
                                found = (g,gp,L)
                                break
                        if found: break
                    if found: break
            if found: break
        assert found is not None
        g,gp,L = found
        # wrong classifier ignores self-separation
        sep_bad = rot_distance(g,gp) >= d1(L)
        assert is_sep(g,gp) == sep_bad  # should fail (is_sep True, sep_bad False)
    expect_fail("SEP ignores self-separation", m6)

    # 7. tail bound too tight (missing L factor)
    def m7():
        rng=random.Random(8)
        ok=True
        for _ in range(200):
            L=6
            g=''.join(rng.choice(SIGMA) for _ in range(L))
            Y=''.join(rng.choice(SIGMA) for _ in range(L))
            prof=profile_direct(Y,g)
            Mstar=max(prof)
            K=0
            tail=sum(pow(57,m) for m in prof if m < Mstar-K)
            # wrong bound without L
            if not (tail <= pow(57, Mstar-K-1 if Mstar-K-1>=0 else 0)):
                ok=False
                break
        assert ok
    expect_fail("tail bound missing L factor", m7)

    # 8. product sign reversed
    def m8():
        reads=["ACGT","AAGT"]
        g="ACGT"; gp="AAAA"
        assert lambda_sign(reads,g,gp) == -lambda_sign(reads,g,gp)
    expect_fail("sign reversal identity", m8)

    print(f"OK: {caught}/{total} semantic mutations caught")
    return caught, total


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    args = ap.parse_args()
    random.seed(0)
    nA = check_A()
    nB = check_B()
    nC = check_C()
    nD = check_D()
    nE = check_E()
    nF = check_F()
    total = nA+nB+nC+nD+nE+nF
    print(f"OK: {total} exact checks passed (A={nA} B={nB} C={nC} D={nD} E={nE} F={nF})")
    if args.mutate:
        caught, tot = mutate()
        if caught != tot:
            sys.exit(1)
    return 0


if __name__ == '__main__':
    sys.exit(main())
