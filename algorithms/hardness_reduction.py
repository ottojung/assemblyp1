"""Fixed-noise exact-ML hardness reduction and constructive decoder.

Reference implementation of the polynomial reduction in the research note,
not a practical generator (the padding lengths are deliberately generous).
"""
from fractions import Fraction


def parameters(n,G0,epsilon):
    e=Fraction(epsilon)
    if not 0<e<Fraction(3,4):
        raise ValueError("require fixed 0<epsilon<3/4")
    r=e/(3*(1-e))
    c=1
    while r**c>Fraction(1,2):
        c+=1
    M=16*c*n*n*G0
    h=c*n*M
    B=8*n*h
    return h,B


def encode(w,B):
    return "".join("G"*B+x*B for x in w)


def reduce_instance(words,K,epsilon):
    """Return explicit equal-length reads, candidate length, and mismatch h."""
    if not words or not all(set(w)<=set("AC") for w in words):
        raise ValueError("nonempty binary DNA instance required")
    L=len(words[0])
    if not 2<=L<=K<=len(words)*L or any(len(w)!=L for w in words):
        raise ValueError("use the nontrivial equal-length decision domain")
    originals=[*words,"T"*L]
    h,B=parameters(len(originals),K+L,epsilon)
    return [encode(w,B) for w in originals],2*B*(K+L),h


def decode_approximate(genome,originals,starts,B,h,check=True):
    """Decode witnessed approximate occurrences to an original circle.

    check=True independently verifies each approximate occurrence. For tests,
    B may be much smaller than the polynomial reduction chooses, provided
    B>4h and B>len(originals)*h.
    """
    n=len(originals)
    L=len(originals[0])
    G=len(genome)
    R=2*B*L
    assert len(starts)==n and n>0 and B>4*h and B>n*h
    assert G%(2*B)==0 and G>=R
    assert all(0<=s<G for s in starts)
    if check:
        for w,s in zip(originals,starts):
            assert sum(x!=genome[(s+i)%G] for i,x in enumerate(encode(w,B)))<=h
    pairs=sorted(zip(starts,originals))
    gaps=[]
    for i,(s,w) in enumerate(pairs):
        t,z=pairs[(i+1)%n]
        delta=t-s+(G if i==n-1 else 0)
        if delta>=R:
            g=delta//(2*B)
        else:
            g=(delta+B)//(2*B)
            assert abs(delta-2*B*g)<=2*h
            if g<L:
                assert w[g:]==z[:L-g]
        gaps.append(g)
    H=sum(gaps)
    assert L<=H<=G//(2*B)
    circle=[None]*H
    offset=0
    for (_,w),g in zip(pairs,gaps):
        for j,ch in enumerate(w):
            pos=(offset+j)%H
            assert circle[pos] in (None,ch)
            circle[pos]=ch
        offset+=g
    return "".join(x if x is not None else "A" for x in circle)


def cut_marker(circle,L):
    """Remove one T^L block and remaining nonbinary symbols."""
    G=len(circle)
    for s in range(G):
        if all(circle[(s+j)%G]=="T" for j in range(L)):
            return "".join(circle[(s+j)%G] for j in range(L,G)
                           if circle[(s+j)%G] in "AC")
    raise ValueError("marker absent")
