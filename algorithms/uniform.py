#!/usr/bin/env python3
"""Input-linear statistical assembly, with L a variable.

Clean: deterministic sparse histogram and rounding.
Noisy: signed Monte Carlo inversion, capped random-bit rejection sampler.
All rounding is exact rational arithmetic. See docs/uniform-assembly.md
for the word-RAM model, probability guarantee and limitations.
"""
import argparse
from fractions import Fraction
import random
import sys

DNA = "ACGT"
BASE = {c:i for i,c in enumerate(DNA)}


class Trie:
    """Four-way deterministic trie, with integer node IDs."""
    def __init__(self):
        self.children = [[-1]*4]
        self.value = [-1]

    def intern(self, word):
        i = 0
        for c in word:
            b = BASE[c]
            j = self.children[i][b]
            if j == -1:
                j = len(self.children)
                self.children[i][b] = j
                self.children.append([-1]*4)
                self.value.append(-1)
            i = j
        return i


def rounded_spelling(records, G, L, numerator, denominator):
    """Records are (word, signed count); ratio is G times estimate scale/n."""
    vertices = Trie()
    edges = []
    total = 0
    for w, count in records:
        c = (2*numerator*count + denominator)//(2*denominator)
        if c < 0:
            return "A"*G
        if c:
            total += c
            if total > G:
                return "A"*G
            u,v = vertices.intern(w[:-1]),vertices.intern(w[1:])
            edges.append((u,v,w[0],c))
    if total != G:
        return "A"*G
    V = len(vertices.children)
    balance = [0]*V
    adj = [[] for _ in range(V)]
    remaining = []
    for i,(u,v,ch,c) in enumerate(edges):
        balance[u] += c
        balance[v] -= c
        adj[u].append(i)
        remaining.append(c)
    if any(balance):
        return "A"*G
    start = edges[0][0]
    stack = [(start,"")]
    output = []
    while stack:
        u,ch = stack[-1]
        while adj[u] and not remaining[adj[u][-1]]:
            adj[u].pop()
        if adj[u]:
            i = adj[u][-1]
            remaining[i] -= 1
            stack.append((edges[i][1],edges[i][2]))
        else:
            stack.pop()
            if ch:
                output.append(ch)
    if len(output)!=G:
        return "A"*G
    return "".join(reversed(output))


def _accumulate(trie,records,word,sign):
    i = trie.intern(word)
    j = trie.value[i]
    if j == -1:
        trie.value[i] = len(records)
        records.append([word,sign])
    else:
        records[j][1] += sign


def assemble(reads,G,L,epsilon=0,rng=None):
    """Explicit list of reads, explicit length-G output.

    Runtime O(nL+G) in the word-RAM with fixed rational epsilon and a
    constant-time source of fair random bits. No hidden dependence on L.
    For nonzero noise the statistical guarantee includes randomization.
    """
    if not 2 <= L <= G:
        raise ValueError("require 2 <= L <= G")
    if isinstance(epsilon,float):
        raise TypeError("supply exact rational epsilon")
    e = Fraction(epsilon)
    if not 0 <= e <= 1:
        raise ValueError("epsilon outside [0,1]")
    # Explicit list input; even fallback paths validate the input.
    n = len(reads)
    for w in reads:
        if len(w)!=L or any(c not in BASE for c in w):
            raise ValueError("invalid read")
    if not n or e == Fraction(3,4):
        return "A"*G
    trie,records = Trie(),[]
    if e == 0:
        for w in reads:
            _accumulate(trie,records,w,1)
        return rounded_spelling(records,G,L,G,n)

    a,b=e.numerator,e.denominator
    top,bot=3*b+2*a,abs(3*b-4*a)
    # Fixed-rate constant d with (top/bot)^d >= 2. Guard ensures
    # all subsequent powers have O(log(n+G)) bits with rate-dependent
    # constant, without calculating an enormous power for small n.
    d=1
    x,y=top,bot
    while x<2*y:
        x*=top
        y*=bot
        d+=1
    if L > d*n.bit_length():
        return "A"*G  # outside stated nonvacuous sample regime
    scale_num,scale_den=top**L,bot**L
    if rng is None:
        rng=random.SystemRandom()
    bits=(top-1).bit_length()
    budget=4*n*L
    unchanged=3*b-a
    base_sign=-1 if 3*b<4*a and L%2 else 1
    for w in reads:
        s=base_sign
        out=[]
        for c in w:
            while budget:
                budget-=1
                t=rng.getrandbits(bits)
                if t<top:
                    break
            else:
                return "A"*G
            if t<unchanged:
                out.append(c)
            else:
                # a>0, and each alternative has exactly a labels.
                j=(t-unchanged)//a
                idx=BASE[c]
                out.append(DNA[j+(j>=idx)])
                s=-s
        _accumulate(trie,records,"".join(out),s)
    return rounded_spelling(records,G,L,G*scale_num,n*scale_den)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("G",type=int)
    p.add_argument("L",type=int)
    p.add_argument("--error-rate",default="0")
    p.add_argument("--seed",type=int)
    a=p.parse_args()
    rng=random.Random(a.seed) if a.seed is not None else None
    print(assemble([line.strip() for line in sys.stdin],a.G,a.L,Fraction(a.error_rate),rng))

if __name__=="__main__":
    main()
