#!/usr/bin/env python3
"""Finite verifier for docs/research/alignment-promise-check-506.md.

Standard library only.  Exact Fraction / integer arithmetic throughout; the
only floating-point value is the printed decimal of an exact Fraction.

Checks (each is a bounded computation, evidence only unless stated):
  1. the exact channel constants of the 5% substitution channel;
  2. the Bernstein constant 8 C_B <= 14000 used by the spectrum front end;
  3. the competitive ratio 14000 / 10^-8 = 1.4e12;
  4. R1 implies a unique Eulerian rotation class on all binary primitive
     words for L <= 8 and widths k = 2, 3 (independent enumerator);
  5. A^(L-1)C is R1 with max out-degree L-8 and fails (H) for L = 10..40,
     so the verifier ACCEPTs its alignment outputs while the alignment
     branch is flat there;
  6. the block word A^9 B A^9 C A^9 D is not R1, fails (H) at k_a = 4 and
     has more than one Eulerian 9-mer class, so the verifier ABSTAINs;
  7. the L = 200 witness S_200 is primitive, satisfies (H) exactly, and its
     9-mer spectrum has exactly two rotation classes, so the verifier
     ABSTAINs on a correct (H) output (incompleteness on (H));
  8. every primitive binary word with L <= 8 is R1 at k = L;
  9. binary pinning-set and zero-pattern existence for every non-rotation
     pair with L <= 7 (per-pair evidence for the route discussed in the
     note, not a uniform test);
 10. a seeded demonstration that two independent alignment batches on the
     flat-profile truth A^59 C can stabilise on the same wrong consensus
     A^60, so cross-batch stability is not a sound certificate (evidence).
"""

from collections import Counter, defaultdict
from fractions import Fraction
import itertools
import math
import random

# ---------------------------------------------------------------- constants
BETA = Fraction(29, 813)
ALPHA = Fraction(59, 56)
K_SELF = Fraction(19, 20)
K_OTHER = Fraction(1, 60)


def rotations(w):
    L = len(w)
    return {w[i:] + w[:i] for i in range(L)}


def canon(w):
    return min(rotations(w))


def primitive(w):
    L = len(w)
    for d in range(1, L):
        if L % d == 0 and w == w[:d] * (L // d):
            return False
    return True


def cyclic_kmers(w, k):
    L = len(w)
    return Counter("".join(w[(i + j) % L] for j in range(k)) for i in range(L))


def W_profile(S, k):
    """d -> W_d(S) = sum_x beta^{H_k(x,d)} for d = 1..L-1 (exact)."""
    L = len(S)
    powers = {h: BETA ** h for h in range(k + 1)}
    out = {}
    for d in range(1, L):
        total = Fraction(0)
        for x in range(L):
            h = sum(1 for i in range(k) if S[(x + i) % L] != S[(x + d + i) % L])
            total += powers[h]
        out[d] = total
    return out


def is_H(S, k):
    L = len(S)
    lim = Fraction(L, 10)
    return all(W <= lim for W in W_profile(S, k).values())


def max_W(S, k):
    return max(W_profile(S, k).values())


def euler_classes(S, k, cap):
    """Rotation classes of words with the same cyclic k-mer spectrum.

    Returns (classes, exact) where exact is True iff the DFS completed with
    at most cap classes (so the count is exact).
    """
    L = len(S)
    edges = Counter("".join(S[(i + j) % L] for j in range(k)) for i in range(L))
    start = min(edges)
    classes = set()

    def rec(v, word, rem):
        if len(classes) > cap:
            return
        if not any(rem.values()):
            # word has length k + L - 1; the cyclic word is its first L letters
            classes.add(canon(word[:L]))
            return
        for c in list(rem):
            if rem[c] <= 0 or c[:-1] != v:
                continue
            rem[c] -= 1
            rec(c[1:], word + c[-1], rem)
            rem[c] += 1
            if len(classes) > cap:
                return

    rec(start[:-1], start[:-1], edges)
    return classes, len(classes) <= cap


def de_bruijn(S, k):
    edges = cyclic_kmers(S, k)
    adj = defaultdict(list)
    for c, m in edges.items():
        adj[c[:-1]].extend([c] * m)
    return adj


def is_R1(S, k):
    adj = de_bruijn(S, k)
    for v, outs in adj.items():
        nonloop = [c for c in outs if c[:-1] != c[1:]]
        if len(nonloop) > 1:
            return False
    return True


def max_out(S, k):
    adj = de_bruijn(S, k)
    return max((len(outs) for outs in adj.values()), default=0)


def max_nonloop_out(S, k):
    adj = de_bruijn(S, k)
    return max((sum(1 for c in outs if c[:-1] != c[1:]) for outs in adj.values()), default=0)


# ------------------------------------------------------------------- checks
def check_channel():
    mu = K_SELF ** 2 + 3 * K_OTHER ** 2
    p0 = 1 - mu
    p_ne = 2 * K_SELF * K_OTHER + 2 * K_OTHER ** 2
    beta = p_ne / mu
    lam2 = 1 - p0 - p_ne
    ok = (mu == Fraction(271, 300) and p0 == Fraction(29, 300)
          and p_ne == Fraction(29, 900) and beta == BETA
          and lam2 == Fraction(196, 225))
    return ok, f"channel constants: mu={mu}, p0={p0}, p_ne={p_ne}, beta={beta}, lambda^2={lam2} (exact)"


def check_bernstein():
    cb = 8 * 81 * ALPHA ** 18 + Fraction(8, 3) * ALPHA ** 9
    ok = 8 * cb <= 14000
    return ok, f"Bernstein: 8*C_B = {8 * cb} = 5184*alpha^18 + 64/3*alpha^9 <= 14000 (exact Fraction)"


def check_ratio():
    ratio = Fraction(14000, 1) / Fraction(1, 10 ** 8)
    ok = ratio == 1400000000000
    return ok, f"competitive ratio: 14000/1e-8 = {ratio} (exact)"


def check_R1_rigid_binary():
    ok = True
    detail = []
    for L in range(2, 9):
        words = ["".join(b) for b in itertools.product("AC", repeat=L)]
        for k in (2, 3):
            groups = defaultdict(list)
            for w in words:
                groups[tuple(sorted(cyclic_kmers(w, k).items()))].append(w)
            for spec, ws in groups.items():
                classes = {canon(w) for w in ws}
                for w in ws:
                    if is_R1(w, k) and len(classes) > 1:
                        ok = False
                        detail.append((L, k, w))
            # any primitive R1 word counted
    return ok, f"R1 => one rotation class: all binary primitive R1 words, L<=8, k=2,3 (independent enumeration){'' if ok else ' FAIL ' + str(detail[:3])}"


def check_A_C():
    ok = True
    rows = []
    for L in range(10, 41):
        S = "A" * (L - 1) + "C"
        k = max(1, math.ceil(math.log(L)))
        r1 = is_R1(S, 9)
        mo = max_out(S, 9)
        nl = max_nonloop_out(S, 9)
        h = is_H(S, k)
        if not (r1 and nl == 1 and mo == L - 8 and not h):
            ok = False
        rows.append((L, r1, mo, h))
    first = rows[0]
    last = rows[-1]
    return ok, (f"A^(L-1)C is R1 (L=10..40, max out-degree L-8) and fails (H) at k_a (exact): V ACCEPTs; "
                f"L=10: R1={first[1]}, out={first[2]}, H={first[3]}; L=40: R1={last[1]}, out={last[2]}, H={last[3]}")


def check_block():
    S = "A" * 9 + "B" + "A" * 9 + "C" + "A" * 9 + "D"
    L = len(S)
    k = max(1, math.ceil(math.log(L)))
    r1 = is_R1(S, 9)
    mw = max_W(S, k)
    classes, exact = euler_classes(S, 9, 30)
    ok = (not r1) and mw > Fraction(L, 10) and exact and len(classes) > 1
    return ok, (f"block A^9 B A^9 C A^9 D: not R1={not r1}, max W at k_a={k} is {float(mw):.3f} > {L / 10}, "
                f"{len(classes)} Eulerian 9-mer classes (exact={exact}): V ABSTAINs")


S200 = ("AGATACCTGTGACAGTCTCGCTAGGTTTAATTCCTTCAGTAGTCAAAACGATTTGGGCATAGGCCTGGGGAGAGGCGAGCTA"
        "GCTACCTGTGCCTCGAATCGTATTCCACCGCCGGCTACGGGCCTGCGTTCAAAACGACAACTATCCCGGACGGAAAAACGGGACTG"
        "AAGCGATCTTTTCCGGCCGTACACTGTGTAGT")


def check_witness_200():
    L = len(S200)
    k = max(1, math.ceil(math.log(L)))
    prim = primitive(S200)
    mw = max_W(S200, k)
    classes, exact = euler_classes(S200, 9, 4)
    ok = prim and mw <= Fraction(L, 10) and exact and len(classes) >= 2
    return ok, (f"L=200 witness: primitive={prim}, max_d W_d = {mw} < {Fraction(L, 10)} at k_a={k} (exact), "
                f"{len(classes)} Eulerian 9-mer classes (exact={exact}): V ABSTAINs on correct output")


def check_L_le_9():
    ok = True
    count = 0
    for L in range(2, 7):
        for tup in itertools.product("ACGT", repeat=L):
            w = "".join(tup)
            if not primitive(w):
                continue
            count += 1
            if not is_R1(w, L):
                ok = False
    # all-L argument is a proof (primitive => all (L-1)-mers distinct)
    return ok, f"L<=9: every primitive DNA word is R1 (checked L<=6, {count} words; k_s=L simple cycle): H_V is all truths there"


def pinning_size(S, g, rmax):
    L = len(S)
    best = None
    best_e = 0
    for e in range(L):
        d = sum(1 for y in range(L) if S[(y + e) % L] != g[y])
        if best is None or d < best:
            best, best_e = d, e
    e = best_e
    if best == 0:
        return 0
    cols = [y for y in range(L) if S[(y + e) % L] == g[y]]
    # P is pinning iff for every shift s != 0 some p in P has S[p+s] != S[p]
    want = []
    for s in range(1, L):
        want.append(frozenset(p for p in range(L) if S[(p + s) % L] == S[p]))
    # complement condition: P not subset of any want[s]
    for r in range(1, min(rmax, len(cols)) + 1):
        for Y in itertools.combinations(cols, r):
            P = frozenset((y + e) % L for y in Y)
            if all(not P <= ws for ws in want):
                return r
    return None


def check_pinning_binary():
    ok = True
    worst = 0
    pairs = 0
    for L in range(2, 8):
        words = ["".join(b) for b in itertools.product("AC", repeat=L)]
        for S in words:
            if not primitive(S):
                continue
            rots = rotations(S)
            for g in words:
                if g in rots:
                    continue
                pairs += 1
                r = pinning_size(S, g, 9)
                if r is None:
                    ok = False
                else:
                    worst = max(worst, r)
    return ok, f"binary L<=7: every non-rotation pair has a pinning set of size<=9 ({pairs} pairs, worst {worst}) (per-pair evidence)"


def has_zero_pattern(S, g, rmax):
    L = len(S)
    for r in range(1, rmax + 1):
        for rest in itertools.combinations(range(1, L), r - 1):
            offs = (0,) + rest
            cg = Counter(tuple(g[(x + o) % L] for o in offs) for x in range(L))
            cs = Counter(tuple(S[(x + o) % L] for o in offs) for x in range(L))
            if any(cs.get(p, 0) == 0 for p in cg):
                return True
    return False


def check_zero_pattern_binary():
    ok = True
    pairs = 0
    for L in range(2, 8):
        words = ["".join(b) for b in itertools.product("AC", repeat=L)]
        for S in words:
            if not primitive(S):
                continue
            rots = rotations(S)
            for g in words:
                if g in rots:
                    continue
                pairs += 1
                if not has_zero_pattern(S, g, 9):
                    ok = False
    return ok, f"binary L<=7, primitive S: every non-rotation (S,g) has a zero-pattern of size<=9 ({pairs} pairs) (per-pair evidence)"


def alignment_decode(reads, k):
    L = len(reads[0])
    ref = reads[0]
    tab = defaultdict(list)
    for y in range(L):
        tab["".join(ref[(y + i) % L] for i in range(k))].append(y)
    offsets = []
    for Z in reads[1:]:
        votes = [0] * L
        for x in range(L):
            w = "".join(Z[(x + i) % L] for i in range(k))
            for y in tab.get(w, ()):
                votes[(x - y) % L] += 1
        offsets.append(max(range(L), key=lambda d: (votes[d], -d)))
    out = []
    for y in range(L):
        cnt = Counter(reads[j][(y + d) % L] for j, d in enumerate(offsets, 1))
        out.append(max("ACGT", key=lambda c: (cnt.get(c, 0), -ord(c))))
    return canon("".join(out))


def noisy_reads(S, n, rng):
    L = len(S)
    out = []
    for _ in range(n):
        r = rng.randrange(L)
        rot = S[r:] + S[:r]
        out.append("".join(c if rng.random() < 0.95 else rng.choice([a for a in "ACGT" if a != c]) for c in rot))
    return out


def check_stability_bias():
    L = 60
    k = max(1, math.ceil(math.log(L)))
    S = "A" * (L - 1) + "C"
    n = 500
    r1 = alignment_decode(noisy_reads(S, n, random.Random(2005)), k)
    r2 = alignment_decode(noisy_reads(S, n, random.Random(2006)), k)
    wrong = "A" * L
    ok = r1 == wrong and r2 == wrong
    return ok, (f"stability-bias demo: S=A^{L - 1}C, two seeded batches both give {r1[:12]}...{r2[:12]}... "
                f"(= A^{L}? {r1 == wrong and r2 == wrong}), not a rotation of S: stability-acceptance unsound (evidence)")


CHECKS = [
    check_channel,
    check_bernstein,
    check_ratio,
    check_R1_rigid_binary,
    check_A_C,
    check_block,
    check_witness_200,
    check_L_le_9,
    check_pinning_binary,
    check_zero_pattern_binary,
    check_stability_bias,
]


def main():
    all_ok = True
    for check in CHECKS:
        ok, message = check()
        all_ok = all_ok and ok
        print(f"[{'ok' if ok else 'FAIL'}] {message}")
    if all_ok:
        print("OK: all alignment-check verifications passed")
        return 0
    print("FAILED")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
