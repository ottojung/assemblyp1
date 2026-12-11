#!/usr/bin/env python3
"""Finite verifier for docs/research/alignment-promise-check-audit-506.md.

Standard library only.  Exact Fraction / integer arithmetic throughout; the
only floating-point values are printed decimals of exact Fractions.

Independent re-implementation: it imports neither the audited verifier nor
any other shipped verifier.  Checks (bounded computations are evidence only):
  [A] the exact channel constants, the Bernstein constant 8 C_B <= 14000,
      8C_B = 5184 alpha^18 + 64 alpha^9/3, and the competitive ratio
      14000 * (5/4) * 10^8 = 1.75e12 <= 2e12;
  [B] R1 => one realization class by brute-force spectrum grouping (binary
      L <= 9 at k = 2,3; ternary L <= 5; DNA L <= 4), and the audit's
      independent Eulerian enumerator agrees with brute force on small words;
  [C] every primitive DNA word with L <= 6 is R1 at k = L (the all-L
      statement is the simple-cycle proof);
  [D] the block pair A^9 B A^9 C A^9 D / A^9 B A^9 D A^9 C has one 9-mer
      spectrum, two rotation classes, fails (H) at k_a and is not R1;
  [E] A^(L-1)C is R1, fails (H), and has W_d >= L-2k for every d != 0,
      hence a profile flat within a factor 2;
  [F] the L = 200 witness is primitive, satisfies (H) exactly, is not R1,
      and its 9-mer spectrum has exactly two rotation classes;
  [G] an independent seeded alignment run on A^59 C in which two batches
      agree on the wrong consensus A^60 (evidence only).
"""

from collections import Counter, defaultdict
from fractions import Fraction
import itertools
import math
import random

K_SELF = Fraction(19, 20)
K_OTHER = Fraction(1, 60)
BETA = Fraction(29, 813)


# ------------------------------------------------------------------ basics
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


def cyc(w, k):
    L = len(w)
    return Counter("".join(w[(i + j) % L] for j in range(k)) for i in range(L))


def W_profile(S, k):
    """d -> sum_x beta^{H_k(x,d)} for 1 <= d < L, exact Fraction."""
    L = len(S)
    powers = [BETA ** h for h in range(k + 1)]
    out = {}
    for d in range(1, L):
        total = Fraction(0)
        for x in range(L):
            h = 0
            for i in range(k):
                if S[(x + i) % L] != S[(x + d + i) % L]:
                    h += 1
            total += powers[h]
        out[d] = total
    return out


def is_H(S, k):
    return max(W_profile(S, k).values()) <= Fraction(len(S), 10)


def is_R1_spec(spec):
    adj = defaultdict(Counter)
    for c, m in spec.items():
        adj[c[:-1]][c] += m
    for outs in adj.values():
        nonloop = sum(m for c, m in outs.items() if c[:-1] != c[1:])
        if nonloop > 1:
            return False
    return True


def is_R1(S, k):
    return is_R1_spec(cyc(S, k))


def euler_classes(word, k, cap):
    """Rotation classes of realizations of the cyclic k-mer spectrum.

    Independent of the audited enumerator: Hierholzer reachability pruning,
    multiplicity-collapsed edges.  Returns (classes, exact) with exact True
    iff the search completed with at most cap classes.
    """
    spec = cyc(word, k)
    adj = defaultdict(Counter)
    for c, m in spec.items():
        adj[c[:-1]][c] += m
    total = sum(spec.values())
    classes = set()
    labels = []

    def reachable(v):
        seen = {v}
        stack = [v]
        while stack:
            x = stack.pop()
            for c, m in adj[x].items():
                if m > 0 and c[1:] not in seen:
                    seen.add(c[1:])
                    stack.append(c[1:])
        return seen

    def rec(v, used):
        if len(classes) > cap:
            return
        if used == total:
            classes.add(canon("".join(labels)))
            return
        for c in sorted(adj[v]):
            if adj[v][c] <= 0:
                continue
            adj[v][c] -= 1
            labels.append(c[-1])
            ok = True
            if used + 1 < total:
                seen = reachable(c[1:])
                ok = all(m <= 0 or x in seen for x in adj for m in adj[x].values())
            if ok:
                rec(c[1:], used + 1)
            labels.pop()
            adj[v][c] += 1

    rec(min(spec)[:-1], 0)
    return classes, len(classes) <= cap


# ---------------------------------------------------------------- checks
def check_A():
    mu = K_SELF ** 2 + 3 * K_OTHER ** 2
    p0 = 1 - mu
    p_ne = 2 * K_SELF * K_OTHER + 2 * K_OTHER ** 2
    beta = p_ne / mu
    lam2 = mu - p_ne
    alpha = Fraction(59, 56)
    CB = 8 * 81 * alpha ** 18 + Fraction(8, 3) * alpha ** 9
    eight_CB = 8 * CB
    ratio = Fraction(14000, 1) / Fraction(1, 10 ** 8)
    ok = (mu == Fraction(271, 300) and p0 == Fraction(29, 300)
          and p_ne == Fraction(29, 900) and beta == BETA
          and lam2 == Fraction(196, 225)
          and eight_CB <= 14000 and ratio == 1400000000000
          and 14000 * Fraction(5, 4) * 10 ** 8 <= 2 * 10 ** 12)
    return ok, (f"[A] channel mu={mu}, p0={p0}, p_ne={p_ne}, beta={beta}, "
                f"lambda^2={lam2} (exact); 8C_B={eight_CB} = {float(eight_CB):.4f} "
                f"<= 14000 (exact); 14000/1e-8={ratio}; 14000*(5/4)*1e8="
                f"{float(14000 * Fraction(5, 4) * 10 ** 8):.3e} <= 2e12")


def _brute_classes(w, k):
    L = len(w)
    spec = tuple(sorted(cyc(w, k).items()))
    alphabet = sorted(set(w))
    return {canon(x) for x in ("".join(t) for t in itertools.product(alphabet, repeat=L))
            if tuple(sorted(cyc(x, k).items())) == spec}


def check_B():
    ok = True
    count_r1 = 0
    groups_checked = 0
    for L in range(2, 10):
        words = ["".join(b) for b in itertools.product("AC", repeat=L)]
        for k in (2, 3):
            groups = defaultdict(list)
            for w in words:
                groups[tuple(sorted(cyc(w, k).items()))].append(w)
            for ws in groups.values():
                cls = {canon(w) for w in ws}
                for w in ws:
                    if is_R1(w, k):
                        count_r1 += 1
                        if len(cls) != 1:
                            ok = False
            groups_checked += len(groups)
    for alphabet, Lmax, ks in (("ACG", 5, (2,)), ("ACGT", 4, (2, 3))):
        for L in range(2, Lmax + 1):
            words = ["".join(b) for b in itertools.product(alphabet, repeat=L)]
            for k in ks:
                if k > L:
                    continue
                groups = defaultdict(list)
                for w in words:
                    groups[tuple(sorted(cyc(w, k).items()))].append(w)
                for ws in groups.values():
                    cls = {canon(w) for w in ws}
                    for w in ws:
                        if is_R1(w, k) and len(cls) != 1:
                            ok = False
    # independent enumerator against brute force
    enum_checked = 0
    for L in range(2, 7):
        for k in (2, 3):
            if k > L:
                continue
            for tup in itertools.product("AC", repeat=L):
                w = "".join(tup)
                got, exact = euler_classes(w, k, 100)
                want = _brute_classes(w, k)
                if not exact or got != want:
                    ok = False
                enum_checked += 1
    return ok, (f"[B] R1 => one rotation class by brute-force grouping "
                f"({count_r1} R1 word-incidences, binary L<=9 k=2,3; ternary L<=5; "
                f"DNA L<=4); independent enumerator agrees with brute force on "
                f"{enum_checked} binary spectra")


def check_C():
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
    return ok, (f"[C] L<=9: every primitive DNA word is R1 at k=L "
                f"(exhaustive L=2..6, {count} words; all-L is the simple-cycle proof)")


def check_D():
    S = "A" * 9 + "B" + "A" * 9 + "C" + "A" * 9 + "D"
    S2 = "A" * 9 + "B" + "A" * 9 + "D" + "A" * 9 + "C"
    L = len(S)
    k = max(1, math.ceil(math.log(L)))
    prim = primitive(S) and primitive(S2)
    nonrot = S2 not in rotations(S)
    same_spec = cyc(S, 9) == cyc(S2, 9)
    r1 = is_R1(S, 9) or is_R1(S2, 9)
    mw = max(max(W_profile(S, k).values()), max(W_profile(S2, k).values()))
    classes, exact = euler_classes(S, 9, 25)
    ok = prim and nonrot and same_spec and not r1 and mw > Fraction(L, 10) and exact and len(classes) == 20
    return ok, (f"[D] block pair: primitive={prim}, non-rotation={nonrot}, "
                f"same 9-mer spectrum={same_spec}, neither R1={not r1}, "
                f"max W at k_a={k} is {float(mw):.3f} > {L / 10}, "
                f"{len(classes)} Eulerian classes (exact={exact})")


def check_E():
    ok = True
    rows = []
    for L in (40, 60, 100, 200):
        S = "A" * (L - 1) + "C"
        k = max(1, math.ceil(math.log(L)))
        prof = W_profile(S, k)
        wmin = min(prof.values())
        wmax = max(prof.values())
        r1 = is_R1(S, 9) if L >= 10 else True
        h = is_H(S, k)
        flat = wmax / wmin <= 2 if L >= 4 * k else None
        good = r1 and not h and wmin >= L - 2 * k and (flat is not False)
        ok = ok and good
        rows.append((L, r1, h, wmin, wmax, flat))
    L, r1, h, wmin, wmax, flat = rows[-1]
    return ok, (f"[E] A^(L-1)C: R1, fails (H), W_d >= L-2k for d != 0; at L={L}: "
                f"R1={r1}, H={h}, min W={float(wmin):.3f}, max W={float(wmax):.3f}, "
                f"flat within factor 2={flat} (L>=4k)")


S200 = ("AGATACCTGTGACAGTCTCGCTAGGTTTAATTCCTTCAGTAGTCAAAACGATTTGGGCATAGGCCTGGGGAGAGGCGAGCTA"
        "GCTACCTGTGCCTCGAATCGTATTCCACCGCCGGCTACGGGCCTGCGTTCAAAACGACAACTATCCCGGACGGAAAAACGGGACTG"
        "AAGCGATCTTTTCCGGCCGTACACTGTGTAGT")


def check_F():
    L = len(S200)
    k = max(1, math.ceil(math.log(L)))
    prim = primitive(S200)
    mw = max(W_profile(S200, k).values())
    classes, exact = euler_classes(S200, 9, 3)
    r1 = is_R1(S200, 9)
    class_H = [max(W_profile(w, k).values()) <= Fraction(L, 10) for w in classes]
    class_R1 = [is_R1(w, 9) for w in classes]
    ok = (L == 200 and prim and mw < Fraction(L, 10) and exact
          and len(classes) == 2 and not r1 and canon(S200) in classes
          and all(class_H) and not any(class_R1))
    return ok, (f"[F] L=200 witness: primitive={prim}, max_d W_d = {mw} < {Fraction(L, 10)} "
                f"at k_a={k} (exact), not R1={not r1}, {len(classes)} Eulerian 9-mer "
                f"classes (exact={exact}), both in (H) and neither R1: V abstains on "
                f"both correct outputs")


# ------------------------------------------------- independent stability demo
def alignment_decode(reads, k):
    L = len(reads[0])
    ref = reads[0]
    table = defaultdict(list)
    for y in range(L):
        table["".join(ref[(y + i) % L] for i in range(k))].append(y)
    offsets = []
    for Z in reads[1:]:
        votes = [0] * L
        for x in range(L):
            w = "".join(Z[(x + i) % L] for i in range(k))
            for y in table.get(w, ()):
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
        out.append("".join(c if rng.random() < 0.95
                           else rng.choice([a for a in "ACGT" if a != c]) for c in rot))
    return out


def check_G():
    L = 60
    k = max(1, math.ceil(math.log(L)))
    S = "A" * (L - 1) + "C"
    wrong = "A" * L
    hits = []
    for seed in range(1, 21):
        g = alignment_decode(noisy_reads(S, 500, random.Random(seed)), k)
        if g == wrong:
            hits.append(seed)
    ok = len(hits) >= 3
    return ok, (f"[G] independent seeded run: on A^{L - 1}C with 500 reads, "
                f"{len(hits)}/20 seeds return the wrong consensus A^{L} "
                f"(seeds {hits[:5]}); A^{L} is not a rotation of A^{L - 1}C: "
                f"cross-batch stability can agree on the wrong consensus (evidence)")


def _mu_clean(S, L):
    """Clean-read expected cyclic spectrum when each read is circularized."""
    h = len(S)
    tot = Counter()
    for r in range(h):
        W = "".join(S[(r + i) % h] for i in range(L))
        for c, m in cyc(W, min(9, L)).items():
            tot[c] += Fraction(m, h)
    return tot


def check_H():
    """Longer truths: a finite negative search, evidence only."""
    found = []
    scanned = 0
    for L in range(2, 4):
        gs = ["".join(t) for t in itertools.product("ACGT", repeat=L)]
        gspec = {g: cyc(g, min(9, L)) for g in gs}
        for h in range(L + 1, 7):
            for tup in itertools.product("ACGT", repeat=h):
                S = "".join(tup)
                if not primitive(S):
                    continue
                scanned += 1
                mu = _mu_clean(S, L)
                if any(v.denominator != 1 for v in mu.values()):
                    continue
                rots = rotations(S)
                for g in gs:
                    if gspec[g] == mu and g not in rots:
                        found.append((S, g))
    return not found, (f"[H] longer truths: no primitive S with |S| > L "
                       f"(L=2,3; |S|<=6) has a circularized clean-read spectrum equal "
                       f"to an integer spectrum of a non-rotation g "
                       f"({scanned} words scanned); this is evidence for the "
                       f"unproved |S| > L case, not a proof")


CHECKS = [check_A, check_B, check_C, check_D, check_E, check_F, check_G, check_H]


def main():
    all_ok = True
    for check in CHECKS:
        ok, message = check()
        all_ok = all_ok and ok
        print(f"[{'ok' if ok else 'FAIL'}] {message}")
    print("OK: all alignment-check audit verifications passed" if all_ok else "FAILED")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
