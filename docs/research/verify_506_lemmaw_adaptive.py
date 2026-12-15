#!/usr/bin/env python3
"""Exact verifier for lemmaw-adaptive-506.md (Lemma W by read-dependent
shape selection, #506 milestone 2, leaf O7).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision. Blocks:

[A] Anchored order-<=4 shape counts (values used in the note).
[B] Channel eigenvalue lam = 14/15 exact facts.
[C] ln 2 bounds and the imported c_B > 1/60000 lower bound.
[D] Gap-lemma instances: nonzero normalised profile/moment differences
    are >= 1/lcm (binary moments, DNA profiles; finite instances only).
[E] DNA Theorem L4 instances: no two class necklaces (h <= 6, L <= 4)
    share a normalised D_L law.
[F] The C0 = 10^30 constant chain of Theorem B (exact inequalities).
[G] Bernstein exponent algebra (linear forms in ti >= 3).
[H] Theorem E scope instance at L = 2, t = 3 (identical read laws,
    shorter word in class, longer out of class).
[I] Runtime accounting integers (patterns, shapes, matrix size).
"""
from fractions import Fraction
from math import gcd
from collections import Counter

CHECKS = 0


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"FAIL: {label}")


def lcm(a, b):
    return a // gcd(a, b) * b


# ---------- [A] shape counts ----------
def n_shapes(L):
    from math import comb
    return sum(comb(L - 1, s - 1) for s in range(1, 5))


ok(n_shapes(2) == 2, "N_sh(2)=2")
ok(n_shapes(3) == 4, "N_sh(3)=4")
ok(n_shapes(4) == 8, "N_sh(4)=8")
ok(n_shapes(5) == 15, "N_sh(5)=15")
ok(n_shapes(20) == 1160, "N_sh(20)=1160")
for L in (2, 3, 4):
    ok(n_shapes(L) <= 8, f"N_sh({L})<=8")
    # at L<=4 every subset containing 0 (nonempty) has size <=4: 2^(L-1)
    ok(n_shapes(L) == 2 ** (L - 1), f"N_sh({L})=2^(L-1)")
# sum over shapes of (L - max J + 1) starts: Theta(L^4) instances
from itertools import combinations


def start_sum(L):
    tot = 0
    for s in range(1, 5):
        for rest in combinations(range(1, L), s - 1):
            J = (0,) + rest
            tot += L - J[-1]
    return tot


for L in range(5, 13):
    ok(start_sum(L) * 100 >= L ** 4, f"start_sum({L}) >= L^4/100")

# ---------- [B] channel eigenvalue ----------
lam = Fraction(14, 15)
ok(Fraction(19, 20) - Fraction(1, 60) == lam, "E[f|A]=14/15")
ok(Fraction(1, 60) - Fraction(19, 20) == -lam, "E[f|C]=-14/15")
ok(Fraction(15, 14) ** 8 < 2, "(15/14)^8<2")
ok(lam ** 4 > Fraction(3, 4), "(14/15)^4>3/4")
ok(lam ** 16 > Fraction(1, 4), "(14/15)^16>1/4 (from (15/14)^8<2)")
ok(lam ** 4 == Fraction(38416, 50625), "(14/15)^4 value")

# ---------- [C] ln2 bounds, c_B ----------
# ln2 < 7/10 follows from e > 65/24 (audited lemmaw4 block G(iv)):
# 2^10 = 1024 < (65/24)^7.
ok(65 ** 7 > 1024 * 24 ** 7, "ln2<7/10 via e>65/24")
# ln2 > 2/3 follows from e < 87/32 (series bound in the note):
# 2^3 = 8 > e^2, since e^2 < (87/32)^2 = 7569/1024 < 8.
ok(8 * 1024 > 87 ** 2, "ln2>2/3 via e<87/32")
# c_B = (ln 2)/(684 v5), v5 = 45472/855, exceeds 1/60000 via ln2 > 2/3.
v5 = Fraction(45472, 855)
ok(Fraction(2, 3) / (684 * v5) > Fraction(1, 60000), "c_B>1/60000")

# ---------- helpers: necklaces, moments, profiles ----------
def rotations(w):
    return [w[i:] + w[:i] for i in range(len(w))]


def necklace(w):
    return min(rotations(w))


def necklaces(alphabet, h):
    if h == 1:
        return [(a,) for a in alphabet]
    out = set()
    # iterate all words via base-|alphabet| counting
    n = len(alphabet)
    for code in range(n ** h):
        w = []
        c = code
        for _ in range(h):
            w.append(alphabet[c % n])
            c //= n
        out.add(necklace(tuple(w)))
    return sorted(out)


def primitive(w):
    return len(set(rotations(w))) == len(w)


def xval(a):  # binary encoding A=+1, C=-1
    return 1 if a == "A" else -1


def moments(w, L):
    h = len(w)
    x = [xval(a) for a in w]
    out = {}
    for s in range(1, 5):
        for rest in combinations(range(1, L), s - 1):
            J = (0,) + rest
            tot = 0
            for t in range(h):
                p = 1
                for j in J:
                    p *= x[(t + j) % h]
                tot += p
            out[J] = Fraction(tot, h)
    return out


def profile(w, L):
    h = len(w)
    cnt = Counter()
    for t in range(h):
        cnt[tuple(w[(t + j) % h] for j in range(L))] += 1
    return cnt


def shapes(L):
    out = []
    for s in range(1, 5):
        for rest in combinations(range(1, L), s - 1):
            out.append((0,) + rest)
    return out


# ---------- [D] gap-lemma instances ----------
# Binary moments: necklaces h <= 7, L = 2,3,4.
bin_neck = {h: [w for w in necklaces("AC", h) if primitive(w)]
            for h in range(2, 8)}
for L in (2, 3, 4):
    vecs = {}
    for h in range(max(2, L), 8):
        for w in bin_neck[h]:
            vecs[w] = moments(w, L)
    words = list(vecs)
    for i, w1 in enumerate(words):
        for w2 in words[i + 1:]:
            h, m = len(w1), len(w2)
            for J in shapes(L):
                d = abs(vecs[w1][J] - vecs[w2][J])
                if d:
                    ok(d >= Fraction(1, lcm(h, m)),
                       f"binary moment gap L={L} {w1} {w2} {J}")
                    if h == m:
                        ok(d >= Fraction(2, h),
                           f"binary parity gap L={L} {w1} {w2} {J}")
# DNA profiles: necklaces h <= 5, L = 2,3,4 (normalised D_L laws).
dna_neck = {h: [w for w in necklaces("ACGT", h) if primitive(w)]
            for h in range(2, 6)}
for L in (2, 3, 4):
    profs = {}
    for h in range(max(2, L), 6):
        for w in dna_neck[h]:
            c = profile(w, L)
            profs[w] = {p: Fraction(c.get(p, 0), h)
                        for p in c}
    words = list(profs)
    for i, w1 in enumerate(words):
        for w2 in words[i + 1:]:
            h, m = len(w1), len(w2)
            keys = set(profs[w1]) | set(profs[w2])
            for p in keys:
                d = abs(profs[w1].get(p, Fraction(0))
                        - profs[w2].get(p, Fraction(0)))
                if d:
                    ok(d >= Fraction(1, lcm(h, m)),
                       f"DNA profile gap L={L} p={p}")

# ---------- [E] DNA L4 instances ----------
# Fibre test over all DNA linear words of length h grouped by D_L
# multiset (Counter of windows); class necklaces have fibre = rotations.
for L in (2, 3, 4):
    class_vecs = {}
    for h in range(L, 7):
        groups = {}
        n_alpha = 4
        alpha = "ACGT"
        for code in range(n_alpha ** h):
            w = []
            c = code
            for _ in range(h):
                w.append(alpha[c % n_alpha])
                c //= n_alpha
            w = tuple(w)
            cnt = profile(w, L)
            key = tuple(sorted(cnt.items()))
            groups.setdefault(key, []).append(w)
        for key, members in groups.items():
            w0 = members[0]
            if not primitive(w0):
                continue
            rots = set(rotations(w0))
            if set(members) == rots and len(members) == h:
                c = profile(w0, L)
                vec = tuple(sorted(
                    (p, Fraction(n, h)) for p, n in c.items()))
                nw = necklace(w0)
                if vec in class_vecs:
                    ok(False, f"L4 instance collision L={L} "
                              f"{class_vecs[vec]} vs {nw}")
                class_vecs[vec] = nw
                ok(True, f"L4 instance registered L={L} h={h}")

# ---------- [F] C0 = 10^30 chain (Theorem B) ----------
C0 = 10 ** 30
cB = Fraction(1, 60000)   # imported lower bound (block C)
G = 10 ** 9
Lworst = 4
# (B0) U >= B: C0 cB >= (4/3) G
ok(Fraction(C0) * cB >= Fraction(4, 3) * G, "B0: C0 cB >= 4G/3")
# n >= 6 at promise scale: C0 * cB * 3^4 * 3 / 4 >= 6 (B>=3, t>=3, L<=4)
ok(Fraction(C0) * cB * 81 * 3 / 4 >= 6, "n>=6")
# (B1') batch1 union: lam^16 * 3 C0 cB G * 9 / (81920*13*L)^2 >= 49/100
lhs = lam ** 16 * 3 * C0 * cB * G * 9
ok(lhs >= Fraction(49, 100) * (81920 * 13 * Lworst) ** 2, "B1 batch1")
# (B3) tau2 <= 1: n2 >= 10(ti+6): chain C0*(1/60000)*81*t/(3*4) >=
# 10 * ((4/3) t + 2t) for all t >= 3: coefficient form.
ok(Fraction(C0) * 81 / (60000 * 12) >= 10 * Fraction(10, 3),
   "B3 tau2<=1 coefficient")
# (B2') tau2 < gamma0/4: lam^16 * 3 C0 cB G > 160^2 * 4608^2 * L^2
ok(lam ** 16 * 3 * C0 * cB * G > 160 ** 2 * 4608 ** 2 * Lworst ** 2,
   "B2 tau2<gamma0/4")
# gamma0 <= 1/4: lam^4/(16*B*U) with B,U >= 3
ok(lam ** 4 / (16 * 3 * 3) <= Fraction(1, 4), "gamma0<=1/4")

# ---------- [G] exponent algebra ----------
# completeness: 30(ti+6) >= 7(ti+1) for ti >= 3 (slope 23 > 0, ti=3 ok)
ok(23 * 3 + 180 - 7 >= 0, "completeness exponent at ti=3 (23ti>= -173)")
ok(30 - 7 > 0, "completeness exponent slope")
# ti <= (4/3) t for t >= 3: ceil(t) <= t+1 <= (4/3)t iff 3 <= t
ok(Fraction(4, 3) * 3 >= 3 + 1, "ti<=(4/3)t at t=3")
# ti/(ti+10) >= 3/13 for ti >= 3; ti/(ti+6) >= 1/3; ti/(ti+1) >= 3/4
ok(Fraction(3, 13) * 13 >= 3, "ti/(ti+10)>=3/13 form")
ok(Fraction(1, 3) * 6 >= 2, "ti/(ti+6)>=1/3 form")  # 3/(3+6)=1/3 endpoint
ok(Fraction(3, 4) * 4 >= 3, "ti/(ti+1)>=3/4 form")

# ---------- [H] Theorem E instance L=2, t=3 ----------
S = tuple("AAA") + tuple("CCCC")
gE = tuple("AAAACCC") + tuple("AACCCCC")
ok(len(S) == 7 and len(gE) == 14, "TheoremE lengths 7/14")
ok(primitive(S) and primitive(gE), "TheoremE primitive")
cS = profile(S, 2)
cg = profile(gE, 2)
ok(all(cg.get(p, 0) == 2 * n for p, n in cS.items())
   and all(n2 == 2 * cS.get(p, 0) for p, n2 in cg.items()),
   "D2(g)=2 D2(S)")
ok(necklace(S) != necklace(gE), "TheoremE distinct necklaces")
# S in C_506(2): fibre over all DNA words of length 7 is its rotations.
groups = {}
alpha = "ACGT"
for code in range(4 ** 7):
    w = []
    c = code
    for _ in range(7):
        w.append(alpha[c % 4])
        c //= 4
    w = tuple(w)
    key = tuple(sorted(profile(w, 2).items()))
    groups.setdefault(key, []).append(w)
keyS = tuple(sorted(cS.items()))
ok(set(groups[keyS]) == set(rotations(S)), "S fibre singleton L=2")

# ---------- [I] runtime integers ----------
for L in (2, 3, 4):
    ok(4 ** L <= 256, f"patterns 4^{L}<=256")
    ok((4 ** L) ** 2 <= 65536, f"matrix (4^{L})^2<=65536")
ok(n_shapes(4) * 4 <= 32, "batch1 shape-work constant <=32 per read-start")

print(f"OK ({CHECKS} exact checks)")
