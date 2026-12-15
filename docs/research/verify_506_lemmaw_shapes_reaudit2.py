#!/usr/bin/env python3
"""Second independent re-audit verifier for Theorem OBS (#506, O7).

Written from scratch for this packet; no code reused from
verify_506_lemmaw_shapes.py / _audit.py / _reaudit.py.
Standard library only; integers and fractions.Fraction only;
no randomness; no floating point in any decision.

Blocks:
[A] L=5 pair AAAACCACCC / AAACAACCCC: simplicity, primitivity,
    brute-force singleton fibres over all 1024 binary words, equal
    (0,1)- and (0,2)-profiles, different (0,1,2)-profile, equal noisy
    per-shape marginals, per-read joint TV of ((0,1),(0,2)) patterns.
[B] The explicit factored check refuting "equal per-shape profiles
    imply equal acceptance": accept iff empirical CA-count at (0,1)
    and empirical CC-count at (0,2) are both zero.  One-read
    probabilities a (truth g) and b (truth S) recomputed exactly;
    a^n != b^n for every n checked (a > b > 0).
[C] Marginal thresholds: exact conditions (i) L^8<=2^(L-3),
    (iv) (L+1)^8<=2L^8, (iii) (L+1)^(35q+2)<=2L^(35q+2),
    (ii) A_m(q,L) < 2^(L^2-1) (note form) and < 2^(L^2) (exact form).
    Minimal L for q=1..6 is 53,104,154,205,255,306; (iii) fails for
    every smaller L (exact scan); all conditions hold on
    [L0, L0+200].  The middle-factor bound used for persistence is
    checked in its corrected form, and the literal "< 1" form is
    shown false.
[D] Joint-profile repair: A_J(q,L) with (L^2+1)^(16^q), condition
    (ii') A_J < 2^(L^2), plus the joint persistence condition
    (iiiJ) ((L+1)/L)^(3q+2+2*16^q) <= 2^(2L+1), cross-multiplied.
    Thresholds under the note's condition set (i),(ii'),(iii),(iv)
    are 53,104,257,1155 for q=1..4; failure at L0-1 is by (iii) for
    q=1,2 and by (ii') for q=3,4; (iiiJ) holds at each L0 (first at
    5,19,77,308) and is what makes (ii') persist.  Exact conditions
    checked on [L0, L0+50].  Minimality for q=3,4: (ii') fails at
    L0-1; on [first(iiiJ), L0-1] the ratio A_J/2^(L^2) is
    nonincreasing (iiiJ + middle-factor lemma, both checked), and
    below first(iiiJ) the single factor (L^2+1)^(16^q) already
    exceeds 2^(L^2) (crude exact bound checked).  No explicit
    threshold is asserted for q>=5 (existence only).
[E] Scale/count identities: (15/14)^8 < 2; N_sh <= 4L^3.
"""
import itertools
import math
from collections import Counter, defaultdict
from fractions import Fraction

NCHK = [0]


def ok(cond, msg):
    NCHK[0] += 1
    if not cond:
        raise AssertionError(msg)


# ============================ words ============================
# Binary letters A=0, C=1 embedded in DNA indices 0..3 (A,C,G,T).
def word(s):
    return tuple(0 if c == "A" else 1 for c in s)


def rotations(w):
    m = len(w)
    return {w[t:] + w[:t] for t in range(m)}


def window(w, t, k):
    m = len(w)
    return tuple(w[(t + i) % m] for i in range(k))


def profile(w, J):
    m = len(w)
    c = Counter()
    for t in range(m):
        c[tuple(w[(t + j) % m] for j in J)] += 1
    return dict(c)


def fibre(w, L):
    """All binary words of length len(w) sharing w's circular L-window
    multiset, by exhaustive grouping of all 2^m words."""
    m = len(w)
    groups = {}
    for x in itertools.product((0, 1), repeat=m):
        key = tuple(sorted(Counter(window(x, t, L) for t in range(m)).items()))
        groups.setdefault(key, set()).add(x)
    key = tuple(sorted(Counter(window(w, t, L) for t in range(m)).items()))
    return groups[key]


# ============================ DNA channel ============================
# epsilon = 1/20 symmetric substitution on 4 letters.
STAY = Fraction(19, 20)
MOVE = Fraction(1, 60)


def trans(a, b):
    return STAY if a == b else MOVE


def read_law(w, L, coords):
    """Exact law of one noisy read restricted to coords (offsets from
    the uniform start); letters outside coords are irrelevant."""
    m = len(w)
    law = defaultdict(Fraction)
    for t in range(m):
        clean = window(w, t, L)
        for y in itertools.product(range(4), repeat=len(coords)):
            p = Fraction(1, m)
            for i, pos in enumerate(coords):
                p *= trans(clean[pos], y[i])
            law[y] += p
    return dict(law)


def proj_pair(law):
    out = defaultdict(Fraction)
    for (a, b, c), p in law.items():
        out[((a, b), (a, c))] += p
    return dict(out)


def proj_one(pairlaw, slot):
    out = defaultdict(Fraction)
    for key, p in pairlaw.items():
        out[key[slot]] += p
    return dict(out)


# ============================ [A] L=5 pair ============================
G = word("AAAACCACCC")
S = word("AAACAACCCC")
m5, L5 = 10, 5
J1, J2 = (0, 1), (0, 2)
ok(len({window(G, t, L5 - 1) for t in range(m5)}) == m5, "G simple")
ok(len({window(S, t, L5 - 1) for t in range(m5)}) == m5, "S simple")
ok(len(rotations(G)) == m5 and len(rotations(S)) == m5, "both primitive")
ok(S not in rotations(G), "distinct necklaces")
ok(fibre(G, L5) == rotations(G), "G singleton fibre (exhaustive)")
ok(fibre(S, L5) == rotations(S), "S singleton fibre (exhaustive)")
ok(profile(G, J1) == profile(S, J1), "equal (0,1) profiles")
ok(profile(G, J2) == profile(S, J2), "equal (0,2) profiles")
ok(profile(G, (0, 1, 2)) != profile(S, (0, 1, 2)), "triple profiles differ")

lawG = read_law(G, L5, (0, 1, 2))
lawS = read_law(S, L5, (0, 1, 2))
pairG, pairS = proj_pair(lawG), proj_pair(lawS)
ok(proj_one(pairG, 0) == proj_one(pairS, 0), "noisy (0,1) marginals equal")
ok(proj_one(pairG, 1) == proj_one(pairS, 1), "noisy (0,2) marginals equal")
tv = sum(abs(pairG.get(k, Fraction(0)) - pairS.get(k, Fraction(0)))
         for k in set(pairG) | set(pairS)) / 2
ok(tv == Fraction(5488, 16875), "per-read joint TV = 5488/16875, got %s" % tv)
print("[A] L=5 pair ok; joint TV =", tv)

# ============================ [B] factored check ============================
# F = {(0,1),(0,2)} (constant rule); accept iff no CA at (0,1) and no CC
# at (0,2) in any of the n reads.  Function of empirical profiles only.
def clean_read_prob(law):
    tot = Fraction(0)
    for (a, b, c), p in law.items():
        if (a, b) != (1, 0) and (a, c) != (1, 1):
            tot += p
    return tot


pa = clean_read_prob(lawG)
pb = clean_read_prob(lawS)
ok(pa == Fraction(255707, 360000), "a exact, got %s" % pa)
ok(pb == Fraction(679313, 1080000), "b exact, got %s" % pb)
ok(Fraction(0) < pb < pa < 1, "0 < b < a < 1")
ok(profile(G, J1) == profile(S, J1) and profile(G, J2) == profile(S, J2),
   "predicted profiles equal for the check")
for n in range(1, 13):
    ok(pa ** n != pb ** n, "acceptance differs at n=%d" % n)
    ok(pa ** n > pb ** n, "a^n > b^n at n=%d" % n)
print("[B] factored check ok; a=%s b=%s, a^n>b^n for n=1..12" % (pa, pb))

# ============================ conditions ============================
def ci(L):
    return L ** 8 <= 2 ** (L - 3)


def civ(L):
    return (L + 1) ** 8 <= 2 * L ** 8


def ciii_old(q, L):
    return (L + 1) ** (35 * q + 2) <= 2 * L ** (35 * q + 2)


def Amarg(q, L):
    return (q + 1) * (4 * L ** 3) ** q * (L * L + 1) ** (16 * q) * (2 * L * L)


def Ajoint(q, L):
    return (q + 1) * (4 * L ** 3) ** q * (L * L + 1) ** (16 ** q) * (2 * L * L)


def cii_marg(q, L, note_form):
    return Amarg(q, L) < 2 ** (L * L - (1 if note_form else 0))


def cii_joint(q, L):
    return Ajoint(q, L) < 2 ** (L * L)


def Ej(q):
    return 3 * q + 2 + 2 * (16 ** q)


def ciii_joint(q, L):
    e = Ej(q)
    return (L + 1) ** e <= 2 ** (2 * L + 1) * L ** e


def middle_lemma(L):
    # ((L+1)^2+1)/(L^2+1) <= ((L+1)/L)^2, cross-multiplied exactly.
    return L * L * ((L + 1) ** 2 + 1) <= (L + 1) ** 2 * (L * L + 1)


# ============================ [C0] rank bound ============================
# Equality graph for window_s = window_{s+d} on Z_m: edges {x, x+d} for
# x = s .. s+L-2 (mod m).  Rank = m - (#components); the number of words
# satisfying the equalities is 2^(m-rank).  Check 2*rank >= L-1
# exhaustively at (m,L) = (12,7), (10,5), and by brute word count at
# (10,5) for windows at starts 0 and d.
def graph_rank(m, L, s, d):
    parent = list(range(m))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for i in range(L - 1):
        x, y = (s + i) % m, (s + d + i) % m
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[rx] = ry
    return m - len({find(a) for a in range(m)})


for (mm, LL) in ((12, 7), (10, 5)):
    for s in range(mm):
        for d in range(1, mm):
            r = graph_rank(mm, LL, s, d)
            ok(2 * r >= LL - 1, "rank bound at m=%d L=%d s=%d d=%d" % (mm, LL, s, d))
for d in range(1, 10):
    cnt = 0
    for x in itertools.product((0, 1), repeat=10):
        if window(x, 0, 4) == window(x, d, 4):
            cnt += 1
    ok(cnt == 2 ** (10 - graph_rank(10, 5, 0, d)),
       "word count = 2^(m-rank) at d=%d" % d)
print("[C0] rank bound exhaustive at (12,7),(10,5); word counts match")

# ============================ [C] marginal thresholds ============================
MARG = {1: 53, 2: 104, 3: 154, 4: 205, 5: 255, 6: 306}
for q, L0 in MARG.items():
    # (iii) fails for every L < L0 (exact scan; (iii) is binding).
    for L in range(3, L0):
        ok(not ciii_old(q, L), "marginal q=%d (iii) fails at %d" % (q, L))
    for note_form in (True, False):
        ok(ci(L0) and civ(L0) and ciii_old(q, L0) and cii_marg(q, L0, note_form),
           "marginal q=%d conditions at L0=%d note_form=%s" % (q, L0, note_form))
    ok(not cii_marg(q, L0 - 1, True) or not ciii_old(q, L0 - 1),
       "marginal q=%d fails at L0-1" % q)
    for L in range(L0, L0 + 201):
        ok(ci(L) and civ(L) and ciii_old(q, L) and cii_marg(q, L, True),
           "marginal q=%d persists at %d" % (q, L))
print("[C] marginal thresholds", MARG, "ok (both (ii) forms; +200 range)")

# Middle factor: the literal "< 1" claim is false; the squared-ratio
# bound used in persistence is true.
for L in range(3, 400):
    ok((L + 1) ** 2 + 1 > L * L + 1, "middle factor > 1 (literal <1 false) at %d" % L)
    ok(middle_lemma(L), "middle factor <= ((L+1)/L)^2 at %d" % L)
# (i): old form L^8<=2^(L-2) holds at 47, repaired fails there.
ok(47 ** 8 <= 2 ** 45 and not ci(47), "L=47 separates old/new (i)")
ok(ci(48), "(i) first holds at 48")
for L in range(3, 48):
    ok(not ci(L), "(i) fails below 48 at %d" % L)
print("[C] middle-factor correction and condition (i) ok")

# ============================ [D] joint thresholds ============================
JOINT = {1: 53, 2: 104, 3: 257, 4: 1155}
FIRST_IIIJ = {1: 5, 2: 19, 3: 77, 4: 308}
for q, L0 in JOINT.items():
    # (iiiJ) first holds exactly at FIRST_IIIJ[q]: fails at -1 (hence at
    # every smaller L, since ((L+1)/L)^E decreases and 2^(2L+1)
    # increases), holds at the point and at L0.
    f = FIRST_IIIJ[q]
    ok(ciii_joint(q, f) and not ciii_joint(q, f - 1),
       "q=%d (iiiJ) first at %d" % (q, f))
    ok(ciii_joint(q, L0), "q=%d (iiiJ) at L0" % q)
    # All note conditions + (iiiJ) at L0; finite persistence range.
    ok(ci(L0) and civ(L0) and ciii_old(q, L0) and cii_joint(q, L0),
       "joint q=%d conditions at L0" % q)
    for L in range(L0, L0 + 51):
        ok(ci(L) and civ(L) and ciii_old(q, L) and cii_joint(q, L)
           and ciii_joint(q, L), "joint q=%d persists at %d" % (q, L))
    # Failure at L0-1, with the binding condition identified.
    if q <= 2:
        ok(not ciii_old(q, L0 - 1), "joint q=%d: old (iii) fails at L0-1" % q)
        ok(cii_joint(q, L0 - 1), "joint q=%d: (ii') already holds at L0-1" % q)
    else:
        ok(not cii_joint(q, L0 - 1), "joint q=%d: (ii') fails at L0-1" % q)
print("[D] joint thresholds", JOINT, "ok at L0 and [L0, L0+50]")

# Minimality for q=3,4 over ALL L < L0.
for q in (3, 4):
    L0, f = JOINT[q], FIRST_IIIJ[q]
    # Below f: single factor (L^2+1)^(16^q) alone exceeds 2^(L^2):
    # L^2+1 >= 10 > 2^3 for L>=3, and 3*16^q > (f-1)^2 >= L^2.
    ok(2 ** 3 < 10 <= 3 * 3 + 1, "q=%d crude base bound" % q)
    ok(3 * (16 ** q) > (f - 1) ** 2, "q=%d crude exponent bound" % q)
    for L in range(L0 - 1, f - 1, -1):
        ok(middle_lemma(L), "q=%d middle lemma at %d" % (q, L))
        ok((L + 2) * L < (L + 1) ** 2, "q=%d ratio decrease at %d" % (q, L))
    # With (iiiJ) holding on [f, L0-1] (persistence of (iiiJ) by the
    # ratio-decrease identity just checked) and the middle lemma,
    # A_J(L+1)/A_J(L) <= ((L+1)/L)^Ej <= 2^(2L+1) = B ratio, so
    # A_J/2^(L^2) is nonincreasing there; failure at L0-1 therefore
    # gives failure at every L in [f, L0-1].
    ok(not cii_joint(q, L0 - 1), "q=%d (ii') fails at L0-1 (minimality anchor)" % q)
print("[D] joint minimality q=3,4 ok")

# q=1,2 minimality under the note's condition set is by old (iii),
# scanned exhaustively in [C] (same L0 values).
for q in (1, 2):
    for L in range(3, JOINT[q]):
        ok(not ciii_old(q, L), "joint q=%d old (iii) fails at %d" % (q, L))
# Remark: for q=2, old (iii) is redundant once (iiiJ) is used:
# (i),(iv),(iiiJ),(ii') already hold at L=55 and (ii') fails at 54.
ok(ci(55) and civ(55) and ciii_joint(2, 55) and cii_joint(2, 55),
   "q=2 repaired joint set holds at 55")
ok(not cii_joint(2, 54), "q=2 (ii') fails at 54")
print("[D] q=1,2 minimality (old (iii)) and q=2 sharpness remark ok")

# No explicit q>=5 threshold is checked/asserted here: Ajoint(5,L)
# would need (L^2+1)^(16^5); existence is by the limit argument.
ok(Ej(5) == 2097169 and 16 ** 5 == 1048576, "q=5 exponent scale")

# ============================ [E] scale identities ============================
ok(Fraction(15, 14) ** 8 < 2, "(15/14)^8 < 2")
for L in range(2, 201):
    nsh = sum(math.comb(L - 1, s - 1) for s in range(1, 5))
    ok(nsh <= 4 * L ** 3, "N_sh <= 4L^3 at L=%d" % L)
print("[E] scale identities ok")

print("OK: %d exact checks passed" % NCHK[0])
