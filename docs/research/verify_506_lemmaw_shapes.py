#!/usr/bin/env python3
"""Exact verifier for lemmaw-shapes-506.md (O7, route (a): O(1) candidate-chosen
order-4 shapes). Standard library only; integers and Fractions only; no
randomness; no floating point in any decision.

Blocks:
[A] primitive binary necklaces m=16 (brute-force rotation-minimum) vs the exact
    Lyndon formula; simple pool (distinct (L-1)-windows) at L=8.
[B] simple => singleton own-length L-fibre, brute-force Parikh enumeration,
    on every (g,S) pair used in [C]; plus the b-gt-l-lemmaw2 example word
    CAACAAACAAAA checked to have repeated 6-windows at L=7.
[C] named g-only shape rules defeated at L=8, m=16: for each rule, exhibit
    (g, S, J) with J = rule(g), S a distinct simple necklace, identical
    pattern profiles at J, and identical noisy J-marginals (exact Fractions).
[D] the window-collision rank bound of the counting proof, exhaustive at
    m=12, L=7: #{words: window_s = window_{s+d}} <= 2^{m-(L-1)/2}.
[E] counting thresholds: for q=1..6, the smallest L (with m=L^2) satisfying
    the three exact integer conditions of lemmaw-shapes-506.md Section 2
    (simple-fraction bound, union bound over shapes/profiles, and the
    monotonicity side conditions). Integer comparisons only.
[F] scale identities: noisy gap is exactly 0 on the [C] pairs (profile
    equality implies moment equality), and (15/14)^8 < 2, (14/15)^4 > 0
    (the Theorem S threshold scale; gap 0 is below it).
"""
from collections import Counter, defaultdict
import itertools
from fractions import Fraction

CHECKS = 0

def check(cond, msg=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)

# ---------- basic word utilities (binary: 0=A, 1=C) ----------
def sstr(w):
    return "".join("AC"[b] for b in w)

def rotations(w):
    m = len(w)
    return {tuple(w[(t + i) % m] for i in range(m)) for t in range(m)}

def primitive_necklaces(m):
    FULL = (1 << m) - 1
    out = []
    for x in range(1 << m):
        ok = True
        for s in range(1, m):
            r = ((x << s) & FULL) | (x >> (m - s))
            if r <= x:
                ok = False
                break
        if ok:
            out.append(tuple((x >> (m - 1 - i)) & 1 for i in range(m)))
    return out

def lyndon_count(m):
    s = 0
    for d in range(1, m + 1):
        if m % d:
            continue
        tmp = d
        primes = 0
        f = 2
        sf = True
        while f * f <= tmp:
            if tmp % f == 0:
                if (tmp // f) % f == 0:
                    sf = False
                tmp //= f
                primes += 1
            f += 1
        if tmp > 1:
            primes += 1
        mu = (-1) ** primes if sf else 0
        s += mu * (1 << (m // d))
    return s // m

def is_simple(w, L):
    m = len(w)
    k = L - 1
    seen = set()
    for t in range(m):
        win = 0
        for i in range(k):
            win = (win << 1) | w[(t + i) % m]
        if win in seen:
            return False
        seen.add(win)
    return True

def shapes(L):
    out = []
    for r in range(1, 5):
        for comb in itertools.combinations(range(1, L), r - 1):
            out.append((0,) + comb)
    return out

def profile_key(w, J):
    m = len(w)
    counts = [0] * (1 << len(J))
    for t in range(m):
        code = 0
        for j in J:
            code = (code << 1) | w[(t + j) % m]
        counts[code] += 1
    return tuple(counts)

def mu_J(w, J):
    m = len(w)
    s = 0
    for t in range(m):
        p = 1
        for j in J:
            p *= 1 if w[(t + j) % m] == 0 else -1
        s += p
    return s

def D_L(w, L):
    m = len(w)
    c = Counter()
    for t in range(m):
        c[tuple(w[(t + i) % m] for i in range(L))] += 1
    return c

def fibre_singleton(w, L):
    """Brute force over the Parikh class (binary): no non-rotation shares D_L."""
    m = len(w)
    target = D_L(w, L)
    kA = w.count(0)
    rots = rotations(w)
    for pos in itertools.combinations(range(m), kA):
        x = [1] * m
        for p in pos:
            x[p] = 0
        x = tuple(x)
        if D_L(x, L) == target and x not in rots:
            return False
    return True

def noisy_J_marginal(w, J):
    """Exact noisy pattern distribution at shape J under truth w (binary word,
    letters A=0,C=1 embedded in DNA {A,C,G,T}={0,1,2,3}; channel K(a,a)=19/20,
    K(a,b)=1/60). Returns dict output-tuple -> Fraction."""
    m = len(w)
    s = len(J)
    prof = profile_key(w, J)
    out = {}
    K = {}
    for a in range(4):
        for b in range(4):
            K[(a, b)] = Fraction(19, 20) if a == b else Fraction(1, 60)
    for code in range(1 << s):
        # pattern bits: most significant = J[0]
        pat = tuple((code >> (s - 1 - i)) & 1 for i in range(s))
        c = prof[code]
        if c == 0:
            continue
        weight = Fraction(c, m)
        for y in itertools.product(range(4), repeat=s):
            p = weight
            for i in range(s):
                p *= K[(pat[i], y[i])]
            out[y] = out.get(y, Fraction(0)) + p
    return out

# ---------- [A] enumeration ----------
m16 = primitive_necklaces(16)
check(len(m16) == lyndon_count(16), "Lyndon count m=16")
L8 = 8
pool = [w for w in m16 if is_simple(w, L8)]
check(len(pool) == 2638, f"simple pool m=16 L=8: {len(pool)}")
print(f"[A] necklaces(16)={len(m16)} simple(L=8)={len(pool)}")

# ---------- [B] simple => singleton fibre (instances) ----------
w_ex = tuple(0 if c == "A" else 1 for c in "CAACAAACAAAA")
wins6 = {tuple(w_ex[(t + i) % 12] for i in range(6)) for t in range(12)}
check(len(wins6) == 10, "CAACAAACAAAA has 10 distinct 6-windows (not simple)")
check(not is_simple(w_ex, 7), "example word not simple at L=7")

# ---------- [C] named rules defeated ----------
SH = shapes(L8)
prof = {i: [profile_key(w, J) for J in SH] for i, w in enumerate(pool)}
mus = {i: [mu_J(w, J) for J in SH] for i, w in enumerate(pool)}
# partner index per shape (first other simple necklace with same profile)
partner = []
for si in range(len(SH)):
    groups = defaultdict(list)
    for i in range(len(pool)):
        groups[prof[i][si]].append(i)
    d = {}
    for gv in groups.values():
        for i in gv:
            d[i] = next((j for j in gv if j != i), None)
    partner.append(d)

def rule_extreme_profile(i):
    # most extreme profile: maximize (largest cell count) * 2^{|J|} / m
    # (cell proportion relative to the uniform-pattern value 2^{-|J|})
    return max(range(len(SH)),
               key=lambda si: (max(prof[i][si]) * (1 << len(SH[si])), -si))

def rule_extreme_moment(i):
    return max(range(len(SH)), key=lambda si: (abs(mus[i][si]), -si))

def find_instance(choose, min_size=1, fixed_si=None):
    for i, w in enumerate(pool):
        si = fixed_si if fixed_si is not None else choose(i)
        if len(SH[si]) < min_size:
            continue
        j = partner[si][i]
        if j is not None:
            return i, j, si
    return None

instances = {}
r = find_instance(rule_extreme_profile, min_size=2)
check(r is not None, "EXTREME-PROFILE instance")
instances["EXTREME-PROFILE"] = r
r = find_instance(rule_extreme_moment, min_size=2)
check(r is not None, "EXTREME-MOMENT instance")
instances["EXTREME-MOMENT"] = r
r = find_instance(None, min_size=4, fixed_si=SH.index((0, 1, 2, 3)))
check(r is not None, "FIXED (0,1,2,3) instance")
instances["FIXED-(0,1,2,3)"] = r
r = find_instance(None, min_size=2, fixed_si=SH.index((0, L8 - 1)))
check(r is not None, "LAGMAX instance")
instances["LAGMAX-(0,7)"] = r

for name, (i, j, si) in instances.items():
    g, S = pool[i], pool[j]
    J = SH[si]
    check(g != S and rotations(g).isdisjoint(rotations(S)) or S not in rotations(g),
          name + ": distinct rotation classes")
    check(S not in rotations(g), name + ": S not a rotation of g")
    check(profile_key(g, J) == profile_key(S, J), name + ": profiles equal at J")
    check(mu_J(g, J) == mu_J(S, J), name + ": moments equal at J")
    check(noisy_J_marginal(g, J) == noisy_J_marginal(S, J),
          name + ": noisy J-marginals exactly equal")
    print(f"[C] {name}: g={sstr(g)} S={sstr(S)} J={J} "
          f"profile={profile_key(g, J)}")

# fibre-singleton brute force for every word appearing in [C]
seen_words = []
for (i, j, si) in instances.values():
    for w in (pool[i], pool[j]):
        if w not in seen_words:
            seen_words.append(w)
for w in seen_words:
    check(fibre_singleton(w, L8), f"singleton fibre: {sstr(w)}")
print(f"[B] singleton fibres verified for {len(seen_words)} words; "
      f"example word repeated-window check passed")

# ---------- [D] window-collision rank bound (finite spot check) ----------
mm, LL = 12, 7
kk = LL - 1
for d in range(1, mm):
    cnt = 0
    for mask in range(1 << mm):
        w = tuple((mask >> (mm - 1 - i)) & 1 for i in range(mm))
        eq = all(w[(i) % mm] == w[(i + d) % mm] for i in range(kk))
        if eq:
            cnt += 1
    # cnt <= 2^{mm-(LL-1)/2}  <=>  cnt^2 * 2^{LL-1} <= 2^{2mm}
    check(cnt * cnt * (1 << (LL - 1)) <= (1 << (2 * mm)),
          f"rank bound d={d}: cnt={cnt}")
print("[D] window-collision counts at m=12,L=7 all within 2^{m-(L-1)/2}")

# ---------- [E] counting thresholds (exact integers) ----------
# Conditions at (q, L), m = L^2 (Section 2 of the note):
#  (i)   L^8 <= 2^{L-3}                                  [simple fraction >= 1/2; audit repair R-A2]
#  (ii)  (q+1)*(4L^3)^q*(L^2+1)^{16q} * (2L^2) < 2^{L^2-1}   [union bound < |G|]
#  (iii) (L+1)^{35q+2} <= 2*L^{35q+2}                    [ratio monotonicity]
#  (iv)  (L+1)^8 <= 2*L^8                                [(i) persists]
def conds(q, L):
    c1 = L >= 3 and L ** 8 <= (1 << (L - 3))
    lhs2 = (q + 1) * (4 * L ** 3) ** q * (L * L + 1) ** (16 * q) * (2 * L * L)
    c2 = lhs2 < (1 << (L * L - 1))
    c3 = (L + 1) ** (35 * q + 2) <= 2 * L ** (35 * q + 2)
    c4 = (L + 1) ** 8 <= 2 * L ** 8
    return c1 and c2 and c3 and c4

thresholds = {}
for q in range(1, 7):
    L = 2
    while not conds(q, L):
        L += 1
    thresholds[q] = L
    # persistence spot-check on the next 50 values
    for L2 in range(L, L + 50):
        check(conds(q, L2), f"q={q} L={L2} persists")
    print(f"[E] q={q}: first L with (i)-(iv) = {L} (m=L^2={L*L}); "
          f"holds for L..L+49 (checked)")

# ---------- [F] scale identities ----------
check(Fraction(15, 14) ** 8 < 2, "(15/14)^8 < 2")
check(Fraction(14, 15) ** 4 > 0, "(14/15)^4 > 0")
for name, (i, j, si) in instances.items():
    g, S = pool[i], pool[j]
    J = SH[si]
    gap = abs(Fraction(mu_J(g, J), 16) - Fraction(mu_J(S, J), 16)) * Fraction(14, 15) ** len(J)
    check(gap == 0, name + ": noisy moment gap exactly 0")
print("[F] noisy gaps on [C] pairs exactly 0; (15/14)^8 < 2")

print(f"OK: {CHECKS} exact checks passed")
