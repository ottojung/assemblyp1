#!/usr/bin/env python3
"""Independent re-audit verifier for the Theorem OBS repairs (#506, O7).

Re-audit of the repairs R-A1-R-A5 applied to lemmaw-shapes-506.md after
lemmaw-shapes-review-506.md.  Standard library only; integers and
fractions.Fraction only; no randomness; no floating point in any decision.
No code is shared with verify_506_lemmaw_shapes.py,
verify_506_lemmaw_shapes_audit.py or the notes: the fibre test here is a
brute-force grouping of all binary words by their circular L-window
multiset, the read joint is projected from the DNA channel by hand, and the
counting inequalities are re-derived from the displayed conditions.

Blocks:
[A] the L=5 marginal counterexample of the old Section 3 sentence, recomputed:
    AAAACCACCC vs AAACAACCCC are simple, primitive, non-rotations, both in
    C_506(5), with equal profiles at J1=(0,1) and J2=(0,2), equal noisy
    per-shape marginals, different (0,1,2)-profiles, and per-read joint law of
    (Y_J1,Y_J2) of total variation exactly 5488/16875.
[B] factored-check counterexample: with F={J1,J2} the check "accept iff the
    empirical count of CA at J1 is 0 and of CC at J2 is 0" is a fixed function
    of the empirical profiles only; the two truths have the same predicted
    profiles at F, yet the acceptance probability is
    (255707/360000)^n under AAAACCACCC and (679313/1080000)^n under
    AAACAACCCC.  So equal profiles at F do not give equal acceptance.
[C] the marginal counting thresholds: conditions (i)-(iv) exactly, minimal L
    for q=1..6 equals 53,104,154,205,255,306 under both forms of (ii), fails
    at L0-1, persists to L0+199; exact ratio-step inequalities (middle factor
    < 1, the reversed (L^2+1) comparison, the A-ratio bound, the B ratio); the
    L=47 witness separating old (i) from repaired (i).
[D] the joint-profile repair of [B]: replacing (m+1)^(16q) by (m+1)^(16^q)
    gives minimal L = 53,104,257,1155 for q=1..4 (q=1,2 unchanged).
[E] scale identities: (15/14)^8 < 2 and N_sh <= 4L^3.
"""
from collections import Counter, defaultdict
from fractions import Fraction
import itertools

CHECKS = 0


def check(cond, msg=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------- words (binary: 0 = A, 1 = C) ----------
def wof(s):
    return tuple(0 if ch == "A" else 1 for ch in s)


def rotations(w):
    m = len(w)
    return {tuple(w[(t + i) % m] for i in range(m)) for t in range(m)}


def primitive(w):
    return len(rotations(w)) == len(w)


def cwin(w, t, k):
    m = len(w)
    return tuple(w[(t + i) % m] for i in range(k))


def simple(w, L):
    m = len(w)
    return len({cwin(w, t, L - 1) for t in range(m)}) == m


def prof(w, J):
    m = len(w)
    out = Counter()
    for t in range(m):
        out[tuple(w[(t + j) % m] for j in J)] += 1
    return dict(out)


def fibre_bruteforce(w, L):
    """All binary words of length m with the same circular L-window multiset
    as w, by grouping every length-m word; returns that group."""
    m = len(w)
    groups = defaultdict(list)
    for x in itertools.product((0, 1), repeat=m):
        groups[tuple(sorted(Counter(cwin(x, t, L) for t in range(m)).items()))].append(x)
    key = tuple(sorted(Counter(cwin(w, t, L) for t in range(m)).items()))
    return set(groups[key])


# ---------- DNA channel, epsilon = 1/20 ----------
CH = {(a, b): (Fraction(19, 20) if a == b else Fraction(1, 60))
      for a in range(4) for b in range(4)}


def read_joint(w, L, coords):
    """Exact joint law of one read's letters at coords: uniform start, each
    read coordinate through K once (shared coordinates drawn once)."""
    m = len(w)
    out = defaultdict(Fraction)
    for t in range(m):
        clean = cwin(w, t, L)
        for y in itertools.product(range(4), repeat=len(coords)):
            p = Fraction(1, m)
            for i, pos in enumerate(coords):
                p *= CH[(clean[pos], y[i])]
            out[y] += p
    return dict(out)


def marginal(joint, i):
    out = defaultdict(Fraction)
    for key, p in joint.items():
        out[key[i]] += p
    return dict(out)


# ---------- [A] the L=5 counterexample ----------
g = wof("AAAACCACCC")
S = wof("AAACAACCCC")
L5 = 5
J1, J2 = (0, 1), (0, 2)

check(simple(g, L5) and simple(S, L5), "both simple at L=5")
check(primitive(g) and primitive(S), "both primitive")
check(S not in rotations(g), "distinct rotation classes")
check(prof(g, J1) == prof(S, J1), "equal profiles at (0,1)")
check(prof(g, J2) == prof(S, J2), "equal profiles at (0,2)")
check(prof(g, (0, 1, 2)) != prof(S, (0, 1, 2)), "triple profiles differ")

for w, name in ((g, "g"), (S, "S")):
    fib = fibre_bruteforce(w, L5)
    check(fib == rotations(w), name + " has singleton own-length fibre (brute force)")

coords = (0, 1, 2)
joint_g = read_joint(g, L5, coords)
joint_S = read_joint(S, L5, coords)


def pair_law(joint):
    """Project a triple law to the pair (Y_(0,1), Y_(0,2))."""
    out = defaultdict(Fraction)
    for y, p in joint.items():
        out[(y[0:2], (y[0], y[2]))] += p
    return dict(out)


pair_g, pair_S = pair_law(joint_g), pair_law(joint_S)
check(marginal(pair_g, 0) == marginal(pair_S, 0), "noisy (0,1)-marginal equal")
check(marginal(pair_g, 1) == marginal(pair_S, 1), "noisy (0,2)-marginal equal")
tv = sum(abs(pair_g.get(k, Fraction(0)) - pair_S.get(k, Fraction(0)))
         for k in set(pair_g) | set(pair_S)) / 2
check(tv == Fraction(5488, 16875), "joint TV exactly 5488/16875: %s" % tv)
check(tv > 0, "TV positive")
print("[A] L=5 pair: equal per-shape marginals, per-read joint TV =", tv)


# ---------- [B] factored-check counterexample ----------
# check: accept iff  count_{J1}[CA] = 0  and  count_{J2}[CC] = 0
# over n iid reads; a function of the two empirical profiles only.
p_ca, p_cc = (1, 0), (1, 1)


def zero_event(joint):
    """P(one read avoids CA at J1 and CC at J2)."""
    tot = Fraction(0)
    for y, p in joint.items():
        pat1 = (y[0], y[1])
        pat2 = (y[0], y[2])
        if pat1 != p_ca and pat2 != p_cc:
            tot += p
    return tot


a = zero_event(joint_g)
b = zero_event(joint_S)
check(a == Fraction(255707, 360000), "a exact: %s" % a)
check(b == Fraction(679313, 1080000), "b exact: %s" % b)
check(a != b, "one-read zero-event probabilities differ")
check(prof(g, J1) == prof(S, J1) and prof(g, J2) == prof(S, J2),
      "the check's predicted profiles are the same for both truths")
for n in range(1, 7):
    check(a ** n != b ** n, "acceptance probabilities differ at n=%d" % n)
print("[B] factored check: P_accept = a^n vs b^n, a=%s, b=%s (differ for every n >= 1)"
      % (a, b))


# ---------- [C] marginal counting thresholds and ratio steps ----------
def cond_i(L):
    return L ** 8 <= 2 ** (L - 3)


def A_marg(q, L):
    return (q + 1) * (4 * L ** 3) ** q * (L * L + 1) ** (16 * q) * (2 * L * L)


def cond_ii(q, L, note_form=True):
    return A_marg(q, L) < 2 ** (L * L - (1 if note_form else 0))


def cond_iii(q, L):
    return (L + 1) ** (35 * q + 2) <= 2 * L ** (35 * q + 2)


def cond_iv(L):
    return (L + 1) ** 8 <= 2 * L ** 8


def all_conds(q, L, note_form=True):
    return cond_i(L) and cond_ii(q, L, note_form) and cond_iii(q, L) and cond_iv(L)


CLAIMED = {1: 53, 2: 104, 3: 154, 4: 205, 5: 255, 6: 306}
for q in range(1, 7):
    for note_form in (True, False):
        L = 3
        while not all_conds(q, L, note_form):
            L += 1
        check(L == CLAIMED[q], "q=%d threshold %d != %d" % (q, L, CLAIMED[q]))
        check(not all_conds(q, L - 1, note_form), "q=%d fails at L0-1" % q)
        for L2 in range(L, L + 200):
            check(all_conds(q, L2, note_form), "q=%d persists at %d" % (q, L2))
    # condition (iii) alone is binding at the claimed threshold
    L = 3
    while not cond_iii(q, L):
        L += 1
    check(L == CLAIMED[q], "q=%d: (iii) alone gives %d" % (q, L))
print("[C] thresholds 53/104/154/205/255/306 recomputed under repaired (i); "
      "condition (iii) is binding")

# exact ratio-step checks
for q in range(1, 7):
    for L in range(CLAIMED[q], CLAIMED[q] + 200):
        # middle factor ((L+1)^2+1)/(L^2+1) < 1
        check((L + 1) ** 2 + 1 > L * L + 1, "middle factor < 1")
        # the note's displayed comparison is reversed
        check((L * L + 1) * (L + 1) ** 2 > L * L * ((L + 1) ** 2 + 1),
              "displayed (L^2+1) comparison is reversed")
        # A(L+1)/A(L) <= ((L+1)/L)^(35q+2), cross-multiplied
        check(A_marg(q, L + 1) * L ** (35 * q + 2)
              <= A_marg(q, L) * (L + 1) ** (35 * q + 2), "A-ratio bound")
        # B(L+1)/B(L) = 2^(2L+1)
        check(2 ** (2 * L + 1) == 2 ** ((L + 1) ** 2) // 2 ** (L ** 2), "B ratio")
        # under (iii) the A/B ratio does not increase
        if cond_iii(q, L):
            check(A_marg(q, L + 1) * 2 ** (L * L)
                  <= A_marg(q, L) * 2 ** ((L + 1) ** 2), "A/B nonincreasing")
print("[C] ratio steps exact for q=1..6 on [L0, L0+199]")

# L = 47: old (i) holds, repaired (i) fails, and the old bound is only 2^{-1/2}
check(47 ** 8 <= 2 ** 45 and not (47 ** 8 <= 2 ** 44), "L=47 separates old (i) from (i')")
check(4 * 47 ** 8 > 2 ** 46, "at L=47 the simple fraction bound exceeds 1/2")
check(cond_i(CLAIMED[1]) and 2 * CLAIMED[1] ** 4 <= 2 ** ((CLAIMED[1] - 1) // 2),
      "at L=53 repaired (i) gives <= 1/2")


# ---------- [D] joint-profile repair ----------
def A_joint(q, L):
    return (q + 1) * (4 * L ** 3) ** q * (L * L + 1) ** (16 ** q) * (2 * L * L)


def all_joint(q, L):
    return cond_i(L) and A_joint(q, L) < 2 ** (L * L) and cond_iii(q, L) and cond_iv(L)


JOINT = {1: 53, 2: 104, 3: 257, 4: 1155}
for q in (1, 2, 3, 4):
    lo, hi = max(3, CLAIMED[q]), 20000
    # binary search above the (iii) threshold, where A/B is nonincreasing
    while lo < hi:
        mid = (lo + hi) // 2
        if all_joint(q, mid):
            hi = mid
        else:
            lo = mid + 1
    check(lo == JOINT[q], "joint q=%d threshold %d != %d" % (q, lo, JOINT[q]))
    check(all_joint(q, lo) and not all_joint(q, lo - 1), "joint q=%d tight" % q)
check(JOINT[1] == CLAIMED[1] and JOINT[2] == CLAIMED[2], "q=1,2 unchanged")
print("[D] joint-profile thresholds q=1..4: 53, 104, 257, 1155 (q=1,2 unchanged)")


# ---------- [E] scale identities ----------
check(Fraction(15, 14) ** 8 < 2, "(15/14)^8 < 2")
for L in range(2, 101):
    nsh = sum(len(list(itertools.combinations(range(L - 1), s - 1))) for s in range(1, 5))
    check(nsh <= 4 * L ** 3, "N_sh <= 4L^3 at L=%d" % L)
print("[E] (15/14)^8 < 2; N_sh <= 4L^3 for L=2..100")

print("OK: %d exact checks passed" % CHECKS)
