#!/usr/bin/env python3
"""Independent exact audit verifier for lemmaw-shapes-506.md (Theorem OBS).

Written independently of verify_506_lemmaw_shapes.py: no shared code.
Standard library only; integers and Fractions only; no randomness.

Blocks:
[A] primitive binary necklaces m=16 (own rotation-minimum enumeration) vs an
    own Moebius/Lyndon count; simple pool (distinct (L-1)-windows) at L=8.
[B] simple => singleton own-length L-fibre, tested by own Eulerian-circuit
    enumeration on the de Bruijn multigraph (different method from the
    author's Parikh enumeration), on all words used in [C] and in [F];
    plus the CAACAAACAAAA repeated-window instance.
[C] the four named-rule instances listed in lemmaw-shapes-506.md Section 5
    recomputed from the printed strings: simplicity, distinct rotation
    classes, identical clean profiles and identical exact noisy marginals.
[D] window-collision rank bound via own union-find rank computation:
    #{words : window_0 = window_d} == 2^{m-rank} and 2*rank >= L-1,
    exhaustive at (m,L) = (12,7) and (10,5).
[E] counting thresholds recomputed exactly under the repaired condition
    (i') L^8 <= 2^{L-3} (the note's (i) L^8 <= 2^{L-2} only gives simple
    fraction >= 1 - 2^{-1/2}, not >= 1/2), both with the note's form of
    condition (ii) and with the exact form (3); failure at threshold-1;
    persistence spot-checks; exact checks of the ratio-persistence steps
    (including that the note's displayed (L^2+1) comparison is reversed
    while the needed weaker bound holds), and a witness L where the old
    (i) holds but (i') fails.
[F] counterexample to the note Section 3 identical-joint-law sentence:
    at L=5, m=10, two simple primitive words with equal profiles at
    J1=(0,1) and J2=(0,2) but different (0,1,2)-profiles, equal per-shape
    noisy marginals, and different per-read joint laws (exact TV > 0,
    computed by full enumeration over starts and channel outputs).
[G] scale identities: (15/14)^8 < 2; shape count N_sh <= 4L^3, L=2..100.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb
import itertools

CHECKS = 0


def check(cond, msg=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------- own word utilities (binary letters 0=A, 1=C) ----------
def rotations(w):
    m = len(w)
    return [tuple(w[(t + i) % m] for i in range(m)) for t in range(m)]


def is_primitive(w):
    m = len(w)
    return len(set(rotations(w))) == m


def window(w, t, k):
    m = len(w)
    return tuple(w[(t + i) % m] for i in range(k))


def is_simple(w, L):
    m = len(w)
    return len({window(w, t, L - 1) for t in range(m)}) == m


def word(s):
    return tuple(0 if c == "A" else 1 for c in s)


def profile(w, J):
    m = len(w)
    c = Counter()
    for t in range(m):
        c[tuple(w[(t + j) % m] for j in J)] += 1
    return c


def mu_J(w, J):
    m = len(w)
    total = 0
    for t in range(m):
        p = 1
        for j in J:
            p *= 1 if w[(t + j) % m] == 0 else -1
        total += p
    return total


# channel on DNA letters {A,C,G,T} coded 0..3; binary letters are 0,1
K = {(a, b): (Fraction(19, 20) if a == b else Fraction(1, 60))
     for a in range(4) for b in range(4)}


def noisy_marginal(w, J):
    """Exact noisy pattern law at one shape J in one read, own code:
    average over uniform starts, push clean pattern through K^{tensor |J|}."""
    m = len(w)
    out = defaultdict(Fraction)
    prof = profile(w, J)
    for pat, cnt in prof.items():
        base = Fraction(cnt, m)
        for y in itertools.product(range(4), repeat=len(J)):
            p = base
            for i in range(len(J)):
                p *= K[(pat[i], y[i])]
            out[y] += p
    return dict(out)


def fibre_singleton_euler(w, L):
    """Own test: enumerate Eulerian circuits of the de Bruijn multigraph
    whose edges are the L-windows of w (vertices = (L-1)-mers). Returns
    True iff all circuits lie in a single rotation class."""
    m = len(w)
    edges = Counter(window(w, t, L) for t in range(m))  # (u_vertex, letter) via window
    # adjacency: vertex v (length L-1 tuple) --letter--> vertex v[1:]+(letter,)
    adj = defaultdict(Counter)
    for win, cnt in edges.items():
        adj[win[:-1]][win[-1]] = cnt
    start = window(w, 0, L - 1)
    classes = set()
    # iterative DFS over edge copies; letters sequence defines the word
    stack = [(start, [], {v: Counter(c) for v, c in adj.items()})]
    while stack:
        v, letters, rem = stack.pop()
        if len(letters) == m:
            if v == start:
                x = tuple(letters)
                classes.add(min(rotations(x)))
                if len(classes) > 1:
                    return False
            continue
        for letter, cnt in list(rem.get(v, {}).items()):
            if cnt <= 0:
                continue
            rem2 = {u: Counter(c) for u, c in rem.items()}
            rem2[v][letter] -= 1
            stack.append((v[1:] + (letter,), letters + [letter], rem2))
    return len(classes) == 1


# ---------- [A] enumeration ----------
def primitive_necklaces_bruteforce(m):
    out = []
    for x in range(1 << m):
        w = tuple((x >> (m - 1 - i)) & 1 for i in range(m))
        if min(rotations(w)) == w and is_primitive(w):
            out.append(w)
    return out


def lyndon_count_own(m):
    # (1/m) sum_{d|m} mu(d) 2^{m/d}, mu from squarefree kernel parity
    total = 0
    for d in range(1, m + 1):
        if m % d:
            continue
        n = d
        mu = 1
        p = 2
        while p * p <= n:
            if n % p == 0:
                n //= p
                if n % p == 0:
                    mu = 0
                    break
                mu = -mu
            p += 1
        if mu != 0 and n > 1:
            mu = -mu
        total += mu * (1 << (m // d))
    return total // m


m16 = primitive_necklaces_bruteforce(16)
check(len(m16) == lyndon_count_own(16) == 4080, "Lyndon-style count m=16")
pool16 = [w for w in m16 if is_simple(w, 8)]
check(len(pool16) == 2638, f"simple pool m=16 L=8: {len(pool16)}")
print(f"[A] necklaces(16)={len(m16)} simple(L=8)={len(pool16)}")

# ---------- [B] Eulerian fibre tests + repeated-window instance ----------
w_ex = word("CAACAAACAAAA")
wins6 = {window(w_ex, t, 6) for t in range(12)}
check(len(wins6) == 10 and not is_simple(w_ex, 7),
      "CAACAAACAAAA has 10 distinct 6-windows (not simple)")

# ---------- [C] named-rule instances from the note Section 5 ----------
INSTANCES = [
    ("EXTREME-PROFILE", "AAAAAAACAAAAACCC", "AAAAAAACCCAAAAAC", (0, 1, 2, 3)),
    ("EXTREME-MOMENT", "AAAAAAACAAAACCCC", "AAAAAAACCAAAACCC", (0, 1)),
    ("FIXED-(0,1,2,3)", "AAAAAAACAAAAACCC", "AAAAAAACCCAAAAAC", (0, 1, 2, 3)),
    ("LAGMAX-(0,7)", "AAAAAAACAAAAACCC", "AAAAAAACAAAACACC", (0, 7)),
]
fifo_words = []
for name, gs, ss, J in INSTANCES:
    g, S = word(gs), word(ss)
    check(is_simple(g, 8) and is_simple(S, 8), name + ": both simple at L=8")
    check(is_primitive(g) and is_primitive(S), name + ": both primitive")
    check(S not in rotations(g), name + ": distinct rotation classes")
    check(profile(g, J) == profile(S, J), name + ": clean profiles equal at J")
    check(mu_J(g, J) == mu_J(S, J), name + ": moments equal at J")
    check(noisy_marginal(g, J) == noisy_marginal(S, J),
          name + ": noisy J-marginals exactly equal")
    for w in (g, S):
        if w not in fifo_words:
            fifo_words.append(w)
    print(f"[C] {name}: J={J} profile-equal, noisy-marginal-equal")

for w in fifo_words:
    check(fibre_singleton_euler(w, 8), "Eulerian singleton fibre at L=8")
print(f"[B] Eulerian singleton fibres verified for {len(fifo_words)} words")

# ---------- [D] rank bound via union-find ----------
def equality_rank(m, d, k):
    parent = list(range(m))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for x in range(k):
        a, b = find(x % m), find((x + d) % m)
        if a != b:
            parent[a] = b
    roots = {find(v) for v in range(m)}
    return m - len(roots)


for (mm, LL) in [(12, 7), (10, 5)]:
    kk = LL - 1
    for d in range(1, mm):
        cnt = 0
        for mask in range(1 << mm):
            w = tuple((mask >> (mm - 1 - i)) & 1 for i in range(mm))
            if all(w[i % mm] == w[(i + d) % mm] for i in range(kk)):
                cnt += 1
        rank = equality_rank(mm, d, kk)
        check(cnt == (1 << (mm - rank)), f"count=2^(m-rank) m={mm} d={d}")
        check(2 * rank >= kk, f"rank >= (L-1)/2 m={mm} d={d}")
    print(f"[D] rank bound exhaustive at m={mm}, L={LL}")

# ---------- [E] thresholds (repaired (i')) and ratio steps ----------
def conds_E(q, L, note_ii):
    c1 = L >= 3 and L ** 8 <= (1 << (L - 3))            # (i') repaired
    a_val = (q + 1) * (4 * L ** 3) ** q * (L * L + 1) ** (16 * q) * (2 * L * L)
    c2 = a_val < (1 << (L * L - (1 if note_ii else 0)))
    c3 = (L + 1) ** (35 * q + 2) <= 2 * L ** (35 * q + 2)
    c4 = (L + 1) ** 8 <= 2 * L ** 8
    return c1 and c2 and c3 and c4


CLAIMED = {1: 53, 2: 104, 3: 154, 4: 205, 5: 255, 6: 306}
for q in range(1, 7):
    for note_ii in (True, False):
        L = 2
        while not conds_E(q, L, note_ii):
            L += 1
        check(L == CLAIMED[q],
              f"q={q} note_ii={note_ii} threshold {L} != {CLAIMED[q]}")
        check(not conds_E(q, L - 1, note_ii), f"q={q} fails at L0-1")
        for L2 in range(L, L + 300):
            check(conds_E(q, L2, note_ii), f"q={q} L={L2} persists (note_ii={note_ii})")
    print(f"[E] q={q}: threshold L={CLAIMED[q]} (both (ii) forms); "
          f"fails at {CLAIMED[q]-1}; persists to {CLAIMED[q]+299}")

# witness: old (i) L^8 <= 2^{L-2} holds at L=47 but (i') fails, so the old
# (i) does NOT give simple fraction >= 1/2 (it gives >= 1 - 2^{-1/2})
check(47 ** 8 <= (1 << 45) and not (47 ** 8 <= (1 << 44)),
      "L=47 separates old (i) from repaired (i')")

# ratio-persistence steps, exact integer forms, sampled range
for q in range(1, 7):
    for L in range(50, 400):
        # middle factor ((L+1)^2+1)/(L^2+1) <= 1
        check((L + 1) ** 2 + 1 > L * L + 1, "middle factor < 1 (denominator larger)")
        # the note's displayed comparison is REVERSED:
        # (L^2+1)/((L+1)^2+1) <= (L/(L+1))^2 is FALSE; cross-multiplied:
        check((L * L + 1) * (L + 1) ** 2 > L * L * ((L + 1) ** 2 + 1),
              "note's (L^2+1) comparison is reversed (audit repair)")
        # needed bound: A(L+1)/A(L) <= ((L+1)/L)^{3q+2} <= ((L+1)/L)^{35q+2}
        # cross-multiplied: A(L+1)*L^{35q+2} <= A(L)*(L+1)^{35q+2}
        def A(x):
            return (q + 1) * (4 * x ** 3) ** q * (x * x + 1) ** (16 * q) * (2 * x * x)
        check(A(L + 1) * L ** (35 * q + 2) <= A(L) * (L + 1) ** (35 * q + 2),
              f"A-ratio bound q={q} L={L}")
        # B ratio: B(L+1)/B(L) = 2^{2L+1} >= 2 >= ((L+1)/L)^{35q+2} under (iii)
        if (L + 1) ** (35 * q + 2) <= 2 * L ** (35 * q + 2):
            check(2 <= (1 << (2 * L + 1)), "B-ratio dominates under (iii)")
    print(f"[E] ratio steps exact for q={q}, L=50..399")

# ---------- [F] identical-law counterexample (correct per-read model) ----------
w1 = word("AAAACCACCC")
w2 = word("AAACAACCCC")
L5 = 5
J1, J2 = (0, 1), (0, 2)
check(is_primitive(w1) and is_primitive(w2), "counterexample words primitive")
check(is_simple(w1, L5) and is_simple(w2, L5), "counterexample words simple at L=5")
check(profile(w1, J1) == profile(w2, J1), "profiles equal at J1=(0,1)")
check(profile(w1, J2) == profile(w2, J2), "profiles equal at J2=(0,2)")
check(profile(w1, (0, 1, 2)) != profile(w2, (0, 1, 2)),
      "triple profiles differ")
check(fibre_singleton_euler(w1, L5) and fibre_singleton_euler(w2, L5),
      "counterexample words in C_506(5) (Eulerian singleton fibres)")
check(noisy_marginal(w1, J1) == noisy_marginal(w2, J1), "noisy J1-marginals equal")
check(noisy_marginal(w1, J2) == noisy_marginal(w2, J2), "noisy J2-marginals equal")


def per_read_joint(w, Ja, Jb, L):
    """Exact law of (Y_Ja, Y_Jb) from ONE read: uniform start, one channel
    use per read coordinate (shared coordinates use one draw)."""
    m = len(w)
    out = defaultdict(Fraction)
    for t in range(m):
        clean = window(w, t, L)
        for y in itertools.product(range(4), repeat=L):
            p = Fraction(1, m)
            for i in range(L):
                p *= K[(clean[i], y[i])]
            out[(tuple(y[j] for j in Ja), tuple(y[j] for j in Jb))] += p
    return dict(out)


joint1 = per_read_joint(w1, J1, J2, L5)
joint2 = per_read_joint(w2, J1, J2, L5)


def marginal_of(joint, idx):
    out = defaultdict(Fraction)
    for key, p in joint.items():
        out[key[idx]] += p
    return dict(out)


check(marginal_of(joint1, 0) == marginal_of(joint2, 0), "joint marginal J1 equal")
check(marginal_of(joint1, 1) == marginal_of(joint2, 1), "joint marginal J2 equal")
check(joint1 != joint2, "per-read joint laws DIFFER")
tv = sum(abs(joint1.get(k, Fraction(0)) - joint2.get(k, Fraction(0)))
         for k in set(joint1) | set(joint2)) / 2
check(tv == Fraction(5488, 16875), f"exact TV {tv}")
check(tv > 0, "TV positive")
print(f"[F] per-shape marginals equal; per-read joint TV = {tv} (> 0)")

# ---------- [G] scale identities ----------
check(Fraction(15, 14) ** 8 < 2, "(15/14)^8 < 2")
for L in range(2, 101):
    n_sh = sum(comb(L - 1, s - 1) for s in range(1, 5))
    check(n_sh <= 4 * L ** 3, f"N_sh <= 4L^3 at L={L}")
print("[G] (15/14)^8 < 2; N_sh <= 4L^3 for L=2..100")

print(f"OK: {CHECKS} exact checks passed")
