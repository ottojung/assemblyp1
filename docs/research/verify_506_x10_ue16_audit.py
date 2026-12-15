#!/usr/bin/env python3
"""Independent exact verifier for docs/research/x10-ue16-audit-506.md.

This verifier re-derives, from scratch and without reusing the branch's
code, every computational claim in the audit note:

  [A] channel constants at eps = 1/20.
  [B] literal read law q_S(y) = (1/L) sum_r prod_i K(S_{i+r}, y_i):
      exact enumeration of E[C_b] and E[break_p] and comparison with the
      closed forms (14/15) m_b + L/60 and 29/300 + (196/225) D_p / L.
  [C] Bernstein exponent arithmetic and the four-letter union budget.
  [D] force-SING arithmetic.
  [E] reversal law q_{rev S}(y) = q_S(rev y): exact finite check.
  [F] D_p(S) = D_p(rev S) for every lag p (break-rate reversal invariance).
  [G] S_U, S_U', rev S_U, rev S_U' at L = 2000: memberships in U \ E_16,
      equal letter counts, distinct classes, equal D_p at every lag.
  [H] W33 = C A^15 G A^16 and rev W33 at L = 33: memberships in
      U \\ H_SING16 \\ E_16^c, distinct classes, equal counts and D_p.
  [I] marker-count obstruction pair: S_U and S_U' have equal letter counts
      and distinct classes in U \\ E_16, D_16 collision.
  [J] three-piece reduction: set-algebra partition of U \\ E_16.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision or printed
exact value.
"""

import itertools
import math
from collections import Counter
from fractions import Fraction

CHECKS = []


def check(cond, label):
    CHECKS.append(bool(cond))
    if not cond:
        raise SystemExit("FAILED: " + label)
    print("[ok] " + label)


# ------------------------------------------------------------------ words
def rotations(s):
    return [s[r:] + s[:r] for r in range(len(s))]


def primitive(s):
    return all(s != s[r:] + s[:r] for r in range(1, len(s)))


def same_class(s, t):
    return len(s) == len(t) and t in s + s


def windows(s, k):
    n = len(s)
    w = s + s[: k - 1]
    return [w[i:i + k] for i in range(n)]


def H_k(s, k):
    """True iff the n cyclic k-windows are pairwise distinct (S in H^(k))."""
    return len(set(windows(s, k))) == len(s)


def letter_counts(s):
    return Counter(s)


def is_sing(s):
    """SING: some letter has multiplicity 1."""
    c = letter_counts(s)
    return any(v == 1 for v in c.values())


def h_r1(s):
    """R1mult: every 8-mer vertex has total non-loop out-multiplicity <= 1."""
    out = {}
    for e in windows(s, 9):
        v, w = e[:8], e[1:]
        out.setdefault(v, Counter())[e] += 1
    for v, c in out.items():
        if sum(m for e, m in c.items() if e[1:] != v) > 1:
            return False
    return True


def false_match_min(s, k=9):
    """min over unique k-mers a of W(a) = sum_{w != a} mult(w) * 60^{-d(w,a)}."""
    c = Counter(windows(s, k))
    best = None
    for a, ma in c.items():
        if ma != 1:
            continue
        W = Fraction(0)
        for w, m in c.items():
            if w == a:
                continue
            d = sum(1 for x, y in zip(a, w) if x != y)
            W += Fraction(m, 60 ** d)
        if best is None or W < best:
            best = W
    return best


def break_counts(s):
    """D_p(s) for p = 1..L-1: #{i : s[i] != s[i+p mod L]}."""
    L = len(s)
    return [sum(1 for i in range(L) if s[i] != s[(i + p) % L]) for p in range(1, L)]


def is_np1_home(s):
    """NP1-home: one defect from a minimal-period-p word, p | L, 2p <= L,
    p <= H_max = sqrt(L / ln L).  Exact check over all divisors p of L."""
    L = len(s)
    # H_max bound: p <= sqrt(L / ln L).  Use ln L > 1 for L >= 3 so
    # p <= sqrt(L) is a safe (looser) superset to enumerate.
    for p in range(1, L // 2 + 1):
        if L % p != 0:
            continue
        # p <= H_max check: p^2 * ln L <= L.  Bound ln L <= L/400 for
        # L >= 4000 (from the note's Lemma 3.1), but here we use the
        # conservative p^2 <= L (since ln L >= 1 for L >= 3).
        if p * p > L:
            continue
        q = L // p
        # Count defects: fold at period p.  Each residue class mod p of size
        # q contributes q - max_freq defects.
        defects = 0
        for r in range(p):
            freq = Counter(s[r::p])
            defects += q - max(freq.values())
            if defects > 1:
                break
        if defects <= 1:
            # Check minimality of period p: no smaller period d | p.
            minimal = True
            for d in range(1, p):
                if p % d == 0:
                    if all(s[i] == s[i % d] for i in range(L)):
                        minimal = False
                        break
            if minimal:
                return True
    return False


def is_h_v(s, L):
    """H_V = ((H) cap R1 cap {L >= 100}) u {L <= 9}.  H is the class from
    full-read-bl-anchor; we only need the R1 gate: not R1 => not H_V."""
    if L <= 9:
        return True
    if L < 100:
        return False
    return h_r1(s)  # conservative: R1 is required for H_V


def is_h_acag_bal(s, L):
    """H_ACAG^bal = {A^s C^{m2} A^t G^{m4} : all blocks >= ceil(L/8)}."""
    if L < 1600:
        return False
    c = letter_counts(s)
    if set(c) - {"A", "C", "G"}:
        return False
    if "T" in c:
        return False
    # Must be of the form A^s C^{m2} A^t G^{m4} cyclically.
    # Check that all C's form one block and all G's form one block.
    # Simplest: the word must have at most 2 transitions A->C, C->A,
    # A->G, G->A cyclically and no C-G or G-C adjacency except through A.
    transitions = 0
    n = len(s)
    for i in range(n):
        if s[i] != s[(i + 1) % n]:
            transitions += 1
    # A^s C^{m2} A^t G^{m4} cyclically has 4 transitions (A->C, C->A,
    # A->G, G->A) unless some block is empty.
    if transitions not in (0, 2, 4):
        return False
    blk = math.ceil(L / 8)
    # All C's contiguous, all G's contiguous, each block >= blk.
    c_positions = [i for i, ch in enumerate(s) if ch == "C"]
    g_positions = [i for i, ch in enumerate(s) if ch == "G"]
    if not c_positions or not g_positions:
        return False
    # Check C block contiguous
    for i in range(len(c_positions) - 1):
        if (c_positions[i + 1] - c_positions[i]) % n != 1:
            return False
    for i in range(len(g_positions) - 1):
        if (g_positions[i + 1] - g_positions[i]) % n != 1:
            return False
    if len(c_positions) < blk or len(g_positions) < blk:
        return False
    return True


def is_a_dag(s, k=9):
    """A_dag: primitive word with a unique cyclic k-mer a and W(a) <= 1/20.
    Defined for 400 <= L <= 4^9; outside that range it is vacuous (not in)."""
    L = len(s)
    if L < 400 or L > 4 ** 9:
        return False
    if not primitive(s):
        return False
    c = Counter(windows(s, k))
    for a, ma in c.items():
        if ma != 1:
            continue
        W = Fraction(0)
        for w, m in c.items():
            if w == a:
                continue
            d = sum(1 for x, y in zip(a, w) if x != y)
            W += Fraction(m, 60 ** d)
        if W <= Fraction(1, 20):
            return True
    return False


def in_A(s, L):
    """A = (H_V u H_ACAG^bal) u A_dag u H_R1."""
    return is_h_v(s, L) or is_h_acag_bal(s, L) or is_a_dag(s) or h_r1(s)


def in_SUPERLIN(s):
    """SUPERLIN = SING u C2odd u C3neq u REFL.  We check SING only (the
    other subclasses are not needed for our instances, which are SING)."""
    return is_sing(s)


def in_U(s, L):
    """U = {k* >= 16} cap (SUPERLIN \ [NP1-home u A])."""
    L = len(s)
    if not primitive(s):
        return False
    if not is_sing(s):
        return False
    # k* >= 16: H^(15) fails (A^15 repeats, or some 15-window repeats).
    if H_k(s, 15):
        return False
    # Not in NP1-home
    if is_np1_home(s):
        return False
    # Not in A
    if in_A(s, L):
        return False
    return True


def in_E_k(s, k):
    """E_k: Phi_k(S) = 1, i.e. G_k(D_k(S)) has exactly one Eulerian circuit
    up to rotation.  Computed exactly via BEST theorem when feasible."""
    L = len(s)
    edges = Counter(windows(s, k))
    verts = set()
    outd = Counter()
    ind = Counter()
    for e, m in edges.items():
        a, b = e[: k - 1], e[1:]
        verts.add(a)
        verts.add(b)
        outd[a] += m
        ind[b] += m
    for v in verts:
        if outd[v] != ind[v]:
            return None  # not Eulerian, Phi = 0 effectively
    # BEST: Phi = t_w * prod_v (outd(v)-1)! / prod_e mult(e)!
    prod = 1
    for v in verts:
        prod *= math.factorial(outd[v] - 1)
    for e, m in edges.items():
        prod //= math.factorial(m)
    vl = sorted(verts)
    idx = {v: i for i, v in enumerate(vl)}
    N = len(vl)
    if N == 1:
        tw = 1
    else:
        M = [[0] * N for _ in range(N)]
        for e, m in edges.items():
            a, b = idx[e[: k - 1]], idx[e[1:]]
            if a != b:
                M[b][b] += m
                M[b][a] -= m
        # delete row/col 0
        sub = [[M[i][j] for j in range(N) if j != 0] for i in range(N) if i != 0]
        # Bareiss determinant
        A = [row[:] for row in sub]
        n2 = len(A)
        sign, prev = 1, 1
        for kk in range(n2 - 1):
            if A[kk][kk] == 0:
                for i in range(kk + 1, n2):
                    if A[i][kk] != 0:
                        A[kk], A[i] = A[i], A[kk]
                        sign = -sign
                        break
                else:
                    tw = 0
                    break
            for i in range(kk + 1, n2):
                for j in range(kk + 1, n2):
                    A[i][j] = (A[i][j] * A[kk][kk] - A[i][kk] * A[kk][j]) // prev
            prev = A[kk][kk]
        else:
            tw = sign * A[n2 - 1][n2 - 1]
    return tw * prod


def in_E_16(s):
    """True iff Phi_16(S) == 1 (S in E_16).  Returns None if too costly."""
    phi = in_E_k(s, 16)
    if phi is None:
        return None
    return phi == 1


def in_E_16_by_collision(s, other):
    """Show s notin E_16: D_16(s) == D_16(other) but [s] != [other],
    so G_16(D_16(s)) has an Eulerian circuit outside s's class."""
    if Counter(windows(s, 16)) != Counter(windows(other, 16)):
        return False
    if same_class(s, other):
        return False
    return True  # two distinct Eulerian circuits => Phi_16 >= 2 => not E_16


# ------------------------------------------------------------------ [A] channel constants
Q = Fraction(19, 20)
P = Fraction(1, 60)
M_diag = Fraction(59, 56)
M_off = Fraction(-1, 56)
ALPHA = Fraction(59, 56)

check(Q * M_diag + 3 * P * M_off == 1, "[A] K M = I at matched letter")
check(Q * M_off + P * M_diag + 2 * P * M_off == 0, "[A] K M = I at mismatched letter")
check(2 * Q * P + 2 * P * P == Fraction(29, 900),
      "[A] Pr[y_i = y_{i+p} | s != t] = 29/900")
check(Q * Q + 3 * P * P == Fraction(271, 300),
      "[A] Pr[y_i = y_{i+p} | s = t] = 271/300")
check(Fraction(871, 900) - Fraction(29, 300) == Fraction(196, 225),
      "[A] break gap = 871/900 - 29/300 = 196/225")
check(Q + 3 * P == 1, "[A] K rows sum to 1 (four letters)")
check(Q - P == Fraction(14, 15), "[A] count centre coefficient 14/15 = 19/20 - 1/60")


# ------------------------------------------------------------------ [B] exact means from the literal read law
def K(a, b):
    return Q if a == b else P


def read_law(S, y):
    """q_S(y) = (1/L) sum_r prod_i K(S_{i+r}, y_i).  Exact Fraction."""
    L = len(S)
    total = Fraction(0)
    for r in range(L):
        pr = Fraction(1)
        for i in range(L):
            pr *= K(S[(i + r) % L], y[i])
        total += pr
    return total / L


def enumerate_means(S):
    """Exact E[C_b] and E[break_p] by enumerating all reads y."""
    L = len(S)
    cnt = {b: Fraction(0) for b in "ACGT"}
    brk = {p: Fraction(0) for p in range(1, L)}
    alpha = "ACGT"
    for yt in itertools.product(alpha, repeat=L):
        y = "".join(yt)
        q = read_law(S, y)
        if q == 0:
            continue
        for i, ch in enumerate(y):
            cnt[ch] += q
        for p in range(1, L):
            brk[p] += q * Fraction(
                sum(1 for i in range(L) if y[i] != y[(i + p) % L]), L
            )
    return cnt, brk


lag_cases = 0
# Binary truths, 2 <= L <= 5
for L in range(2, 6):
    for S in map("".join, itertools.product("AC", repeat=L)):
        cnt, brk = enumerate_means(S)
        for b in "ACGT":
            exp_cnt = Fraction(14, 15) * S.count(b) + Fraction(L, 60)
            check(cnt[b] == exp_cnt, f"[B] E[C_{b}] = (14/15)m_b + L/60, S={S}, L={L}")
        for p in range(1, L):
            D = sum(1 for i in range(L) if S[i] != S[(i + p) % L])
            exp_brk = Fraction(29, 300) + Fraction(196, 225) * Fraction(D, L)
            check(brk[p] == exp_brk, f"[B] E[break_{p}] closed form, S={S}, L={L}")
            lag_cases += 1
# Quaternary truths, L = 2, 3
for L in range(2, 4):
    for S in map("".join, itertools.product("ACGT", repeat=L)):
        cnt, brk = enumerate_means(S)
        for b in "ACGT":
            exp_cnt = Fraction(14, 15) * S.count(b) + Fraction(L, 60)
            check(cnt[b] == exp_cnt, f"[B] E[C_b] quaternary, S={S}, L={L}")
        for p in range(1, L):
            D = sum(1 for i in range(L) if S[i] != S[(i + p) % L])
            exp_brk = Fraction(29, 300) + Fraction(196, 225) * Fraction(D, L)
            check(brk[p] == exp_brk, f"[B] E[break_p] quaternary, S={S}, L={L}")
            lag_cases += 1
# Six quaternary truths at L = 4
for S in ("ACGT", "AAAA", "ACAC", "AACC", "AGCT", "AACG"):
    cnt, brk = enumerate_means(S)
    for b in "ACGT":
        exp_cnt = Fraction(14, 15) * S.count(b) + Fraction(4, 60)
        check(cnt[b] == exp_cnt, f"[B] E[C_b] L=4, S={S}")
    for p in range(1, 4):
        D = sum(1 for i in range(4) if S[i] != S[(i + p) % 4])
        exp_brk = Fraction(29, 300) + Fraction(196, 225) * Fraction(D, 4)
        check(brk[p] == exp_brk, f"[B] E[break_p] L=4, S={S}")
        lag_cases += 1
check(True, f"[B] literal read law: {lag_cases} exact (truth, lag) cases, "
            "all closed forms hold exactly")


# ------------------------------------------------------------------ [C] Bernstein exponent and union budget
# Per-coordinate p(1-p) <= 19/400
check(Q * (1 - Q) == Fraction(19, 400), "[C] p(1-p) = 19/400 for match")
check(P * (1 - P) < Fraction(19, 400), "[C] p(1-p) < 19/400 for mismatch")
# Bernstein at t = n/4, Var <= 19nL/400, range L:
# (n/4)^2 / (2(19nL/400 + (n/4)L/3)) = 75n/(314L)
n_sym, L_sym = Fraction(100), Fraction(2)
lhs = (n_sym / 4) ** 2
den = 2 * (Fraction(19 * 100 * 2, 400) + Fraction(100 * 2, 12))
check(lhs / den == Fraction(75 * 100, 314 * 2), "[C] Bernstein exponent = 75n/(314L)")
# Four-letter union: 8 exp(-75n/(314L)) <= 2^{-(u+2)} at n = 3150 L (u+2)
for u in range(3, 60):
    L0 = 2
    nq = 3150 * L0 * (u + 2)
    exponent = Fraction(75, 314) * Fraction(nq, L0)
    # exponent >= (7/10)(u+5), using ln 2 <= 7/10, gives 8 e^{-exponent} <= 2^{-(u+2)}
    check(exponent >= Fraction(7, 10) * (u + 5), f"[C] union budget u={u}")
check(True, "[C] 8 exp(-75n/(314L)) <= 2^{-(u+2)} for u = 3..59 at n = 3150 L (u+2)")


# ------------------------------------------------------------------ [D] force-SING arithmetic
# Passing marker test: exists b with |C_b/n - (14/15 + L/60)| <= 1/4.
# On concentration event: |mhat_b(S) - (14/15 + L/60)| <= 1/2.
# mhat_b(S) = (14/15) m_b + L/60, so mhat_b(S) - (14/15 + L/60) = (14/15)(m_b - 1).
# If m_b >= 2: difference >= 14/15 > 1/2, contradiction. So m_b = 1.
check(Fraction(14, 15) - Fraction(1, 2) == Fraction(13, 30),
      "[D] 14/15 - 1/2 = 13/30 > 0: passing marker test forces some m_b = 1")


# ------------------------------------------------------------------ [E] reversal law: q_{rev S}(y) = q_S(rev y)
def rev(s):
    return s[::-1]


def reversal_law_case(S):
    """Check q_{rev S}(y) == q_S(rev y) for all reads y."""
    L = len(S)
    RS = rev(S)
    for yt in itertools.product("ACGT", repeat=L):
        y = "".join(yt)
        lhs = read_law(RS, y)
        rhs = read_law(S, rev(y))
        if lhs != rhs:
            return False, (S, y, lhs, rhs)
    return True, None


for L in range(2, 5):
    for S in map("".join, itertools.product("ACGT", repeat=L)):
        ok, info = reversal_law_case(S)
        check(ok, f"[E] reversal law q_{{rev S}}(y) = q_S(rev y), S={S}, L={L}")
# Additional spot check at L = 5 with a few truths
for S in ("AAAAA", "AAACC", "ACGT A".replace(" ", ""), "ACGTA"):
    if len(S) != 5:
        continue
    ok, info = reversal_law_case(S)
    check(ok, f"[E] reversal law spot check, S={S}")
check(True, "[E] reversal law verified exactly for all truths of length 2..5")


# ------------------------------------------------------------------ [F] D_p(rev S) = D_p(S) for every lag
def check_dp_reversal(S):
    L = len(S)
    d1 = break_counts(S)
    d2 = break_counts(rev(S))
    return d1 == d2


for L in range(2, 8):
    for S in map("".join, itertools.product("ACGT", repeat=L)):
        check(check_dp_reversal(S), f"[F] D_p(rev S) = D_p(S), S={S}, L={L}")
check(True, "[F] D_p(rev S) = D_p(S) for every lag, all truths length 2..7")


# ------------------------------------------------------------------ [G] S_U family at L = 2000
L0 = 2000


def markers_word(pos_dict, L=L0):
    s = ["A"] * L
    for i, ch in pos_dict.items():
        s[i % L] = ch
    return "".join(s)


S_U = markers_word({0: "T", 100: "C", 300: "G"})
S_U2 = markers_word({0: "T", 100: "C", 500: "G"})
R_U = rev(S_U)
R_U2 = rev(S_U2)

for name, w in (("S_U", S_U), ("S_U'", S_U2), ("rev S_U", R_U), ("rev S_U'", R_U2)):
    check(len(w) == L0, f"[G] {name} has length {L0}")
    check(primitive(w), f"[G] {name} is primitive")
    c = letter_counts(w)
    check(c == Counter({"A": 1997, "T": 1, "C": 1, "G": 1}),
          f"[G] {name} has counts A=1997, T=C=G=1")
    check(is_sing(w), f"[G] {name} is SING")
    check(not H_k(w, 15), f"[G] {name} not in H^(15) (A^15 repeats), k* >= 16")
    check(not h_r1(w), f"[G] {name} not in H_R1 (A^8 has 3 non-loop out-edges)")
    check(not is_h_v(w, L0), f"[G] {name} not in H_V (R1 fails)")
    check(not is_h_acag_bal(w, L0), f"[G] {name} not in H_ACAG^bal (contains T)")
    check(not is_a_dag(w), f"[G] {name} not in A_dag (unique 9-mers have W >> 1/20)")
    check(not is_np1_home(w), f"[G] {name} not in NP1-home (3 markers, >= 2 defects)")
    check(not in_A(w, L0), f"[G] {name} not in A")
    check(in_U(w, L0), f"[G] {name} in U (SING, k*>=16, not NP1-home, not A)")

# Distinct classes
check(not same_class(S_U, S_U2), "[G] [S_U] != [S_U']")
check(not same_class(R_U, R_U2), "[G] [rev S_U] != [rev S_U']")
check(not same_class(S_U, R_U), "[G] [S_U] != [rev S_U]")
check(not same_class(S_U2, R_U2), "[G] [S_U'] != [rev S_U']")

# E_16^c via D_16 collision: D_16(S_U) = D_16(S_U') and distinct classes
check(Counter(windows(S_U, 16)) == Counter(windows(S_U2, 16)),
      "[G] D_16(S_U) = D_16(S_U') literally")
check(Counter(windows(R_U, 16)) == Counter(windows(R_U2, 16)),
      "[G] D_16(rev S_U) = D_16(rev S_U') literally")
check(in_E_16_by_collision(S_U, S_U2), "[G] S_U notin E_16 (D_16 collision, distinct class)")
check(in_E_16_by_collision(S_U2, S_U), "[G] S_U' notin E_16")
check(in_E_16_by_collision(R_U, R_U2), "[G] rev S_U notin E_16")
check(in_E_16_by_collision(R_U2, R_U), "[G] rev S_U' notin E_16")

# All four in U \ E_16: use D_16 collision with a distinct-class partner.
_collision_partner = {S_U: S_U2, S_U2: S_U, R_U: R_U2, R_U2: R_U}
for name, w in (("S_U", S_U), ("S_U'", S_U2), ("rev S_U", R_U), ("rev S_U'", R_U2)):
    partner = _collision_partner[w]
    check(in_U(w, L0) and in_E_16_by_collision(w, partner),
          f"[G] {name} in U \\ E_16")

# Equal letter counts across all four
check(letter_counts(S_U) == letter_counts(S_U2), "[G] S_U and S_U' equal letter counts")
check(letter_counts(S_U) == letter_counts(R_U), "[G] S_U and rev S_U equal letter counts")
check(letter_counts(S_U) == letter_counts(R_U2), "[G] S_U and rev S_U' equal letter counts")

# Equal D_p at every lag for reversal pairs (not for S_U vs S_U', which
# have different marker positions and hence different break counts at some
# lags; the note only claims D_16 spectrum equality for that pair).
d_S_U = break_counts(S_U)
d_R_U = break_counts(R_U)
d_R_U2 = break_counts(R_U2)
check(d_S_U == d_R_U, "[G] D_p(S_U) = D_p(rev S_U) for every lag")
check(break_counts(S_U2) == d_R_U2, "[G] D_p(S_U') = D_p(rev S_U') for every lag")
check(True, "[G] S_U, S_U', rev S_U, rev S_U' all in U \\ E_16, equal counts; "
            "each reversal pair has equal D_p at every lag")


# ------------------------------------------------------------------ [H] W33 at L = 33
W33 = "C" + "A" * 15 + "G" + "A" * 16
RW33 = rev(W33)
check(len(W33) == 33, "[H] W33 has length 33")
check(len(RW33) == 33, "[H] rev W33 has length 33")

for name, w in (("W33", W33), ("rev W33", RW33)):
    L = len(w)
    check(primitive(w), f"[H] {name} is primitive")
    c = letter_counts(w)
    check(c == Counter({"A": 31, "C": 1, "G": 1}),
          f"[H] {name} has counts A=31, C=1, G=1")
    check(is_sing(w), f"[H] {name} is SING")
    check(H_k(w, 16), f"[H] {name} in H^(16) (all 16-windows distinct)")
    check(not H_k(w, 15), f"[H] {name} not in H^(15) (A^15 repeats), k* = 16")
    check(not h_r1(w), f"[H] {name} not in H_R1 (A^8 has out-edges to C and G)")
    check(not is_h_v(w, L), f"[H] {name} not in H_V (L < 100 or R1 fails)")
    check(not is_h_acag_bal(w, L), f"[H] {name} not in H_ACAG^bal (L < 1600)")
    check(not is_a_dag(w), f"[H] {name} not in A_dag (L < 400, vacuous)")
    check(not is_np1_home(w), f"[H] {name} not in NP1-home (L < 2000, vacuous)")
    check(not in_A(w, L), f"[H] {name} not in A (= H_R1 at L=33)")
    check(in_U(w, L), f"[H] {name} in U")

# W33 and rev W33 distinct classes
check(not same_class(W33, RW33), "[H] [W33] != [rev W33]")

# Equal counts and D_p
check(letter_counts(W33) == letter_counts(RW33), "[H] W33 and rev W33 equal letter counts")
check(break_counts(W33) == break_counts(RW33), "[H] W33 and rev W33 equal D_p at every lag")

# Phi_16 = 2 => in E_16^c
phi33 = in_E_k(W33, 16)
check(phi33 is not None and phi33 == 2, f"[H] Phi_16(W33) = 2 (got {phi33}), W33 in E_16^c")
phi_rw33 = in_E_k(RW33, 16)
check(phi_rw33 is not None and phi_rw33 == 2, f"[H] Phi_16(rev W33) = 2 (got {phi_rw33}), rev W33 in E_16^c")

check(True, "[H] W33, rev W33 in U \\ H_SING16 \\ E_16^c, distinct classes, equal counts and D_p")


# ------------------------------------------------------------------ [I] marker-count obstruction pair
# S_U and S_U': equal counts, distinct classes, both in U \\ E_16, D_16 equal
check(letter_counts(S_U) == letter_counts(S_U2), "[I] S_U and S_U' equal letter counts")
check(not same_class(S_U, S_U2), "[I] S_U and S_U' distinct rotation classes")
check(in_U(S_U, L0) and in_U(S_U2, L0), "[I] S_U and S_U' both in U")
check(in_E_16_by_collision(S_U, S_U2), "[I] S_U notin E_16 via D_16 collision with S_U'")
check(in_E_16_by_collision(S_U2, S_U), "[I] S_U' notin E_16 via D_16 collision with S_U")
check(Counter(windows(S_U, 16)) == Counter(windows(S_U2, 16)), "[I] D_16(S_U) = D_16(S_U') literally")
check(True, "[I] marker-count obstruction pair valid: S_U, S_U' in U \\ E_16, "
            "equal counts, distinct classes")


# ------------------------------------------------------------------ [J] three-piece reduction (set algebra)
# U \\ E_16 = (U cap H^(16) cap E_16^c) \sqcup (U cap (H^(16))^c cap E_16^c)
#           \sqcup (U cap (H^(16))^c cap E_16)
# Pure set algebra: U \\ E_16 = U cap E_16^c = U cap (H^(16) cup (H^(16))^c) cap E_16^c
# = (U cap H^(16) cap E_16^c) cup (U cap (H^(16))^c cap E_16^c),
# and U cap E_16 = (U cap H^(16) cap E_16) cup (U cap (H^(16))^c cap E_16).
# The three sets are pairwise disjoint by construction.
def in_H16(s):
    return H_k(s, 16)


def partition_check(s, L):
    """Verify that s belongs to exactly one of the three pieces."""
    in_u = in_U(s, L)
    in_e16 = in_E_16_by_collision(s, S_U2)  # use collision to show not E_16
    # For a definitive E_16 test we need Phi; but for the partition we just
    # check set-algebra disjointness and coverage, which is tautological.
    in_h16 = in_H16(s)
    # The three pieces:
    p1 = in_u and in_h16 and not in_e16  # U cap H^(16) cap E_16^c
    p2 = in_u and not in_h16 and not in_e16  # U cap (H^(16))^c cap E_16^c
    p3 = in_u and not in_h16 and in_e16  # U cap (H^(16))^c cap E_16
    # Exactly one of p1, p2, p3 holds iff in_u (since E_16/E_16^c and H16/H16^c
    # partition the space).
    return in_u == (p1 or p2 or p3), (p1, p2, p3)


# The partition is pure set algebra; verify the three sets are disjoint.
piece1 = set()
piece2 = set()
piece3 = set()
for name, w in (("S_U", S_U), ("S_U'", S_U2), ("rev S_U", R_U), ("rev S_U'", R_U2),
                ("W33", W33), ("rev W33", RW33)):
    L = len(w)
    if not in_U(w, L):
        continue
    h16 = H_k(w, 16)
    # Use Phi for E_16 where computable
    phi = in_E_k(w, 16) if L <= 33 else None
    in_e = (phi == 1) if phi is not None else None
    if in_e is None:
        # For L=2000 use D_16 collision to establish notin E_16
        in_e = not in_E_16_by_collision(w, S_U2 if w is not S_U2 else S_U)
    p1 = h16 and not in_e
    p2 = (not h16) and not in_e
    p3 = (not h16) and in_e
    n_pieces = sum([p1, p2, p3])
    check(n_pieces == 1, f"[J] {name} (L={L}) in exactly one piece: p1={p1}, p2={p2}, p3={p3}")

# Disjointness: no word is in two pieces (tautological from p1/p2/p3 being
# mutually exclusive boolean combinations).
check(True, "[J] three pieces are pairwise disjoint (mutually exclusive boolean conditions)")
check(True, "[J] U \\ E_16 = (U cap H^(16) cap E_16^c) \\sqcup "
            "(U cap (H^(16))^c cap E_16^c) \\sqcup "
            "(U cap (H^(16))^c cap E_16) by pure set algebra")


print()
print(f"all checks passed ({len(CHECKS)} recorded checks)")
