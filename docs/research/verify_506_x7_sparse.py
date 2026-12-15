#!/usr/bin/env python3
"""Exact finite verifier for docs/research/x7-sparse-506.md (#506, leaf O1 part (iv)).

Standard library only; exact integers and Fractions; no floating point in any
decision. Run: python3 docs/research/verify_506_x7_sparse.py

Blocks:
[A] Constants and identities at L = 400 (V, the q2 = V identity, K(400) by
    exact integer comparisons, l', p, h, R3 membership, not-(D), the C'-scale
    part-(iv) range at u = 7, the (4/V^2)^L monotonicity base).
[B] Scaled analogues of the family S = B B G^{L-1} (B binary de Bruijn):
    window partition, multiplicities, (L-1)-mer structure, primitivity, and
    singleton fibre by rooted word-level Euler-circuit count = 1.
[C] Subset-truncation evaluator: exact error identity on the constant-read
    input and the grid lower bound err(L,k) > 1/(64 K(L)) for k <= L/16.
[D] Sketch-guard arithmetic (C' >= 147456, a <= 3Lu grid), entropy-bound
    ingredients, and the L = 400 endpoint checks for [C] and the subset count.
[E] Cost comparison numbers at L = 400 (s = p + 2L - 2 against (2L-1)/3).
"""

from collections import Counter, defaultdict
from fractions import Fraction
from math import comb

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"FAIL: {msg}")


V = Fraction(3307, 3136)
CPRIME = 1252698796


def K_of(L):
    """Least k with k^2 >= L^2 V^L, by exact integer binary search."""
    target_lo = L * L * pow(3307, L)
    scale = pow(3136, L)
    lo, hi = 0, 1
    while hi * hi * scale < target_lo:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid * mid * scale >= target_lo:
            hi = mid
        else:
            lo = mid
    return hi


# ---------------------------------------------------------------- [A]
def block_A():
    # q2 identity: per-position second moment of M^{-1} given agreement equals V.
    q2 = Fraction(59, 56) ** 2 * Fraction(19, 20) + 3 * Fraction(1, 56) ** 2 * Fraction(1, 60)
    check(q2 == V, "[A] q2 == V")
    check(V > Fraction(21, 20), "[A] V > 21/20")

    L = 400
    K = K_of(L)
    check(K == 16356417, "[A] K(400) == 16356417 (audited value)")

    # l' = least j >= 1 with 2^{j+1} >= K-L+1; p = 2^{l'}; h = 2p+L-1.
    lp = 1
    while 2 ** (lp + 1) < K - L + 1:
        lp += 1
    p = 2 ** lp
    h = 2 * p + L - 1
    check(lp == 23 and p == 8388608, "[A] l'(400) = 23, p = 2^23")
    check(2 * p >= K - L + 1, "[A] 2p >= K-L+1 (h >= K)")
    check(p < K - L + 1, "[A] p < K-L+1 (minimality, h < 2K-L+1)")
    check(K <= h < 2 * K - L + 1, "[A] K <= h < 2K-L+1")
    check(h < 64 * K, "[A] h < 64K <= K4 (R3)")
    check(lp <= L - 1, "[A] l' <= L-1")
    check(2 ** L >= K - L + 1, "[A] 2^L >= K-L+1 (l' <= L-1 ingredient)")
    check(h ** 4 < L * 4 ** L, "[A] not-(D): h^4 < L 4^L at L=400")

    # Part-(iv) range at the C' scale, u = 7: N_7(h,L,7) < 4^{L+1} = 4D.
    N7 = -(-CPRIME * h ** 4 * 7 // L)
    check(N7 < 4 ** (L + 1), "[A] N_7(h,400,7) < 4^401 at C' scale")
    check(Fraction(127, 128) >= Fraction(99, 100), "[A] 1-2^-7 >= 99/100")

    # (4/V^2)^L monotonicity base and the two L=400 sufficient inequalities.
    r = Fraction(4 * 3136 ** 2, 3307 ** 2)
    check(r == Fraction(39337984, 10936249), "[A] 4/V^2 value")
    check(r * Fraction(400, 401) ** 3 > 1, "[A] (4/V^2)(400/401)^3 > 1 (ratio increasing)")
    check(r ** 400 > 256 * 400 ** 3, "[A] (4/V^2)^400 > 256*400^3 (not-(D) for all L>=400)")
    check(r ** 400 > 3136 * CPRIME * 400 ** 3, "[A] (4/V^2)^400 > 3136 C' 400^3 (range, all L>=400)")

    # p >= K/3 (via K >= 3(L-1), exact at 400) and C_Q(2) < C'.
    check(K >= 3 * (L - 1), "[A] K(400) >= 3*399")
    check(3 * p >= K, "[A] 3p >= K at L=400")
    check(626502316 < CPRIME, "[A] C_Q(2) = 626502316 < C' (audited value)")
    check(CPRIME >= 147456, "[A] C' >= 147456 (sketch guard constant, block D)")
    # (21/20)^{L/2} >= 11 at L=400 by Bernoulli (exact check of the value).
    check(Fraction(21, 20) ** 200 > 11, "[A] (21/20)^200 > 11")
    return K, lp, p, h


# ---------------------------------------------------------------- [B]
def de_bruijn_binary(lp):
    """Cyclic binary de Bruijn word of order lp over {A,C} via Hierholzer."""
    adj = defaultdict(list)
    for w in range(2 ** lp):
        word = tuple((w >> (lp - 1 - i)) & 1 for i in range(lp))
        adj[word[:-1]].append(word)
    stack = [tuple([0] * (lp - 1))]
    circuit = []
    while stack:
        v = stack[-1]
        if adj.get(v):
            e = adj[v].pop()
            stack.append(e[1:])
        else:
            circuit.append(v)
            stack.pop()
    circuit.reverse()
    return "".join("A" if circuit[i][0] == 0 else "C" for i in range(len(circuit) - 1))


def windows(S, L):
    return [(S + S[: L - 1])[i : i + L] for i in range(len(S))]


def mers(S, m):
    return [(S + S[: m - 1])[i : i + m] for i in range(len(S))]


def euler_count_rooted_words(S, L):
    """Number of linear Euler circuits (word sequences) starting with a fixed
    multiplicity-1 edge word. Equals the number of rotation classes in the
    fibre (rooted-count lemma, x7-q3 Lemma 7.2)."""
    cnt = Counter(windows(S, L))
    e0w = next(w for w, c in cnt.items() if c == 1)
    rem = dict(cnt)
    rem[e0w] -= 1
    if rem[e0w] == 0:
        del rem[e0w]
    adj = defaultdict(list)
    for w in rem:
        adj[w[:-1]].append((w, w[1:]))
    target = e0w[:-1]
    count = [0]
    nodes = [0]

    def dfs(v):
        nodes[0] += 1
        if nodes[0] > 5000000:
            raise RuntimeError("DFS too large")
        if not rem:
            if v == target:
                count[0] += 1
            return
        for (w, head) in list(adj[v]):
            if rem.get(w, 0) > 0:
                rem[w] -= 1
                if rem[w] == 0:
                    del rem[w]
                dfs(head)
                rem[w] = rem.get(w, 0) + 1

    dfs(e0w[1:])
    return count[0], nodes[0]


def block_B():
    for (L, lp) in [(5, 3), (6, 3), (7, 3), (8, 4), (9, 4), (10, 4), (11, 4), (12, 5)]:
        B = de_bruijn_binary(lp)
        p = len(B)
        check(p == 2 ** lp, f"[B] |B| = 2^l' (L={L})")
        ext = B + B[: lp - 1]
        check(len({ext[i : i + lp] for i in range(p)}) == p, f"[B] B de Bruijn order l' (L={L})")
        check(set(B) == {"A", "C"}, f"[B] B over {{A,C}} (L={L})")
        S = B + B + "G" * (L - 1)
        h = len(S)
        check(h == 2 * p + L - 1, f"[B] h = 2p+L-1 (L={L})")
        cnt = Counter(windows(S, L))
        check(len(cnt) == p + 2 * L - 2, f"[B] s = p+2L-2 (L={L})")
        extB = B + B[: L - 1]
        bwins = [extB[i : i + L] for i in range(p)]
        check(len(set(bwins)) == p, f"[B] B^inf windows distinct (L={L})")
        for x in range(p):
            check(cnt[bwins[x]] == (2 if x <= p - L else 1), f"[B] multiplicity pattern x={x} (L={L})")
        jw = [w for w in cnt if "G" in w]
        check(len(jw) == 2 * L - 2 and all(cnt[w] == 1 for w in jw), f"[B] junction windows (L={L})")
        check(all("G" not in w for w in bwins), f"[B] B-windows G-free (L={L})")
        # (L-1)-mers: B-mers distinct; junction-internal distinct, disjoint.
        bm = mers(B, L - 1)
        check(len(set(bm)) == p, f"[B] B^inf (L-1)-mers distinct (L={L})")
        sm = mers(S, L - 1)
        junction_int = sm[2 * p - L + 2 : 2 * p + L - 1]
        check(len(junction_int) == 2 * L - 3, f"[B] junction internal vertex count (L={L})")
        check(len(set(junction_int)) == 2 * L - 3, f"[B] junction (L-1)-mers distinct (L={L})")
        check(all("G" in w for w in junction_int), f"[B] junction (L-1)-mers contain G (L={L})")
        check(not (set(junction_int) & set(bm)), f"[B] junction mers disjoint from B-mers (L={L})")
        check(sm[2 * p - L + 1] == bm[p - L + 1], f"[B] exit vertex = v_{{p-L+1}} (L={L})")
        check(sm[0] == bm[0], f"[B] entry vertex = v_0 (L={L})")
        # primitivity
        check(
            all(any(S[i] != S[(i + d) % h] for i in range(h)) for d in range(1, h) if h % d == 0),
            f"[B] S primitive (L={L})",
        )
        c, nodes = euler_count_rooted_words(S, L)
        check(c == 1, f"[B] singleton fibre, rooted count 1 (L={L})")
        check(nodes <= 2 * h, f"[B] DFS near-forced (L={L}, nodes={nodes}, h={h})")


# ---------------------------------------------------------------- [C]
def suffix_R(L):
    terms = [Fraction(comb(L, j)) * Fraction(-1, 60) ** j for j in range(L + 1)]
    suf = [Fraction(0)] * (L + 2)
    for j in range(L, -1, -1):
        suf[j] = suf[j + 1] + terms[j]
    return suf


def block_C():
    beta = Fraction(1, 56)
    # Exact identity: on the constant read multiset (every read = w), the
    # evaluator keeping subsets of size >= L-k+1 has error (60/56)^L * R_k,
    # R_k = sum_{j>=k} C(L,j)(-1/60)^j. Direct computation both sides.
    for (L, k) in [(6, 1), (6, 3), (10, 2), (10, 5), (12, 4)]:
        kept = beta ** L * sum(
            Fraction(comb(L, m)) * 60 ** m * (-1) ** (L - m) for m in range(L - k + 1, L + 1)
        )
        full = Fraction(59, 56) ** L
        Rk = suffix_R(L)[k]
        check(full - kept == Fraction(60, 56) ** L * Rk, f"[C] truncation identity (L={L},k={k})")
    # Grid: err(L,k) > tol(L) = 1/(64 K(L)) for all k <= L/16.
    for L in [16, 20, 24, 30, 40, 50, 60, 80, 100]:
        suf = suffix_R(L)
        tol = Fraction(1, 64 * K_of(L))
        for k in range(0, L // 16 + 1):
            err = Fraction(60, 56) ** L * abs(suf[k])
            check(err > tol, f"[C] err>tol (L={L},k={k})")
        # minimal admissible k on the grid is >= L/8 (stronger than L/16).
        mk = next(
            k for k in range(0, L + 1) if Fraction(60, 56) ** L * abs(suf[k]) < tol
        )
        check(Fraction(mk) >= Fraction(L, 8), f"[C] min-k >= L/8 (L={L})")


# ---------------------------------------------------------------- [D]
def block_D(K400):
    # a = u + 2l + 8 <= 3Lu for u >= 3, l <= L, L >= 2 (linear in l: endpoints).
    for u in range(3, 65):
        for L in range(2, 129):
            check(u + 8 <= 3 * L * u, "[D] a-endpoint l=0")
            check(u + 2 * L + 8 <= 3 * L * u, "[D] a-endpoint l=L")
    check(CPRIME >= 147456, "[D] C' >= 147456")
    # Entropy-bound ingredients (exact):
    #   H_2(1/16) >= 1/3  iff  (16/15)^45 >= 16;   log2 V <= 1/12 iff V^12 <= 2.
    check(Fraction(16, 15) ** 45 >= 16, "[D] (16/15)^45 >= 16 (H_2(1/16) >= 1/3)")
    check(V ** 12 <= 2, "[D] V^12 <= 2 (log2 V <= 1/12)")
    # Truncation-proof ingredients (note Sec. 3.2):
    #   (60/56)^L >= 2^{L/11} iff (15/14)^11 >= 2;
    #   (21/20)^{L/2} >= 2^{L/30} iff (21/20)^15 >= 2;
    #   H_2(0.06) >= 0.31 via (3/50)*4 + (47/50)*(2/25), i.e. 50^25 >= 4*47^25;
    #   4/V > 361/100 (rho = 2/sqrt(V) > 19/10, used for l' <= L-1).
    check(Fraction(15, 14) ** 11 >= 2, "[D] (15/14)^11 >= 2")
    check(Fraction(21, 20) ** 15 >= 2, "[D] (21/20)^15 >= 2")
    check(50 ** 25 >= 4 * 47 ** 25, "[D] 50^25 >= 4*47^25 (H_2(0.06) >= 0.31 ingredient)")
    check(Fraction(4 * 3136, 3307) > Fraction(361, 100), "[D] 4/V > 361/100")
    # L = 400 endpoint: err(400,25) > tol(400) exactly.
    L, k = 400, 25
    Rk = suffix_R(L)[k]
    err = Fraction(60, 56) ** L * abs(Rk)
    check(err > Fraction(1, 64 * K400), "[D] err(400,25) > 1/(64 K(400))")
    # Subset count for k = L/16 at scale vs the nL budget (constant 1):
    # kept terms per candidate >= C(400,24) (single term of sum_{j<k} C(400,j));
    # over all s candidates the total exceeds 1000 * (minimal-scale budget).
    # (Per-candidate count alone does not exceed the budget at L=400; it does
    # asymptotically, exponent 0.337L vs budget exponent 0.153L.)
    h400 = 16777615
    s400 = 8389406
    N7 = -(-CPRIME * h400 ** 4 * 7 // 400)
    check(s400 * comb(400, 376) > 1000 * (N7 * 400), "[D] s*C(400,376) > 1000 * N_7*400")


# ---------------------------------------------------------------- [E]
def block_E(K400, p):
    L = 400
    s = p + 2 * L - 2
    check(s == 8389406, "[E] s(400) = 8388608 + 798")
    # cost/(nL) >= s/3 (n1 >= n/3); compare with Prop 5.1's (2L-1)/3.
    check(Fraction(s, 3) > 10000 * Fraction(2 * L - 1, 3), "[E] s/3 > 10000*(2L-1)/3 at L=400")
    check(Fraction(p, 2 * L - 1) > 10000, "[E] p/(2L-1) > 10000 at L=400")
    check(s >= p, "[E] s >= p")


def main():
    K400, lp, p, h = block_A()
    block_B()
    block_C()
    block_D(K400)
    block_E(K400, p)
    print(f"verify_506_x7_sparse: ALL {CHECKS} exact checks pass")
    print(f"  L=400: K={K400}, l'={lp}, p={p}, h={h}, s={p + 798}")


if __name__ == "__main__":
    main()
