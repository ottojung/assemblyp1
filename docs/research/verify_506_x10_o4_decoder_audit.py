#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-decoder-506.md.

Written from the definitions in x10-anchor-506.md (ANCHOR, Definition 2.1),
x10-shiftmass-506.md (ANCHOR-SM, Definition 3.2), composition3-promise-506.md
(Definition P/V), x10-pu-remainder-506.md (Proposition 4.2, Theorem B) and the
O4 gap map.  It shares no code with the author's
verify_506_x10_o4_decoder.py and does not import it.

Standard library only; exact integer / Fraction arithmetic; no randomness; no
floating point in any decision (floats appear only in a few printed labels).

Blocks:
  [A] the per-block hit probability p1 from the kernel, and its exact bounds;
  [B] the located-mass bound Ghat: exact values, the 9/10 ratio over a range,
      monotonicity;
  [C] the every-fixed-gate threshold L0(K) = 16*(128 + floor(9K/56)) for every
      K in a long exact range (not only the author's five samples);
  [D] the literal class S_U^(L) at L = 2000 from the definitions: letters,
      primitivity, SING, k* >= 16, A^16 multiplicity (not in H^(16)), the 16
      anchor windows, the block geometry for every start, p1 by summation;
  [E] exhaustive toys with a different alphabet/length than the author's:
      exact located probability per start against the exact binomial bound,
      and the block-hit implication, enumerating every read;
  [F] scope/status text checks (O4 stays OPEN, no upgrade).
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path

CHECKS = []


def check(cond, label):
    CHECKS.append((bool(cond), label))
    print(f"[{'ok' if cond else 'FAIL'}] {label}")
    if not cond:
        raise SystemExit("FAILED: " + label)


HERE = Path(__file__).resolve().parent

# ------------------------------------------------------------------ kernel
# Exactly eps = 1/20 symmetric substitution: K(a,a) = 19/20, K(a,b) = 1/60.
# For two k-mers at Hamming distance d:
#   K(e,w) = (19/20)^(k-d) (1/60)^d = 57^(k-d) / 60^k     (20 = 60/3).


def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def kmer_kernel(k, e, w):
    d = hamming(e, w)
    return Fraction(57 ** (k - d), 60 ** k)


# ------------------------------------------------------------------- [A]
# p1 = sum_j K(A^16, W_j), W_j = C at offset j, A elsewhere.
p1 = 16 * kmer_kernel(16, ("A",) * 16, tuple("C" if s == 0 else "A" for s in range(16)))
check(p1 == Fraction(4, 15) * Fraction(19, 20) ** 15,
      "[A] p1 = 16*K(A^16, C A^15) = (4/15)(19/20)^15")
check(p1 == 16 * Fraction(57) ** 15 / Fraction(60) ** 16,
      "[A] p1 = 16*57^15/60^16 (integer form)")
check(Fraction(1, 9) < p1 < Fraction(1, 8), "[A] 1/9 < p1 < 1/8")
check(0 < 1 - p1 < 1, "[A] 0 < 1-p1 < 1")
q1 = 1 - p1

# ------------------------------------------------------------------- [B]


def F(N):
    """Pr[Bin(N, p1) <= 1], exact (N >= 1)."""
    return q1 ** N + N * p1 * q1 ** (N - 1)


def Ghat(m):
    """n*P_loc at n = 160L: 160*(16m+15)*F(m-3)."""
    return 160 * (16 * m + 15) * F(m - 3)


check(F(1) == 1, "[B] F(1) = Pr[Bin(1,p1) <= 1] = 1")
check(F(2) == q1 ** 2 + 2 * p1 * q1, "[B] F(2) literal")
g125, g126, g127 = Ghat(125), Ghat(126), Ghat(127)
check(g125 < Fraction(61, 100), "[B] Ghat(125) < 61/100")
check(g125 < Fraction(7, 8), "[B] Ghat(125) < 7/8")
check(g127 <= Fraction(1, 2), "[B] Ghat(127) <= 1/2")
# exact ratio Ghat(m+1)/Ghat(m) <= 9/10 on a long range (not sampling: exact)
bad = [m for m in range(125, 401) if not (Ghat(m + 1) / Ghat(m) <= Fraction(9, 10))]
check(not bad, "[B] Ghat(m+1)/Ghat(m) <= 9/10 for every m = 125..400 (exact)")
check(all(Ghat(m + 1) < Ghat(m) for m in range(125, 401)),
      "[B] Ghat strictly decreasing on m = 125..400 (exact)")
# the two monotone factors at m = 125 (the proof's exact inputs)
fac1 = Fraction(16 * 125 + 31, 16 * 125 + 15)
fac2 = q1 * (1 + Fraction(1, 122))
check(fac1 == Fraction(2031, 2015), "[B] (16m+31)/(16m+15) at m=125 is 2031/2015")
check(fac1 * fac2 <= Fraction(9, 10), "[B] (2031/2015)*(1-p1)*(123/122) <= 9/10")
check(Fraction(16 * 126 + 31, 16 * 126 + 15) < fac1,
      "[B] (16m+31)/(16m+15) decreases from m=125 to 126")
check(q1 * (1 + Fraction(1, 123)) < fac2, "[B] q*(1+1/N) decreases from N=122 to 123")
# propagation: Ghat(m) <= Ghat(127)*(9/10)^(m-127) for a range
check(all(Ghat(m) <= g127 * Fraction(9, 10) ** (m - 127) for m in range(127, 401)),
      "[B] Ghat(m) <= Ghat(127)*(9/10)^(m-127), m = 127..400")
check(all(Ghat(m) < Fraction(7, 8) for m in range(125, 401)),
      "[B] Ghat(m) < 7/8 for m = 125..400")
check(all(Ghat(m) <= Fraction(1, 2) for m in range(127, 401)),
      "[B] Ghat(m) <= 1/2 for m = 127..400")

# ------------------------------------------------------------------- [C]
# Corollary 4.2: at gate n = 5KL (u = 3), bound (K/32)*Ghat(m) with
# j = m-127 >= floor(9K/56)+1; Bernoulli (10/9)^j >= 1+j/9 > K/56.
KMAX = 3000
bad = []
for K in range(1, KMAX + 1):
    j = 9 * K // 56 + 1
    if not (Fraction(10, 9) ** j >= 1 + Fraction(j, 9)):
        bad.append((K, "bernoulli"))
    if not (1 + Fraction(j, 9) > Fraction(K, 56)):
        bad.append((K, "threshold"))
    if not (Fraction(K, 64) * Fraction(9, 10) ** j < Fraction(7, 8)):
        bad.append((K, "final"))
    if not (Fraction(K, 32) * g127 * Fraction(9, 10) ** j < Fraction(7, 8)):
        bad.append((K, "g127"))
check(not bad, f"[C] every fixed gate K = 1..{KMAX}: Bernoulli step, 1+j/9 > K/56 and the 7/8 bound (exact)")
check(all(16 * (128 + 9 * K // 56) == 16 * (127 + (9 * K // 56 + 1)) for K in range(1, KMAX + 1)),
      "[C] L0(K) = 16*(128 + floor(9K/56)) = 16*(127+j) for every K in range")
check(Fraction(9 * 1 // 56 + 1, 9) > Fraction(1, 56), "[C] K=1 instance j=1 > 9/56")

# ------------------------------------------------------------------- [D]
# Literal S_U^(L) at L = 2000 from the definitions (T, C, G at 0, 100, 300).
L = 2000
S = ["A"] * L
S[0], S[100], S[300] = "T", "C", "G"
counts = Counter(S)
check(counts == Counter({"A": L - 3, "C": 1, "G": 1, "T": 1}),
      "[D] letter multiplicities A:L-3, C=G=T=1")
check(min(ch for ch, c in counts.items() if c == 1) == "C",
      "[D] least singleton letter is C")
check(S.index("C") == 100, "[D] C is at p = 100")
# primitive: no proper period d | L
divisors = [d for d in range(1, L) if L % d == 0]
periods = [d for d in divisors if all(S[i] == S[(i + d) % L] for i in range(L))]
check(not periods, "[D] S_U is primitive (no period d | L, all divisors tested)")


def cyclic_count(runs, k):
    return sum(max(0, hi - lo + 1 - k + 1) for lo, hi in runs)


runs = [(1, 99), (101, 299), (301, L - 1)]
a16 = cyclic_count(runs, 16)
a15 = cyclic_count(runs, 15)
check(a16 == L - 48, f"[D] A^16 occurs L-48 = {a16} times (so S_U not in H^(16))")
check(a15 > 1, f"[D] A^15 occurs {a15} times (so k*(S_U) >= 16)")
# the 16 anchor windows around p = 100 (Lemma 2.2)
W = [tuple(S[(100 - j + s) % L] for s in range(16)) for j in range(16)]
check(all(w[j] == "C" and all(w[s] == "A" for s in range(16) if s != j)
          for j, w in enumerate(W)),
      "[D] W_j is C at offset j and A elsewhere")
check(len(set(W)) == 16, "[D] the 16 anchor windows are distinct")
check(sum(kmer_kernel(16, ("A",) * 16, w) for w in W) == p1,
      "[D] sum_j K(A^16, W_j) = p1")
# block geometry for every start x
m = L // 16
check(m == 125, "[D] m = floor(L/16) = 125")
markers = {0, 100, 300}
worst = 0
non_special_a16 = True
for x in range(L):
    special = 0
    for b in range(m):
        positions = [(x + 16 * b + i) % L for i in range(16)]
        if any(pos in markers for pos in positions):
            special += 1
        elif [S[pos] for pos in positions] != ["A"] * 16:
            non_special_a16 = False
    worst = max(worst, special)
check(non_special_a16, "[D] every non-special block truth window is A^16 (all starts)")
check(worst == 3, "[D] worst-case special blocks over all starts is exactly 3")
# starts s_b distinct: differences 16k mod L are never 0 for 1 <= |k| <= m-1
check(all((16 * k) % L != 0 for k in range(1, m)),
      "[D] block starts are pairwise distinct mod L")
# starts s_b hit a 16-arc at most once (the proof's diameter step)
check(all(not (0 < (16 * k) % L <= 15 or 0 < k and L - (16 * k) % L <= 15)
          for k in range(1, m)),
      "[D] no two block starts lie in one 16-arc")

# ------------------------------------------------------------------- [E]
# Exhaustive toys, different parameters from the author's [E] toy.
# Alphabet letters, truth S = A except three markers, anchor window k = 2
# around the least singleton letter.  For every start x and every read Y
# (all of them) the exactly weighted located probability is compared with
# Pr[Bin(N(x), p1_toy) <= 1], N(x) = number of non-special blocks.  This is
# the per-start form of Corollary 3.4, hence stronger than the averaged one.


def toy(Lt, k, letters, marker_map, r):
    St = ["A"] * Lt
    for pos, ch in marker_map.items():
        St[pos % Lt] = ch
    cnt = Counter(St)
    singletons = [ch for ch in letters if cnt[ch] == 1]
    if not singletons:
        return None
    cstar = min(singletons)
    p = St.index(cstar)
    Wt = [tuple(St[(p - j + s) % Lt] for s in range(k)) for j in range(k)]
    if len(set(Wt)) != k:
        return None
    A = len(letters)

    def Kt(a, b):
        return Fraction(1 - r) if a == b else Fraction(r, A - 1)

    def kmer_Kt(e, w):
        out = Fraction(1)
        for a, b in zip(e, w):
            out *= Kt(a, b)
        return out

    p1t = sum(kmer_Kt(("A",) * k, w) for w in Wt)
    mt = Lt // k
    markers = set(marker_map)
    # integer weights: Kt(a,b) = num/den with common den = (A-1)/r scaled;
    # use Fractions directly for the weight but only one product per read.
    located_all = Fraction(0)
    onehit_all = Fraction(0)
    located_worst = Fraction(0)
    formula_bad = []
    implication_bad = []
    for x in range(Lt):
        T = [St[(x + i) % Lt] for i in range(Lt)]
        loc = Fraction(0)
        onehit = Fraction(0)
        for Y in product(letters, repeat=Lt):
            w = Fraction(1)
            for i in range(Lt):
                w *= Kt(T[i], Y[i])
            hits = []
            for t in range(Lt):
                win = tuple(Y[(t + s) % Lt] for s in range(k))
                for j in range(k):
                    if win == Wt[j]:
                        hits.append((j, t))
            block_hits = 0
            nonspecial_hits = 0
            for b in range(mt):
                if tuple(Y[(k * b + s) % Lt] for s in range(k)) in Wt:
                    block_hits += 1
                    positions = [(x + k * b + i) % Lt for i in range(k)]
                    if not any(pos in markers for pos in positions):
                        nonspecial_hits += 1
            if hits:
                origins = {(t + j) % Lt for (j, t) in hits}
                if len(origins) == 1:
                    loc += w
                    if block_hits > 1:
                        implication_bad.append((x, Y))
            if nonspecial_hits <= 1:
                onehit += w
        N = sum(1 for b in range(mt)
                if not any(((x + k * b + i) % Lt) in markers for i in range(k)))
        bound = sum(comb(N, i) * p1t ** i * (1 - p1t) ** (N - i)
                    for i in range(min(1, N) + 1)) if N >= 0 else Fraction(1)
        if not (loc <= bound):
            formula_bad.append((x, loc, bound, N))
        if not (onehit == bound):
            formula_bad.append((x, "onehit", onehit, bound, N))
        located_worst = max(located_worst, loc)
        located_all += loc
        onehit_all += onehit
    return {
        "p1": p1t, "m": mt, "loc_max": located_worst,
        "loc_mean": located_all / Lt,
        "bad": formula_bad, "impl": implication_bad,
    }


# Toy E1: binary {A,C}, single marker C, L = 12, k = 2 (m = 6, N >= 5).
e1 = toy(12, 2, ["A", "C"], {7: "C"}, Fraction(1, 20))
check(e1 is not None, "[E] E1 toy defined")
check(not e1["bad"], "[E] E1 ({A,C}, C at 7, L=12, k=2): exact per-start P_loc <= Bin(N,p1)")
check(not e1["impl"], "[E] E1: located => at most one block-aligned hit")
# Toy E2: binary, substitution 1/4 (dense hits), L = 12, k = 2.
e2 = toy(12, 2, ["A", "C"], {5: "C"}, Fraction(1, 4))
check(e2 is not None and not e2["bad"],
      "[E] E2 ({A,C}, C at 5, L=12, k=2, r=1/4): exact P_loc <= Bin(N,p1)")
check(not e2["impl"], "[E] E2: located => at most one block-aligned hit")
# Toy E3: ternary {A,C,G}, three markers C,G,C, L = 10, k = 2 (m = 5).
e3 = toy(10, 2, ["A", "C", "G"], {1: "C", 4: "G", 7: "C"}, Fraction(1, 3))
check(e3 is not None and not e3["bad"],
      "[E] E3 ({A,C,G}, C,G,C at 1,4,7, L=10, k=2, r=1/3): exact P_loc <= Bin(N,p1)")
check(not e3["impl"], "[E] E3: located => at most one block-aligned hit")
# Toy E4: ternary, markers clustered (adversarial), L = 10, k = 2.
e4 = toy(10, 2, ["A", "C", "G"], {1: "C", 2: "G", 3: "C"}, Fraction(1, 3))
check(e4 is not None and not e4["bad"],
      "[E] E4 (clustered markers 1,2,3, L=10, k=2, r=1/3): exact P_loc <= Bin(N,p1)")
check(not e4["impl"], "[E] E4: located => at most one block-aligned hit")
# Toy E5: ternary, markers across the wrap (0, 9, 5), L = 10, k = 2.
e5 = toy(10, 2, ["A", "C", "G"], {0: "C", 9: "G", 5: "C"}, Fraction(1, 3))
check(e5 is not None and not e5["bad"],
      "[E] E5 (wrap markers 0,9,5, L=10, k=2, r=1/3): exact P_loc <= Bin(N,p1)")
check(not e5["impl"], "[E] E5: located => at most one block-aligned hit")

# ------------------------------------------------------------------- [F]
note = (HERE / "x10-o4-decoder-506.md").read_text()
for token in ("O4 stays **OPEN**", "no general lower bound", "2032",
              "7/8", "9/10", "128 + floor(9K/56)", "located-vote"):
    check(token in note, f"[F] note contains {token!r}")
gap = (HERE / "m2-gap-map-506.md").read_text()
check("x10-o4-decoder-506.md" in gap, "[F] gap map cites the O4 decoder note")
check("x10-o4-decoder-review-506.md" in gap, "[F] gap map cites this review")
check("AUDIT-STATUS: <<" in gap, "[F] gap map carries an AUDIT-STATUS quote")

print(f"all checks passed ({len(CHECKS)} recorded checks)")
