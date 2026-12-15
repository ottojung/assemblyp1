#!/usr/bin/env python3
"""Exact checker for docs/research/x10-o4-decoder-506.md (O4 obstruction).

Packet: #506 milestone 2 research (exactly eps = 1/20), gap-map leaf O4,
slice h = L (B = L), L >= 2000 for the named class.  This checker verifies
the exact arithmetic of the located-vote obstruction on the family
S_U^(L) (markers T, C, G at 0, 100, 300, A elsewhere); it is standard
library only, with exact integer / Fraction arithmetic (no floating
point in any decision, no randomness).

Blocks:
  [A] the per-block hit probability p1 = 16*(19/20)^15/60 and its bounds;
  [B] the uniform located-mass bound: Ghat(125) < 7/8, Ghat(127) <= 1/2,
      and the per-block ratio bound 9/10 that carries both to all larger
      block counts (hence all L >= 2000 resp. L >= 2032);
  [C] the every-fixed-gate corollary: the explicit threshold
      L0(K) = 16*(128 + floor(9K/56)) at sample gates (the Bernoulli step
      (10/9)^j >= 1 + j/9 is checked exactly at the sample exponents);
  [D] the literal L = 2000 instance geometry: markers, anchor windows
      around the least singleton C, the identity sum_j K(A^16, W_j) = p1,
      and the block count (at most three special blocks for every start);
  [E] a deterministic toy: the implication "located => at most one
      non-special block hit" and "located at 0 => no non-special block
      hit", exhaustive over binary reads at small parameters (evidence
      for the displayed instances only; the general implication is
      proved in the note);
  [F] note-text and gap-map status checks.

No log comparison occurs in this note, so no log bounds are needed.
"""

from fractions import Fraction
from math import comb
from pathlib import Path

CHECKS = []


def check(cond, label):
    CHECKS.append((bool(cond), label))
    print(f"[{'ok' if cond else 'FAIL'}] {label}")
    if not cond:
        raise SystemExit(f"FAILED: {label}")


HERE = Path(__file__).resolve().parent

# ---------------------------------------------------------------- [A]
p1 = Fraction(4, 15) * Fraction(19, 20) ** 15
check(p1 == 16 * Fraction(19, 20) ** 15 * Fraction(1, 60),
      "[A] p1 = 16*(19/20)^15/60")
check(Fraction(1, 9) < p1 < Fraction(1, 8), "[A] 1/9 < p1 < 1/8")
q1 = 1 - p1
check(0 < q1 < 1, "[A] 0 < 1-p1 < 1")


def F(N):
    """P[Bin(N, p1) <= 1] exactly."""
    return q1 ** N + N * p1 * q1 ** (N - 1)


def Ghat(m):
    """160*(16m+15)*F(m-3): the n*P_loc bound at block count m, gate 160L."""
    return 160 * (16 * m + 15) * F(m - 3)


# ---------------------------------------------------------------- [B]
g125 = Ghat(125)
g126 = Ghat(126)
g127 = Ghat(127)
check(g125 < Fraction(7, 8), "[B] Ghat(125) < 7/8 (bound at L=2000)")
check(g127 <= Fraction(1, 2), "[B] Ghat(127) <= 1/2 (bound at L=2032)")
# Ratio bound: Ghat(m+1)/Ghat(m) =
#   ((16m+31)/(16m+15)) * F(N+1)/F(N), N = m-3, and
#   F(N+1)/F(N) = (1-p1) * (1-p1+(N+1)p1)/(1-p1+N*p1)
#              <= (1-p1) * (1 + 1/N).
# Both factors decrease in m (resp. N); at m = 125, N = 122:
ratio125 = Fraction(16 * 125 + 31, 16 * 125 + 15) * q1 * (1 + Fraction(1, 122))
check(ratio125 <= Fraction(9, 10),
      "[B] ratio bound at m=125: (2031/2015)*(1-p1)*(123/122) <= 9/10")
check(ratio125 == Fraction(2031, 2015) * q1 * Fraction(123, 122),
      "[B] ratio expression is (2031/2015)*(1-p1)*(123/122)")
# The two factor monotonicities used above (exact rational differences):
check(Fraction(16 * 125 + 31, 16 * 125 + 15)
      > Fraction(16 * 126 + 31, 16 * 126 + 15),
      "[B] (16m+31)/(16m+15) = 1 + 16/(16m+15) decreases at m=125")
check(1 + Fraction(1, 122) > 1 + Fraction(1, 123),
      "[B] 1 + 1/N decreases at N=122")
# Direct exact values at the first three blocks (evidence for the ratio):
check(g126 < g125, "[B] Ghat(126) < Ghat(125) exact")
check(g127 < g126, "[B] Ghat(127) < Ghat(126) exact")
check(g125 < Fraction(61, 100), "[B] Ghat(125) < 61/100")

# ---------------------------------------------------------------- [C]
# Every-fixed-gate corollary: at gate n = 5KL (u = 3), the bound is
# (K/32) * Ghat(m) <= (K/32) * Ghat(127) * (9/10)^(m-127)
#                  <= (K/64) * (9/10)^j,  j = m - 127.
# (10/9)^j >= 1 + j/9 (Bernoulli) gives (9/10)^j < 56/K once
# j = floor(9K/56) + 1, hence the bound is < (K/64)*(56/K) = 7/8.
check(g127 <= Fraction(1, 2), "[C] Ghat(127) <= 1/2 (used in the scaling)")
for K in (1, 32, 100, 1000, 10000):
    j = (9 * K) // 56 + 1
    check(Fraction(10, 9) ** j >= 1 + Fraction(j, 9),
          f"[C] Bernoulli (10/9)^j >= 1 + j/9 at j={j} (K={K})")
    check(1 + Fraction(j, 9) > Fraction(K, 56),
          f"[C] 1 + j/9 > K/56 at j={j} (K={K})")
    exact_bound = Fraction(K, 32) * g127 * Fraction(9, 10) ** j
    check(exact_bound < Fraction(7, 8),
          f"[C] (K/32)*Ghat(127)*(9/10)^j < 7/8 at K={K}, j={j}")
    L0 = 16 * (128 + (9 * K) // 56)
    check(L0 == 16 * (127 + j), f"[C] L0({K}) = 16*(127+j) = {L0}")

# ---------------------------------------------------------------- [D]
L = 2000
S = ["A"] * L
S[0], S[100], S[300] = "T", "C", "G"
from collections import Counter

counts = Counter(S)
check(counts == Counter({"A": 1997, "C": 1, "G": 1, "T": 1}),
      "[D] letter counts of literal S_U at L=2000")
check(S[100] == "C", "[D] least singleton letter is C at p=100")


def K(word_e, word_w):
    d = sum(1 for a, b in zip(word_e, word_w) if a != b)
    return Fraction(19, 20) ** (16 - d) * Fraction(1, 60) ** d


def cyc(S, start, k=16):
    return [S[(start + i) % len(S)] for i in range(k)]


W = []
ok = True
for j in range(16):
    w = cyc(S, 100 - j)
    W.append(w)
    if w[j] != "C" or any(w[s] != "A" for s in range(16) if s != j):
        ok = False
check(ok, "[D] W_j (j=0..15) is C at offset j and A elsewhere at L=2000")
check(sum(K(["A"] * 16, w) for w in W) == p1,
      "[D] sum_j K(A^16, W_j) = p1 exactly")
check(len({tuple(w) for w in W}) == 16, "[D] the 16 anchor windows are distinct")

markers = {0, 100, 300}
m = L // 16
check(m == 125, "[D] m = floor(2000/16) = 125 blocks")
worst_special = 0
all_a16 = True
for x in range(L):
    special = 0
    for b in range(m):
        start = (x + 16 * b) % L
        win = cyc(S, start)
        if any(pos in markers for pos in
               ((start + i) % L for i in range(16))):
            special += 1
        elif win != ["A"] * 16:
            all_a16 = False
    worst_special = max(worst_special, special)
check(all_a16, "[D] every non-special block truth window is A^16 (all starts)")
check(worst_special <= 3,
      f"[D] at most 3 special blocks for every start (worst={worst_special})")

# ---------------------------------------------------------------- [E]
# Deterministic toy: binary alphabet {A,C}, S = A^11 C (L=12), window k=4.
# Anchor windows around the singleton C at p=11.  For every start x and
# every binary read, check: located => at most one non-special block hit;
# located at origin p-x => no non-special block hit.
Lt, kt = 12, 4
St = ["A"] * (Lt - 1) + ["C"]
pt = Lt - 1
Wt = [tuple(St[(pt - j + s) % Lt] for s in range(kt)) for j in range(kt)]
check(len(set(Wt)) == 4, "[E] toy anchor windows are distinct")
mt = Lt // kt
violations = 0
located_count = 0
for x in range(Lt):
    i0 = (pt - x) % Lt
    # block truth windows and special flags (marker = position pt)
    special_flags = []
    for b in range(mt):
        positions = [(x + kt * b + i) % Lt for i in range(kt)]
        special_flags.append(pt in positions)
    for bits in range(2 ** Lt):
        Y = tuple("C" if (bits >> i) & 1 else "A" for i in range(Lt))
        hits = []  # (j, t)
        for t in range(Lt):
            win = tuple(Y[(t + s) % Lt] for s in range(kt))
            for j in range(kt):
                if win == Wt[j]:
                    hits.append((j, t))
        if not hits:
            continue
        origins = {(t + j) % Lt for (j, t) in hits}
        if len(origins) != 1:
            continue
        located_count += 1
        origin = origins.pop()
        block_hits = 0
        for b in range(mt):
            if special_flags[b]:
                continue
            win = tuple(Y[(kt * b + s) % Lt] for s in range(kt))
            if win in Wt:
                block_hits += 1
        if block_hits > 1:
            violations += 1
        if origin == i0 and block_hits > 0:
            violations += 1
check(located_count > 0, f"[E] toy has located reads ({located_count})")
check(violations == 0,
      "[E] toy: located => <=1 non-special block hit; located at 0 => none")

# ---------------------------------------------------------------- [F]
note = HERE / "x10-o4-decoder-506.md"
text = note.read_text()
for token in ("2032", "2000", "9/10", "7/8", "O4 stays **OPEN**",
              "128 + floor(9K/56)", "located-vote"):
    check(token in text, f"[F] note contains {token!r}")
gapmap = (HERE / "m2-gap-map-506.md").read_text()
check("x10-o4-decoder-506.md" in gapmap,
      "[F] gap map cites the O4 decoder note")

print(f"all checks passed ({len(CHECKS)} recorded checks)")
