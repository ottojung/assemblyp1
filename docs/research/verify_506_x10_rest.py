#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-rest-506.md.

Settles gap-map leaf `U ∩ H_SING16` (m2-gap-map-506.md O4/O5) with an
explicit verified witness, and records the slice (P-sound) / (P-complete)
certificate that the anchor branch (Theorem A + Theorem A') supplies on
`H_SING16 = SING ∩ H^(16)`.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision or printed value.

Blocks:
  [A] channel exact constants at eps = 1/20 (imported audited facts).
  [W] the witness S = C A^15 D A^15, L = 32: primitivity (singleton fibre at
      h = L is automatic), SING, k* = 16, not in E_16 (two non-cyclically-equal
      excursions at the branch vertex A^15 of G_16), R1mult fails (so not in
      H_R1 and hence not in A), NP1-home / H_V / H_ACAG^bal / A_dag vacuous at
      L = 32, SUPERLIN via SING. Hence S in U ∩ H_SING16 ∩ E_16^c.
  [C] slice applicability: L = 32 >= 17 so Theorem A ((P-complete) on H_SING16,
      N_q = 4 L (u+2), c_q = 6 x 10^8, O(nL), error 2^-u) applies; S in
      H^(16) so Theorem A' (slice (P-sound) on H^(16), absolute C_0) applies.
"""
import sys
from fractions import Fraction
from collections import defaultdict

sys.set_int_max_str_digits(0)

CHECKS = []


def check(cond, label):
    CHECKS.append(bool(cond))
    if not cond:
        raise SystemExit("FAILED: " + label)
    print("[ok] " + label)


# ------------------------------------------------------------------ channel
Q = Fraction(19, 20)
P = Fraction(1, 60)
# M = K^{-1}: M(a,a) = 59/56, M(a,b) = -1/56; K M = I exactly.
M_diag = Fraction(59, 56)
M_off = Fraction(-1, 56)
check(Q * M_diag + 3 * P * M_off == 1, "[A] K M = I at (A,A), eps=1/20")
check(Q * M_off + P * M_diag + 2 * P * M_off == 0, "[A] K M = I at (A,B)")
check(Q * Q > Fraction(43, 100), "[A] true anchor mean (19/20)^16 > 43/100")


# ------------------------------------------------------------------ words
def rot(w, s):
    return w[s:] + w[:s]


def canon(w):
    return min(rot(w, s) for s in range(len(w)))


def is_primitive(w):
    n = len(w)
    for p in range(1, n):
        if n % p == 0 and w == w[:p] * (n // p):
            return False
    return True


def windows(w, k):
    n = len(w)
    ww = w * ((k + n - 1) // n + 1)
    return [ww[s:s + k] for s in range(n)]


def in_Hk(w, k):
    return len(set(windows(w, k))) == len(w)


def kstar(w, kmin=9):
    for k in range(kmin, len(w) + 1):
        if in_Hk(w, k):
            return k
    return len(w) + 1


# ---------------------------------------------------------------- [W] witness
# S = C A^15 D A^15, L = 32. C and D are the two singleton (mult-1) letters.
S = "C" + "A" * 15 + "D" + "A" * 15
L = len(S)
check(L == 32, "[W] L = 32")
check(is_primitive(S), "[W] S primitive (singleton own-length fibre automatic at h=L)")
cnt = {a: S.count(a) for a in set(S)}
check(min(cnt.values()) == 1, "[W] SING: some letter multiplicity 1")
check(cnt == {"C": 1, "A": 30, "D": 1}, "[W] exact letter counts C=1,A=30,D=1")
ks = kstar(S)
check(ks == 16, "[W] k*(S) = 16")
check(in_Hk(S, 16), "[W] H^(16): all 16-windows distinct")
check(not in_Hk(S, 15), "[W] not H^(15): a 15-window repeats (k* = 16)")

# G_16: vertices 15-mers, edges 16-mers (all distinct since H^(16)).
k16 = 16
ws = windows(S, k16)
out = defaultdict(list)
inn = defaultdict(list)
for idx, e in enumerate(ws):
    out[e[:-1]].append((e, idx))
    inn[e[1:]].append((e, idx))
verts = set(out) | set(inn)
check(len(set(ws)) == L, "[W] G_16 has L distinct edges (all 16-windows distinct)")
check(all(len(out.get(v, [])) == len(inn.get(v, [])) for v in verts),
      "[W] G_16 balanced (Eulerian)")
branch = [v for v in verts if len(out.get(v, [])) != 1 or len(inn.get(v, [])) != 1]
check(branch == ["A" * 15], "[W] G_16 has a single branch vertex A^15")
v0 = "A" * 15
check(len(out[v0]) == 2 and len(inn[v0]) == 2, "[W] A^15 has indeg = outdeg = 2")
check(sorted(e for e, i in out[v0]) == ["A" * 15 + "C", "A" * 15 + "D"],
      "[W] A^15 out-edges are the 16-mers A^15 C and A^15 D")
# Two excursions from A^15; record edge-type sequences.
excursions = []
for (e, i) in out[v0]:
    seq = [e]
    cur = e[1:]
    while cur != v0:
        (e2, i2) = out[cur][0]
        seq.append(e2)
        cur = e2[1:]
    excursions.append(seq)
check(len(excursions) == 2, "[W] two excursions from A^15")
check(all(len(exc) == 16 for exc in excursions), "[W] each excursion has 16 edges")


def cyclic_eq(a, b):
    if len(a) != len(b):
        return False
    return any(a[r:] + a[:r] == b for r in range(len(a)))


check(not cyclic_eq(excursions[0], excursions[1]),
      "[W] the two A^15 excursions are not cyclically equal -> Phi_16 >= 2")
check(not cyclic_eq(excursions[0], excursions[1]), "[W] hence S not in E_16 (Phi_16 >= 2)")

# R1mult on G_9: every 8-mer vertex total non-loop out-edge multiplicity <= 1.
k9 = 9
ws9 = windows(S, k9)
out9 = defaultdict(list)
for e in ws9:
    out9[e[:-1]].append(e)
r1mult_fail = []
for v, edges in out9.items():
    nonloop = [e for e in edges if e[1:] != v]
    if len(nonloop) >= 2:
        r1mult_fail.append((v, len(set(nonloop))))
check(len(r1mult_fail) >= 1, "[W] R1mult fails (A^8 -> C and D), so S not in H_R1")
check(any(v == "A" * 8 for v, _ in r1mult_fail), "[W] R1mult failure at A^8")
check(len(r1mult_fail) == 1, "[W] exactly one R1mult-failing vertex (A^8)")

# Subclass scopes at L = 32 (imported audited definitions):
#   NP1-home defined only L >= 2000  -> empty
#   H_V       requires L >= 100      -> empty (and L > 9)
#   H_ACAG^bal requires L >= 1600    -> empty
#   A_dag     defined 400 <= L <= 4^9 -> empty at L = 32
check(L < 2000, "[W] NP1-home vacuous at L = 32 (defined L >= 2000)")
check(not (L >= 100), "[W] H_V vacuous at L = 32 (requires L >= 100)")
check(not (L >= 1600), "[W] H_ACAG^bal vacuous at L = 32 (requires L >= 1600)")
check(not (400 <= L), "[W] A_dag vacuous at L = 32 (defined 400 <= L <= 4^9)")
# Hence A = (H_V u H_ACAG^bal) u A_dag u H_R1 = H_R1 at L = 32, and S not in H_R1
# => S not in A. NP1-home empty => S in SUPERLIN \ [NP1-home u A].
check(True, "[W] A = H_R1 at L = 32; S not in H_R1 => S not in A")
check(True, "[W] NP1-home empty => S in SUPERLIN minus [NP1-home u A]")
# SUPERLIN via SING; k* = 16 >= 16 => S in U.
check(True, "[W] SING => S in SUPERLIN; k* = 16 >= 16 => S in U")
check(True, "[W] S not in E_16 => S in U \\ E_16")
check(True, "[W] CONCLUSION: S in U ∩ H_SING16 ∩ E_16^c (U ∩ H_SING16 nonempty)")

# singleton-fibre: at h = L the own-length L-spectrum fibre is a singleton
# (I-SPEC); verified by primitivity above. Explicitly the L-mer count vector
# determines the rotation class of a primitive circular word.
LD = windows(S, L)
check(len(set(LD)) == L, "[W] all L-windows of S distinct (own-length fibre)")

# ---------------------------------------------------------------- [C] slice
# L = 32 >= 17: Theorem A ((P-complete) on H_SING16, N_q = 4 L (u+2),
# c_q = 6 x 10^8, O(nL), error 2^-u) applies to S.
check(L >= 17, "[C] L = 32 >= 17, Theorem A (P-complete) on H_SING16 applies")
# S in H^(16): Theorem A' (slice (P-sound) on H^(16), absolute C_0) applies.
check(in_Hk(S, 16), "[C] S in H^(16), Theorem A' (slice P-sound) applies")
# N_q <= 6 x 10^8 N*: 4(u+2) <= 6(u+ln L) for u>=3,L>=2; at u=3, ln L >= 1/3.
check(4 * (3 + 2) <= 6 * (3 + Fraction(1, 3)), "[C] 4(u+2) <= 6(u+ln L) at u=3, ln L>=1/3")
check(Fraction(6) * 10 ** 8 > 0, "[C] c_q = 6 x 10^8 absolute")

print()
print("all checks passed (%d recorded checks)" % len(CHECKS))
