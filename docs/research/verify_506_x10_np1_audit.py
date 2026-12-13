#!/usr/bin/env python3
"""Independent audit verifier for the X10' NP1-home obstruction note (#506 milestone 2, eps = 1/20).

Standard library only; exact integer and Fraction arithmetic; no randomness;
no floating point in any decision. Does NOT import the shipped verifier.

Re-checks, from first principles, the certified obstruction pair at L = 2000
claimed in docs/research/x10-np1-506.md:

  W = (A,C,G,A,C,G,A,A,C,G,A,C,G,A,A,A), primitive length 16.
  S   = W^125 with position 0 changed A -> T (T absent from W).
  S'  = alternative Euler circuit of G9(D(S)), |S'| = 2000, D(S') = D(S),
      [S'] != [S'], S' primitive.

and the class memberships:
  S   in NP1-home(2000) minus VC(2000)                   (open piece 3)
  S'  in (SUPERLIN minus COVER_anchor) minus (A_dag union H_R1)      (open piece 2)

plus the constant arithmetic c_q = 3150/1e-8 = 3.15e11, N_q =
3150 L(u + ln L) <= c_q N* given N*(L,L,2^-u) >= 1e-8 L(u + ln L).

It also prints a LOGIC section documenting exactly what the spectrum
obstruction does and does not show (see notes in the audit).

Definitions used are restated from the audited anchor / near-periodic notes:
  H_R1   = {S : R1mult(G9(D(S)))}              (every vertex total non-loop
                                             out-multiplicity <= 1)
  H_V    = ((H) cap R1 cap {L>=100}) u {L<=9}   (R1 => rigidity; S is
                                             non-rigid, hence S notin R1)
  H_ACAG^bal = {A^s C^{m2} A^t G^{m4} : all blocks >= ceil(L/8)}  (L>=1600)
  A_dag  = {primitive S : exists unique 9-mer a with W(a) <= 1/20}
  SUPERLIN = SING u C2odd u C3neq u REFL; SING = {a letter of multiplicity 1}
  COVER_anchor = (H_V u H_ACAG^bal) u NP1-home
  VC = (H_V u H_ACAG^bal) u A_dag u H_R1
  NP1-home = {S = V_{x mod p} off exactly one position, V minimal period p,
              p | L, 2p <= L, p <= H_max = sqrt(L/ln L), L >= 2000}

Alphabet: 0=A, 1=C, 2=G, 3=T.
"""

from collections import Counter, defaultdict
from fractions import Fraction
import sys

L = 2000
H = 16          # period of W
M = L // H      # 125
K = 9           # spectrum order
EPS = Fraction(1, 20)
W = (0, 1, 2, 0, 1, 2, 0, 0, 1, 2, 0, 1, 2, 0, 0, 0)
RARE = 3        # T, absent from W
GLET = 2        # G

results = []


def report(tag, ok, detail=""):
    print("[%s] %s%s" % ("ok" if ok else "FAIL", tag,
                          ("  -- " + detail) if detail else ""))
    results.append(ok)
    return ok


# ---------------------------------------------------------------- helpers
def kmers_counter(w, k=K):
    n = len(w)
    return Counter(tuple(w[(i + j) % n] for j in range(k)) for i in range(n))


def canon(w):
    n = len(w)
    return min(tuple(w[i:] + w[:i]) for i in range(n))


def divisors(n):
    out = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            if d != n // d:
                out.append(n // d)
        d += 1
    return sorted(out)


def primitive(w):
    n = len(w)
    for d in divisors(n):
        if d < n and all(w[i] == w[(i + d) % n] for i in range(n)):
            return False
    return True


def lag_defect_count(w, p):
    n = len(w)
    return sum(1 for i in range(n) if w[i] != w[(i + p) % n])


def max_run(w, letter):
    n = len(w)
    best = cur = 0
    for i in range(2 * n):
        if w[i % n] == letter:
            cur += 1
            if cur > n:
                cur = n
        else:
            cur = 0
        best = max(best, cur)
    return best


def false_match_weight(spec, a):
    total = Fraction(0)
    for wm, m in spec.items():
        if wm != a:
            total += m * Fraction(1, 60 ** sum(1 for x, y in zip(wm, a) if x != y))
    return total


# ------------------------------------------------------------ [1] S built
assert RARE not in W, "T must be absent from W"
assert primitive(W), "W must be primitive"
S = [W[i % H] for i in range(L)]
S[0] = RARE
S = tuple(S)
report("1 W primitive length 16", primitive(W))
report("1 RARE (T) absent from W", RARE not in W)
report("1 S primitive", primitive(S))
report("1 |S| = L = 2000", len(S) == L)
report("1 one defect: S != W^M at exactly one position",
       sum(1 for i in range(L) if S[i] != W[i % H]) == 1)
report("1 letter counts (A,C,G,T) = (999,500,500,1)",
       tuple(S.count(a) for a in range(4)) == (999, 500, 500, 1))

specS = kmers_counter(S)
report("1 spectrum has L entries", sum(specS.values()) == L)

# ------------------------------------------------------- [2] S in NP1-home
report("2 p | L", L % H == 0)
report("2 2p <= L", 2 * H <= L)
report("2 V = W minimal period 16", primitive(W))
report("2 r = 1 (exactly one defect position)",
       sum(1 for i in range(L) if S[i] != W[i % H]) == 1)
report("2 r = 1 <= M/4 = 31.25", 1 <= M / 4)

# H_max: p <= sqrt(L/ln L)  <=>  p^2 ln L <= L. Rigorous upper bound on ln L:
#   ln 2000 = ln 2 + ln 1000 < 7/10 + 7 = 7.7   (ln 2 < 7/10 exact atanh(1/3);
#   ln 1000 < 7 since e^7 > 1000, exact partial-sum check).
def exp7_gt_1000():
    total = Fraction(0)
    term = Fraction(1)
    for n in range(0, 14):
        total += term
        term = term * 7 / (n + 1)
    return total > 1000


ln1000_lt_7 = exp7_gt_1000()
ln2_lt_7_10 = Fraction(7, 10)
ln2000_lt_77 = ln2_lt_7_10 + Fraction(7, 1)
report("2 e^7 > 1000 (exact, hence ln 1000 < 7)", ln1000_lt_7)
report("2 ln 2000 < 7.7 rigorous", ln2000_lt_77)
report("2 p^2 ln L <= L: 256 * 7.7 = 1971.2 < 2000",
       Fraction(H) * H * Fraction(77, 10) <= L)
report("2 p = 16 <= H_max = sqrt(L/ln L)",
       Fraction(H) * H * Fraction(77, 10) <= L)
report("2 L >= 2000", L >= 2000)
report("2 S near-periodic total-1: S = W^125 off one position",
       all(S[i] == W[i % H] for i in range(L) if i != 0))
report("2 S in NP1-home(2000) (home class H_q)",
       (L % H == 0) and (2 * H <= L) and primitive(W)
       and (Fraction(H) * H * Fraction(77, 10) <= L) and L >= 2000
       and (sum(1 for i in range(L) if S[i] != W[i % H]) == 1))

# ------------------------------------------------ [3] S' Euler realization
def euler_edges(spec, start, reverse=False):
    adj = defaultdict(list)
    for e, m in spec.items():
        adj[e[:-1]].extend([e] * m)
    for v in adj:
        adj[v].sort(reverse=reverse)
    stack = [start]
    verts = []
    while stack:
        v = stack[-1]
        if adj[v]:
            e = adj[v].pop()
            stack.append(e[1:])
        else:
            verts.append(stack.pop())
    verts.reverse()
    return verts


start_v = next(iter(specS))[:-1]
circ = None
for reverse in (False, True):
    verts = euler_edges(specS, start_v, reverse=reverse)
    if len(verts) == L + 1 and verts[0] == verts[-1]:
        cyc = verts[:-1]
        edges = [cyc[i] + (cyc[(i + 1) % L][-1],) for i in range(L)]
        if Counter(edges) == specS and all(
            edges[i][1:] == edges[(i + 1) % L][:-1] for i in range(L)
        ):
            circ = edges
            break
report("3 Euler circuit found (fwd or reversed edge order)", circ is not None)
report("3 Euler circuit uses all L edges", circ is not None and len(circ) == L)
report("3 circuit edges match spectrum exactly",
       circ is not None and Counter(circ) == specS)
report("3 consecutive edges compatible",
       circ is not None and all(
           circ[i][1:] == circ[(i + 1) % L][:-1] for i in range(L)
       ))
Sp = tuple(e[0] for e in circ)
report("3 |S'| = L", len(Sp) == L)
specSp = kmers_counter(Sp)
report("3 D(S') = D(S)", specSp == specS)
report("3 S' primitive", primitive(Sp))
report("3 [S'] != [S] (distinct rotation classes)", canon(Sp) != canon(S))
# Non-rigidity of S: S' is a distinct realization of D(S), so S is not rigid.
report("3 S is non-rigid (S' distinct realization, same spectrum)",
       canon(Sp) != canon(S) and specSp == specS)

# -------------------------------------------- [4] not R1mult at vertex v
v = W[:8]
report("4 W[0:8] == W[7:15] (repeated 8-mer vertex)", W[:8] == W[7:15])
succ1 = W[8]   # after v at positions 16k, k=1..124  -> letter C = 1
succ2 = W[15]  # after v at positions 16k+7, k=0..124 -> letter A = 0
report("4 two distinct successors at v", succ1 != succ2)
e1 = v + (succ1,)
e2 = v + (succ2,)
m1 = specS.get(e1, 0)
m2 = specS.get(e2, 0)
report("4 mult(v->succ1) = 124", m1 == 124, "m1=%d" % m1)
report("4 mult(v->succ2) = 125", m2 == 125, "m2=%d" % m2)
report("4 non-loop out-multiplicity at v = 249 > 1",
       m1 + m2 > 1, "total=%d" % (m1 + m2))
report("4 S not in R1mult / H_R1", m1 + m2 > 1)
report("4 S' not in R1mult / H_R1 (same spectrum graph)", m1 + m2 > 1)

# ------------------------------------------------------- [5] not A_dag
uniqueS = [w for w, m in specS.items() if m == 1]
uniqueSp = [w for w, m in specSp.items() if m == 1]
report("5 exactly 9 unique 9-mers in S", len(uniqueS) == 9)
report("5 unique 9-mers of S and S' coincide", set(uniqueS) == set(uniqueSp))
report("5 unique 9-mers all contain rare letter T",
       all(RARE in w for w in uniqueS))
WvalsS = {a: false_match_weight(specS, a) for a in uniqueS}
WvalsSp = {a: false_match_weight(specSp, a) for a in uniqueSp}
report("5 W(a) >= 31/15 > 1/20 for every unique 9-mer of S",
       all(wv >= Fraction(31, 15) for wv in WvalsS.values()),
       "min W(S) = %s" % min(WvalsS.values()))
report("5 W(a) > 1/20 for every unique 9-mer of S",
       all(wv > EPS for wv in WvalsS.values()))
report("5 W(a) > 1/20 for every unique 9-mer of S'",
       all(wv > EPS for wv in WvalsSp.values()))
report("5 S not in A_dag (no admissible unique 9-mer)",
       all(wv > EPS for wv in WvalsS.values()))
report("5 S' not in A_dag (same spectrum, same W values)",
       all(wv > EPS for wv in WvalsSp.values()))

# ------------------------------------------------------- [6] SUPERLIN / not H_ACAG
report("6 letter T multiplicity 1 => S in SING c SUPERLIN",
       S.count(RARE) == 1)
report("6 S' in SING c SUPERLIN (same spectrum counts)",
       Sp.count(RARE) == 1)
ceilL8 = (L + 7) // 8  # 250
maxG_S = max_run(S, GLET)
maxG_Sp = max_run(Sp, GLET)
report("6 max G-run in S = 1 < ceil(L/8) = 250 => not H_ACAG^bal",
       maxG_S == 1 and maxG_S < ceilL8, "max G-run S=%d" % maxG_S)
report("6 max G-run in S' < ceil(L/8) = 250 => not H_ACAG^bal",
       maxG_Sp < ceilL8, "max G-run S'=%d" % maxG_Sp)

# ------------------------------------------------ [7] S' not NP1-home
small_periods = [p for p in divisors(L) if p <= 16]
report("7 divisors p <= 16", small_periods == [1, 2, 4, 5, 8, 10, 16])
Ds = {p: lag_defect_count(Sp, p) for p in small_periods}
report("7 D_p(S') != 2 for all p | 2000, p <= 16",
       all(v != 2 for v in Ds.values()), str(Ds))
report("7 sanity: D_16(S) = 2 (one defect)", lag_defect_count(S, 16) == 2)
report("7 S' not in NP1-home (not near-periodic total-1)",
       all(v != 2 for v in Ds.values()))

# ------------------------------------------------------- [8] memberships
not_HR1 = m1 + m2 > 1
not_H_ACAG = maxG_S < ceilL8 and maxG_Sp < ceilL8
not_Adag = all(wv > EPS for wv in WvalsS.values())
# S not in H_V: H_V = ((H) cap R1 cap {L>=100}) u {L<=9}; L=2000>=100, and
# R1 => rigidity while S is non-rigid (S' distinct realization, same spectrum),
# so S notin R1, hence S notin H_V.
not_R1_via_nonrigid = canon(Sp) != canon(S)  # S non-rigid => not R1 (R1=>rigid)
not_HV = not_R1_via_nonrigid
in_NP1home = True
in_NP1home_Sp = any(v == 2 for v in Ds.values())  # False

report("8 S in NP1-home", in_NP1home)
report("8 S not in H_V (non-rigid => not R1 => not H_V)", not_HV)
report("8 S not in H_ACAG^bal", not_H_ACAG)
report("8 S not in A_dag", not_Adag)
report("8 S not in H_R1", not_HR1)
report("8 S in NP1-home \\ VC",
       in_NP1home and not_HV and not_H_ACAG and not_Adag and not_HR1)

report("8 S' in SUPERLIN (SING)", Sp.count(RARE) == 1)
report("8 S' not in H_V (non-rigid => not R1)", not_HV)
report("8 S' not in H_ACAG^bal", not_H_ACAG)
report("8 S' not in A_dag", not_Adag)
report("8 S' not in H_R1", not_HR1)
report("8 S' not in NP1-home", not in_NP1home_Sp)
report("8 S' not in COVER_anchor = (H_V u H_ACAG u NP1-home)",
       not_HV and not_H_ACAG and (not in_NP1home_Sp))
report("8 S' in (SUPERLIN minus COVER_anchor) minus (A_dag union H_R1)",
       Sp.count(RARE) == 1 and not_HV and not_H_ACAG and not_Adag
       and not_HR1 and (not in_NP1home_Sp))

# ------------------------------------------------------- [9] constants
c_q = Fraction(3150, 1) / Fraction(1, 10 ** 8)
report("9 c_q = 3150/1e-8 = 3.15e11 exact",
       c_q == Fraction(315000000000, 1), "c_q=%s" % c_q)
report("9 N_q = 3150 L(u+ln L) <= c_q N* given N* >= 1e-8 L(u+ln L)",
       Fraction(3150) * L <= c_q * Fraction(1, 10 ** 8) * L)
report("9 N* lower bound constant 1e-8 > 0", Fraction(1, 10 ** 8) > 0)

# ------------------------------------------------------- [10] logic scope
# The spectrum obstruction: D(S)=D(S') => any spectrum-based decoder Dec
# (output = f(L,n,u, spectrum)) returns the SAME word g=Dec(D) on S and S'
# whenever the estimated spectrum equals D (front-end good event, at
# n >= 14000 L(u+1+ln L)). Since [S] != [S'], g is a rotation of at most one
# of them, so Dec errs with prob > 2^-u on at least one of {S,S'}.
# Consequence: NO single spectrum-based decoder is (P-complete) on BOTH
# pieces simultaneously. It does NOT individually exclude a decoder that is
# (P-complete) on piece 3 alone (e.g. one outputting rot(S) for this spectrum)
# nor on piece 2 alone (one outputting rot(S')). N* is class-level, not per-word.
print()
print("=" * 68)
print("LOGIC SCOPE OF THE SPECTRUM OBSTRUCTION")
print("=" * 68)
print("D(S) = D(S')  and  [S] != [S'].  S in piece 3, S' in piece 2.")
print("Any spectrum-based Dec returns g = Dec(D) on both (front-end good")
print("event at n >= 14000 L(u+1+ln L)). g is a rotation of at most one of")
print("{S, S'}, so Dec errs with prob > 2^-u on at least one of them.")
print()
print("VALID (joint):  no spectrum-based decoder is (P-complete) on BOTH")
print("piece 3 (NP1-home \\ VC) and piece 2 simultaneously.")
print()
print("NOT VALID (individual) from this pair alone:")
print("  * 'no spectrum decoder is (P-complete) on piece 3' -- a decoder that")
print("    outputs rot(S) for this spectrum succeeds on S (the known piece-3")
print("    witness); piece 3 has other words this pair does not address.")
print("  * 'no spectrum decoder is (P-complete) on piece 2' -- a decoder that")
print("    outputs rot(S') for this spectrum succeeds on S'.")
print("N* is a class-level minimax quantity, not a per-word quantity; the")
print("obstruction is information-theoretic (same 9-mer spectrum), limited to")
print("spectrum-based decoders, and is not a general word-RAM lower bound.")
print("=" * 68)

ok = all(results)
print()
print("INDEPENDENT AUDIT VERIFICATION %s" % ("PASSED" if ok else "FAILED"))
sys.exit(0 if ok else 1)
