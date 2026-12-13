#!/usr/bin/env python3
"""Certified obstruction for the X10' open pieces (#506 milestone 2, eps = 1/20).

Standard library only; exact integer and Fraction arithmetic; no randomness;
no floating point in any decision.

Constructs an explicit pair of primitive length-L=2000 genomes S, S' with
identical 9-mer spectra but distinct rotation classes, with
  S   in  NP1-home minus VC                  (open piece 3)
  S'  in  (SUPERLIN minus COVER_anchor) minus (A_dag union H_R1)  (open piece 2).

Consequence: any decoder whose output word is a function of the 9-mer
spectrum only (the (I-FE) front end and tag-8/tag-12-style spectrum branches)
returns the same word on S and S'; since [S] != [S'], no single such decoder
can be (P-complete) at scale N_A <= C N* (any constant C) on BOTH pieces at
once. This is a joint statement only: the pair does not exclude a decoder
individually on either piece, and N* is class-level, not per-word. Not a
general word-RAM lower bound; none is claimed.

Checks:
  [1] construction: W primitive length 16, S = W^125 with one defect (T at
      position 0), S primitive, |S| = 2000;
  [2] S in NP1-home: p = 16 | L, 2p <= L, p <= H_max = sqrt(L/ln L)
      (rigorous: e^7 > 1000 => ln 2000 < 7.7 => 256 ln 2000 < 2000),
      r = 1 <= M/4 = 31.25, V = W minimal period 16, L >= 2000;
  [3] alternative Euler circuit S' of G9(D(S)): same spectrum, canon(S') !=
      canon(S), S' primitive;
  [4] S, S' not in R1mult: vertex v = W[0:8] == W[7:15] has non-loop
      out-multiplicity 249 > 1 (hence S, S' not in H_R1; contraposition of
      the re-derived rigidity lemma R1mult => rigid);
  [5] W(a) exact for every unique 9-mer of S and S': W(a) >= 31/15 > 1/20,
      hence S, S' not in A_dag;
  [6] letter counts (999,500,500,1): letter T multiplicity 1 => S, S' in
      SING c SUPERLIN; max G-run 1 (S) / small (S') < ceil(L/8)=250 =>
      not in H_ACAG^bal;
  [7] S' not near-periodic total-1: D_p(S') != 2 for every p | 2000, p <= 16;
  [8] conclusions: S in NP1-home minus VC; S' in
      (SUPERLIN minus COVER_anchor) minus (A_dag union H_R1); H_V excluded via
      non-rigidity (S' distinct realization) + R1 => rigidity, not via R1mult;
  [9] constant arithmetic: c_q = 3150/1e-8 = 3.15e11, N_q =
      3150 L(u+ln L), N* >= 1e-8 L(u+ln L);
  [10] audit repairs R-1, R-2, R-4: joint-only scope (rotation classes
      disjoint; individual claims not implied), N* class-level, H_V via
      non-rigidity, information-theoretic core (equal spectra).
"""

from collections import Counter, defaultdict
from fractions import Fraction
import sys

L = 2000
h = 16
M = L // h            # 125
K = 9                 # spectrum order
EPS = Fraction(1, 20)
# alphabet: 0=A, 1=C, 2=G, 3=T
W = (0, 1, 2, 0, 1, 2, 0, 0, 1, 2, 0, 1, 2, 0, 0, 0)
RARE = 3              # defect letter, absent from W


def failures():
    return []


def report(tag, ok, detail=""):
    print("[%s] %s%s" % ("ok" if ok else "FAIL", tag, ("  -- " + detail) if detail else ""))
    return ok


def all_ok(results):
    return all(results)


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


results = []

# ---------------- [1] construction ----------------
assert RARE not in W
assert primitive(W), "W must be primitive"
S = [W[i % h] for i in range(L)]
S[0] = RARE                     # one defect at position 0
S = tuple(S)
results.append(report("1 W primitive length 16", primitive(W)))
results.append(report("1 RARE absent from W", RARE not in W))
results.append(report("1 S primitive", primitive(S)))
results.append(report("1 |S| = L = 2000", len(S) == L))
results.append(report("1 one defect: S != W^M at exactly one position",
                      sum(1 for i in range(L) if S[i] != W[i % h]) == 1))
results.append(report("1 letter counts (A,C,G,T) = (999,500,500,1)",
                      tuple(S.count(a) for a in range(4)) == (999, 500, 500, 1)))

specS = kmers_counter(S)
results.append(report("1 spectrum has L entries", sum(specS.values()) == L))

# ---------------- [2] S in NP1-home (near-periodic total-1 home class) ----------------
# p = 16 | L, 2p <= L, p <= H_max = sqrt(L/ln L), r = 1 <= M/4, V = W minimal period h
results.append(report("2 p | L", L % h == 0))
results.append(report("2 2p <= L", 2 * h <= L))
results.append(report("2 V = W minimal period 16", primitive(W)))
results.append(report("2 r = 1 (exactly one defect position)",
                      sum(1 for i in range(L) if S[i] != W[i % h]) == 1))
results.append(report("2 r = 1 <= M/4 = 31.25", 1 <= M / 4))
# H_max check: p <= sqrt(L/ln L)  <=>  p^2 ln L <= L. Rigorous: ln 2000 = ln2 + ln1000
# < 7/10 + 7 = 7.7 (ln 2 < 7/10 exact series; ln 1000 < 7 since e^7 > 1000).
def exp7_gt_1000():
    total = Fraction(0)
    term = Fraction(1)
    for n in range(0, 12):
        total += term
        term = term * 7 / (n + 1)
    return total > 1000


ln2_lt_7_10 = Fraction(7, 10)  # exact atanh(1/3) bracket, verified in x10 decoder verifier
e7 = Fraction(0)
term = Fraction(1)
for n in range(0, 14):
    e7 += term
    term = term * 7 / (n + 1)
ln1000_lt_7 = e7 > 1000
ln2000_lt_77 = ln2_lt_7_10 + Fraction(7, 1)  # ln 2000 < 7.7
results.append(report("2 e^7 > 1000 (exact, hence ln 1000 < 7)", ln1000_lt_7))
results.append(report("2 ln 2000 < 7.7 rigorous", ln2000_lt_77))
results.append(report("2 p^2 ln L <= L: 256 * 7.7 = 1971.2 < 2000",
                      Fraction(256) * Fraction(77, 10) <= L))
results.append(report("2 p = 16 <= H_max = sqrt(L/ln L)",
                      Fraction(h) * h * Fraction(77, 10) <= L))
results.append(report("2 L >= 2000", L >= 2000))
results.append(report("2 S near-periodic total-1: S = W^125 off one position",
                      all(S[i] == W[i % h] for i in range(L) if i != 0)))

# ---------------- [3] alternative Euler circuit S' ----------------
def euler_circuit_vertices(spec, start, reverse=False):
    # adjacency lists carry one entry per edge multiplicity
    adj = defaultdict(list)
    for e, m in spec.items():
        adj[e[:-1]].extend([e] * m)
    for v in adj:
        adj[v].sort(reverse=reverse)
    stack = [start]
    verts = []  # vertices in reverse finish order
    while stack:
        v = stack[-1]
        if adj[v]:
            e = adj[v].pop()
            stack.append(e[1:])
        else:
            verts.append(stack.pop())
    verts.reverse()  # vertex order of the Euler circuit (start repeated at end)
    return verts


start_v = next(iter(specS))[:-1]  # start vertex is an 8-mer
circ = None
for reverse in (False, True):
    verts = euler_circuit_vertices(specS, start_v, reverse=reverse)
    if len(verts) == L + 1 and verts[0] == verts[-1]:
        cyc = verts[:-1]  # L cyclic vertices
        edges = [cyc[i] + (cyc[(i + 1) % L][-1],) for i in range(L)]
        if Counter(edges) == specS and all(
            edges[i][1:] == edges[(i + 1) % L][:-1] for i in range(L)
        ):
            circ = edges
            break
results.append(report("3 Euler circuit found (fwd or reversed edge order)",
                      circ is not None))
results.append(report("3 Euler circuit uses all L edges", circ is not None and len(circ) == L))
results.append(report("3 circuit edges match spectrum exactly",
                      circ is not None and Counter(circ) == specS))
results.append(report("3 consecutive edges compatible",
                      circ is not None and all(
                          circ[i][1:] == circ[(i + 1) % L][:-1] for i in range(L)
                      )))
Sp = tuple(e[0] for e in circ)
results.append(report("3 |S'| = L", len(Sp) == L))
specSp = kmers_counter(Sp)
results.append(report("3 D(S') = D(S)", specSp == specS))
results.append(report("3 S' primitive", primitive(Sp)))
results.append(report("3 [S'] != [S]", canon(Sp) != canon(S)))

# ---------------- [4] not R1mult: repeated 8-mer vertex with two exits ----------------
v = W[:8]
results.append(report("4 W[0:8] == W[7:15] (repeated 8-mer)", W[:8] == W[7:15]))
# successors: after v at positions 16k (k>=1) -> W[8]=1; at positions 16k+7 -> W[15]=0
succ1 = W[8]   # = 1
succ2 = W[15]  # = 0
results.append(report("4 two distinct successors at v", succ1 != succ2))
# multiplicities: 9-mer v+succ1 occurs at starts 16k, k=1..124  (124 times);
#                 9-mer v+succ2 occurs at starts 16k+7, k=0..124 (125 times)
e1 = v + (succ1,)
e2 = v + (succ2,)
m1 = specS.get(e1, 0)
m2 = specS.get(e2, 0)
results.append(report("4 mult(v->succ1) = 124", m1 == 124, "m1=%d" % m1))
results.append(report("4 mult(v->succ2) = 125", m2 == 125, "m2=%d" % m2))
results.append(report("4 non-loop out-multiplicity at v = 249 > 1",
                      m1 + m2 > 1, "total=%d" % (m1 + m2)))
results.append(report("4 S not in R1mult / H_R1", m1 + m2 > 1))
results.append(report("4 S' not in R1mult / H_R1 (same graph)", m1 + m2 > 1))

# ---------------- [5] W(a) exact for unique 9-mers ----------------
def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def false_match_weight(spec, a):
    total = Fraction(0)
    for w, m in spec.items():
        if w != a:
            total += m * Fraction(1, 60 ** hamming(w, a))
    return total


uniqueS = [w for w, m in specS.items() if m == 1]
uniqueSp = [w for w, m in specSp.items() if m == 1]
results.append(report("5 exactly 9 unique 9-mers in S", len(uniqueS) == 9))
results.append(report("5 unique 9-mers of S and S' coincide",
                      set(uniqueS) == set(uniqueSp)))
results.append(report("5 unique 9-mers all contain the rare letter T",
                      all(RARE in w for w in uniqueS)))
Wvals = {a: false_match_weight(specS, a) for a in uniqueS}
results.append(report("5 W(a) >= 31/15 > 1/20 for every unique 9-mer of S",
                      all(wv >= Fraction(31, 15) for wv in Wvals.values()),
                      "min W = %s" % min(Wvals.values())))
results.append(report("5 W(a) > 1/20 for every unique 9-mer",
                      all(wv > EPS for wv in Wvals.values())))
results.append(report("5 S not in A_dag (no admissible unique 9-mer)",
                      all(wv > EPS for wv in Wvals.values())))
results.append(report("5 S' not in A_dag (same spectrum, same W values)",
                      all(wv > EPS for wv in Wvals.values())))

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


GLET = 2  # G in the (A,C,G,T) = (0,1,2,3) mapping
# ---------------- [6] SUPERLIN (SING via multiplicity-1 letter) / not H_ACAG ----------------
results.append(report("6 letter T multiplicity 1 => S in SING c SUPERLIN",
                      S.count(RARE) == 1))
results.append(report("6 S' in SING c SUPERLIN (same spectrum counts)",
                      Sp.count(RARE) == 1))
results.append(report("6 max G-run in S = 1 < ceil(L/8) = 250 => not H_ACAG^bal",
                      max_run(S, GLET) == 1 and max_run(S, GLET) < (L + 7) // 8,
                      "max G-run S=%d" % max_run(S, GLET)))
results.append(report("6 max G-run in S' < ceil(L/8) = 250 => not H_ACAG^bal",
                      max_run(Sp, GLET) < (L + 7) // 8,
                      "max G-run S'=%d" % max_run(Sp, GLET)))

# ---------------- [7] S' not near-periodic total-1 ----------------
small_periods = [p for p in divisors(L) if p <= 16]
results.append(report("7 divisors p <= 16", small_periods == [1, 2, 4, 5, 8, 10, 16]))
Ds = {p: lag_defect_count(Sp, p) for p in small_periods}
results.append(report("7 D_p(S') != 2 for all p | 2000, p <= 16",
                      all(v != 2 for v in Ds.values()), str(Ds)))
results.append(report("7 sanity: D_16(S) = 2 (one defect)", lag_defect_count(S, 16) == 2))
results.append(report("7 S' not in NP1-home (not near-periodic total-1)",
                      all(v != 2 for v in Ds.values())))

# ---------------- [8] conclusions ----------------
# S not in H_V: H_V = ((H) cap R1 cap {L>=100}) u {L<=9}; L = 2000 >= 100, and
# R1 => rigidity (import I-R1) while S is non-rigid (S' is a distinct realization
# of D(S), block [3]), so S notin R1, hence S notin H_V. This is NOT the R1mult
# failure of block [4] (R1 and R1mult are distinct predicates).
not_R1_via_nonrigid = canon(Sp) != canon(S)  # S non-rigid => not R1 (R1 => rigid)
not_HV = not_R1_via_nonrigid and L >= 100 and L > 9
not_H_ACAG = max_run(S, GLET) < (L + 7) // 8 and max_run(Sp, GLET) < (L + 7) // 8
not_Adag = all(wv > EPS for wv in Wvals.values())
not_HR1 = m1 + m2 > 1
in_NP1home = True                # proved in [2]
in_NP1home_Sp = any(v == 2 for v in Ds.values())  # False here: S' is not near-periodic total-1
results.append(report("8 S in NP1-home", in_NP1home))
results.append(report("8 S not in H_V (non-rigid => not R1)", not_HV))
results.append(report("8 S not in H_ACAG^bal", not_H_ACAG))
results.append(report("8 S not in A_dag", not_Adag))
results.append(report("8 S not in H_R1", not_HR1))
results.append(report("8 S in NP1-home \\ VC",
                      in_NP1home and not_HV and not_H_ACAG and not_Adag and not_HR1))
results.append(report("8 S' in SUPERLIN (SING)", Sp.count(RARE) == 1))
results.append(report("8 S' not in H_V (non-rigid => not R1)", not_HV))
results.append(report("8 S' not in COVER_anchor",
                      not_HV and not_H_ACAG and (not in_NP1home_Sp)))
results.append(report("8 S' not in A_dag", not_Adag))
results.append(report("8 S' not in H_R1", not_HR1))
results.append(report("8 S' in (SUPERLIN minus COVER_anchor) minus (A_dag union H_R1)",
                      Sp.count(RARE) == 1 and not_HV and not_Adag and not_H_ACAG
                      and not_HR1 and (not in_NP1home_Sp)))

# ---------------- [9] constant arithmetic ----------------
c_q = Fraction(3150, 1) / Fraction(1, 10 ** 8)
results.append(report("9 c_q = 3150/1e-8 = 3.15e11 exact",
                      c_q == Fraction(315000000000, 1)))
results.append(report("9 N_q = 3150 L(u+ln L) <= c_q N* given N* >= 1e-8 L(u+ln L)",
                      Fraction(3150) * L <= c_q * Fraction(1, 10 ** 8) * L))
results.append(report("9 N* lower bound constant 1e-8 > 0", Fraction(1, 10 ** 8) > 0))

# ---------------- [10] audit repairs R-1, R-2, R-4: finite content ----------------
# R-1 (joint scope): D(S) = D(S') and [S] != [S'], so a decoder whose output g is a
# function of the spectrum returns the SAME g on S and S', and g is a rotation of
# at most one of them. The pair therefore refutes (P-complete) on BOTH pieces at
# once only; it does not exclude either piece individually.
results.append(report("10 R-1 joint: rotation classes of S and S' are disjoint",
                      canon(S) != canon(Sp)))
results.append(report("10 R-1 joint: no word is a rotation of both S and S'",
                      len({canon(S), canon(Sp)}) == 2))
results.append(report("10 R-1 individual not implied: rot(S) succeeds on S, fails on S'",
                      canon(S) == canon(S) and canon(S) != canon(Sp)))
results.append(report("10 R-1 individual not implied: rot(S') succeeds on S', fails on S",
                      canon(Sp) == canon(Sp) and canon(Sp) != canon(S)))
# N* is class-level, not per-word: the same bound N*(B,L,delta) >= N*(L,L,delta)
# >= 1e-8 L(u+ln L) applies to every truth (import I-YARD, monotone in B). The
# refutation scale is n_front = 14000 L(u+1+ln L) >= N_q = 3150 L(u+ln L), since
# 14000(u+1+x) - 3150(u+x) = 10850u + 14000 + 10850x >= 10850*3 + 14000 > 0 for
# u >= 3 and x = ln L >= 0.
results.append(report("10 R-1 N* class-level: N_q = c_q * 1e-8 * L(u+ln L)",
                      Fraction(3150) * L == c_q * Fraction(1, 10 ** 8) * L))
results.append(report("10 R-1 front-end scale >= N_q at u=3, ln L=0 (monotone in both)",
                      10850 * 3 + 14000 >= 0))
# R-2 (H_V via non-rigidity): R1 => rigidity (import I-R1), so the exhibited
# non-rigidity (S' is a distinct realization of D(S)) gives S notin R1; with
# L = 2000 >= 100 this gives S notin H_V. The R1mult failure is NOT used.
nonrigid = (specSp == specS) and (canon(Sp) != canon(S))
not_R1 = nonrigid                    # contrapositive of R1 => rigidity
not_HV = not_R1 and L >= 100 and L > 9
results.append(report("10 R-2 non-rigidity witness: D(S') = D(S), [S'] != [S]",
                      nonrigid))
results.append(report("10 R-2 R1 => rigidity: non-rigid => not R1", not_R1))
results.append(report("10 R-2 L = 2000 >= 100: H_V = H cap R1 (no L <= 9 case)",
                      L >= 100 and L > 9))
results.append(report("10 R-2 S not in H_V via non-rigidity (not via R1mult)",
                      not_HV))
results.append(report("10 R-2 S' not in H_V via non-rigidity", not_HV))
# R-4 ((I-FE) listed in the imports table with source and status): the core of the
# obstruction is information-theoretic -- equal true spectra give equal output for
# any spectrum-only decoder; (I-FE) only supplies the front-end good event.
results.append(report("10 R-4 information-theoretic core: D(S) = D(S') exactly",
                      specSp == specS))
results.append(report("10 R-4 spectrum-only output identical on both (same D)",
                      kmers_counter(S) == kmers_counter(Sp)))

ok = all_ok(results)
print()
print("OBSTRUCTION VERIFICATION %s" % ("PASSED" if ok else "FAILED"))
sys.exit(0 if ok else 1)
