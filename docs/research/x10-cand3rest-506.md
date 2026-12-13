# Three-`C` words at `B = L`: the bounded-lag peak set determines every non-core gap triple, and every short circle is decodable by the full-lag histogram (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note, audit-repaired and re-audit-repaired.** Session 50,
2026-12-13, branch `research/506-s50-cand3restfix2-20261213`, based on
`origin/research/506-s50-cand3restreaudit-20261213` at `bc2dacad`, merged
with `origin/research/506-s50-cand3restaudit-20261213` and with
`origin/optimal-noisy`. The independent audit
`docs/research/x10-cand3rest-audit-506.md` (verifier
`verify_506_x10_cand3rest_audit.py`) at
`origin/research/506-s50-cand3restaudit-20261213` commit `3ec10040`
returned **FAIL as stated** and recorded repairs R1-R5; this note applies
them: R1 restricts the three-`C` promise classes to `{A,C}` words, R2 gates
mode `P` on `|Pk| >= 2`, R3 adds spectrum forcing, R4 fixes proof wording,
R5 fixes the specification. The independent re-audit
`docs/research/x10-cand3rest-reaudit-506.md` (verifier
`verify_506_x10_cand3rest_reaudit.py`) at
`origin/research/506-s50-cand3restreaudit-20261213` commit `bc2dacad`
returned **PASS with repairs** and recorded P1-P8; this version applies
them: P1 the Theorem 6.2 tournament exponent `2^{-(u+2)}` and budget,
P2 the `|C_S| = 3` restriction of the Theorem 6.3 mode-`P` peak event,
P3 "a letter outside `{A,C}`" (not "non-`A`"), P4 Lemma 2.1 disjointness
for `L > 2B0`, P5 the Corollary 4.6 constant forms, P6 the R2 prose (peak
event only), P7 the open-set scope (three-`C` truths), P8 `H_bnd` at
`L = 5000`. The repaired Theorems 6.1-6.3 are stated at their repaired
scope below.
This packet delivers **Goal B** on the repaired subfamily, plus a complete
small-`L` branch, and states the exact open set. **Goal A is not
achieved**: the open set (the remainder with at least two "middle" gaps of
size in `(2000, L-2000)`, `L > 5000`, plus the non-`{A,C}` three-`C`
truths) is still open, and no general lower bound is claimed. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered. No
Lean, no manuscript change, no milestone completion.

Companion finite verifier:
[`verify_506_x10_cand3rest.py`](verify_506_x10_cand3rest.py) (standard
library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no
floating point in any decision; seeded searches are labelled evidence
only).

Labels: **proved here** (argument in this note), **imported audited**
(proved in a named independently audited note, at that scope), **verified
finite** (exact bounded computation; evidence for the listed instances
only), **context** (named, not used in a proof), **open**, **heuristic**
(labelled, not proved).

## 0. Result

Throughout `eps = 1/20`, `x0 = 19/20`, `y0 = 1/60`,
`d0 = x0 - y0 = 14/15`, `L >= 2`, `u >= 3` an integer, `B0 = 2000`,
`L1 = 5000`, and `C_506`, `H_10`, `N*`, Definition P and Definition V are as
in [composition3-promise-506.md](composition3-promise-506.md) Sections
1, 1.2, 3.2 (imported audited). `[S]` is the rotation class of the circular
word `S`; `C_S` is its set of `C` positions. The slice is `B = L`, so
`h = L` and `H_10(L)` is the set of primitive words of length `L`.

Call a word **`A`-else** if every letter other than `C` is `A`, and write
`C_506^AC = C_506 ∩ {A,C}^L` (repair R1). The three-`C` promise classes
`H_A`, `H_S` and `R` below are subsets of `C_506^AC`; the excluded part is
`N = {S in C_506 : |S| = L, exactly three C's, S not in {A,C}^L}`.

**The peak set.** For a three-`C` word `S` of length `L` let

```
D(S) = {g, L-g : g a cyclic gap of S}        (six directed distances, a multiset)
Pk(S) = D(S) ∩ [1, B0]                       (as a set)
A(S)  = Pk(S) ∪ {L - y : y in Pk(S)}.
```

**Lemma A (proved here).** `Pk(S) = {g : g a gap, g <= B0} u
{L-g : g a gap, L-g <= B0}`; at most one gap is `>= L - B0` when `L > 4000`; and
if at least two gaps lie in `(B0, L-B0)` then `|Pk(S)| <= 1`. Hence if
`|Pk(S)| >= 2`, every gap triple consistent with `Pk(S)` has at most one
gap in `(B0, L-B0)`, so two of its gaps lie in `A(S)` and the exhaustive
`A x A` list has at most `288` rotation classes. Section 2 proves this.

**The branch (repaired).** `out_c3` (Section 5) is deterministic,
length-blind and `O(nL)` worst-case word-RAM. It has two modes, selected
by `L` alone:

- **mode `S` (`L <= L1`): full-lag histogram plus spectrum check.** Exact
  directed-distance multiplicities are recovered from the `L-1` lag tests
  (signal `d0^2` against deviation `2/5`), the gap multiset is enumerated
  exactly, and a tournament of triple statistics decides the cyclic order.
  Repair R3 adds one exact cyclic spectrum front end (I-FE) and requires
  `check_c3` to compare the emitted word's spectrum with `Dhat`.
- **mode `P` (`L > L1`): bounded-lag peaks.** The `2000` lag tests of
  [x10-cand3-506.md](x10-cand3-506.md) Section 3 give `Pk`; repair R2
  abstains (and `check_c3` rejects) unless `|Pk| >= 2`; then the candidate
  list of Lemma A is formed and the same tournament decides.

The tournament (Section 4) compares `Fbar_g - Fbar_h` with the threshold
`2/5` for every candidate pair, where `F_g` is the anchored triple count of
[x10-asym-decoder-506.md](x10-asym-decoder-506.md) (imported audited). It
replaces the two-order `Z` test of x10-cand3, which is identically zero for
equal gaps (`g = g'`) and therefore cannot certify case (i).

**- Theorem 6.1 (repaired; `(P-complete)` on `H_A`; proved here).** Let
`H_A = {S in C_506^AC : |S| = L > L1, S has exactly three C's, |Pk(S)| >= 2}`.
For every `S in H_A`, every `B >= |S|`, every `u >= 3` and every
`n >= N_A(L,u) := ceil(2*10^5 L(u + ln_hi L)) + 1`, `out_c3` returns a
`check_c3`-accepted certificate for a rotation of `S` with probability at
least `1 - 2^-u`; and `N_A(L,u) <= 4*10^13 N*(B,L,2^-u)` uniformly in
`B >= L`.

**- Theorem 6.2 (repaired; `(P-complete)` on `H_S`; proved here).** Let
`H_S = {S in C_506^AC : |S| = L <= L1, S has exactly three C's}`. The same
conclusion holds on `H_S` with the same `N_A`.

**- Theorem 6.3 (slice `(P-sound)`; proved here, proof repaired by R2 and
R3).** On the slice `B = L`, with `C_0 = 4*10^13`: for every `L >= 2`,
every `u >= 3` and every `n >= C_0 N*(L,L,2^-u)`, every `S in C_506` with
`|S| = L` satisfies
`Pr[ out_c3 returns a verified (g,C) with g not a rotation of S ] <= 2^-u`.
The statement is unchanged from the audited version; the proof now uses
the mode-`P` gate and the spectrum forcing.

**- Corollary 6.4 (exactly what is closed; repaired).** `out_c3` is
`(P-complete)` on `H_S u H_A` and slice `(P-sound)` at `B = L` with
`c_q = C_0 = 4*10^13`. `H_A` contains every `A`-else three-`C` word with
`L > 5000` and `|Pk| >= 2`, in particular every `A`-else word with two
distinct gaps `<= 2000`, every `A`-else word with a gap `<= 2000` and a gap
`>= L - 2000`, and `H_S u H_A` contains the whole audited subfamily
`H_bnd` of x10-cand3 (`H_S` at `L = 5000`, `H_A` for `L > 5000`;
`a < b <= 1000` gives the three distinct peaks `a, b, a+b`). Against the
four open three-`C` cases of the packet, **inside the `A`-else class**:

1. **(i) equal bounded gaps `a = b <= 1000`: closed for every `L`**
   (`a` and `2a <= 2000` are two distinct peaks), exact remainder empty.
2. **(ii) a gap `<= 8`: closed for `L <= 5000`; for `L > 5000` closed
   unless both other gaps lie in `(2000, L-2000)`.** Exact remainder
   `R_ii = {S in R : some gap <= 8}`.
3. **(iii) two or more gaps `> 1000`: closed for `L <= 5000`; for
   `L > 5000` closed unless `|Pk| <= 1`.** Exact remainder `R_iii = R`.
4. **(iv) `L <= 5000`: closed for every `A`-else three-`C` word**, exact
   remainder empty.

The exact remainder (R1-restricted) is

```
R = { S in C_506^AC : |S| = L > L1, S has exactly three C's, |Pk(S)| <= 1 },
```

and the exact **open completeness set (among three-`C` truths)** is
`R u N`, where

```
N = { S in C_506 : |S| = L, S has exactly three C's, S not in {A,C}^L }.
```

`N` is exactly what R1 excludes from the completeness promise; `R` is the
old remainder, and on the peak event R2 rejects every `R`-truth, which
removes `R` from the completeness promise. This covers the
multiplicity-collapse words `(x,x,L-2x)` with `1000 < x <= 2000`. R2 does
not deterministically abstain off the peak event: a noisy `Pk` can have at
least two elements and the gate can pass; Theorem 6.3 covers those runs.
Every `S in R` has at least one gap in `(B0, L-B0)`
(Lemma 2.6), and `R` contains every word with at least two such middle
gaps; it is infinite (Remark 7.2). It contains the packet's
one-bounded-gap/two-large-gap core and the multiplicity-collapse words
`(x,x,L-2x)` with `1000 < x <= 2000` and `L > 2x+2000`. Slice soundness
(Theorem 6.3) is **not** restricted: it covers every `S in C_506` at
`B = L`, including `N`.

**Not claimed:** Goal A, completeness on `N`, and any `O(nL)` resolution of
`R`. In mode `P` with `|Pk| <= 1` the bounded-lag peak set is shared by
`Omega(L)` (or `Omega(L^2)`) distinct gap triples (Section 8), and no
`O(nL)` procedure resolving them is proved here. No general lower bound is
claimed.

## 1. Scope, sources and imports

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20`
symmetric substitution; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).

This note builds on the audited notes on `origin/optimal-noisy`. The only
statements used as premises are the imports below; every other displayed
statement is proved in this note.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-P) | Definition P (`(P-complete)`, `(P-sound)`), Definition V, `C_506`, `H_10`, `N*` | [composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2, 3.2 + [audit](composition3-audit-506.md) | imported audited |
| (I-X5) | `N*` nondecreasing in `B`; `N*(L,L,2^-u) >= 10^-8 L(u+ln L)` | composition3 `X5`(1)(3) | imported audited |
| (I-FE) | exact cyclic `9`-mer spectrum front end: deterministic, `O(nL)`, exact w.p. `>= 1-2^-v` at `n >= 14000 L(v+ln L)` | [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) Theorem A1 + [audit](linear-time-full-read-decoder-audit-506.md), as imported in [x10-asym-decoder-506.md](x10-asym-decoder-506.md) Section 1 | imported audited |
| (I-ZM) | mean formula `E[F_g] = L y0^3 + 9 y0^2 d0 + y0 d0^2 P(g) + d0^3 N_3(g)` for `g` with distinct offsets; anchoring for distinct gaps; `P(g) = N_pair(u)+N_pair(v)+N_pair(v-u)` | [x10-asym-decoder-506.md](x10-asym-decoder-506.md) Lemmas 4.1, 4.2 (audited, repaired F-1..F-11) | imported audited |
| (I-VAR) | variance bound: for `S` of length `L` with at most three `C`'s and `g` with distinct positive offsets, `Var(F_g) <= 3(x0^6-y0^6)L <= 500 L` | [x10-asym-decoder-506.md](x10-asym-decoder-506.md) Lemma 5.1 (audited; repaired F-2) | imported audited |
| (I-LAG) | lag mean/variance/concentration: `E[P_d] = L y0^2 + 2|C_S| y0 d0 + d0^2 N_pair(d)`, `Var(P_d) <= 3(x0^4-y0^4)L <= 3L` for `|C_S| <= 3`, `Pr[|Pbar_d - E P_d| >= 2/5] <= 2 exp(-(6/235)(n/L))` | [x10-cand3-506.md](x10-cand3-506.md) Lemmas 3.1, 3.2 (audited note) | imported audited |

(I-FE) is used in both modes (R3) at `n >= 14000 L(v+ln L)`; the statement extends to every
larger `n` by monotonicity of the Bernstein bound in `n` (as recorded in
x10-asym-decoder Section 1). The Bernstein consequence of the audited
Lemma 5.2 (exponent `1/44500`) is stated there for `L >= 402`; Lemma 4.4
below re-derives it from (I-VAR) for every `L >= 2` with the same exponent.
The fixed-precision certified `ln` upper bound `ln_hi` of the size gate is
the construction of [x10-cand3-506.md](x10-cand3-506.md) Section 4.1 step 1
and its Lemma 4.1 (audited): `k = 2 bit_length(L) + 40`, `k+10` `atanh`
terms, `0 <= ln_hi L - ln L <= 2^-k`, uniform in `L`. Nothing unaudited is
used as a premise of a proof.

This version is the audit- and re-audit-repaired note. The independent
audit at commit `3ec10040` (`docs/research/x10-cand3rest-audit-506.md`,
verifier `verify_506_x10_cand3rest_audit.py`, branch
`origin/research/506-s50-cand3restaudit-20261213`) is the source of repairs
R1-R5, and the independent re-audit at commit `bc2dacad`
(`docs/research/x10-cand3rest-reaudit-506.md`, verifier
`verify_506_x10_cand3rest_reaudit.py`, branch
`origin/research/506-s50-cand3restreaudit-20261213`) is the source of
repairs P1-P8; both are audit records, not imported mathematical premises.
The only premises used in the proofs are the table above.

## 2. The peak set and its case analysis

### 2.1 Notation

`S` is a length-`L` word over `{A,C,G,T}` with `C`-set `C_S`. For
`d in Z_L`,

```
N_pair(d) = #{c in C_S : c + d in C_S}      (directed pairs; N_pair(-d) = N_pair(d)),
D(S)      = { d : N_pair(d) >= 1 } = {g, L-g : g a cyclic gap} as a set,
                                     sum_d N_pair(d) = |C_S|(|C_S|-1).
```

For three `C`'s with cyclic gaps `p, q, r` (`p+q+r = L`),
`D(S) = {p,q,r,L-p,L-q,L-r}` and `Pk = D(S) ∩ [1,B0]`,
`A = Pk ∪ {L-y : y in Pk}`.

For a three-`C` word `g` with `C`-set `O = {o1,o2,o3}` write
`F_g(y) = #{x in Z_L : y_{x+o1} = y_{x+o2} = y_{x+o3} = C}` for a read `y`
(`F` depends only on the rotation class of `O`), `Fbar_g` its average over
the reads and, for a truth `S`,

```
P(g)   = N_pair(o2-o1) + N_pair(o3-o1) + N_pair(o3-o2)   (pairwise differences,
                                                        with multiplicity)
N_3(g) = #{x in Z_L : x + O subseteq C_S}.
```

### 2.2 The peak set of a gap triple

**Lemma 2.1 (distance structure; proved here).** *Let `S` have exactly
three `C`'s with cyclic gaps `p, q, r > 0`, `p+q+r = L`. Then*

```
Pk = {g in {p,q,r} : g <= B0} u {L-g : g in {p,q,r}, L-g <= B0},
```

*the two displayed sets are disjoint for `L > 2B0`, and if `L > 4000`
at most one of `p, q, r` is `>= L - B0`.*

*Proof.* `D(S) = {p,q,r,L-p,L-q,L-r}`. An element is in `[1,B0]` iff it is a
gap `<= B0` or a complement `L-g` with `L-g <= B0` (i.e. `g >= L-B0`). For
`L > 2B0` the two displayed sets are disjoint: if `g <= B0` and `L-g' <= B0`
with `g = L-g'` for two *different* gaps `g, g'` of the triple, then
`g+g' = L` leaves the third gap `L-g-g' = 0`, impossible; for the same gap,
`g = L-g` gives `g = L/2 > B0` when `L > 2B0`, so such a `g` lies in
neither set. (The restriction is needed: at `L = 2000` the gaps
`(1000,500,500)` give the sets `{500,1000}` and `{1000,1500}`, which
intersect in `1000`; verifier [S].) If two gaps `g, g' >= L-B0` then
`L = g+g'+r >= 2(L-B0)+1`, i.e. `L <= 2B0 - 1 = 3999`. `[]`

### 2.3 Exhaustiveness of the `A x A` enumeration

**Lemma 2.2 (middle-gap counting; proved here).** *Let `L > 4000` and let
`(p,q,r)` be a gap triple. If at least two of `p,q,r` lie in
`(B0, L-B0)`, then `|Pk| <= 1`. Hence if `|Pk| >= 2`, every consistent
triple has at most one middle gap, so at least two of its gaps lie in `A`.*

*Proof.* Let `s` be the number of gaps `<= B0`, `h` the number of gaps
`>= L-B0` and `m = 3-s-h` the middle ones. By Lemma 2.1,
`Pk = {small gaps} u {L-huge gaps}`, so `|Pk| <= s+h = 3-m`. If `m >= 2`
then `|Pk| <= 1`. `[]`

**Lemma 2.3 (candidate list; proved here).** *Let `L > 4000`. If
`|Pk| >= 2`, every gap triple `(p,q,r)` with `p+q+r = L` and
`Pk({p,q,r}) = Pk` occurs in the list*

```
E(Pk) = { sorted(g1, g2, L-g1-g2) : g1, g2 in A, L-g1-g2 >= 1,
         Pk({g1, g2, L-g1-g2}) = Pk }.
```

*If `|Pk| <= 6` then `|A| <= 12`, the list `E(Pk)` has at most `144`
multisets, and at most `288` rotation classes.*

*Proof.* By Lemma 2.2 at least two gaps of the triple lie in `A`; the
ordered enumeration covers every choice of two of them. The bound is
`|A| <= 2|Pk| <= 12`, `12^2 = 144` ordered pairs, and each multiset of three
positive integers has at most two rotation classes as a circular word (six
orderings modulo the three rotations: two classes if all gaps are distinct,
one otherwise). `[]`

**Remark 2.4.** The list `E(Pk)` may contain triples that are not the
truth's; the tournament of Section 4 removes them statistically. The
converse inclusion `E(Pk) subseteq {triples with peak set Pk}` is by
definition.

**Lemma 2.5 (remainder contains all two-middle-gap words; proved here).**
*Let `L > L1` and let `S` be a three-`C` word with at least two middle gaps.
Then `|Pk| <= 1`.*

*Proof.* Lemma 2.2. `[]`

**Lemma 2.6 (what `|Pk| <= 1` forces; proved here, under R1).** *Let
`L > L1` and let `S` be a primitive `A`-else three-`C` word with gaps
`p,q,r`. If `|Pk| <= 1` then at least one gap is middle. If `|Pk| <= 1` and
exactly one gap is middle then the other two gaps are equal and small:
`p = q = x <= B0` with `2x > B0` (so the middle gap is `L-2x`). In
particular `|Pk| = 1` is compatible with a single middle gap
(multiplicity collapse, e.g. gaps `(1813, 6374, 1813)` at `L = 10000` give
`Pk = {1813}`; verifier [S]).*

*Proof.* Suppose no gap is middle. Then every gap is small or huge, and at
most one is huge (Lemma 2.1). If all three are small then `Pk` contains
`{p,q,r}` (their complements exceed `B0`), so `|Pk| <= 1` forces
`p = q = r = L/3`, and `S` is fixed by the rotation `L/3` (the `C`-set is
invariant and every other letter is `A`), contradicting primitivity. If
two are small `x, x'` and one is huge `y`, then
`L-y in Pk`; `|Pk| <= 1` forces `x = x' = L-y`, whence `2x + y = L` gives
`y = L`, impossible. So some gap is middle.

Now let exactly one gap `t` be middle. If one of the other gaps is small `x`
and the other huge `y`, then `x, L-y in Pk`, so `|Pk| <= 1` forces `x = L-y`
and `t = 0`, impossible. So both are small, `x, x'`; `Pk` contains
`{x, x'}` and `|Pk| <= 1` forces `x = x'`. Finally `t = L-2x` is middle
exactly when `2x > B0` and `L > 2x + B0`. `[]`

**Remark 2.7.** Lemma 2.6 does *not* say `|Pk| <= 1` iff there are two
middle gaps; the multiplicity-collapse example shows the "if" direction
fails. The remainder used in the theorems is the exact set
`R = {S in C_506^AC : L > L1, |Pk| <= 1}`; it contains every
two-middle-gap word by Lemma 2.5.

**Remark 2.8 (the `A`-else hypothesis is load-bearing; audit F3).** Without
R1, Lemma 2.6 is false: at `L = 6000` the word with `C`-set
`{0, 2000, 4000}` and one `G` at position `1` is primitive (the letter
breaks the `L/3` symmetry), has gaps `(2000,2000,2000)`, `|Pk| = {2000}`
and no middle gap (verifier [X]). The audit records this instance. Under
R1 the proof above is the audited one, with the `A`-else invariance step
made explicit.

## 3. The full-lag histogram (mode `S`)

For `1 <= d <= L-1` and a read `y` let `P_d(y) = #{x in Z_L : y_x = y_{x+d} = C}`
(the `P_d` of (I-LAG); note `P_d = P_{L-d}` identically). Let
`T_d = sum over reads of P_d(y)`, `Pbar_d = T_d/n`.

**Lemma 3.1 (exact multiplicity recovery; proved here).** *Let `L >= 2`,
`|C_S| = 3`, `u >= 3`, and `n >= 2*10^5 L(u+ln L)`. With
`bg_d = L y0^2 + 6 y0 d0 = (L+336)/3600` and
`Nhat(d) = round((Pbar_d - bg_d)/d0^2)` (nearest integer, exact rational
comparison), with probability at least
`1 - 2(L-1) exp(-(6/235)(n/L))` we have `Nhat(d) = N_pair(d)` for every
`d = 1..L-1`, and all `Nhat(d)` lie in `{0,1,2,3}`.*

*Proof.* By (I-LAG), `E[P_d] = bg_d + d0^2 N_pair(d)`, so
`(Pbar_d - bg_d)/d0^2 = N_pair(d) + (Pbar_d - E P_d)/d0^2`. On the event
`|Pbar_d - E P_d| < 2/5` we have
`|(Pbar_d - E P_d)/d0^2| < (2/5)(225/196) = 90/196 < 1/2`, so
nearest-integer rounding returns `N_pair(d)`, which lies in `{0,1,2,3}` for
three `C`'s. A union bound over the `L-1` lags gives the display. `[]`

Scope remark (R4): (I-LAG) is stated in the source at `L >= 5000`, while
mode `S` uses it for every `L <= L1`. The same Bernstein bound re-derives
verbatim for every `L >= 2` from `Var(P_d) <= 3L`, `0 <= P_d <= L` and
`0 <= E P_d <= L`; Lemma 3.1 therefore holds at its displayed scope
`L >= 2`.

**Lemma 3.2 (rounding for an arbitrary truth; proved here).** *Let
`2 <= L <= L1`, `n >= 1`, `S` any word of length `L` with `k = |C_S|` `C`'s,
`bg_d = L y0^2 + 6 y0 d0`, `Nhat(d) = round((Pbar_d - bg_d)/d0^2)`. On an
event of probability at least
`1 - 2(L-1) exp(-(3/187505)(n/L))`: if `k = 3` then `Nhat(d) = N_pair(d)`
for every `d`; if `k != 3` then either some `Nhat(d)` lies outside
`{0,1,2,3}` or `sum_d Nhat(d) != 6`.*

*Proof.* For any `k <= L`, `E[P_d] = L y0^2 + 2k y0 d0 + d0^2 N_pair(d)` and
`Var(P_d) <= L^2` (trivially `0 <= P_d <= L`; the displayed general-`k`
second-moment bound of (I-LAG) Lemma 3.1 is not needed). Since
`0 <= P_d <= L`, Bernstein with
`delta = 2/5` and `M = L` has exponent at least
`(n/L) (4/25)/(2(L+2/15)) >= (n/L) (4/25)/(2(L1+2/15)) = (3/187505)(n/L)`
for `L <= L1` (verifier [A]). On
`|Pbar_d - E P_d| < 2/5` we have
`(Pbar_d - bg_d)/d0^2 = N_pair(d) + (2k-6)/56 + e_d` with
`|e_d| < 90/196` (exact: `2k y0 d0 - 6 y0 d0 = (2k-6)/56 d0^2`). For `k = 3`
this is `N_pair(d) + e_d` and nearest-integer rounding gives `N_pair(d)`.
For `k >= 4`, `(2k-6)/56 >= 1/28` and `1/28 - 90/196 = -83/196 > -1/2`, so
`Nhat(d) >= N_pair(d)` and `sum Nhat >= k(k-1) >= 12`. For `k <= 2`,
`(2k-6)/56 <= -1/28` and `-1/28 + 90/196 = 83/196 < 1/2`, so
`Nhat(d) <= N_pair(d)` and `sum Nhat <= k(k-1) <= 2`. `[]`

**Lemma 3.3 (gap multiset from exact multiplicities; proved here).** *Let
`M = {N_pair(d) copies of d : d = 1..L-1}` be the exact directed-distance
multiset of a three-`C` word `S`. Then `M = {p,q,r,L-p,L-q,L-r}` for the gap
multiset `{p,q,r}` of `S`, and the list*

```
E_S(M) = { sorted(g1, g2, L-g1-g2) : g1, g2 in supp(M), L-g1-g2 >= 1,
           {g1,g2,L-g1-g2,L-g1,L-g2,g1+g2} = M as multisets }
```

*contains `{p,q,r}`, has at most `36` multisets, and at most `72` rotation
classes.*

*Proof.* Every gap `g` satisfies `N_pair(g) >= 1` (the pair starting at the
first `C` of the gap), so `p, q, r in supp(M)` and the ordered enumeration
covers them; the multiset condition holds because `M` is exactly the
displayed six-term multiset. `|supp(M)| <= 6`, so at most `36` ordered
pairs, and each multiset gives at most two rotation classes. `[]`

**Remark 3.4 (the histogram alone cannot separate the mirror order).** For
a distinct-gap multiset both cyclic orders have the same `M`; the verifier's
histogram check passes for both, so the tournament is necessary. The mean
difference of the two orders is `d0^3 (N_3(g) - N_3(g'))` (Lemma 4.1 with
`P` symmetric, `P(g) = P(g')`).

## 4. The triple statistic and the tournament

### 4.1 The mean formula for arbitrary (possibly equal) gaps

**Lemma 4.1 (mean formula; proved here; the distinct-gap case is (I-ZM)).**
*Let `S` be any truth of length `L` with `|C_S| = 3` and `g` a word whose
`C`-set `O` has three distinct offsets (no condition on the gaps being
distinct). Then*

```
E[F_g] = L y0^3 + 9 y0^2 d0 + y0 d0^2 P(g) + d0^3 N_3(g).
```

*Proof.* Identical to the audited proof of (I-ZM) Lemma 4.1: for one read,
`E[F_g] = sum_x Pr(C at x+o1, x+o2, x+o3)` and, by a uniform start,
`Pr = (1/L) sum_r prod_{i=1..3} K(S_{r+o_i}, C)`. Expanding
`K(a,C) = y0 + d0 1_{a=C}` gives `L y0^3` (empty term),
`3 y0^2 d0 |C_S|` (one-factor terms; `sum_r 1_{S_{r+o_i}=C} = |C_S|`),
`y0 d0^2 P(g)` (two-factor terms; the pair at offsets `o_i, o_j` sums to
`N_pair(o_j-o_i)` over `r`), and `d0^3 N_3(g)` (three-factor term). Summing
over the `L` values of `x` and dividing by `L` gives the formula with
`|C_S| = 3`. `[]`

**Corollary 4.2 (bounded pair-sum; proved here, under R1).** *If
`S in C_506^AC` is a three-`C` word and `g` any three-`C` word, then
`P(g) <= 6`; hence `|P(g) - P(h)| <= 6` for any two three-`C` words
`g, h`.*

*Proof.* `P(g)` is the sum, with multiplicity, of `N_pair` over the three
pairwise differences of `O`. If the three differences are distinct, each
`N_pair <= 2` (a value `N_pair(t) = 3` for `t != 0` means `C_S + t = C_S`;
as `S` is primitive and `A`-else, an invariant `C`-set is an invariant
word, so this is a nontrivial period), so `P <= 6`. If two are equal,
`O = {0, t, 2t}` and `P = 2 N_pair(t) + N_pair(2t) <= 2*2 + 2 = 6` (`2t != 0`
because `O` has three elements; `N_pair(2t) = 3` would again be a period).
`[]`

### 4.2 Anchoring for arbitrary gaps

**Lemma 4.3 (anchoring; proved here, under R1; distinct-gap case is (I-ZM)
Lemma 4.2).** *Let `S in C_506^AC` (primitive, `A`-else) have length `L`
and exactly three `C`'s, and let `g` be any three-`C` word. Then
`N_3(g) <= 1`, and
`N_3(g) = 1` iff `g` is a rotation of `S`. In particular, if `g` is not a
rotation of `S` then `N_3(g) = 0`.*

*Proof.* If `N_3(g) >= 1` then `C_S = x + O` for some `x` (both sets have
three elements and one is contained in the other), so `S` is the rotation of
`g` with gaps the cyclic gaps of `O`. If two anchors `x != x'` exist, the
translation `tau = x'-x != 0` satisfies `tau + O = O` and `tau + C_S = C_S`;
its orbits on the three-element set `C_S` all have size `ord(tau)` (a
translation has no fixed point), so `ord(tau) | 3`; as `tau != 0`,
`ord(tau) = 3`, and `O` is a coset of the order-`3` subgroup, i.e.
`O = {y, y+L/3, y+2L/3}` up to translation. Then `S` is invariant under
the nontrivial rotation `tau` (its `C`-set is, and every other letter is
`A`), contradicting `S in C_506` (primitive). Hence the anchor is unique,
`N_3(g) <= 1`, and it exists iff `g` is a rotation of `S`. `[]`

Without the `A`-else restriction both Corollary 4.2 and Lemma 4.3 fail: at
`L = 3000` the word with `C`-set `{0,1000,2000}` and one `G` at position
`1` is primitive, but the equilateral candidate `g` has `P(g) = 9 > 6` and
`N_3(g) = 3` although `g` is not a rotation of `S` (audit F3, verifier
[X]).

### 4.3 The tournament

For a finite list `G` of pairwise distinct rotation classes of three-`C`
words (`|G| = m`) define the winner set

```
W(G) = { g in G : Fbar_g - Fbar_h >= 2/5 for every h in G, h != g }.
```

`|W(G)| <= 1` always (two winners would give `Fbar_g - Fbar_h >= 2/5` both
ways).

**Lemma 4.4 (tournament concentration for every `L >= 2`; proved here).**
*Let `L >= 2`, `n >= 1`, `S` a word of length `L` with at most three `C`'s,
and `g, h` three-`C` words with distinct positive offsets. Then*

```
Pr[ |(Fbar_g - Fbar_h) - E(Fbar_g - Fbar_h)| >= 3/10 ] <= 2 exp(-n/(44500 L)).
```

*Proof.* The per-read variable `phi = F_g - F_h` has
`Var(phi) <= 2Var(F_g) + 2Var(F_h) <= 2000 L` by (I-VAR) (at most three
`C`'s), and `|phi - E phi| <= 2L + 3 <= 4L` for `L >= 2`
(`|F_g|, |F_h| <= f <= L`, `|E phi| <= y0 d0^2 * 9 + d0^3 * 3 <= 3`).
Bernstein for iid bounded variables with `delta = 3/10` gives

```
Pr <= 2 exp(-n delta^2 / (2(2000L + 4L delta/3)))
    = 2 exp(-(9/100) n / (4000.8 L))
    <= 2 exp(-n/(44500 L)),
```

since `(9/100) * 44500 = 4005 >= 4000.8`. `[]`

**Lemma 4.5 (tournament error; proved here; soundness hypothesis repaired
by R4).** *Let `L >= 2`, `G` a list of rotation classes of three-`C` words,
`m = |G|`, and `S in C_506^AC` a three-`C` word of length `L`.*

1. *(soundness) Assume `[S] in G`. If `g in W(G)` is not a rotation of `S`, then, on the event of Lemma 4.4 for the `m` pairs `(g,h)`, no such `g` exists; the failure probability of the event "some `g in W(G)` is not a rotation of `S`" is at most `m * 2 exp(-n/(44500 L))`.*
2. *(completeness) If `g* in G` is a rotation of `S`, then `Pr[g* not in W(G)] <= (m-1) * 2 exp(-n/(44500 L))`.*

*The hypothesis `[S] in G` in item 1 is necessary: for `m = 1` the winner
condition is vacuous, and the F1 instance below has a singleton `G` not
containing `[S]` (verifier [X/F1]).*

*Proof.* By Lemmas 4.1, 4.3 and Corollary 4.2, for any `g, h`,

```
E[Fbar_g - Fbar_h] = d0^3 (N_3(g) - N_3(h)) + y0 d0^2 (P(g) - P(h))
                  <= d0^3 (N_3(g) - N_3(h)) + 6 y0 d0^2.
```

If `g` is not a rotation then `N_3(g) = 0`, so `E <= 6 y0 d0^2 = 98/1125`
for every `h`; taking `h = [S]` (which is in `G` by hypothesis), `g in W`
forces `Fbar_g - Fbar_[S] >= 2/5`, a deviation
`>= 2/5 - 98/1125 = 352/1125 > 3/10`. Union over the `m` possible `g`. If
`g* = [S]` then `N_3(g*) = 1` and `N_3(h) = 0` for `h != g*`, so
`E[Fbar_g* - Fbar_h] >= d0^3 - 6 y0 d0^2 = 2744/3375 - 98/1125 = 98/135`;
`g* not in W` forces a deviation `>= 98/135 - 2/5 = 44/135 > 3/10`. Union
over `m-1` pairs. `[]`

**Corollary 4.6 (constants; proved here).** `6 y0 d0^2 = 98/1125`,
`2/5 - 6 y0 d0^2 = 352/1125 > 3/10`, and
`d0^3 - 6 y0 d0^2 - 2/5 - 3/10 = 44/135 - 3/10 = 7/270 > 0`, so the two
margins of Lemma 4.5 are strict. Verifier [A].

## 5. The branch `out_c3` and the verifier `check_c3`

### 5.1 Branch `out_c3`

Input `n, L, reads`, integer `u >= 3`; it knows neither `h` nor `B`.

1. **Size gate.** If `n < N_A(L,u) := ceil(2*10^5 L (u + ln_hi L)) + 1`:
   abstain (`ln_hi` as in Section 1).
2. **Mode `S` (`L <= L1`).**
   a. Compute `T_d` for `d = 1..L-1` (one scan of all reads over all pairs of `C` positions; `O(nL^2) = O(nL)` with the absolute constant `L1^2`).
   b. Round `Nhat(d) = round((3600 T_d - n(L+336))/(3136 n))` (exact integer comparison); abstain if some `Nhat(d)` is outside `{0,1,2,3}` or if `Nhat(d) != Nhat(L-d)` for some `d`.
   c. Form `E_S(Mhat)` (Lemma 3.3), capping the candidate count at `73` during formation (R5); if it is empty or the rotation-class list `G` has more than `72` elements, abstain.
   d. Run (I-FE) at exponent `u+2` (R3); if it fails, abstain. Let `Dhat` be the rounded `9`-mer count vector.
   e. Compute `Fbar_g` for every candidate; emit the unique element of `W(G)` with payload `(Mhat, Dhat)` if `|W(G)| = 1`, else abstain.
3. **Mode `P` (`L > L1`).**
   a. Run (I-FE) at exponent `u+2`; if it fails, abstain. Let `Dhat` be the rounded `9`-mer count vector (deterministic once the reads are fixed; R5).
   b. Compute `T_d` for `d = 1..B0` and `Pk = {d : 3600 T_d >= n(L+1776)}` (the exact integer form of `Pbar_d >= (L+1776)/3600 = bg_d + 2/5`).
   c. **R2 gate.** If `|Pk| < 2` or `|Pk| > 6`: abstain. Form `E(Pk)` (Lemma 2.3) and its rotation-class list `G`; if `G` has more than `288` elements, abstain (cannot happen by Lemma 2.3).
   d. Compute `Fbar_g` for every candidate; emit the unique element of `W(G)` with payload `Dhat` if `|W(G)| = 1`, else abstain.

Every comparison is an exact integer comparison (`3600 T_d >= n(L+1776)`,
`5 (sum over reads of F_g - F_h) >= 2 n`, `2 (3600 T_d - n(L+336))` against `3136 n (2k+1)`).

### 5.2 Verifier `check_c3`

`check_c3(g, payload, reads, L; u)`:

1. **Caps first.** Reject unless `L >= 2` and `|g| = L`; reject unless `g`
   has exactly three `C`'s and all other letters `A`; reject if the payload
   has more than `L` entries (an `O(1)` length test before any scan).
   Reject at `n = 0` before any division (R5).
2. **Mode `S` (`L <= L1`).** Recompute `Nhat` as in 5.1.2 and apply the same
   caps; reject unless the payload is `(Mhat, Dhat)` with `Mhat` the sparse
   list of pairs `(d, Nhat(d))` with `Nhat(d) > 0` (counts in word-size
   integers; R5), unless `M(g) = Mhat` as multisets, unless `g in W(G)` for
   the list `G` built from `Mhat` exactly as in 5.1.2c, and unless
   `D(g) = Dhat` (R3).
3. **Mode `P` (`L > L1`).** Recompute `Dhat` by the same (I-FE) run; reject
   unless `expand(payload) = Dhat`. Compute `Pk` as in 5.1.3b; reject if
   `|Pk| < 2` (R2) or `|Pk| > 6`. Rebuild `G` from `E(Pk)` with the same
   cap; reject unless `g in G`, `D(g) = Dhat` (cyclic `9`-mer spectrum of
   `g`), and `g in W(G)`.

Acceptance certifies only these items; soundness is Theorem 6.3. For
`L < 9` the front end has width `L`, so `D(g) = Dhat = D(S)` already forces
`g` to be a rotation of `S` (the spectrum is the multiset of rotations);
for `L >= 9` it forces the truth to be `A`-else (Section 6.3).

### 5.3 Work

**Lemma 5.1 (work; proved here).** *`out_c3` and `check_c3` run in
worst-case `O(nL)` word-RAM for `n >= 1`, and `O(L)` at `n = 0`
(`O(nL + L)` on every input).*

*Proof.* Mode `S`: step a is at most `L^2` pair visits per read, and `L^2`
is at most the absolute constant `L1^2`; b is `O(L)`; c is a constant number
of `O(1)` set operations plus at most `72` canonicalisations at `O(L)`
each, `O(L)`; d is one (I-FE) run, `O(nL)`; e is at most `72` scans of the
reads at `O(L)` each, `O(nL)`. Mode `P`: a is `O(nL)` by (I-FE); b is
`B0 = 2000` scans, `O(nL)`;
c is `O(1)` set operations plus at most `288` canonicalisations, `O(L)`;
d is at most `288` scans, `O(nL)`. The gate is `O(log^3 L)` bit operations
for `ln_hi` (imported construction) and `O(1)` otherwise. All arithmetic is
on `O(log(nL))`-bit integers. At `n = 0` the reads contribute nothing and
the work is the `O(L)` geometry of the payload and candidates. `[]`

## 6. Theorem proofs

**Theorem 6.1 (mode `P` completeness; repaired scope).** *For `S in H_A`,
`B >= |S|`, `u >= 3`, `n >= N_A(L,u)`, `out_c3` returns a
`check_c3`-accepted certificate for a rotation of `S` with probability
`>= 1 - 2^-u`, and `N_A(L,u) <= 4*10^13 N*(B,L,2^-u)`.*

*Proof.* `S in H_A` is `A`-else and `|Pk(S)| >= 2`, so the R2 gate does
not fire. `n >= N_A >= 2*10^5 L(u+ln L)`. Front end:
`2*10^5(u+lnL) >= 14000(u+2+lnL)` (verifier [B]: linear in `u`, positive
value at `u = 3` with `lnL >= ln L1`, positive slope), so (I-FE) at
exponent `u+2` gives `Dhat = D(S)` with probability `>= 1 - 2^{-(u+2)}`.
Peak event (I-LAG): the computed `Pk` equals `D(S) ∩ [1,B0] = Pk(S)` with
probability `>= 1 - 2000*2exp(-(6/235)(n/L))` (union over `B0` lags), which
is `<= 2^{-(u+2)}` at `n >= 2*10^5 L(u+ln L)` (verifier [B]). On both
events the true rotation class is in `E(Pk)` (Lemma 2.3; `S` is `A`-else
three-`C`) and hence in `G`. Tournament: Lemma 4.5.2 with `m <= 288`
gives `g* in W(G)` except with probability
`<= 287*2exp(-n/(44500L)) <= 2^{-(u+2)}` (verifier [B]). Since `W` is then
nonempty and `|W| <= 1`, `out_c3` emits `g*`, and `check_c3` recomputes
the same deterministic objects and accepts (`D(g*) = D(S) = Dhat`). Total
failure `<= 3*2^{-(u+2)} <= 2^-u`. Scale:
`N_A <= 2*10^5 L(u+lnL) + 3 <= 4*10^5 L(u+lnL) <= 4*10^13 N*` by (I-X5)
and (I-P). `[]`

**Theorem 6.2 (mode `S` completeness; repaired scope).** *For
`S in H_S` with `L <= L1`: the same conclusion with the same `N_A`.*

*Proof.* Front end (R3): (I-FE) at exponent `u+2` fails with probability
`<= 2^{-(u+2)}`. Histogram event: Lemma 3.1 at `n >= 2*10^5 L(u+ln L)`
fails with probability `<= 2(L-1)exp(-(6/235)(n/L)) <= 2^{-u}/2` for
`L <= L1` (verifier [B]; worst case `L = L1`). On it, `Mhat = M(S)`, the
true multiset is in `E_S(Mhat)` (Lemma 3.3), and `G` has at most `72`
classes. Tournament: Lemma 4.5.2 with `m <= 72`, failure
`<= 71*2exp(-n/(44500L)) <= 2^{-(u+2)}` at `n >= 2*10^5 L(u+ln L)`
(verifier [B]: `(2*10^5/44500)(u+ln L) >= (u+2) ln 2 + ln 144` for every
`u >= 3`, `L >= 2`). Total failure
`<= (1/4 + 1/2 + 1/4) 2^-u = 2^-u`. The rest is as in
Theorem 6.1; `check_c3` accepts because `D(g*) = D(S) = Dhat`. `[]`

**Theorem 6.3 (slice soundness; proof repaired by R2 and R3).** *For
`L >= 2`, `u >= 3`, `n >= C_0 N*(L,L,2^-u)` with `C_0 = 4*10^13`, and
`S in C_506` with `|S| = L`, `Pr[out_c3 returns a verified (g,C) with g
not a rotation of S] <= 2^-u`.*

*Proof.* `n >= 4*10^13 * 10^-8 L(u+ln L) = 4*10^5 L(u+ln L)` by (I-X5).

*Mode `P` (`L > L1`).* Let `E_FE` be the front-end event `Dhat = D(S)`
and `E_Pk` the peak event `Pk = Pk(S)`. `E_FE` fails with probability
`<= 2^{-(u+2)}` at this scale (verifier [B]). `E_Pk` is used only for
the truths with `|C_S| = 3`: if `|C_S| != 3`, acceptance on `E_FE` is
impossible by the 9-mer count identity `9|C_S| = 9|C_g| = 27`, so
`Pr[bad] <= Pr[not E_FE] + Pr[not E_Pk and |C_S| = 3] + Pr[tournament
failure]`. For every `S` with `|C_S| = 3` the event `E_Pk` fails with
probability `<= 2^{-(u+2)}` at this scale (verifier [B]; `(I-LAG)`'s
variance hypothesis is `|C_S| <= 3` and the threshold
`bg_d = L y0^2 + 6 y0 d0` is calibrated for `|C_S| = 3`). Suppose
`check_c3` accepts on `E_FE ∩ E_Pk`. The R2 gate gives `|Pk| >= 2`.
Acceptance gives `D(g) = Dhat = D(S)` and `g` is `A`-else (every candidate
is), so `S` is `A`-else: every position lies in a `9`-window, so a letter
of `S` outside `{A,C}` would put a non-`{A,C}` `9`-mer in `D(S)`, while
`D(g)` is supported on `{A,C}`-mers. The `9`-mer count identity
`sum_m count(m) #C(m) = 9|C_S|` (each position lies in exactly nine
windows) applied to `D(S) = D(g)` gives `|C_S| = |C_g| = 3`. So `S` is an
`A`-else three-`C` truth and Lemma 2.3 gives `[S] in G`. Lemma 4.5.1
(hypothesis `[S] in G`) with `m <= 288` bounds the tournament failure by
`m*2exp(-n/(44500L)) <= 2^{-(u+1)}` (verifier [B]). Total
`<= 2^{-(u+2)} + 2^{-(u+2)} + 2^{-(u+1)} = 2^-u`.

*Mode `S` (`L <= L1`).* Let `E_FE` be the front-end event and `E` the
event of Lemma 3.2. If `check_c3` accepts, then `D(g) = Dhat` and
`M(g) = Mhat` with `sum_d Nhat(d) = 6` and every `Nhat(d)` in
`{0,1,2,3}`. If `L < 9` the front end has width `L`, so on `E_FE`
`D(g) = D(S)` already forces `g` to be a rotation of `S` and there is
nothing to prove. Let `L >= 9`. On `E_FE`, `D(g) = D(S)` forces `S` to be
`A`-else by the support argument. On `E`, Lemma 3.2 gives `k := |C_S| = 3`
and `Mhat = M(S)`. Then `[S] in G` by Lemma 3.3, and Lemma 4.3 gives
`N_3(g) = 0` for `g` not a rotation; Lemma 4.5.1 bounds the tournament
failure by `m*2exp(-n/(44500L)) <= 2^{-(u+2)}` for `m <= 72` (verifier
[B]). `Pr[not E] <= 2^{-(u+2)}` (Lemma 3.2 exponent `3/187505`) and
`Pr[not E_FE] <= 2^{-(u+2)}`. Total `<= (3/4) 2^-u`. `[]`

**Corollary 6.4 (combined; repaired).** The branch is `(P-complete)` on
`H_S u H_A` and slice `(P-sound)` at `B = L`, with `c_q = C_0 = 4*10^13`.
The completeness promise is the `A`-else class only; the open completeness
set (among three-`C` truths) is `R u N` (Section 7).

## 7. What is closed, case by case, and the exact open set (among
three-`C` truths)

Let `R = {S in C_506^AC : |S| = L > L1, S has exactly three C's, |Pk(S)| <= 1}`
and `N = {S in C_506 : |S| = L, S has exactly three C's, S not in {A,C}^L}`.

**Corollary 7.1 (the four cases; repaired).** Inside the `A`-else class
`C_506^AC`:

1. **(i) equal bounded gaps.** If `a = b <= 1000` then `a, 2a in Pk` and `a != 2a`, so `|Pk| >= 2`: `S` is in `H_A` (for `L > 5000`) or in `H_S` (for `L <= 5000`). Closed for every `L`; exact remainder empty.
2. **(ii) a gap `<= 8`.** Such a gap lies in `Pk`. If `L <= 5000`: closed. If `L > 5000`: closed unless `|Pk| <= 1` (then `|Pk| = 1`); then `Pk` is that gap and both other gaps lie in `(2000, L-2000)` (Lemma 2.1 and the disjointness there). Exact remainder `R_ii = {S in R : some gap <= 8}`.
3. **(iii) two or more gaps `> 1000`.** If `L <= 5000`: closed. If `L > 5000` and `|Pk| >= 2`: closed. Every `S in R` has at least one middle gap `> 2000 > 1000` (Lemma 2.6) and the other two gaps sum to more than `2000`, so one of them is `> 1000`; hence `R subseteq {(iii)}`. Exact remainder `R_iii = R`.
4. **(iv) `L <= 5000`.** Closed by mode `S` for every `A`-else three-`C` word with `L <= 5000`; exact remainder empty.

*Proof.* Items 1, 2, 4 are Theorems 6.1/6.2 plus Lemma 2.1; item 3 is
Lemma 2.6 as detailed. `[]`

**The exact open set (among three-`C` truths).** `H_S`, `H_A`, `R` and
`N` are pairwise disjoint
and cover all three-`C` truths: `H_S` is `L <= L1` `A`-else, `H_A` is
`L > L1` with `|Pk| >= 2` `A`-else, `R` is `L > L1` with `|Pk| <= 1`
`A`-else, and `N` is the non-`A`-else part. The repaired completeness
promise is `H_S u H_A`, so the exact open completeness set is `R u N`.
On the peak event, R2 additionally rejects every `R`-truth in mode `P`,
so no completeness claim survives there even for a collapse word whose
singleton candidate list contains the truth; off the peak event the gate
can pass and Theorem 6.3 covers those runs.

**Remark 7.2 (what `R` is).** `R` is nonempty and infinite: e.g. `L = 6001`,
gaps `(9, 3000, 2992)`: `Pk = {9}` since `3000, 2992 > 2000` and the
complements `3001, 3009 > 2000`. For every fixed `x <= B0` and
`L > 6000` the whole family `{(x, a, L-x-a) : 2000 < a < L-x-2000}` lies in
`R` (every member has `Pk = {x}`, since the other directed distances
`a, L-x-a, x+a, L-a, L-x` all exceed `B0`), with `L - x - 4000 - 1` members.
`R` also contains the multiplicity-collapse words `(x, x, L-2x)` with
`1000 < x <= 2000` and `L > 2x + 2000` (`Pk = {x}`); on the peak event R2
rejects them in mode `P`, even though the `A x A` list contains
`(x,x,L-2x)`. For `x <= 1000` the same collapse words have `Pk = {x, 2x}`
and lie in `H_A`.

**Remark 7.3 (comparison to x10-cand3).** `H_bnd` (x10-cand3) has
`L >= 5000` and `a < b <= 1000`, so `a, b, a+b in Pk` are three distinct
elements and `H_bnd ⊆ H_S u H_A` (`H_S` at `L = 5000`, `H_A` for
`L > 5000`). The results here strictly contain the audited closure
of x10-cand3, and the exact remainder is now stated in peak-set form.

## 8. Method observations on the remainder (no general lower bound)

- **Peak-determined generators.** Suppose a generator's candidate list is a
  function of the exact peak set `Pk` alone and has at most `K` rotation
  classes, with `K` an absolute constant. On the family
  `F_x = {(x, a, L-x-a) : B0 < a < L-x-B0}` (fixed `x <= B0`, `L > 6000`)
  every member has `Pk = {x}` (the other directed distances all exceed
  `B0`), so the generator returns the same list for all
  `|F_x| = L-x-2B0-1` members. A
  list of `K` classes contains the truth for at most `K` of them; for the
  rest the generator cannot be complete. This is an exact obstruction for
  that method class only (it says nothing about generators that use more of
  the reads). Verified finite in [S].
- **Block aggregation.** The heuristic of x10-cand3 Section 9 stands: the
  centred block-lag signal is `O(1)` per read while the aggregated
  background is `Theta(L^2/s)` pairs. No rigorous variance lower bound is
  proved here; no claim for or against block methods is made.
- **All-lag statistics.** Mode `S` uses all `L` lags only for `L <= L1`;
  for `L > L1` the cost is `O(nL^2)` by enumeration and `O(nL log L)` by
  FFT (context), both over the strict `O(nL)` budget. Resolving the free
  family would need the triple correlation `a -> sum_x u_x w_{x+a}` for all
  `a` (with `u_x = 1[y_x = C, y_{x+g} = C]`, `w = 1[y = C]`), i.e. a
  convolution; no `O(nL)` algorithm is known to me. This is a method
  observation, not a lower bound.

## 9. Finite verifier

`python3 docs/research/verify_506_x10_cand3rest.py` (standard library and
`fractions.Fraction` only; exact integer/Fraction arithmetic; no floating
point in any decision; seeded pseudo-random searches are labelled evidence).

It checks:

- [A] the exact constants `d0^3 = 2744/3375`, `6 y0 d0^2 = 98/1125`, the two strict margins `7/270` and `29/2250`, the re-audit's Corollary 4.6 forms (`6 y0 d0^2 + 3/10 = 871/2250`, `2/5 - 6 y0 d0^2 = 352/1125 > 3/10`, `d0^3 - 6 y0 d0^2 - 2/5 - 3/10 = 7/270`; the old literal forms are checked to be false), the Bernstein coefficient `3/133360 >= 1/44500` of Lemma 4.4 with its stated bound `M = 4L` (repaired; the audited note-verifier line had `3/133340` from `M = L`), the general-`k` coefficient `3/187505`, the rounding margins `-83/196 > -1/2` and `83/196 < 1/2`, the scale arithmetic `4*10^5 L(u+lnL) >= 2*10^5 L(u+lnL)+3` and `4*10^13 * 10^-8 = 4*10^5`;
- [B] certified `e`/`ln` brackets and the exponent inequalities (value at `u = 3` plus positive slope, exact Fractions), including the general-`k` rounding exponent for every `L = 2..L1`, the repaired mode-`P` and mode-`S` soundness budgets and the repaired mode-`S` completeness budget, the peak union at the `4*10^5` scale, the repaired mode-`S` rounding/tournament exponents at `4*10^5`, and the sharp Theorem 6.2 tournament inequality `(2*10^5/44500)(u+lnL) >= (u+2) ln 2 + ln 144` for `m <= 72`;
- [S] the structural case analysis: for every `L` in a range and every gap triple at each `Pk`, the peak-set identity of Lemma 2.1, the exhaustiveness of the `A x A` enumeration when `|Pk| >= 2` (Lemma 2.3), the bound `|A| <= 12`, the implication of Lemma 2.2, the multiplicity-collapse instance of Lemma 2.6, seeded random instances at `L` up to `10^9` (evidence only), and boundary-exhaustive plus full-range sweeps at `L = 5000, 5001, 6000, 10000` (where the middle interval is nonempty) checking Lemma 2.1 disjointness (with its `L = 2000` scope witness and `L = 4001` boundary triples), Lemmas 2.2/2.3 and the `H_S`/`H_A`/`R` partition; `H_bnd` members lie in `H_S` at `L = 5000` and in `H_A` for `L > 5000`;
- [E] equal-gap instances: `Pk = {a, 2a}` for `a <= 1000`, the enumeration contains `(a,a,L-2a)`, and `(a,2a,L-3a)` appears exactly when `3a > 2000`; plus the exhaustive `L = 6001` check that a gap `<= 8` with `|Pk| <= 1` forces two middle gaps;
- [F] brute force over all `4^L` reads at `L = 5, 6`: the mean formula of Lemma 4.1 for every `g` (equal gaps included) equals the direct model sum, and `N_3(g) in {0,1}` with `N_3(g) = 1` iff `g` is a rotation of `S` (Lemma 4.3, `A`-else truths);
- [G] the `9`-mer count identity `sum_m count(m) #C(m) = 9 |C_S|` on instances; exhaustively at `L = 2..8` that equal `9`-window spectra imply the same rotation class (front-end width `L`); at `L = 9, 10` that a letter outside `{A,C}` never shares the spectrum of an `A`-else word (support forcing), and exhaustively at `L = 9` that no spectrum class mixes an `{A,C}`-word with a word having a letter outside `{A,C}`;
- [H] mode `S` histogram reconstruction on all three-`C` words at small `L`: the exact directed-distance multiset determines the gap multiset (Lemma 3.3), and the mirror order has the same multiset;
- [X] the audit counterexamples as refutations of the old statements: F1 (singleton mode-`P` list misdecodes `(1500,2500,6000)` at `L = 10000` to `(1500,1500,7000)`; on the peak event R2 rejects), F2 (a `G` letter inside the literal `H_A` at `L = 6001`; R1 excludes it), F3 (equilateral `C`-set plus `G` at `L = 3000` with `P = 9`, `N_3 = 3`; R1 excludes it), the unrestricted Lemma 2.6 instance at `L = 6000`; plus the collapse-word split under R2 and the disjointness of `N`;
- [Z] the re-audit's repaired claims: the Theorem 6.2 budget at the displayed tournament `2^{-(u+1)}` (`5/4 > 1`) and at the sharp `2^{-(u+2)}` (`1`), and the Theorem 6.3 mode-`P` `|C_S| = 3` case split (`9|C_S| = 27` iff `|C_S| = 3`).

Recorded output 2026-12-13 (about 34 seconds, 100 checks):

```
[ok] [A] d0 = 14/15
[ok] [A] d0^3 = 2744/3375
[ok] [A] 6 y0 d0^2 = 98/1125
[ok] [A] soundness margin 2/5 - 6 y0 d0^2 - 3/10 = 29/2250 > 0
[ok] [A] completeness margin d0^3 - 6 y0 d0^2 - 2/5 - 3/10 = 7/270 > 0
[ok] [A] P5: 6 y0 d0^2 + 3/10 = 871/2250 != 352/1125 (old literal form false)
[ok] [A] P5 corrected: 2/5 - 6 y0 d0^2 = 352/1125 > 3/10
[ok] [A] P5: d0^3 - 6 y0 d0^2 - 3/10 = 23/54 != 7/270 (old literal form false)
[ok] [A] P5 corrected: d0^3 - 6 y0 d0^2 - 2/5 - 3/10 = 7/270 > 0
[ok] [A] Bernstein coefficient (M=4L) = 3/133360
[ok] [A] 3/133360 >= 1/44500
[ok] [A] general-k rounding Bernstein coefficient = 3/187505
[ok] [A] k>=4 rounding: 1/28 - 90/196 > -1/2
[ok] [A] k<=2 rounding: -1/28 + 90/196 < 1/2
[ok] [A] 2*10^5 L(u+lnL) >= 3 at L=2, u=3 (absorbs +3)
[ok] [A] 4*10^13 * 10^-8 = 4*10^5
[ok] [B] e^8 < 5000 (partial sum + geometric tail)
[ok] [B] e^9 > 6000 (partial sum)
[ok] [B] e^12 > 18000 (partial sum)
[ok] [B] L=2: certified ln bracket [0.693147, 0.693147] (display only)
[ok] [B] L=5000: certified ln bracket [8.417480, 8.417480] (display only)
[ok] [B] L=6000: certified ln bracket [8.508640, 8.508640] (display only)
[ok] [B] L=18000: certified ln bracket [9.751094, 9.751094] (display only)
[ok] [B] L=1000000: certified ln bracket [13.492653, 13.492653] (display only)
[ok] [B] front end 2e5(u+lnL) >= 14000(u+2+lnL) (value at u=3, lnL>=8; slope)
[ok] [B] peak union exponent (value at u=3, lnL>=8; slope)
[ok] [B] mode-S histogram union exponent (value at u=3, lnL>=ln2; slope)
[ok] [B] tournament exponent at 2e5 (value at u=3, lnL>=ln2; slope)
[ok] [B] P1 sharp tournament m<=72 at 2e5: (2e5/44500)(u+lnL) >= (u+2)ln2 + ln144 (value at u=3; slope)
[ok] [B] soundness general-k rounding exponent at 4e5 for every L=2..L1 (exact ln brackets; u>=3 by slope)
[ok] [B] soundness histogram exponent at 4e5 (value at u=3; slope)
[ok] [B] soundness tournament exponent at 4e5 (value at u=3; slope)
[ok] [B] repaired mode-P soundness budget 1/4 + 1/4 + 1/2 = 1
[ok] [B] repaired mode-S soundness budget 1/4 + 1/4 + 1/4 = 3/4
[ok] [B] repaired mode-S completeness budget 1/4 + 1/2 + 1/4 = 1
[ok] [B] front end at 4e5 (value at u=3, lnL>=0; slope)
[ok] [B] peak union exponent at 4e5 (value at u=3, lnL>=8; slope)
[ok] [B] repaired mode-S rounding exponent <= 2^-(u+2) at 4e5 (value at u=3; slope)
[ok] [B] repaired mode-S tournament exponent <= 2^-(u+2) (m<=72) at 4e5 (value at u=3; slope)
[ok] [B] L=2: gate precision 2e5 L 2^-k < 1, k=44
[ok] [B] L=3: gate precision 2e5 L 2^-k < 1, k=44
[ok] [B] L=5000: gate precision 2e5 L 2^-k < 1, k=66
[ok] [B] L=1000000: gate precision 2e5 L 2^-k < 1, k=80
[ok] [S] L=2..120 exhaustive: |Pk|>=2 => A x A exhaustive; m>=2 => |Pk|<=1; primitive |Pk|<=1 => m>=1 (max |A|=6, max list=2)
[ok] [S] seeded random (seed 50620261213), 2000 triples each at L in {5000,5001,6000,10^4,12345,10^6,10^9}: same implications (evidence only)
[ok] [S] L=5000: boundary+full-range sweeps (20082 triples): Lemma 2.1 disjointness, Lemma 2.2/2.3 and H_S/H_A/R partition
[ok] [S] L=5001: boundary+full-range sweeps (20086 triples): Lemma 2.1 disjointness, Lemma 2.2/2.3 and H_S/H_A/R partition
[ok] [S] L=6000: boundary+full-range sweeps (24082 triples): Lemma 2.1 disjointness, Lemma 2.2/2.3 and H_S/H_A/R partition
[ok] [S] L=10000: boundary+full-range sweeps (40082 triples): Lemma 2.1 disjointness, Lemma 2.2/2.3 and H_S/H_A/R partition
[ok] [S] P4 scope witness: at L=2000 gaps (1000,500,500) the two displayed sets {500,1000} and {1000,1500} overlap (disjointness needs L > 2*B0)
[ok] [S] L=4001 boundary triples: Lemma 2.1 disjointness holds for L > 2*B0
[ok] [S] collapse instance L=10000 gaps (1813,6374,1813): Pk={1813} with one middle gap (Lemma 2.6 needs the primitive/collapse split)
[ok] [S] family size at L=10000, x=9 is 5990
[ok] [S] all family members have the same Pk={9} (peak-determined obstruction)
[ok] [S] family size at L=10000, x=1000 is 4999
[ok] [S] all family members have the same Pk={1000} (peak-determined obstruction)
[ok] [S] family size at L=10000, x=1500 is 4499
[ok] [S] all family members have the same Pk={1500} (peak-determined obstruction)
[ok] [S] equal small pair: Pk={x,2x} when 2x<=B0 (x=1000), Pk={x} when 2x>B0 (x=1500, checked below)
[ok] [S] equal small pair x=1500: 2x>B0 so Pk={1500}
[ok] [S] P8: A-else H_bnd members have Pk={a,b,a+b}; L=5000 lies in H_S and L>5000 in H_A
[ok] [E] equal bounded gaps a=b<=1000 at L=5000,5001,10000: Pk={a,2a} and (a,a,L-2a) is enumerated
[ok] [E] a=1: (a,2a,L-3a) enumerated iff 3a>2000
[ok] [E] a=500: (a,2a,L-3a) enumerated iff 3a>2000
[ok] [E] a=666: (a,2a,L-3a) enumerated iff 3a>2000
[ok] [E] a=667: (a,2a,L-3a) enumerated iff 3a>2000
[ok] [E] a=1000: (a,2a,L-3a) enumerated iff 3a>2000
[ok] [E] collapse a=b=1500 at L=10000: Pk={1500} and (1500,1500,7000) is enumerated (on the peak event R2 rejects)
[ok] [E] L=6001 exhaustive over all a: gap<=8 with |Pk|<=1 => two middle gaps
[ok] [F] brute force 4^L reads at L=5,6: mean formula (equal gaps included) and anchoring hold; max P(g) over L=6,8,10 is 6 <= 6
[ok] [G] L=9: sum_m count(m) #C(m) = 9|C_S| for a word with 3 C's
[ok] [G] L=9: sum_m count(m) #C(m) = 9|C_S| for a word with 3 C's
[ok] [G] L=9: sum_m count(m) #C(m) = 9|C_S| for a word with 0 C's
[ok] [G] L=9: sum_m count(m) #C(m) = 9|C_S| for a word with 2 C's
[ok] [G] L=10: sum_m count(m) #C(m) = 9|C_S| for a word with 3 C's
[ok] [G] L=10: sum_m count(m) #C(m) = 9|C_S| for a word with 3 C's
[ok] [G] L=10: sum_m count(m) #C(m) = 9|C_S| for a word with 0 C's
[ok] [G] L=10: sum_m count(m) #C(m) = 9|C_S| for a word with 3 C's
[ok] [G] L=30: sum_m count(m) #C(m) = 9|C_S| for a word with 3 C's
[ok] [G] L=30: sum_m count(m) #C(m) = 9|C_S| for a word with 3 C's
[ok] [G] L=30: sum_m count(m) #C(m) = 9|C_S| for a word with 0 C's
[ok] [G] L=30: sum_m count(m) #C(m) = 9|C_S| for a word with 8 C's
[ok] [G] L=60: sum_m count(m) #C(m) = 9|C_S| for a word with 3 C's
[ok] [G] L=60: sum_m count(m) #C(m) = 9|C_S| for a word with 3 C's
[ok] [G] L=60: sum_m count(m) #C(m) = 9|C_S| for a word with 0 C's
[ok] [G] L=60: sum_m count(m) #C(m) = 9|C_S| for a word with 15 C's
[ok] [H] L=4..12, all primitive three-C words: exact directed-distance multiset determines the gap multiset (max 1 <= 36 candidates), |M| = 6 directed pairs
[ok] [G] L=2..8 exhaustive: equal 9-window spectra => same rotation class (front-end width L)
[ok] [G] L=9,10: a letter outside {A,C} in S never shares the 9-mer spectrum of an A-else g (support forcing)
[ok] [G] L=9 exhaustive (4^9 words): sum_m count(m) #C(m) = 9|C_S|; no spectrum class mixes an {A,C}-word with a word having a letter outside {A,C}
[ok] [X/F1] old statement refuted: L=10000 S=(1500,2500,6000), Pk={1500}, singleton E={(1500,1500,7000)} not [S], same 9-mer spectrum; on the peak event R2 rejects (|Pk|=1<2)
[ok] [X/F2] old statement refuted: L=6001 gaps (9,10,5982) plus one G lies in the literal H_A (|Pk|=3) but D(S) != D(A-else g); R1 excludes it
[ok] [X/F3] old statement refuted: L=3000 equilateral C-set + G at 1 is primitive with P(g)=9>6 and N3(g)=3 for a non-rotation; R1 excludes it
[ok] [X] Lemma 2.6 old statement refuted: L=6000 equilateral C-set + G: primitive, |Pk|=1, no middle gap; R1 excludes it
[ok] [X] collapse (x,x,L-2x): 1000<x<=2000 lies in R (on the peak event R2 rejects); x<=1000 has |Pk|>=2 (H_A)
[ok] [X] N (non-A-else three-C truths) is disjoint from H_S u H_A u R by definition
[ok] [X] F1 lower bound 1-2^{-(u+1)} > 2^-u at u=3 (15/16 > 1/8) was the pre-R2 refutation
[ok] [Z] P2: 9|C_S| = 9|C_g| = 27 iff |C_S| = 3 (Theorem 6.3 mode P case split)
[ok] [Z] P1: Theorem 6.2 with the displayed tournament 2^-(u+1) sums to 5/4 > 1 (repair needed)
[ok] [Z] P1: Theorem 6.2 with the sharp tournament 2^-(u+2) sums to 1
OK: all x10-cand3rest checks passed (100 checks)
```

## 10. Ledger

- **Question.** #506 milestone 2, exactly `eps = 1/20`, `B = L`: an
  `O(nL)` estimator, length-blind, `(P-complete)` and slice `(P-sound)`
  with explicit constants on the remaining three-`C` cases (i) equal
  bounded gaps, (ii) a gap `<= 8`, (iii) two or more gaps `> 1000`,
  (iv) `L <= 5000`, each with its exact remainder; the note was
  independently audited and returned FAIL as stated at `3ec10040`, and
  the repaired note was independently re-audited at `bc2dacad` (PASS with
  repairs P1-P8).
- **Result.** The audit repairs R1-R5 and the re-audit repairs P1-P8 are
  applied: `(P-complete)` on the `A`-else class `H_A` (`L > 5000`,
  `|Pk| >= 2`) and `H_S` (`L <= 5000`), slice `(P-sound)` at `B = L` for
  every `S in C_506`, `N_A = ceil(2*10^5 L(u+ln_hi L)) + 1 <= 4*10^13 N*`.
  Cases (i) and (iv) closed for every `L` inside the `A`-else class; (ii)
  and (iii) closed outside `R = {S in C_506^AC : L > 5000, |Pk| <= 1}`.
  The exact open completeness set among three-`C` truths is `R u N`,
  where `N` is the non-`A`-else three-`C` part. Goal A not achieved.
- **Epistemic class.** Research note, proofs here from imported audited
  lemmas; finite verifier evidence for the listed instances only;
  independently audited (FAIL as stated, R1-R5) and re-audited (PASS with
  repairs, P1-P8), and this version applies the recorded repairs, so it
  has not itself been re-audited since; no kernel check; no milestone
  completion.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the
  `B = L` slice for `(P-sound)`; primitive circular singleton-fibre truths;
  `n` iid uniform-start oriented reads; `N*`, Definition P/V as in
  composition3; audited imports at their audited scopes.
- **Evidence.** Sections 2-8; the verifier output in Section 9 (100 exact
  checks); the independent audit at `3ec10040` and the independent
  re-audit at `bc2dacad`; both audit verifiers and
  `scripts/check-research-docs.py` pass on this branch.
- **Failed approaches.** Two-order `Z` test for equal gaps (`g = g'`,
  `Z = 0`; replaced by the tournament); single-lag windows beyond `B0`
  (do not reach the middle gaps); all-lag statistics at `L > L1`
  (`O(nL^2)` / `O(nL log L)`); block aggregation heuristic (no rigorous
  bound); reading "three-`C` word" as implicitly `{A,C}`-only (the audit's
  F2/F3 show the literal class includes letters for which the lemmas
  fail); treating the tournament as sound without truth-in-`G` (F1);
  the displayed Theorem 6.2 tournament at `2^{-(u+1)}` (budget `5/4 > 1`;
  replaced by the sharp `2^{-(u+2)}`); using the peak event `E_Pk` without
  the `|C_S| = 3` restriction (Theorem 6.3 mode `P`).
- **Recommended next packet.** A final independent read of this
  P1-P8-repaired version and its merge into `optimal-noisy`; then the open
  completeness set `R u N`: decide whether the one-parameter family
  `(x, a, L-x-a)` can be resolved in `O(nL)` by an anchored
  sparse-convolution statistic, or prove a variance lower bound for the
  block-aggregated class upgrading the heuristic to an obstruction.
- **Branch and commit.** `research/506-s50-cand3restfix2-20261213`, based
  on `origin/research/506-s50-cand3restreaudit-20261213` at `bc2dacad`,
  merged with `origin/research/506-s50-cand3restaudit-20261213` at
  `3ec10040` and with `origin/optimal-noisy` at `cfe48a53`; commits
  signed; pushed to origin; no merge into `main`; no GitHub post.
