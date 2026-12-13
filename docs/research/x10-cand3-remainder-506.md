# The open three-`C` remainder: collapse words and binary-letter words closed; bounded-anchor voting and two-block aggregation obstructed (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note, independently audited; repairs R-1–R-6 and R-F
applied, not re-audited since.** Session 50, 2026-12-13, branch
`research/506-s50-r3cfix-20261213`, based on the audit branch
`research/506-s50-r3caudit-20261213` at `1deea20c` (itself based on
`origin/optimal-noisy` at `f2e66ae`). This packet closes two named
subfamilies of the exact open completeness set `R ∪ N` of
[x10-cand3rest-506.md](x10-cand3rest-506.md): the collapse subfamily
`R_collapse ⊂ R` and the binary-letter subfamily `N_bin^good ⊂ N`
(both defined in Section 0). It proves exact obstructions for the
letter-relabelling route beyond `N_bin`, for bounded-anchor pair voting
on the one-parameter family `R1 ⊂ R`, and (one-sided after repair R-F)
for two-block aggregation; `R0` (empty peak set) has no bounded anchor
at all. The combined branch is `(P-complete)` on `H_ext` and
`(P-sound)` only on the slice `B = L`; soundness for `B > L` is not
shown. **Goal A (the whole three-`C` class) is not achieved**: the exact
remaining open set is `R_rem ∪ N_rem` (Section 0). No general lower
bound is claimed; the obstructions are for the precisely defined method
classes of Section 7. Exactly `eps = 1/20` symmetric substitution; no
other noise rate is considered. No Lean, no manuscript change, no
milestone completion.

Companion finite verifier:
[`verify_506_x10_cand3_remainder.py`](verify_506_x10_cand3_remainder.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness — every
search is exhaustive or a deterministic boundary sweep, labelled finite
evidence for the listed instances only).

Labels: **proved here** (argument in this note), **imported audited**
(proved in a named independently audited note, at that scope; the
repaired x10-cand3rest note is audited and re-audited with repairs
applied, and its own ledger records that the repaired version has not
itself been re-audited since — imported here at that repaired scope),
**verified finite** (exact bounded computation; evidence for the listed
instances only), **context** (named, not used in a proof), **open**,
**standard** (a named standard external theorem, stated with its
constant; not an audited import).

## 0. Result

Throughout `eps = 1/20`, `x0 = 19/20`, `y0 = 1/60`, `d0 = x0 - y0 = 14/15`,
`L >= 2`, `u >= 3` an integer, `B0 = 2000`, `L1 = 5000`, and `C_506`,
`H_10`, `N*`, Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections
1, 1.2, 3.2 (imported audited). `[S]` is the rotation class of the
circular word `S`; `C_S` is its set of `C` positions. The slice is
`B = L`, so `h = L`.

We use the notation of x10-cand3rest (imported audited, repaired):
`C_506^AC = C_506 ∩ {A,C}^L`, `Pk(S) = D(S) ∩ [1,B0]` for the directed
distance set `D(S)`, `H_A = {S in C_506^AC : L > L1, exactly three C's,
|Pk(S)| >= 2}`, `H_S = {S in C_506^AC : L <= L1, exactly three C's}`,
`R = {S in C_506^AC : L > L1, exactly three C's, |Pk(S)| <= 1}`, and
`N = {S in C_506 : |S| = L, exactly three C's, S not in {A,C}^L}`.
x10-cand3rest proves `out_c3` is `(P-complete)` on `H_S ∪ H_A` and slice
`(P-sound)` at `B = L` for every `S in C_506`, with
`N_A(L,u) = ceil(2*10^5 L(u + ln_hi L)) + 1 <= 4*10^13 N*(B,L,2^-u)`.

### 0.1 The two closed subfamilies

```
R_collapse = {S in C_506^AC : L > L1, exactly three C's,
              sorted gaps (x,x,L-2x), 1000 < x <= 2000, L > 2x+B0},
R1 = {S in C_506^AC : L > L1, exactly three C's, gaps in cyclic order
      (x,a,L-x-a) with 1<=x<=B0, B0 < a < L-B0, B0 < L-x-a < L-B0},
R0 = {S in C_506^AC : L > L1, exactly three C's, all three gaps in (B0,L-B0)},
N_bin = {S in C_506 : |S|=L, exactly three C's, S in {C,b}^L for some b in {G,T}},
N_bin^good = {S in N_bin : L<=L1, or |Pk(S)|>=2, or S in the collapse
              C-gap case (sorted gaps (x,x,L-2x), 1000<x<=B0, L>2x+B0)}.
```

**Lemma 0.1 (`R` splits; proved here from imported audited Lemma 2.6 of
x10-cand3rest).** `R` is the disjoint union of `R_collapse`, `R1` and
`R0`. Every member of `R1` has `Pk = {x}`; every member of `R0` has
`Pk = ∅`; every member of `R_collapse` has `Pk = {x}`. Section 2 proves
this.

**Theorem A (collapse mode; proved here).** Let `out_coll` be the
single-candidate threshold branch of Section 2 (mode `P` with computed
`|Pk| = 1`). It is deterministic, length-blind and `O(nL)` worst-case
word-RAM. It is **run at exponent `u+3`**: its size gate is
`n >= N_A(L,u+3)`, its front end runs at exponent `u+5` and its peak and
`F` tests target failure `2^{-(u+5)}` (Section 2.2). For every
`S in R_collapse`, every `B >= |S|`, every `u >= 3` and every
`n >= N_A(L,u+3)`, `out_coll` returns a `check_coll`-accepted certificate
for a rotation of `S` with probability at least
`1 - 3·2^{-(u+5)} >= 1 - 2^-u`; and on the slice `B = L`, for
every `n >= 10^27 N*(L,L,2^-u)` and every `S in C_506` with `|S| = L`,
`Pr[out_coll returns a verified wrong word] <= 3·2^{-(u+5)} <= 2^-u`
(the soundness constant `10^27` is crude; see Section 5). The exact
threshold is the integer test `216000 * Σ_reads F_g >= n(L + 84120)`.

**Theorem B (relabelling; proved here).** For `b in {G,T}` let `π_b` be
the letter permutation swapping `A` and `b` and fixing `C` and the
fourth letter. The read law respects `π_b` exactly:
`q_{π_b S}(π_b y) = q_S(y)` for every truth `S` and read `y`
(Lemma 3.1). Moreover `π_b` preserves `C_506` membership (primitivity
and singleton fibre; Lemma 3.2), and for `S in N_bin` with letter `b`,
`π_b S` is the `A`-else three-`C` word with the same `C`-positions.
Running `out_c3` (plus `out_coll`) on `π_b`-renamed reads therefore
transfers completeness from `H_S ∪ H_A ∪ R_collapse` to `N_bin^good`
at the same sample scale (Theorem 5.2).

**Theorem C (combined branch; proved here).** Let `out_c3ext` be defined
in Section 4: the size gate `n >= N_ext(L,u) := N_A(L,u+3)`, then the
three variants `ρ in {id, π_G, π_T}` in fixed order, each running
`out_c3` at exponent `u+3` on `ρ`-renamed reads with the collapse
sub-mode added in the `|Pk| = 1` case; the first verified output (with
its tag) is emitted. `out_c3ext` is deterministic, length-blind and
`O(nL)` worst-case word-RAM, and:

- **(P-complete)** on `H_ext := H_S ∪ H_A ∪ R_collapse ∪ N_bin^good`:
  for every `S in H_ext`, every `B >= |S|`, every `u >= 3` and every
  `n >= N_ext(L,u)`, `out_c3ext` returns a verified certificate for a
  rotation of `S` with probability at least `1 - 2^-u`; and
  `N_ext(L,u) <= 8*10^13 N*(B,L,2^-u)` uniformly in `B >= L`.
- **(slice P-sound at `B = L`):** with
  `C0_ext = 1.2*10^26`: for every `L >= 2`, every `u >= 3` and every
  `n >= C0_ext N*(L,L,2^-u)`, every `S in C_506` with `|S| = L`
  satisfies `Pr[out_c3ext returns a verified (g,C) with g not a
  rotation of S] <= 2^-u`.

The exact remaining open completeness set among three-`C` truths is
now

```
R_rem ∪ N_rem,   R_rem = R1 ∪ R0,
N_rem = {S in C_506 : |S|=L, exactly three C's} \ (H_S ∪ H_A ∪ R_collapse ∪ N_bin^good)
      = (N \ N_bin) ∪ (N_bin with L>L1, |Pk|<=1, non-collapse C-gaps).
```

`H_S`, `H_A`, `R_collapse`, `R_rem`, `N_bin^good`, `N_rem` are pairwise
disjoint and cover all three-`C` truths (Section 6). Slice soundness
(Theorem C) is not restricted: it covers every `S in C_506` at `B = L`.

### 0.2 Exact obstructions for the routes that fail

**Theorem D (relabelling does not extend; proved here).** A letter
permutation `π` with `πS` an `A`-else three-`C` word exists iff the
letters present in `S` are contained in a two-letter set containing
`C` (Lemma 3.3). Hence no permutation reduction exists for any
`S in N \ N_bin` (which always uses at least three letter types), and
the many-to-one map `f` (`C↦C`, `A,G,T↦A`) does not intertwine the read
laws with the `1/20` channel: the induced binary channel has
`P(A|non-C) = 59/60 ≠ 19/20` (Section 7.1). The `C`-indicator tournament
itself breaks on `N`: at `L = 6000` the equilateral `C`-set plus one
`G` is primitive with `P(g) = 9 > 6` and `N_3(g) = 3` for a
non-rotation `g` (verifier [R]).

**Theorem E (bounded-anchor voting obstruction on `R1`; proved here).**
Fix the anchor lag `x` gratis (given to the estimator) and positive
integers `C_s, c1`. Let `V_x(K)` be the class of Section 7.2: for each
read, `K` uniform independent position pairs are drawn, a pair votes
for lag `a` if it forms an anchored triple at lag `a`, and the output
is the argmax-vote lag (ties abstain), with `1 <= K <= c1 L` and
operating sample size `n0 = ceil(C_s L(3 + ln L))`. For `x = 9`, `a0 = 3000` and
`L >= L0_vote(C_s,c1) := max{10^5, ceil(exp(1769472000/C_s)),
4*10^16 (C_s c1)^2}` (odd or even `L` with `L > 6009`), the two truths
`S = (9,3000,L-3009)` and its mirror in `R1` satisfy: every
`V_9(K)` estimator errs with probability at least `169/512 > 1/4` on
at least one of them; in particular its success probability is at most
`343/512 < 7/8 = 1 - 2^-3`. No fixed budget constants `(C_s, c1)` make
bounded-anchor voting `(P-complete)` on `R1` at the `N*` scale.

**Theorem F (two-block aggregation obstruction; proved here; one-sided
after repair R-F).** Fix `C_s` and odd `L = 2s+1`. Let `BLOCK2` be the
class of Section 7.3: block sums `S_{J1}, S_{J2}` over the two lag halves
are computed exactly (`O(nL)` via prefix sums) and the block with the
larger mean is output (both blocks have `s` lags, so larger normalised
block and larger mean agree; ties abstain), at
`n = n0 = ceil(C_s L(3 + ln L))`. For
`L >= L0_block(C_s) := max{10^26, 3*10^16 C_s^2}`, the mirror pair
`S = (9,3000,L-3009)`, `S'` of Theorem E (with `3000 ∈ J1`,
`L-3009 ∈ J2`) satisfies: on `S` the block-decision error is at least
`31/32 > 1/4` (success at most `1/32 < 7/8`), while on the mirror `S'`
the error is at most `1/32`. Hence `BLOCK2` is not `(P-complete)` on
`R1` at the `N*` scale. The obstruction is one-sided: the earlier
symmetric claim (`error >= 13/32` on each member) is withdrawn.

**Corollary G (no information-theoretic pair obstruction at `B = L`;
proved here from imported audited bounds).** By the audited upper bound
`N*(L,L,δ) <= 15000 L(t + ln L)` of full-read-nstar-sharp, no pair of
length-`L` truths has read laws closer than the `N*` rate allows at
`B = L`: distinguishing the pairs of Theorems E–F is information-
theoretically possible at `n = Θ(L(t + ln L))` with unrestricted
computation. Theorems D–F are therefore method-class obstructions
only. No general word-RAM lower bound is claimed, and the exact
all-lag profile underlying Theorems E–F is computable in
`O(nL log L)` by FFT (context, Section 8), which exceeds the strict
`O(nL)` budget by the logarithmic factor.

**Not claimed:** completeness on `R_rem` or `N_rem`, Goal A, and any
`O(nL)` resolution of the family `{(x,a,L-x-a)}`. Case update inside
the `A`-else class (x10-cand3rest Corollary 7.1): (i) and (iv) remain
closed for every `L`; (ii) is unchanged (`R_ii` does not meet
`R_collapse`, since collapse has `x > 1000 > 8`); (iii) loses its
subfamily `R_collapse` (gaps `(x,x,L-2x)`, `1000 < x <= 2000`), leaving
exact remainder `R_rem = R1 ∪ R0` for (iii) and for `R` as a whole.

## 1. Scope, sources and imports

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20`
symmetric substitution; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching
allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM
`O(nL)` for `n >= 1` including preprocessing and output).

This note builds on the audited notes on `origin/optimal-noisy`. The
only statements used as premises are the imports below; every other
displayed statement is proved in this note (the Berry–Esseen theorem
of Section 7 is stated as a standard external theorem with constant
`<= 1`; nothing unaudited is used as a premise).

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-P) | Definition P (`(P-complete)`, `(P-sound)`), Definition V, `C_506`, `N*` | [composition3-promise-506.md](composition3-promise-506.md) §1, §1.2, §3.2 + audit | imported audited |
| (I-X5) | `N*` nondecreasing in `B`; `N*(L,L,2^-u) >= 10^-8 L(u+ln L)` | composition3 `X5`(1)(3), via x10-cand3rest §1 | imported audited |
| (I-NUP) | `N*(L,L,δ) <= 15000 L(t+ln L)`, `t = log2(1/δ)` | [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) + [audit](full-read-nstar-sharp-audit-506.md) (both bounds PASS) | imported audited |
| (I-C3) | `out_c3`: `(P-complete)` on `H_A`, `H_S`; slice `(P-sound)` at `B = L`; `N_A(L,u) <= 4*10^13 N*`; work `O(nL)`; Lemmas 2.1–2.6, 3.1–3.3, 4.1–4.5, Corollary 4.6; lag/triple mean formulas and Bernstein bounds | [x10-cand3rest-506.md](x10-cand3rest-506.md) Theorems 6.1–6.3, §2–§5 (audit FAIL→repairs R1–R5, re-audit PASS with repairs P1–P8 applied) | imported audited (repaired version; its ledger records it has not itself been re-audited since the repairs) |
| (I-FE) | exact cyclic `9`-mer spectrum front end: deterministic, `O(nL)`, exact w.p. `>= 1-2^-v` at `n >= 14000 L(v+ln L)`; monotone in `n` | [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) Thm A1 + audit, as imported in x10-cand3rest §1 | imported audited |
| (I-VAR) | for `S` of length `L` with at most three `C`'s and `g` with distinct positive offsets, `Var(F_g) <= 3(x0^6-y0^6)L <= 500L` | x10-cand3rest (I-VAR), §1 | imported audited |
| (I-LAG) | `E[P_d] = L y0^2 + 2|C_S| y0 d0 + d0^2 N_pair(d)`, `Var(P_d) <= 3L` for `|C_S| <= 3`, `Pr[|Pbar_d - E P_d| >= 2/5] <= 2 exp(-(6/235)(n/L))` | x10-cand3rest (I-LAG), §1 | imported audited |

The fixed-precision certified bound `ln_hi` is the imported
construction of x10-cand3rest §1 (`0 <= ln_hi L - ln L <= 2^-k <= 1`,
`k = 2 bit_length(L) + 40`), used only through `ln_hi L <= ln L + 1`
and the gate inequality of (I-C3).

**Standard theorem used in Section 7 only.** Berry–Esseen: for
independent centred summands `X_1,...,X_m` with
`σ² = Σ Var(X_i) > 0` and third absolute moments `ρ_i = E|X_i|³`,
`sup_x |Pr[(ΣX_i)/σ <= x] - Φ(x)| <= Σ_i ρ_i/σ³` with constant `1`
(the sharp constant is `< 0.48`, Korolev–Shevtsova; `1` is a safe
weakening). The iid form is the special case; Section 7 applies the
independent (non-identical) form, conditionally on the reads. No other
external theorem is used.

## 2. The collapse mode

### 2.1 Splitting `R`

Recall `m` = number of middle gaps (in `(B0, L-B0)`), and imported
audited Lemma 2.6 of x10-cand3rest: for primitive `A`-else three-`C`
`S` with `L > L1` and `|Pk| <= 1`, some gap is middle; if exactly one
gap is middle then the other two are equal and small, `p = q = x <= B0`
with `2x > B0` (multiplicity collapse).

**Lemma 2.1 (proved here).** *`R = R_collapse ⊎ R1 ⊎ R0` (disjoint).
Members of `R1` have `|Pk| = 1` with `Pk = {x}` the small gap; members
of `R0` have `Pk = ∅`; members of `R_collapse` have `Pk = {x}`.*

*Proof.* Let `S in R`, gaps `p,q,r`, middle count `m >= 1` (imported
Lemma 2.6).

- `m = 1`: by imported Lemma 2.6 the gaps are `(x,x,L-2x)` with
  `1000 < x <= B0` and `L > 2x + B0` (the middle condition, verbatim).
  This is `R_collapse`. Its six directed distances are
  `x, 2x, L-2x, L-x` (with multiplicities): `x <= B0` is in `Pk`;
  `2x > B0` (since `x > 1000`); `L-2x > B0` (since `L > 2x+B0`);
  `L-x > 3000 > B0` (since `L > L1`, `x <= B0`). Hence `Pk = {x}`.
- `m = 3`: all gaps and all complements `L-g` lie in `(B0,L-B0)`, so
  `Pk = ∅`. This is `R0`.
- `m = 2`: the remaining gap is small (`<= B0`) or huge (`>= L-B0`).
  Huge is impossible: the two middle gaps exceed `B0` each, so their
  sum exceeds `2B0 >= 4000`, but with a huge gap `y = L-x` (`x <= B0`)
  the other two sum to `x <= B0`, contradiction. Hence the remaining
  gap is a small `x`, and the triple is `(x,a,L-x-a)` with both
  `a, L-x-a` middle: this is `R1`. Its directed distances are
  `x, a, L-x-a, L-x, L-a = x+(L-x-a), L-(L-x-a) = x+a`: only `x` is
  `<= B0` (the middle ones exceed `B0` by definition; `L-x > 3000`;
  `x+a, x+(L-x-a) > B0` since `a, L-x-a > B0`). Hence `Pk = {x}`.

`m` distinguishes the three parts, so they are disjoint. `[]`

Note `R_collapse` words are primitive automatically (a nontrivial
period preserving the `C`-set `{0,x,2x}` would force order `3`, i.e.
equal gaps `x = x = L-2x`, impossible since `L > 2x+2000 >= 3x` with
equality only at `x = 2000, L = 6000`, excluded by `L > 2x+B0 = 6000`
at `x = 2000`); they lie in `C_506^AC` by the definition of `R`, and
verifier [C] checks primitivity directly on instances.

### 2.2 The branch `out_coll` and its verifier `check_coll`

Input `n, L, reads`, integer `u >= 3`; it knows neither `h` nor `B`.
It runs only in mode `P` (`L > L1`); for `L <= L1` it abstains.

1. **Gate.** If `n < N_A(L,u)` (imported gate of (I-C3)): abstain.
2. **Front end.** Run (I-FE) at exponent `u+2`; if it fails, abstain.
   Let `Dhat` be the rounded `9`-mer count vector.
3. **Peak.** Compute `Pk = {d in [1,B0] : 3600 T_d >= n(L+1776)}`
   (exact integer form of `Pbar_d >= bg_d + 2/5`, imported (I-C3)).
   If `|Pk| != 1`: abstain. Let `Pk = {x}`. If not
   (`1001 <= x <= B0` and `L > 2x + B0`): abstain.
4. **Candidate and statistic.** Let `g_coll` be the `A`-else word with
   `C`-set `{0,x,2x}` (gaps `(x,x,L-2x)`; the unique rotation class of
   its gap multiset, since two gaps are equal). Compute
   `Fsum = Σ_reads F_{g_coll}(y)` (imported anchored triple count).
   Emit `(g_coll, Dhat)` iff the exact integer test passes:
   `216000 * Fsum >= n(L + 84120)`, i.e. `Fbar >= T(L) :=
   L/216000 + 701/1800`.

**Lemma 2.2 (mean bounds; proved here).** *Let `L > L1`,
`S in C_506^AC` (primitive) a three-`C` `A`-else word, `g_coll` as above,
and `μ0(L) := L y0^3 + 9 y0^2 d0 + 6 y0 d0^2`. Then*

```
E[F_{g_coll}] >= L y0^3 + 9 y0^2 d0 + d0^3   if g_coll is a rotation of S,
E[F_{g_coll}] <= μ0(L)                       otherwise,
```

*and `T(L) = μ0(L) + 3/10`. The margins are
`d0^3 - 6y0d0^2 - 3/10 = 23/54 > 3/10` (verifier [A]).*

*Proof.* Imported Lemma 4.1 of x10-cand3rest (mean formula, equal gaps
included): `E[F_g] = L y0^3 + 9 y0^2 d0 + y0 d0^2 P(g) + d0^3 N_3(g)`
for any three-`C` truth and `g` with distinct offsets
(`{0,x,2x}` has distinct offsets since `0 < x < 2x < L`:
`x <= 2000 < L/2` as `L > 4000`). Imported Corollary 4.2 gives
`P(g) <= 6` (it requires the primitive `S in C_506^AC` of the added
hypothesis; only `g` being three-`C` is needed on its side), and
imported Lemma 4.3 gives
`N_3(g) = 1` iff `g` is a rotation of `S`, else `0`. The threshold
identity: `μ0(L) + 3/10 = L/216000 + 7/3000 + 98/1125 + 3/10
= L/216000 + 701/1800 = T(L)` (verifier [A]); multiplying by `216000`
gives the integer form (`216000 * 701/1800 = 84120`). `[]`

**Lemma 2.3 (concentration; proved here).** *For `S` of length `L`
with at most three `C`'s and `g_coll` as above,
`Pr[|Fbar_{g_coll} - E F_{g_coll}| >= 3/10] <= 2 exp(-n/(44500 L))`.*

*Proof.* Identical Bernstein computation to imported Lemma 4.4 of
x10-cand3rest, with `h` absent: `(I-VAR)` gives
`Var(F_{g_coll}) <= 500L` per read; `0 <= F <= L` and
`0 <= E F <= L` give `|F - E F| <= L`; Bernstein at `δ = 3/10` has
exponent `(9/100)n/(2(500L + L/10)) = (9/100020)(n/L) >= n/(44500L)`
since `9*44500 = 400500 >= 100020`. `[]`

**Lemma 2.4 (work; proved here).** *`out_coll` and `check_coll`
(Section 4) are deterministic and worst-case `O(nL)` word-RAM for
`n >= 1`, `O(nL + L)` on every input.*

*Proof.* Gate and front end are `O(nL)` by (I-C3)/(I-FE). The peak
step is `B0 = 2000` scans, `O(nL)`. The candidate geometry is `O(L)`.
Step 4 is one scan computing one `F` value per read, `O(nL)`. All
arithmetic is exact integer arithmetic on `O(log(nL))`-bit integers
(the `216000` factor is an absolute constant). At `n = 0` the gate
abstains after `O(L)` geometry, as in imported Lemma 5.1. `[]`

`check_coll(g, payload, reads, L; u)` mirrors steps 2–4: caps first
(`L > L1`, `|g| = L`, `g` `A`-else three-`C` with sorted gaps
`(x,x,L-2x)`, `1001 <= x <= B0`, `L > 2x+B0`, payload length `<= L`,
reject at `n = 0` before division); recompute `Dhat` by the same
(I-FE) run at exponent `u+2` and require `expand(payload) = Dhat` and
`D(g) = Dhat`; recompute `Pk`, require `Pk = {x}`; require the integer
`F` test. Determinism and `O(nL)` work follow as in Lemma 2.4.

## 3. Letter relabelling

For a permutation `π` of `{A,C,G,T}` and a word `S`, `πS` is the
letterwise image; `πY` likewise for reads. Let `π_G, π_T` swap `A`
with `G`, resp. `T`, fixing `C` and the remaining letter.

**Lemma 3.1 (exact equivariance; proved here).** *For every letter
permutation `π`, every truth `S` of length `h` and every read `y`,
`q_{πS}(πy) = q_S(y)`. Consequently the law of `πY_1..πY_n` under `S`
equals the law of `Y_1..Y_n` under `πS`.*

*Proof.* `K(a,b)` depends only on whether `a = b`
(`K(a,a) = 19/20`, else `1/60`), so `K(πa, πb) = K(a,b)`.
`q_{πS}(πy) = (1/h)Σ_r Π_j K((πS)_{r+j}, (πy)_j)
= (1/h)Σ_r Π_j K(π S_{r+j}, π y_j) = (1/h)Σ_r Π_j K(S_{r+j}, y_j)
= q_S(y)`. Verifier [R] checks this exhaustively at `L = 3` in integer
numerators (all `S, y`, all 24 permutations). `[]`

**Lemma 3.2 (membership preserved; proved here).** *If `S in C_506`
then `πS in C_506` (same length), and `π` induces a bijection between
rotation classes. In particular `S` is primitive iff `πS` is, and the
singleton own-length fibre property is preserved.*

*Proof.* A rotation fixes `πS` iff it fixes `S` (`π` injective
letterwise, applied positionwise). The length-`|S|` window multiset
of `πS` is the `π`-image of that of `S`; `π` bijects length-`|S|`
words, rotation classes, and fibres, so singleton-ness is preserved.
`[]`

**Lemma 3.3 (which words permute to `A`-else; proved here).**
*For `S` with exactly three `C`'s, there exists a letter permutation
`π` with `πS` an `A`-else three-`C` word iff the letters present in
`S` are contained in a two-letter set containing `C`. For `S in N`
(not `A`-else) this holds iff `S in N_bin`.*

*Proof.* (⇒) If `πS` uses only `{A,C}`, the letters present in `S`
lie in `π^{-1}{A,C}`, a two-element set; it contains `C` since `S`
has `C`'s. (⇐) If present letters are `{C,b}`: if `b = A`, `π = id`
works; if `b in {G,T}`, `π_b` (swap `A↔b`) maps `S` into `{A,C}^L`
keeping its three `C`'s (because `π_b(C) = C`). For `S in N` we have
`S notin {A,C}^L`, so `{C,A}` is excluded and `b in {G,T}` with no
other letter present, i.e. `S in {C,b}^L`: `S in N_bin`. Verifier [R]
checks the exhaustive classification at `L = 6`. `[]`

Note `Pk(π_b S) = Pk(S)` (the `C`-positions are unchanged), primitivity
of the `C`-gap triple is unchanged, and `π_b S in H_S` iff `L <= L1`,
`π_b S in H_A` iff `L > L1` and `|Pk| >= 2`, `π_b S in R_collapse`
iff `S` has collapse `C`-gaps. Hence Theorem B's transfer holds
exactly on `N_bin^good`.

## 4. The combined branch `out_c3ext`

Input `n, L, reads`, integer `u >= 3`; it knows neither `h` nor `B`.

1. **Size gate.** If `n < N_ext(L,u) := N_A(L,u+3)
   = ceil(2*10^5 L(u+3+ln_hi L)) + 1`: abstain.
2. **Variants.** For `ρ in {id, π_G, π_T}` in this order, rename every
   read letter by `ρ` (`O(nL)` scan), run `out_c3` at exponent `u+3`
   on the renamed reads, with the collapse sub-mode of Section 2.2
   attempted at exponent `u+3` whenever the mode-`P` peak computation
   returns `|Pk| = 1` (the R2 gate of `out_c3` itself abstains at
   `|Pk| = 1`; the collapse sub-mode uses the same front end and peak
   scan: `out_c3` is replaced by `out_c3 + out_coll`; in mode `S`,
   `L <= L1`, only `out_c3` runs). If a variant emits, rename
   its candidate back by `ρ^{-1} = ρ` and emit `(g, payload)` with
   payload tag `ρ` (and sub-tag orig/collapse); stop.
3. Otherwise abstain.

`check_c3ext(g, payload, reads, L; u)` reads the tag `ρ`, renames the
reads and `g` by `ρ`, and applies `check_c3` (orig sub-tag) or
`check_coll` (collapse sub-tag) at exponent `u+3` to the renamed
objects, with the caps of the respective verifier applied first.
Acceptance certifies only the tagged sub-verifier's items (Definition
V); soundness is Theorem C.

**Lemma 4.1 (work; proved here).** *`out_c3ext` and `check_c3ext` are
deterministic and worst-case `O(nL)` word-RAM for `n >= 1`, and
`O(nL + L)` on every input.*

*Proof.* Three variants, each one renaming scan `O(nL)` plus one
`out_c3` run `O(nL)` (imported Lemma 5.1) plus at most one extra
`F`-scan `O(nL)` for the collapse sub-mode; the constant factor is
absolute (≤ 12 times the imported constant set). The verifier is one
renaming scan plus one sub-verifier run. At `n = 0` the gate abstains
after `O(L)` geometry, as in the imported lemma. All comparisons are
exact integer comparisons (imported forms plus
`216000*Fsum >= n(L+84120)`). `[]`

## 5. Theorem proofs

**Theorem A (collapse mode).** *Stated in Section 0.1.*

*Proof (completeness).* Let `S in R_collapse`, so `|Pk(S)| = {x}`
(Lemma 2.1), `n >= N_A(L,u+3) >= 2*10^5 L(u+3+ln L)`. Three events:
front end at exponent `u+5` (fails `<= 2^{-(u+5)}`:
`2*10^5(u+3+ln L) >= 14000(u+5+ln L)`, difference
`186000(u+ln L) + 530000 > 0`, verifier [B]); peak event
(imported (I-LAG) union over `B0` lags: computed `Pk = {x}` except
with probability `<= 4000 exp(-(6/235)(n/L)) <= 2^{-(u+5)}`, since
`(6/235)*2*10^5*(u+3) >= (u+5)ln2 + ln4000` at `u = 3` with positive
slope, using `ln L >= 0`, `ln 2 < 7/10`, `ln 4000 < 9` — verifier [B]
with certified brackets); `F`-test (Lemma 2.3:
`2 exp(-n/(44500L)) <= 2^{-(u+5)}` at this scale — verifier [B]).
On all three, `g_coll` is a rotation of `S`, `D(g_coll) = D(S) =
Dhat`, and `Fbar >= T(L)`: indeed
`E[F] >= common + d0^3` (Lemma 2.2), so
`E[F] - T(L) >= d0^3 - 6y0d0^2 - 3/10 = 23/54 > 3/10`, and
`|Fbar - E F| < 3/10` therefore implies `Fbar > T(L)`. Total failure
`<= 3*2^{-(u+5)}`. Scale: `N_A(L,u+3) <= 8*10^13 N*(B,L,2^-u)` is
proved under Theorem C below (the same bound covers `out_coll`'s
gate). `[]`

*Proof (slice soundness).* Let `n >= 10^27 N*(L,L,2^-u) >=
1.2*10^18 L(u+ln L)` (using (I-X5): `10^27 * 10^-8 = 10^19 >=
1.2*10^18`; the displayed `10^27` dominates the `1.2*10^18` scale used
in verifier [B]). Let `E_FE` be `Dhat = D(S)` (fails
`<= 2^{-(u+5)}` at this scale, verifier [B]) and `E_Pk` the peak event
for truths with `|C_S| = 3` (fails `<= 2^{-(u+5)}`, verifier [B]; the
`|C_S| = 3` restriction is the imported repaired case split of
x10-cand3rest Theorem 6.3: if `|C_S| != 3`, acceptance on `E_FE` is
impossible by `9|C_S| = 9|C_g| = 27`). Suppose `check_coll` accepts on
`E_FE ∩ E_Pk`. Then `D(g_coll) = D(S)` with `g_coll` `A`-else forces
`S` `A`-else (imported support argument: every position lies in a
`9`-window, `L > L1 >= 9`), so `S in C_506^AC` (primitive by the truth
class `C_506`), and `|C_S| = 3` by the `9`-mer count
identity; hence imported Corollary 4.2 and Lemma 4.3 apply and either
`S` is a rotation of `g_coll` (not bad) or `N_3(g_coll) = 0`, in which case
`E[F] <= μ0(L)` (Lemma 2.2) and acceptance `Fbar >= T(L) =
μ0(L) + 3/10` is a deviation `>= 3/10`, probability
`<= 2 exp(-n/(44500L)) <= 2^{-(u+5)}` at this scale (Lemma 2.3,
verifier [B]). Total `<= 3*2^{-(u+5)}`. `[]`

**Theorem B (relabelling transfer).** *Stated in Section 0.1.*

*Proof.* Let `S in N_bin^good` with letter `b`, `ρ = π_b`. By
Lemmas 3.1–3.3, `ρS ∈ H_S ∪ H_A ∪ R_collapse` (same `C`-positions,
hence same `Pk` and gap case), `ρS ∈ C_506`, and the renamed reads
`ρY` have exactly the law of reads from `ρS`. The `ρ`-variant of
`out_c3ext` is `out_c3` (+ collapse sub-mode) at exponent `u+3` on
`ρY`; by imported Theorems 6.1/6.2 and Theorem A (completeness part)
it returns a verified rotation of `ρS` with probability
`>= 1 - 2^{-(u+3)}` at `n >= N_A(L,u+3) = N_ext(L,u)`. Renaming back
by `ρ` (Lemma 3.1 applied to the candidate word) gives a rotation of
`S`, and `check_c3ext` accepts by construction. In the combined branch
`out_c3ext`, earlier variants are charged separately in Theorem C's
completeness proof; the transfer above is for the single `ρ` run. `[]`

**Theorem C (combined branch).** *Stated in Section 0.1.*

*Proof (completeness).* Let `S in H_ext`. The designated variant is
`ρ = id` if `S` is `A`-else, else `ρ = π_b` for its letter `b`
(Lemma 3.3, Theorem B). By imported Theorems 6.1/6.2 at exponent
`u+3` (for `H_S ∪ H_A`) or Theorem A (for `R_collapse`), the designated
variant succeeds with probability `>= 1 - 2^{-(u+3)}` at
`n >= N_ext(L,u)`, and later variants cannot interfere (the procedure
stops at the first verified output).

Earlier variants can emit first, so add the interference term. If
`ρ = id` there is none. If `ρ = π_b`, an earlier variant
`ρ' in {id, π_G}` emits only a `check_c3`/`check_coll`-accepted output,
which requires `D(g) = Dhat` for an `A`-else `g` (Definition V).
On `ρ'`'s front-end event `E_FE(ρ')` (`Dhat = D(ρ'S)`, failure
`<= 2^{-(u+5)}` at this scale since
`2·10^5(u+3+ln L) >= 14000(u+5+ln L)`, Section 5), `Dhat` is the
spectrum of the renamed truth `ρ'S`. Every earlier `ρ'` leaves a
designated `π_b` truth non-`A`-else: `id` does; and for `b = T`
(`b = G` has `π_G` designated, so only `id` is earlier) `π_G` fixes both
letters of a `{C,T}` word. A non-`A`-else truth has a letter outside
`{A,C}`, and every `9`-window covering that position (`L >= 9`)
contains it, so its spectrum has a non-`{A,C}`-supported `9`-mer; every
`A`-else word's spectrum is `{A,C}`-supported. Acceptance is therefore
impossible on `E_FE(ρ')`. Hence interference `<= 2·2^{-(u+5)}` and total
failure `<= 2^{-(u+3)} + 2·2^{-(u+5)} = (6/32)2^-u <= 2^-u`.
Scale: `ln_hi L <= ln L + 1` (imported), so
`N_ext(L,u) <= 2*10^5 L(u+4+ln L) + 2
= 2*10^5 L(u+ln L) + 8*10^5 L + 2`. The middle inequality
`<= 8*10^5 L(u+ln L)` is exactly `8*10^5 L + 2 <= 6*10^5 L(u+ln L)`:
`L >= 2` gives `8*10^5 L + 2 <= 800001 L`, and
`u+ln L >= 3+ln 2 > 369/100` (`u >= 3`, `ln 2 > 69/100`,
verifier [B]) gives `6*10^5 L(u+ln L) >= 2214000 L`, so the
inequality is strict with room to spare (verifier [A]); hence
`N_ext <= 8*10^5 L(u+ln L) <= 8*10^13 N*(L,L,2^-u) <= 8*10^13
N*(B,L,2^-u)` by (I-X5) (lower bound `10^-8`, monotonicity in `B`)
and verifier [A] (`8*10^5 * 10^8 = 8*10^13`). `[]`

*Proof (slice soundness).* Let `n >= C0_ext N*(L,L,2^-u)`,
`C0_ext = 1.2*10^26`. For the orig sub-mode of each variant, imported
Theorem 6.3 at exponent `u+3` applies once
`n >= 4*10^13 N*(L,L,2^{-(u+3)})`: indeed by (I-NUP),
`N*(L,L,2^{-(u+3)}) <= 15000 L(u+3+ln L) <= 30000 L(u+ln L)`
(ratio `<= 2` since `u+ln L >= 3`, verifier [B]), while by (I-X5),
`C0_ext N*(L,L,2^-u) >= 1.2*10^18 L(u+ln L)
>= 4*10^13 * 30000 L(u+ln L)` (verifier [A]:
`4*10^13 * 3*10^12 = 1.2*10^26` with `3*10^12 = 15000*2/10^-8`).
The variant's wrong-verified probability is therefore
`<= 2^{-(u+3)}` for the orig sub-mode. For the collapse sub-mode,
Theorem A soundness at exponent `u` gives `<= 3*2^{-(u+5)}` already at
`n >= 10^27 N*(L,L,2^-u)`; since `C0_ext = 1.2*10^26 < 10^27`, rerun
its proof at the present scale directly: `n >= 1.2*10^18 L(u+ln L)`
dominates every `u+5` exponent requirement (verifier [B]: front end,
peak, `F`-test at the `1.2*10^18` scale), giving the same
`<= 3*2^{-(u+5)}` bound. (The `10^27` in Theorem A's statement is
thus a crude sufficient constant; `1.2*10^18 L(u+ln L)`, implied by
`n >= C0_ext N*`, is the operative scale.) Renaming soundness: a
wrong verified output of variant `ρ` renames to a wrong verified
output for the truth `ρS ∈ C_506` (Lemmas 3.1–3.2; `ρ` bijects
rotation classes), so the bound applies. Union over 3 variants and
2 sub-modes: `3*2^{-(u+3)} + 3*3*2^{-(u+5)} = (3/8 + 9/32)2^-u
= (21/32)2^-u <= 2^-u` (verifier [A]). `[]`

**Corollary 6.1 (exactly what is closed; proved here).** `out_c3ext`
is `(P-complete)` on `H_ext` and slice `(P-sound)` at `B = L` with
completeness constant `8*10^13` and soundness constant
`C0_ext = 1.2*10^26`. The completeness promise is now
`H_S ∪ H_A ∪ R_collapse ∪ N_bin^good`; the open completeness set
among three-`C` truths is `R_rem ∪ N_rem`.

## 6. The exact remaining open set and the four cases

**Theorem 6.2 (partition; proved here).** *The six classes `H_S`,
`H_A`, `R_collapse`, `R_rem`, `N_bin^good`, `N_rem` are pairwise
disjoint and cover every three-`C` truth in `C_506(L)`.*

*Proof.* By letter content: `A`-else truths split by `L <= L1`
(`H_S`), `L > L1` and `|Pk| >= 2` (`H_A`), `L > L1` and `|Pk| <= 1`
(`R = R_collapse ⊎ R_rem` by Lemma 2.1). Non-`A`-else truths are
`N`; by Lemma 3.3 those permutable to `A`-else are exactly `N_bin`,
split by the `Pk`/collapse/`L` conditions (which are `C`-position
conditions, identical for `π_b S`) into `N_bin^good` and its complement
in `N_bin`; the complement together with `N \ N_bin` is `N_rem`.
Disjointness is immediate from the defining predicates (letter
content, `L`, `|Pk|`, collapse form). Verifier [S] checks the
`C`-gap classification on sweeps. `[]`

Case update (inside the `A`-else class, x10-cand3rest Corollary 7.1):
(i) equal bounded gaps `a = b <= 1000`: closed for every `L`
(unchanged; `R_collapse` has `x > 1000`, disjoint). (ii) a gap
`<= 8`: closed for `L <= 5000`; for `L > 5000` closed unless
`|Pk| <= 1`, exact remainder `R_ii = {S in R_rem : some gap <= 8}`
(unchanged, since `R_collapse` gaps exceed `1000`). (iii) two or more
gaps `> 1000`: closed for `L <= 5000`; for `L > 5000` closed unless
`|Pk| <= 1`; the collapse subfamily `(x,x,L-2x)`, `1000 < x <= 2000`,
is now closed by Theorem A, leaving exact remainder `R_rem`.
(iv) `L <= 5000`: closed for every `A`-else three-`C` word
(unchanged). In `N`: the binary subfamily `N_bin^good` is closed by
Theorem B (all four `C`-gap cases above, with `Pk` read from
`C`-positions); every other `N` truth (`N_rem`) remains open at every
`L`, including `L <= 5000`.

**Remark 6.3 (`R0` has no bounded anchor; proved here).** For
`S in R0`, `Pk(S) = ∅`: no directed distance lies in `[1,B0]`. For any
fixed anchor lag `x0 <= B0` and any `a`, the triple statistic with
offsets `{0,x0,x0+a}` has `N_3 = 0` (an anchor would exhibit `x0` as
a directed distance), so its mean has no `d0^3` spike — only pair
bumps `y0 d0^2 P(g) <= 6y0d0^2`. Any anchored method must therefore
search over `Θ(L)` anchor lags before it can spike, which is the
two-dimensional convolution already recorded as open in
x10-cand3rest §8. `R0` is included in `R_rem` for this reason; no
separate obstruction theorem for `R0` beyond this anchor absence is
claimed.

## 7. Obstructions for the failed routes

All of Section 7 is at the operating slice `u = 3` (`δ = 1/8`):
failure there (`success < 7/8`) refutes `(P-complete)`, which requires
every `u >= 3`. Sample sizes are `n0 = ceil(C_s L(3 + ln L))` with the
fixed budget constant `C_s >= 1`. Since `C_s L(3 + ln L) >= 3L >= 6`,
`n0 <= (4/3) C_s L(3 + ln L)`: the ceiling only helps the estimator
(more samples) and multiplies the ratio bounds below by at most
`√(4/3)`, absorbed by the factor `4` in the threshold checks
(verifier [V]). `ln L <= 2√L` for `L >= 1` (from `ln t <= t-1` at
`t = √L`) is used repeatedly.

### 7.1 Relabelling beyond `N_bin` (Theorem D)

Lemma 3.3 already shows no letter permutation maps any
`S in N \ N_bin` to an `A`-else word: such `S` uses at least three
letter types (either `A` together with `G` or `T`, or both `G` and
`T`), while a permutation image inside `{A,C}` uses a preimage of
size two. It remains to dispose of the many-to-one map
`f` (`f(C) = C`, `f(A) = f(G) = f(T) = A`) applied to reads. The
`C`-indicator `1[f(Y) = C] = 1[Y = C]` is preserved, with
`P(Y = C | clean a) = 19/20` if `a = C`, else `1/60`; so all
`C`-only statistics (`P_d`, `F_g`) see the same law as for the
`A`-else word `f∘S`. But the induced binary channel is *not* the
`1/20` symmetric channel on `{A,C}`: `P(f(Y) = C | a = C) = 19/20`,
`P(f(Y) = A | a = C) = 1/20`, `P(f(Y) = C | a ≠ C) = 1/60`,
`P(f(Y) = A | a ≠ C) = 59/60 ≠ 19/20` (verifier [R]). An estimator
proved for the symmetric channel therefore does not transfer, and
the two places where `A`-else is load-bearing in x10-cand3rest fail
concretely without it: at `L = 6000`, `C`-set `{0,2000,4000}` with
one `G` at position `1` (rest `A`) is primitive (rotations by
`2000, 4000` move the `G`), has gaps `(2000,2000,2000)` and
`Pk = {2000}`, but the equilateral `A`-else candidate `g` has
`P(g) = 9 > 6` and `N_3(g) = 3` although `g` is not a rotation of
`S` (verifier [R]). The tournament margins of x10-cand3rest
Corollary 4.2/Lemma 4.3 are therefore unavailable on `N \ N_bin`,
and the front-end separates them (`D(S)` contains a `G`-mer,
`D(g)` is supported on `{A,C}`-mers). This obstructs the
relabelling/`C`-indicator route only; reconstruction of the filler
letters on `N_rem` by a genuinely different `O(nL)` method is not
ruled out (Section 8).

### 7.2 Bounded-anchor pair voting on `R1` (Theorem E)

**Class `V_x(K)`.** The anchor lag `x` is given gratis. For each read
`y` independently, `K` pairs `(T,Pos)` are drawn uniformly and
independently from `Z_L²` (estimator coins). A pair *votes* for lag
`a` if `y_T = y_{T+x} = y_{T+x+a} = C` (with `Pos = T+x+a`); write
`Cnt(a)` for the total votes over all reads and pairs. The output is
the argmax lag (ties abstain). `1 <= K <= c1 L` with `c1 >= 1` fixed;
`n = n0 = ceil(C_s L(3 + ln L))`. Work is `O(nK) = O(nL)` (each pair touches
three read positions). A correct output for the truth below requires
`Cnt(a*) > Cnt(a')` for the mirror lag `a'`; we bound that event.

Fix `x = 9`, `a0 = 3000`, `L > 6009`, `c0 = L - 3009 > 3000`
(`L >= L0_vote` below is astronomically larger). Truths
`S = (9,3000,c0)` (offsets `{0,9,3009}`) and its mirror
`S' = (9,c0,3000)` (offsets `{0,9,9+c0}`), both in `R1` (verifier
[C] sweep pattern). For candidate offsets `{0,9,9+a}` write `F_a`
for the triple count; imported Lemma 4.1 gives
`E[F_a] = common + y0 d0^2 P_a + d0^3 N_3(a)` with
`common = L y0^3 + 9 y0^2 d0`, `0 <= P_a <= 6` (imported Corollary
4.2, `A`-else truth), `N_3(3000) = 1` under `S` and `0` at the mirror
lag (imported Lemma 4.3; the two cyclic orders are distinct since
`9, 3000, c0` are pairwise distinct). Hence, under `S`,
`Δ := E[F_{3000}] - E[F_{c0}] ∈ [d0^3 - 6y0d0^2, d0^3 + 6y0d0^2]
= [98/135, 3038/3375]` (verifier [A]), and symmetrically under `S'`
with lags swapped. Let `D = Cnt(3000) - Cnt(c0)` under `S` (mirror
case identical). Per pair, `ξ ∈ {-1,0,1}` with
`P(ξ = ±1 | read) = F_{3000}/L² resp. F_{c0}/L²`. Condition on the
reads `Y`; write `μ(Y) = E[D|Y] = (K/L²)Σ_r ΔF_r` and
`σ²(Y) = Var(D|Y)`.

Good events over `Y` (each with failure `<= 1/16` for
`L >= L0_vote(C_s,c1)`):

- `G1`: `|Fbar_{3000} - Fbar_{c0} - Δ| < 3/10`. Imported Lemma 4.4
  (`Var(F_a - F_{a'}) <= 2000L` by (I-VAR)) gives failure
  `<= 2exp(-n0/(44500L)) <= 1/16` since
  `n0/(44500L) = C_s(3+ln L)/44500 >= ln 32` (because
  `C_s(3+ln L) >= 1769472000` on `L >= L0_vote` and `ln 32 < 4`
  by `e^4 > 32`, verifier [B]; `1769472000/44500 > 4`).
- `G2a`: `Σ_r (F_{3000}+F_{c0})(Y_r) >= n0 m2/2` where
  `m2 = E[F+F'] >= L/108000` (each mean `>= L y0^3` by the imported
  formula, all terms nonnegative). Chebyshev with
  `Var(F+F') <= 2000L`: failure
  `<= (2000L/n0)/(m2²/4) <= 8000·108000²/(n0 L) <= 1/16` for
  `n0 L >= 16·8000·108000²`, which holds since
  `n0 L >= 3L²` and `L >= 2·10^8` (verifier [V]: `3(2·10^8)² >=
  16·8000·108000²`; our `L0_vote` is far larger).
- `G2b`: `Σ_r (ΔF_r)² <= 64 n0 E[(ΔF)²]`. Markov:
  failure `<= 1/64`. Here `E[(ΔF)²] <= 2000L + 1 <= 2001L`
  (`Var(ΔF) <= 2000L`, `(EΔF)² <= 1` since `Δ <= 3038/3375 < 1`).

On `G1 ∩ G2a ∩ G2b` (probability `>= 13/16`):

- `σ²(Y) = KΣ(p+p') - KΣ(p-p')² >= n0K/(216000L) - 64·2001 n0K/L³
  >= n0K/(432000L)`, using `p+p' = (F+F')/L²`, `G2a`, and
  `64·2001·216000/L² <= 1/2`, because `L >= 4·10^16` on
  `L >= L0_vote` (so `L² >= 1.6·10^33 >> 2·64·2001·216000`).
  In particular `σ(Y) >= 64` since
  `n0K/L >= C_s(3+ln L) >= 1769472000 = 432000·4096` (verifier [A];
  `K >= 1`).
- `μ(Y) <= (5/4)n0K/L²` (on `G1`: `Fbar` difference
  `<= 3038/3375 + 3/10 = 8101/6750 <= 5/4`).
- Ratio: `μ(Y)/σ(Y) <= (5/4)√432000·√(n0K/L)/L
  <= 823√((4/3)C_s c1(3+ln L)/L) <= 823√(4C_s c1)/L^{1/4} <= 1/8`
  for `L >= 4·10^16 (C_s c1)²` (using
  `n0K/L <= (4/3)C_s c1 L(3+ln L)` from the ceiling,
  `ln L <= 2√L`, `(3+ln L) <= 3√L` for `L >= 9`; verifier [A]/[V]:
  `√432000 <= 658`, `(6584²·4)² <= (2·10^8)²`).

Conditional Berry–Esseen (standard theorem of Section 1, constant
`<= 1`): given `Y`, `D - μ(Y)` is a sum of `n0K` independent centred
variables bounded by `2` in absolute value with
`E|ξ-μ_r|³ <= 2Var(ξ)` summands, so
`P(D <= 0 | Y) >= Φ(-μ(Y)/σ(Y)) - 2/σ(Y) >= Φ(-1/8) - 1/32
>= 13/32` (using `Φ(-1/8) >= 1/2 - 1/16 = 7/16` since the normal
density is `<= 1/√(2π) < 1/2`). Unconditioning,
`P_S(D <= 0) >= (13/16)(13/32) = 169/512`. The mirror lag argument
under `S'` is identical. An argmax output equal to the truth
requires `D > 0`, so success `<= 343/512 < 7/8` on each of `S, S'`.
∎ (Theorem E)

Scope: fixed `K` per read (nonadaptive in the read values), anchor
given gratis, `u = 3`. Adaptive pair counts, data-dependent anchor
choice, or exact-profile methods (FFT) are outside the class.

### 7.3 Two-block aggregation (Theorem F)

**Class `BLOCK2`.** `L = 2s+1` odd, `s >= 10`. Lags `1..L-1` split into
`J1 = {1..s}`, `J2 = {s+1..2s}`. Per read and block,
`S_J(y) = Σ_{a∈J} F_a(y)`, computed in `O(L)` per read by prefix sums
of the `C`-indicator (`S_J = Σ_t u_t W_J(t+x)` with `u`, `W` as in
Section 7.2; here `x = 9` given gratis as in Theorem E). Both blocks
have `s` lags, so the "larger-normalised block" of Section 0.2 and the
"block with larger mean" are the same rule: with `D_r = S_{J1} - S_{J2}`
per read and `Dbar = (1/n0)Σ_r D_r`, output `J1` if `Dbar > 0`, `J2` if
`Dbar < 0`, and abstain at `0`. `n = n0 = ceil(C_s L(3+ln L))`.
Work `O(nL)`.

Same mirror pair `S, S'` with `3000 ∈ J1` (`s > 3000`) and
`c0 = L-3009 ∈ J2`.

**Mean, corrected pair sum and the degenerate lag (repair R-F).**
Imported Lemma 4.1 summed over a block gives, for a block `J`,
`E[S_J] = s·common + y0d0²(s·N_pair(9) + Σ_{a∈J}[N_pair(a) +
N_pair(9+a)]) + d0³·(1 if the spike is in J else 0)` with
`common = L y0³ + 9 y0² d0`. The unshifted sum is
`Σ_{a∈J} N_pair(a) <= Σ_{a≠0} N_pair(a) = 6` (the six directed pairs of
the three `C`'s). The shifted sum is **not** bounded by `6`: for `s >= 9`
the lag `a = L-9` lies in `J2` and `9+a ≡ 0`, so `N_pair(0) = 3`
appears; a valid crude bound is `Σ_{a∈J} N_pair(9+a) <=
Σ_d N_pair(d) = 9`. Hence under `S`, in formula world,
`Δ1^formula := E[D_r] ∈ [d0³ - 15y0d0², d0³ + 12y0d0²]
= [2009/3375, 3332/3375]` (verifier [A]): the lower end moves from
`2156/3375` (constant `12`) to `2009/3375` (constant `15`), the upper
end `3332/3375` is retained: the shifted sum over all lags is `8`, and
the degenerate lag's `3` lies in `J2` with sign `-`, so the block
difference is at most `d0³ + (6+2)y0d0² = d0³ + 8y0d0² <= d0³ + 12y0d0²`
(not tight). It is negated under `S'`.

The formula is not even the literal mean: for `a = L-9` the three
offsets are `{0,9,0}`, not distinct, so imported Lemma 4.1 does not
apply. Literally `F_{L-9}(y) = #{t : y_t = y_{t+9} = C} = P_9(y)`,
whose mean by (I-LAG) is `L y0² + 6y0d0 + d0² N_pair(9)
= L y0² + 6y0d0 + d0²` (both mirror truths have `N_pair(9) = 1`),
whereas the block bookkeeping charged it the distinct-offset value
`L y0³ + 9y0²d0 + 5y0d0²` (pair count
`N_pair(9) + N_pair(0) + N_pair(L-9) = 5`). The exact difference is

`D_a = (L y0² + 6y0d0 + d0²) - (L y0³ + 9y0²d0 + 5y0d0²)
= 59L/216000 + 24017/27000 > 0`

(verifier [A]). Since `a ∈ J2` enters with sign `-`,
`Δ1^lit = Δ1^formula - D_a <= 3332/3375 - D_a <= -57L/216000` for
`L >= 202692` (verifier [A]), under both truths. The literal block mean
is therefore negative of order `L` under both, the output is `J2` with
high probability under both, and the earlier symmetric claim
("error `>= 13/32` on each member") is false as stated.

**Auxiliary variance lower bound (proved here; correct, but not used
by the repaired proof).** Condition on the rotation
`r`; the read indicators are then independent Bernoulli
`p_i ∈ {1/60, 19/20}`. For a multilinear function of independent
Bernoullis, `Var = Σ_{S≠∅} c_S² Π_{i∈S} p_i(1-p_i)` over its
`{0,1}`-expansion (orthogonality of centred monomials). `D_r`
expands into signed terms `y_t y_{t+9} y_{t+9+a}`
(`a ∈ J1 ∪ J2`, sign `+`/`-` by block), plus at most `L` degenerate
terms (`a = L-9`, repeated index, degree 2). Distinct-index terms
have distinct triples `{t,t+9,t+9+a}` except for the at most `L`
arithmetic-progression triples `{t,t+9,t+18}` (two representations
force an arithmetic progression with difference `9`: the two forward
distance-`9` pairs in a 3-set must share an element, whence the
third point is forced). Excluding degenerate and progression terms
leaves at least `2Ls - 3L >= Ls` triples (`s >= 3`) with coefficient
`±1`, each contributing at least `(59/3600)³ >= (1/64)³` since
`min p(1-p) = 59/3600 >= 1/64` (verifier [A]). Thus
`Var(D_r | r) >= Ls/262144`, and unconditionally
`Var(D_r) >= Ls/262144`.

**Block-mean bound (proved here).** `|E[D_r|r]| <= s`: expand the
`C`-indicator in `y0 + d0·1_C`. The empty terms cancel between the two
equal-size blocks except for the degenerate lag's defect
`L(y0²-y0³) = 59L/216000 <= s`; one-hit terms contribute at most
`9s·y0²d0 <= 0.008s`, two-hit at most `9s·y0d0² <= 0.14s`, three-hit
at most `9d0³` pairs `<= 8` since `t` and `a` are each determined by a
choice of true `C`'s — total `<= 0.15s + 8 <= s` for `s >= 10`. Hence
`Var(E[D_r|r]) <= s²`.

**Lemma F1 (ANOVA variance upper bound; proved here).** *Let
`L = 2s+1 >= 21`, `J1, J2` as in `BLOCK2`, and let `D_r` be one read's
block difference from a truth of length `L` with at most three `C`'s.
Then `Var(D_r | r) <= 9Ls` for every rotation `r`, and
`Var(D_r) <= 10Ls`.*

*Proof.* Condition on `r` and write `u_t = 1[y_t = C]` for `t ∈ Z_L`;
the `u_t` are independent Bernoulli with `p_t = 19/20` if truth
position `r+t` is `C` and `1/60` otherwise. With
`ξ_t = u_t - p_t` and `v_t = p_t(1-p_t) <= 19/400`, expand `D_r` in
centred monomials, `D_r = Σ_S c_S Π_{i∈S} ξ_i`; by orthogonality
`Var(D_r | r) = Σ_{S≠∅} c_S² Π_{i∈S} v_i`. Each lag term is
`σ_a u_t u_{t+9} u_{t+9+a}` (`σ_a = +1` on `J1`, `-1` on `J2`), a pair
for `a = L-9`; there are `2sL` terms.

*Degree 3.* A triple `T` gets one contribution per representation
`T = {t,t+9,t+9+a}` with `a ≠ L-9`. A representation is determined by a
forward distance-`9` pair of `T` together with its third point, so `T`
has at most three (two unless `27 ≡ 0 mod L`, i.e. `L = 27`). Hence
`|c_T| <= 3` and there are at most `2sL` triples:
`Σ_{|S|=3} c_S² Πv <= 2sL·9·(19/400)³ = 18Ls(19/400)³`.

*Degree 2.* Fix a pair `{i,j}`. If `j-i ∉ {9,-9}` it lies in at most two
triples (the roles in which the pair does not contain the anchor `t`),
so `|c_{ij}| <= 2·(19/20)`. If `j-i = 9` it lies in the `2s` triples with
roles `(t,t+9)`, in one further triple (role `(t+9,t+9+a)` with `a = 9`),
and in the degenerate term, so
`|c_{ij}| <= |Σ_{a∈J1} p_{j+a} - Σ_{a∈J2} p_{j+a}| + 2·(19/20)
<= 3d0 + 2·(19/20) < 6`: the two sums have `s` terms each, their
`y0` parts cancel, and only the three `C` positions survive, each with
weight at most `d0`. There are at most `3·2sL = 6sL` distinct pairs:
`Σ_{|S|=2} <= 6Ls·36·(19/400)²`.

*Degree 1.* Fix `i`. Triples containing `i` split by role. As anchor
`t` the other factors give `p_{i+9}·Σ_a σ_a p_{i+9+a}`, of absolute
value `<= (19/20)·3d0`; as `t+9` the same bound. As `t+9+a` the sum
`Σ_a σ_a p_{i-9-a} p_{i-a}` has cancelling `y0²` parts and is
`<= 6·(19/20)²`. The degenerate term adds `2·(19/20)`. Hence
`|c_i| <= 2·(19/20)(14/5) + 6·(19/20)² + 2·(19/20) = 12.635 <= 13`
and `Σ_{|S|=1} <= L·169·(19/400)`.

Summing,
`Var(D_r|r) <= 169(19/400)L + 216(19/400)²Ls + 18(19/400)³Ls <= 9Ls`
(verifier [A]; `s >= 1`). Finally
`Var(D_r) = E[Var(D_r|r)] + Var(E[D_r|r]) <= 9Ls + s² <= 10Ls` by the
block-mean bound and `s² <= Ls`. ∎

**Withdrawn route (fourth moment/Berry–Esseen).** The earlier
fourth-moment argument is not valid as written: it centred the terms
given `r` but used the unconditional shift `Δ1`, and the
two-disjoint-pairs step bounding ordered two-pair tuples by
`(Σ E Z_i²)²` is unjustified (it fails already for iid summands, and
needs an upper variance bound of order `Ls`, which Lemma F1 now
supplies). The repaired proof of Theorem F below uses Chebyshev
instead; no Berry–Esseen step is retained for `BLOCK2`.

**Theorem F (repaired statement).** *Stated in Section 0.2.*

*Proof.* Under `S`, `Δ1^lit <= -57L/216000` for `L >= 202692` (mean
computation above). By Lemma F1, `n0 >= 3L` and `s <= L/2`,
`Var(Dbar) = Var(D_r)/n0 <= 10Ls/(3L) <= 5L/3`. Chebyshev at the
negative mean:
`P_S[Dbar > 0] <= Var(Dbar)/(Δ1^lit)² <= (5/3)(216000/57)²/L <= 1/32`
for `L >= 10^26` (verifier [A]). Under `S` the spike is at
`3000 ∈ J1`, so a correct output is `J1`, which requires `Dbar > 0`
(abstention at `Dbar = 0` is an error too). Hence
`error >= 1 - 1/32 = 31/32`. Under `S'` the same bound gives
`P_{S'}[Dbar >= 0] <= 1/32`, and the correct output is `J2`. ∎
(Theorem F)

Scope: equal two-block partition, exact block sums, anchor gratis,
`u = 3`. Multi-block, adaptive or data-dependent partitions are outside
the class and are not covered by this obstruction.

## 8. Method observations on the remainder (no general lower bound)

- **Exact profile via FFT (context).** The full anchored profile
  `a ↦ Fbar_a` for fixed anchor `x` is one cross-correlation per
  read, computable in `O(L log L)` per read by FFT, `O(nL log L)`
  total — over the strict `O(nL)` budget by a logarithmic factor.
  Theorems E–F show the two natural `O(nL)` surrogates (subsampled
  pairs; coarse blocks) fail *within those classes* as `L → ∞` at
  fixed budget constants (E symmetrically on at least one mirror
  member; F one-sidedly on `S`, with the mirror not obstructed by the
  same bound).
  Whether some other `O(nL)` word-RAM procedure computes enough of
  the profile remains open; no convolution lower bound in the
  word-RAM model is proved or claimed here.
- **Peak-determined generators** remain obstructed exactly as in
  x10-cand3rest §8 (same `Pk` for `Θ(L)` members of `R1`, now with
  `R_collapse` removed by Theorem A through the `F`-test, not through
  the peak set alone).
- **`R0`** has no bounded anchor (Remark 6.3); resolving it needs
  either all-lag pair histograms or a two-anchor search, both
  superlinear by enumeration.
- **`N_rem`** needs filler reconstruction beyond `C`-positions.
  The exact `9`-mer spectrum is available in `O(nL)` (I-FE), and an
  Eulerian circuit spells *some* word with that spectrum in `O(L)`,
  but the `9`-mer fibre need not be a singleton (repeated `8`-mers
  branch), and `C_506` assumes only the own-length fibre. No `O(nL)`
  filler reconstruction at the `N*` scale is proved here.
- **Information vs computation.** By Corollary G the remaining
  truths are information-theoretically distinguishable at the `N*`
  scale with unrestricted computation. The open problem left by
  this note is purely the `O(nL)` computation of enough of the
  all-lag profile (for `R_rem`) and of the filler (for `N_rem`).

## 9. Finite verifier

`python3 docs/research/verify_506_x10_cand3_remainder.py` (standard
library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness).

It checks:

- [A] the exact constants: `d0^3`, `6y0d0^2`, `9y0^2d0 = 7/3000`, the
  collapse threshold `L/216000 + 701/1800` and its integer form
  `L + 84120`, both margins (`23/54`, `7/270`), the corrected block
  signal bounds (`2009/3375` with the constant `15`, `3332/3375`),
  the degenerate-lag defect `D_a = 59L/216000 + 24017/27000` and the
  literal-mean threshold `L >= 202692`, the voting signal bounds, the
  ANOVA constant `(59/3600)^3 >= (1/64)^3`, the Lemma F1 upper-bound
  constants `169·(19/400) + 216·(19/400)^2 + 18·(19/400)^3 <= 9` and
  the Chebyshev threshold `(5/3)(216000/57)^2/10^26 <= 1/32`, the
  voting `σ >= 64` constant `432000·4096 = 1769472000`, the cubic
  monotonicity form at `L = 10^5`, the combined-branch soundness
  budget `3/8 + 9/32 = 21/32 <= 1` and completeness budget
  `1/8 + 2/32 = 6/32 <= 1`,
  and the scale ratios `15000·2/10^-8 = 3·10^12`,
  `4·10^13·3·10^12 = 1.2·10^26`, `8·10^5/10^-8 = 8·10^13`;
- [B] certified `e`/`ln` brackets (`e^9 > 6000`, `e^4 > 32`, `ln 2`
  via the `atanh(1/3)` series) and the exponent inequalities for the
  collapse mode at both the completeness scale `2·10^5(u+3+ln L)`
  (front end `u+5`, peak union, `F`-test, each by value at `u = 3`
  plus positive slope) and the soundness scale `1.2·10^18(u+ln L)`;
- [C] collapse instances (`Pk = {x}`, primitivity, `N_pair(x) = 2`)
  at `L = 6000, 10000, 12345`; `Pk = {x}` for every
  `1000 < x <= 2000` at `L = 5001, 6001, 9000`; the `F1` instance
  `(1500,2500,6000)` with `N_3(g_coll) = 0` (collapse test abstains);
  and the deterministic `R1(x)` sweep at `L = 10000` (every middle
  `a` for `x ∈ {1,9,1000,1501,2000}` has `Pk = {x}`);
- [R] letter relabelling: exhaustive classification at `L = 6`
  (permutable iff present letters lie in a two-set containing `C`);
  exact read-law equivariance at `L = 3` for all words, reads and
  24 permutations in integer numerators; the `f`-channel values;
  and the equilateral counterexample at `L = 6000` (`P(g) = 9`,
  `N_3(g) = 3`, `G`-mer in `D(S)`);
- [V] voting/block threshold inequalities: `(6584²·4)² <=
  (2·10^8)²` (ceiling factor `4/3` included), the Chebyshev `(F+F')`
  threshold `3(2·10^8)² >= 16·8000·108000²`, `8/3000 <= 1/16`,
  and the probability fractions `169/512`, `343/512` against `7/8`,
  and the repaired block pair `31/32` (error on `S`) / `1/32` (error
  on the mirror `S'`);
- [S] the `C`-gap classification into `H_S/H_A/R_collapse/R_rem`
  on sweeps at `L = 6000, 10000`, with the collapse and `R1`
  instances named in the text.

Recorded output 2026-12-13 (71 checks, all passing; run time dominated
by the exhaustive `L = 3` equivariance and `L = 6` classification
blocks):

```
OK: all x10-cand3-remainder checks passed (71 checks)
```

(Full line-by-line output is reproduced by running the verifier; the
`[ok]` lines mirror blocks [A]–[S] above.)

## 10. Ledger

- **Question.** #506 milestone 2, exactly `eps = 1/20`, Goal B: close
  `R`, or `N`, or both, within the scope lock (estimator knows
  neither `h` nor `B`; `N_A <= C N*` uniformly in `B >= L`,
  `0 < delta <= 1/8`; worst-case `O(nL)`), via an anchored
  sparse-convolution/block statistic for `R` or a letter-relabelling
  reduction for `N`, with exact obstructions where a route fails.
- **Result.** `R_collapse ⊂ R` closed (singleton `F`-test mode,
  Theorem A) and `N_bin^good ⊂ N` closed (exact letter-permutation
  equivariance, Theorem B); combined branch `out_c3ext`
  `(P-complete)` on `H_S ∪ H_A ∪ R_collapse ∪ N_bin^good` with
  `N_ext <= 8·10^13 N*` and slice `(P-sound)` at `B = L` with
  `C0_ext = 1.2·10^26` (Theorem C). Exact remaining open set
  `R_rem ∪ N_rem` (`R_rem = R1 ∪ R0`). Relabelling beyond `N_bin`,
  bounded-anchor pair voting on `R1`, and two-block aggregation are
  proved obstructed for their precise method classes (Theorems D–F;
  F one-sided after repair R-F: error `>= 31/32` on `S`, at most
  `1/32` on the mirror, so the symmetric form is withdrawn);
  no information-theoretic pair obstruction exists at `B = L`
  (Corollary G). Goal A not achieved; no general lower bound claimed.
- **Epistemic class.** Research note, proofs here from imported
  audited lemmas (x10-cand3rest at its repaired scope; full-read
  `N*` upper bound audited PASS) plus one standard theorem
  (Berry–Esseen, constant `<= 1`, Section 7 only); finite verifier
  evidence for listed instances only; **independently audited, with
  repairs R-1–R-6 and R-F applied; not re-audited since**;
  no kernel check; no milestone completion.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; slice
  `B = L` for `(P-sound)` (completeness uniform in `B >= |S|` as in
  Definition P); primitive circular singleton-fibre truths; `n` iid
  uniform-start oriented reads; `N*`, Definition P/V as in
  composition3; audited imports at their audited scopes.
- **Evidence.** Sections 2–8; verifier output in Section 9 (71 exact
  checks, integers/Fraction only); `scripts/check-research-docs.py`
  passes on this branch.
- **Failed approaches.** Letter relabelling on `N \ N_bin` (no
  permutation exists; many-to-one `f` changes the channel to
  `59/60`; equilateral `C`-set breaks `P <= 6`/anchoring);
  bounded-anchor pair voting on `R1` (conditional Berry–Esseen:
  signal `Θ(√(log L/L))` of the noise at any fixed budget constants
  `(C_s, c1)`); two-block aggregation on `R1` as literally defined
  (the degenerate lag `a = L-9` makes the literal block mean
  negative of order `L`; error `>= 31/32` on `S`, one-sided, not
  symmetric); bounded anchor on `R0`
  (empty peak set, no spike at any fixed anchor `<= B0`); peak-only
  candidate generation on `R1` (imported x10-cand3rest §8
  obstruction, unchanged).
- **Recommended next packet.** Either (a) an
  `O(nL)` word-RAM algorithm computing enough of the all-lag anchored
  profile to resolve `R1` (FFT is `O(nL log L)` — the log factor is
  the precise gap), or (b) a word-RAM convolution lower bound
  separating `O(nL)` from `O(nL log L)` for this profile, or
  (c) `O(nL)` filler reconstruction for `N_rem` from the exact
  spectrum plus read correlations. Also still open: `(P-sound)` for
  `B > L`.
- **Branch and commit.** `research/506-s50-r3cfix-20261213`, based on
  the audit branch `research/506-s50-r3caudit-20261213` at
  `1deea20c` (itself based on `origin/optimal-noisy` at `f2e66ae`);
  commits signed (Otto Jung, GPG `-S`, co-authored-by the managed
  agent identity); pushed to origin; no merge into `main`; no GitHub
  post.

## 11. Repair log (independent audit of `x10-cand3-remainder-audit-506.md`)

Each item of the audit's consolidated repair list is applied as its own
commit on `research/506-s50-r3cfix-20261213` (based on the audit branch
`research/506-s50-r3caudit-20261213` at `1deea20c`), in the order below.
No item changes the #506 goal, the noise rate or the scope lock.

| Item | Where | Change |
|---|---|---|
| R-1 | Lemma 2.2; Theorem A soundness | Added the primitivity hypothesis `S in C_506^AC` to Lemma 2.2 (its proof invokes imported Corollary 4.2 and Lemma 4.3, both stated for primitive `A`-else truths), recorded that both applications meet it, and corrected "imported Lemmas 2.3/4.3" to "imported Corollary 4.2 and Lemma 4.3". Statement repair only; no constant changes. |
| R-2 | Theorem A | Named the invocation exponent: `out_coll` is run at exponent `u+3` (gate `N_A(L,u+3)`, front end `u+5`, peak/`F` targets `2^{-(u+5)}`), matching Section 2.2 and the use in Section 4. Wording only; both readings close numerically (verifier [A]). |
| R-3 | Theorem C completeness; Theorem B proof | Added the earlier-variant interference paragraph (front-end support argument): an earlier variant can only emit an `A`-else `g` with `D(g) = Dhat`, but on its front-end event `Dhat` is the spectrum of the renamed truth, which is non-`{A,C}`-supported for a designated `π_b` truth; interference `<= 2·2^{-(u+5)}`, total `(6/32)2^-u <= 2^-u`. New verifier [A] check. |
| R-4 | Section 4, step 2 | Wording: the collapse sub-mode runs when the mode-`P` peak computation *returns* `|Pk| = 1`; the R2 gate itself abstains at `|Pk| = 1`. No mathematical change. |
| R-5 | Theorem C completeness, scale | Replaced the "`u+ln L >= 3` with room to spare" justification by the worst-case inequality `8·10^5 L + 2 <= 6·10^5 L(u+ln L)`: `8·10^5 L + 2 <= 800001 L` and `6·10^5 L(u+ln L) >= 2214000 L` since `u+ln L >= 3+ln 2 > 369/100`. New verifier [B] check. |
| R-6 | Section 1 (Berry–Esseen); Section 7 intro; `V_x(K)`; Theorem E | (a) Restated Berry–Esseen for independent centred (non-identical) summands, `<= Σρ_i/σ³` with constant `1`; (b) `1 <= K` added to `V_x(K)` (and Theorem E); (c) `n0 = ceil(C_s L(3+ln L))`, with `n0 <= (4/3)C_s L(3+ln L)` and the `√(4/3)` ceiling factor absorbed by `(6584²·4)² <= (2·10^8)²` (verifier [A]/[V]). |
| R-F | Theorem F: Section 0.2, Section 7.3, ledger | Restated Theorem F literally and one-sidedly. Pair sum `12 -> 15` on the lower side (`Δ1^formula` lower end `2009/3375`; upper `3332/3375` retained); exact degenerate-lag defect `D_a = 59L/216000 + 24017/27000`, so `Δ1^lit <= -57L/216000` for `L >= 202692`. New Lemma F1 (`Var(D_r\|r) <= 9Ls`, `Var(D_r) <= 10Ls`) proved in full from the centred-monomial expansion, then Chebyshev: `Pr_S[Dbar > 0] <= 1/32`, i.e. error `>= 31/32` on `S`, and error `<= 1/32` on the mirror `S'`. The symmetric `13/32` claim is withdrawn. The fourth-moment/Berry–Esseen route is marked withdrawn (dropped centring shift, unjustified two-pair step); "larger-normalised" and "larger mean" unified. Verifier updated. |
