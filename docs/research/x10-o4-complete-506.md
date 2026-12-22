# The anchor boundary outside `H_adm(D)`: the exact residual of E22 and the local-statistic obstruction at the slice (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **research note; partial and unaudited.** It states exactly where the
`(P-complete)` decoder of E22 at the slice `B = L` (`h = L`) stops after the
anchor classes `H_adm(D)` and `H_chain(D)`, and proves the obstruction that
bounds the *local-statistic* front end at every range below the marker gap.
It proves **no new decoder**: `H_chain(D)` (tag `25`, an unaudited
registration) remains the last registered anchor class, and the parts of
E22 outside it are not decoded. The new mathematics is
Lemma 3.2/Theorem 3.4 (the component shift at every local range, extending
the exact obstruction of [x10-o4-pcomp-506.md](x10-o4-pcomp-506.md) from the
`D`-bounded pair counts to every `R`-local statistic) and Proposition 2.2
(the exact identity `H_adm(D) = H_chain(D) = {S in H_10 : A(S) != empty}` at
`D = L/2`, the two lengths `L = 2000` and `L = 4000` of the merged lag
convention). O4 stays **OPEN**, E22 stays **OPEN**, no leaf is upgraded and
milestone 2 is not complete. Not Lean-checked. Exactly `eps = 1/20`
symmetric substitution; no other noise rate is considered. No general lower
bound is claimed.

Session 50, 2026-12-22, branch `research/506-s50-o4complete-20261222`, based
on `origin/optimal-noisy` (`a9b5ae67`).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).
This packet works in the slice `B = L` (`h = L`), `L >= 2000`, and touches
only the `B = L` decoder remainder E22 of leaf O4.

Companion exact verifier:
[verify_506_x10_o4_complete.py](verify_506_x10_o4_complete.py) (standard
library only; exact integers and `fractions.Fraction`; no randomness; no
floating point in any decision; `--mutations` adds the semantic and
statement-level mutations, `--long` widens the census, `--quick` skips the
text pins).

Labels: **proved here** (argument from the literal read law and the labelled
audited imports), **imported audited** (proved in a named merged note with an
independent audit PASS at that scope, with its repairs in force), **computed
exact** (exact bounded computation; evidence only for the displayed
instances), **conjecture** (labelled; none is used as a premise), **open**.

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`L >= 2`, `u >= 3` an integer, and `C_506`, `H_10`, `N*`, Definition P and
Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2,
3.2 (imported audited). At the slice `B = L` every truth has `h = L`, so
`C_506(L) = H_10(L)` is the set of primitive length-`L` words (I-SPEC). The
lag bound is the merged convention `D(L) = 1000` for `2000 <= L < 4000` and
`D(L) = 2000` for `L >= 4000` (R-O4D-1 in force).

* **The anchor classes (Section 2; imported in repaired form, plus the new
  Proposition 2.2).** `H_adm(D)` is the decoder note's class (one singleton
  anchor, coverage within `D`, tag `21`, audited); `H_chain(D)` is the
  connected-anchor class of [x10-o4-pcomp-506.md](x10-o4-pcomp-506.md) (a
  nonempty singleton set `A(S)`, coverage from `A(S)`, `G_D` connected; tag
  `25`, unaudited registration). The classes are incomparable (R-O4PC-4 in
  force: `H_adm(D) subset H_chain(D)` is **false**). New: at `D = L/2`
  (which is exactly `L = 2000` and `L = 4000` under the merged convention)
  both classes are exactly `{S in H_10(L) : A(S) != empty}` (Proposition
  2.2, proved here), so connectivity is automatic at those two lengths; at
  every other length it is a genuine condition, and it already bites at
  `L = 2002` (R-O4PC-4).
* **The local-statistic obstruction (Section 3; proved here).** For an
  integer `1 <= R <= L` call a statistic `R`-local if it is a function of
  the multiset of length-`R` cyclic windows of `S` (so pair counts at lags
  `<= R-1` and `k`-mer spectra for `k <= R` are `R`-local). Lemma 3.2: for
  `W_q = T` at `0`, `C` at `q`, `A` elsewhere and `R <= min(q, L-q, q', L-q')`,
  every `R`-local statistic agrees on `W_q` and `W_{q'}`. Theorem 3.4: no
  exact-estimate branch for any such statistic is `(P-complete)` on a
  promise class containing both. Corollary 3.5: for every `R <= (L-3)/2`
  and every `L >= 5`, no `R`-local statistic decodes `H_10(L)` at the slice
  in that model. Together with the imported pair-pattern homometry of the
  no-singleton part at full range (pcomp Theorem 8.3, repairs in force) this
  documents the boundary of the local front end: it stops at the marker gap
  below `L/2`, and even the all-lag pair pattern is insufficient on the
  no-singleton part.
* **The exact residual of E22 (Section 4; no new decoder).** Decoded at the
  slice by registered branches: `U_aud'''`, `WIDE2`, `H_adm(D)` and
  `H_chain(D)` (the last at the unaudited tag `25`), plus `NP1-home` at the
  branch level (pe16, unregistered). Not decoded: the three pieces of
  `H_10 \ VC` outside those classes, in particular the disconnected and the
  no-singleton parts of `H_10`, the non-`SING` parts of `SUPERLIN`, the
  general `H_10` clause, `L in [400, 2000)` and the `B > L` slice half
  (O5/E23). The exact obstructions recorded for those parts are: the
  component shift for `D`-bounded pair counts and now every `R`-local
  statistic (Lemma 3.2/Theorem 3.4), the no-singleton pair homometry
  (pcomp Section 8), and the `ADM2` non-completeness for `D > L/2`
  (x10-o4-var Theorem 3.2, R-O4V-1-R-O4V-5 in force).
* **O4 stays OPEN.** Nothing here decodes `H_10` or closes E22;
  `(Info-Upper)` stays a **conjecture** and milestone 2 is not complete.

## 1. Setting, imports and notation

The read law, the slice and the notation are those of
[x10-o4-dec-506.md](x10-o4-dec-506.md) Sections 2-3 (imported audited, with
R-O4D-1-R-O4D-7 in force) and
[x10-o4-adm-506.md](x10-o4-adm-506.md) Sections 1-3 (R-O4A-1-R-O4A-6 in
force). A read is a linear word `Y` of length `L`; for a truth `S` of length
`h = L` the start is uniform in `Z_L`. For a circular word `S` of length
`L`: `m_a(S)` is the multiplicity, `N_d(a,c;S) = #{p in Z_L : S_p = a,
S_{p+d} = c}` the cyclic ordered-pair count, and `dist(p,x)` the cyclic
distance. `W_q` (`q in Z_L`) is the word with `T` at `0`, `C` at `q` and `A`
elsewhere.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P/V, `C_506`, `H_10`, `N*`, monotonicity in `B` | composition3 Sections 1, 1.2, 3.2 + audit | imported audited |
| (I-SPEC) | at `h = L`, `C_506(L) = H_10(L)` = primitive length-`L` words | composition3 Section 1.1 | imported audited |
| (I-YARD) | `10^-8 L(t+ln L) <= N*(L,L,delta)`, `t = log2(1/delta)` | composition3 `X5(3)` | imported audited |
| (I-E22) | the three-piece display `H_10 \ VC = (RES \ H_R1) u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)) u (NP1-home \ VC)` and what each piece needs | x10-decoder Section 6.2 + x10-o4-dec Section 1 | imported audited |
| (I-ADM) | `H_adm(D)`, `ADM`, tag `21`: `(P-complete)` at `10^13 N*`, slice `(P-sound)`, full `(P-sound)` at `2^205`/`2^210`, work, registration | x10-o4-dec + x10-o4-adm + audits | imported audited, R-O4D-1-R-O4D-7, R-O4A-1-R-O4A-6 |
| (I-CHAIN) | `H_chain(D)`, `ADM2`, tag `25`: `(P-complete)` at `10^13 N*`, slice `(P-sound)`, full `(P-sound)` at `2^205`/`2^210`, work `48001 nL`, registration with `s = 4`, `k = 8` and `C = 2^4149` unchanged, and the incomparability `H_adm(D) \ H_chain(D) != empty` | x10-o4-pcomp + audit | imported with repairs R-O4PC-1-R-O4PC-10 (the repaired note is unaudited) |
| (I-VAR) | the `D > L/2` double placement of `ADM` and `H_adm(D)` incompleteness there; the two variance regimes | x10-o4-var + audit | imported with repairs R-O4V-1-R-O4V-5 |
| (I-GUARD) | `Psi_long` completeness at `h = L`, strong existential soundness for `h > L`, deterministic `O(nL)` | full-read-bl-guard-long Theorem COMP, Corollary SG-ALL + audits | imported audited |

No unaudited statement is used as a premise. The `H_chain` results are used
only in their repaired forms: the classes are incomparable (R-O4PC-4), the
no-singleton words have "no multiplicity equal to `1`" (R-O4PC-6), and the
obstructions are statements of the exact-estimate-branch model (R-O4PC-9),
not lower bounds.

## 2. The anchor classes and the exact identity at `D = L/2`

**Definition 2.1 (`H_adm`, `H_chain`; imported).** For `L >= 2000` and
`D = D(L)`:

```
H_adm(D) = { S in H_10(L) : there is x with m_x(S) = 1 and b such that
             every p with S_p != b satisfies dist(p,x) <= D }
A(S) = { x : m_x(S) = 1 }
H_chain(D) = { S in H_10(L) : A(S) != empty, there is b such that every p
               with S_p != b satisfies dist(p,A(S)) <= D,
               and G_D(S) connected }
```

where `G_D(S)` is the graph on `A(S)` with an edge `x--x'` iff
`1 <= dist(pos x, pos x') <= D`. This is Definition 4.1 of the decoder note
and Definition 2.1 of the connected-anchor note (imported audited resp.
imported with repairs).

**Proposition 2.2 (the antipodal identity; proved here).** *Let `L >= 2000`
be even with `D = D(L) = L/2`. Then*
`H_adm(D) = H_chain(D) = {S in H_10(L) : A(S) != empty}`.

*Proof.* Let `S in H_10(L)` have a singleton `x`. For every position `p`,
`dist(p,x) <= L/2 = D`. Hence coverage holds from `{x}` for **every**
background `b` (the condition is vacuous), so `S in H_adm(D)`; and coverage
from `A(S)` holds, while any two positions are within `L/2`, so `G_D(S)` is
connected, so `S in H_chain(D)`. The converse inclusions are the definitions.
`[]`

Under the merged convention `D(L) = L/2` holds exactly at `L = 2000` and
`L = 4000` (Section 1). At `L = 2000` and `L = 4000` the identity says that
the connected-anchor extension adds nothing over `H_adm`; at every other
length connectivity is a genuine condition, and it already bites at
`L = 2002` (the R-O4PC-4 witness has coverage from `A(S)` and a disconnected
`G_D`). Both strict directions are realized: `H_adm \ H_chain` at `L = 2002`
(R-O4PC-4) and `H_chain \ H_adm` at `L = 5000` (pcomp Proposition 9.2).

> **Repair R-O4CP-1 (2026-12-22, audit).** The target said that the
> connectivity condition only bites at `L > 4000` and that `H_chain \ H_adm
> != empty` is a property of `L > 4000`. Neither is proved, and the first is
> false at `L = 2002`: there the lag is `1000 < L/2`, the word `C` at `0`, `G`
> at `1001`, `A` elsewhere has coverage from `A(S)` but a disconnected `G_D`,
> so it is in `H_adm` and not in `H_chain` (R-O4PC-4). The equality at the
> antipodal lengths shows nothing about the other lengths. The Result bullet,
> this paragraph and the gap-map paragraph are narrowed; the two strict
> directions are witnessed by the two cited notes.

**Remark 2.3 (the residual strata; no new decoder).** Outside
`H_adm(D) u H_chain(D)` the anchor method stops for one of three exact
reasons, each with a witness:

1. *no singleton*: `A(S)` is empty (`ADM2` abstains at step 3; the L = 8
   word `AAAACACC`);
2. *coverage failure*: a position is farther than `D` from every singleton;
3. *disconnected*: two singleton components are farther than `D` apart
   (`W_q` and `W_{q'}` below, `L >= 2D+4`).

Strata 2 and 3 may overlap; `H_adm \ H_chain` is nonempty by R-O4PC-4 (the
`L = 2002` word `C` at `0`, `G` at `1001`, `A` elsewhere), so stratum 2 is
already realized inside `H_adm`. None of the three is decoded by this note.

## 3. The local-statistic obstruction

**Definition 3.1 (`R`-local statistic).** For an integer `1 <= R <= L`, let
`W_R(S)` be the multiset of length-`R` cyclic windows of `S`. A statistic
`F` is `R`-local if `F(S) = F'(W_R(S))` for some function `F'`. Every
`R`-window is determined by the class `[S]`, so an `R`-local statistic is a
function on rotation classes. Examples: the multiplicity vector is `1`-local;
the pair counts at every lag `d <= R-1` are `R`-local (they are read off the
`(d+1)`-windows); the `k`-mer spectrum is `k`-local; a `L`-local statistic is
any function of the rotation class.

**Lemma 3.2 (component shift at every local range; proved here).** *Let
`L >= 2`, `1 <= R <= L` and `q, q' in Z_L` with*
`R <= min(q, L-q, q', L-q')`. *Then `W_R(W_q) = W_R(W_{q'})`; hence every
`R`-local statistic agrees on the two words.*

*Proof.* No cyclic `R`-window contains both markers: a window containing
positions `0` and `q` must cover one of the two arcs between them, of length
`q+1` resp. `L-q+1`, and `R <= q`, `R <= L-q`. (The two bounds also force
`2R <= L`, since the `R` windows containing `T` and the `R` windows
containing `C` are disjoint.) Hence `W_R` is the multiset
`{A^R: L-2R} u {A^j T A^{R-1-j}: 0 <= j < R} u {A^j C A^{R-1-j}: 0 <= j < R}`,
which does not depend on `q`. `[]`

**Definition 3.3 (exact-estimate branch; imported model, R-O4PC-9 in
force).** A branch is *exact-estimate for a statistic `F`* on a class `K`
with failure `eta` if it computes `Fhat` from the reads and outputs
`f(Fhat, coins)` with `f` independent of the reads and the truth, and
`Pr[Fhat != F(S)] <= eta` for every `S in K` (Definition 8.1 of
[x10-o4-pcomp-506.md](x10-o4-pcomp-506.md), imported with repairs).

**Theorem 3.4 (no exact-estimate branch on a colliding local statistic;
proved here, the argument is pcomp Theorem 7.3/8.3).** *Let `F` be any
statistic, `S_1, S_2` distinct rotation classes with `F(S_1) = F(S_2)`, and
`K` a promise class containing both. Then every exact-estimate branch for
`F` on `K` with failure `eta` has, for one of the two truths, error at least
`1/2 - eta`; in particular it is not `(P-complete)` with error `eps` on `K`
if `eta < 1/2 - eps`.*

*Proof.* Let `p = Pr[f(F(S_1), coins) = [S_1]]`. Since `F(S_1) = F(S_2)`
and the classes differ, `Pr[f(F(S_2), coins) = [S_2]] = 1 - p` up to the
probability of a third output, so the correct probabilities are at most
`eta + p` and `eta + 1 - p`, one of which is at most `eta + 1/2`. `[]`

**Corollary 3.5 (every `R`-local statistic fails below the half range;
proved here).** *Let `L >= 5` and `1 <= R <= (L-3)/2`. Then `W_{R+1}` and
`W_{R+2}` are primitive, lie in `H_10(L)`, are distinct rotation classes,
and every `R`-local statistic agrees on them. Hence no `R`-local statistic
has an exact-estimate branch that is `(P-complete)` on `H_10(L)` with error
`eps < 1/2 - eta`.*

*Proof.* Primitivity: `W_q` has a unique `T`, so a period `d` would fix `0`
and be `0`. The two words are distinct classes: a rotation taking `W_q` to
`W_{q'}` maps the unique `T` to the unique `T`, hence is the identity, and
the `C` positions `q != q'` differ. Lemma 3.2 applies because
`R <= (L-3)/2` gives `R <= R+1 = q`, `R <= L-R-2 = L-q'` and
`R <= L-R-1 = L-q`, `R < R+2 = q'`. Theorem 3.4 with `K = H_10(L)`. `[]`

**Remark 3.6 (the range `R >= L/2` and the no-singleton part).** Corollary
3.5 stops at `R = (L-3)/2`. For its pair the exact condition of Lemma 3.2 is
the min-gap condition, and at even `L` the next value `R = (L-2)/2` still
satisfies it with equality, so the corollary is not sharp there. Beyond the
min gap a window can contain both markers; that range is not decided in
general by this lemma.

> **Repair R-O4CP-2 (2026-12-22, audit).** The target said that for larger
> `R` the shift is visible. At even `L` and `R = (L-2)/2` the min-gap
> condition still holds with equality (`q = R+1`, `q' = R+2`, shorter arc
> `L-q' = R`), so the two window multisets are still equal and the corollary
> is not sharp there; the exact threshold is pinned in verifier block `[C]`.
> The sentence is narrowed.

What is imported there: the all-lag pair pattern (a full-range
statistic) fails on the no-singleton part, exact instances `AAAACACC` /
`AAAACCAC` at `L = 8` and the classical homometric pair at `L = 20` (pcomp
Lemmas 8.1-8.2 and Theorem 8.3, repairs R-O4PC-6 and R-O4PC-9 in force);
and `ADM2` itself is not `(P-complete)` for `D > L/2` because step 4b places
an annulus position twice (`A^{L-1}C`; x10-o4-var Theorem 3.2, repairs
R-O4V-1-R-O4V-5 in force). Order-`k` separation for `k >= 4` on the first
piece stays **open** (the slice, ho, ho2, sep2, k4, resid and whole lines), so
no `R >= L/2` statistic is known either to decode or to fail in general.
This is a method boundary, not a lower bound.

## 4. What is proved and what remains for O4

E22 is the entry `X10' decoder remainder` of
[m2-gap-map-506.md](m2-gap-map-506.md) (`LABEL: OPEN`). The three-piece
display is (I-E22). After this note, at the slice `B = L`, `L >= 2000`:

* **Decoded (imported):** `(U_aud''' u WIDE2 u H_adm(D)) cap {|S| = L}` by
  the audited selector branches (`U_aud''' cap {h = L}` is empty at
  `L >= 2000`, Theorem CHAR of x10-o4-next, so this is `(WIDE2 u H_adm(D))
  cap {|S| = L}` there), and `H_chain(D) cap {|S| = L}` at the unaudited tag
  `25`. Also at branch level, `NP1-home` by pe16 (unregistered, gap-map O4
  entry).
* **Not decoded:** everything else in the three pieces. In particular the
  disconnected part of `H_10` (Lemma 3.2/Theorem 3.4: obstructed for every
  `R`-local front end with `R` below the gap), the no-singleton part
  (obstructed for the full pair pattern, pcomp Section 8), the non-`SING`
  parts of `SUPERLIN`, the general `H_10` clause, `L in [400, 2000)` (where
  `ADM`/`ADM2` abstain and only the `SHORT` tag covers `L < 400`) and the
  `B > L` slice half (O5/E23, **OPEN**).
* **No new decoder is proved here.** The registered slice-correct set does
  not grow; no anchor class beyond `H_chain(D)` is registered, and its
  registration is unaudited (R-O4NP-9 records tag `23` unaudited; tag `25`
  is the connected-anchor registration of pcomp, also unaudited).
* **O4 stays OPEN.** A decoder for the residual needs a statistic that is
  not `R`-local with `R` below the marker gap and not the pair pattern: the
  recorded live routes are order-`k` separation on `RES \ H_R1`, a certified
  `10`-mer classification on `NP1-home` (`RIG` refuted in its audited
  interface form, R-O4NP in force), and the whole-read likelihood. No
  closure is claimed.

## 5. Finite verifier

`python3 docs/research/verify_506_x10_o4_complete.py` (standard library
only; exact integers and `Fraction`s; no randomness; no floating point in
any decision; `--mutations`, `--long`, `--quick`):

* `[A]` constants: the merged `D(L)` values, `24 D nL <= 48000 nL` at
  `D = 2000`, the reduced gate step for `10^5 L (v+2) <= 10^13 N*` from
  `ln L > 2` at `L >= 2000`, the range arithmetic `R <= (L-3)/2`, and the
  exact `2^205` conversion used by the imported branches. The verifier checks
  `(27183/10000)^2 < 2000` but neither proves `e < 27183/10000` nor tests the
  gate comparison itself (its two sides are the same expression); the
  independent audit verifier does both;
* `[B]` the antipodal identity: exhaustive check of
  `H_adm(D) = H_chain(D) = {A(S) != empty}` over all primitive words at
  `L = 2D` (binary `L = 8`, DNA `L = 6`);
* `[C]` the component shift at small scale: for every `L = 6..12` and every
  `1 <= D <= L//4`, every `q != q'` in `[D+1, L-D-1]`, the multiplicity
  vectors and all `D`-bounded pair counts agree, every `R`-window multiset
  with
  `R <= min(q, L-q, q', L-q')` agrees, the classes differ, and the words are
  primitive; the semantic mutation `R = Rmax+1` makes the window multisets
  differ at the pinned instance `L = 50`, `q = 10`, `q' = 12`;
* `[D]` the real-scale instance `L = 5000`, `D = 2000`, `q = 2500`,
  `q' = 2700`: all `16 D = 32000` pair counts at lags `<= D` agree, the
  `R`-window multisets agree at `R = 9, 1000, 2300` and differ at
  `R = 2301`, the classes differ, both words are outside `H_adm` and
  `H_chain`;
* `[E]` the no-singleton homometry at full range (the `L = 8` pair and the
  classical `L = 20` pair): full pair pattern equal, no singleton, distinct
  classes, primitive; and the exact first separating window order (`4`
  resp. `5`), which shows the pair-pattern obstruction is not an
  all-order one for those instances;
* `[F]` class instances: the `L = 2000` word `A^999 C A^999 G` in both
  classes, the `L = 2002` word `C 0, G 1001, A` elsewhere in `H_adm` and not
  `H_chain` (R-O4PC-4), the `L = 5000` witness of pcomp Proposition 9.2 in
  `H_chain` and not `H_adm`;
* `[G]` occurrence-count pins of exact tokens and phrases of this note, and
  `19` single-token mutations, all rejected; it does not pin whole statements
  (the independent audit verifier supplies exact whole-statement pins).

> **Repair R-O4CP-3 (2026-12-22, audit).** The verifier description is
> narrowed to what the companion verifier does: `[A]`'s gate comparison is
> vacuous (both sides are the same expression) and the `e` bound is not
> checked, `[C]` runs `1 <= D <= L//4`, and `[G]` pins occurrence counts of
> tokens and phrases rather than whole statements. The companion verifier is
> not edited.

The finite checks are evidence for the displayed instances only; the
general statements are the proofs of Sections 2-3.

## 6. Honesty

**Proved here:** Proposition 2.2; Lemma 3.2; Theorem 3.4 (the argument);
Corollary 3.5.

**Imported audited / imported with repairs:** Section 1 at the stated
scopes, with R-O4D-1-R-O4D-7, R-O4A-1-R-O4A-6, R-O4PC-1-R-O4PC-10 and
R-O4V-1-R-O4V-5 in force.

**Computed exact (evidence only):** the verifier blocks `[B]`-`[F]`.

**Open:** Section 4, E22 as a whole, and O4. **This note is not
independently audited and not Lean-checked. No leaf is upgraded; O4 stays
OPEN; E22 stays OPEN; `(Info-Upper)` stays a conjecture; no general lower
bound and no milestone completion is claimed.**

## Ledger

- **Question.** At exactly `eps = 1/20`, gap-map leaf O4/E22, slice `B = L`:
  where does the `(P-complete)` anchor decoder stop outside `H_adm(D)`, and
  which front ends are exactly obstructed on the residual?
- **Result.** The anchor method reaches `H_chain(D)` (imported, tag `25`,
  unaudited) and no further: no new decoder is proved. New exact facts:
  `H_adm(D) = H_chain(D) = {A(S) != empty}` at `D = L/2` (Proposition 2.2,
  proved), and the component-shift obstruction for **every** `R`-local
  statistic with `R <= min` marker gap (Lemma 3.2), hence no `R`-local
  statistic decodes `H_10` at the slice for `R <= (L-3)/2` in the
  exact-estimate model (Corollary 3.5). The residual of E22 is not decoded;
  the recorded live routes are order-`k` separation, the `10`-mer
  classification on `NP1-home`, and whole-read likelihood.
- **Epistemic class.** Analytical research note: new lemmas proved from
  audited imports, with exact finite verification; not Lean-checked;
  unaudited.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the slice
  `B = L`, `h = L`, `L >= 2000` (except the finite checks); `D(L) in
  {1000, 2000}`; `u >= 3`; Definition P/V; the imports of Section 1 at
  their audited scopes with their repairs in force. No claim removed by an
  earlier audit is reintroduced: `H_adm subset H_chain` is not claimed
  (R-O4PC-4), no multiplicity claim beyond "no multiplicity `1`" for the
  no-singleton instances (R-O4PC-6), the obstructions are exact-estimate
  model statements only (R-O4PC-9), and `D(L)` is the merged convention
  (R-O4D-1).
- **Evidence.** Sections 2-3; `verify_506_x10_o4_complete.py` (blocks
  `[A]`-`[G]`, the exhaustive checks in `[B]`, the exact instances in
  `[C]`-`[F]`, and the statement-level mutations in `[G]`).
- **Failed approaches.** The `D`-bounded pair counts cannot align singleton
  components farther than `D` apart (pcomp Theorem 7.3; generalized here to
  every `R`-local statistic below the gap); the full pair pattern cannot
  decode the no-singleton part (pcomp Theorem 8.3); `D > L/2` double counts
  the annulus in `ADM` (x10-o4-var Theorem 3.2); the `10`-mer tag `23`
  interface is blocked by the audited `RIG` refutation (x10-o4-np1, R-O4NP).
  None of these is retried here.
- **Recommended next packet.** (i) An independent audit of this note (the
  antipodal identity and the local-statistic corollary). (ii) A decoder for
  the residual using a statistic that is not `R`-local below the gap:
  bridge structures through multiplicity-`2` letters (the pair distance is
  visible at `D`, the sign of the bridge is the obstruction), order-`k`
  separation on `RES \ H_R1`, or a certified `10`-mer classification on
  `NP1-home`. (iii) `L in [400, 2000)` (the range and var lines). (iv) The
  `B > L` slice half (O5/E23).
- **Branch and commit.** `research/506-s50-o4complete-20261222`, based on
  `origin/optimal-noisy` (`a9b5ae67`); signed commits per `AGENTS.md`,
  pushed by the ssh URL.
