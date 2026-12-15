# Independent audit of the conditional `19/20` inequality packet: item (c) on `A^{L-1}C` and the one-defect-plus-one family (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5)

Status: **independent audit research note, PASS / PASS with repairs / FAIL
per item; five verdicts (PASS, PASS, PASS with repairs, PASS, PASS); two
verifier repairs (R-C1, R-C2) and one note correction (R-C3) applied on this
branch; no closure is claimed and no general lower bound is proved; not
Lean-checked.**

Session 50, 2026-12-15, branch `research/506-s50-cond19audit-20261215`,
based on `origin/research/506-s50-cond19-20261215` (tip `c0f076ad`) merged
with `origin/optimal-noisy` (`6708ed27`). The object of the audit is
[x10-cond19-506.md](x10-cond19-506.md) and its exact verifier
[verify_506_x10_cond19.py](verify_506_x10_cond19.py). Exactly `eps = 1/20`
symmetric substitution; no other noise rate is considered. No Lean, no
manuscript or slide change. The scope is the one of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2), slice `B = L`.

Companion exact verifier written for this audit:
[verify_506_x10_cond19_audit.py](verify_506_x10_cond19_audit.py) (standard
library and `fractions.Fraction` only; no code reused from the author's
verifier; integer arithmetic in every decision; `Pool(2)` at most; 1084
recorded checks, about 514 s wall time on 2 cores; run from the repository
root).

Labels: **proved** (my own argument below), **verified finite** (exact
bounded computation; evidence for the displayed instances), **open**,
**repaired** (a residual repair applied on this branch).

## 0. Verdicts

| Item | Claim re-checked | Verdict |
|---|---|---|
| 1 | item (c) as stated is exactly the item the anchor-off chain needs (same events, conditioning, quantifiers) | **PASS** |
| 2 | Lemma 2.1 and the gap DP formula; the `L = 17..20` values and the `L <= 120` maximum recomputed independently | **PASS** (note correction R-C3) |
| 3 | the radius-20 window factorisation and each case, the coincident parametrisation, and validity for all `L >= 58` | **PASS with repairs** (R-C1, R-C2) |
| 4 | the `S1` reduction to weights `(1,1,58)`, the sigma-offset checks, `S1 subset SING \ H^(16)` and primitive | **PASS** |
| 5 | the threshold `R*`, the no-new-slice statement at `L >= 400`, and that no gap-map leaf is upgraded | **PASS** |
| 6 | residual scan: no other sentence relies on an unproved or mis-stated form | **PASS** (R-C3) |

The two verifier repairs are gaps in the *checks*, not counterexamples: the
inequalities hold when the missing cases are computed (Sections 4.2, 4.3).

## 1. Setting and what was audited

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`L >= 2`, `u >= 3`. At the slice `B = L` every truth has `h = L`,
`C_506(L) = H_10(L)` is the set of primitive length-`L` words, and a read
has law `q_S(y) = (1/L) sum_r prod_i K(S_{i+r}, y_i)` (imported audited from
[composition3-promise-506.md](composition3-promise-506.md) as in the
packet's Section 1). For `S in SING`, `c*` is the least letter of
multiplicity `1`, `p` its position, `W_j = S[p-j .. p-j+15]` (`j = 0..15`)
and `H^(16)` is the class of words whose 16-windows are pairwise distinct.

Re-audited: the statement of item (c) against the anchor-off chain; the gap
lemma and the exact DP; the window factorisation (middle and near, every
boundary case); the `S1` reduction and its window checks; the threshold
arithmetic and what it does and does not give. Not re-audited: chain
rigidity (`[I-AO]` Theorem 1), hit spans (`[I-AO]` Lemma 2.4), the imported
`p_loc`, the FKG-free vote bound, the `ANCHOR` selector composition, and
item (a) (a separate packet).

## 2. Item 1: the statement of item (c) is the anchor-off item

The vote lemma of [x10-anchor-off-506.md](x10-anchor-off-506.md) Lemma 3.4
counts, per counter `r`, the located reads voting correctly (`G`) and
incorrectly (`V`), and its proof names the FKG step
`P[C and not corrupted at r] >= (19/20) P[C]` (lines 241-242 of
[x10-anchor-off-506.md](x10-anchor-off-506.md), "needs `C` to be decreasing
in the corruption set"). The re-audit
[x10-anchor-off-reaudit-506.md](x10-anchor-off-reaudit-506.md) Section 3.1
records that this step is not established and that its conclusion is a
separate question; item (c) is that conclusion.

The note's item (c) is `P[corrupt at r | C] <= 1/20`, i.e.
`P[C and not corrupt at r] >= (19/20) P[C]`, over one read from `q_S`, with
`C = {Y located at i0}` under the anchor set `{W_j}` and corruption
`Y[i0+r] != S[p+r]`. That is the same event `C`, the same conditioning, and
the same quantifier (every `r in Z_L`) as the FKG step; summing the per-read
statement over the `n` iid reads gives exactly `E[G] >= (19/20) E[C]`. The
note also states the correct range: `L >= 400` at packet scope, `L >= 20`
for the FKG-free union of the re-audit.

**Verdict: PASS.** No strengthening or weakening of the statement was found.

## 3. Item 2: Lemma 2.1 and the DP formula

### 3.1 Lemma 2.1 (gap characterisation of activity)

The proof reduces the existence of a 16-window containing `q` and no other
`D`-point to `max(q-15, a+1) <= min(q, b-16)`, whose four pairwise
inequalities reduce to `a + 1 <= b - 16`, i.e. `b - a >= 17`, the sum of the
two gaps adjacent to `q`; the `|D| = 1` case is `2L >= 17`. This is
**proved** and correct as written (the two trivial inequalities are
`q - 15 <= b - 16` from `b >= q + 1` and `a + 1 <= q`).

The author's verifier checks it exhaustively at `L = 17,18` for `|D| <= 5`.
Mine checks it at `L = 17,18,19,20` for **every** nonempty `D subset Z_L`
with `p in D`: 589824, 1245184, 2621440 and 5505024 `(D,q)` pairs
(9982272 in total), comparing the literal window definition of activity
with the gap sum. All agree.

### 3.2 The DP formula

The formula `P[C] = total / 60^L`, `P[corrupt at r | C] = num_r / total`
(`r >= 1`), `P[corrupt at 0 | C] = 0` is correct: `num_r` is the total read
weight of `C`-configurations with a `D`-point at relative position `r`, and
at `r >= 1` the truth is `A`, so "observed letter `!= A`" is exactly
"`D`-point". Capping at 17 preserves every comparison against 16/17.

I recomputed the values two independent ways: (i) a subset enumeration at
`L = 17..20` summing over all `D` subsets with the literal activity
definition, weights `57^(L-|D|) 3^(inactive) 2^(active)` (the `p` site forced
`C`); (ii) my own gap DP with a different state encoding from the author's.
Both give exactly the published route-4 values
`max_r = 2/89, 44/1775, 959/35348, 2963/100427` and the published `P[C]`
fractions. For `L = 17..120` my DP gives `max_r P[corrupt at r | C] < 1/20`
at every `L`, and the spot values of the note's Section 2.3 table at
`L = 17,18,19,20,21,25,30,40,57,80,100,120` to 12 decimals.

### 3.3 R-C3: the `L <= 120` maximum is at `L = 32`

The note's Section 0 said the maximum "overshoots slightly near `L = 30`
(`0.044910672025...`)". The `L = 30` value is correct, but it is not the
maximum: my DP gives `0.047959480759...` at `L = 32` (still `< 1/20`).
Repaired in the note
(Section 0, the Section 2.3 table and the ledger), and recorded in the gap
map's AUDIT-STATUS line. The decision `max < 1/20` is unaffected.

**Verdict: PASS**, with the correction R-C3.

## 4. Item 3: the radius-20 window factorisation

### 4.1 The structure of the argument

The middle regime (`s >= 21`, `p` outside the 41-window) splits a
`C`-configuration into the inside window and the outside arc. Every `C`
condition is a function of the two gaps adjacent to a point; outside points
other than the nearest `ell` (left) and `r` (right) have both gaps outside,
`ell` and `r` have one gap into the window, and the inside boundary points
have one gap out. The boundary data (label, edge distance, outer gap,
`p`-flag) is therefore a complete description of the interface, and the sums
factor as `sum_outside w(outside) [outside-ok] S_D(bd)` and the same with
`S_N`. With nonnegative weights, `19 S_D(bd) <= S_N(bd)` for every `bd`
gives `19 num_rho <= den_rho`. The near regime (`1 <= s <= 20`) splits at `p`
and factors the `p`-activation sum `sum_{GB+GA >= 17} LW[GB] RW[GA]`. This
is **proved** and correct, with two caveats I checked.

* The boundary points' own site weights are omitted from the sums, which is
  harmless: for a fixed type combination they multiply `S_D` and `S_N`
  alike (`B` weight `2`, `C` weight `1`), so the inequality is
  scale-invariant. I re-ran the coincident near case with the exact factors
  (`B`: 2, `C`: 1) and it still passes (Section 4.4).
* In the middle coincident case (`ell = r = p`) the parametrisation by edge
  distances `(dL, dR)`, `dL + dR = L - 41`, is a superset of the realisable
  pairs when `dL`, `dR` are capped at 17, so the check is conservative.

My verifier redoes every check: for each window task it tests all
`426 x 426 - 289 x 289 = 97955` distinct-boundary type combinations
(`137` ordinary plus `289` `p`-types per side; `P x P` is the coincident
family and is handled there) and the `289` coincident pairs `(dL, dR)`.
Results: `0` failing combinations at the standard `W = 41` window (worst
ratio `0.051482854...`, matching the note), at sigma offsets `d = 0..12`
(worst `0.052449914...` at `d = 12`), and at `W = 49`, `d = 13..20` (worst
`0.051552305...` at `d = 16`).

### 4.2 R-C1: the near "none" case is missing from the author's verifier

The near-regime discussion names three outside boundary cases: distinct
`ell, r`, a single outside point `q0`, and no outside point. The first two
are in the author's verifier ([C] distinct and coincident), but the third
(the outside arc `D`-free, so the first and last inside gaps are the wrap
ones, `L - (span) >= L - 40 >= 18` for `L >= 58`, capped 17) is not
computed there: [C] has no none case. It is also where `L >= 58` is used.

I compute it with a whole-window DP (p forced at `ppos`, wrap gap lumped at
17, `p`-activation by the wrap when `p` is last) for `s = 1..20`: `0`
failures at every `s`, worst ratio `0.046811...` at `s = 16`. So the case
holds and the gap is a verifier omission, not a counterexample.

### 4.3 R-C2: the sigma-centre (`d = 0`) NONE entry drops its corrupt weight

In the author's `check_middle_dense`, the `NONE` inside entry is added as
`sN += none_e[1]` only. For the standard window the flag is "`D` at the
centre" and `none_e[0] = 0`, so nothing is lost. For the sigma-centre check
(`d = 0`) the flag is "corrupt at the centre", and `none_e = [w_corrupt, 0]`
with `w_corrupt > 0`: the corrupt weight is dropped from `S_D`. My verifier
adds both components (and for the coincident loop as well). The `d = 0`
check still passes with the correct weight (worst ratio `0.038112684...`,
the same as the author's, since the omitted term is dominated).

### 4.4 The coincident parametrisation, and validity for all `L >= 58`

The author records an earlier mistake: parametrising the coincident near
case by gap values rather than edge distances. The present parametrisation is by edge distances `(a, dR)` of the single outside point `q0`, and it is
correct: the outside configuration fixes `q0`'s position, while the gaps
`a + f` and `rspan + dR` depend on the inside configuration. My independent
implementation of that case (including the `B`/`C` label weight) passes at
every `s = 1..20`.

`L >= 58` enters only through the wrap gap of the none case: the outside arc
at the 41-window has `L - 41 >= 17` positions, so a gap through it is at
least `18` and caps at 17. Every other gap in the factorisation is an exact
outside distance or a sum of an exact outside distance and an inside offset,
independent of `L`; in the middle regime the outer gaps are free type
parameters (a superset of the realisable ones). Hence the factorisation
holds for every `L >= 58`, as claimed. For `W = 49` the outside arc can be
shorter than 17 (`L - 49 >= 9` at `L = 58`), but the only place the wrap gap
enters there is the none entry, which is added conservatively (it only adds
to `S_N`, or to `S_D` when it is genuinely corrupt).

### 4.5 The `W = 49` step is necessary

For sigma offsets `d = 13..16` inside the radius-20 window the per-combination
inequality at `W = 41` **fails** for 75, 2581, 6313 and 9215 combinations
respectively (it passes again at `d = 17..20`). So the radius-20 window is
genuinely too small there, and the author's radius-24 window (`W = 49`,
`p` outside since `dist(rho,p) >= 49 - d >= 29 > 24`) is needed; it passes at
every `d = 13..20`. The failing `W = 41` combinations are not counterexamples
to item (c): a failing per-combination inequality only means that the
sufficient condition is too strong at that window size.

**Verdict: PASS with repairs** (R-C1, R-C2).

## 5. Item 4: the `S1` class

**The sigma reduction.** With `S` equal to `A` except at `p` (`c*`) and
`sigma` (`X`), `W_j = A^j c* A^{15-j}`. In relative coordinates (`x = 0`,
read aligned at the origin), a hit window at origin `i` covering read
position `sigma` has pattern offset `s = sigma - i + j` and pattern letter
`S[p + sigma - i]`. Since `|p - sigma| >= 49 > 15`, this letter is `A`
unless `i = sigma`, where it is `S[p] = c*` (the case `i = p`, which would
give `X`, cannot cover `sigma` because `|p - sigma| > 15`). Hence observed
`A` at `sigma` is invisible (weight `1`), observed `c*` is a generic
`C`-point (weight `1`), and observed `X` or the fourth letter is a
`B`-point (weight `57 + 1 = 58`); total `60`. Corruption at counter `sigma`
is `obs != X`, so the sigma-centre flag has weights `[3, 57]`. This is
**proved** and correct, and matches the note's Lemma 3.2.

**Class facts.** `S1 subset SING` (two singletons, least `c*`), `S1 cap
H^(16) = empty` (each `A`-arc has `>= 48` `A`s, so `A^16` occurs at least
twice; exactly `L - 32` times), and `S1` is primitive (a period shift
preserves the two non-`A` sites; fixing `p` gives shift `0`, swapping them
forces `c* = X`). My verifier checks all three (and that the anchor windows
are `A^j c* A^{15-j}`, free of `X`) on instances at `L = 98` for all three
letter pairs `(C,G), (C,T), (G,T)` and at `L = 200`.

**The offset checks.** `W = 41` at `d = 0..12` and `W = 49` at `d = 13..20`
pass (Section 4.1). `dist(p, sigma) >= 49` is exactly what makes the near
regime (`dist(rho,p) <= 20`) never contain `sigma` (`29 > 20`).

**The `R` lower bound.** For `S1` at `L = 400`, `A^16` occurs `368` times and
each `W_j` has exactly one non-`A` letter, so
`R >= 16 * 368 * (19/20)^15 / 60 = 45.46... > R*`. For `A^{L-1}C`
(`384` occurrences) `R >= 47.44... > R*`.

**Verdict: PASS.**

## 6. Item 5: the threshold `R*` and what it gives

With `p_loc = 2019089894973348173767/2621440000000000000000` (imported),
item (c) gives `E[G] >= (19/20) E[C]`, hence
`E[G] - E[V] >= n((19/20)(p_loc - R) - (1 - p_loc) - 1/20)`, which is
`n (19/20)(R* - R)` exactly. I recompute
`R* = 23694265903960578776913/49807360000000000000000 = 0.475718165025...`
and `Rf = 577297894973348173767/1310720000000000000000 = 0.440443340281...`
exactly, with `Rf < R* < 1/2`.

The note's qualified statement is correct: for each fixed `R0 < R*` the
subclass `{R <= R0}` gets a positive margin `>= (19/20)(R* - R0)` and the
Hoeffding union gives slice `(P-sound)` there; uniformity up to `R*` is not
claimed. Since `R >= 45` on both families at `L = 400`, the subclass is
empty on them, so `(c)` alone gives **no** new slice `(P-sound)` at
`L >= 400`. The combination with item (a) is correctly stated as
`(n - E[C])/20` of margin improvement and item (a) is left to its own
packet. The note keeps `O5` **OPEN** throughout and upgrades no leaf; the
gap-map entry says the same.

**Verdict: PASS.**

## 7. Item 6: residual scan

I found no other sentence relying on an unproved or mis-stated form. The
note's labels are consistent with what is proved: Theorem A modulo the
finite checks, Theorem B modulo the offset checks, the convergence remark
labelled evidence, item (a) marked separate, general (c) marked open. The
gap-map entry describes the packet as "unaudited" (true before this audit)
and states no closure.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_cond19_audit.py` (written from
scratch for this audit; exact integer arithmetic; `Pool(2)`; 1084 recorded
checks, about 514 s on 2 cores):

* `[T]` the thresholds `Rf, R*` from `p_loc`, both margins at `R = 1/4`,
  the identity `margin = (19/20)(R* - R)`, the `R` lower bounds at
  `L = 400` for both families, the `A^16` counts, and the `S1` class facts.
* `[S]` the subset enumeration at `L = 17..20` from the literal window
  definition, with the gap-sum characterisation checked for every `D` and
  every `q in D` (9982272 pairs).
* `[F]` the gap DP at `L = 17..120`: `max < 1/20` at every `L`, agreement
  with the published values at `L = 17..20`, and the spot values of the
  note's table.
* `[M]` the middle-window checks: standard `W = 41`, sigma offsets `0..12`
  at `W = 41` (with the NONE weight repaired at `d = 0`) and `13..20` at
  `W = 49`.
* `[N]` the near-window checks at `s = 1..20`: distinct, coincident (with
  the label weight) and none (whole-window DP with the wrap lumped at 17).
* `[E]` note-text checks.

Run output at this commit: `all checks passed: 1084 (513.8s)`.

## 9. Honesty

**Proved here (my own arguments).** Section 2: the statement match.
Section 3.1: the reading of Lemma 2.1's proof. Section 4.1: the
factorisation structure and its two caveats. Section 4.4: the `L >= 58`
analysis. Section 5: the sigma-letter reduction and the class facts.

**Verified finite (exact, bounded; evidence for the displayed instances
only).** The DP values (against two independent methods at `L = 17..20`),
the `L <= 120` maximum, every per-combination window inequality, including
the none case and the repaired `d = 0` weight, and the failing `W = 41`
combinations at `d = 13..16`.

**Open.** Item (c) for general `S in SING \ H^(16)` beyond the two
families; item (a); `(P-complete)` on `U \ E_16`; `B > L`; composition into
`X10'`. No general lower bound is claimed and no milestone is completed.

**Imported audited.** As in the packet's Section 1 table, at their scopes
(in particular `p_loc`, the FKG-free vote bound and the route-4 values).

## Ledger

- **Question.** Is item (c) of the anchor-off re-audit, as stated by
  [x10-cond19-506.md](x10-cond19-506.md), exactly the item the chain needs,
  and are its two family proofs and the threshold statement correct?
- **Result.** Item 1 PASS (same event, conditioning and quantifier as the
  FKG step of the vote lemma). Item 2 PASS: Lemma 2.1 is correct and
  exhaustively checked at `L = 17..20` over all `D`; the DP reproduces
  `2/89, 44/1775, 959/35348, 2963/100427` by two independent methods; the
  `L <= 120` maximum is `0.047959480759...` at `L = 32` (note corrected,
  R-C3), not near `L = 30`. Item 3 PASS with repairs: the factorisation is
  valid at every boundary type and for all `L >= 58`; the author's verifier
  misses the near none case (R-C1) and drops the `d = 0` NONE corrupt
  weight (R-C2), both of which hold when computed; the `W = 49` step is
  necessary (`W = 41` fails at `d = 13..16`). Item 4 PASS: the reduction to
  `(1,1,58)` is correct, `S1 subset SING \ H^(16)` is primitive, and all
  offsets pass. Item 5 PASS: `R*` is exact, the qualified claim is correct,
  no new slice `(P-sound)` follows on the families at `L >= 400`, and `O5`
  stays **OPEN**.
- **Epistemic class.** Independent audit (exact mathematics plus exact
  finite verification); no Lean, no milestone completion, no general lower
  bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; `B = L`;
  `L >= 400` for slice statements (`L >= 58` for the window proof); the
  packet's imports at their audited scopes.
- **Evidence.** Sections 2--8;
  [verify_506_x10_cond19_audit.py](verify_506_x10_cond19_audit.py) (1084
  exact checks).
- **Failed approaches.** Reading the per-combination inequality as a
  necessary condition (it is only sufficient, which is why the failing
  `W = 41` combinations at `d = 13..16` do not refute item (c)); omitting
  boundary-point weights in the sums (harmless by scale invariance, but it
  hides which weights matter); trusting the author's verifier to cover the
  cases its prose names.
- **Recommended next packet.** Item (a) (separate); a proof of (c) for
  further `SING \ H^(16)` classes; `(P-complete)` on `U \ E_16`.
- **Branch and commit.** `research/506-s50-cond19audit-20261215`, based on
  `origin/research/506-s50-cond19-20261215` merged with
  `origin/optimal-noisy`; signed commits per `AGENTS.md`, pushed to
  `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**.
