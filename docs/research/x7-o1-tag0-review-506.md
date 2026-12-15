# Independent audit of the degree-3 tag-0 arm: `(P-sound)` everywhere, `(P-complete)` on the triple-active part `A3*` (#506, milestone 2, leaf O1)

Status: **independent audit; PASS with repairs R1-R5, applied on this
branch to [x7-o1-tag0-506.md](x7-o1-tag0-506.md); no Lean; no manuscript
change.** Session 50, 2026-12-15, branch
`research/506-s50-o1tag0audit-20261215`, based on
`origin/research/506-s50-o1tag0-20261215` at `d77783ed`; it merges
`origin/optimal-noisy` at `4ddf082e` (already an ancestor). Audited
object: [x7-o1-tag0-506.md](x7-o1-tag0-506.md) with
[verify_506_x7_o1_tag0.py](verify_506_x7_o1_tag0.py), against leaf O1 of
[m2-gap-map-506.md](m2-gap-map-506.md),
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
[m2-plan-506.md](m2-plan-506.md) §3.3 (with its dated Correction), and
the audited notes [x7-q3-506.md](x7-q3-506.md),
[x7-residual-506.md](x7-residual-506.md),
[x7-tail-506.md](x7-tail-506.md), [x7-multi-506.md](x7-multi-506.md),
[x7-balance-506.md](x7-balance-506.md) and
[x7-sparse-506.md](x7-sparse-506.md) with their audits. Exactly
`epsilon = 1/20`; milestone 2 is **not** claimed and O1 stays **OPEN**.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; estimator gets neither `h` nor `B`;
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion independent verifier (own code, standard library only; exact
integers and `Fraction`s; no floating point in any decision; shares no
function with the author's verifier and does not import it):
[`verify_506_x7_o1_tag0_audit.py`](verify_506_x7_o1_tag0_audit.py)
(60 exact checks, passes in about one second). It re-derives the
triple-arm constants and guard algebra, the exact majority binomial
tail, the `p = 401` pattern data (`e_P = 0`, `d^(m) = 1`, insertion),
the all-pattern insertion identity at `p = 7..12`, pair balance and its
`m`-extension, the window-multiset identity `m 1_C + 1_Y`, the bouquet
structure of `C W`, the parameters of the audit instance, the
eligibility box at `H = h - kp`, `k = 0,1,2`, and the arm's guard
algebra on that instance. It does not check any analytical proof.

Labels: **proved here** (my own argument), **imported audited**,
**verified finite** (exact bounded computation), **open**, **refuted**
(for the named object only).

## 0. Verdicts

| # | Packet item | Verdict | Where |
|---|---|---|---|
| 1 | Arm definition, variance bound, guard, and `O(nL)` worst-case work from reads/statistics only, without `h` or `B` (triple count) | **PASS** | Sec. 1 |
| 2 | `(P-sound)` for every truth at the unchanged `52500 C_eff` budget (no union-bound break) | **PASS** | Sec. 2 |
| 3 | `(P-complete)` on `A3*`: definition, threshold, sample size and constants | **PASS with repairs** R1, R2, R5 | Sec. 3 |
| 4 | The audit family in `A3*` (the `CCC`/`(0,1,3)` claim and the insertion lemma), and `A3*` correctly described | **PASS with repair** R4 | Sec. 4 |
| 5 | Scope: O1 OPEN, remainder `PB1 \ A3*` stated exactly, nothing upgraded | **PASS with repair** R3 | Sec. 5 |

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R5
(repairs applied on this review branch); every packet item passes after
the repairs and O1 stays OPEN.

The repairs, all applied on this branch:

* **R1 (Theorem 4.3 proof).** The last per-group line was justified by the
  pure threshold of the Definition 4.1 witness, but the note itself says
  the first firing pattern may differ from that witness and then only
  satisfies (T3). The conclusion `1/15` is correct because (T3) gives
  `4/60 = 1/15` directly; the pure-threshold algebra `112/(3*560) = 1/15`
  is what makes the witness pass (T3). The line is now split into these
  two statements.
* **R2 (Definition 4.1).** `S = C^m W` now says explicitly that `C` is
  the varying cycle and cites the structural form of the audited
  pair-balance notes ([x7-multi-506.md](x7-multi-506.md) Cor. 5.2).
  Whether every pair-balanced `J = 1` truth admits that form is not
  re-proved in the note, so `PB1` is the part in that form.
* **R3 (Sec. 7, verdict table, ledger).** The pure threshold is a
  sufficient criterion, not an exact characterization of the arm's
  runtime coverage (the same convention as [x7-tail-506.md](x7-tail-506.md)
  Sec. 6). The unproved boundary is `PB1 \ A3*`; the runtime remainder is
  a subset of it. "Exactly" was replaced by this wording.
* **R4 (Corollary 5.3).** The citation of the prior audit was "PASS"; the
  prior audit's verdict is PASS with repairs R1-R4
  ([x7-o1-arm-review-506.md](x7-o1-arm-review-506.md) §0). Corrected.
* **R5 (verdict table, item 2).** It cited Theorem 4.2 for the
  `(P-complete)` statement; that theorem is 4.3 (4.2 is the annihilating
  corollary). Corrected.

## 1. The arm: definition, variance, guard, work

### 1.1 Definition

Inside the audited tag-0 branch, on the training block, when the
difference graph is a single cycle `C` of length `p` (guard (G1) of
[x7-tail-506.md](x7-tail-506.md) Sec. 3.3), the note searches every
degree-3 pattern `P` with normalized offsets `(0,s,t)`,
`1 <= s < t <= L-1`, and letters in `{A,C,G,T}`
(`64 (L-1)(L-2)/2 <= 32 L^2` patterns; empty for `L < 3`). For such a
pattern with span `t` and `q = L - t >= 1` it computes

```
d_H(P) = sum_w c_H(w) 1[w matches P at (0,s,t)],   e_P = #windows on C matching P,
N_P    = |p d_{H-}(P) - e_P H_-|,
```

and fires only if (T1) (G1) holds, (T2) `N_P > 0`, and (T3)
`m N_P^2 >= 60 Var_P U^4` with `Var_P = 9 alpha^6/q + 1/4` (exact
rational). The selected pattern is the first passing in the fixed order.
For a fresh read `Y`, `Z_P(Y) = (1/q) sum_{j<q} M(a,Y_j) M(b,Y_{j+s})
M(c,Y_{j+t})`; each group outputs the eligible `H` minimizing
`|d_H(P)/H - zbar|` and a majority over `g = u+4` groups is taken, else the
arm abstains.

All of `p, H_-, d_{H-}(P), e_P` and the selected pattern are functions of
the training block; `U` is the estimator ceiling and `m` the group size.
Neither `h` nor `B` enters. This is the definition used by the audited
branch, and it is appended last before `ABSTAIN`.

### 1.2 Variance bound

I re-derived Lemma 2.2. Condition on the clean window `W`. A placement
summand is a product of three inverse-channel weights, each bounded in
absolute value by `alpha = 59/56`, hence `|X_j| <= alpha^3`. Two
summands `X_j, X_{j'}` share a read coordinate only if
`j - j' in {0, +-s, +-t, +-(t-s)}`, nine values; for each value there are
at most `q` pairs. Non-sharing summands are conditionally independent
given `W`. Hence, with `|Cov| <= sqrt(Var X_j Var X_j') <= alpha^6`,
`Var(sum_j X_j | W) <= 9 q alpha^6` and `Var(Z_P | W) <= 9 alpha^6/q`.
The conditional mean `E[Z_P | W]` is an average of clean-window match
indicators, hence in `[0,1]`, so its variance is at most `1/4`. Total
variance is the sum. This is exactly the `r = 3` case of the audited
Lemma 4.1 of [x7-balance-506.md](x7-balance-506.md), and `q >= 1` gives
`Var_P <= V3max = 9 alpha^6 + 1/4` (exact fraction
`387335047633/30840979456`, my verifier [A1-A2]).

The mean identity is the audited `q`-fold coverage count: over a uniform
start and a uniform placement, each cyclic occurrence of `P` is counted
exactly `q` times, so `E[Z_P] = d_h(P)/h`. It is unaffected by `h` or
`B` being unknown.

The author's verifier checks the constants entering the bound, not the
bound itself (its own docstring says it checks no analytical proof);
the bound is the argument above.

### 1.3 Guard

The Chebyshev step is exact: with `Var(zbar) = Var_P/m`,

```
Pr[|zbar - d_h/h| >= N_P/(2U^2)] <= 4 Var_P U^4/(m N_P^2) <= 4/60 = 1/15.
```

The majority bound is the audited lemma
`Pr[majority wrong] <= (4q(1-q))^{g/2}` at `q = 1/15`, i.e.
`56/225 < 1/4`, so `<= 2^{-g} = 2^{-u-4}`. My verifier checks the exact
binomial tail `<= 2^{-g}` for every `g = 7..200` (a check of the exact
tail; the lemma's proof covers all `g`), and the algebra
`(3/28) 560 = 60`, `4/60 = 1/15`,
`112/(3*560) = 1/15`.

### 1.4 Work: the triple count

This is the item to check most carefully, since the searched family is
`Theta(L^2)` per support window. The note does not evaluate all patterns
per read: the `Theta(L^2)` cost is a one-time training pass, and per read
only the single selected pattern is evaluated.

* Training pass: for each support window `w` and each offset pair
  `(s,t)`, one counter increment, i.e. `s (L-1)(L-2)/2 <= U L^2/2`
  increments, plus the `e`-counter on the varying cycle. The pass runs
  inside the fine stage only after the branch group guard
  `m >= 2^14 max(K_Q,K') U^4/L` (`K' = 2^14`) has passed, and `m <= n`;
  hence `nL >= mL >= 2^28 U^4` and

  ```
  (U L^2/2)/(nL) <= L^2/(2^29 U^3) <= 1/(2^29 U) < 1   (L <= U).
  ```

* Initialization and guard evaluation: at most `32 L^2` counters and
  patterns; `32 L^2/(nL) <= 32 L^2/(2^28 U^4) <= 1`. The exact rationals
  have numerators of `O(log U)` bits (`N_P <= 2U^2`) and denominators
  dividing `56^6 q m` times group sizes, i.e. `O(log n)` bits, so each
  exact operation is `O(1)` words.
* Per certification read: `Z_P` is `q <= L` products of three factors,
  `O(L)`. Selection is `O(gU) = O(n)` under the same guard
  (`gU <= n L/(2^14 U^3) <= n`), Euler spelling `O(UL)` (imported).

Off the passing path the imported saturated guards abstain within the
imported `O(nL)` accounting, as in the audited assembly. Total `O(nL)`
with an absolute constant; deterministic given the reads and blind to
`h` and `B`. **PASS.**

## 2. `(P-sound)` for every truth

The branch is the audited branch plus one method appended last. On the
training event `E` (failure `<= 2^{-u-7}`) the previously present methods
are sound by the audited assembly, each with per-run failure
`<= 2^{-u-4}`. Given the training block and `E`, the first firing method
is deterministic, so the budget is

```
Pr[E^c] + 2^{-u-4} <= 2^{-u-7} + 2^{-u-4} < 2^-u,
```

with no union bound over methods. For the triple arm, off `E` everything
is charged there; on `E`, if (T1)-(T3) fail it abstains. If they pass for
`P`, then `h` is eligible, adjacent candidate means differ by
`N_P/(H(H+p)) >= N_P/U^2` (both eligible lengths at most `U`, imported),
so a group output is wrong only if `|zbar - d_h/h| >= N_P/(2U^2)`;
Sec. 1.3 gives per-group `<= 1/15` and majority `<= 2^{-u-4}`. No
property of the truth beyond `h` eligible on `E` is used. Appending the
arm therefore does not break the existing tag-0 soundness budget at the
unchanged `52500 C_eff` scale. **PASS.**

## 3. `(P-complete)` on `A3*`

### 3.1 The definition

`PB1` is the set of truths `S in C_506 cap R3` with `L >= 400`,
`B >= |S|`, `u >= 3`, `n >= N_7(B,L,u)`, `D <= n/4`, such that on `E`:
the chain is nontrivial with `J = 1` and varying cycle length `p >= L`;
`S = C^m W` with `C` the varying cycle, `W` nonempty; and `S` is
pair-balanced against `C`. `A3*` is the subset of `PB1` where some triple
pattern satisfies the pure threshold

```
N_P(S)^2 >= 560 Var_P L / C',   Var_P = 9 alpha^6/(L-t) + 1/4,
N_P(S) = |p d_h(P) - e_P h|,
```

and `A3_ann` is the subset of `A3*` with `e_P = 0` and `d_h(P) >= 1`.

The definition is coherent with the arm: `e_P` is computed on the
varying cycle, `p` is its length, and the numerator identity
`p d_h - e_P h = p d_{H-} - e_P H_-` on `E` is Lemma 2.1. R2 records that
`S = C^m W` is a structural hypothesis (as in the audited pair-balance
notes), so `PB1` is a subset of the pair-balanced `J = 1` part rather
than a proved identification with all of it. This does not affect the
theorem, which is conditional on `PB1`.

### 3.2 Threshold and constants

If the witness satisfies the pure threshold then `N_P > 0`, so (T2)
holds. The imported absorption gives `m >= 3 C_eff U^4/(28L)` at
`n >= N_7` ([x7-residual-506.md](x7-residual-506.md) Sec. 4.1 as used in
[x7-tail-506.md](x7-tail-506.md) Theorem 3.4), so

```
m N_P^2 >= (3 C_eff U^4/(28L)) (560 Var_P L/C')
         = 60 (C_eff/C') Var_P U^4 >= 60 Var_P U^4,
```

which is (T3). The arithmetic `3*560/28 = 60` is exact. The same
inequality gives per-group `<= 1/15` for the witness, while the firing
pattern only needs (T3) (`4/60`); this is repair R1.

Corollary 4.2 is correct: for an annihilating pattern `N_P = p d_h` with
`d_h >= 1` and `p >= L`, so `N_P^2 >= L^2`, and `L >= 560 Var_P/C'`
follows from `L >= 400`, `Var_P <= V3max` and
`560 V3max <= 400 C'` (exact, my verifier [A3]).

### 3.3 Sample size

At `n >= N_7 = ceil(C_eff B^4 u/L)`, `U >= B >= h` and the absorption
holds; the group guard on the home class also follows from `N_7` and
`12 C_eff - 56*2^14 max(K_Q,K') >= 7` (imported,
[x7-residual-506.md](x7-residual-506.md) Sec. 2.3). `N_7 <= c_eff N*` is
`X5(2)`. No selector call is added, so `C_eff`, `C_{0,7}^{eff}`,
`c_eff`, `Q <= 1021` and `C = 2^4149` are unchanged.

### 3.4 What fails and what does not

The only failing step is the justification of the final per-group
`1/15` for the firing pattern (R1); the conclusion is true from (T3).
There is no counterexample to the theorem: the firing pattern always
satisfies (T3), and (T3) alone gives `1/15`. **PASS with repairs R1, R2,
R5.**

## 4. The audit family

### 4.1 The `CCC` pattern at `(0,1,3)`

At `p = 401`, `C = A^397 C A C C`, the base `C` occurs at residues
`{397,399,400}`. A match of `(C,C,C)` at `(0,1,3)` needs `x, x+1` both in
that set; the only adjacent pair is `(399,400)` (the pair `(400,0)` fails
at residue `0 = A`), and then `x+3 = 402 = 1 mod 401` is `A`. Hence
`e = 0`. In `W = A^397 C C A C` the start at `397` has letters
`W_397 W_398 W_400 = C C C`, so `d^(m) >= 1` in every `S_m`. My verifier
finds `d^(m) = 1` directly for `m = 1..6`, and the insertion identity
with `e = 0` extends this to every `m`. The numerator is
`401 d^(m) >= 401` (not `= 401` from the general argument; `= 401` for
the checked `m`).

### 4.2 The insertion lemma

I re-read the proof of Lemma 5.1. Write `S_{m+1}` in the cyclic order
`W | C_new | C^m`. For a window of length `ell <= p`:

* a start in `C^m` sees `C^m` then `W` then a `C` block in both `S_m`
  and `S_{m+1}` (the block after `W` is `C` in both), so its window is
  unchanged;
* a start in `W` sees a `C` block after `W` in both, unchanged;
* a start in `C_new` crosses into `C^m` (never `W`, since `ell <= p`), and
  `C^m` begins with `C`, so its window is the corresponding `C^infty`
  window.

So the length-`ell` multiset of `S_{m+1}` is that of `S_m` plus the `p`
windows of `C^infty`, and every pattern count differs by its residue
count `e_P`. Correct.

My verifier checks the identity for every triple pattern at `p = 7..12`
and `m = 1 -> 2, 2 -> 3`, and the equivalent window-multiset identity
`mult(C^{m+1}W) = mult(C^m W) + mult(C)` at `p = 401` for `m = 1..4`
(which gives every triple pattern at `p = 401`). A wording point: the
`e_P` of Lemma 5.1 is a residue count, not a distinct-window count in
general (at `ell = 4` the window `AAAA` repeats); the note's identification
with the arm's distinct-window count uses the distinctness of the
length-`L` windows of `C`, which is imported and checked ([B5]).

### 4.3 "For every m"

The pattern facts hold for every `m`, but membership in `A3*` does not.
`A3*` is a subset of `PB1`, hence of `C_506 cap R3`: at `m = 1`,
`h = 802 < K`, and all 802 windows of `C W` have multiplicity one, so
there is no heavy edge and `J = 0`, not `PB1`'s `J = 1` (my verifier
[L1-L2]). This is not a counterexample to the note: Corollary 5.3 states
`{C^m W : m >= 1} cap PB1 subseteq A3_ann` and says explicitly that PB1
membership is not asserted for arbitrary `m`; the explicit audit instance
is in `PB1`. The ledger and gap-map sentence "the audit family lies in
`A3*`" is true of the instance, not of every `m`.

### 4.4 Is `A3*` correctly described?

`A3*` is exactly the set of `PB1` truths where some triple numerator
passes the pure threshold; that is a sufficient criterion for the arm's
`N_7` coverage and not an exact characterization of its runtime coverage
(R3). `A3_ann` is the subset with an annihilating triple pattern, and
Corollary 4.2 shows every annihilating triple pattern on a `PB1` truth is
in it. The description is correct with the Sec. 7 wording repair.
**PASS with repair R4.**

## 5. Scope

The note claims no milestone completion, no Lean result and no manuscript
change; its verdict table marks the whole-`PB1` item NOT PROVED and the
milestone item NOT CLAIMED. The gap-map O1 entry remains OPEN and the
label of E10 is unchanged. The remainder is stated as `PB1 \ A3*`; R3
records that this is the unproved boundary and that the runtime remainder
is a subset. Nothing is upgraded. **PASS with repair R3.**

## 6. Evidence and limits

* The analytical imports (dense coarse stage, monotone chain, absorption,
  branch assembly, the earlier arms, the majority lemma, pair-balance gcd)
  are audited in the notes named above and are used at their stated
  scope; I re-read the exact statements used here.
* The finite checks are evidence for the named instances only. The
  `forall L >= 400` steps are the monotonicity arguments of Sec. 3.2.
* The `C`-window-count route of Sec. 6 is examined and not proved. Its
  failures are for the named statistic and bounds only: the generic
  full-window guard fails on the audit family (my verifier [A11] confirms
  it exactly), direct evaluation is `Theta(pL)` per read, and the
  training-`z` box error `p/(64U)` exceeds the half-gap
  `p Lambda_-/(2U^2)` when `U >= 32 Lambda_-` (audit family
  `Lambda_- = 401`). No impossibility is claimed for sharper analyses.
* No Lean, no kernel check, no manuscript change.

## 7. Verifier

[`verify_506_x7_o1_tag0_audit.py`](verify_506_x7_o1_tag0_audit.py), 60
exact checks, passes in about one second: [A] the constants (exact
`alpha^6`, `V3max`, the endpoint `560 V3max <= 400 C'`, the `L = 400`
threshold `< 1`, the guard algebra, the majority binomial tail for
`g = 7..200`, the search-ratio endpoint, the full-window guard failure);
[B] the `p = 401` words (`C`, `W` primitive, `W` not a rotation of `C`,
distinct `C`-windows at length `L`, `e_P = 0`, `d^(m) = 1` and numerator
`401` for `m = 1..6`, pattern insertion); [C] the all-pattern insertion
identity at `p = 7..12`; [D] pair balance and its `m`-extension;
[E] the window-multiset identity; [F] the bouquet structure of `C W`;
[G] the audit-instance parameters (`h`, `gcd`, `K`, `K4`, `R3`, `(D)`,
`N_7 >= 4D`, the `c_eff N*` algebra); [I] the eligibility box at
`h - kp`, `k = 0,1,2` (rounding on the whole event, `z_min`, total,
balance); [K] the arm's guard and per-group algebra on the instance;
[L] the `m = 1` non-membership. For [I] it uses the audited window
multiset `M_AUD 1_C + 1_Y` rather than materializing the word (the
insertion is checked separately).

## Ledger

**Question.** Independently audit the degree-3 tag-0 arm of
[x7-o1-tag0-506.md](x7-o1-tag0-506.md): its definition, variance bound,
guard and `O(nL)` work; `(P-sound)` for every truth at the unchanged
`52500 C_eff` budget; `(P-complete)` on `A3*` with its threshold, sample
size and constants; the `CCC`/`(0,1,3)` and insertion claims for the
audit family; and the scope (O1 OPEN, remainder `PB1 \ A3*`, nothing
upgraded).

**Result.** All five items pass; repairs R1-R5 are applied. The variance
bound `9 alpha^6/q + 1/4` is correct, the guard gives `1/15` and the
majority `2^{-u-4}`, the soundness budget is unchanged, and the
`Theta(L^2)` triple search is `O(nL)` on the passing path because the
group guard gives `nL >= 2^28 U^4`. `A3*` is a sufficient triple-active
part of `PB1`; the audit instance lies in `A3_ann`, while the every-`m`
pattern fact does not give every-`m` `A3*` membership (m=1 is not in
`PB1`). The remainder wording was repaired to the sufficient-threshold
convention.

**Epistemic class.** Independent audit with exact finite computation (my
verifier) over the note's analytical proofs; no Lean; no manuscript
change. The variance, coverage, guard and cost arguments are re-derived
here, not merely re-run.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; the audited imports at their stated scopes; fixed
`Q <= 1021` with `C = 2^4149`.

**Evidence.** This note; `verify_506_x7_o1_tag0_audit.py` (60 checks,
passes); rerun of the repaired `verify_506_x7_o1_tag0.py` (37 checks,
passes); `verify_506_m2_gap_map.py` (OK); `scripts/check-research-docs.py`
(passes).

**Failed approaches.** Treating `A3*` as the exact runtime remainder:
the pure threshold is sufficient only, and the arm can fire at runtime on
part of `PB1 \ A3*` (repaired wording, not a theorem). Treating
"the audit family is in `A3*` for every `m`" literally: at `m = 1` there
is no heavy edge and `h < K`. Justifying the firing pattern's `1/15` by
the witness's pure threshold: replaced by the direct (T3) derivation.

**Recommended next packet.** As in the note: either (a) prove that no
triple-balanced pair-balanced singleton-fibre truth exists at
`L >= 400` (extending Theorem 4.3 to all of `PB1` at `L = 400` and up to
the exact threshold-`<1` range), or (b) a costed degree-4 arm for the
triple-balanced remainder, or (c) an explicit triple-balanced `PB1` truth
in `C_506`. Part (iv) (`not (D)`, `D > n/4`) remains the separate
coarse-stage obligation.

**Branch and commit.** `research/506-s50-o1tag0audit-20261215`, based on
`origin/research/506-s50-o1tag0-20261215` at `d77783ed` with
`origin/optimal-noisy` at `4ddf082e` merged; this note, the independent
verifier, the R1-R5 repairs to [x7-o1-tag0-506.md](x7-o1-tag0-506.md) and
the O1 `AUDIT-STATUS` update of [m2-gap-map-506.md](m2-gap-map-506.md) are
committed on it (signed).

Overall for merge into `optimal-noisy`: **PASS with repairs**
