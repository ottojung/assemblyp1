# Independent audit: m2-plugin-506.md (Theorem P and Proposition R)

**Date:** 2026-12-23
**Branch:** research/506-s51-pluginaudit-20261223
**Base:** origin/research/506-s51-plugin-20261223 (target `d0e0ccf9`), merged with origin/optimal-noisy before push
**Audit target:** [m2-plugin-506.md](m2-plugin-506.md) and [verify_506_m2_plugin.py](verify_506_m2_plugin.py) at `d0e0ccf9c2f619f73a704a6a8892b7c97ea293b1`
**Scope lock:** exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rate, no general lower bound, no milestone-2 completion claim.

## Method

I re-derived every claim of the target note from the definitions in
[m2-gap-map-506.md](m2-gap-map-506.md) §1, composition3-promise-506.md §1.2 and
§X5, and [clean-operational-minimax-506.md](clean-operational-minimax-506.md)
("Exact statement", "Operational model"), then tried to break the argument
(counterexample search to the factor `3`, quantifier slips in `B` and `delta`,
the `B = L` boundary of `F`, the empty-set case of `B_hat`). I also reran the
target verifier and wrote an independent exact verifier,
[verify_506_m2_plugin_audit.py](verify_506_m2_plugin_audit.py) (standard
library only, no shared code, `136617` checks), which models the chain of
Theorem P and Proposition R on finite monotone yardsticks instead of checking
tautologies.

**Bottom line: Theorem P is correct.** The merged
[m2-stat-core-506.md](m2-stat-core-506.md) headline is superseded once this
note is merged, and gap map §4 entry 13 records that.

## Item verdicts

### 1. Definitions - PASS

- `N*` matches the merged record: class `C_506(L)` with `L <= |S| <= B`,
  randomized computationally unrestricted comparator that may depend on
  `B, L, delta` (and `m`), supremum rotation error `<= delta`
  (composition3 §1.2; gap map §0). The note's "least `m`" is the record's
  `inf` over `n >= 0` because the feasible set is upward closed in `m`
  (Lemma 1(a)); the `N* = infinity` convention is the empty-set case. The
  note does not spell this equivalence out, but it is not an error.
- The class is the same at `epsilon = 0` and `epsilon = 1/20`: `C_506(L)` is
  defined without reference to `epsilon`, and the clean milestone's class is
  the same primitive singleton-fibre class. So Lemma 3's simulation compares
  the same class at both rates.
- Confidence input: `s = ceil(log2(1/delta))` is the clean operational
  model's confidence tape, and `T` describes `A` as receiving `delta`. An `A`
  that receives `s` satisfies `T` by defining `A'(...) := A(..., s, ...)`,
  and the guarantee `delta_s <= delta` holds for every `delta` with that
  `s`. Consistent.

### 2. Lemmas 1 and 2 - PASS

- Lemma 1(a): ignoring extra reads preserves the law of the first `m` reads
  and only needs `n`, which the estimator has; valid for randomized
  comparators. (b) and (c) are class inclusion and delta monotonicity.
- Lemma 2: blocks of consecutive reads are iid, because the reads are iid,
  and the three internal randomizations are independent. For fixed `S` each
  block errs with probability at most `delta`, so
  `Pr[at least two blocks wrong] = 3 delta^2 (1-delta) + delta^3 <= 3 delta^2 <= 3 delta/8 < delta/2`
  for `0 < delta <= 1/8` (`3 delta^2 <= 3 delta/8` iff `delta <= 1/8`;
  `3 delta/8 < delta/2`). The exact threshold of `3 delta^2 <= delta/2` is
  `delta <= 1/6`, checked exactly.
- Tie rule: if at least two blocks are right, their class is `S`'s class and
  it is the unique class holding two outputs; the fallback `W_1` is used only
  when no class holds two. Exhaustively checked over all `4^3` triples of
  abstract classes: the rule always returns the true class when at least two
  outputs are true, and a two-output class is always unique.

### 3. Lemma 3 - PASS

- The simulation is correct: applying iid `1/20` substitution to every base of
  every clean read gives exactly the `epsilon = 1/20` read law (the channel
  `K(a,a) = 19/20`, `K(a,b) = 1/60`), and the noisy comparator applied after
  the channel is a valid clean comparator at the same `m`. The direction is
  the right one: the clean problem is easier, so `N*_0 <= N*`.
- The Lean-verified clean lower bound (PR #531, clean-operational-minimax
  "Exact statement") is `N*_0(B,L,delta) >= F log(1/delta)/24` with
  `F = B^2(B-L)/L` for `B > L`, at the same class and delta range. `F` is
  strictly increasing in `B` and unbounded, so `N*(B,L,delta) -> infinity`.
- Hence `{B >= L : N*(B,L,delta) <= n}` is finite. The note's statement is
  correct; the explicit bound is what the `B` search needs, see R-M2PL-1.

### 4. Theorem P and its proof - PASS

- The chain is correct: `delta/2 < delta_s <= delta`; Lemma 1(c) gives
  `N*(B,L,delta_s) <= N*(B,L,delta/2)`; Lemma 2 gives
  `N*(B,L,delta/2) <= 3 N*(B,L,delta) <= n`. So `B` qualifies, `B_hat >= B`
  by monotonicity (Lemma 1(b)), `S in C_B` is contained in `C_{B_hat}`, and
  `T_hat` errs with probability at most `delta_s <= delta` on every truth of
  `C_{B_hat}`, in particular on `S`.
- The case where no `B` qualifies: it is reached only when the hypothesis
  fails (`N* = infinity`, or `n < 3 N*(B,L,delta)`), because under
  `n >= 3 N*(B,L,delta)` the set contains `B`. The fixed-word fallback only
  makes `A` total.
- `A` is length-blind: it uses `n`, `L`, `s` and the reads, and computes
  `B_hat` internally; it never receives `h` or `B`. It satisfies `T` except for
  the runtime clause, with `C = 3`, uniformly in `L >= 2`, `B >= L` and
  `0 < delta <= 1/8`.
- `N_A` has to be read without the runtime budget (the note says "without its
  runtime clause"), since `A` is not `O(nL)`; the theorem's error statement
  is self-contained and needs no such definition.

### 5. Computability - PASS with repairs R-M2PL-1

The LP is finite and rational, but the paragraph should state the three
bounds that make the search terminate; all are short and all are true:

- the output alphabet can be restricted to the rotation classes of `C_B`
  plus one default word, so the LP is finite;
- a rational-data LP that is feasible has a rational feasible point (a
  vertex), so exact rational LP decides it;
- to decide `N*(B,L,delta_s) <= n` it suffices to test `m = 0..n` (upward
  closure), so the `m` search terminates without a finiteness proof of `N*`;
- the `B` search stops at the least `B` with `F(B) > 24n`: `N* >= F log(1/delta_s)/24`
  and `log(1/delta_s) >= log 8 > 1` because `e < 3 < 8` (the exact series
  bound is in the audit verifier), so `F > 24n` forces `N* > n`.

The `[proved]` label is right in the mathematical sense (no efficiency
claim).

### 6. Proposition R - PASS with repairs R-M2PL-2, R-M2PL-3

- The proof is correct as a conditional: from `n >= 3 K K' N*(B,L,delta)`,
  `K' N~(B,L,s) <= K K' N*(B,L,delta_s) <= 3 K K' N*(B,L,delta) <= n`, so
  `B` qualifies and `B <= B_hat`; and `K' N*(B_hat,L,delta_s) <= K' N~(B_hat,L,s) <= n`,
  so `A_{B_hat}` applies to `S in C_B subset C_{B_hat}`.
- Both halves of (a) are used, for different steps: `N~ <= K N*` to make `B`
  qualify, and `N* <= N~` to apply `A_{B_hat}`. The note does not say this.
- "Nondecreasing in `B`" is needed only for computing `B_hat` in `O(nL)`
  (binary search); correctness does not use it. The `O(nL)` computability of
  `B_hat` is part of (a) and is needed for the runtime clause. As stated,
  (a) also silently presupposes an `O(nL)`-computable `N~`.
- The explicit `N~` of the discussion needs a piecewise definition: at
  `B = L` the scale is `L(t + ln L)` (X5(3)-X5(4)), while `B^4 t/L = L^3 t`
  is the wrong scale; for `B > L` the canonical `N~ = C B^4 t/L` has
  `N* <= N~` exactly by X5(5) and `N~ <= K N*` by X5(2). The junction
  `B = L -> L+1` must be checked to be nondecreasing with the chosen
  constants; it is not automatic. "Exactly X5(5)" is true for that canonical
  choice.
- O8 judgement: X5(5) is indeed the missing upper bound for that route, so
  O8 becomes relevant for routes through Proposition R. This is a judgement
  about a conditional route, not a new bound: O8 stays OPEN and its label is
  unchanged, and Theorem 3.1'' still does not use X5(5).

### 7. Section 4 consequences - PASS with repairs R-M2PL-4, R-M2PL-5

- Headline: justified in substance. Once this note is merged, "NOT KNOWN to
  be achievable" is false. But m2-stat-core's sentences are explicitly about
  the merged notes ("The merged notes do not prove..."), so the correction is
  pending the merge of this note and should distinguish "the target is
  achievable (Theorem P)" from "the merged record proves it". Also
  "exponential-time" is a loose label: the LP ranges over `4^(L n)` read
  tuples, so "computable but astronomically slow" is more accurate.
- `O3`/`O5` class: not established. The gloss "(would remain even with
  unbounded running time)" is this note's reading, not a definition in
  m2-stat-core, whose classes are judgements. Theorem P removes the
  target-level statistical obstruction, but it does not discharge `O3`'s or
  `O5`'s own `(P-complete)`/`(P-sound)` obligations, nor the `h = L`
  convolution equivalence. Reclassifying them as "ALGORITHMIC or INTERFACE"
  is a taxonomy judgement; their labels should be kept and annotated
  instead.
- Overclaims: none of the forbidden kind. The note says no leaf closed, M2
  not claimed, no Lean, and no `O(nL)` claim for `A`; Proposition R is
  explicitly conditional. §4.3 ("computation only") is marked as a
  judgement; it should be read as "no statistical obstruction to the target
  remains".

### 8. Verifier - PASS with repair R-M2PL-6

- Rerun: `python3 docs/research/verify_506_m2_plugin.py` prints
  `OK: 30954 exact checks passed`.
- Non-vacuous: the delta grid is nonempty and contains dyadic and
  non-dyadic values; the Lemma 2 inequality, the `delta_s` bracket,
  `s >= 3`, the channel probability/spectrum/determinant checks and the `F`
  monotonicity checks are real (the `1/5` control is outside the lemma's
  range and correctly fails).
- Vacuous: the "factor composition" checks are tautologies
  (`K K' 3 == 3 K K'`, `K' K <= 3 K K'`), and the "model check" loop only
  checks monotonicity of `s`, not the chain
  `N*(delta_s) <= N*(delta/2) <= 3 N*(delta)`. The note's Evidence line says
  the verifier checks "the composition of factors in Theorem P and
  Proposition R"; that is an overstatement. Either model the chain or
  narrow the line.
- The verifier also does not check the stopping bound or the piecewise `N~`;
  the audit verifier
  [verify_506_m2_plugin_audit.py](verify_506_m2_plugin_audit.py) models the
  chain and the stopping bound instead.

## Overall verdict

**PASS with repairs R-M2PL-1..R-M2PL-6.** Theorem P (and Lemmas 1-3) is a
correct proof that the M2 statistical target holds with unrestricted running
time and `C = 3`. Proposition R is a correct conditional reduction. The
runtime clause, the leaves and M2 are untouched.

## Repairs

- **R-M2PL-1 (computability, §3):** state the finite output alphabet, the
  rational vertex of a feasible rational LP, the `m <= n` bound of the `m`
  search, and the explicit `B` stopping bound `F > 24n`.
- **R-M2PL-2 (Proposition R discussion, §5):** give the piecewise explicit
  `N~` (B = L: the X5(3)-X5(4) scale; B > L: `C B^4 t/L`), check the junction
  monotonicity, and note that both halves of (a) are used, for different
  steps.
- **R-M2PL-3 (Proposition R statement, §5):** say that monotonicity is used
  only to compute `B_hat` in `O(nL)`, not for correctness, and that (a)
  presupposes `N~` is `O(nL)`-computable.
- **R-M2PL-4 (§4.1):** phrase the headline correction as pending the merge
  of this note, keep m2-stat-core's "about the merged notes" reading, and
  replace "exponential-time" by "computable, astronomically slow".
- **R-M2PL-5 (§4.2):** drop the reclassification of `O3`/`O5`; record only
  that Theorem P removes the target-level statistical obstruction, while the
  leaves' own obligations and labels are unchanged.
- **R-M2PL-6 (verifier):** replace the tautological factor checks by a model
  of the chain `N*(delta_s) <= N*(delta/2) <= 3 N*(delta)` (and of the
  `B_hat` step), or narrow the Evidence line.

No gap-map `AUDIT-STATUS` entry is needed: no `ENTRY` block and no label was
changed. The gap map correction is §4 entry 13.

## Checks run

- `python3 docs/research/verify_506_m2_plugin.py` -> `OK: 30954 exact checks passed`
- `python3 docs/research/verify_506_m2_plugin_audit.py` -> `OK: 136617 exact audit checks passed`
- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK` (after the §4 entry)
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`

## Ledger

**Question:** Is Theorem P correct - is the M2 statistical target achievable at exactly `epsilon = 1/20` by a length-blind estimator with unrestricted running time - and does Proposition R correctly reduce the `O(nL)` version?

**Result:** Yes for Theorem P: PASS with repairs. `N_A <= 3 N*(B,L,delta)` uniformly in `L >= 2`, `B >= L`, `0 < delta <= 1/8`, by a computable, randomized, length-blind plug-in estimator. Proposition R is a correct conditional reduction (repairs R-M2PL-2, R-M2PL-3). The `O(nL)` clause is not addressed and no leaf is closed.

**Epistemic class:** Audit of a research note. Theorem P, Lemmas 1-3 and Proposition R are re-derived here as mathematics (not Lean-checked). The `O3`/`O5` class question and the route statements are judgements. No leaf closed, M2 not claimed, no `O(nL)` claim.

**Assumptions:** The #506 scope lock; `N*` and `T` as in gap map §1 and composition3 §1.2; the clean milestone's operational confidence encoding `s = ceil(log2(1/delta))`; randomized estimators allowed; the Lean-verified clean lower bound imported as stated in clean-operational-minimax-506.md.

**Evidence:** The re-derivations in the item sections; [verify_506_m2_plugin_audit.py](verify_506_m2_plugin_audit.py) (standard library only, no shared code, `136617` exact checks); the target verifier rerun; the gap map and its verifier.

**Failed approaches:** Tried to break Theorem P with a counterexample to the factor `3` (none: `3 delta^2 <= delta/2` holds on the whole range, threshold `1/6`), with `delta_s` close to `delta/2` (the ratio can approach `1/2`, which makes `3` essentially tight but never violated), with an empty `B_hat` under the hypothesis (impossible by the chain), with `B = L` (where `F = 0`; a single point stays finite), and with a quantifier slip in `B` (none: `A` is length-blind and `B_hat` is internal). No attempt succeeded; the only defects are the repairs above.

**Recommended next packet:** Write the explicit piecewise `N~` with its junction monotonicity and the `O(nL)` `B_hat` computation (R-M2PL-2/R-M2PL-3), and re-rank `O8` for the Proposition R route. The known-bound `O(nL)` algorithm (b) remains the main M2 target.

**Branch and commit:** `research/506-s51-pluginaudit-20261223`, based on `origin/research/506-s51-plugin-20261223` at `d0e0ccf9`; this note and `verify_506_m2_plugin_audit.py` are committed there (signed commit, Co-authored-by per AGENTS.md).
