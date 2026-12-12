# Independent Lean review of the `B = L` uniqueness and estimator modules (#506 milestone 3)

Status: **independent review**. Session 49, 2026-12-12, reviewer branch
`research/506-s49-bl4rev-20261212`, based on `origin/optimal-noisy` at
`c7dad083` (newest tip at review time). The reviewer did not write the
reviewed files. This review claims no new bound, estimator, runtime result, or
milestone completion; milestone 2 remains open and the runtime part of
milestone 3 is not addressed.

Reviewed branch (not edited): `origin/research/506-s49-leanbl4-20261212` at
`797c4fa6ad029e19f1828838a77b014be1be7035` ("#506 milestone 3: §4.3
uniqueness for L ≤ 9 and the §4.4 estimator in Lean"), containing

* `AssemblyP1/Noisy5BLUniqueness.lean` (138 lines),
* `AssemblyP1/Noisy5BLDecoder.lean` (488 lines),
* `docs/research/noisy5-bl-uniqueness-lean-506.md` and
  `docs/research/verify_506_s49_bl_uniqueness.py`,
* 17 added lines in `AssemblyP1.lean` (2 imports and 15 `#print axioms`
  endpoints).

Context read first on `origin/optimal-noisy`:
`AssemblyP1/Noisy5BLUpperConcentration.lean`, `AssemblyP1/Noisy5BLTail.lean`,
`AssemblyP1/Noisy5BLStatistic.lean`, [noisy5-bl-upper-bound-lean-506.md](noisy5-bl-upper-bound-lean-506.md),
[noisy5-bl-upper-tail-506.md](noisy5-bl-upper-tail-506.md) and the independent
[noisy5-bl-tail-lean-review-506.md](noisy5-bl-tail-lean-review-506.md), plus the
audited mathematical note [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
§4.3–§4.4 and its audit
[full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md).

Scope lock (unchanged,
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): issue #506,
exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This packet does not change the goal, considers no other noise rate, and
claims no general lower bound.

## Verdict summary

| Item | Verdict |
|---|---|
| 1. `lake build` of exactly the two modules, source re-elaboration, no forbidden tokens, 15 axiom endpoints | **FAIL for `Noisy5BLDecoder`; PASS for `Noisy5BLUniqueness`.** The decoder does not build under the repository's `autoImplicit false`. No forbidden token. All 15 endpoints show only `propext`, `Classical.choice`, `Quot.sound` when `autoImplicit` is at Lean's default `true`; only the 3 uniqueness endpoints are checkable under the project setting. |
| 2. Fidelity to §4.3/§4.4 | **PASS.** `DcountW`, `ProfileEq`, `UniqueProfile` match the audited statements exactly; `uniqueProfile_of_le_nine` is a real kernel-checked proof, not a finite search; the estimator chain and `Nstar5` statements match the note with `epsilon = 1/20`, the audited constants, and no `hper`. Caveat: the decoder statements are ill-formed under the project's language settings (item 1). |
| 3. Registration and clean merge into newest `optimal-noisy` | **PASS for registration and for merge cleanliness.** Qualification: the one merge commit in `origin/optimal-noisy..797c4fa` merges `leanbl3`, not only `optimal-noisy`; content-wise it adds nothing beyond `optimal-noisy`. |
| 4. Open items | **PASS: documented.** General-`L` uniqueness and runtime remain open. A short list of unsupported note statements is in §4. |

## 1. Build and kernel check

The reviewed commit was extracted into the reviewer worktree with
`git show 797c4fa:AssemblyP1/<file>`; `diff` against the git object confirms
the extracted files are byte-identical. The worktree is based on
`origin/optimal-noisy`, where `Noisy5BLStatistic`, `Noisy5BLTail` and
`Noisy5BLUpperConcentration` are the same files as at `797c4fa` (checked with
`git diff origin/optimal-noisy 797c4fa -- AssemblyP1/Noisy5BL*.lean`), so the
target modules were checked against exactly the reviewed dependencies.
Mathlib and the other packages are the pinned ones from `lake-manifest.json`
(the Lean toolchain is `leanprover/lean4:v4.34.0`).

### 1.1 `lake build` of exactly the two modules

```
lake build AssemblyP1.Noisy5BLUniqueness
  ✔ [9153/9153] Built AssemblyP1.Noisy5BLUniqueness (4.4s)
  Build completed successfully (9153 jobs).

lake build AssemblyP1.Noisy5BLDecoder
  ... error(lean.unknownIdentifier): Unknown identifier `n` ...
  Some required targets logged failures:
  - AssemblyP1.Noisy5BLDecoder
  error: build failed
```

The 9153 jobs are Lake replaying the pre-existing dependency graph; the only
module compiled in the first command is the reviewed `Noisy5BLUniqueness`.
The second command compiles the reviewed `Noisy5BLDecoder` and fails.

### 1.2 The decoder defect

The failure is not a timeout or a cache artifact: with
`lake env lean -DautoImplicit=false AssemblyP1/Noisy5BLDecoder.lean` the same
29 error lines appear (26 `Unknown identifier 'n'`, one failed `have`
inference, two unsolved goals), beginning at

```
AssemblyP1/Noisy5BLDecoder.lean:176:56: error(lean.unknownIdentifier): Unknown identifier `n`
```

The root cause is that `n` is used but never bound in two signatures:

```
theorem goodEvent_imp_matches (S : DNAGenome) (hn : 0 < n)          -- line 176
theorem matches_imp_counts (S : DNAGenome) (hn : 0 < n) ...          -- line 250
```

Both need `(n : ℕ)`. The later failures in `isRot_estimator_of_good`
(lines 321 and 328) are consequences of these two broken declarations. The
file is otherwise fine: with Lean's default `autoImplicit true` it elaborates
with no error, so the defect is exactly the missing binder under the
repository's `autoImplicit false` setting (`lakefile.lean`).

### 1.3 Source re-elaboration with `lake env lean`

```
lake env lean AssemblyP1/Noisy5BLUniqueness.lean                        EXIT 0
lake env lean AssemblyP1/Noisy5BLDecoder.lean                           EXIT 0
lake env lean -DautoImplicit=false AssemblyP1/Noisy5BLUniqueness.lean  EXIT 0
lake env lean -DautoImplicit=false AssemblyP1/Noisy5BLDecoder.lean     EXIT 1 (29 errors)
```

`lake env lean` supplies `LEAN_PATH` but does **not** apply the package's
`leanOptions`, so the decoder's EXIT 0 is only at Lean's default
`autoImplicit true`; it is not a pass under the project's committed
configuration. This distinction is why the `lake build` result above is the
controlling one.

### 1.4 Forbidden tokens

Word-boundary search over both reviewed modules at `797c4fa` finds no
`sorry`, `admit`, `axiom`, `native_decide`, `opaque` or `unsafe`.

### 1.5 The 15 `#print axioms` endpoints

`AssemblyP1.lean` at `797c4fa` registers exactly the 15 endpoints expected
(3 in `Noisy5BLUniqueness`, 12 in `Noisy5BLDecoder`). Repeated in a checker
file under Lean's default `autoImplicit true`, every one reports

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

and nothing else. Under the project's `autoImplicit false`, the decoder never
elaborates, so the 12 decoder endpoint lines cannot be checked by `lake build`;
the 3 uniqueness endpoints are checkable and clean.

## 2. Fidelity to the audited note

### 2.1 §4.3 uniqueness

* `DcountW w c t = #{x : w (x + t i) = c i ∀ i}` is exactly
  `D_{t,c}(S) = #{x : S_{x+t_i} = c_i ∀ i}` of §4.1/§4.3, on the circular
  word `Fin L → DNA`. `Dcount_eq_DcountW` is `rfl`.
* `ProfileEq` quantifies over every order `1 ≤ r ≤ 9`, every injective
  offset tuple and every pattern. That is the audited hypothesis ("same
  one-hot counts of order ≤ 9 at distinct offsets"), with no extra
  restriction. `ProfileEq0` fixes `t 0 = 0`; `DcountW_shift` proves the joint
  shift invariance, and `profileEq_of_profileEq0` derives `ProfileEq` from
  `ProfileEq0`.
* `UniqueProfile L hL := ∀ w w', ProfileEq w w' → IsRot hL w' w` is exactly
  Theorem 4.3 ("if `S,S'` have the same one-hot counts of order ≤ 9 at
  distinct offsets, then `S'` is a rotation of `S`"). Nothing stronger is
  hidden: no primitivity, length, or spectrum hypothesis; `0 < L` is only the
  nonemptiness needed to index `Fin L`.
* `uniqueProfile_of_le_nine` covers every word of length `1 ≤ L ≤ 9` and is
  **not** a finite computation. At `t = id` and pattern `w`, the profile
  contains the order-`L` count; `self_count_pos` shows `D_{t,w}(w) > 0` at
  `x = 0`, and `Finset.card_pos` turns an equal count for `w'` into a witness
  `x` with `w'(x+i) = w(i)` for all `i`, i.e. a rotation. The proof is
  kernel-checked by the successful `lake build` above.

### 2.2 §4.4 estimator

* `Q0` is the normalized family (order in `Finset.Icc 1 9`, injective offsets
  with `t 0 = 0`, all patterns). `card_Q0_le` injects it into
  `(Fin (r-1) → Fin L) × (Fin r → DNA)` by dropping `t 0 = 0`, so its
  cardinality is at most `∑_{r≤9} 4^r L^{r-1} = Qcnt L`, matching §4.1.
* `simultaneous_success_of_query0` instantiates the already-reviewed
  `simultaneous_success_of_statistic` on `Q0`; there is no `hper`, and the
  per-query tail is discharged by `per_query_tail_noisy`. The threshold is
  exactly `n ≥ 14000·L·(log₂(1/δ) + ln L)`.
* `GoodEvent` is `|∑ᵢ (T - D/L)| < n/(2L)`, which is
  `|L·avgT - D| < 1/2`. `goodEvent_imp_matches` proves the truth matches on
  that event; `matches_imp_counts` proves any match has the truth's counts
  (triangle inequality gives `< 1`, then `nat_eq_of_abs_sub_lt_one`).
* `isRot_estimator_of_good` turns the normalized profile equality into
  `ProfileEq0`, then `ProfileEq` (via `profileEq_of_profileEq0`), and applies
  `huniq`. `isRotation_estimator_of_good` transports the word rotation to
  `IsRotation` of genomes.
* `estimator_success_prob` is `1 - δ ≤ Pr[IsRotation (estimator) S]`, with the
  monotonicity step inlined over the unfolded `eventProb`; the case split uses
  exactly `isRotation_estimator_of_good`, and nonnegativity of the tuple
  likelihood in the remaining case. `eventProb_not_isRotation_le` is the
  complementary error bound `≤ δ`.
* `deterministic_feasible5` embeds a deterministic estimator as a
  point-mass kernel in `Feasible5`; `feasible5_estimator` instantiates it at
  `n = ⌈14000·X⌉`, `X = L·(log₂(1/δ) + ln L)`. `Nstar5_full_length_le` then
  gives `Nstar5 ≤ n ≤ 15000·X` (`X_ge_six`, `ceil_14000_le`), and
  `Nstar5_full_length_le_of_le_nine` discharges `huniq` through
  `uniqueProfile_of_le_nine`.

### 2.3 Constants, noise rate, and hidden hypotheses

`noisy5Law S L = noisyLaw (1/20) S L`, i.e. exactly the 5% symmetric
substitution channel. `alpha5 = 59/56`, `bernB1 = α⁹`, `bernV9 = 81α¹⁸`,
`bernCB = 8V9 + (8/3)B1` and `eight_bernCB_le : 8·bernCB ≤ 14000` are the
audited constants; the threshold `14000` and the rounding `15000` match §4.4.
No `hper` (or an equivalent rotation-invariance hypothesis) occurs in either
reviewed module: the statistic module discharges it, as the earlier tail
review established. `UniqueProfile` is the only additional hypothesis, and it
is the explicit open §4.3 statement, not a hidden one.

The decoder is the `B = L` comparator and assumes `h = L`; it is not
length-blind. The controlling plan explicitly allows the competitor to know
`B`, and the note says so. This is not a scope violation, but it is not the
length-blind algorithm of the scope lock either.

## 3. Registration and merge

* Registration: relative to the newest `origin/optimal-noisy`, `797c4fa`
  changes `AssemblyP1.lean` by exactly the 2 imports and the 15 `#print
  axioms` lines (17 added lines). Verified with
  `git diff origin/optimal-noisy 797c4fa -- AssemblyP1.lean`.
* Base: the branch is based on `704ed1f`, an older `optimal-noisy`, so it is
  behind the newest tip `c7dad08`. This is not a merge of `main`.
* Merge commits in `origin/optimal-noisy..797c4fa`: exactly one,
  `f5551d2`, which merges `origin/research/506-s49-leanbl3-20261212`. So the
  literal packet condition "they bring in only optimal-noisy" is **not** met:
  the merge brings `leanbl3` ancestry.
* Content check: `leanbl3` itself merged `optimal-noisy` at `ce91a34`, and
  `ce91a34` is an ancestor of the newest `optimal-noisy`. Moreover
  `git diff --numstat origin/optimal-noisy f5551d2` has zero added lines for
  every file (the difference is deletions of documents that exist only on the
  newer `optimal-noisy`), so the merge adds no file content beyond
  `optimal-noisy`.
* Clean merge test: `git merge-tree --write-tree origin/optimal-noisy 797c4fa`
  exits 0 with no conflicts.

Verdict: registration and clean merge **PASS**; the merge-provenance sentence
of the packet is satisfied only in content, not literally.

## 4. What remains open, and unsupported note statements

Open:

* `UniqueProfile L hL` for `L > 9`, i.e. the §4.3 phase reconstruction. None
  of its ingredients (Lemma 4.1 counts-to-moments, Lemma 4.2
  moments-to-Fourier, support invariance, unit sums, cocycle, CRT alignment)
  is formalized. The `L ≤ 9` theorem bypasses them through the full order-`L`
  profile.
* Runtime: the estimator is an unrestricted search over all `4^L` words,
  noncomputable (`Classical.choose`). No `O(nL)` algorithm, no word-RAM cost
  model, and no runtime theorem is supplied. Milestone 3's runtime obligation
  remains untouched.
* Consequently, the unconditional general-`L` estimator and
  `Nstar5 ≤ 15000·L·(t + ln L)` remain conditional on `UniqueProfile`.

Note statements the Lean does not support as written:

1. "research note plus kernel-checked Lean modules" (status line) and the
   corresponding ledger entry: `Noisy5BLDecoder` is not kernel-checked under
   the repository's committed `autoImplicit false`. It is kernel-checked at
   Lean's default `autoImplicit true`.
2. "Every `#print axioms` line for the 15 endpoints ... reports only ...":
   true only under `autoImplicit true`; under the project setting only the 3
   uniqueness endpoints can be reached.
3. The verifier's item 5, "query-count arithmetic", compares a sum to itself
   and is vacuous. The genuine query-count statement is `card_Q0_le` in Lean.
   (Item 2 of the verifier is also a small-case supplement only, which the
   note says.)
4. In the ledger's Evidence entry, "targeted `lean` checks against the
   existing build overlay (see below)" has no "(see below)" section.

Everything else in the note that I checked is supported: the shift
invariance, the `L ≤ 9` proof being a proof rather than a search, the exact
`UniqueProfile` hypothesis, the estimator chain, the constants, `epsilon =
1/20`, and the absence of `hper`.

## 5. Finite verifier

`docs/research/verify_506_s49_bl4rev_review.py` re-checks this review's
finite claims against the git objects of `797c4fa` (read-only for the reviewed
branch):

```
python3 docs/research/verify_506_s49_bl4rev_review.py
OK: 46 checks passed
```

It checks the absence of the six forbidden tokens, the 2 imports and 15
endpoint registrations, the unbound-`n` signatures (versus a bound `n` in
`isRot_estimator_of_good`), the clean merge into `origin/optimal-noisy`, and
that `f5551d2` adds no lines beyond `origin/optimal-noisy`.

The reviewed verifier `verify_506_s49_bl_uniqueness.py` also runs and prints
`OK: 1973010 exact checks passed`.

## 6. Ledger

- **Question.** Do the §4.3 uniqueness and §4.4 estimator modules of
  `797c4fa` build cleanly, match the audited note, register and merge
  cleanly, and where is the boundary?
- **Result.** `Noisy5BLUniqueness` builds and matches §4.3; its `L ≤ 9`
  theorem is a real proof. `Noisy5BLDecoder` matches §4.4 and its 15 endpoints
  are axiom-clean at Lean's default settings, but it **does not build** with
  `lake build` under the repository's `autoImplicit false`: `n` is unbound in
  `goodEvent_imp_matches` and `matches_imp_counts`. Registration is correct;
  the merge into newest `optimal-noisy` is clean, though the single merge
  commit brings `leanbl3` ancestry (no content beyond `optimal-noisy`).
  General-`L` uniqueness and runtime remain open.
- **Epistemic class.** Independent review of kernel-checked Lean (one module
  only under the project configuration), with the audited mathematical note
  as context and a finite verifier as supplement.
- **Assumptions.** `B = L` (`h = L`), `L ≥ 2`, `0 < δ ≤ 1/8`,
  `t = log₂(1/δ)`, orders `r ≤ 9`, injective offsets, the existing 5% channel,
  `noisy5Law`, `eventProb`, `Feasible5` and `Nstar5`. No new modelling
  assumption.
- **Evidence.** `lake build` logs (uniqueness success, decoder failure);
  `lake env lean` with and without `-DautoImplicit=false`; word-boundary token
  search; 15 `#print axioms` outputs; `git diff`/`git merge-tree` outputs;
  `verify_506_s49_bl4rev_review.py` (46 checks) and the reviewed verifier
  (1973010 checks).
- **Failed approaches.** The earlier attempts to build the decoder in this
  worktree were killed twice by the environment before finishing (the host
  cgroup was near its memory limit); they were retried and the third attempt
  produced the deterministic elaboration errors above, which are independent
  of load.
- **Recommended next packet.** Add `(n : ℕ)` to the two decoder signatures,
  rebuild with `lake build` under the committed `autoImplicit false`, and
  then proceed with the §4.3 phase reconstruction (Lemmas 4.1 and 4.2, support
  invariance, unit sums, cocycle, CRT alignment) to discharge `UniqueProfile`.
  Runtime (`O(nL)` implementation and cost model) is a separate milestone 3
  obligation.
- **Branch and commit.** `research/506-s49-bl4rev-20261212`; this note and the
  verifier are committed on it (signed commit, pushed to origin).
