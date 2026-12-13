# Independent audit of the `r = 15` sample bound and the corrected home-class characterisation in Lean (#506 milestones 2 and 3, exactly `eps = 1/20`)

Status: **independent review record.** Session 50, 2026-12-13. Branch
`research/506-s50-leank14bchk-20261213`, based on
`origin/research/506-s50-leank14b-20261213` at `4732fce8` (which is based on
`origin/optimal-noisy` `21743dd1`), with current `origin/optimal-noisy`
(`523ece11`) merged in this worktree only. Exactly `eps = 1/20`; no other
noise rate is considered. This is a review of Lean verification work, not a
new decoder and not a claim of milestone completion.

Reviewed: `AssemblyP1/X10K14Inversion.lean` (the 260 added lines),
`AssemblyP1/X10K14Sample.lean` (new), `docs/research/lean-506-k14-sample.md`,
`docs/research/verify_506_lean_k14_sample.py`, and the `AssemblyP1.lean`
import and `#print axioms` additions. I wrote none of it.

## Verdicts

| Item | Verdict |
|---|---|
| (a) Every Lean endpoint says what the note claims; definitions, ranges, probability space, no vacuity | **PASS** |
| (b) Corrected characterisation matches the merged notes' stated correct relation | **PASS** (merged audit note updated additively to cite the kernel check) |
| (c) Read gate `n >= 9000 L (u+22)` versus `N_A <= C N*` | **PASS** (exact arithmetic; one expository parenthetical is imprecise but the conclusion holds) |
| (d) Hygiene: no forbidden construct, standard axioms only, `--wfail` modules, root build | **PASS** |
| (e) Merge with current `origin/optimal-noisy` clean and builds | **PASS** |

## (a) The endpoints and the definitions they use

The new declarations are 20 in `X10K14Inversion` and 28 in `X10K14Sample`
(48 in total); all were read. The definitions are the merged ones:

* **Channel at exactly `1/20`.** `readChannel (1/20)` is the product of
  `baseChannel (1/20) x y = if x = y then 19/20 else 1/60`, the symmetric
  substitution channel of the source note. `noisy5Law S L` is definitionally
  `noisyLaw (1/20) S L = transform (1/20) (readLaw S L)`, and the merged
  `noisyLaw_eq_start_average` / `noisy5Law_eq_avg_self` identify it with the
  uniform average over the circular starts `t : Fin S.len` of
  `readChannel (1/20) (S.window S.len t)`. So the probability space used by
  `eventProb (noisy5Law S S.len)` is the real read law (uniform start,
  oriented read, independent substitutions), not a surrogate.
* **Orientation and read model.** `DNARead L = Fin L → DNA` is an oriented
  read; `S.window L t` is the cyclic window at start `t` (no reverse
  complement). This matches "uniform-start oriented reads".
* **`alpha`.** `alpha5 = 59/56`, the diagonal of the inverse channel `M`
  (the source note's `M(a,a) = 59/56`, `M(a,b) = -1/56`);
  `M5R_abs_le` supplies `|M| <= alpha`.
* **`D_15`.** `D hL 15 S c` is `specCount`, the cyclic multiplicity of `c`;
  `Dcount S c (consecutive h15)` is identified with it by the merged
  `Dcount_consecutive_eq`. The sample module's target `Dcount` is therefore
  the true `15`-mer count, and `est15` is `round (L · mean T_c)`, the
  inverted-count estimator after `Tstat_consecutive_eq`.
* **`H_10`, `k*`, `H_inv`.** `H10 = IsPrimitive` (the primitive circular
  word; at `h = L` the own-length fibre is automatic, so this is the merged
  `H_10`), `kStar = min {k >= 9 : k-windows pairwise distinct}` (the merged
  `k*`), and `HInv = H10 ∧ ∃ hF, SingleCycle hF`, where `Forced` quantifies
  over all occurring `14`-mers and `SingleCycle` is a base point whose orbit
  is bijective `Fin L ->` support. This is exactly the merged definition,
  single-cycle clause included.
* **The slice.** Every sample theorem is stated for `S : DNAGenome` with
  read length `S.len`, i.e. the `X10'` slice `h = L`. This is the note's
  stated assumption and the merged audit's "the `h = L` restriction is
  essential"; the estimator's use of `S.len` is legitimate only there, and
  nothing is claimed for unknown `h > L`.

Endpoint by endpoint, against the note and the source note
`x10-k14-506.md`:

* `forced_singleCycle` (`H10 -> Forced -> SingleCycle`), `window14_bijective`
  and `forced_singleCycle_canonical`: the forced successor map is shown to be
  the `nextStart` orbit of the `14`-window sequence (`succNode_iterate`), and
  the window map `Fin L -> support` is bijective because it is injective
  (`window14_injective`, whose period argument uses primitivity) and
  surjective (`window14_exists`). No `15 <= L` is needed. The single-cycle
  clause is genuinely derived, not assumed.
* `HInv_iff : HInv ↔ H10 ∧ WindowsDistinct 15 ∧ Forced` (no `15 <= L`
  hypothesis). Forward: `hInv_imp_windowsDistinct` and the definition.
  Reverse: primitivity plus forcedness give `SingleCycle` by
  `forced_singleCycle`. Neither direction assumes its conclusion. This is
  the level-free form of the audit's corrected relation.
* `HInv_iff_kStar : 15 <= L -> HInv ↔ H10 ∧ kStar <= 15 ∧ Forced`. This is
  the merged level form `H_inv = (H_10 cap {k* <= 15}) cap {forced}` and uses
  `kStar_le_fifteen_iff`, whose existence side condition is discharged by
  `kStar_exists_of_primitive`.
* `cycleWord`, `cycleWord_eq`, `hInv_cycleWord`: the traversal applies
  `succNode` `t` times and outputs the first letter. `cycleWord_eq` proves it
  equals `S` for every `t : Fin L` (no primitivity needed), and
  `hInv_cycleWord` adds that on `H_inv` the `L` visited nodes are pairwise
  distinct and exhaust the `14`-mer support. This is the claimed "`t < L`
  steps" statement, with `Fin L` the full budget.
* `V15 = 225·alpha^30`, `B15 = alpha^15`,
  `C15 = 8·V15 + (8/3)·B15` with positivity: exactly the source note's
  `V_15`, `|T_c| <= alpha^15` and `C_B`.
* `abs_Tstat15_le`, `abs_centered_Tstat15_le`: `|T_c| <= B15` and
  `|T_c - D/L| <= 2 B15` (`M = 2 B15`).
* `var_Tstat_channel_le_of_mul_bound`, `var_Tstat_channel_le_r15`,
  `var_Tstat_noisy_le_r15`: the audited covariance argument with the final
  numerical step symbolic; `r = 15` gives `(15)^2 alpha^30 <= V15`, hence
  `Var(T_c) <= V15/L`, for one clean read and after averaging over starts
  under `noisy5Law`. The noisy statement bounds the second moment about
  `D/L`, and `per_query_tail15` separately proves the mean is `D/L`
  (`expect_T_noisy_self`), so it is the variance.
* `per_query_tail15`: for every `c : Fin 15 -> DNA`, every injective
  `t : Fin 15 -> Fin S.len` and `n` reads,
  `Pr[n/(2L) <= |sum_i (T_i - D/L)|] <= 2 exp(-n/(C15 L))`, obtained from
  the general `bernstein_two_sided`. The exponent is exactly
  `-n/(C15 L)` (`C15_eq` and the field computation in the proof).
* `card_mer15`, `bad15_le`: `4^15` DNA `15`-mers and the union bound over
  all of them, `<= 4^15 · 2 exp(-n/(C15 L))`.
* `est15_eq_of_good`, `gate15`: on the good event the rounded estimate is
  the integer `Dcount`, and if the union-bound budget is `<= delta` then all
  `4^15` estimates are correct with probability `>= 1 - delta`. `delta > 0`
  is carried as `_hδ0` (unused because it follows from the budget
  hypothesis); this is not vacuity.
* `C15_le` (`C15 <= 8628`), `C15_log_threshold_le`, `gate15_of_threshold`,
  `gate15_of_Tinv`: the exact threshold chain ending in
  `u >= 3`, `log(1/delta) <= u log 2`, `n >= 9000 L (u+22)` imply the gate.
  This is the statistical half of `T_inv(u,L)`; the tensor-work half
  `10^11/L` and the word-RAM accounting are not formalized, as the note says.

No endpoint proves its conclusion by assuming it: the unconditional
characterisations (`HInv_iff`, `HInv_iff_kStar`) derive `HInv` from
`H10`, distinctness and forcedness without assuming `HInv`, and the
conditional endpoints (`hInv_cycleWord` takes `HInv`, `gate15_of_*` take the
threshold) have exactly the hypothesis displayed in their statement. The
only hypotheses are the stated structural ones
(`0 < L`, `2 <= L` for the covariance, `15 <= L` where a `15`-mer is
indexed, injectivity of `t`, `0 < n`, `0 < delta`). Nothing is narrowed
beyond the stated `h = L` slice.

## (b) Match with the merged notes

On `origin/optimal-noisy` (`523ece11`):

* `docs/research/lean-506-k14-inversion-audit-506.md` Section 2.4 states
  `H_inv = (H_10 cap {k* <= 15}) cap {the 14 -> 15 successor map is forced}`,
  with the single-cycle part automatic, and marks the prose proof `[]`
  ("new and unaudited"); its recommended next packet (1) is to prove the
  relation in Lean.
* `docs/research/x10-k14-506.md` Lemma 4.2 and Remark 4.3 carry audit marks
  giving the same corrected relation and the same automatic-single-cycle
  sentence.

The Lean result matches this exactly: `HInv_iff_kStar` is the level form at
`15 <= L`, and `HInv_iff` adds the level-free form. Both are now
kernel-checked, so the merged audit note's "unaudited" relation and its
next-packet item (1) are out of date. I added one dated, additive update
paragraph to `lean-506-k14-inversion-audit-506.md` pointing here; the
original text is preserved. I did not rewrite the audit marks in
`x10-k14-506.md`, which already state the correct relation.

## (c) Read gate versus `N_A <= C N*`

The merged k14 note has `T_inv(u,L) = max(9000 L (u+22), 10^11/L)` and
claims `T_inv(u,L) <= 10^18 N*(B,L,2^-u)` uniformly in `B >= L`, using
`N*(B,L,2^-u) >= N*(L,L,2^-u) >= 10^-8 L (u + ln L)` (composition3 `X5(1)`,
`X5(3)`). On the `X10'` slice `B = h = L`, so the read gate
`N_A = 9000 L (u+22)` (the statistical term of `T_inv`) is compared with the
same `N*`. The exact arithmetic:

* `9000 L (u+22) <= 72000 L (u+ln L)` because `u+22 <= 8(u+ln L)` is
  `22 <= 7u + 8 ln L`, and `u >= 3`, `L >= 15` give `7u+8 ln L >= 21+16 = 37`
  (`ln 15 > 2`).
* `72000 L (u+ln L) <= 72000·10^8 N* = 7.2·10^12 N* <= 10^18 N*`.
* `10^11/L <= 10^18 N*` because `N* >= 10^-8 L (u+ln L) >= 3·10^-8 L`
  (`u >= 3`) and `L >= 2`, so it suffices that `10^11 <= 3·10^10 L^2`, true
  at `L = 2` (`10^11 <= 1.2·10^11`). The merged note writes the sharper
  intermediate `N* >= 5·10^-8 L`; that intermediate needs `u + ln L >= 5`,
  which holds for `L >= 15, u >= 3` but not at `L = 2, u = 3`. This is
  expository only: the final comparison also follows directly from
  `10^-8 L (u+ln L)` as above, so the claim `T_inv <= 10^18 N*` is not
  affected.

So the gate is consistent with `N_A <= 10^18 N*`; I find no contradiction
with the merged notes. `docs/research/verify_506_lean_k14_sample_audit.py`
rechecks these exact integer/rational inequalities.

## (d) Hygiene

* Textual: the only `set_option` in the changed or new Lean files is
  `set_option autoImplicit false`; there is no `sorry`, `admit`, `axiom`,
  `opaque`, `implemented_by`, `extern`, `unsafe` or `native_decide`.
* Axioms: `#print axioms` was run on all 48 new declarations (not only the
  18 listed in `AssemblyP1.lean`). Every result depends only on
  `propext`, `Classical.choice`, `Quot.sound` (some on a subset).
* Builds: `lake build --wfail AssemblyP1.X10K14Inversion` passes (9029
  jobs), `lake build --wfail AssemblyP1.X10K14Sample` passes (9156 jobs),
  and the plain `lake build` of the `AssemblyP1` root passes (10037 jobs),
  both before and after the merge.
* The shipped finite verifier `verify_506_lean_k14_sample.py` passes and
  prints the values recorded in the note (`C_15 = 8619.579152`, intercept
  `187227.6`, slope `6039.6`). The merged inversion verifiers also pass,
  including their census `[E]` of
  `H_inv = (H_10 cap {k* <= 15}) cap {forced}` and the `[F]` length-54
  witness at the correct order.

## (e) Merge

`origin/optimal-noisy` at `523ece11` (11 commits after the packet branch's
base `21743dd1`) merges into the packet branch with the `ort` strategy and no
conflicts; it adds only four `x10-cand3-r1` research files. The merge commit
is signed by the configured Otto Jung key. The root build after the merge
passes (10037 jobs). Nothing is pushed to `optimal-noisy` or `main`.

## What this does not establish

The `N*` comparison is not formalized (there is no Lean `N*` for #506), the
word-RAM runtime and sparse certificate are not formalized, and Theorem I as
a whole and milestone completion remain open. The finite verifiers are
evidence for constants and censuses, not proofs; the kernel-checked Lean
theorems are the proofs of the statements they state.

## Ledger

- **Question.** Independently review the new Lean work on #506 milestones 2
  and 3 at exactly `eps = 1/20`: does every endpoint say what the note
  claims, does the corrected characterisation match the merged notes, is the
  read gate consistent with `N_A <= C N*`, is it hygienic, and does it merge
  with current `origin/optimal-noisy`?
- **Result.** All five items PASS. (a) The 48 new declarations match the
  note, the channel is exactly `1/20`, the read law is the real uniform-start
  oriented noisy law, and the `h = L` slice is explicit. (b) The merged notes
  state exactly `H_inv = (H_10 cap {k* <= 15}) cap {forced}` with automatic
  single cycle; the Lean now proves it, so I added one dated update to the
  merged audit note. (c) `9000 L (u+22) <= 10^18 N*` follows exactly from
  `N* >= 10^-8 L (u+ln L)` for `u >= 3`, `L >= 15`; the merged note's
  `5·10^-8 L` intermediate needs `u + ln L >= 5`, which holds in the k14
  scope `L >= 15` but not at `L = 2, u = 3`, and the conclusion holds
  regardless. (d) No forbidden construct, all 48 new declarations on the
  three standard axioms, and all builds pass. (e) Clean merge and a passing
  root build.
- **Epistemic class.** Independent review. Kernel-checked Lean statements
  are cited as such; the `N*` comparison is exact arithmetic on an imported
  audited lower bound, not a formal proof; the finite verifiers are finite
  evidence. No new mathematical proof is claimed.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the `X10'`
  slice `h = L`; single-strand oriented uniform-start reads; the merged
  definitions of `H_10`, `k*`, `H_inv`, `Tstat`, `Dcount`, `noisy5Law`;
  Mathlib `v4.34.0`; the merged k14 note's `N*` lower bound.
- **Evidence.**
  `AssemblyP1/X10K14Inversion.lean`, `AssemblyP1/X10K14Sample.lean`, the
  `--wfail` and root builds, the 48 `#print axioms` results,
  `docs/research/verify_506_lean_k14_sample_audit.py`, the shipped
  `verify_506_lean_k14_sample.py`, and the merged k14 inversion verifiers.
- **Failed approaches.** Trying to refute the automatic-single-cycle claim:
  every occurring `14`-mer has a predecessor, so surjectivity is forced and
  the orbit argument closes; no counterexample exists. Trying to make the
  `N*` comparison fail: the only weak point is the merged note's
  `5·10^-8 L` intermediate at `L = 2, u = 3`, and the direct
  `10^-8 L (u+ln L)` form still gives the claimed inequality. The packet's
  base hashes are older than current `origin/optimal-noisy`; fetching current
  `origin` and merging `523ece11` resolved that, and the branch itself stays
  based on `4732fce8` as instructed.
- **Recommended next packet.** (1) Formalize the `N*` comparison, or at
  least connect `gate15_of_Tinv` to a Lean `N*`/`Nstar5` where a relation
  exists. (2) Formalize the `O(nL)` traversal cost (the traversal function is
  now kernel-checked). (3) Decide whether the `O(nL)` branch decodes a larger
  set than `H_inv`, as the merged audit suggests. (4) If desired, fold the
  kernel-checked relation into the audit marks of `x10-k14-506.md`.
- **Branch and commit.** `research/506-s50-leank14bchk-20261213`, based on
  `origin/research/506-s50-leank14b-20261213` at `4732fce8`, with
  `origin/optimal-noisy` `523ece11` merged; audit commit appended. No merge
  into `main`, no push to `optimal-noisy`, no GitHub post.
