# Independent review of the guard-Q2 module (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **independent review note, PASS with repairs R-1..R-3 (applied in this
branch), no FAIL on the kernel-checked part; the former explicit variance
bound in the note is FALSE and is retracted by repair R-1.** Session 50,
2026-12-15, branch `research/506-s50-leanq2chk2-20261215`, based on
`origin/research/506-s50-leanq2-20261215` at `aff148e2` with
`origin/optimal-noisy` (`6e26fab9`) merged in (merge commit `cd72d11b`).
The reviewer wrote none of the reviewed Lean, documentation or verifier.
Exactly `epsilon = 1/20`; no other noise rate is considered. No milestone
completion is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2/3: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This review changes no goal and proves no general lower bound.

## Reviewed material

The new work on `origin/research/506-s50-leanq2-20261215`:

- `AssemblyP1/Noisy5BLGuardQ2.lean` (206 lines): `Zstar`, `expect_sum`,
  `expect_Zstar`, `eta`, `ind`, `sum_eta`, `sum_eta_sq`, `sum_eta_mul`,
  `pow_four_le_sq`, `sum_eta_pow_four_le`; imported by `AssemblyP1.lean`
  with `#print axioms` at lines 1829-1836.
- [lean-506-guard-q2-506.md](lean-506-guard-q2-506.md) (the `(Q)` note);
- [verify_506_guard_q2_var.py](verify_506_guard_q2_var.py) (author's verifier).

Predecessors read: [lean-506-guard-lag-review.md](lean-506-guard-lag-review.md)
(the predecessor review that found the explicit bound false),
[lean-506-guard-q-506.md](lean-506-guard-q-506.md), and the scope lock above.

Environment: billy-dev, Lean `v4.34.0`, `LEAN_NUM_THREADS=2`, one build at a
time. Note on `.lake`: the workspace disk filled to 100% during setup
(concurrent sessions), so `packages` is a symlink to
`/home/lubko/ap1-506/check/.lake/packages` (manifest and lakefile verified
identical; the builds replay package artifacts and no file under the original
`packages` tree has an mtime after the symlink was made -- checked with
`find -newermt`), while `build` is a real copy in this worktree. Mathlib was
not built from source. The originals were not modified.

## Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `lake build --wfail AssemblyP1.Noisy5BLGuardQ2` | **PASS** (9160 jobs, exit 0) |
| 2 | `lake build --wfail AssemblyP1` (root) | **PASS** (10044 jobs, exit 0) |
| 3 | `#print axioms` on all 8 new theorems | **PASS** (`[propext, Classical.choice, Quot.sound]` each; re-checked in a scratch file) |
| 4 | No `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe`/`opaque`/`extern` | **PASS** (only the docstring sentence matches) |
| 5 | Lean statements match the note (`Zstar`, `eta`, `noisy5Law`/`readChannel`/`baseChannel (1/20)`, `h = L`) | **PASS** |
| 6 | Mean step `E Z* = 29L/300` at `h = L` (kernel-checked + exact finite) | **PASS** |
| 7 | One-position moments `sum_eta`, `sum_eta_sq`, `sum_eta_mul`, `sum_eta_pow_four_le` | **PASS** |
| 8 | Explicit bound `Var(Z*) <= 0.106L + 0.0217L^2` as stated in the note | **FAIL** (exact refutation, Section 5) -- repaired by R-1 |
| 9 | The Section 2.2 derivation as written | **FAIL** (the `K`-sum estimate is false; the identity display is correct) -- repaired by R-1/R-2; corrected paper derivation in Section 5 |
| 10 | Finite verification claims `[A]/[B]/[C]` and the maxima list | **PASS** (independently reproduced exhaustively) |
| 11 | `Var(Z*) <= L^2/2` status | **Paper-derived with corrected constants, NOT formalized in Lean** (pairing lemma missing); note honest after repair |
| 12 | `hQ` still a hypothesis in `PsiUc_accept_large_rotate` | **PASS** (verified in source; note does not claim otherwise) |
| 13 | Author's verifier `verify_506_guard_q2_var.py` | **PASS** (all checks pass; independently reproduced, Section 7) |
| 14 | `git merge-tree` into `origin/optimal-noisy` | **PASS** (clean, exit 0) |
| 15 | `python3 scripts/check-research-docs.py` | **PASS** |
| 16 | Overall | **PASS with repairs R-1..R-3** (no kernel issue in the proved part) |

## 1-2. Builds

```
$ LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5BLGuardQ2
✔ [9160/9160] Built AssemblyP1.Noisy5BLGuardQ2 (12s)
Build completed successfully (9160 jobs).        # exit 0

$ LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1
Build completed successfully (10044 jobs).       # exit 0
```

Job counts agree with the note's recorded `10044` for the root. `--wfail` on
both, so no warning was passed.

## 3. Axioms

All 8 theorems of the module are printed at `AssemblyP1.lean:1829-1836` and
re-checked by importing the module in a scratch file: `expect_sum`,
`expect_Zstar`, `ind`, `sum_eta`, `sum_eta_sq`, `sum_eta_mul`,
`pow_four_le_sq`, `sum_eta_pow_four_le` each report exactly
`[propext, Classical.choice, Quot.sound]`. No `sorryAx` or
`Lean.ofReduceBool` anywhere. This is what the note claims (Section 4).

## 4. Forbidden constructs and statement fidelity

`grep -nE "sorry|admit\b|axiom |native_decide|implemented_by|extern |unsafe
|opaque |set_option"` over the module finds only line 19, the docstring
"No `sorry`, `admit` or `axiom` is used".

**The read model.** `expect S f = sum_y noisy5Law S L y * f y`
(`Noisy5BLGuardRandom.lean:53`), with `noisy5Law` the uniform-start circular
read law through `baseChannel (1/20)` (`19/20` match, `1/60` mismatch) --
exactly the scope-lock model. `mLetter S L a = L/60 + lam5 * L * genomeFreq S a`
(`Noisy5BLGuardRandomRepair.lean:1653`) is the exact mean `E X_a`
(`expect_readCount_eq_mLetter`, used by `expect_centered_sq`).

**The theorems.**

- `Zstar S y = sum_a (readCount y a - mLetter S L a)^2` -- the note's `Z*`.
- `expect_Zstar` proves `E Z* = 29L/300` under `hSL : S.len = L`, from
  `expect_centered_sq` (`Noisy5BLGuardConc.lean:191`) and `sum_varNoisy_self`
  (`Noisy5BLGuardRandomRepair.lean:2054`). An `h = L` statement only, as the
  note says.
- `eta W i a y = 1[y_i = a] - baseChannel (1/20) (W i) a` -- the note's
  centred channel factor, for a fixed clean window `W`.
- `sum_eta`: `E eta = 0`; `sum_eta_sq`: `E eta^2 = q(1-q)`;
  `sum_eta_mul`: `E eta_a eta_b = -q_a q_b` (`a != b`);
  `sum_eta_pow_four_le`: `E eta^4 <= q(1-q)`. All are sums against
  `readChannel (1/20) W`, i.e. one-position moments under the product channel
  with fixed window -- exactly what the note's Section 1/2.1 uses.
- `hQ` remains a hypothesis of `PsiUc_accept_large_rotate`
  (`Noisy5BLGuardLag.lean:209`); the note (Sections 0, 3, 6) says so.

## 5. The variance bound: exact resolution

**What the note claims and verifies.** Section 2.2 derives
`Var(Z*) <= 0.106L + 0.0217L^2 <= L^2/2` and presents it as a derivation;
Section 2.4 and the author's verifier check only `Var(Z*) <= L^2/2`
(exhaustive, `L <= 5` DNA, `L <= 6` binary) -- the verifier never tests the
explicit bound. The predecessor review
([lean-506-guard-lag-review.md](lean-506-guard-lag-review.md) Section 8)
found the explicit bound false. The q2 note restated it as true. This review
recomputes everything independently ([verify_506_guard_q2_review.py](verify_506_guard_q2_review.py),
integer weights `w(y) = sum_t prod 57/1`, exact `Fraction` decisions):

- **[A] `S = AA`, `L = 2`: `Var(Z*) = 7859/22500 ~= 0.34929`**, above both the
  printed decimal bound `747/2500 = 0.2988` and the exact-constant form
  `1682/5625 ~= 0.29902` (`L(29/300+(29/300)^2) + 2L^2((29/300)^2 +
  (19/1200)(29/300))`). The explicit bound is **false**. Exhaustively, the
  decimal form is violated by some genomes at `L = 1..4` (counts 4, 16, 64, 4
  over DNA) and the exact-constant form at `L = 1..3` (4, 16, 64).
- **[B] `Var(Z*) <= L^2/2` holds for every genome tested** (full DNA
  `L = 1..5`, binary `L = 1..6`), and `E Z* = 29L/300` everywhere. Maxima
  `0.1655, 0.3493, 0.5513, 0.7716, 1.0102, 1.2671` at `S = A^L` agree with the
  note's list; largest ratio `0.0873` at `L = 2`, decreasing. So the note's
  finite-verification claims are correct; only the explicit bound and its
  derivation are not.
- **[C] The failing step is isolated.** The per-position sum is
  `sum_{a,b} K_i(a,b) = 931/5625 ~= 0.16551` exactly, for every window letter
  (equivalently `Var(sum_a eta_{ia}^2) = 4(sum q^3 - (sum q^2)^2)` with
  `sum q^2 = 271/300`, `sum q^3 = 15433/18000`). The note bounds it by
  `29/300 + (29/300)^2 = 9541/90000 ~= 0.10601` -- false by a factor 1.56.
- **[D] The identity display is correct.** Evaluating
  `sum_{a,b}[sum_i K_i + 2M(a,b)^2 - 2 sum_i M_i^2]` exactly reproduces
  `Var(Z*)` for `S = AA, AAC, ACAC, AAAA, ACGT, AACGT`. (The predecessor
  review's `2.642 vs 0.5358` mismatch referred to the earlier display in
  [lean-506-guard-q-506.md](lean-506-guard-q-506.md); the q2 display as
  written is right.) At `h = L` the mixture law of `Z*` equals any fixed
  window's, since `Z*` depends only on letter counts, whose law is
  permutation-invariant in the window positions.
- **[E] Section 1 constants are exact**: `sigma_a = 59L/3600 + 7c_a/225`,
  `m_{ab} = L/3600 + 7(c_a+c_b)/450`, with the stated maxima and sums, for all
  `S`, `L <= 4`.

**Corrected derivation (paper proof, not kernel-checked).** With the exact
`K` sum, dropping `-2 sum_i M_i^2 <= 0` and using [E]:

`Var(Z*) <= 931L/5625 + 2[sum_a sigma_a^2 + sum_{a!=b} m_{ab}^2]
          <= 931L/5625 + 87L^2/4000 <= L^2/2   (L >= 1)`,

using `sum_a sigma_a^2 <= (29L/300)^2`,
`sum_{a!=b} m_{ab}^2 <= (19L/1200)(29L/300)`, and `931/5625 <= 1913/4000`
(checked exactly, [F]). So `Var(Z*) <= L^2/2` is in fact derivable on paper;
the Lean pairing lemma (four-slot classification) is still missing, so the
item remains **NOT FORMALIZED** in Lean. Repair R-1 replaces the false
derivation in the note with this corrected one; R-2 fixes the Section 2.1
mixture justification; R-3 updates Section 2.4, the mapping table,
Limitations and Ledger.

## 6. Are the notes honest?

**PASS with repairs R-1..R-3.** The status line, mapping table and
Limitations correctly mark the variance bound, median step, `Qconj_tail`
and the `hQ` discharge as NOT FORMALIZED, and the module docstring does not
overclaim. The dishonest-by-omission point was precisely the restated
explicit bound (Sections 2.2, 2.4, Ledger), now retracted. The build job
counts (`10044`) and the axiom claims are correct. Non-blocking comment:
Section 2.4's maxima sentence said the values are "consistent with the
`0.0217 L^2` leading term"; at `L = 2, 3` they exceed that bound -- fixed by
R-3.

## 7. Verifiers

- Author's `verify_506_guard_q2_var.py`: exact `Fraction` arithmetic, checks
  `[A]` mean and `[B]/[C]` `Var <= L^2/2`; run to completion here, it prints
  `[ok]` for `[A]`, `[B]`, `[C]` and ends `OK: Var(Z*) checks passed`, with
  maxima identical to mine. My verifier recomputes the same assertions
  exhaustively (plus explicit-bound violation counts) and agrees everywhere.
- Mine, `verify_506_guard_q2_review.py` (~90 s): [A] `AA` refutation,
  [B] exhaustive scans, [C] `K` sum, [D] identity display, [E] Section 1
  constants, [F] corrected coefficient inequality. All pass, ending
  `OK: all guard-q2 review checks passed`.

## 8. Reproducibility and repository checks

`git merge-tree --write-tree origin/optimal-noisy HEAD` exits 0 (clean).
`python3 scripts/check-research-docs.py` passes ("research documentation
integrity checks passed").

## Ledger

- **Question.** Independent review of the new Lean work for #506 milestone 3
  at exactly `epsilon = 1/20`: the mean step `E Z* = 29L/300` and the
  one-position `eta` moments in `Noisy5BLGuardQ2`, and the note's claimed
  derivation and finite verification of `Var(Z*) <= L^2/2`, before merging
  into `optimal-noisy`.
- **Result.** PASS with repairs R-1..R-3. Both `--wfail` builds succeed
  (9160 and 10044 jobs); all 8 endpoints have only standard axioms; no
  forbidden construct; statements match the note (`Zstar`, `eta`,
  `noisy5Law` at `h = L`, `hQ` still a hypothesis). The note's explicit bound
  `0.106L + 0.0217L^2` is FALSE (`S = AA`, `L = 2`: `Var = 7859/22500 =
  0.34929 > 0.2988`); the failing step is the `K`-sum estimate
  (`931/5625 ~= 0.16551` per position, not `<= 9541/90000 ~= 0.10601`). The
  identity display and Section 1 constants are exact, the finite
  `Var <= L^2/2` verification is correct, and with corrected constants the
  bound follows on paper (`931L/5625 + 87L^2/4000 <= L^2/2`); it remains NOT
  FORMALIZED in Lean.
- **Epistemic class.** Independent review of kernel-checked Lean (positive
  result) plus exact finite arithmetic, an exact refutation, and a corrected
  paper derivation; the reviewer wrote none of the reviewed Lean.
- **Assumptions.** The repository read model and 5% channel (`noisy5Law`,
  `readChannel`, `baseChannel (1/20)`, `mLetter`), the predecessor lemmas
  `expect_centered_sq` and `sum_varNoisy_self`, `h = L` for the `(Q)` input;
  no new modelling assumption, no new axiom.
- **Evidence.** The two builds; `AssemblyP1.lean:1829-1836`; scratch
  `#print axioms` run; `verify_506_guard_q2_var.py` (author's);
  `verify_506_guard_q2_review.py` (reviewer's); `git merge-tree`;
  `scripts/check-research-docs.py`.
- **Failed approaches.** None needed for the proved part. For `(Q)`: the
  note's Section 5 weak routes stand, and this review adds the exact location
  of the false estimate (the `K` sum), with a corrected constant that rescues
  the paper derivation but not the Lean gap.
- **Recommended next packet.** Formalize the pairing lemma (four-slot
  partition classification over `avg_prod_subset`), then the variance
  identity and `Var(Z*) <= L^2/2` with the corrected constants
  (`931L/5625 + 87L^2/4000`); then the group/binomial median step,
  `Qhat_j <= A_j`, `Qconj_tail`, and the `hQ` discharge.
- **Branch and commit.** `research/506-s50-leanq2chk2-20261215`, based on
  `origin/research/506-s50-leanq2-20261215` at `aff148e2` merged with
  `origin/optimal-noisy` (`cd72d11b`); commits `06855118` (repairs R-1..R-3
  and the reviewer verifier) and the commit adding this note.
