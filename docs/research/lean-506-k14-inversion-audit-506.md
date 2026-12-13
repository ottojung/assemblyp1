# Independent review of the Lean order-15 inversion work and of the refutation of `H_inv = H_10 cap {k* <= 15}` (#506 milestones 2 and 3, exactly `eps = 1/20`)

Status: **independent review note (new, unaudited).** Session 50,
2026-12-13, branch `research/506-s50-leank14check-20261213`, based on
`origin/research/506-s50-leank14-20261213` at `03eb74bf` (itself based on
`origin/optimal-noisy` at `2943c0b7`). I wrote none of the reviewed work. The
reviewed objects are `AssemblyP1/X10K14Inversion.lean`,
`AssemblyP1/X10K14Channel.lean`,
[lean-506-k14-inversion.md](lean-506-k14-inversion.md) and
[verify_506_lean_k14_inversion.py](verify_506_lean_k14_inversion.py) at
`03eb74bf`. The merged notes whose statement is refuted are
[x10-k14-506.md](x10-k14-506.md) (with its repairs),
[x10-k14-audit-506.md](x10-k14-audit-506.md) and [x10-k16-506.md](x10-k16-506.md);
they live on the integration branch, not on `origin/optimal-noisy`, so the
integration branch was merged into this review branch (Section 5) rather
than duplicating them (a duplicate copy would break the local-link check of
`scripts/check-research-docs.py`). Exactly `eps = 1/20`; no other noise rate
is considered. No decoder, no constant and no milestone completion is added
here.

Companion finite verifier:
[`verify_506_lean_k14_inversion_audit.py`](verify_506_lean_k14_inversion_audit.py)
(standard library and `fractions.Fraction` only; exact arithmetic; no
randomness; no floating point in any decision; about a minute because it
censuses binary words up to length 17).

Labels: **kernel-checked** (Lean 4, Mathlib, at `03eb74bf`), **proved here**
(argument in this note), **verified finite** (exact bounded computation;
evidence only), **refuted** (a named statement is false, with the
counterexample cited), **open**, **reading** (an interpretation, not a
definition).

## 0. Summary

| Packet item | Verdict |
|---|---|
| (a) The counterexample refutes the merged equivalence within the merged scope | **PASS**: yes, the merged scope is `L >= 15` and `S in H_10`; `L = 16` and the primitive `0^15 1` are in it |
| (a) Decoder results that relied on the equivalence | **Qualified PASS**: Theorem I is about `H_inv` as defined and survives; the identification with the level-15 class does not, and `H_inv` is a proper subset |
| (b) Lean endpoints state what the note claims | **PASS** for every endpoint in Sections 1--3 (with one naming remark) |
| (c) No forbidden constructs; only the three standard axioms | **PASS** (all 73 constants of both modules) |
| (c) `lake build --wfail` of the two new modules | **PASS** for `X10K14Inversion`; **FAIL as literally stated** for `X10K14Channel`, which fails only on the pre-existing warnings of its dependency `Noisy5BLStatistic` (the new module has none) |
| (c) Plain build of the `AssemblyP1` root | **PASS** |
| (c) Root `--wfail` fails only on pre-existing warnings | **PASS**: exactly `StatisticalFano`, `Noisy5BLStatistic`, `Noisy5SameLengthSeparation`, `Noisy5TwoDefectLower`, all byte-identical to `origin/optimal-noisy` |
| (d) Clean merge with current `origin/optimal-noisy` and still builds | **PASS**: `Already up to date` at `2943c0b7`; the branch tree builds |

## 1. What was reviewed

The two new Lean modules (820 lines) and the note's four claims:

1. `H_inv -> H_10` and `k* <= 15`, while the converse is false: at
   `L = 16` the word `0^15 1` is primitive and has distinct cyclic
   `15`-windows, but the `14`-mer `0^14` has two positive successors.
2. `D_15` determines `S` on `H_inv`, with a Lean decoder `decode` and
   `decode_correct`; the `O(nL)` traversal is not formalized.
3. The `15`-fold tensor channel at `1/20` is invertible with an explicit
   inverse, and the expected raw `15`-mer count vector of a noisy read is
   `tensorKR 15 (D_15(S))`.
4. Only the rounding margin of the sample bound is formalized.

The merged statement refuted is [x10-k14-506.md](x10-k14-506.md) Section
4.2: *"For `L >= 15` and `S in H_10`, `S in H_inv` iff the `L` cyclic
`15`-windows of `S` are pairwise distinct; equivalently
`H_inv = H_10 cap {k* <= 15}`."* The same statement is the Proposition of
[x10-k14-audit-506.md](x10-k14-audit-506.md) Section 4.2, and it is cited by
[x10-k16-506.md](x10-k16-506.md).

## 2. (a) The refutation and the merged scope

### 2.1 The definitions, as the merged notes define them

* `C_506 = C_506(L)`: primitive circular DNA words `S` of unknown length
  `h = |S| >= L` whose own-length `L`-spectrum fibre is a singleton
  ([composition3-promise-506.md](composition3-promise-506.md) Section 1.1).
* `H_10 = {S in C_506 : |S| = L}`. At `h = L` the fibre is automatic, so
  `H_10` is exactly the primitive length-`L` words ((I-SPEC) of the k14
  note; the Lean `H10` is `PopulationReduction.IsPrimitive`).
* `k*(S) = min {k >= 9 : the L cyclic k-windows of S are pairwise
  distinct}`.
* `H_inv = {S in H_10 : D_15(S) forces the successor map of S (every 14-mer
  e with D_14(S)_e > 0 has exactly one letter z with D_15(S)_{e z} > 0) and
  that map is a single L-cycle}`, read for `L >= 15`.

### 2.2 The counterexample is in scope

The merged note restricts `L >= 15`, uses the general DNA alphabet and, in
Lemma 4.2 and the audit's Proposition, assumes only `S in H_10`. It does
**not** restrict to `RES \ H_R1`, to `R_{>=14}`, or to `C_506` beyond `H_10`
(those classes are defined only for `L >= 400` and are irrelevant to Lemma
4.2). The binary word `0^15 1` is a DNA word, `L = 16 >= 15`, it is
primitive, and at `h = L` it lies in `C_506`; so it lies in `H_10`. It is
therefore inside the merged scope, not excluded by it.

*Verified finite* (independent verifier, sections [B] and [C]; exhaustive
over all primitive binary words):

| `L` | primitive binary words | mismatches `H_inv` vs distinct `15`-windows |
|---|---|---|
| 15 | 32730 | 0 |
| 16 | 65280 | **128** |
| 17 | 131070 | 238 |

Every mismatch is a word of `H_10 cap {k* <= 15}` that is not in `H_inv`.
The first at `L = 16` is `0^15 1`: it is primitive, its `16` cyclic
`15`-windows are distinct, `k* = 15` (both for the note's `min k >= 9` and
for the unrestricted `min k >= 1`), but `0^14` has exactly the positive
successors `0` and `1`. The Lean file kernel-checks the same word
(`S16`, `S16_primitive`, `S16_windowsDistinct`, `S16_not_forced`,
`S16_not_hInv`, `S16_mem_levelFifteen`, `levelFifteen_not_hInv`,
`hInv_ne_levelFifteen`).

### 2.3 Why the merged finite checks reported agreement

The merged note's check [G] and the audit's check [B] call
`forced_successors(w, 15, ...)`. That function builds `Dk = kmers(w, k)` and
`Dk1 = kmers(w, k+1)`, i.e. at `k = 15` it tests the **`15 -> 16`** successor
map. `H_inv` is the **`14 -> 15`** map. At `L = 16` the `15`-windows are all
distinct, so the `15 -> 16` map is trivially forced and single-cycle and the
check agrees; at the correct order `k = 14` it disagrees exactly on the 128
words above (verifier [D]). This off-by-one is the whole reason for the
audit's recorded sentence *"agrees ... at length 15 and 16"* and for the
exploration remark at length 17; at the correct order `L = 17` has 238
mismatches, not 0. The length-54 witness is genuinely in `H_inv` (verifier
[F]: `k* = 14`, so its `14`-windows are distinct and the `14 -> 15` map is
forced and single-cycle), but the merged check tested the wrong order there
too.

### 2.4 The correct relation

**Proved here, new and unaudited.** For `L >= 15` and `S in H_10`:

```
H_inv = (H_10 cap {k* <= 15}) cap {the 14 -> 15 successor map is forced}.
```

* One direction holds and is kernel-checked:
  `H_inv -> H_10 cap {k* <= 15}` (`hInv_imp_windowsDistinct`,
  `hInv_imp_kStar_le`).
* The extra condition is exactly forcedness. If `S` is primitive and the
  `14 -> 15` successor map `f` is forced, then `f` is a function on the
  support `V` of `D_14(S)`; every `e in V` has a predecessor (take an
  occurrence of `e` and the letter before it), so `f` is surjective, hence
  bijective on the finite `V`. The cyclic sequence of `14`-windows of `S`
  follows `f`, and it has period `L` because `S` is primitive; it visits
  every element of `V`. Hence `f` is a single `L`-cycle, i.e.
  `H_inv` holds. The reverse inclusion is the definition. `[]`
* **Update (2026-12-13, later packet).** The relation above is now
  kernel-checked at this scope in `AssemblyP1/X10K14Inversion.lean`:
  `HInv_iff : HInv ↔ H10 ∧ WindowsDistinct 15 ∧ Forced` (no `15 <= L`
  hypothesis) and `HInv_iff_kStar : 15 <= L -> HInv ↔ H10 ∧ kStar <= 15 ∧
  Forced`, with the single-cycle clause automatic (`forced_singleCycle`).
  The independent review is
  [lean-506-k14-sample-audit-506.md](lean-506-k14-sample-audit-506.md).
  The original marking is kept for history.
* The `15`-windows being pairwise distinct is *not* the extra condition:
  `0^15 1` has distinct `15`-windows and fails forcedness. What
  distinctness gives is the converse implication `distinct -> forced`
  (the note's true `<=` direction at `L = 15`, where a `14`-mer has at most
  one extension among distinct windows). For `L > 15` repeated `14`-mers can
  have two extensions even when all `15`-windows are distinct, as at
  `L = 16`.

### 2.5 The dependent decoder statements

* **k14 Theorem I survives as stated.** It is a theorem about `H_inv` as
  defined (forced single-cycle, `L >= 15`): the proof of `(P-complete)`
  uses only the definition of `H_inv`, and the proof of `(P-sound)` does not
  use the equality at all. It is not weakened by the refutation.
* **The identification claims do not survive.** `H_inv` is *not* the
  level-15 home class: it is a proper subset (at `L = 16`, `0^15 1` is in
  the latter and not the former). So the note's phrases "Theorem I closed
  the level-15 home class", "`H_inv` is the level-15 home class", and the
  Theorem I "Equivalently" clause are refuted. The decoder is certified on
  the smaller set, not on all of `H_10 cap {k* <= 15}`.
* **Nonemptiness survives**: `H_inv` is nonempty for every `L >= 15`
  (distinctness implies `H_inv` is the true direction, and at `L = 15` every
  primitive word has distinct `15`-windows).
* **`k16`'s `T_16 cap H_inv = empty` survives**, by the *proved* direction:
  `T_16` requires `k* >= 16`, while `H_inv` implies `k* <= 15`. The reason
  given ("because `H_inv = H_10 cap {k* <= 15}`") is refuted but the
  conclusion is not: `H_inv` is smaller than the level-15 class, and the
  emptiness argument only needs the subset. The `H_inv cap R_{>=14}`
  witness question stays **open**.
* **The euler note does not cite `H_inv`** (checked by grep), so it has no
  dependent statement to mark.

## 3. (b) The Lean endpoints against the note's claims

I read every definition and theorem of the two modules. The definitions are
the note's: `D` is the cyclic `k`-mer count (`OrientedRigidity.specCount`),
`WindowsDistinct` is injectivity of the cyclic window map, `kStar` is
`Nat.find` of the note's `min k >= 9` (total, `0` if absent), `H10` is
primitivity, `Forced` quantifies over all `14`-mers with positive `D_14`,
`succSet` is the positive successor set, `SingleCycle` is bijectivity of the
`L` iterates of `succNode`, and `HInv` is their conjunction.

| Note claim | Lean endpoint | Verdict |
|---|---|---|
| `H_inv -> H_10` and `k* <= 15` | `hInv_imp_windows14Distinct`, `hInv_imp_windowsDistinct`, `hInv_imp_kStar_le` | **PASS**; no vacuous hypothesis, the primitive existence of `k*` is discharged |
| The converse is false at `L = 16`, word `0^15 1`, 128 counterexamples | `S16_primitive`, `S16_windowsDistinct`, `S16_not_forced`, `S16_not_hInv`, `S16_mem_levelFifteen`, `levelFifteen_not_hInv`, `hInv_ne_levelFifteen` | **PASS**; the last is stated with `WindowsDistinct` rather than `kStar <= 15`, and the `kStar` form follows immediately from `S16_mem_levelFifteen` (checked in verifier [C]) |
| `d15_determines` | same name | **PASS**; reduces to the existing kernel-checked complete-spectrum uniqueness |
| A Lean decoder with `decode_correct` | `decode`, `decode_correct` | **PASS** as a determination map; `decode` is `Classical.choose`, not an algorithm, exactly as the note says |
| The `1/20` channel is `19/20` diagonal, `1/60` off | `K5R`, `K5R_eq_baseChannel` | **PASS** against `NoisyReadModel.baseChannel (1/20)` |
| Explicit inverse `59/56` diagonal, `-1/56` off | `M5R`, `K5R_mul_M5R`, `M5R_mul_K5R` | **PASS** (both orders, entrywise) |
| Two-sided inverse of the `m`-fold tensor powers | `tensorKR_mul_tensorMR`, `tensorMR_mul_tensorKR` | **PASS** for all `m`, in particular `15` |
| `applyMR 15` inverse of `applyKR 15` on count vectors | `applyMR_applyKR`, `applyKR_applyMR` | **PASS** for all `m` |
| Expected inverse-channel statistic is `D_15(S)_c / L` | `expect_inverse_count` | **PASS**; specializes `Noisy5BLStatistic.expect_T_noisy_self` with the injective consecutive positions |
| Expected raw `15`-mer vector is `tensorKR 15 (D_15(S))` | `expect_raw_count` | **PASS**; the read model is `noisy5Law` at `h = L`, single-strand forward, no reverse complement, and the raw count is the cyclic `15`-mer count of the read |
| Rounding margin | `round_eq_of_abs_lt_half` | **PASS** |

No hypothesis assumes the conclusion, no range is narrowed below the
note's (`15 <= L` where the note needs it), and no theorem is vacuous.

## 4. (c) Hygiene and builds

* **Forbidden constructs.** `grep -E '\b(sorry|admit|axiom|opaque|implemented_by|extern|unsafe|native_decide)\b|set_option'`
  over both modules returns only `set_option autoImplicit false` (required by
  AGENTS.md). `decide` is used, but not `native_decide`; `decide` is kernel
  reduction and introduces no axiom.
* **Axioms.** `#print axioms` on all 73 constants of the two modules
  (`lake env lean` on a temporary file importing both): every set is a
  subset of `{propext, Classical.choice, Quot.sound}`; 7 constants depend on
  no axiom at all and the rest on subsets of that set. The root's recorded
  lines for the 12 named endpoints all show exactly
  `[propext, Classical.choice, Quot.sound]`.
* **`lake build --wfail AssemblyP1.X10K14Inversion`**: **PASS** (about four
  minutes).
* **`lake build --wfail AssemblyP1.X10K14Channel`**: **FAIL as literally
  stated.** The Channel module itself builds with no warning, but the
  command fails on `AssemblyP1.Noisy5BLStatistic` ("Some required targets
  logged failures"): `--wfail` also fails on replayed dependency warnings.
  This is the same pre-existing warning set the note already lists for the
  root. It is not a defect of the new module and cannot be fixed without
  editing an out-of-scope file; I did not edit it.
* **`lake build` of the root**: **PASS** (10026 jobs before the merge,
  10036 after).
* **`lake build --wfail` of the root**: **FAIL only on** `StatisticalFano`,
  `Noisy5BLStatistic`, `Noisy5SameLengthSeparation`, `Noisy5TwoDefectLower`.
  These four source files are byte-identical to `origin/optimal-noisy`
  (`git diff origin/optimal-noisy HEAD -- <files>` is empty), so the
  warnings are pre-existing there; none is in a module changed by the
  reviewed work.

## 5. (d) Merge with current `origin/optimal-noisy`

After `git fetch origin`, `origin/optimal-noisy` is `2943c0b7`, an ancestor
of the reviewed base `03eb74bf`; `git merge origin/optimal-noisy` reports
`Already up to date`. The merge is clean and the branch tree builds
(Section 4). Nothing was pushed to `optimal-noisy`.

For access to the merged notes only, this review branch also merges
`origin/s50-integrate-126` (`941a9281`); the only conflict was the
appended `#print axioms` list in `AssemblyP1.lean`, resolved by keeping
both lists, and the merged tree builds.

## 6. Corrections applied on this branch

All are labelled new and unaudited in place, keep the original text, and are
backed by this review:

* [x10-k14-506.md](x10-k14-506.md): the equivalence in Lemma 4.2, Remark
  4.3, Theorem I's "Equivalently" clause and the ledger is marked
  **refuted**; the correct relation is stated.
* [x10-k14-audit-506.md](x10-k14-audit-506.md): the Proposition of Section
  4.2, the verdict table and the ledger are marked **refuted**; the [B]
  finite check is marked as having tested the wrong order.
* [x10-k16-506.md](x10-k16-506.md): the two citations of the equivalence
  are marked; `T_16 cap H_inv = empty` is kept with the correct reason.
* `verify_506_x10_k14.py` and `verify_506_x10_k14_audit.py`: the `H_inv`
  checks now use the `14 -> 15` map and assert the refutation (0
  counterexamples at `L = 15`, exactly 128 at `L = 16`, first `0^15 1`)
  instead of asserting the refuted equality. Both scripts still pass, with
  152768 and 133368 checks respectively.

## 7. Finite verifier

`python3 docs/research/verify_506_lean_k14_inversion_audit.py` (exact
arithmetic, about a minute):

* [A] the `1/20` channel equals `(1-eps) I + (eps/3)(J-I)`, the explicit
  matrix inverse in both orders, and the tensor inverse at `m = 1, 2`;
* [B] the exhaustive binary census of `H_inv` against distinct
  `15`-windows at `L = 15, 16, 17` (0, 128, 238 mismatches; every mismatch
  in `H_10 cap {k* <= 15}` and outside `H_inv`);
* [C] `0^15 1`: primitive, distinct `15`-windows, `k* = 15` both ways,
  `0^14` with successors `0` and `1`, not in `H_inv`;
* [D] the off-by-one: at `k = 15` the census agrees everywhere at `L = 16`,
  at `k = 14` it disagrees on exactly 128 words;
* [E] `H_inv = (H_10 cap {k* <= 15}) cap {forced}` on the census;
* [F] the length-54 witness is in `H_inv` at the correct order.

## Ledger

- **Question.** Independently review the Lean order-15 inversion work and
  decide whether its refutation of `H_inv = H_10 cap {k* <= 15}` holds
  within the merged scope, whether the Lean endpoints match the note,
  whether the work is hygienic, and whether it merges with
  `origin/optimal-noisy`.
- **Result.** The refutation holds: `0^15 1` at `L = 16` is in the merged
  scope and is in `H_10 cap {k* <= 15}` but not `H_inv` (kernel-checked;
  128 binary counterexamples at `L = 16` independently, 238 at `L = 17`).
  The merged note and audit attained only the true direction
  `H_inv -> H_10 cap {k* <= 15}`; equality needs forcedness of the
  `14 -> 15` map. Their finite checks used the `15 -> 16` map, an
  off-by-one. The k14 decoder theorem survives on `H_inv`; the level-15
  identification does not; the k16 emptiness statement survives by the
  subset direction. All Lean endpoints match the note, hygiene is clean
  (no forbidden construct, only the three standard axioms), and the merge
  with `origin/optimal-noisy` is clean and builds. One literal build claim
  fails: `lake build --wfail AssemblyP1.X10K14Channel` fails only on the
  pre-existing `Noisy5BLStatistic` warnings.
- **Epistemic class.** Independent review: kernel-checked statements are
  cited as such; the exact censuses are finite evidence; the correct-relation
  proof is a prose proof, new and unaudited; the merged-note markings are
  new and unaudited.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the `X10'`
  slice `h = L`; single-strand oriented uniform-start reads; the merged
  notes' definitions of `H_10`, `k*`, `H_inv`; Mathlib `v4.34.0`.
- **Evidence.** The two Lean modules at `03eb74bf`, the build and
  `#print axioms` records above, the exhaustive censuses of
  `verify_506_lean_k14_inversion_audit.py`, and the corrected merged
  verifiers.
- **Failed approaches.** Reproducing the merged [G]/[B] agreement at the
  correct order: it is false at `L = 16` (and `L = 17`). Reproducing the
  claimed `--wfail` success of the Channel target in a worktree where its
  dependency is re-elaborated: it fails on pre-existing warnings.
- **Recommended next packet.** (1) State and prove in Lean the exact
  relation `HInv = levelFifteen && Forced` (the single-cycle part is
  automatic for primitive words) so the home class has a level-free
  description as "level 15 plus forcedness". (2) Decide whether the
  `O(nL)` branch can decode a larger set than `H_inv`, e.g. global Eulerian
  uniqueness of `G_15(D_15(S))`, as the k16 note proposes. (3) Repair the
  remaining pre-existing `--wfail` warnings in the four named modules.
- **Branch and commit.** `research/506-s50-leank14check-20261213`, based on
  `origin/research/506-s50-leank14-20261213` at `03eb74bf`, with
  `origin/s50-integrate-126` merged for note access. No push to
  `optimal-noisy` or `main`.
