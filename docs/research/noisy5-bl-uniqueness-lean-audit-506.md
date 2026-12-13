# Independent audit of the `B = L` uniqueness/estimator Lean packet (#506 milestone 3)

Status: **independent audit**. Session 50, 2026-12-12/13, auditor branch
`research/506-s50-lb9audit-20261212`, based on the reviewed
`origin/research/506-s49-leanbl6-20261212` tip `42c54975`, which is based on
`origin/optimal-noisy` (merged at `1bfe210f`, and again at `43f4c811` by this
audit). The auditor wrote none of the reviewed Lean code. This audit claims
no new bound, estimator, runtime result, or milestone completion; milestone 2
remains open and the runtime part of milestone 3 is not addressed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)`). This packet does not change
the goal, considers no other noise rate, and claims no general lower bound.
The benchmark explicitly allows a competitor that knows `B`; at `B = L` this
is the observed read length, so the `B = L` decoder's assumption `h = L` is
the audited one.

Reviewed material (not edited except for the merge below):
`AssemblyP1/Noisy5BLUniqueness.lean`, `Noisy5BLMoments.lean`,
`Noisy5BLFourier.lean`, `Noisy5BLPhase.lean`, `Noisy5BLSupport.lean`,
`Noisy5BLCharacter.lean`, `Noisy5BLDecoder.lean`, the note
[noisy5-bl-uniqueness-lean-506.md](noisy5-bl-uniqueness-lean-506.md) and the
finite verifiers
[verify_506_s49_bl_uniqueness.py](verify_506_s49_bl_uniqueness.py) and
[verify_506_s49_bl_character.py](verify_506_s49_bl_character.py) at
`42c54975`.

Context read first on `origin/optimal-noisy`: the audited mathematical note
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) §4.2–§4.4 and
its audit [full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md),
the earlier `B = L` Lean notes and reviews
[noisy5-bl-upper-bound-lean-506.md](noisy5-bl-upper-bound-lean-506.md),
[noisy5-bl-tail-lean-review-506.md](noisy5-bl-tail-lean-review-506.md),
[noisy5-lean-review-506.md](noisy5-lean-review-506.md), and the earlier review
of the leanbl4 state (`docs/research/noisy5-bl-uniqueness-lean-review-506.md`
on `origin/research/506-s49-bl4rev-20261212`).

## Verdict summary

| Item | Verdict |
|---|---|
| 1. Statements match the note and the ledger; no vacuous or weakened endpoint | **PASS.** |
| 2. Proof hygiene and `#print axioms` | **PASS.** |
| 3. Build of the changed modules and the root under the committed settings | **PASS.** |
| 4. Merge with the current `origin/optimal-noisy` and rebuild | **PASS.** |
| 5. Note honesty and `scripts/check-research-docs.py` | **PASS.** |

No FAIL and no required repair was found. Two non-blocking documentation
observations are in §6.

## 1. Statements (item 1) — PASS

Every definition the endpoints depend on was read, together with the note
text it formalizes.

### 1.1 The §4.3 uniqueness chain

* `DcountW w c t = #{x : ∀ i, w (x + t i) = c i}` on circular words
  `Fin L → DNA` is exactly `D_{t,c}` of the audited note. `ProfileEq`
  quantifies over every order `1 ≤ r ≤ 9`, every **injective** offset tuple
  and every pattern; nothing is restricted further and no order is missing.
  `ProfileEq0` is the same with `t 0 = 0`, and `profileEq_of_profileEq0`
  derives the unnormalized form using `DcountW_shift`.
* `UniqueProfile L hL := ∀ w w', ProfileEq w w' → IsRot hL w' w` is exactly
  Theorem 4.3 ("same order-≤ 9 one-hot counts at distinct offsets imply a
  rotation"). It has no primitivity, length or spectrum hypothesis, so it is
  stronger than the promise needs, not weaker.
* `isRot_of_profileEq_of_le_nine` is a genuine proof for all `L ≤ 9`, not a
  finite search: at `t = id` and pattern `w`, `self_count_pos` shows the count
  is positive, so an equal count for `w'` yields a witness `x` and hence a
  rotation.
* `PhaseReconstruction L hL` is a `def`, not an opaque hypothesis:
  `∀ w w', ProfileEq w w' → ∃ R : ZMod L, ∀ a, Four w' a = Four w a *
  ZMod.stdAddChar (R * a)`. This is precisely the hypothesis consumed by the
  inverse-Fourier endgame `isRot_of_Four_character`, and
  `uniqueProfile_of_phaseReconstruction` performs that reduction.
* `phaseReconstruction_of_two_le (hL : 2 ≤ L)` and
  `uniqueProfile_all (hL : 2 ≤ L)` have the claimed `L ≥ 2` scope. The
  intermediate `exists_phase_exponent` is stated with the exact length
  budget (`r ≤ 6`) and the exact family (`InA`, i.e. unit multiples of the
  order-`d` generator) that the compatibility step uses; its conclusion is a
  single exponent `s` per supported order, not one depending on the
  representation.

### 1.2 The §4.4 estimator

* `Q0` is the normalized family (order in `Icc 1 9`, injective offsets,
  `t 0 = 0`, all patterns), and `card_Q0_le : |Q0| ≤ Qcnt L` with
  `Qcnt L = ∑_{r=1..9} 4^r L^{r-1}`. The injection drops `t 0` and is proved
  injective, so the count is not assumed.
* `Matches` is a predicate of the observed reads and a candidate word only;
  `estimatorWord` takes `hL, n, R` and nothing else, and returns a matching
  word if one exists, else the all-`A` word. The decoder is **not** told the
  answer: no `DNAGenome` truth is an argument, and `candidateSet` is all
  length-`L` words.
* `GoodEvent` is `|∑ᵢ (T − D/L)| < n/(2L)`; `goodEvent_imp_matches` and
  `matches_imp_counts` convert it to matching counts, using the strict
  `< 1` triangle inequality and `nat_eq_of_abs_sub_lt_one`.
* `isRot_estimator_of_good` / `isRotation_estimator_of_good` assume
  `UniqueProfile` (not primitivity) and conclude `IsRotation` of the output.
  `estimator_success_prob` and `eventProb_not_isRotation_le` are the two
  probability sides at `n ≥ 14000·L·(t + ln L)`, `t = log₂(1/δ)`,
  `0 < δ ≤ 1/8`, `L ≥ 2`.
* `Feasible5 L L n δ` is the repository's noisy minimax definition at the
  promise class `InClass L L` (primitive, length exactly `L`, singleton
  `L`-spectrum fibre); `Nstar5` is `Nat.find` of it given `hex`. Hence
  `Nstar5_full_length_le_unconditional` is stated for every `hex` and
  concludes `Nstar5 ≤ 15000·L·(t + ln L)`. `hex` is not a hidden gap: the
  same packet's `feasible5_estimator_unconditional` proves `Feasible5 L L n δ`
  at every `n` above the threshold, so `hex` is dischargeable. This is the
  standard `Nstar` existence pattern, and the note says so.

No vacuous hypothesis, no impossible range, no hidden constant, no wrong
quantifier order and no `B`/`δ` range narrower than claimed was found. The
only extra hypothesis anywhere is the explicit `hex`, which is provable in
the same module.

### 1.3 The repair did not change statements

The saved packet-6 draft `6f898ab1` did not elaborate. I diffed it against
the repair `966f47e8` for `Noisy5BLCharacter.lean`: every changed declaration
line is a proof-internal change (`haveI` → `have`, explicit argument order,
`_hd`/`_hdiv`/`_hslt` renames, `letI` → `let` in the body of the
`PhaseReconstruction` definition) and no theorem's type, hypothesis or
conclusion changed. The binder commit `fcda08cb` only adds explicit
`{r : ℕ}` binders in `Noisy5BLMoments`/`Noisy5BLFourier`. This is the exact
check the note's "no statement changed except binder renames" claim needs.

## 2. Proof hygiene and axioms (item 2) — PASS

* Forbidden-token scan over the seven reviewed modules (word-boundary regex
  `\b(sorry|admit|axiom|opaque|implemented_by|extern|unsafe|native_decide)\b`):
  no match. The same scan over all `AssemblyP1/Noisy5BL*.lean` also finds no
  match.
* No `set_option` override in any of the seven modules. (`set_option
  maxHeartbeats 1600000` at `Noisy5BLUpperConcentration.lean:377` is
  pre-existing on `origin/optimal-noisy` and is not touched by this branch.)
* The root build's own `#print axioms` output for the nine packet endpoints
  (registered at `AssemblyP1.lean:1501–1507,1520–1521`) reports exactly
  `[propext, Classical.choice, Quot.sound]` for each, and the root log
  contains no `sorryAx`.
* Independent re-run: a checker file
  (`import AssemblyP1.Noisy5BLDecoder`, `set_option autoImplicit false`, then
  all 63 `#print axioms AssemblyP1.Noisy5BL…` lines copied from
  `AssemblyP1.lean`) exits 0, and all 63 endpoints depend on exactly
  `[propext, Classical.choice, Quot.sound]` (no other axiom name occurs).
  Command: `LEAN_NUM_THREADS=1 lake env lean /tmp/opencode/axioms_check.lean`.

## 3. Build (item 3) — PASS

Worktree: this audit's branch at `42c54975`, with the previous reviewer's
5.2 GB `.lake/build` (packages hard-linked, nothing copied). Command and
result:

```
$ LEAN_NUM_THREADS=1 lake build --wfail AssemblyP1
…
Build completed successfully (10031 jobs).      # exit 0
```

The build resumed the previous reviewer's tree (their run had stopped at
9783/10031) and completed the remaining targets; Lake replayed the
up-to-date modules and compiled the rest. One heavy module at a time at
`LEAN_NUM_THREADS=1` stayed within memory (observed peak about 9 GB for a
single module, 11 GB available): no `OOM`/exit-137 kill occurred in this
run. The committed settings (`autoImplicit = false`, the pinned
`leanprover/lean4:v4.34.0` toolchain, `--wfail`) were used unchanged.

## 4. Merge with `origin/optimal-noisy` (item 4) — PASS

The packet named `4f24b359`; `origin/optimal-noisy` had advanced to
`43f4c811` by the time of the merge, so I merged the newest tip after a fresh
fetch. Since `1bfe210f` (already in the reviewed branch) `optimal-noisy`
changed **no** file under `AssemblyP1/`, nor `AssemblyP1.lean`,
`lakefile.lean`, `lean-toolchain` or `lake-manifest.json`; the merge is
documentation-only.

* Pre-check: `git merge-tree --write-tree HEAD origin/optimal-noisy` exits 0
  (no conflicts), both at `4f24b359` and at `43f4c811`.
* Merge: `git merge --no-ff -S origin/optimal-noisy` produced
  `9d32562dd0a5ea28af931c42e719f08cc1aebdba` (parents `42c54975`,
  `43f4c811`), author and committer Otto Jung, GPG status `U` (good
  signature). 79 files changed (+27458/−27), zero of them Lean files.
* No merge of `main` was made or exists in the audited history.
* Rebuild after the merge:
  `LEAN_NUM_THREADS=1 lake build --wfail AssemblyP1` →
  `Build completed successfully (10031 jobs)`, exit 0, with every module
  replayed and **zero** modules recompiled, as expected from a
  documentation-only merge.

## 5. Note honesty and `check-research-docs` (item 5) — PASS

The reviewed note states what is kernel-checked (the §4.3 chain, the
unconditional `L ≥ 2` uniqueness and the `B = L` decoder bound) separately
from what is not claimed: no runtime bound (the estimator enumerates `4^L`
words), no `B > L` result, and no milestone completion. Its build claims
match what I observed (root `--wfail` build of 10031 jobs, the heavy
`Issue94WitnessPair` module needing to run alone). Its finite-verifier counts
reproduce exactly:

```
$ python3 docs/research/verify_506_s49_bl_uniqueness.py   # ~2 min
OK: 1973021 exact checks passed
$ python3 docs/research/verify_506_s49_bl_character.py
OK: 227431 checks passed
```

The earlier review's unsupported-note-statement list is addressed: the
decoder now builds under `autoImplicit false`, all endpoints are
axiom-checkable under the committed settings, and the old vacuous
query-count check in the verifier is now a real comparison against the
closed form and against the exact normalized query count.
`python3 scripts/check-research-docs.py` prints
`research documentation integrity checks passed` on the merged tree with
this note and its verifier present.

The audit's own finite verifier,
[verify_506_s50_bl9audit.py](verify_506_s50_bl9audit.py), re-checks the
static claims of this note and the numeric phase instances:

```
$ python3 docs/research/verify_506_s50_bl9audit.py
OK: 2076 checks passed
```

(It checks the reviewed-tip ancestry, the signed `optimal-noisy` merge and
the absence of a `main` merge, the forbidden-token and `set_option` scans,
the registration and all nine endpoint declarations, the exact statement
shapes, the constants including `8·C_B ≤ 14000` by exact rational arithmetic
and `epsilon = 1/20`, the note's status strings and the reproduced verifier
counts, and, numerically, the global-character relation for all rotations of
random words with `2 ≤ L ≤ 12` together with the representation-independent
per-order phase homomorphism. `--full` additionally re-runs the 1973021-check
verifier.)

## 6. Non-blocking observations

* `AssemblyP1/Noisy5BLUniqueness.lean`'s module docstring (lines 21–23)
  still says that `UniqueProfile` "remains open for `L > 9`". That is
  accurate for the module itself (it does not import the phase
  reconstruction), but false at the branch tip, where
  `Noisy5BLCharacter.uniqueProfile_all` proves it for every `L ≥ 2`. It is a
  comment, not a statement; the exact optional repair is a one-line
  docstring refresh. It was not applied here because a comment edit would
  invalidate the compiled artifacts of the whole `Noisy5BL` chain for no
  proof gain.
* The reviewed branch's merge history contains the earlier merge
  `f5551d25` of `origin/research/506-s49-leanbl3-20261212`, already examined
  by the previous independent review and found to add no content beyond
  `optimal-noisy`. This audit adds only a merge of `origin/optimal-noisy`.

## 7. Ledger

- **Question.** Does the reviewed `B = L` uniqueness/estimator Lean packet
  at `42c54975` build under the committed settings, state exactly the
  audited §4.3/§4.4 claims (no vacuous or weakened endpoint), use no
  forbidden axiom or placeholder, merge cleanly with the current
  `origin/optimal-noisy`, and does its note state the status honestly?
- **Result.** Yes on every item. `PhaseReconstruction` is defined and
  proved for every `L ≥ 2`, `uniqueProfile_all` is unconditional for
  `L ≥ 2`, and `feasible5_estimator_unconditional` /
  `Nstar5_full_length_le_unconditional` give the `B = L` decoder sample
  bound `Nstar5 ≤ 15000·L·(t + ln L)` at exactly `epsilon = 1/20`. No
  runtime claim is made (the estimator enumerates `4^L` words), no `B > L`
  claim is made, and no milestone completion is claimed.
- **Epistemic class.** Independent review of kernel-checked Lean; the
  mathematical argument is the audited note's §4.3/§4.4; the finite
  verifiers are supplements, not proofs.
- **Assumptions.** `B = L` (`h = L`), `L ≥ 2`, `0 < δ ≤ 1/8`,
  `t = log₂(1/δ)`, order `r ≤ 9`, injective offsets; the repository's
  existing exactly-5% channel, `noisy5Law`, `eventProb`, `Feasible5` and
  `Nstar5`. No new modelling assumption.
- **Evidence.** `LEAN_NUM_THREADS=1 lake build --wfail AssemblyP1` (10031
  jobs, exit 0; again after the merge with zero recompiled modules); the
  63-endpoint `#print axioms` checker (only `propext`, `Classical.choice`,
  `Quot.sound`); the signed merge `9d32562d`; the two reviewed verifiers
  (1973021 and 227431 checks); this audit's verifier (2076 checks);
  `scripts/check-research-docs.py`.
- **Failed approaches.** (i) Diffing the saved draft `6f898ab1` against the
  repair `966f47e8` initially looked like it touched unrelated modules; that
  was only the intervening `optimal-noisy` merge, and restricting the diff
  to `Noisy5BLCharacter.lean` gave the clean proof-internal comparison in
  §1.3. (ii) A brute-force order-≤9 profile enumeration at `L ≥ 10` is
  infeasible (about `4^9·L^8` queries per word), so the finite supplement
  checks phase-reconstruction instances numerically instead of profile
  classes. (iii) The first audit-verifier draft ran the 2-minute reviewed
  verifier by default and took over two minutes; the slow check is now
  opt-in under `--full`.
- **Recommended next packet.** Runtime for the `B = L` estimator: replace
  the `4^L` enumeration by an `O(nL)` worst-case word-RAM decoder (the
  remaining milestone-3/milestone-2 gap), or integrate the now-unconditional
  `B = L` sample bound into the manuscript. No uniqueness hypothesis
  remains for `L ≥ 2`.
- **Branch and commit.** `research/506-s50-lb9audit-20261212`; reviewed tip
  `42c54975`; signed merge of `origin/optimal-noisy` (`43f4c811`)
  `9d32562d`; this note and `verify_506_s50_bl9audit.py` are committed on the
  same branch immediately after it.
