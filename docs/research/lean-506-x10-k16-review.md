# Independent review of the order-16 Lean work for #506 milestone 3

Status: **independent review**, written by an agent that wrote none of the
reviewed code. Reviewed branch `research/506-s50-leani16-20261213` at
`7dca7851`, based on `origin/optimal-noisy` at `b2c596f0`; at review time the
local `origin/optimal-noisy` was `7c9a8635` (seven commits later), and merging
into it is clean (Section 8). Session 50, 2026-12-13. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered. No
milestone completion and no general lower bound is claimed.

Labels: **PASS**, **PASS with repair**, **FAIL**; **kernel-checked** means
checked by Lean's kernel in this review; **proved here** refers to the note
under review, not to this review.

## Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `lake build ... --wfail` of `AssemblyP1.X10K14Inversion`, `AssemblyP1.X10K16Inversion`, `AssemblyP1.X10K16Sample` | **PASS** |
| 2 | Root build `lake build +AssemblyP1` | **PASS** |
| 3 | `#print axioms` on every new declaration (including every endpoint listed in Section 12) | **PASS** (only `propext`, `Classical.choice`, `Quot.sound`) |
| 4 | No `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe` | **PASS** |
| 5 | Each Lean statement matches the note statement it claims | **PASS** (two qualifications in Section 5, neither a mismatch) |
| 6 | Constants agree with the merged note (`C_0`, the gate, `T16`, `V_16`, `B_16`, `C_B`) | **PASS** |
| 7 | Section 12 is honest about what is and is not formalized | **PASS** |
| 8 | Existing proof links and documentation checks still pass | **PASS** |
| 9 | Merge into `origin/optimal-noisy` is clean | **PASS** |
| 10 | Commits are signed and attributed as the repository policy requires | **PASS** |

No item fails. I found no defect that required repairing the reviewed branch,
so this review changes no Lean source: its only commits are this note and its
finite verifier.

## 1. What was reviewed

The branch adds, over `b2c596f0`:

* `AssemblyP1/X10K14Inversion.lean`: the H14 converse
  (`forced_of_windows14Distinct`, `hInv_of_windows14Distinct`,
  `HInv_iff_windows14`);
* `AssemblyP1/X10K16Inversion.lean` (new): the order-16 determination step
  and the `15 -> 16` margin and forcedness;
* `AssemblyP1/X10K16Sample.lean` (new): the `r = 16` constants, variance,
  Bernstein tail, union bound, rounding gate and the `T16`/`C_0` arithmetic;
* `AssemblyP1.lean`: imports of the two new modules and 21 `#print axioms`
  lines;
* `docs/research/x10-decoder-half-506.md`: the new Section 12 (Lean status).

Both commits (`ecd39dd5`, `7dca7851`) are by Otto Jung and carry a good
signature from the configured key (`08AF2726...D7B1BA2B`), with an Antonina
Agent co-author trailer. `git diff --stat b2c596f0..7dca7851` is
`5 files changed, 868 insertions(+)`.

The controlling scope is the milestone-2/3 packet in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): exactly
`eps = 1/20`, primitive circular singleton own-length spectrum fibres of
unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start
oriented reads of common length `L`, the estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`. This review checks the Lean work
against that scope and against
[x10-decoder-half-506.md](x10-decoder-half-506.md) and its audit
[x10-decoder-half-audit-506.md](x10-decoder-half-audit-506.md).

## 2. Builds

Run in my own worktree, on the reviewed commit, with the copied `.lake`
package cache (no Mathlib rebuild), `LEAN_NUM_THREADS=2`, one Lean build at a
time:

```
lake build AssemblyP1.X10K14Inversion --wfail   # success, 9029 jobs, 180 s
lake build AssemblyP1.X10K16Inversion --wfail   # success, 9030 jobs,  74 s
lake build AssemblyP1.X10K16Sample  --wfail     # success, 9157 jobs,  74 s
lake build +AssemblyP1                         # success, 9969 jobs
```

There are no warnings in the three module builds (with `--wfail` any warning
would fail the build). The root build executes all the new `#print axioms`
commands and succeeds. Toolchain: `leanprover/lean4:v4.34.0`, Lake 5.0.0.

## 3. Axioms

I parsed the root build log for the 21 endpoints printed in
`AssemblyP1.lean`, and I also ran `#print axioms` directly on all 49
declarations added by the branch (5 in `X10K14Inversion` after line 724, 11
in `X10K16Inversion`, 33 in `X10K16Sample`), so the check is not limited to
the printed list. Every one depends only on a subset of the repository's
standard axioms `propext`, `Classical.choice`, `Quot.sound` (43 use all
three, 5 use `propext` and `Quot.sound`, 1 uses `Quot.sound` only; the
definitions `V16`, `B16`, `C16`, `T16`, `C016`, `succSet16`, `Forced16`,
`consecutive16`, `est16`, `Good16` were included and are clean as well):

| endpoint | axioms |
|---|---|
| `X10K14Inversion.HInv_iff_windows14` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K14Inversion.forced_of_windows14Distinct` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Inversion.p2_of_windows15Distinct` | `propext`, `Quot.sound` |
| `X10K16Inversion.d16_determines` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Inversion.d16_determines_of_kStar_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Inversion.D_eq_sum_D_succ` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Inversion.D15_eq_of_D16_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Inversion.forced16_of_windows15Distinct` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Sample.var_Tstat_channel_le_r16` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Sample.var_Tstat_noisy_le_r16` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Sample.per_query_tail16` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Sample.card_mer16` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Sample.bad16_le` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Sample.est16_eq_of_good` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Sample.gate16` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Sample.C16_le` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Sample.C16_log_threshold_le` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Sample.gate16_of_threshold` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Sample.gate16_of_T16` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Sample.two_le_log` | `propext`, `Classical.choice`, `Quot.sound` |
| `X10K16Sample.T16_le_C016_mul_scale` | `propext`, `Classical.choice`, `Quot.sound` |

The remaining 28 declarations are the helper lemmas and definitions of the
three modules; their `#print axioms` output has the same three-axiom
restriction (summary above). No `sorryAx` and no new axiom appears.

## 4. Hygiene

A grep of the three modules for
`sorry|admit|axiom|native_decide|implemented_by|unsafe` finds only the
docstring sentences "No new axiom, `sorry` or `admit`" in
`X10K16Inversion.lean:29` and `X10K16Sample.lean:25`; there is no forbidden
construct in code. The only `set_option`s are `autoImplicit false`. No
`opaque`, `extern`, `partial` or attribute-based escape is used. The wiring
diff of `AssemblyP1.lean` adds only imports and `#print axioms` lines.

## 5. Statement matching

I read every new declaration and compared it with the note and audit
statement it claims. The Lean definitions are the merged ones
(`specCount`, `IsPrimitive`, `P2`, `noisy5Law`, `Tstat`, `Dcount`); no new
spectrum or channel definition is introduced.

| Lean endpoint | Note statement | Verdict |
|---|---|---|
| `HInv_iff_windows14 : HInv ↔ H10 ∧ WindowsDistinct 14` | Theorem H14, third form `H_inv = H^(14)` ([note](x10-decoder-half-506.md) Section 0.1 and 3; audit Section 2) | **PASS**: `H^(14)` is by definition `H_10` plus pairwise distinct `14`-windows ([note](x10-decoder-half-506.md) line 66). No `L >= 14` hypothesis is needed, so the Lean statement is stronger in `L`. |
| `forced_of_windows14Distinct` | the forcedness step of the H14 converse (note Section 3, audit Section 2.2 step 2) | **PASS** |
| `p2_of_windows15Distinct` | `P2` at read length `16` on `H^(15)`, the hypothesis of the complete-spectrum uniqueness used in I16 (note Section 4.3) | **PASS** |
| `d16_determines` | the order-16 determination step of I16: equal exact `D_16` spectra and `S in H^(15)` give `T ~ S` | **PASS**; it is deterministic and quantifies over every `T` of the same length, which is stronger than the branch's `(P-sound)` use |
| `d16_determines_of_kStar_eq` | the slice form on `{k* = 15}` (note Section 0.2) | **PASS**: `kStar_spec` supplies `WindowsDistinct 15` from `kStar = 15`; `H10` is an explicit hypothesis, matching `H^(15)`. |
| `D_eq_sum_D_succ` | the margin step `Dhat_15(e) = sum_z Dhat_{e z}` (note Section 4.2 step 4) | **PASS**, as the exact truth-spectrum identity: the module docstring says explicitly "exact on the truth spectrum"; the corresponding statement for the inverted estimate `Dhat` is not formalized. |
| `D15_eq_of_D16_eq` | the margin depends only on the order-16 spectrum | **PASS** |
| `forced16_of_windows15Distinct` | forcedness of the `15 -> 16` successor map on `H^(15)` | **PASS** |
| `V16`, `B16`, `C16` | Lemma 4.1: `V_16 = 16^2 alpha^32`, `|T_c| <= alpha^16`, `C_B = 8V_16 + (8/3) alpha^16` | **PASS**: `V16 = 256 alpha^32`, `B16 = alpha^16`, `C16 = 8 V16 + (8/3) B16` (the note's `C_B`; only the name differs). |
| `per_query_tail16` | `Pr[(n)/(2L) <= |sum_i (T_i - D/L)|] <= 2 exp(-n/(C_B L))` | **PASS**: it is the general `bernstein_two_sided` at `M = 2 B16`, `sigma^2 = V16/L`, `eps = 1/(2L)`; the exponent identity `... = -n/(C16 L)` is proved in the module. |
| `bad16_le` | the union bound over the `4^16` coordinates | **PASS** (`card_mer16 : 4^16`; `consecutive16` is injective at `16 <= L`). |
| `est16_eq_of_good` | the rounding step: deviation `< 1/(2L)` recovers the exact integer count | **PASS** (`round_eq_of_abs_lt_half`) |
| `gate16` | `Pr[E] >= 1 - delta` when the union-bound budget is `<= delta` | **PASS**; the event is exactly `forall c, est16 c = D_16(S)_c`. |
| `gate16_of_threshold` | `n >= C_B L (ln(2*4^16) + ln(1/delta))` suffices | **PASS**: the threshold is `C16 L (log 2 + 16 log 4 + log(1/delta))`. |
| `gate16_of_T16` | `n >= T16(u,L)` and `log(1/delta) <= u log 2` suffice at `u >= 3` | **PASS**: `T16` is exactly `max(30000 L(u+24), 3*10^11/L)`; the proof uses the first term and `C16_log_threshold_le`. |
| `T16_le_C016_mul_scale` | the `N*` scale `T16 <= 10^18 N*` (note Section 4.3, audit Section 3.2) | **PASS** as arithmetic: `T16 u L <= C016 * (10^-8 L (u + log L))` with `C016 = 10^18`. Since `X5(3)` is stated with `t = log2(1/delta)` ([composition3](composition3-promise-506.md) line 291), `delta = 2^-u` gives `t = u`, so this composes with the imported lower bound `10^-8 L(t + ln L) <= N*` exactly. The composition itself is not formalized (Section 7). |

Two qualifications, neither a mismatch of a claimed statement:

* The middle equivalence of Theorem H14, `HInv ↔ WindowsDistinct 14` with no
  `H_10` conjunct, is *not* formalized: the Lean endpoint carries `H10` on
  the right, and the missing implication `WindowsDistinct 14 -> H10` is the
  easy primitivity argument of the note (audit Section 2.3 records the same
  gap). Section 12 states the conjunctive form, so it does not overclaim.
* `D_eq_sum_D_succ` is the truth-spectrum identity. Its use for the branch's
  `Dhat` is definitional once `Dhat = D_16(S)` holds, but no Lean statement
  here relates `Dhat` to `D_16(S)`; that is the gate, which is formalized
  probabilistically in `gate16`.

I found no weakened hypothesis, changed constant, vacuous premise, or
definition that trivializes a claimed statement. In particular `HInv` is the
note's literal definition (primitive, forced `14 -> 15` successor map,
single `L`-cycle), and `kStar` is the note's level function (total in Lean,
documented at [note](x10-decoder-half-506.md) line 69).

## 6. The read model and the channel

`noisy5Law S L` is definitionally `noisyLaw (1/20) S L = transform (1/20)
(readLaw S L)`: `n` iid uniform-start oriented reads of length `L` from the
circular genome, passed through the product substitution channel
`readChannel (1/20)`, whose per-letter law is `baseChannel (1/20) x y =
19/20` if `x = y` and `1/60` otherwise. The inverse score is
`M5R(a,a) = 59/56`, `M5R(a,b) = -1/56` with `alpha5 = 59/56`; the merged
audit already checked `K5R = baseChannel (1/20)` and both inverse
identities. This is exactly the repository's 5% channel and the scope's read
model; the new module only instantiates it at `r = 16`.

## 7. Constants and Section 12

Independently of Lean (finite verifier, Section 9): `alpha = 59/56`,
`V16 = 1359.83...`, `B16 = 2.3047...` and `C16 = 10884.85... <= 11000`
(approximate decimals; the verifier decides exactly in
`Fraction`); the gate inequality `C16 (ln 2 + 16 ln 4 + u ln 2) <=
30000 (u+24)` holds at `u = 3` and its slope is dominated, matching
`C16_log_threshold_le`; the `T16` definition and `C016 = 10^18` agree
textually with note lines 105-111 and 390-397.

Section 12 is honest about the boundary:

* it says the `N*` lower bound and the word-RAM accounting are imported
  audited statements, not formalized; indeed no Lean statement in this branch
  mentions `N*` or a word-RAM cost model;
* it lists only the determination/gate pieces, not the branch algorithm
  `out_inv16`, the verifier `check_inv16`, the cycle traversal or the
  certificate; none of those is formalized, and Section 12 does not say it
  is;
* it keeps the earlier "not Lean-checked" statements as the state at audit
  time instead of silently rewriting them;
* it does not claim a decoder on `H_10`, a general lower bound, or milestone
  completion.

One expository nuance: `T16_le_C016_mul_scale` is arithmetic only, and the
step from it to `T16 <= 10^18 N*` is the imported `X5(3)` lower bound plus
`t = u`; Section 12 names the missing `N*` comparison, so the boundary is
correctly drawn.

## 8. Existing checks and merge

* `python3 scripts/check-headlines.py`: PASS (`98` numbered results covered,
  `133` explicit headline statements, `52` MainResults signatures).
* `python3 scripts/check-research-docs.py`: PASS.
* `python3 docs/research/verify_506_x10_decoder_half.py`: `43` checks,
  "all checks passed" (the recorded Section 8 output is reproduced).
* `python3 docs/research/verify_506_x10_decoder_half_audit.py`: `63` checks,
  "all checks passed".
* `python3 docs/research/verify_506_lean_k14_inversion_audit.py` and
  `..._k14_sample_audit.py`: PASS.
* `git merge-tree --write-tree origin/optimal-noisy HEAD` (at
  `7c9a8635`): exit 0, tree `f5e90b94...`; against the packet base
  `b2c596f0`: exit 0, tree `55bd5a59...`. Clean.

## 9. Finite verifier

[`verify_506_lean_k16_review.py`](verify_506_lean_k16_review.py) is a
standard-library-only, `Fraction`-exact check of the numerical facts this
review states independently of Lean: the formulas for `V16`, `B16`, `C16`,
`C16 <= 11000`, the gate endpoint and slope, the `T16`/`C016` definitions
against the source text, and the elementary inequalities used in the `T16`
scale proof. It is evidence only; Lean's kernel and the build/axiom checks
above are the actual verification.

## 10. What this review does not establish

* It does not formalize the remaining H14 middle equivalence, the `Dhat`
  version of the margin, the `out_inv16`/`check_inv16` algorithms, the
  `O(nL)` word-RAM accounting, or the `N*` comparison.
* It does not re-audit the whole decoder-half note; it checks only the
  statements the Lean work claims.
* A passing review is not a proof of the #506 milestone, and no lower bound
  is claimed.

## 11. Ledger

- **Question.** Is the new Lean work of `research/506-s50-leani16-20261213`
  (`7dca7851`) correct, kernel-checked, hygienic, faithful to the merged
  decoder-half note, and safe to merge into `origin/optimal-noisy`?
- **Result.** Yes. The three modules build with `--wfail`, the root builds,
  all 49 new declarations use only the standard axioms, there is no
  forbidden construct, every statement matches the note statement it claims,
  the constants `V_16`, `B_16`, `C_B`, `T16` and `C_0 = 10^18` agree,
  Section 12 is honest about the `N*` and word-RAM boundary, the existing
  checks pass, and the merge is clean. Ten items PASS; none fails and no
  repair was needed.
- **Epistemic class.** Independent code review with kernel checks: kernel-
  checked Lean facts, exact finite arithmetic, build and axiom inspection.
  Not a re-audit of the note's probability argument and not a new proof.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock and read model;
  the toolkit at `v4.34.0`; the packet's stated branch and base; the
  imported audited statements of the note at their recorded scope.
- **Evidence.** The four builds of Section 2; the axiom table of Section 3;
  the hygiene grep of Section 4; the statement table of Section 5; the
  constants of Section 7; the existing checks and `merge-tree` of Section 8;
  the finite verifier of Section 9.
- **Failed approaches.** None in this review; the only tempting shortcut was
  to read `HInv_iff_windows14` as the full middle form `HInv ↔
  WindowsDistinct 14`, which is not justified without the missing
  `WindowsDistinct 14 -> H10` implication, even though Section 12 states the
  conjunctive form correctly.
- **Recommended next packet.** (a) Add `H10_of_windows14Distinct` so the
  middle form of H14 is kernel-checked; (b) formalize an `N*` lower-bound
  interface to compose `T16_le_C016_mul_scale` into `T16 <= 10^18 N*`; (c)
  only then consider the branch/verifier and word-RAM parts. No milestone
  completion should be claimed from the present work.
- **Branch and commit.** `research/506-s50-leani16chk-20261213`, base
  `research/506-s50-leani16-20261213` at `7dca7851`; this note and
  `verify_506_lean_k16_review.py` are committed signed on it.
