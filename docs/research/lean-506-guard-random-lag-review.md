# Independent review of the lag form of `D` and the `U'` guard decision in Lean (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **independent review note, PASS; comments only, no repair needed, no FAIL.**
Session 50, 2026-12-13, branch `research/506-s50-leanp13chk-20261213`,
based on `origin/research/506-s50-leanp13-20261213` at `5ea853f8`
(which is based on `origin/optimal-noisy` at `4270fb6f`; I merged the current
`origin/optimal-noisy` at `5872bdda` into the review branch first).
The reviewer wrote none of the reviewed Lean, documentation or verifier.
Exactly `epsilon = 1/20`; no other noise rate is considered. No milestone
completion is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2/3: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This review changes no goal and proves no general lower bound.

Reviewed material (all at `5ea853f8`, before this review):
`AssemblyP1/Noisy5BLGuardRandomRepair.lean` (the appended block),
`AssemblyP1.lean` lines 1678-1703 (`#print axioms`),
[lean-506-guard-random-lag-506.md](lean-506-guard-random-lag-506.md),
the mapping-table update in [lean-506-guard-random.md](lean-506-guard-random.md),
and [verify_506_guard_lag.py](verify_506_guard_lag.py). Source note:
[full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md)
(Proposition 1.3, Lemma VE, the test `Psi_U'`), independently audited in
[full-read-bl-guard-repair-audit-506.md](full-read-bl-guard-repair-audit-506.md);
`Psi_U` itself is Section 3 of
[full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md).

Environment: billy-dev, Lean `v4.34.0` (`leanprover/lean4:v4.34.0`),
`LEAN_NUM_THREADS=2`, one build at a time. The worktree `.lake` was populated
by copying the package tree and compiled artifacts from an already-built
checkout (`cp -a`; the originals were not modified), so Mathlib was not built
from source.

## Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `lake build --wfail AssemblyP1.Noisy5BLGuardRandomRepair` | **PASS** (9156 jobs, exit 0) |
| 2 | `lake build --wfail AssemblyP1` (root) | **PASS** (10040 jobs, exit 0) |
| 3 | `#print axioms` on every new endpoint | **PASS** (26/26; standard axioms only, two definitions with none) |
| 4 | No `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe` | **PASS** |
| 5 | Each Lean statement matches the note statement it claims | **PASS** (comments in Section 5) |
| 6 | `PsiU` with an abstract `Other` is not read as more than it proves | **PASS** |
| 7 | The notes are honest about what is and is not formalized | **PASS** |
| 8 | Existing proof links / proof-link checks | **PASS** (`paper/test-proof-links.py`, 12 tests) |
| 9 | Python verifier `verify_506_guard_lag.py` | **PASS** (all checks) |
| 10 | `git merge-tree` into `origin/optimal-noisy` | **PASS** (clean) |
| 11 | `python3 scripts/check-research-docs.py` | **PASS** |
| 12 | Overall | **PASS** (comments only; no mathematical or kernel issue) |

## 1-2. Builds

```
$ LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5BLGuardRandomRepair
✔ [9156/9156] Built AssemblyP1.Noisy5BLGuardRandomRepair (298s)
Build completed successfully (9156 jobs).        # exit 0

$ LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1
Build completed successfully (10040 jobs).       # exit 0
```

The job counts agree with the author's recorded evidence (9156 and 10040).
`--wfail` was used on both, so no warning was turned into a pass. The reviewed
files at the review HEAD are byte-identical to `5ea853f8`
(`git diff --stat 5ea853f8 HEAD -- <the five files>` is empty), so the build is
of the reviewed content in its merged context.

## 3. Axioms

All 26 new endpoints are printed with `#print axioms` in `AssemblyP1.lean`
lines 1678-1703 (I checked the name set against the new declarations in the
module). Results from the root build log:

- `cshift`, `cshift_val_mod`: `does not depend on any axioms`;
- `cshift_zero`, `cshift_add`: `[propext]`;
- every other endpoint (`sum_cshift`, `lagSum`, `lagSum_eq_shift_mul`,
  `arith_Ico`, `sum_sliding_sq`, `lagSelf`, `sum_boole`,
  `readCount_window_eq_sum`, `sum_letterInd`, `sum_letterInd_lag`,
  `lagSelf_zero`, `lagSelf_eq_centered`, `varWindow_readCount_eq_lag`,
  `Wblock_eq_lag`, `Udecide`, `Udecide_accept`, `Udecide_reject`,
  `U_decide_correct`, `PsiU`, `PsiU_eq_true`, `PsiU_sound`, `PsiU_accept`):
  `[propext, Classical.choice, Quot.sound]`.

None reports `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler` (also
absent from the whole root build log). This is exactly what the note claims.

## 4. Forbidden constructs

`grep -nE "sorry|admit\\b|axiom |native_decide|implemented_by|extern |unsafe |opaque |set_option"`
over `AssemblyP1/Noisy5BLGuardRandomRepair.lean` finds only the prose word
"axiom" in the module docstring ("No `sorry`, `admit` or `axiom` is used").
No such construct occurs in the module.

## 5. Statement fidelity

**The read model and the 5% channel.** `noisy5Law S L` is
`noisyLaw (1/20) S L = transform (1/20) (readLaw S L)`, and `transform` averages
`readChannel (1/20)` over clean reads; `readChannel` is the product of
`baseChannel (1/20)` with `baseChannel eps x y = if x = y then 1 - eps else eps/3`
(`19/20` match, `1/60` each mismatch). This is the repository's symmetric
substitution channel at exactly `1/20`, and `S.window L t` is the contiguous
circular window. No other channel or noise rate is used.

**Proposition 1.3.** The source note states
`r_k(a) = (1/h) sum_t ([S_{t+k}=a] - p_a)([S_t=a] - p_a)` and
`D(S) = sum_a [L p_a(1-p_a) + 2 sum_{k=1}^{L-1}(L-k) r_k(a)]`, with
`D(S) = sum_a Var_t(C_a)` and `r_0(a) = p_a(1-p_a)`. In the module:

- `lagGenome S d a a = #{i : S_i=a and S_{i+d}=a}/h`, `lagSelf` is
  `lagGenome - p_a^2`, and `lagSelf_eq_centered` proves the displayed centred
  average with `S.sym` and the cyclic shift; `lagSelf_zero` proves
  `r_0 = p_a(1-p_a)`;
- `varWindow_readCount_eq_lag` is the per-letter
  `Var_t(C_a) = L p_a(1-p_a) + 2 sum_{d=1}^{L-1}(L-d) lagSelf d a` for the
  existing `varWindow` over the existing `readCount` of `S.window L t`;
- `Wblock_eq_lag` is the summed form over the four letters, via the existing
  `sum_varWindow_eq_Wblock`, and `Wblock` is exactly `D(S)` (the mean over
  starts of the squared deviation from `L p_a`, the mean window count being
  `L p_a`).

The Lean statement has no hypothesis on `L` and none on `S` beyond
`DNAGenome`, so it is the note's general identity, not a special case of it.
`sum_sliding_sq` is the standard
`sum_t (sum_{i<L} f(t+i))^2 = L sum f^2 + 2 sum_{d=1}^{L-1}(L-d) sum_t f(t+d) f(t)`
on the cycle; the finite verifier checks it exactly on small instances.

**The `U'` decision.** `Ustat` is the repair note's
`U' = (1/(n-1)) sum_i sum_a (X_{i,a} - Xbar_a)^2`, `Theta L` is
`29L/300 + 49L/450`, and `Udecide r = decide (Ustat r <= Theta L)` is the
conjunct "reject if `U' > Theta`". `Udecide_accept` is `U_accept_correct`
transported to `Udecide r = true` (hypotheses `S.len = L`, `L >= 2`, `n >= 2`,
`u >= 3`, `2^29 L (u + ln L) <= n`, error `2^-u`), and `Udecide_reject` is
`U_reject_correct` transported to `Udecide r = false` (`L/4 < Wblock S L`,
`2^200 L^3 u/52500 <= n`, error `2^-(u+2)`). `U_decide_correct` is their
conjunction. The two statements are exactly the existing kernel-checked ones,
not weakened.

*Comment (non-blocking).* `Udecide_accept` carries `U_accept_correct`'s
`2^-u`, while Lemma VE item 4 in the repair note gives the stronger
`Pr[U' > Theta] <= 2^-(u+2)` (kernel-checked as `U_tail`). The note's table
calls this row "Lemma VE item 4 / item 3 in decision form" but the parenthetical
names `U_accept_correct`, and the packet itself specifies the accept error
`2^-u`, so no claim is false; the stronger decision form follows immediately
from `U_tail` if it is wanted later.

**The assembled guard.** `PsiU Other r = decide (Other r) && Udecide r` and
`PsiU_eq_true` decomposes it. `PsiU_sound` proves, for every `Other`, that
`Pr[PsiU Other = true] <= 2^-(u+2)` when `Wblock S L > L/4` and `n` is at the
soundness threshold: `PsiU` acceptance implies `Ustat <= Theta`, and
`U_sound` bounds that event. This is exactly the `U'` reject side; it is not
soundness of the assembled guard. `PsiU_accept` proves the union bound
`1 - (A + 2^-u) <= Pr[PsiU Other = true]` at `h = L` under
`1 - A <= Pr[Other]`; `A` is not bounded and this is not the guard's
completeness theorem. Both statements are conditional exactly as claimed, and
neither assumes its conclusion.

*Comment (non-blocking).* `PsiU` is a predicate on reads only, with no
candidate argument, so `Other` can stand for the candidate-dependent
conjuncts (primitivity, `(V)`, `(S)`, `(UM)`, `(BND)`) only at a fixed
candidate. The note already says `Other` is a placeholder and not a definition
of the guard, so this does not overstate.

## 6. What the notes say

The new note's status line says "author's note; not independently audited",
its table marks `PsiU`, `PsiU_sound`, `PsiU_accept` as "**partially
formalized**", and Sections 3-4 state repeatedly that `Other` is not the gate,
primitivity, `(V)`, `(S)`, `(UM)`, `(BND)` or `(Q)`, that `Psi_U'` as an
assembled test and Theorem SG-2L remain open in Lean, and that no claim is made
about `h != L`, `h = 2L`, `h > 2L`, Theorem OB or Proposition SP. The mapping
table in [lean-506-guard-random.md](lean-506-guard-random.md) is updated in the
same direction ("partially formalized: `U'` conjunct and union-bound assembly
only"). This is accurate: the note explicitly does not claim the guard is
formalized.

*Comment (non-blocking).* The module docstring groups "`PsiU_sound` and
`PsiU_accept`" under "(union bound)"; only `PsiU_accept` is the union bound,
`PsiU_sound` is monotonicity plus `U_sound`.

## 7. Finite verifier

`python3 docs/research/verify_506_guard_lag.py` prints exactly the output
recorded in the note, ending `OK: all guard-lag checks passed`. It uses
`fractions.Fraction` only. It checks the sliding-window identity
(`h = 2..6`, three deterministic functions, `L = 0..8`), Proposition 1.3 on
13600 `(word, L)` instances (all DNA words of length 2..5, `L = 0..9`), the
lag-zero identity, the audited `A^13 C^14`, `L = 18` instance (`68/3` on both
sides, which also cross-validates the script's `wblock` against the repair
note's independently audited `D`), `Theta = 29L/300 + 2t` for `L = 2..49`, the
exact rational side conditions `7/6`, `2`, `2` that the Lean proofs discharge
by `norm_num` (`hconst`, `hA` in `U_sound`/`U_tail`), and the Boolean identity
`Other and U' <= Theta = Other and not (Theta < U')`. This is finite exact
evidence, not a substitute for the kernel proofs; the general statements are
the Lean theorems.

## 8. Proof links and repository checks

`paper/test-proof-links.py`: 12 tests OK. `paper/verify-proof-links.py`
verifies links in a built PDF and needs a paper build with LaTeX/Poppler;
neither a PDF nor the tools exist in this packet, so it was not run. The branch
touches no `paper/` file and appends to the Lean files without changing any
existing declaration or line, so the frozen proof links are unaffected.

`git merge-tree --write-tree origin/optimal-noisy HEAD` exits 0 (clean merge
into `origin/optimal-noisy` at `5872bdda`). `python3
scripts/check-research-docs.py` passes.

## Ledger

- **Question.** Independent review of the new Lean work for #506 milestone 3
  at exactly `epsilon = 1/20`: Proposition 1.3 of the repair note in per-letter
  and summed form, the `U'` guard decision, and the partially assembled guard
  `PsiU`, before merging into `optimal-noisy`.
- **Result.** PASS, comments only, no FAIL. Both `--wfail` builds succeed
  (9156 and 10040 jobs); all 26 new endpoints have only standard axioms
  (`cshift`, `cshift_val_mod` none; `cshift_zero`, `cshift_add` only `propext`);
  no forbidden construct occurs; the Lean statements match the source
  statements they claim (Proposition 1.3 exactly, the `U'` decision exactly as
  the existing kernel-checked lemmas, `PsiU` only as an explicitly conditional
  assembly); the notes are honest about the open remainder; the verifier,
  proof-link tests, documentation check and merge-tree check pass.
- **Epistemic class.** Independent review of kernel-checked Lean (positive
  result) plus exact finite arithmetic; the reviewer wrote none of the
  reviewed material.
- **Assumptions.** The existing repository read model and 5% channel
  (`noisy5Law`, `readChannel`, `baseChannel`, `DNAGenome`, `DNARead`) and the
  existing definitions of `Wblock`, `lagGenome`, `varWindow`, `Ustat`, `Theta`;
  no new modelling assumption, no new axiom.
- **Evidence.** The module and root builds above, the `#print axioms` block at
  `AssemblyP1.lean` 1678-1703, `verify_506_guard_lag.py`, `paper/test-proof-links.py`,
  `scripts/check-research-docs.py`, and `git merge-tree`.
- **Failed approaches.** None needed: the review raised no counterexample. The
  only limitations found are comment-level (the `2^-u` accept side vs Lemma VE
  item 4's `2^-(u+2)`; the read-only type of `Other`; one module-docstring
  grouping), none affecting a theorem.
- **Recommended next packet.** Formalize the remaining `Psi_U'` conjuncts
  (gate, primitivity, `(V)`, `(S)`, `(UM)`, `(BND)`, `(Q)`) with a candidate
  argument, then assemble Theorem SG-2L; alternatively strengthen
  `Udecide_accept` to `U_tail`'s `2^-(u+2)` tail.
- **Branch and commit.** Branch `research/506-s50-leanp13chk-20261213`, based on
  `origin/research/506-s50-leanp13-20261213` at `5ea853f8` with
  `origin/optimal-noisy` (`5872bdda`) merged; the review commit adds this note.
