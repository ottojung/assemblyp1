# Proposition 1.3 and the `U'` guard decision in Lean (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **kernel-checked Lean, positive result, author's note; not independently
audited.** Session 50, 2026-12-13, branch `research/506-s50-leanp13-20261213`,
based on `origin/optimal-noisy` at `4270fb6f`. Exactly `epsilon = 1/20`; no
other noise rate is considered. No milestone completion is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2/3: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This note changes no goal and proves no general lower bound.

Source and predecessors:
[full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md)
(Proposition 1.3 and Lemma VE; independently audited, PASS with repairs
R-1..R-8), [lean-506-guard-random.md](lean-506-guard-random.md) (the Lean
mapping, whose "not formalized" list this note reduces by one item),
[lean-506-guard-random-accept-506.md](lean-506-guard-random-accept-506.md)
and [lean-506-guard-random-accept-review.md](lean-506-guard-random-accept-review.md)
(the accept side, PASS with one comment repair). The review recommended
"formalize the remaining conjuncts of `Psi_U'` (or Proposition 1.3) before
attempting Theorem SG-2L"; this note does Proposition 1.3 and the `U'`
decision, and does **not** attempt Theorem SG-2L.

Companion finite verifier:
[verify_506_guard_lag.py](verify_506_guard_lag.py) (standard library and
`fractions.Fraction` only; exact arithmetic; no randomness, no floating point
in any decision).

## 0. Result

All statements are in `AssemblyP1/Noisy5BLGuardRandomRepair.lean` (namespace
`AssemblyP1.Noisy5BLGuardRandomRepair`), reusing `lagGenome`, `genomeFreq`,
`readCount`, `Wblock`, `varWindow`, `Ustat`, `Theta`, `eventProb` and the
earlier lemmas of the same module; no definition is duplicated or weakened.

| Repair-note item | Lean name | Status |
|---|---|---|
| Proposition 1.3, per letter (`Var_t(C_a) = L p_a(1-p_a) + 2 sum_{k=1}^{L-1} (L-k) r_k(a)`) | `varWindow_readCount_eq_lag` | **kernel-checked** |
| Proposition 1.3, summed (`D(S) = sum_a [...]`) | `Wblock_eq_lag` | **kernel-checked** |
| The lag `r_k(a)` | `lagSelf` (`lagGenome S k a a - p_a^2`) | defined |
| The lag as the note's centered average | `lagSelf_eq_centered` | **kernel-checked** |
| `r_0(a) = p_a(1-p_a)` | `lagSelf_zero` | **kernel-checked** |
| The underlying sliding-window identity | `sum_sliding_sq` | **kernel-checked** |
| The `U'` conjunct of `Psi_U'` as a decision | `Udecide` | defined |
| Lemma VE item 4 / item 3 in decision form | `Udecide_accept`, `Udecide_reject` | **kernel-checked** (reusing `U_accept_correct`, `U_reject_correct`) |
| Both sides in one statement | `U_decide_correct` | **kernel-checked** |
| Assembled guard with the non-`U'` conjuncts as `Other` | `PsiU`, `PsiU_sound`, `PsiU_accept` | **partially formalized** (see Section 3) |
| Theorem SG-2L | none | **not formalized** |
| Theorem OB, Proposition SP, `h != L` | none | **not formalized** |

## 1. Proposition 1.3

The note's `r_k(a) = (1/h) sum_t ([S_{t+k}=a] - p_a)([S_t=a] - p_a)` is
represented by `lagSelf`, and `lagSelf_eq_centered` proves exactly that
displayed average (with `S.sym` and the cyclic shift `cshift`). The main
statements are:

```lean
theorem varWindow_readCount_eq_lag (S : DNAGenome) (L : ℕ) (a : DNA) :
    varWindow S (fun t => (readCount (S.window L t) a : ℝ)) =
      (L : ℝ) * genomeFreq S a * (1 - genomeFreq S a) +
        2 * ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℝ) * lagSelf S d a

theorem Wblock_eq_lag (S : DNAGenome) (L : ℕ) :
    Wblock S L = ∑ a : DNA, ((L : ℝ) * genomeFreq S a * (1 - genomeFreq S a) +
      2 * ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℝ) * lagSelf S d a)
```

There is no hypothesis on `L` beyond `L : ℕ` and none on `S` beyond being a
circular genome: in particular the identity does not need `h >= L`, `h < 2L`
or primitivity. This is the note's statement, not a special case.

The proof route is `sum_sliding_sq`: for a function `f` on `Fin h`,

```lean
theorem sum_sliding_sq {h : ℕ} (hh : 0 < h) (f : Fin h → ℝ) (L : ℕ) :
    (∑ t : Fin h, (∑ i : Fin L, f (cshift hh t i)) ^ 2) =
      (L : ℝ) * (∑ t : Fin h, f t ^ 2) +
        2 * ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℝ) * lagSum hh f d
```

proved by induction on `L` (the recurrence
`B_{L+1}(t) = B_L(t) + f(t+L)`, a cyclic reindexing
`sum_cshift`, and the arithmetic step `arith_Ico`). Applying it to
`f(t) = [S_t=a] - p_a` gives the per-letter identity via
`readCount_window_eq_sum`, `sum_letterInd`, `sum_letterInd_lag`, `lagSelf_zero`
and `lagSelf_eq_centered`; summing over the four letters and using
`sum_varWindow_eq_Wblock` gives `Wblock_eq_lag`.

## 2. The `U'` decision

`Udecide r = decide (Ustat r <= Theta L)` is the `U'` conjunct of `Psi_U'`.
The two sides are the existing ones, restated as a decision and not weakened:

```lean
theorem Udecide_accept ... (hSL : S.len = L) ... (hnth : 2^29 * L * (u + ln L) <= n) :
    1 - (1/2)^u <= eventProb (noisy5Law S L) n (fun r => Udecide r = true)

theorem Udecide_reject ... (hnth : 2^200 * L^3 * u / 52500 <= n)
    (hD : L/4 < Wblock S L) :
    1 - (1/2)^(u+2) <= eventProb (noisy5Law S L) n (fun r => Udecide r = false)
```

`U_decide_correct` states the conjunction with the thresholds as implications.
These are exactly `U_accept_correct` and `U_reject_correct` transported along
`decide (Ustat r <= Theta L) = true` and `decide ... = false`; the constants
`Theta = 29L/300 + 49L/450`, `2^29`, `2^200/52500`, `2^-u` and `2^-(u+2)` are
the note's.

## 3. The assembled guard: what is and is not formalized

The test `Psi_U'` of the repair note is `Psi_U` plus the extra conjunct
`U' <= Theta`, where `Psi_U` itself has the gate, primitivity, `(V)`, `(S)`
(short `L`), `(UM)`, `(BND)` and `(Q)` conjuncts of
[full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) Section 3.
**Those other conjuncts are not formalized here.** `PsiU Other r` is
`Other r && Udecide r`, where `Other` is an explicit predicate standing for
them; `Other` is a placeholder, not a definition of the guard.

Two conditional facts are proved about this assembly:

- `PsiU_sound`: when `W_block(S) > L/4` and `n` is at the soundness threshold,
  `Pr[PsiU Other = true] <= 2^-(u+2)` for **every** `Other`. This is the
  reject side and does not use any property of `Other`.
- `PsiU_accept`: at `h = L`, if `1 - A <= Pr[Other]`, then
  `1 - (A + 2^-u) <= Pr[PsiU Other = true]`. This is only the union bound; it
  is not the guard's completeness theorem, and `A` is not bounded here.

Consequently Theorem SG-2L, and `Psi_U'` as an assembled test, remain **open
in Lean**. The mapping table entry "partially formalized" is meant literally:
the `U'` conjunct and the decision algebra are kernel-checked; the rest is a
hypothesis.

## 4. What is not claimed

- No claim that `Psi_U'` or `Psi_U` is formalized: `Other` is not the gate,
  primitivity, `(V)`, `(S)`, `(UM)`, `(BND)` or `(Q)`.
- No claim of Theorem SG-2L, Theorem SG, Theorem OB or Proposition SP.
- No claim about `h != L`, `h = 2L` or `h > 2L`.
- No claim of milestone completion or of a general lower bound.
- No new modelling assumption: the repository read model `noisy5Law` and the
  existing definitions only.

## 5. Build and axiom evidence

Environment: billy-dev, Lean `v4.34.0`, `LEAN_NUM_THREADS=2`, one build at a
time. The worktree `.lake` was populated by copying the package tree and
compiled artifacts from an already-built checkout of the same repository
(`cp -a`; the originals were not modified), so Mathlib was not built from
source.

```
$ LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5BLGuardRandomRepair
Build completed successfully (9156 jobs).

$ LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1
Build completed successfully (10040 jobs).
```

`#print axioms` is printed in `AssemblyP1.lean` for all 26 new endpoints
(lines 1678-1703). Each reports only `[propext, Classical.choice, Quot.sound]`
(or a subset: `cshift` and `cshift_val_mod` none, `cshift_zero`/`cshift_add`
only `propext`). None reports `sorryAx`, `Lean.ofReduceBool` or
`Lean.trustCompiler`. No `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by`, `extern`, `unsafe`, `opaque` or `set_option` occurs in the
module.

## 6. Finite verifier

`python3 docs/research/verify_506_guard_lag.py` (exact `Fraction` arithmetic):

```
[ok] sliding-window identity for h=2..6, 3 deterministic f, L=0..8
[ok] Proposition 1.3: W_block = lag form on 13600 (word, L) instances
[ok] r_0(a) = p_a (1 - p_a) on all words of length 2..5
[ok] S=A^13 C^14, L=18: W_block = lag form = 68/3
[ok] Theta = 29L/300 + 2t = 29L/300 + 49L/450 for L=2..49
[ok] internal constants of U_sound (7/6) and U_tail (2, 2) hold exactly
[ok] PsiU = Other and U' <= Theta on a small (L, U', Other) grid
OK: all guard-lag checks passed
```

The `13600` instances are all words of length 2..5 over the four letters and
all `L = 0..9`; the `68/3` is the audited `A^13 C^14`, `L = 18` instance of
[lean-506-guard-random.md](lean-506-guard-random.md) Section 0. These are
finite instances and exact arithmetic; the general statements are the Lean
theorems of Sections 1-3.

## Ledger

- **Question.** Formalize Proposition 1.3 of
  `full-read-bl-guard-repair-506.md` in Lean and, if time allows, assemble the
  random-half guard decision `Psi_U'`.
- **Result.** Proposition 1.3 is kernel-checked in both its per-letter and
  summed forms (`varWindow_readCount_eq_lag`, `Wblock_eq_lag`) from the
  sliding-window identity `sum_sliding_sq`, with `lagSelf` bridged to the
  note's centered average and to `p_a(1-p_a)` at lag zero. The `U'` conjunct is
  formalized as the decision `Udecide` with both sides
  (`Udecide_accept`, `Udecide_reject`, `U_decide_correct`). The assembled
  guard is only partially formalized: `PsiU` leaves the non-`U'` conjuncts as
  the predicate `Other`, with `PsiU_sound` (reject side, unconditional in
  `Other`) and `PsiU_accept` (union bound, conditional on `Pr[Other]`).
  Theorem SG-2L remains open in Lean.
- **Epistemic class.** Kernel-checked Lean (positive result) plus exact finite
  arithmetic in the verifier; author's note, not an independent audit.
- **Assumptions.** The existing repository read model and 5% channel
  (`noisy5Law`, `readLaw`, `DNAGenome`, `DNARead`) and the existing definitions
  of `Wblock`, `lagGenome`, `varWindow`, `Ustat`, `Theta`; no new modelling
  assumption, no new axiom.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRandomRepair.lean` (new block),
  `AssemblyP1.lean` lines 1678-1703, the `--wfail` builds of the module
  (9156 jobs) and root (10040 jobs), and
  `docs/research/verify_506_guard_lag.py`.
- **Failed approaches.** None recorded: the identity went through by the
  sliding-window induction on the first route. The only obstruction was
  presentational (decidability instances in `eventProb`), resolved by proving
  the monotonicity and union-bound steps directly with the canonical
  instances.
- **Recommended next packet.** Formalize the remaining `Psi_U'` conjuncts
  (gate, primitivity, `(V)`, `(S)`, `(UM)`, `(BND)`, `(Q)`) or the imported
  `(S)`/`(V)` statements, then assemble Theorem SG-2L; an independent review of
  this module is also due.
- **Branch and commit.** Branch `research/506-s50-leanp13-20261213`, based on
  `origin/optimal-noisy` at `4270fb6f`; signed commits on the branch, the Lean
  work in `4aa6a95f` and this note plus the verifier in the commit that adds
  them.
