# The random half of the strong guard in Lean: Lemma CV is false for contiguous reads (#506 milestone 3)

Status: **research note plus kernel-checked Lean module, negative result**.
Session 50, 2026-12-13, branch `research/506-s50-leanguard2-20261213`,
based on `origin/optimal-noisy` at `c41b4d46`. Exactly `epsilon = 1/20`;
no other noise rate is considered. No milestone completion is claimed.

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
[full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md)
(research note, independently audited PASS with repairs R-1--R-6 in
[full-read-bl-guard-strong-audit-506.md](full-read-bl-guard-strong-audit-506.md)),
and the Lean note [lean-506-reversal-guard.md](lean-506-reversal-guard.md)
with its audit [lean-506-reversal-guard-audit-506.md](lean-506-reversal-guard-audit-506.md),
which kernel-checked Lemma SPLIT in `AssemblyP1/Noisy5BLGuardCore.lean` and
recommended this probabilistic packet.

Companion finite verifier:
[verify_506_guard_random.py](verify_506_guard_random.py) (standard library
and `fractions.Fraction` only; exact arithmetic; no randomness, no floating
point in any decision).

## 0. Result

**Lemma CV of the source note is false for this repository's read model**,
and this is kernel-checked:

> Lemma CV (`full-read-bl-guard-strong-506.md` Section 4): `Var_S(X_a) <=
> (27/100) L` for every letter `a` and every truth length `h >= L`.

The read model of the repository is the uniform-start **contiguous** circular
window (`SourceFaithfulIs.Genome.window`) followed by the 5% product channel
(`noisy5Law`). For `S = A^13 C^14` (`h = 27`), `L = 18` and `a = A`:

* the clean window count has `Var(C_A) = 34/3` (exact),
* hence `Var(X_A) >= lam5^2 Var(C_A) = (196/225)(34/3) = 6664/675`,
* while `(27/100) * 18 = 243/50`, and `6664/675 > 243/50`.

So `Var(X_A) > (27/100) L` at `L = 18 < h = 27 < 2L`, inside the regime in
which Proposition CONC uses Lemma CV. In Lean, `lemma_CV_false` proves the
negation of the universally quantified Lemma CV, and `lemma_CV_counterexample`
proves the displayed inequality; both are in
`AssemblyP1/Noisy5BLGuardRandom.lean` (namespace
`AssemblyP1.Noisy5BLGuardRandom`).

Kernel-checked in that module (all at exactly `epsilon = 1/20`, reusing
`noisy5Law`, `readCount`, `genomeCount`, `genomeFreq`, `lam5` from the
existing modules; no definition is duplicated):

| Statement | Lean object |
|---|---|
| the noisy law is the window average of the product channel, `(1/h) sum_t readChannel (1/20) (S.window L t) y` | `noisy5Law_eq_window` |
| conditional letter mean `E[X_a | W] = L/60 + lam5 * C_a(W)` | `sum_readChannel_count` |
| the second moment dominates the squared mean under the channel | `channel_sq_sum_ge` |
| `E[X_a] = L/60 + lam5 * E[C_a]` | `expect_count` |
| `E[X_a^2] >= E[(L/60 + lam5 C_a)^2]` | `expect_count_sq_ge` |
| variance shift/scaling algebra | `var_shift_fin` |
| law-of-total-variance bound `Var(X_a) >= lam5^2 Var_t(C_a(t))` | `varNoisy_ge_lam_sq_varWindow` |
| exact `Var_t(C_A(t)) = 34/3` for the block genome | `varWindow_block27` |
| `lam5^2 * 34/3 = 6664/675` | `lam5_sq_varWindow_block27` |
| negation of Lemma CV | `lemma_CV_false` |
| the positive numerical inequality | `lemma_CV_counterexample` |

What is **not** claimed: this does not refute the guard theorem `(GUARD)`
itself, nor Theorem SG as a mathematical possibility; it refutes the stated
Lemma CV and therefore the proof of the random half as written. The
counterexample truth `A^13 C^14` is primitive (checked by the verifier) and
`L < h < 2L`; membership in the promise class `C_506` is **not** claimed.
Lemma CV is stated without a `C_506` hypothesis, so the refutation applies
to it as stated; a `C_506`-only repair is a different statement and is not
proved here.

## 1. The counterexample in detail

`S = A^13 C^14`, `h = 27`, `L = 18`, `a = A`. A length-18 window of this
circular word contains

```
t      : 0  1  2  3  4  5  6  7  8  9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26
C_A(t) : 13 12 11 10  9  8  7  6  5  4  4  4  4  4  5  6  7  8  9 10 11 12 13 13 13 13 13
```

so `sum_t C_A(t) = 234 = L * 13` (each of the 13 `A` positions is covered by
`L` windows) and `sum_t C_A(t)^2 = 2334`. With the uniform start,

```
Var(C_A) = 2334/27 - (234/27)^2 = 34/3.
```

The source note's variance input `(I-VAR)` is instead the hypergeometric
variance `L p_a (1-p_a) (h-L)/(h-1)`, which for these numbers is `14/9`.
That formula is the variance of the number of `a` in a uniformly random
`L`-subset of the `h` positions, not in a contiguous window: clustered words
have much larger window-count variance. The proof of Lemma CV uses only
`Var(C_a) <= L/4`, and that inequality also fails here (`34/3 > 9/2`).

The Lean chain is exact: `varNoisy_ge_lam_sq_varWindow` gives
`lam5^2 Var(C_a) <= Var(X_a)` by the law of total variance, using only the
conditional mean; `varWindow_block27` computes the window variance by
`decide` from the finite sums; the final arithmetic is `norm_num`/`linarith`.
The finite verifier independently recomputes the same numbers and also
checks the window decomposition against full enumeration of every noisy read
on 20 small instances.

## 2. Consequences for the requested chain

The packet asked, in order, for Lemma CV, Lemma Q0, Proposition CONC and the
error bound of `Psi_U`. Lemma CV is the first item and is false, so the chain
cannot be completed as stated:

* **Lemma Q0** (`E[Z*] = 29L/300 + Wlet`, `Var(Z*) <= L^2(1+3Wlet)`) is *not*
  refuted here and is *not* formalized. Its stated proof uses `(I-LET1)`, not
  Lemma CV, so it is logically independent of the counterexample; it remains
  an open Lean obligation. The same applies to its general-centre derivation.
* **Proposition CONC**: the `(UM)` event and the correction term of the `(Q)`
  event use Lemma CV (`Var(X_a/L) <= 27/(100L)`). Those two probability
  bounds are therefore not available at the audited constants. The `(BND)`
  event uses `(I-BND)` and is independent of Lemma CV. Whether `Psi_U` is
  still strongly sound with a different argument is open; this note does not
  claim it is false.
* **The error bound of `Psi_U`**: it is the composition of Proposition CONC
  with Lemma SPLIT, so the `(UM)`/`(Q)` half cannot be discharged as written.
  The `h >= 2L` and small-`L` cases rest on imported audited tests
  (`(I-VTEST)`, `(I-SMALL)`) and are unaffected by this module.
* **Lemma SPLIT**, already kernel-checked in
  `AssemblyP1/Noisy5BLGuardCore.lean`, is untouched: it is deterministic and
  does not use Lemma CV.

The `R1mult` de Bruijn/Euler graph core of Theorem A12 was not started: the
packet makes it conditional on all four preceding items being complete.

## 3. Build and axiom evidence

Environment: billy-dev, Lean `v4.34.0`, `LEAN_NUM_THREADS=2`, one build at a
time. The worktree's `.lake` was populated by copying the package tree and
compiled artifacts from an already-built checkout of the same repository
(never modifying the source checkout), so Mathlib was not built from source.

```
$ LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5BLGuardRandom
Build completed successfully (9152 jobs).
```

```
$ LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1
Build completed successfully (10034 jobs).
info: AssemblyP1.lean:1530:0: 'AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false' depends on axioms: [propext, Classical.choice, Quot.sound]
info: AssemblyP1.lean:1531:0: 'AssemblyP1.Noisy5BLGuardRandom.lemma_CV_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
info: AssemblyP1.lean:1532:0: 'AssemblyP1.Noisy5BLGuardRandom.varNoisy_ge_lam_sq_varWindow' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit` or `axiom` is used; the only axioms reported are the
three standard ones. The module is imported from `AssemblyP1.lean`.

## 4. Finite verifier

`python3 docs/research/verify_506_guard_random.py` (exact `Fraction`
arithmetic):

```
[ok] [A] S=A^13 C^14, h=27, L=18, a=A: sum_t C(t) = L*13 = 234
[ok] [A] Var(C_A) = 34/3 and Var(X_A) = 18787/1800
[ok] [A] (196/225) Var(C_A) = 6664/675 > 243/50 = (27/100) 18
[ok] [A] so Lemma CV is false
[ok] [B] window decomposition = brute-force noisy variance on 20 (S,L,a) instances
[ok] [D] S=A^13 C^14 is primitive; all 13 block cases L=18..30, h=L+L/2 violate CV
[ok] [C] hypergeometric L p (1-p) (h-L)/(h-1) = 14/9 != Var(C_A) = 34/3
OK: all guard-random checks passed
```

These are finite instances and exact arithmetic checks; the general statements
are the Lean theorems listed in Section 0.

## 5. What is still open

* A corrected variance input for the strong guard under contiguous reads. The
  worst-case window-count variance is `Theta(L^2)`, not `O(L)`, so no
  constant of the form `(27/100)L` can hold; a repaired proof needs either a
  different statistic, a different concentration argument, or an additional
  structural hypothesis on the truth that actually controls letter
  clustering. Whether the promise class `C_506` supplies such control is
  open and not claimed.
* Lemma Q0 and its general-centre form, as a Lean obligation independent of
  Lemma CV.
* Proposition CONC's `(UM)` and `(Q)` events, and the resulting `Psi_U`
  error bound, at the audited constants.
* The `R1mult` graph core of Theorem A12.

## Ledger

- **Question.** Formalize in Lean the random half of the strong whole-read guard at
  exactly `epsilon = 1/20` from the audited note: Lemma CV, Lemma Q0,
  Proposition CONC, the error bound of `Psi_U`, reusing the existing
  `Noisy5BL`/guard-core definitions.
- **Result.** Lemma CV is **false** for the repository's contiguous-window read
  model. Kernel-checked: the window decomposition of `noisy5Law`, the
  conditional letter mean, the second-moment inequality, and
  `Var(X_A) >= lam5^2 Var(C_A)`; for `S = A^13 C^14`, `L = 18`, `Var(C_A) =
  34/3` and `Var(X_A) >= 6664/675 > 243/50 = (27/100)18`. Hence
  `lemma_CV_false`. Lemma Q0, Proposition CONC and the `Psi_U` error bound
  were not completed; the `(UM)`/`(Q)` parts depend on the false lemma.
- **Epistemic class.** Kernel-checked Lean (negative result), plus exact finite
  arithmetic in the verifier.
- **Assumptions.** The existing repository read model and 5% channel only
  (`noisy5Law`, `readLaw`, `DNAGenome`, `DNARead`); no new modelling
  assumption, no new axiom.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRandom.lean`, the `--wfail` builds of
  the module and of `AssemblyP1`, the `#print axioms` lines, and
  `verify_506_guard_random.py`.
- **Failed approaches.** Proving Lemma CV as stated: its source proof uses the
  hypergeometric variance of a uniform `L`-subset, which is not the variance
  of a contiguous window; the claimed `Var(C_a) <= L/4` step fails at
  `L = 18`, `h = 27`.
- **Recommended next packet.** Repair the variance input before attempting
  Lemma Q0/CONC: either prove the exact window-count variance identity and
  determine whether any structural hypothesis of `C_506` bounds it, or
  replace the `(UM)`/`(Q)` concentration route by an argument that does not
  need `Var(X_a) = O(L)`. Separately, the `R1mult` graph core of Theorem A12
  is independent of this obstruction.
- **Branch and commit.** Branch `research/506-s50-leanguard2-20261213`, based on
  `origin/optimal-noisy` at `c41b4d46`; signed commits recorded on the branch.
