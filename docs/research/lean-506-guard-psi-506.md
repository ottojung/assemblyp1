# The remaining conjuncts of `Psi_U'` in Lean: candidate guard, exact constants, and the `(UM)`/`(BND)` mean identities (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **research note plus kernel-checked Lean module, positive partial result.**
Session 50, 2026-12-13, branch `research/506-s50-leanpsiu-20261213`, based on
`origin/optimal-noisy` at `e20fe384`. Author's note; not independently
audited. Exactly `epsilon = 1/20`; no other noise rate is considered. No
milestone completion is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2/3: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This note changes no goal and proves no general lower bound.

Source and predecessors: the strong guard
[full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md)
(`Psi_U`, independently audited PASS with repairs R-1--R-6), the repair
[full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md)
(`Psi_U'`, Lemma CV_cond, Lemma VE; independently audited PASS with repairs
R-1--R-8), the Lean mapping [lean-506-guard-random.md](lean-506-guard-random.md)
and its two reviews
[lean-506-guard-random-accept-review.md](lean-506-guard-random-accept-review.md)
and [lean-506-guard-random-lag-review.md](lean-506-guard-random-lag-review.md).
The existing module is `AssemblyP1/Noisy5BLGuardRandomRepair.lean`; the new
module is `AssemblyP1/Noisy5BLGuardPsi.lean` (namespace
`AssemblyP1.Noisy5BLGuardPsi`, imported from `AssemblyP1.lean`).

Companion finite verifier:
[verify_506_guard_psi.py](verify_506_guard_psi.py) (standard library and
`fractions.Fraction` only; exact arithmetic; no randomness, no floating point
in any decision).

## 0. Result

The assembled guard now has a **candidate argument**, and every remaining
conjunct is a Lean definition at the source note's constants, reusing the
existing repository definitions where they exist (`readCount`, `genomeFreq`,
`readFreq`, `Xbar`, `Ustat`, `Theta`, `Wblock`, `lam5`, `M5R`, `lagRead`,
`lagGenome`, `Delta`, `Dmax`, `PopulationReduction.IsPrimitive`) and adding
only the two per-letter variance statistics (`Vhat`, the unbiased one of
`U'`; `Varhat`, guard2's divisor-`n` one used by `(V)`):

| `Psi_U'` conjunct | Lean definition | Exact constant |
|---|---|---|
| gate (step 0) | `gate L u n` | reject if `n < 10^7 L (u + ceil(log2 L) + 3)` |
| primitivity (step 1) | `primitiveOk g` | `PopulationReduction.IsPrimitive g` |
| `(V)` at exponent `v` | `Vconj v g r` | `Varhat_a = (1/n) sum_i (X_{i,a}-Xbar_a)^2` (guard2's statistic), `V_a(g) = 19 c_a(g)/400 + 59(L-c_a(g))/3600`, `tau(n,v) = 6L sqrt(0.05 L v/n)`; the guard uses `v = u+2` |
| `(S)` (`L <= 17`) | abstract `Sconj : (Fin n → DNARead L) → Prop` | the imported `Psi_{L-1}` at `u+34`; kept explicit |
| `(UM)` | `UMconj u g r` | `tau_UM^2 = 256(u+3)/(nL)` |
| `(BND)` | `BNDconj u hL g r` | `xi_{s,a,b} = M(a,Y_0) M(b,Y_{L-s})`, `tau_B^2 = 64(u+4+ceil(log2(16L)))/n` |
| `(Q)` | `Qconj u r` | `G_Q = 6u+25`, `tau_Q^2 = 49L^2(u+2)/n`, median threshold form |
| `(U')` | `Udecide r` (existing) | `U' <= Theta`, `Theta = 29L/300 + 49L/450` |

The assembled decision is `PsiUc u hL Sconj g r = PsiU (OtherFull ...) r`,
with `OtherFull` the gate, primitivity and `otherConj` conjunction.  What is
**kernel-checked** in the new module:

* `PsiUc_eq_true` (exact decomposition), `PsiUc_reject_of_gate` and
  `PsiUc_reject_of_not_primitive` (deterministic rejection);
* `PsiUc_sound`: when `W_block(S) > L/4` and
  `n >= 2^200 L^3 u/52500`, the assembled guard accepts with probability at
  most `2^{-(u+2)}`, for every candidate;
* `PsiUc_accept`: the completeness union bound
  `1 - (A + 2^{-u}) <= Pr[PsiUc accepts]` at `h = L` under
  `1 - A <= Pr[OtherFull]` and `n >= 2^29 L(u + ln L)`;
* `PsiUc_accept_strong` and `PsiU_accept_strong`: the same with the stronger
  `2^{-(u+2)}` accept tail; `Udecide_accept_strong` is the `2^{-(u+2)}`
  decision form of Lemma VE item 4 (via the existing `U_tail`);
* `eventProb_OtherFull_eq` and `PsiUc_accept_of_other`: the gate and
  primitivity are deterministic, so completeness can be fed from
  `otherConj` alone once they hold;
* reject forms `not_Vconj_iff`, `not_UMconj_iff`, `not_BNDconj_iff`,
  `not_Qconj_iff`, and the per-component contradictions `BND_contra`,
  `UM_contra`;
* the population mean identities `avg_Xbar_div`
  (`E[Xbar_a/L] = lambda p_a(S) + 1/60`, the `(UM)` centre),
  `avg_Vhat` (`E[Vhat_a] = Var(X_a)`), and `expect_xi`
  (`E[xi_{s,a,b}] = R_S(L-(s+1);a,b)`, the `(BND)` mean);
* `Ustat_eq_sum_Vhat`, `sum_Va` (`sum_a V_a(g) = 29L/300`) and
  `sum_Va_eq_Theta`, plus `h != L` as the strict-case reduction
  `len_gt_of_ne`.

**Not formalized:** the concentration of `(V)`, `(UM)`, `(BND)` and `(Q)` at
the note's exponents (these are the imported audited inputs (I-VTEST), (I-UM),
(I-BND), (I-LET1)/(I-LET2)); the `(S)` test; Theorem SG-2L as a whole;
Theorem SG; Proposition SP; the `O(nL)` runtime proof; and the cyclic symmetry
`R_S(h-L+s;b,a) = R_S(L-s;a,b)` (the last is finite-checked in verifier [E]).
**Update 2026-12-14:** [lean-506-guard-conc-506.md](lean-506-guard-conc-506.md)
and `AssemblyP1/Noisy5BLGuardConc.lean` now kernel-check the accept-side
concentration of `(V)` (the completeness half of `(I-VTEST)`), of `(UM)` and of
`(BND)` (the latter under the cyclic lag identity), and discharge the
accept-side assembly for `L >= 18` except the `(Q)` accept bound (`(S)` is
vacuous for `L >= 18`);
`(V)` soundness is not formalized because it is not established under the
contiguous-window model.  `Qconj` is the threshold form of the median test,
equivalent to the note's
`Qmed` for odd `G_Q` (checked in verifier [D]); the group partition is the
consecutive balanced one `[j n/G, (j+1) n/G)` (checked in verifier [C]).
The `h >= 2L` regime and the long-guard note are untouched.

## 1. Definitions

All definitions are in `AssemblyP1.Noisy5BLGuardPsi`.  The read model is the
repository's: `noisy5Law S L` is the uniform-start contiguous circular window
law through the product 5% channel, and `DNA = Fin 4`.  The reused names are
`readCount`, `genomeCount`, `genomeFreq`, `readFreq`, `lam5`, `Wblock`,
`Xbar`, `Ustat`, `Theta`, `Udecide`, `PsiU`, `M5R`, `lagGenome`, `lagRead`,
`Delta`, `Dmax`, `PopulationReduction.IsPrimitive`.

The gate and primitivity:

```
gate L u n       = decide (10^7 * L * (u + ceilLog2 L + 3) <= n)
primitiveOk g    = decide (IsPrimitive g)
```

The variance conjuncts (the `(V)` test uses guard2's divisor-`n` statistic;
`Vhat` is the unbiased per-letter variance whose sum is `U'`, so it is kept
separately):

```
Varhat r a       = (1/n) * sum_i (X_{i,a} - Xbar_a)^2          -- (V) statistic
Vhat r a         = (1/(n-1)) * sum_i (X_{i,a} - Xbar_a)^2      -- U' decomposition
Va g a           = 19*c_a(g)/400 + 59*(L-c_a(g))/3600
Vconj v g r      = forall a, Varhat r a <= Va g a + tauV L n v
```

The letter-mean conjunct:

```
UMconj u g r     = forall a, |Xbar_a/L - (lambda p_a(g) + 1/60)| <= tauUM L n u
```

The boundary conjunct (with `s : Fin (L-1)` representing the lag `s+1`):

```
xi hL Y s a b    = M5R a (Y 0) * M5R b (Y (L-(s+1)))
xibar hL r s a b = (1/n) * sum_i xi hL (r i) s a b
BNDconj u hL g r = forall s a b, |xibar - lagRead g (s+1) b a| <= tauB L n u
```

The median-of-means conjunct:

```
GQ u             = 6u+25
qGroup n G j     = { i : Fin n | j*n/G <= i < (j+1)*n/G }
Qhat u r j       = group sample variance sum over the letters of group j
Qconj u r        = GQ/2+1 <= #{ j | Qhat_j <= 29L/300 + tauQ }
```

## 2. What the kernel checks

`PsiUc` is `PsiU (OtherFull ...)`, so the assembly reuses the existing
`PsiU_sound` and `PsiU_accept` rather than restating them.  `PsiUc_sound` is
`PsiU_sound` at `OtherFull`; `PsiUc_accept` is `PsiU_accept` at `OtherFull`.
`PsiU_accept_strong` repeats the union-bound proof of `PsiU_accept` with
`Udecide_accept_strong` (the `2^{-(u+2)}` complement of `U_tail`) in place of
the weaker `2^{-u}` decision; `PsiUc_accept_strong` instantiates it.

The mean identities are short uses of existing kernel facts:
`avg_Xbar_div` from `expect_readCount_eq_mLetter` and `avg_coord`;
`avg_Vhat` from `avg_sampleVar` (this is the unbiased `Vhat` of the `U'`
decomposition, not the `(V)` statistic `Varhat`); `expect_xi` from
`expect_Zstat` with `r = 2`, offsets `(0, L-(s+1))` and letters `(a,b)`,
averaged over the uniform windows by `noisy5Law_eq_window`.

The deterministic consequences are the real-arithmetic steps used by the
source proof: acceptance of `(UM)` plus the mean event gives
`gamma_a <= 2 tau_UM` (`UM_gap_le`); acceptance of `(BND)` plus the mean
event gives `|Delta_{s,a,b}| <= 2 tau_B` (`BND_gap_le`).  `BND_contra` and
`UM_contra` combine these with a separated gap.

## 3. Build and axiom evidence

Environment: billy-dev, Lean `v4.34.0`, `LEAN_NUM_THREADS=2`, one build at a
time.  The worktree `.lake` was populated by copying the package tree and
compiled artifacts from an already-built checkout (`cp -a`; the originals
were not modified), so Mathlib was not built from source.

```
$ lake build --wfail AssemblyP1.Noisy5BLGuardPsi
Build completed successfully (9157 jobs).

$ lake build --wfail AssemblyP1
Build completed successfully (10041 jobs).
```

Every new endpoint is printed with `#print axioms` in `AssemblyP1.lean`
lines 1705-1775 (71 lines).  Each reports either no axioms or only
`[propext, Classical.choice, Quot.sound]`; none reports `sorryAx`,
`Lean.ofReduceBool` or `Lean.trustCompiler`.  No `sorry`, `admit`, `axiom`,
`native_decide`, `implemented_by`, `extern`, `unsafe` or `opaque` occurs in
the module.

## 4. Finite verifier

`python3 docs/research/verify_506_guard_psi.py` (about 5 s) checks, with
exact `Fraction` arithmetic:

- **[A]** `Theta = 29L/300 + 2t`, `171/3600 + 49/225 = 955/3600 <= 27/100`,
  the import constants (`2^29 >= 14*10^6`, `2^28*25 <= 2^200`,
  `2^44*5^17 <= 2^200`, `25*2^200 <= 2^205`, `5*2^205 <= 2^208`),
  `ceilLog2`, and `sum_a V_a(g) = 29L/300`;
- **[B]** `Ustat = sum_a Vhat` and `Varhat = (n-1)/n Vhat` on small read tuples;
- **[C]** `G_Q` odd, `G_Q/2+1 = (G_Q+1)/2`, and the consecutive groups are a
  partition with sizes differing by at most 1 and min size `>= n/(2G)` for
  `n >= G`;
- **[D]** for odd `G`, `median <= t` iff at least `(G+1)/2` groups are
  `<= t`;
- **[E]** the `(UM)` mean identity, the `(BND)` mean identity
  `E[xi] = R_S(L-s;a,b)` and the cyclic symmetry
  `R_S(L-s;a,b) = R_S(h-L+s;b,a)`, by exact enumeration of the read law for
  `L = 2,3`, `h = L..2L-1` and all binary genomes;
- **[F]** `2^{-(u+2)} <= 2^{-u}` and the `13/16`, `9/16` allocations.

Recorded output:

```
[ok] [A] exact guard constants (Theta, CV_cond, imports, ceilLog2, sum_Va)
[ok] [B] Ustat = sum_a Vhat and Varhat = (n-1)/n Vhat on the checked tuples
[ok] [C] GQ odd and the consecutive groups are a balanced partition
[ok] [D] for odd G, median <= t iff at least (G+1)/2 groups are <= t
[ok] [E] E[Xbar_a/L] = lambda p_a + 1/60, E[xi] = R_S(L-s;a,b) = R_S(h-L+s;b,a)
[ok] [F] 2^-(u+2) <= 2^-u and the 13/16, 9/16 allocations
OK: all guard-Psi checks passed
```

These are finite instances and exact arithmetic; the general statements are
the Lean theorems.

## 5. Limitations and failed approaches

- The concentration proofs of `(V)`, `(UM)`, `(BND)`, `(Q)` are the imported
  audited arguments of the strong note; they are not formalized.  The
  assembled guard's soundness/completeness above is therefore conditional on
  those components exactly as `PsiU_accept` is conditional on `OtherFull`.
- `(V)` uses guard2's divisor-`n` statistic `Varhat`; `Vhat` (divisor `n-1`)
  is only the `U'` decomposition and the subject of `avg_Vhat`.  The two
  differ by the factor `n/(n-1)`.  (Independent review repair R-1: the first
  version used `Vhat` in `Vconj`, which was not the source's `(V)` test.)
- `Qconj` is the median *threshold* form, which is equivalent to the note's
  median for odd `G_Q`; a `Qmed` selection function is not defined.  The
  equivalence was checked finitely, not proved in Lean.
- The group-size arithmetic (sizes differ by at most 1, min size) is checked
  in the verifier, not proved in Lean.
- The cyclic symmetry turning `R_S(L-(s+1);a,b)` into the note's
  `R_S(g0+s;b,a)` is not in Lean; `expect_xi` proves the direct lag form and
  the verifier checks the symmetry.
- `h != L` is only the reduction `len_gt_of_ne`; the guard is length-blind
  and does not decide `h`.
- No independent audit of this module or note.

## Ledger

- **Question.** For #506 milestone 3 at exactly `epsilon = 1/20`, give the
  random-half guard `Psi_U'` a candidate argument and formalize the remaining
  conjuncts (gate, primitivity, `(V)`, `(S)`, `(UM)`, `(BND)`, `(Q)`) as
  definitions with accept/reject lemmas at the source note's exact constants,
  replacing the abstract `Other` by the real conjunction where done and
  keeping the rest explicit; optionally strengthen the `U'` accept side to
  `2^{-(u+2)}`.
- **Result.** Done in `AssemblyP1/Noisy5BLGuardPsi.lean`: all seven conjuncts
  are defined (with `(S)` explicitly abstract), `PsiUc` takes the candidate,
  `PsiUc_sound` / `PsiUc_accept` / `PsiUc_accept_strong` assemble the existing
  `PsiU` theory, `Udecide_accept_strong` proves the `2^{-(u+2)}` accept side,
  and the `(UM)`/`(BND)` population mean identities plus
  `E[Vhat_a] = Var(X_a)` and `sum_a V_a = 29L/300` are kernel-checked.
  The concentration of the statistical conjuncts, Theorem SG-2L, Theorem SG
  and Proposition SP remain unformalized.
- **Epistemic class.** Kernel-checked Lean (positive partial result) plus
  exact finite arithmetic; author's note, not an independent audit.  The
  source note's audited imports are cited, not re-proved.
- **Assumptions.** The repository read model and 5% channel
  (`noisy5Law`, `readChannel`, `baseChannel (1/20)`, `lam5 = 14/15`,
  contiguous circular uniform-start `window`), `L >= 2`, `u >= 3`; no new
  modelling assumption, no new axiom.
- **Evidence.** `AssemblyP1/Noisy5BLGuardPsi.lean`; the `--wfail` builds of
  the module (9157 jobs) and root (10041 jobs); `#print axioms` at
  `AssemblyP1.lean` 1705-1775; `verify_506_guard_psi.py`.
- **Failed approaches.** None of the attempted Lean statements failed.  The
  remaining obstruction is not a failed proof but the absence of the
  concentration arguments in Lean; the source proof of `(V)`, `(UM)`,
  `(BND)`, `(Q)` rests on the imported audited inputs of the strong note.
- **Recommended next packet.** Formalize the concentration of `(BND)` (it has
  the mean identity `expect_xi` now) and `(UM)` (`avg_Xbar_div` now) from the
  finite Bernstein machinery, then `(Q)` from `(I-LET1)`/`(I-LET2)`, and only
  then Theorem SG-2L; keep `h >= 2L` and Proposition SP separate.
- **Branch and commit.** Branch `research/506-s50-leanpsiu-20261213`, based on
  `origin/optimal-noisy` at `e20fe384`; signed commits recorded on the
  branch.
