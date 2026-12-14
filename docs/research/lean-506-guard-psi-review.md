# Independent review of the `Psi_U'` candidate guard in Lean (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **independent review, not the author's note.** Reviewed: the new Lean
module `AssemblyP1/Noisy5BLGuardPsi.lean` and the accompanying note
[lean-506-guard-psi-506.md](lean-506-guard-psi-506.md), the mapping-table
update in [lean-506-guard-random.md](lean-506-guard-random.md) and the
verifier [verify_506_guard_psi.py](verify_506_guard_psi.py) on
`origin/research/506-s50-leanpsiu-20261213` at `281c2cda`, whose base is
`origin/optimal-noisy` at `e20fe384`. The review worktree is
`research/506-s50-leanpsiuchk-20261213`, created from `281c2cda` with
`origin/optimal-noisy` (now `17617c73`) merged in first. Exactly
`epsilon = 1/20`; no other noise rate is considered. No milestone completion
is claimed.

I wrote none of the reviewed work. This review re-derives the Lean statements
against the source note's definitions and re-runs the builds and axiom prints;
it is not an audit of the probabilistic arguments that the source note
imports.

## 0. Verdicts

| Item | Verdict |
|---|---|
| `lake build --wfail AssemblyP1.Noisy5BLGuardPsi` | **PASS** (9157 jobs) |
| `lake build --wfail AssemblyP1` | **PASS** (10041 jobs) |
| `#print axioms` on every new endpoint | **PASS** (70/70; after R-1, 71/71; only subsets of `[propext, Classical.choice, Quot.sound]`) |
| forbidden constructs (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque`, `extern`) | **PASS** (none in the module) |
| each definition matches the source note's `Psi_U'` | **PASS with repair R-1** (the `(V)` statistic; repaired below) |
| each theorem matches the note's claimed statement | **PASS** |
| accept theorems carry `(V)`, `(UM)`, `(BND)`, `(Q)`, `(S)` as explicit hypotheses | **PASS** (`hOther` on `OtherFull`/`otherConj`; not assumed, not vacuous in the intended regime) |
| `PsiUc_sound` versus the `U'` reject side | **PASS** (same `2^{-(u+2)}` bound, same `W_block > L/4` and `n` hypotheses) |
| read model and 5% channel | **PASS** (`noisy5Law`, `readChannel`, `baseChannel (1/20)`, `lam5 = 14/15`) |
| docs honest about what is and is not formalized | **PASS with repair R-1** (the `(V)` statistic was not disclosed; repaired) |
| existing proof links / `check-research-docs.py` | **PASS** |

## 1. Build and axiom evidence

Environment: billy-dev, Lean `v4.34.0`, `LEAN_NUM_THREADS=2`, one build at a
time. The worktree `.lake` was populated by copying the package tree and
compiled artifacts from an already-built checkout (`cp -a`; the originals were
not modified), so Mathlib was not built from source.

```
$ lake build --wfail AssemblyP1.Noisy5BLGuardPsi
Build completed successfully (9157 jobs).

$ lake build --wfail AssemblyP1
Build completed successfully (10041 jobs).
```

The module declares exactly 70 constants (definitions, instances and
theorems); `AssemblyP1.lean` lines 1705-1774 print `#print axioms` for
exactly those 70, with no omission and no duplicate. Every report is either
`does not depend on any axioms` or a subset of
`[propext, Classical.choice, Quot.sound]`; none reports `sorryAx`,
`Lean.ofReduceBool` or `Lean.trustCompiler`. After repair R-1 the block is
1705-1775 (71 lines, one new `Varhat`) and the same statement holds.

`grep -nE '\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|opaque|extern)\b'`
on the module matches only the prose sentence "No `sorry`, `admit` or `axiom`
is used" in the header comment.

## 2. Definition-by-definition comparison with the source note

The source is [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md)
Section 4 (`Psi_U'` = `Psi_U` of
[full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md)
Section 3 plus `U' > Theta`), with `(V)` from
[full-read-bl-guard2-506.md](full-read-bl-guard2-506.md) Section 3.1 and the
explicit conjunct list also in [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md)
Section 3.

| `Psi_U'` conjunct | Source | Lean | Verdict |
|---|---|---|---|
| gate | reject if `n < 10^7 L(u+ceil(log2 L)+3)` | `gate L u n = decide (10^7 * L * (u + ceilLog2 L + 3) <= n)` | exact |
| primitivity | `g` primitive | `primitiveOk g = decide (PopulationReduction.IsPrimitive g)` (`IsPrimitive` = not a nontrivial whole-word repetition) | exact |
| `(V)` at `u+2` | `Var_hat_a <= V_a(g) + tau(n,u+2)`, `Var_hat_a = (1/n) sum_i (X_{i,a}-Xbar_a)^2` | after R-1: `Vconj (u+2) g r = forall a, Varhat r a <= Va g a + tauV L n (u+2)`, `Varhat = (1/n) sum_i ...` | exact after R-1 |
| `V_a(g)` | `19 c_a/400 + 59(L-c_a)/3600` | `19 * readCount g a / 400 + 59 * (L - readCount g a) / 3600` | exact |
| `tau(n,v)` | `6L sqrt(0.05 L v/n)` | `6 * L * sqrt (0.05 * L * v / n)` | exact |
| `(S)` for `L <= 17` | guard3's `Psi_{L-1}` at `u+34`, including its gate | abstract `Sconj : (Fin n -> DNARead L) -> Prop` | explicitly abstract, not assumed |
| `(UM)` for `L >= 18` | `forall a, |Xbar_a/L - (lambda p_a(g)+1/60)| <= tau_UM`, `tau_UM^2 = 256(u+3)/(nL)` | `UMconj` with `tauUM = sqrt (256*(u+3)/(n*L))` | exact |
| `(BND)` for `L >= 18` | `forall s=1..L-1, a,b, |xibar_{s,a,b} - R_g(s;b,a)| <= tau_B`, `xi = M(a,Y_0) M(b,Y_{L-s})`, `tau_B^2 = 64(u+4+ceil(log2(16L)))/n` | `BNDconj` over `s : Fin (L-1)`, `xi`, `xibar`, `tauB`, candidate `lagRead g (s+1) b a` | exact |
| `(Q)` for `L >= 18` | `G_Q = 6u+25` balanced consecutive groups, `Qhat_j` group-centred second moment with divisor `|group|`, reject if median `> 29L/300 + tau_Q`, `tau_Q^2 = 49L^2(u+2)/n` | `GQ`, `qStart/qStop/qGroup`, `groupXbar`, `groupQhat`, `Qhat`, `tauQ`; `Qconj` is the threshold form `GQ/2+1 <= #{j : Qhat_j <= 29L/300 + tauQ}` | exact (`Qconj` is the accept form; for odd `G_Q` equivalent to `Qmed <= t`) |
| `(U')` | accept iff `U' <= Theta`, `Theta = 29L/300 + 49L/450` | `Udecide = decide (Ustat <= Theta)` | exact |
| assembly | gate, primitivity, then the conjuncts | `OtherFull = gate && primitiveOk && otherConj`, `PsiUc = PsiU (OtherFull ...)` | exact |

### R-1 (repaired): the `(V)` statistic

The first version defined only

```
Vhat r a = (1/(n-1)) * sum_i (X_{i,a} - Xbar_a)^2
```

and used it in `Vconj`. That is the **unbiased** per-letter variance, i.e. the
decomposition of `U'`, not guard2's `(V)` statistic
`Var_hat_a = (1/n) sum_i (X_{i,a} - Xbar_a)^2` (guard2 Section 3.1; restated
in the long note Section 3 next to `(U')`, where the two divisors are
explicitly different). For `n >= 2`, `Vhat = n/(n-1) Varhat > Varhat`, so the
Lean `(V)` was strictly stronger than the source's: soundness transfers, but
the audited `(I-VTEST)` completeness does not, and `avg_Vhat` was a mean
identity for a different statistic than the one the guard tests.

Repair applied on this branch: added

```
Varhat r a = (1/n) * sum_i (X_{i,a} - Xbar_a)^2
```

with `Vconj` and `not_Vconj_iff` using `Varhat`; `Vhat` is kept for the `U'`
decomposition (`Ustat_eq_sum_Vhat`) and its mean identity (`avg_Vhat`). The
docs are updated, the `#print axioms` block gains `Varhat`, and verifier [B]
now checks `Varhat = (n-1)/n Vhat` as well as `Ustat = sum_a Vhat`. The module
and root rebuild after the repair with the same job counts.

## 3. Theorem-by-theorem comparison

| Lean theorem | Source statement | Verdict |
|---|---|---|
| `PsiUc_eq_true` | exact decomposition of the assembled decision | proved |
| `PsiUc_reject_of_gate`, `PsiUc_reject_of_not_primitive` | Steps 0 and 1 reject deterministically | proved |
| `PsiUc_sound` | Lemma VE item 3: `D(S) > L/4` and `n >= 2^200 L^3 u/52500` give `Pr[U' <= Theta] <= 2^{-(u+2)}` | same bound; `PsiU_sound` at `OtherFull` |
| `PsiUc_accept` | completeness union bound: `1-A <= Pr[Other]` gives `1-(A+2^-u) <= Pr[accept]` | same as `PsiU_accept` |
| `PsiUc_accept_strong` | the same with the `2^{-(u+2)}` `U'` tail | proved |
| `PsiUc_accept_of_other` | gate and primitivity deterministic, so `otherConj` alone feeds completeness | proved |
| `Udecide_accept_strong` | Lemma VE item 4 decision form at `2^{-(u+2)}` | proved from the existing `U_tail` |
| `PsiU_accept_strong` | generic accept union bound with `U_tail` in place of `U_accept_correct` | proved |
| `BND_gap_le`, `UM_gap_le`, `abs_sub_le_two` | the deterministic mean-to-gap steps of the source proof | proved |
| `BND_contra`, `UM_contra` | the `(BND)`/`(UM)` contradiction against a separated gap | proved |
| `len_gt_of_ne` | the strict case `h != L` under `L <= h` | proved |
| `not_*_iff` | reject forms of the four conjuncts | proved |
| `avg_Xbar_div` | `E[Xbar_a/L] = lambda p_a(S) + 1/60` (the `(UM)` centre) | proved |
| `avg_Vhat` | `E[Vhat_a] = Var(X_a)` for the unbiased `U'` decomposition | proved (not the `(V)` statistic) |
| `expect_xi` | `E[xi_{s,a,b}] = R_S(L-(s+1);a,b)` | proved |
| `sum_Va`, `sum_Va_eq_Theta` | `sum_a V_a(g) = 29L/300 = Theta - 49L/450` | proved |
| `Ustat_eq_sum_Vhat`, `Vhat_nonneg`, `tau*_sq`, `GQ_odd`, `GQ_pos`, `GQ_half_succ` | supporting identities | proved |

The accept theorems do **not** silently assume the concentration of the
statistical conjuncts: `PsiUc_accept`, `PsiUc_accept_strong` and
`PsiUc_accept_of_other` take `hOther : 1 - A <= Pr[OtherFull]` (or
`Pr[otherConj]` plus the deterministic gate/primitivity) as an explicit
hypothesis, and `(S)` is the explicit parameter `Sconj`. In the intended
regime `h = L`, `g` a rotation of `S`, `n` above the gate, each conjunct is
satisfiable with high probability by the source note's audited inputs, so the
hypothesis is not vacuous; establishing it is exactly what is not formalized.

`PsiUc_sound` is not stronger than the `U'` reject side: it is
`PsiU_sound` at `OtherFull`, concludes the same `2^{-(u+2)}`, and uses the
same `W_block > L/4` and `n >= 2^200 L^3 u/52500` hypotheses as `U_sound`.

## 4. Smaller observations (no repair)

- `Sconj` does not take `g`. For a fixed candidate the intended `(S)` test can
  be captured as `Sconj := fun r => Psi_{L-1}(g, r)` (including its own gate),
  so the theorems are usable, but the Lean type does not enforce the
  `u+34` exponent or the gate; that is the caller's instantiation. The note
  says this explicitly.
- `Qconj` as a standalone predicate is trivially true when `n < GQ`: some
  groups are empty and Lean's `1/0 = 0` makes their `Qhat` zero. The assembled
  guard always conjoins the gate, which implies `n >= 10^7 L >= GQ`, so
  `PsiUc` is unaffected; `Qconj` should not be read as a test below the gate.
- The finite verifier is labelled finite evidence in the note. [E] enumerates
  the read law for `L = 2,3`, `h = L..2L-1` on binary genomes (not all
  lengths or all genomes), and [F] checks only trivial allocation
  inequalities; neither substitutes for the general statements.
- `ceilLog2 L = Nat.clog 2 L` is `ceil(log2 L)` for `L >= 1`; the guard
  contexts have `L >= 2`.

## 5. What is still not formalized

Unchanged by this review: the concentration of `(V)`, `(UM)`, `(BND)`, `(Q)`,
the `(S)` test, Theorem SG-2L, Theorem SG, Proposition SP, the `O(nL)`
runtime proof, and the cyclic symmetry `R_S(h-L+s;b,a) = R_S(L-s;a,b)` in
Lean (it is finite-checked in the verifier). No claim of those is made by the
module or the note.

## 6. Checks run

- `lake build --wfail AssemblyP1.Noisy5BLGuardPsi` and
  `lake build --wfail AssemblyP1` (after R-1);
- `#print axioms` for every module constant, parsed from the root build;
- the forbidden-construct grep;
- `python3 docs/research/verify_506_guard_psi.py` (all blocks [A]-[F] pass);
- `python3 scripts/check-research-docs.py` (passes);
- `python3 scripts/check-headlines.py` (98 ledger results, 133 headlines,
  52 MainResults signatures, all pass);
- `git merge-tree --write-tree origin/optimal-noisy HEAD` (clean).

## Ledger

- **Question.** Independently review the new Lean work for #506 milestone 3
  (exactly `epsilon = 1/20`) on `origin/research/506-s50-leanpsiu-20261213`
  before it is merged into `optimal-noisy`: build the module and root, check
  axioms and forbidden constructs, compare every definition and theorem with
  the source note's `Psi_U'`, check that the accept theorems carry the
  statistical inputs explicitly, check the read model/5% channel, docs
  honesty and proof links, and repair small defects.
- **Result.** The module and root build with `--wfail`; all 70 endpoints use
  only standard axioms; no forbidden construct occurs. Every definition and
  theorem matches the source note except the `(V)` statistic: `Vconj` used
  the unbiased `1/(n-1)` variance instead of guard2's `1/n` `Var_hat`. Repair
  R-1 adds `Varhat`, uses it in `Vconj`, updates the docs and the verifier,
  and rebuilds cleanly. The concentration of the statistical conjuncts and
  the `(S)` test remain explicit hypotheses, not formalized.
- **Epistemic class.** Independent code/proof review of a kernel-checked Lean
  module, with exact finite arithmetic from the verifier; the source note's
  probabilistic imports are cited, not audited here. Not an independent audit
  of the source argument.
- **Assumptions.** The repository read model (`noisy5Law`, `readChannel`,
  `baseChannel (1/20)`, `lam5 = 14/15`, contiguous circular uniform-start
  windows), `L >= 2`, `u >= 3`; the #506 scope lock; exactly
  `epsilon = 1/20`.
- **Evidence.** Both `--wfail` builds (9157 and 10041 jobs); the 70
  `#print axioms` lines (after R-1, 71) at `AssemblyP1.lean` 1705-1774
  (1775); the verifier output; `check-research-docs.py`; the diff of R-1 in
  commit `9e3c83f1` on this branch.
- **Failed approaches.** None of the reviewed proofs failed; the only defect
  found was definitional (R-1), not a failed theorem.
- **Recommended next packet.** Formalize the concentration of `(V)` for the
  repaired `Varhat` (the audited `(I-VTEST)` statement), then `(UM)`/`(BND)`
  from the now kernel-checked mean identities, then `(Q)`; keep `(S)`,
  Theorem SG-2L and Proposition SP separate.
- **Branch and commit.** `research/506-s50-leanpsiuchk-20261213`, created from
  `281c2cda` with `origin/optimal-noisy` at `17617c73` merged in; the review
  and repair commits are recorded on the branch.
