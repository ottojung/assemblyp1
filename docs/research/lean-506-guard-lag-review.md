# Independent review of the guard-lag module and the `(Q)` reduction (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **independent review note, PASS with repairs R-1 and R-2 (both applied
in this branch), no FAIL.** Session 50, 2026-12-15, branch
`research/506-s50-leanqchk-20261215`, based on
`origin/research/506-s50-leanq-20261214` at `3014e44` (`origin/optimal-noisy`
at `f5135136` is an ancestor). The reviewer wrote none of the reviewed Lean,
documentation or verifier. Exactly `epsilon = 1/20`; no other noise rate is
considered. No milestone completion is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2/3: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output). This review changes no goal and
proves no general lower bound.

## Reviewed material

The two commits that are new on `origin/research/506-s50-leanq-20261214`:

- `b9896b8` -- `AssemblyP1/Noisy5BLGuardLag.lean` (new, 237 lines);
- `3014e44` -- `AssemblyP1.lean` (import at line 26, 13 `#print axioms` at
  lines 1815-1827), [lean-506-guard-q-506.md](lean-506-guard-q-506.md) (new
  note), the lag entry of [lean-506-guard-conc-506.md](lean-506-guard-conc-506.md),
  and [verify_506_guard_q_reduction.py](verify_506_guard_q_reduction.py).

The predecessor module is `AssemblyP1/Noisy5BLGuardConc.lean`
(`BNDconj_tail`, `otherConj_accept_large`, `PsiUc_accept_large`), with
`PsiUc` from `AssemblyP1/Noisy5BLGuardPsi.lean`. The source statements are in
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (audited),
[full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) and
[full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md).
Predecessor reviews read:
[lean-506-guard-conc-review.md](lean-506-guard-conc-review.md) and
[lean-506-guard-psi-506.md](lean-506-guard-psi-506.md).

Environment: billy-dev, Lean `v4.34.0` (`leanprover/lean4:v4.34.0`),
`LEAN_NUM_THREADS=2`, one build at a time. The worktree `.lake` was populated
by copying the package tree and compiled artifacts from an already-built
checkout (`cp -a`; the originals were not modified), so Mathlib was not built
from source.

## Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `lake build --wfail AssemblyP1.Noisy5BLGuardLag` | **PASS** (9159 jobs, exit 0) |
| 2 | `lake build --wfail AssemblyP1` (root) | **PASS** (10043 jobs, exit 0) |
| 3 | `#print axioms` on all 13 new endpoints | **PASS** (standard axioms only; one with none, three with `propext` only) |
| 4 | No `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe`/`opaque`/`extern` | **PASS** |
| 5 | Each Lean statement matches what the note says (`lagGenome`, `lagRead`, `noisy5Law`, `h = L`) | **PASS** |
| 6 | The rotation hypothesis is the right one for how `PsiUc` is used downstream | **PASS** (it is the source's completeness hypothesis; see Section 6 for what it does and does not give) |
| 7 | The `AACC`/`ACAC` counterexample | **PASS** (verified by hand and independently; the note's count "12 of 24" is wrong: repair R-1) |
| 8 | The `(Q)` reduction arithmetic exactly | **PASS** for the chain from `Var(Z*) <= L^2/2`; the note's explicit `Var` bound is **FALSE** (repair R-2) |
| 9 | `Var(Z*) <= L^2/2` plausible | **Plausible, unproven**: exact for all 204 tested truths at `h = L`, maximum `0.0873 L^2` |
| 10 | The notes are honest | **PASS with repairs R-1, R-2** (comments in Section 9) |
| 11 | The author's verifier `verify_506_guard_q_reduction.py` | **PASS** (all checks; output as described) |
| 12 | `git merge-tree` into `origin/optimal-noisy` | **PASS** (clean) |
| 13 | `python3 scripts/check-research-docs.py` | **PASS** |
| 14 | Overall | **PASS with repairs** (no mathematical or kernel issue in the proved part; the `(Q)` sketch needed annotation) |

## 1-2. Builds

```
$ LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5BLGuardLag
✔ [9159/9159] Built AssemblyP1.Noisy5BLGuardLag (199s)
Build completed successfully (9159 jobs).        # exit 0

$ LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1
Build completed successfully (10043 jobs).      # exit 0
```

The module job count agrees with the note's recorded `9159`. `--wfail` was
used on both, so no warning was turned into a pass.

## 3. Axioms

All 13 declarations of the module are printed with `#print axioms` at
`AssemblyP1.lean:1815-1827` (the name set equals the module's declaration
set). Results, from the root build log and re-checked in a separate scratch
file:

- `cycIdx_proof_irrel`: `does not depend on any axioms`;
- `cycIdx_cycIdx_add_add`, `cycIdx_cycIdx_add_sub`, `cycIdx_add_h`:
  `[propext]`;
- `card_filter_shift`, `lagGenome_cyclic`, `lagRead_congr`, `lagRead_rotate`,
  `readCount_rotate`, `hlag_of_rotate`, `BNDconj_tail_rotate`,
  `otherConj_accept_large_rotate`, `PsiUc_accept_large_rotate`:
  `[propext, Classical.choice, Quot.sound]`.

No `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler` appears anywhere in
the root build log. This is what the note claims.

## 4. Forbidden constructs

`grep -nE "sorry|admit\b|axiom |native_decide|implemented_by|extern |unsafe |opaque |set_option"`
over `AssemblyP1/Noisy5BLGuardLag.lean` finds only line 24, the docstring
sentence "No `sorry`, `admit` or `axiom` is used". No such construct occurs in
the module.

## 5. Statement fidelity

**The read model.** `noisy5Law S L` (`Noisy5AdjacentLower.lean:52`) is
`noisyLaw (1/20) S L = transform (1/20) (readLaw S L)`; `readLaw` is
`circularReadPMF` (`ResearchPopulation.lean:22`); `Genome.window L t`
(`SourceFaithfulIs.lean:91`) is the contiguous circular window
`fun d => S.cycl (t + d)`; `readChannel` is the product of
`baseChannel (1/20)` with `19/20` on a match and `1/60` on a mismatch. The
kernel-checked `noisyLaw_eq_start_average` (`NoisyReadModel.lean:274`) is the
uniform average over window starts. This is the repository's symmetric 5%
substitution channel on contiguous circular uniform-start reads -- exactly the
scope-lock model, no other channel or rate.

**The lag statistics.** `lagGenome S t a b`
(`Noisy5BLGuardCore.lean:141`) is `#{i : S_i = a and S_{i+t} = b}/h` and
`lagRead hL g t a b` (`:147`) is `#{i : g_i = a and g_{i+t} = b}/L`, cyclic.
This is `R_S(t;a,b)` and `R_g(t;a,b)` as the note writes them.

**The theorems.**

- `lagGenome_cyclic` proves `R_S(t;b,a) = R_S(h-t;a,b)` for `t < h`, the
  cyclic symmetry. The hypothesis `t < S.len` is exactly what the reindexing
  needs; `hlag_of_rotate` supplies `t = s+1 <= L-1 < L = S.len`.
- `lagRead_rotate` proves `R_g(t;a,b) = R_S(t;a,b)` when
  `g i = S.sym (i+d)` for all `i` (any `d : Nat`, and `S.len = L`).
- `readCount_rotate` proves the letter-count hypothesis
  `readCount g a = genomeCount S a` for the same rotation.
- `hlag_of_rotate` proves exactly `BNDconj_tail`'s hypothesis
  `lagRead hL g (s+1) b a = lagGenome S (L-(s+1)) a b` for all
  `s : Fin (L-1)`, `a b : DNA`, at `h = L` (`hSL : S.len = L`,
  `hL2 : 2 <= L`).
- `BNDconj_tail_rotate`, `otherConj_accept_large_rotate`,
  `PsiUc_accept_large_rotate` call the parent theorems with `hlag` (and, for
  the latter two, `hg`) derived from the rotation hypothesis. Their
  conclusions and remaining hypotheses (`hQ`, `Sconj`, `hgate`, `hprim`) are
  the parents' -- nothing is weakened, no hypothesis is silently dropped, and
  no conclusion is assumed.

All `_rotate` theorems take `hSL : S.len = L`: they are `h = L` statements
only, as the note says (Section 1.3 "with `h = L`"). Nothing is claimed for
`h != L`.

## 6. The rotation hypothesis and how `PsiUc` is used downstream

**Is the accept theorem applied only when `g` is a rotation of the truth, or
for any `g` with the truth's letter counts?** In the source, the accept side
is completeness, and the long note's Theorem COMP states it for `|S| = L`
and `g` **a rotation of `S`** (Section 0 and Section 3 of
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md), and
`Psi_long` Theorem COMP); `g` is never required to range over all
equal-count candidates for acceptance. The reject side is soundness, which
ranges over all `g` and does not use `hlag`. In the Lean library today the
accept theorems have no downstream consumer: `PsiUc_accept_large`,
`otherConj_accept_large` and `BNDconj_tail` are used only inside
`Noisy5BLGuardConc.lean` and the new `Noisy5BLGuardLag.lean` (a repository
grep finds no other use).

**What the rotation form gives.** For every rotation `g` of `S` at `h = L`:
the letter counts, the lag identity, and hence the `(BND)` tail, the
`otherConj` accept bound and the `PsiUc` accept bound (the last two still
conditional on the `(Q)` accept bound `hQ`, the gate and primitivity). This
is exactly the completeness case the source needs.

**What it does not give.**

- It says nothing about a non-rotation `g` with the truth's letter counts.
  That is not an accident of the proof: `hlag` is false for such a pair
  (Section 7), so no version of this route can accept them. Whether the
  `(BND)`/`PsiUc` accept bound still holds for them is a separate question
  and is not answered here.
- It gives nothing for `h != L` (`hSL` is required), nothing about
  soundness/rejection, nothing that removes `hQ`, and nothing about the
  guard as a whole or about runtime.

## 7. The `AACC`/`ACAC` counterexample

`S = AACC`, `g = ACAC`, `L = 4`. Letter counts are equal (`2 A`, `2 C`
each). The rotations of `S` are `AACC`, `ACCA`, `CCAA`, `CAAC`; `ACAC` is not
one of them.

By hand, at `t = 1` with `(b,a) = (A,C)`:

- `R_g(1;b=A,a=C) = #{i : g_i = A, g_{i+1} = C}/4`: `i=0` (`A->C`) and
  `i=2` (`A->C`), so `1/2`;
- `R_S(3;a=C,b=A) = #{i : S_i = C, S_{i+3} = A}/4`: only `i=2`
  (`C -> S_1 = A`), so `1/4`.

Hence `hlag` fails at `s = 0`, `(b,a) = (A,C)`: `1/2 != 1/4`.

Independently (my verifier, Section 11): over the exact quantifier
`t in {1,2,3}`, `a,b in DNA` there are 48 coordinates and exactly 12 fail --
all of them with `a,b in {A,C}`; the 36 coordinates involving `G` or `T` are
`0 = 0`. Over `a,b in {A,C}` all 12 coordinates fail. The note's sentence
said "12 of the `24` lag coordinates"; 24 matches no reading (repair R-1
changed it to "all 12 ... (12 of the 48)").

## 8. The `(Q)` reduction arithmetic

**What is exact.** With `q_{i a}` the 5% per-position letter law and
`Z* = sum_a (X_a - muS_a)^2`:

- `||q_i||^2 = (19/20)^2 + 3(1/60)^2 = 271/300`, so each position contributes
  `1 - ||q_i||^2 = 29/300`. At `h = L` every window is a rotation of the whole
  genome, so `E[X_a]` is the same for every start and `sum_a Var(X_a) = 29L/300`;
  hence `E[Z*] = 29L/300` (exact by enumeration for all 204 tested truths as
  well).
- `Var(A_j) = Var(Z*)/m` for a group of `m` iid reads; consecutive groups have
  sizes differing by at most one, so `m >= n/(2 G_Q)` for `n >= G_Q`.
- `tau_Q^2 = 49 L^2 (u+2)/n`. Chebyshev:
  `Pr[A_j - E Z* > tau_Q] <= (L^2/2)/(n/(2G_Q)) / (49L^2(u+2)/n) = G_Q/(49(u+2))`.
- `G_Q/(49(u+2)) <= 1/4` iff `4(6u+25) <= 49(u+2)` iff `2 <= 25u`, true
  for `u >= 3`.
- Median step: `C(G_Q, G_Q/2+1) q^{G_Q/2+1} <= 2^{-(u+2)}` for
  `q = G_Q/(49(u+2))`, checked exactly for `u = 3..200` (the ratio is largest
  at `u = 3`, `7.98 * 10^-4`).
- `Qhat_j <= A_j` pointwise implies `median Qhat <= median A`, i.e.
  `{median A <= 29L/300 + tau_Q} ⊆ Qconj`; hence the `Qconj` failure is at
  most `2^{-(u+4)}`, as the note says. (The implication in the note runs in
  the correct direction for this reason.)

**The target `Var(Z*) <= L^2/2`.** Plausible, and the only hard input, but
unproven. Exact enumeration over the read law at `h = L` (204 truths: all
binary `L = 2..6`, all DNA `L = 2..3`) gives `Var(Z*) <= L^2/2` everywhere,
with maximum `Var(Z*)/L^2 = 0.0873` at `S = AA`, `L = 2` -- a margin of a
factor 5.7. The ratio decreases with `L` on the tested range
(`0.0873, 0.0613, 0.0482, 0.0404, 0.0352` for the worst truth at each
`L = 2..6`).

**The note's explicit bound is false.** The note claims
`Var(Z*) <= 0.106 L + 0.0217 L^2`. At `S = AA`, `L = 2`, exact:
`Var(Z*) = 7859/22500 = 0.34929 > 6728/22500 = 0.29902`. It is also violated
at `L = 3` (`S = A^3`: `0.55133 > 0.51378`); at `L = 4..6` the tested maximum
stays below it (`0.77164 <= 0.77204`, `1.01022 <= 1.07378`,
`1.26707 <= 1.41883`), so among the tested truths it fails only at the two
smallest lengths. The per-position `K` sum
alone is `0.1655` at `S = AA` (the note bounds the whole per-position
contribution by `29/300 + (29/300)^2 = 0.1060`), so the numerical estimate in
Section 2.3 is the failing step. A literal evaluation of the intermediate
display at line 143 does not reproduce `Var(Z*)` for `S = AAC`, `L = 3`
(`2.642` against `0.5358`), so that display also needs re-derivation. Repair
R-2 annotates this in the note. `(Q)` itself remains **NOT FORMALIZED**, as
the note says.

## 9. Are the notes honest?

**PASS with repairs.** The status line says "research note plus kernel-checked
Lean module (the lag identity); the `(Q)` part is a reduction and is NOT
formalized"; the result table marks the `(Q)` concentration as NOT
FORMALIZED; the Limitations say hlag is removed only under the rotation
hypothesis, that `hQ` remains, and that no claim is made about the strong
`(GUARD)`, Theorem SG-2L, Theorem SG, Proposition SP, runtime or another
noise rate. All of this matches what the module proves. The claims that the
build has 9159 jobs and that every declaration is axiom-printed with only
standard axioms are correct.

Repairs:

- **R-1.** "12 of the `24` lag coordinates fail" -> "all 12 lag coordinates
  with `a, b` in `{A,C}` fail (12 of the 48 coordinates of the `hlag`
  quantifier; verifier [A2] checks the 12)".
- **R-2.** The Section 2.3 explicit `Var(Z*)` bound is annotated as false,
  with the exact refuting instance, and the target `L^2/2` is marked as a
  conjecture supported by exact enumeration.

Non-blocking comments:

- The `(Q)` gate is quoted as `n >= 10^7 L(u + ceil(log2 L) + 1)`. The long
  note's `(Q)` passage runs at sub-exponent `u+2`, whose gate is
  `10^7 L(u + ceil(log2 L) + 3)` (strong note Section 5; guard4 uses `+1` at
  exponent `u`). The assembly's `2^29` thresholds dominate either form, and
  the per-group step does not use the gate, so this is cosmetic.
- Section 2.2 writes `E[(X_a - p_a)^2] = Var(X_a)`: the centre must be
  `E[X_a] = muS_a = (56 c_a + L)/60`, not the genome frequency `p_a = c_a/L`.
  The conclusion `E[Z*] = 29L/300` is correct.
- The Limitations line "the Lean module has not been independently reviewed"
  was true when written; this review is the independent review.

## 10. The author's finite verifier

`python3 docs/research/verify_506_guard_q_reduction.py` prints
`[ok]` for [A1], [A2], [B], [C], [D] and ends
`OK: all guard-q checks passed`, as the note describes. It is exact
(`fractions.Fraction`, `math.comb`, no floating point in any decision). Its
[A1] checks every binary word `L = 2..7`, every rotation, every `t` and every
`(a,b)` in `{A,C}` -- a genuine special case, though not the full DNA
statement; [A2] checks exactly the 12 coordinates reported above.

## 11. Reproducibility and repository checks

`git merge-tree --write-tree origin/optimal-noisy HEAD` exits 0 (clean).
`python3 scripts/check-research-docs.py` passes.

My own verifier [verify_506_guard_lag_review.py](verify_506_guard_lag_review.py)
(integer/Fraction arithmetic only, ~5 s) recomputes, independently of the
author's script:

- [A] the rotation lag identity over 201216 coordinates (all DNA words
  `L = 2..4`, all binary words `L = 5..7`, all ternary words `L = 2..4`, every
  rotation, every `t`, every letter pair) -- all hold;
- [B] the `AACC`/`ACAC` facts of Section 7;
- [C] the `(Q)` arithmetic of Section 8;
- [D] `Var(Z*) <= L^2/2` and `E[Z*] = 29L/300` for the 204 truths above, and
  the refutation of the note's explicit bound.

## Ledger

- **Question.** Independent review of the new Lean work for #506 milestone 3
  at exactly `epsilon = 1/20`: the cyclic lag identity for rotations, the
  assembled accept theorems without `hlag`, and the `(Q)` reduction, before
  merging into `optimal-noisy`.
- **Result.** PASS with repairs R-1/R-2, no FAIL. Both `--wfail` builds
  succeed (9159 and 10043 jobs); all 13 endpoints have only standard axioms;
  no forbidden construct occurs; the Lean statements match the note
  (`lagGenome`, `lagRead`, `noisy5Law` on contiguous circular uniform-start
  reads, `h = L`); the rotation hypothesis is exactly the source's
  completeness hypothesis; the `AACC`/`ACAC` counterexample is verified
  (12 of 48 coordinates, not "12 of 24"); the `(Q)` chain from `L^2/2` is
  exact but the note's explicit variance bound is false and `L^2/2` itself is
  an unproven, plausible conjecture (exact maximum `0.0873 L^2` for the
  tested small cases). The author's verifier, the merge-tree check and
  `check-research-docs.py` pass.
- **Epistemic class.** Independent review of kernel-checked Lean (positive
  result) plus exact finite arithmetic and a refuted intermediate estimate;
  the reviewer wrote none of the reviewed material.
- **Assumptions.** The repository read model and 5% channel (`noisy5Law`,
  `readChannel`, `baseChannel`, `DNAGenome`, `DNARead`), the existing
  definitions `lagGenome`, `lagRead`, `BNDconj`, `Qconj`, `PsiUc`, and the
  predecessor lemmas `sum_fin_shift`, `expect_xi`; no new modelling
  assumption, no new axiom.
- **Evidence.** The two builds above; `AssemblyP1.lean:1815-1827`; the root
  build log (no non-standard axiom); `verify_506_guard_q_reduction.py`;
  `verify_506_guard_lag_review.py`; `git merge-tree`;
  `scripts/check-research-docs.py`.
- **Failed approaches.** None needed for the proved part. For `(Q)` the
  note's own Section 2.4 lists weak bounded-difference and Hoeffding routes;
  this review adds that the Section 2.3 numeric estimate is itself false, so
  the fourth-moment computation has to be redone rather than tightened.
- **Recommended next packet.** Prove `Var(Z*) <= L^2/2`: redo the quartic
  expansion with the exact mixture covariances (not the Gaussian `2 M^2`
  form), bound it for `h = L`, then formalize the pairing lemma and the
  median step, then `Qconj_tail` and the discharge of `hQ`.
- **Branch and commit.** `research/506-s50-leanqchk-20261215`, based on
  `origin/research/506-s50-leanq-20261214` at `3014e44` with
  `origin/optimal-noisy` (`f5135136`) an ancestor; commits `eb86b51` (preserve
  the older U'-guard review), `6106d2e` (repairs R-1/R-2), and the commit
  adding this note and the verifier.
