# The cyclic lag identity for rotations, and the `(Q)` completeness reduction (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **research note plus kernel-checked Lean module (the lag identity);
the `(Q)` part is a reduction and is NOT formalized.** Session 50,
2026-12-14, branch `research/506-s50-leanq-20261214`, based on
`origin/optimal-noisy` at `3ab01f1` (the packet named the merge base
`cb7f4675`, which is an ancestor of that tip). Exactly `epsilon = 1/20`; no
other noise rate is considered. No milestone completion is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2/3: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output). This note changes no goal and
proves no general lower bound.

Predecessors: [lean-506-guard-psi-506.md](lean-506-guard-psi-506.md),
[lean-506-guard-conc-506.md](lean-506-guard-conc-506.md) and its review
[lean-506-guard-conc-review.md](lean-506-guard-conc-review.md); the source
notes [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md),
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md),
[full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) and
[full-read-bl-guard4-506.md](full-read-bl-guard4-506.md).

Companion finite verifier:
[verify_506_guard_q_reduction.py](verify_506_guard_q_reduction.py) (standard
library and `fractions.Fraction` only; exact arithmetic; no randomness; no
floating point in any decision).

## 0. Result

| Item | State |
|---|---|
| `hlag` for `g` a rotation of `S` at `h = L` | **PROVED** (kernel-checked, `AssemblyP1/Noisy5BLGuardLag.lean`) |
| `hlag` from the letter-count hypothesis `hg` alone | **FALSE** (exact counterexample, Section 1) |
| `BNDconj_tail` / `otherConj_accept_large` / `PsiUc_accept_large` without `hlag` | **PROVED** for rotations (`*_rotate`), still with `hQ` |
| `(Q)` concentration, `Qconj_tail`, discharge of `hQ` | **NOT FORMALIZED** (Section 2: reduction to `Var(Z*) <= L^2/2`) |

The lag item removes the hypothesis `hlag` from the assembled accept theorems
when the candidate is a rotation of the truth. The `(Q)` item is unchanged:
`hQ` is still an explicit hypothesis.

## 1. The cyclic lag identity

### 1.1 Statement and why the old hypothesis is wrong

`Noisy5BLGuardConc.BNDconj_tail` takes

`hlag : lagRead hL g (s+1) b a = lagGenome S (L-(s+1)) a b` for all
`s : Fin (L-1)`, `a b : DNA`,

with `R_X(t;a,b) = #{i : X_i = a, X_{i+t} = b}/|X|` cyclic. The only other
hypothesis on `g` there is the letter-count equality `hg : readCount g a =
genomeCount S a`. That is not enough: `S = AACC`, `g = ACAC`, `L = 4` have
equal letter counts, `g` is not a rotation of `S`, and all 12 lag coordinates
with `a, b` in `{A,C}` fail (12 of the 48 coordinates of the `hlag`
quantifier; verifier [A2] checks the 12). So `hlag` is not a consequence of
`hg`, and the honest way to discharge it is to assume that `g` is a rotation
of `S`.

### 1.2 The proof

Two exact cardinality identities:

* **Rotation invariance** (`lagRead_rotate`): if `g i = S_{i+d}` (cyclic)
  then `R_g(t;a,b) = R_S(t;a,b)`. The index map `i -> i+d` is a bijection of
  the circle, and the predicate `(g i = a and g_{i+t} = b)` becomes
  `(S_k = a and S_{k+t} = b)` at `k = i+d` (using `(i+t)+d = (i+d)+t`).
* **Cyclic symmetry** (`lagGenome_cyclic`): `R_S(t;b,a) = R_S(h-t;a,b)`.
  Reindex `i -> i+t`: `#{i : S_i = b, S_{i+t} = a} = #{k : S_{k-t} = b, S_k = a}`,
  and `k-t = k+(h-t)` on the circle, so this is `#{k : S_k = a, S_{k+(h-t)} = b}`.

Both are proved as cardinalities of filtered index sets, reindexed along
shifts of the circle. The shift reindexing is the existing kernel-checked
`sum_fin_shift` (in `Noisy5BLGuardRandomRepair`), applied to indicator sums
(`card_filter_shift`); the index arithmetic is `Nat.ModEq` bookkeeping
(`cycIdx_cycIdx_add_add`, `cycIdx_cycIdx_add_sub`, `cycIdx_add_h`).

### 1.3 The assembled theorems without `hlag`

For `g` a rotation of `S` (a shift `d : ℕ`), with `h = L`:

* `BNDconj_tail_rotate` (no `hlag`);
* `otherConj_accept_large_rotate` (no `hlag`, and the letter-count hypothesis
  is derived: `readCount_rotate`), still with the `(Q)` accept bound `hQ`;
* `PsiUc_accept_large_rotate`, still with `hQ`.

`hlag_of_rotate` is the standalone form of the identity, usable to apply
`BNDconj_tail` directly. Note that `readCount_rotate` also re-derives the
letter-count hypothesis, so a rotation hypothesis replaces both `hg` and
`hlag`.

## 2. `(Q)`: the reduction (NOT formalized)

### 2.1 What the audited source states

At `h = L` and `g` a rotation, the long note's `(Q)` completeness
(Section 3 of [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md),
from guard4 Theorem C's letter passage) is:
`Pr[median_j A_j > 29L/300 + tau_Q] <= 2^{-(u+4)}`, with
`A_j` the group average of `Z* = sum_a (X_a - muS_a)^2`,
`G_Q = 6u+25` balanced groups, `tau_Q^2 = 49 L^2 (u+2)/n`, at the gate
`n >= 10^7 L(u + ceil(log2 L) + 1)`. Since `Qhat_j = A_j - corr_j` and
`corr_j >= 0`, `Qhat_j <= A_j` pointwise, so this implies the `Qconj`
failure bound `Pr[#{j : Qhat_j <= 29L/300 + tau_Q} <= G_Q/2] <= 2^{-(u+4)} <=
2^{-(u+2)}`, which is the accept bound used in `otherConj_accept_large` with
`BQ = 2^{-(u+3)}` (indeed `2^{-(u+4)}` is stronger).

### 2.2 The reduction worked out here

The audited proof of the group bound goes through Lemma Q0
(`Var(Z*) <= L^2(1+3 Wlet)`) and Chebyshev. At `h = L` we have `Wlet = 0`, so
the needed input is `Var(Z*) <= L^2/2` (a special case of Lemma Q0's
`L^2(1+3 Wlet)`); the following steps are then exact.

* `E[Z*] = 29L/300`: for one read, `E[(X_a - p_a)^2] = Var(X_a)`, and
  `sum_a Var(X_a) = sum_a sum_i q_{i a}(1-q_{i a}) = sum_i (1 - ||q_i||^2)`.
  For the 5% channel `||q_i||^2 = (19/20)^2 + 3(1/60)^2 = 271/300` at every
  position, so each position contributes `29/300` and the total is `29L/300`.
* `Var(A_j) = Var(Z*)/m`: the `m` reads of a group are independent coordinates
  of the product measure, and `Cov(Z_i, Z_k) = 0` for `i != k` (each centred
  read statistic has mean zero).
* With `m >= n/(2G_Q)` and `tau_Q^2 = 49L^2(u+2)/n`, Chebyshev gives
  `Pr[A_j - E Z* > tau_Q] <= 2G_Q Var(Z*)/(49 L^2 (u+2)) <= G_Q/(49(u+2)) <= 1/4`,
  since `4(6u+25) <= 49(u+2)` iff `2 <= 25u` (verifier [B]). The sample
  threshold cancels: for `(Q)` alone only nonempty groups (`n >= G_Q`) are
  needed.
* Median step: `Pr[#{bad j} >= G_Q/2+1] <= C(G_Q, G_Q/2+1) (1/4)^{G_Q/2+1}
  <= 2^{-(u+2)}` needs the sharper binomial bound, which is what verifier [C]
  checks with `q = G_Q/(49(u+2))` instead of `1/4`.

### 2.3 The missing input: the multinomial fourth moment

`Var(Z*) <= L^2/2` is the only genuinely hard part; the rest of the
reduction is polynomial algebra. With `eta_{i a} = 1[Y_i = a] - q_{i a}`
(mean zero, independent over the `L` positions), `S_a = sum_i eta_{i a}`,
`sigma_a = sum_i E[eta_{i a}^2]` and `M_i(a,b) = E[eta_{i a} eta_{i b}]`
(`= 1[a=b] q - q_a q_b`):

`Var(Z*) = sum_{a,b} (sum_i K_i(a,b) + 2 sum_{i != j} M_i(a,b) M_j(a,b))`,
`K_i(a,b) = E[eta_{i a}^2 eta_{i b}^2] - E[eta_{i a}^2]E[eta_{i b}^2]`,

because in `E[eta_{i a} eta_{j a} eta_{k b} eta_{l b}]` every index appears at
least twice. Hence

`Var(Z*) <= L(29/300 + (29/300)^2) + 2[(29/300)^2 + (19/1200)(29/300)] L^2
<= L^2/2` for `L >= 1`,

using `sum_a sigma_a^2 <= (29L/300)^2`, `m_{ab} = sum_i q_{i a} q_{i b} <=
19L/1200` for `a != b`, and `sum_{a != b} m_{ab} = 29L/300`. The numeric bound
is `0.106 L + 0.0217 L^2 <= L^2/2`.

**[Independent review repair R-2, 2026-12-15.]** The final numeric bound is
false: exact enumeration at `h = L` gives `Var(Z*) = 7859/22500 = 0.34929`
for `S = AA`, `L = 2`, above `0.106*2 + 0.0217*4 = 6728/22500 = 0.29902`.
The preceding display is also not reproduced by a literal evaluation of the
formula with the `K_i`, `M_i` defined here (`S = AAC`, `L = 3`: `2.642`
against the exact `0.5358`), so the estimate needs re-derivation. The target
`Var(Z*) <= L^2/2` is unaffected and remains a **conjecture**: it holds
exactly in enumeration for all tested truths at `h = L` (`L = 2..6`;
maximum `Var(Z*)/L^2 = 0.0873`), but no proof of it is given in this note.
See [lean-506-guard-lag-review.md](lean-506-guard-lag-review.md).

Formalizing this needs (i) the pairing lemma "a product of four one-coordinate
factors has expectation zero when some index occurs once" (an application of
`avg_prod_subset` with the factors grouped by index), (ii) the two-index and
four-index factorization of the surviving patterns, and (iii) the quartic
sum reorganisation. That is the remaining work; no `(Q)` Lean theorem is
claimed here.

### 2.4 Failed approaches (kept for the record)

* Bounded differences on `Z*` as a function of the `L` read positions:
  `od <= 2L+1`, so `Var <= L(2L+1)^2/4 = O(L^3)`, too weak.
* Bounded differences on the group mean as a function of the reads:
  `od <= L^2/m`, so `Var <= L^4/(4m)` and Chebyshev gives
  `L^2 G/(98(u+2))`, which exceeds `1/4` for `L >= 18`.
* Sub-additivity over letters (`sqrt(Var(Z_a)) <= sqrt(2) sigma_a^2 + sigma_a`)
  loses a factor `L^2` and gives `O(L^4)`.
* The trivial bound `Var(Z*) <= L^2 E[Z*] = 0.097 L^3` from `Z* <= L^2` gives
  `0.004 L G/(u+2)`, which is `> 1/4` at `L = 18`, `u = 3`.
* Hoeffding on the bounded `Z_i` (`Z* in [0,L^2]`) gives exponent
  `49(u+2)/(G L^2)`, far below `ln 4`.

## 3. Verification

Environment: billy-dev, Lean `v4.34.0`, `LEAN_NUM_THREADS=2`, one build at a
time. The worktree `.lake` was populated by copying the package tree and
compiled artifacts from an already-built checkout (`cp -a`; the originals were
not modified), so Mathlib was not built from source.

`LEAN_NUM_THREADS=2 lake build AssemblyP1.Noisy5BLGuardLag --wfail` succeeds
(9159 jobs). Every declaration of the module is printed with `#print axioms`
in `AssemblyP1.lean`; each reports either no axioms or only
`[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `axiom`,
`native_decide`, `implemented_by`, `extern` or `unsafe` occurs in the module.

`python3 docs/research/verify_506_guard_q_reduction.py` checks [A1] the lag
identity for every rotation pair at binary `L = 2..7` exhaustively, [A2] the
`AACC`/`ACAC` counterexample, [B] `G_Q/(49(u+2)) <= 1/4`, [C] the median-step
union bound, and [D] the cancellation of `n` in the group step. These are
finite instances and constant identities, not substitutes for the Lean
statements.

## 4. Limitations

* Author's note; the Lean module has not been independently reviewed.
* The `(Q)` concentration is **not** formalized; `hQ` remains a hypothesis of
  `otherConj_accept_large` / `PsiUc_accept_large` and of their `_rotate`
  forms.
* `hlag` is removed only under the rotation hypothesis, which is the correct
  one; it is not derived from letter counts, and cannot be.
* No claim about the strong `(GUARD)` as a whole, Theorem SG-2L, Theorem SG,
  Proposition SP, runtime, or any other noise rate.

## Ledger

- **Question.** Formalize the `(Q)` concentration input of `Psi_U'` and, if
  time allows, the cyclic lag identity, so that `PsiUc_accept_large` no longer
  needs `hQ` and `hlag`.
- **Result.** The cyclic lag identity is proved for rotations and `hlag` is
  removed from the assembled accept theorems (`*_rotate`). `(Q)` is reduced to
  `Var(Z*) <= L^2/2` with exact constants and the threshold arithmetic done,
  but it is not formalized; `hQ` remains.
- **Epistemic class.** Kernel-checked Lean for the lag identity; mathematical
  reduction and finite verification (exact arithmetic) for `(Q)`.
- **Assumptions.** The repository read model and 5% channel, `L >= 2`,
  `u >= 3`, the hypotheses displayed in each theorem (for the `_rotate`
  forms: `g` is a rotation of `S` at `h = L`).
- **Evidence.** `AssemblyP1/Noisy5BLGuardLag.lean`; the `--wfail` build; the
  `#print axioms` block in `AssemblyP1.lean`; the verifier of Section 3.
- **Failed approaches.** Section 2.4.
- **Recommended next packet.** Formalize the quartic of Section 2.3
  (pairing lemma, factorization, sum reorganisation), then the median step
  (product structure over group blocks plus the binomial tail), then
  `Qconj_tail` and the discharge of `hQ`.
- **Branch and commit.** `research/506-s50-leanq-20261214`, based on
  `origin/optimal-noisy` at `3ab01f1`; commit `b9896b8` (the lag module) and
  the commit adding this note.
