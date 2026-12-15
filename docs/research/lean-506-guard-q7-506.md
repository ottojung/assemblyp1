# The concrete small-`L` test `Psi_{L-1}` in Lean, its completeness at `h = L`, and the `hS`-free accept side (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardQ7.lean`, PROVED-AUDITED** (independent review:
[lean-506-guard-q7-review-506.md](lean-506-guard-q7-review-506.md), PASS with
repairs R1-R2, documentation only). Session 50, 2026-12-15, branch
`research/506-s50-leanq7-20261215`, based on `origin/optimal-noisy`
(`0a47ebd7`). Exactly `epsilon = 1/20`; no other noise rate is considered.
No milestone completion, `(GUARD)`, Theorem SG/SP or general lower bound is
claimed.

The concrete small-`L` test `Psi_{L-1}` is formalized in Lean and its
completeness at `h = L` is proved (`AssemblyP1/Noisy5BLGuardQ7`,
PROVED-AUDITED).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2/3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q6-506.md](lean-506-guard-q6-506.md) and its
review [lean-506-guard-q6-review-506.md](lean-506-guard-q6-review-506.md)
(the `(S)`-conditional assembly, gap-map entry E42), the source notes
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (Section 3:
the `(S)` conjunct at `L <= 17`, exponent `u+34`) and
[full-read-bl-guard3-506.md](full-read-bl-guard3-506.md) (Proposition 3.3:
the concrete test `Psi_{L-1}`), and
[full-read-length-guard-506.md](full-read-length-guard-506.md).

Companion finite verifier: [verify_506_guard_q7.py](verify_506_guard_q7.py)
(standard library and `fractions.Fraction`; exact rational arithmetic; no
randomness; no floating point in any decision).

## 0. Result

| Packet item | State in this note |
|---|---|
| Define the concrete `Psi_{L-1}` exactly as guard3 Proposition 3.3 does | **DONE in Lean** (`SconjSmall`, with the statistic, thresholds, `Lambda = 10^5`, `Lambda_1 = 256`, `C_G = 10^6`, `B_w = ceil(log2(2/F_w))`). |
| Prove its completeness at `h = L`, `L <= 17` | **PROVED in Lean**: `SconjSmall_accept` gives `1 - 2^-u <= Pr[Psi_{L-1} accepts]` at `n >= 10^6 L (u + ln L)` (plus the gate, which is discharged at the `2^29` scale); `PsiUc_accept_rotate_le_noS` integrates it and removes the `hS` hypothesis of `PsiUc_accept_rotate_le`. |
| Independent review | **DONE**: [lean-506-guard-q7-review-506.md](lean-506-guard-q7-review-506.md), PASS with repairs R1-R2 (documentation only). |

New kernel-checked results in `AssemblyP1/Noisy5BLGuardQ7.lean`:

| Result | Endpoint |
|---|---|
| noisy mean of a product of inverse-channel scores at distinct positions | `expect_prod_M` |
| `E[Z_x]` is the truth-side cyclic `(L-1)`-window frequency | `expect_Zsmall_eq_card` |
| candidate `(L-1)`-mer multiplicity = truth-side window count | `countSmall_eq_card_Pnode` |
| **the linear statistic is exactly centred at `h = L`**: `E[T_w] = F_w(g)` | `expect_Tsmall` |
| Bernstein exponent `>= (u+6) ln 2` for the linear coordinate | `lin_exponent` |
| linear-coordinate failure `<= 2^-(u+5)` | `lin_tail` |
| Bernstein exponent `>= (u+6) ln 2` for the letter-mean coordinate | `um_exponent` |
| letter-mean failure `<= 2^-(u+5)` per letter | `um_letter_tail` |
| gate at exponent `u+34` from the `2^29` threshold | `gateSmall_of_threshold` |
| **completeness of `Psi_{L-1}`** at the note's threshold | `SconjSmall_accept` |
| completeness at the exact exponent `u+34` | `SconjSmall_accept_34` |
| the `hS` hypothesis of `PsiUc_accept_rotate_le`, discharged | `hS_small` |
| **`hS`-free accept side for every `L >= 2`** | `PsiUc_accept_rotate_le_noS` |

All 38 theorems of the module are registered with `#print axioms` in
`AssemblyP1.lean`; each reports only
`[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `axiom`,
`native_decide`, `implemented_by`, `unsafe`, `opaque` or `extern` occurs in
the module.

## 1. The concrete test `Psi_{L-1}` in Lean

Throughout `L >= 2`, `u >= 3`, `n >= 1`, `g : DNARead L`, `r : Fin n → DNARead L`,
and `h = L`. The order is `k = L-1` (`Kmer L := DNARead (L-1)`), the read model
is `noisy5Law S L`.

* `suppSmall hL g` is `OrientedRigidity.genomeNodes hL g`: the set of cyclic
  `(L-1)`-windows of `g`; `countSmall hL g w = OrientedRigidity.nodeCount hL g w`
  is the multiplicity `c_{L-1}(w;g)`; `Fsmall hL g w = c_{L-1}(w;g)/L`.
* `Bsmall hL g w = Nat.clog 2 (ceil (2L/c))` with `c = c_{L-1}(w;g)`. For
  `c >= 1`, `2/F_w = 2L/c` and `ceil(log2 x) = clog 2 (ceil x)` (`x > 0`), so
  this is the note's `B_w = ceil(log2(2/F_w))`. Off the support (`c = 0`) the
  value is irrelevant.
* `Zsmall w Y hL x = prod_{j<L-1} M(w_j, Y_{x+j})` for `x = 0,1` (the two
  linear `(L-1)`-windows of a length-`L` read), `Tsmall w Y hL = (Z_0+Z_1)/2`,
  and `fhatSmall hL w r = (1/n) sum_i T_w(r i)`.
* `tauLin hL u n g w = sqrt (10^5 (F_w + 1/L)(u + B_w)/n)`.
* `UMsmall u n g r` is `forall a, |xbar_a - (lambda p_a(g) + 1/60)| <= sqrt (256 u/(nL))`
  with `xbar_a = Xbar r a / L`.
* `gateSmall L u n = decide (10^6 L (u + ceil(log2 L) + 1) <= n)`, the
  rational-bracket gate of guard3's implementation remark (`ln L` replaced by
  `ceil(log2 L) + 1`; the remark allows any rational upper bound and notes the
  change only moves `C_G` by a constant factor).
* `SconjSmall hL hL2 u n g r` is the conjunction
  `gate && UMsmall && forall w in supp, |fhat_w - F_w| <= tau_w`.

This is the note's statistic, thresholds and constants (`Lambda = 10^5`,
`Lambda_1 = 256`, `C_G = 10^6`, order `L-1`, two linear windows per read).

## 2. The mean identity at `h = L`

`expect_prod_M` computes the noisy mean of a product of scores at distinct
positions from `expect_eq_window`, `sum_readChannel_mul_prod` and
`channel_expect_score`. With the two-window positions `linPos hL x j` this gives

`E[Z_x] = (1/|S|) sum_t prod_j 1[S.window(L,t)_{x+j} = w_j]`
       `= (1/|S|) # {t : forall j, S_{t+x+j} = w_j}`,

and after a cyclic shift of the start the last count is the truth-side cyclic
window count `# {r : forall j, S_{r+j} = w_j}` (`Pnode`). At `h = L` and `g` a
rotation of `S` (`hg : g i = S.sym (cycIdx |S| (i+d))`), the candidate count
`c_{L-1}(w;g)` equals that truth count (`countSmall_eq_card_Pnode`, using
`card_filter_shift`), hence

`E[T_w] = (1/2)(E Z_0 + E Z_1) = c_{L-1}(w;g)/L = F_w(g)`
(`expect_Tsmall`).

The support-injectivity statement "primitive `g` implies its `L` cyclic
`(L-1)`-mers are distinct" is **not needed** here (and is not formalized):
the mean identity and the union bound only use `w in supp` and
`card supp <= L`.

## 3. The two Bernstein tails

The uniform bound is `|T_w| <= alpha^{L-1}` with `alpha = 59/56`
(`abs_Tsmall_le`), and `alpha^{L-1} <= 3` for `L <= 17`. Since `0 <= F_w <= 1`,
`|T_w - F_w| <= 4`, so with `M = 4` and `sigma^2 = 16` (crude, not the note's
sharp `4(f_w + 1/L)`) the finite Bernstein tail
`bernstein_two_sided` (`AssemblyP1/Noisy5BLTail`) gives, at `t = tau_w`,

`Pr[|fhat_w - F_w| > t] <= 2 exp(-n t^2/(32 + (8/3)t))`.

The exponent bound `lin_exponent` uses only `n t^2 >= 10^5 (2/L) u`,
`t <= 1/2`, `L <= 17`, `ln 2 < 7/10` and `ln L >= 0`: it gives
`2 exp(-(u+6) ln 2) = 2^-(u+5)` (`lin_tail`). For the letter-mean coordinate,
`|xbar_a - centre| <= 1`, `E[xbar_a] = centre` (`avg_Xbar_div` with
`readCount_rotate`), and the crude `sigma^2 = 1` gives the same exponent with
`n tau_1^2 = 256u/L` (`um_exponent`, `um_letter_tail`).

The note's sharper completeness proof (Bernstein denominator `18/L` and
exponent `>= 10000u`) is not formalized; the crude estimates above are enough
because `C_G = 10^6` leaves a large margin (the exponent lower bound is at
least `18000/17` at `L = 17`, `u = 3`, against the required `~63/10`).

## 4. Assembly

`SconjSmall_accept` shows the failure event implies
`UMfail or LINfail`, applies the union bound (`eventProb_exists_le'`, a
thin wrapper of `eventProb_exists_le` with the decidable instance implicit),
and sums `4 * 2^-(u+5) + card(supp) * 2^-(u+5) <= 4/32 2^-u + 17/32 2^-u
= 21/32 2^-u <= 2^-u` (with `card(supp) <= L <= 17`). It takes the gate as a
hypothesis `hgate`; the gate is not implied by `10^6 L (u + ln L)` alone
because `ceil(log2 L) + 1 > ln L` for small `L`.

`PsiUc_accept_rotate_le_noS` instantiates `PsiUc_accept_rotate_le`
(`AssemblyP1.Noisy5BLGuardQ6`) with
`Sconj := fun r => SconjSmall hL hL2 (u+34) n g r`. For `L <= 17` it uses
`small_threshold_le` to get `10^6 L (u+34+ln L) <= 2^29 L (u+ln L) <= n`,
`gateSmall_of_threshold` for the gate at exponent `u+34`
(`10^6 L (u+40) <= 10^6 L 15u <= 2^29 L u <= 2^29 L (u+ln L)`), and
`SconjSmall_accept` at exponent `u+34`. The conclusion is
`1 - 2^-u <= Pr[Psi_U' accepts]` for every `L >= 2`, with no `hS`.

## 5. Verification

Environment: `billy-dev`, Lean `v4.34.0`, `LEAN_NUM_THREADS=2`, one build at a
time. `.lake` was copied from `/home/lubko/ap1-506/check` with `cp -a` (the
originals were not modified), so Mathlib was not built from source.

* `lake build --wfail AssemblyP1.Noisy5BLGuardQ7` -- success, 9165 jobs, no
  warnings.
* `lake build --wfail AssemblyP1` -- success, 10049 jobs, no warnings, with
  the `#print axioms` block for the Q7 endpoints in `AssemblyP1.lean`; each
  reports only `[propext, Classical.choice, Quot.sound]`.
* `python3 docs/research/verify_506_guard_q7.py` -- `OK` (checks [A]-[F]).
* Forbidden-construct grep over the module: clean.
* `python3 docs/research/verify_506_m2_gap_map.py` -- `OK`.
* `python3 scripts/check-research-docs.py` -- passes.

## 6. Limitations

* Independent review: [lean-506-guard-q7-review-506.md](lean-506-guard-q7-review-506.md) -- PASS with repairs R1-R2 (documentation only).
* The completeness proof uses crude moment bounds (`M = 4`, `sigma^2 = 16`,
  `sigma^2 = 1`) rather than the note's sharp variance estimates; the test
  is unchanged, only the proof is less sharp.
* `SconjSmall_accept` takes the gate as a hypothesis; the final corollary
  discharges it from the `2^29` threshold. The gate is guard3's
  rational-bracket implementation, not literally `u + ln L`.
* The support-injectivity/separation argument of guard3 (primitive `g`
  implies distinct `(L-1)`-mers) is not formalized; it is not used.
* No runtime statement in any cost model, no soundness, no `(GUARD)`, no
  Theorem SG-2L/SG, no Proposition SP, no lower bound and no milestone
  completion is claimed.
* The finite verifier is a cross-check of the exact arithmetic, not a proof.

## Ledger

- **Question.** Discharge `hS` in the small-`L` branch of the guard accept
  theorem by defining guard3's concrete `Psi_{L-1}` and proving its
  completeness at `h = L`, then derive an `hS`-free accept corollary.
- **Result.** The concrete test is defined at the note's statistic,
  thresholds and constants, its completeness `1 - 2^-u <= Pr[accept]` is
  proved at `n >= 10^6 L (u+ln L)` (gate discharged at `2^29`), and
  `PsiUc_accept_rotate_le_noS` removes `hS` from `PsiUc_accept_rotate_le`
  for every `L >= 2`.
- **Epistemic class.** Kernel-checked Lean, PROVED-AUDITED (independent
  review: [lean-506-guard-q7-review-506.md](lean-506-guard-q7-review-506.md)),
  plus exact finite computation.
- **Assumptions.** The repository read model at exactly 5% symmetric
  substitution; `h = L`; `L >= 2`, `u >= 3`, `n >= 1`, the `2^28`/`2^29`
  thresholds, the gate, primitivity and `g` a rotation of `S`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardQ7.lean`; `lake build --wfail` for
  the module and the root; the `#print axioms` block in `AssemblyP1.lean`;
  [verify_506_guard_q7.py](verify_506_guard_q7.py);
  [verify_506_m2_gap_map.py](verify_506_m2_gap_map.py);
  `scripts/check-research-docs.py`.
- **Failed approaches.** The note's sharp variance bound
  `Var(T_w) <= 4(f_w + 1/L)` (via `E Z_x^2 <= 3f_w + 3/50`) was not
  formalized; the crude range bound suffices at `C_G = 10^6`. The gate with
  `ceil(log2 L) + 1` cannot be derived from `10^6 L(u+ln L)` alone, so the
  completeness theorem keeps it as a hypothesis and the final corollary
  derives it from `2^29`.
- **Recommended next packet.** Independent Lean review of
  `Noisy5BLGuardQ7.lean`; a sharper variance proof for the linear statistic;
  runtime in a cost model; the strong-soundness clause. No lower bound or
  milestone completion follows from this packet.
- **Branch and commit.** `research/506-s50-leanq7-20261215`, based on
  `origin/optimal-noisy` (`0a47ebd7`).
