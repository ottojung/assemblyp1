# The accept side of `Psi_U'` at `h = L`: exact `2^-u` completeness, the `(S)`-conditional small-`L` assembly, and the runtime/`(GUARD)` status (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardQ6.lean`, PROVED-AUDITED** (independent review:
[lean-506-guard-q6-review-506.md](lean-506-guard-q6-review-506.md) §Verdicts --
PASS with repairs R1-R2, documentation only). Session 50, 2026-12-15, branch
`research/506-s50-leanq6-20261215`, based on `origin/optimal-noisy`
(`995e4282`). Exactly `epsilon = 1/20`; no other noise rate is considered.
No milestone completion, `(GUARD)`, Theorem SG/SP or general lower bound is
claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2/3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q5-506.md](lean-506-guard-q5-506.md) and its
review [lean-506-guard-q5-review-506.md](lean-506-guard-q5-review-506.md)
(the `(Q)` chain), [lean-506-guard-q4-506.md](lean-506-guard-q4-506.md),
[lean-506-guard-q3-506.md](lean-506-guard-q3-506.md),
[lean-506-guard-q2-506.md](lean-506-guard-q2-506.md),
[lean-506-guard-q-506.md](lean-506-guard-q-506.md), and the source notes
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (the
all-`h` guard, whose Section 3 is the exact `Psi_long` statement),
[full-read-bl-guard3-506.md](full-read-bl-guard3-506.md) (Proposition 3.3,
the small-`L` test `Psi_{L-1}`) and
[full-read-length-guard-506.md](full-read-length-guard-506.md) (the
`(GUARD)` statement of Section 6.1).

Companion finite verifier: [verify_506_guard_q6.py](verify_506_guard_q6.py)
(standard library and `fractions.Fraction`; exact rational arithmetic; no
randomness; no floating point in any decision).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) `(S)` conjunct, "discharge the remaining `Sconj`-type hypothesis of `PsiUc_accept_large_rotate_noQ`" | **INAPPLICABLE as stated at `L >= 18`**: that theorem has no hypothesis on `Sconj` and `18 <= L` makes `(L <= 17 -> Sconj r)` vacuous (`otherConj_congr_of_large`). At `L <= 17` the concrete test `Psi_{L-1}` is **not in Lean**, so the assembly is **CONDITIONAL** on the explicit completeness hypothesis `hS` (`PsiUc_accept_small_rotate`). |
| (2) worst-case `O(nL)` runtime | **NOT FORMALIZED**: the repository has a word-RAM operational model with explicit step counts for the clean pipeline, but no cost model or RAM implementation for the guard `Psi_U'`; none is invented here. |
| (3) assemble `(GUARD)` | **NOT DONE**: the accept half at `h = L` is now at the exact `2^-u` constant (`PsiUc_accept_rotate_le`, with `hS` at `L <= 17`), but the strong candidate-union soundness for `|S| > L` and the runtime clause are not in Lean. |

New kernel-checked results in `AssemblyP1/Noisy5BLGuardQ6.lean`:

| Result | Endpoint |
|---|---|
| sharper `(Q)` binomial tail at `2^-(u+4)` | `binom_tail_le_four` |
| `(Q)` tail / accept at `2^-(u+4)` | `Qconj_tail_four`, `Qconj_accept_four` |
| `otherConj` accept at the source allocation for `L >= 18` | `otherConj_accept_large_four` |
| accept side at `L >= 18` with exact `2^-u`, no `(Q)` hypothesis | `PsiUc_accept_large_rotate_noQ_le` |
| `(S)` sample threshold implied by the `2^29` threshold | `small_threshold_le` |
| `otherConj` accept at `L <= 17` from `hS` | `otherConj_accept_small` |
| accept side at `L <= 17` from `hS`, exact and `2^-u` forms | `PsiUc_accept_small_rotate`, `PsiUc_accept_small_rotate_le` |
| accept side for every `L >= 2` at exact `2^-u` | `PsiUc_accept_rotate_le` |
| `Sconj` is irrelevant at `L >= 18` | `otherConj_congr_of_large` |

All eleven endpoints are registered with `#print axioms` in
`AssemblyP1.lean`; each reports only
`[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `axiom`,
`native_decide`, `implemented_by`, `unsafe`, `opaque` or `extern` occurs in the
module.

## 1. Item (1): the `(S)` conjunct

### 1.1 What the research note states

For `L <= 17`, the long-guard note's test is (Section 3):
*`(S)` (if `L <= 17`): guard3's `Psi_{L-1}` at exponent `u+34`*. By
Proposition 3.3 of [full-read-bl-guard3-506.md](full-read-bl-guard3-506.md),
`Psi_{L-1}` (order `k = L-1`: linear `(L-1)`-mer inverse-channel frequencies
on `supp_{L-1}(g)`, thresholds `tau_w^2 = Lambda (F_w + 1/L)(u + B_w)/n`
with `Lambda = 10^5`, `B_w = ceil(log2(2/F_w))`, the `UM` test with
`Lambda_1 = 256`, gate `C_G = 10^6`) is deterministic worst-case `O(nL)` and
satisfies both clauses of Theorem G1c at `C_0 = 2^44`. The completeness
clause used by the accept side is: at `h = L`, failure at most
`2^-(u+34)` for `n >= 10^6 L (u+34+ln L)`.

This concrete test is explicitly **not** in Lean:
[lean-506-guard-random.md](lean-506-guard-random.md) §the mapping table says
`(S)` (`L <= 17`) is the `Sconj` parameter of `PsiUc`, **explicitly
abstract** (the imported `Psi_{L-1}` test is not in Lean).

### 1.2 Why the packet's phrasing does not apply at `L >= 18`

`otherConj` is (definition in `Noisy5BLGuardPsi.lean`):

`Vconj (u+2) g r ∧ (L <= 17 -> Sconj r) ∧ (18 <= L -> UMconj u g r ∧ BNDconj u hL g r ∧ Qconj u r)`.

`PsiUc_accept_large_rotate_noQ` assumes `hL : 18 <= L`, `Sconj` is a free
parameter, and no hypothesis mentions it. Hence there is **no remaining
`Sconj`-type hypothesis to discharge** there. This is kernel-checked as
`otherConj_congr_of_large`: for `18 <= L` and arbitrary `Sconj`, `Sconj'`,

`otherConj u hL Sconj g r ↔ otherConj u hL Sconj' g r`.

Exact counterexample to the packet's premise: take any `L >= 18`, any `S`,
`g`, and `Sconj := fun _ => False`. `PsiUc_accept_large_rotate_noQ` still
proves the accept bound, because the `(S)` conjunct is never consulted. (No
separate Lean endpoint is needed: this is the `Sconj' := fun _ => False`
instance of the congruence, and the accept theorem's statement itself.)

The correct statement of the remaining `(S)` work is therefore: *at
`L <= 17`, the small-`L` test `Psi_{L-1}` at `u+34` must be formalized (or
its completeness assumed), before the small-`L` accept branch can be
discharged.* The `(S)` conjunct is CONDITIONAL: the concrete small-`L` test
`Psi_{L-1}` is not formalized in Lean, and the assembly theorem
`PsiUc_accept_small_rotate` takes its completeness as the explicit
hypothesis `hS : 1 - 2^-(u+34) <= Pr[Sconj]`.

### 1.3 What is formalized instead

`otherConj_accept_small` and `PsiUc_accept_small_rotate` assemble the
`L <= 17` branch from `(V)`, `(S)`, `(UM)` and `(BND)` at the source
allocation: with `hS : 1 - 2^-(u+34) <= eventProb (noisy5Law S L) n Sconj`
and `hgate`, `hprim`, `g` a rotation of `S`, `L >= 2`, `u >= 3`, the two
`n`-thresholds and `hSL : S.len = L`,

`1 - (((2^-(u+2) + 2^-(u+34) + 2^-(u+2) + 2^-(u+3)) + 2^-(u+2))) <= Pr[Psi_U' accepts]`,

and in the clean form `1 - 2^-u <= Pr[Psi_U' accepts]`
(`PsiUc_accept_small_rotate_le`). The read law is `noisy5Law S L`, `h = L`,
and the constant is exactly `2^-(u+34)`.

`small_threshold_le` (kernel-checked) proves that the `(S)` sample threshold
of the research note is implied by the `2^29` threshold used here:
`10^6 L (u+34+ln L) <= 2^29 L (u+ln L)` for `u >= 3`, `L >= 1`
(using `34 <= 13u` and `14*10^6 <= 2^29`).

## 2. Item (2): worst-case runtime

The repository has a word-RAM operational model with explicit step counts:
`CleanRAMMachine.Code`, `Runs` and cost functions such as `rowStoreCost`
(`CleanRAMStreamRows.lean`) and `decodeStageCost`, `nearCost`, `preprocCost`,
`largeCost` (`CleanLinearRuntime.lean`), used for the clean pipeline. It
has **no RAM implementation and no cost function for the guard `Psi_U'`**:
all `Noisy5BLGuard*` modules define only the mathematical decision (Boolean
predicates and real-valued statistics on `Fin n -> DNARead L`), with no
executable instruction sequence and no step counter. The guard also compares
real-valued thresholds built from `sqrt` and `log`, which the integer word-RAM
model does not evaluate as such.

Consequently no `O(nL)` statement about `PsiUc` can be stated or proved in the
existing cost model without first implementing the guard in that model; this
packet does not do that and does not invent a cost model. Runtime is therefore
OPEN in Lean: the repository has no cost model for the guard `Psi_U'`. The
research note's `O(nL)` claim
([full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) §3,
"Runtime (proved here)") is a paper-level statement about the algorithm, not a
kernel-checked one.

## 3. Item (3): `(GUARD)`

The statement is Section 6.1 of
[full-read-length-guard-506.md](full-read-length-guard-506.md):
there exist absolute `C_G, C0` and a randomized worst-case `O(nL)` word-RAM
test `Psi(Y_1..Y_n, g, u)` such that for all `L >= 2`, `B >= L`, `u >= 3` and
`S in C_506` with `|S| <= B`, completeness holds at `|S| = L` for `g` a
rotation of `S` and `n >= C_G L(u + ln L)`, and strong soundness holds for
`|S| > L` at `n >= C0 N*(B,L,2^-u)` (probability over the `exists` over all
length-`L` candidates).

The accept half is what this packet advances. `PsiUc_accept_rotate_le` gives,
for every `L >= 2`, `1 - 2^-u <= Pr[Psi_U' accepts]` at `h = L`, `g` a
rotation of `S`, under the explicit `n`-thresholds, the gate, primitivity, and
`hS` only on the `L <= 17` branch. This is the `(GUARD)` completeness constant
`2^-u` (the `(Q)` tail is now `2^-(u+4)`, matching the source allocation
`15/16 <= 1`). It is not a full assembly of `(GUARD)`:

* the strong soundness clause for `|S| > L` is not in Lean; the only
  kernel-checked soundness of `PsiUc` is `PsiUc_sound` for a fixed candidate
  in the regime `W_block(S) > L/4` (`Pr[accept] <= 2^-(u+2)`);
* the runtime clause is not formalized (Section 2);
* the gate and the `2^28` threshold are kept as hypotheses rather than
  derived from `n >= C_G L(u+ln L)`.

The research notes record the strong guard as PROVED-AUDITED for
`Psi_long` at all `h > L` (E20); this note records only what is
kernel-checked in Lean.

## 4. The sharper `(Q)` tail

The Q4 proof of `binom_tail_le` bounds `C(G,k) <= 2^G`,
`G/(49(u+2)) <= 43/245`, and proves `2^(7u+27) <= (245/43)^(3u+13)` by
induction. The same induction with two more exponent bits,
`2^(7u+29) <= (245/43)^(3u+13)` (base `2^50 <= 5^22 <= (245/43)^22`, step
`2^7 <= (245/43)^3`), gives `C(G,k) q^k <= 2^-(u+4)`
(`binom_tail_le_four`). Hence `Pr[not Qconj] <= 2^-(u+4)`
(`Qconj_tail_four`) and `1 - 2^-(u+4) <= Pr[Qconj]` (`Qconj_accept_four`).
The original `2^-(u+2)` endpoints are unchanged.

## 5. Verification

Environment: `billy-dev`, Lean `v4.34.0`, `LEAN_NUM_THREADS=2`, one build at a
time. `.lake` was copied from `/home/lubko/ap1-506/check` with `cp -a` (the
originals were not modified), so Mathlib was not built from source.

* `lake build --wfail AssemblyP1.Noisy5BLGuardQ6` -- success, 9164 jobs, no
  warnings.
* `lake build --wfail AssemblyP1` -- success, 10048 jobs, no warnings, with
  the `#print axioms` block for all eleven Q6 endpoints in `AssemblyP1.lean`;
  each reports only `[propext, Classical.choice, Quot.sound]`.
* `python3 docs/research/verify_506_guard_q6.py` -- `OK` (checks [A]-[D]).
* Forbidden-construct grep over the module: clean.
* `python3 docs/research/verify_506_m2_gap_map.py` -- `OK`.
* `python3 scripts/check-research-docs.py` -- passes.

## 6. Limitations

* The module has an independent review:
  [lean-506-guard-q6-review-506.md](lean-506-guard-q6-review-506.md) (PASS
  with repairs R1-R2, documentation only).
* The `(S)` conjunct is not discharged: `hS` is a hypothesis and the concrete
  `Psi_{L-1}` test is not in Lean.
* No runtime statement in any cost model.
* No `(GUARD)`, Theorem SG-2L, Theorem SG, Proposition SP, lower bound or
  milestone completion is claimed.
* The sharper `(Q)` tail is proved and reviewed; the finite verifier is a
  cross-check of the exact arithmetic, not a proof.

## Ledger

- **Question.** Finish the accept side of `Psi_U'` at `h = L` for #506
  milestone 3 at exactly `epsilon = 1/20`: the `(S)` conjunct, the runtime
  statement, and `(GUARD)`.
- **Result.** The `(S)` item is corrected: there is no `Sconj` hypothesis in
  `PsiUc_accept_large_rotate_noQ` at `L >= 18` (`otherConj_congr_of_large`),
  and at `L <= 17` the concrete test is not in Lean, so the assembly is
  conditional on `hS`. The `(Q)` tail is sharpened to `2^-(u+4)` and the
  accept side at `h = L` is proved at the exact `2^-u` completeness for every
  `L >= 2` (`PsiUc_accept_rotate_le`, with `hS` at `L <= 17`). Runtime and
  `(GUARD)` are not formalized.
- **Epistemic class.** Kernel-checked Lean (independently reviewed:
  PROVED-AUDITED) plus exact finite computation.
- **Assumptions.** The repository read model at exactly 5% symmetric
  substitution; `h = L`; `L >= 2`, `u >= 3`, the two `n`-thresholds, the gate,
  primitivity and `g` a rotation of `S`; `hS` on the `L <= 17` branch (the
  unformalized `Psi_{L-1}` completeness at `u+34`).
- **Evidence.** `AssemblyP1/Noisy5BLGuardQ6.lean`; `lake build --wfail` for
  the module (9164 jobs) and the root (10048 jobs); the `#print axioms` block
  in `AssemblyP1.lean`; [verify_506_guard_q6.py](verify_506_guard_q6.py);
  [verify_506_m2_gap_map.py](verify_506_m2_gap_map.py);
  `scripts/check-research-docs.py`.
- **Failed approaches.** Stating the `(S)` conjunct as a dischargeable
  hypothesis of the existing theorem failed because the theorem has none.
  Formalizing `Psi_{L-1}` itself was not attempted (it is a full statistical
  test with Bernstein tails over `(L-1)`-mer product statistics, far beyond
  this packet). A guard runtime proof was not attempted because the guard has
  no RAM implementation in the cost model.
- **Recommended next packet.** (i) Formalize guard3's `Psi_{L-1}` and its
  completeness at `u+34` (this would discharge `hS`), or audit the
  `(S)`-conditional assembly; (ii) implement the guard in the existing
  word-RAM model to prove the `O(nL)` count; (iii) independent Lean review of
  `Noisy5BLGuardQ6.lean`. No lower bound or milestone completion follows from
  this packet.
- **Branch and commit.** `research/506-s50-leanq6-20261215`, based on
  `origin/optimal-noisy` (`995e4282`).
