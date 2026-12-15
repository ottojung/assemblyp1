# The guard `Psi_U'` as an exact integer program in the clean word-RAM cost model: stage-cost bound `1024(nL) + L + 64` (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **research note plus kernel-checked Lean modules
`AssemblyP1/Noisy5BLGuardExact.lean` and `AssemblyP1/Noisy5BLGuardCost.lean`,
PROVED-UNAUDITED** (no independent review of this packet yet). Session 50,
2026-12-15, branch `research/506-s50-leanq8-20261215`, based on
`origin/optimal-noisy` (`7548f761`). Exactly `epsilon = 1/20`; no other noise
rate is considered. No milestone completion, `(GUARD)`, Theorem SG/SP or
general lower bound is claimed, and **E43 remains OPEN** (Section 2).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2/3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q6-506.md](lean-506-guard-q6-506.md) (the
`(S)`-conditional assembly and the runtime status, gap-map E42/E43),
[lean-506-guard-q7-506.md](lean-506-guard-q7-506.md) (the concrete
`Psi_{L-1}`, E42), and the clean cost model modules
`AssemblyP1/CleanLinearRuntime.lean`, `AssemblyP1/CleanLogIntRAM.lean`,
`AssemblyP1/CleanGuardWordBounds.lean`, `AssemblyP1/CleanRAMMachine.lean`,
`AssemblyP1/CleanRAMArithmetic.lean`, `AssemblyP1/CleanWorkAccounting.lean`.

Companion finite verifier: [verify_506_guard_q8.py](verify_506_guard_q8.py)
(standard library only; exact integer arithmetic; no randomness; no floating
point in any decision).

## 0. Result

| Packet item | State in this note |
|---|---|
| Define the guard `Psi_U'` (all stages, including the small-`L` `SconjSmall` test) as a program in the existing cost model | **DONE as an exact integer program** (`psiOK`, Section 1) with a stage cost function `guardCost` in the style of `CleanLinearRuntime.costAlong` (Section 2). |
| Prove it computes the same accept/reject decision as the mathematical definition used in the accept theorems | **PROVED**: `psiOK_iff` (`psiOK` = the concrete `PsiUc` of `PsiUc_accept_rotate_le_noS`), stage by stage in Section 1. |
| Worst-case bound `cost <= C (nL + overheads)` with `C` explicit | **PROVED**: `guardCost_le`, `guardCost n L u <= 1024 * (n * L) + L + 64` for every `n >= 1`, `L >= 2`, `u >= 3` and every candidate `g` (the cost does not depend on `g`). |
| Word sizes: state the assumption and check every counter and threshold | **PROVED**: `width n L = 16 * W n L`, `W n L = Nat.log 2 (n * L + L + 2) + 8`; under the gate `W >= 35`; `2^28`, `2^29`, `Lambda = 10^5`, `C_G = 10^6`, `10^7` and every comparison cross product fit (`Thresholds_fit`, `varFit`, `umFit`, `bndFit`, `qFit`, `smallFit`, `uFit`). |
| E43 | **stays OPEN**: there is no `CleanRAMMachine.Code` program with a `Runs` derivation for the guard, so the operational refinement of the cost function is missing (Section 2). |

New kernel-checked endpoints.  The sixteen registered with `#print axioms` in
`AssemblyP1.lean` are `psiOK_iff`, `vConjOK_iff`, `uOK_iff`, `umConjOK_iff`,
`bndConjOK_iff`, `qConjOK_iff`, `smallConjOK_iff`, `primOK_iff`,
`guardCost_le`, `varFit`, `umFit`, `bndFit`, `qFit`, `smallFit`, `uFit` and
`Thresholds_fit`; each reports only `[propext, Classical.choice, Quot.sound]`.
The remaining rows are checked by the module build but are not registered:

| Result | Endpoint |
|---|---|
| `x <= sqrt t` decided exactly by `x <= 0 or x^2 <= t` | `le_sqrt_iff` |
| `|x| <= sqrt t` decided exactly by `x^2 <= t` | `abs_le_sqrt_iff` |
| exact fractional statistic comparisons | `Frac.leSqrt_iff`, `Frac.absLeSqrt_iff` |
| `Varhat`, `Ustat`, `Xbar` as integer data | `Varhat_eq`, `Ustat_eq`, `Xbar_eq` |
| `(V)` exact decision = `Vconj` | `vConjOK_iff` |
| `(U')` exact decision = `Udecide` | `uOK_iff` |
| `(UM)` exact decision = `UMconj` | `umConjOK_iff` |
| `(BND)` exact decision = `BNDconj` | `bndConjOK_iff` |
| `(Q)` exact decision = `Qconj` | `qConjOK_iff` |
| primitivity trial division = `IsPrimitive` | `primOK_iff` |
| `(S)` `SconjSmall` exact decision | `smallConjOK_iff` |
| the whole guard `psiOK` = concrete `PsiUc` | `psiOK_iff` |
| worst-case cost `1024(nL) + L + 64` | `guardCost_le` |
| word fits of all stages and thresholds | `varFit`, `umFit`, `bndFit`, `qFit`, `smallFit`, `uFit`, `Thresholds_fit` |

## 1. The exact guard program

`AssemblyP1/Noisy5BLGuardExact.lean` represents every statistic as a
`Frac` (`num : Int`, `den : Nat`, `0 < den`) and every threshold decision as
an integer comparison.  Two squaring rules are the basis:

* `q <= c + sqrt t` iff `q - c <= 0` or `(q-c)^2 <= t` (`le_sqrt_iff`);
* `|q - c| <= sqrt t` iff `(q-c)^2 <= t` (`abs_le_sqrt_iff`).

`Frac.leZero` is `decide (num <= 0)`; `Frac.sqLe t` is
`decide (num^2 * t.den <= t.num * den^2)`; `Frac.leSqrt` is the disjunction
and `Frac.absLeSqrt` is `sqLe`.  Their correctness (`Frac.leSqrt_iff`,
`Frac.absLeSqrt_iff`) is the two rules above, transported along the exact
fraction identities.

One letter pass over the `n` reads of length `L` maintains, for each of the
four letters, `letterSum` (total count) and `letterSqSum` (total of squared
per-read counts).  `Varhat`, `Ustat` and `Xbar` are then integer expressions
(`Varhat_eq`, `Ustat_eq`, `Xbar_eq`).

Stage by stage, with the exact real-valued definition on the right:

| Stage | Exact decision | Equivalence |
|---|---|---|
| `(V)` at exponent `v` | `varOK v g r a` per letter, `vConjOK` conjointly | `vConjOK_iff` : `Vconj v g r` |
| `(U')` | `uOK r` | `uOK_iff` : `Udecide r` |
| `(UM)` | `umOK u g r a` per letter, `umConjOK` conjointly | `umConjOK_iff` : `UMconj u g r` |
| `(BND)` | `bndOK u g r s a b` per coordinate, `bndConjOK` conjointly | `bndConjOK_iff` : `BNDconj u hL g r` |
| `(Q)` | `groupOK u r j` per group, `qConjOK` | `qConjOK_iff` : `Qconj u r` |
| primitivity | `primOK g` (trial division, no period `H < L` dividing `L`) | `primOK_iff` : `PopulationReduction.IsPrimitive g` |
| `(S)` at `u+34` | `smallConjOK (u+34) g r` (`gateSmall`, `umSmallConjOK`, `smallLinOK` over `suppSmall`) | `smallConjOK_iff` : `SconjSmall hL hL2 (u+34) n g r` |

The assembled program is

```
psiOK u g r =
  gate L u n && primOK g && vConjOK (u+2) g r &&
    (if L <= 17 then smallConjOK (u+34) g r else true) &&
    (if 18 <= L then umConjOK u g r && bndConjOK u g r && qConjOK u r else true) &&
    uOK r
```

and `psiOK_iff` proves, for `2 <= n`, `0 < L`, `2 <= L`:

`psiOK u g r = true  <->  PsiUc u hL (fun r => SconjSmall hL hL2 (u+34) n g r) g r = true`,

which is exactly the guard of `PsiUc_accept_rotate_le_noS` (the `hS`-free
accept theorem for every `L >= 2`).  All stages of the guard as the guard
notes define them are covered; the small-`L` `SconjSmall` test is the
concrete `Psi_{L-1}` of `AssemblyP1/Noisy5BLGuardQ7.lean`.

## 2. Runtime

The cost model is the clean one: word-RAM with unit-cost word operations
(`AssemblyP1.CleanRAMMachine`), expressions costed by explicit operation
counts (`AssemblyP1.CleanLinearRuntime.costAlong`, `CleanWorkAccounting`),
and the word width `width n L = 16 * W n L` of `CleanRAMArithmetic`.

`AssemblyP1/Noisy5BLGuardCost.lean` defines the stage cost

```
stageCost n L u =
  4                                    -- gate
  + (L^2 + 2L + 4)                     -- primitivity trial division
  + (8(nL) + 8)                        -- shared letter pass ((V), (U'), (UM))
  + (16(nL) + 16L^2 + 8)                -- (BND): 16(L-1) products per read + lag table
  + (8u + 8)                           -- (Q): per-group sums + linear-time median
  + (if L <= 17 then 200(nL) + 4 else 0) -- (S): two (L-1)-windows per read + support
  + 8 + L                              -- (U') comparison, reading g
guardCost n L u = if gate L u n then stageCost n L u else 4 + L
```

Each summand is a deliberate accounting estimate of the corresponding stage's
primitive operations (constants are loose, as in `CleanLinearRuntime`); the
estimates are not proved against `psiOK`, and the `(Q)` charge `8u + 8` is
even below `G_Q = 6u + 25` for `u <= 8` (see the review
[lean-506-guard-q8-review-506.md](lean-506-guard-q8-review-506.md) Section 3).
The gate short-circuits: below it only the candidate is read (`4 + L`).

**Theorem (`guardCost_le`).** For every `n >= 1`, `L >= 2`, `u >= 3`,

`guardCost n L u <= 1024 * (n * L) + L + 64`

word operations, independently of the reads and of the candidate `g` (the
bound holds for every `g : DNARead L`, hence for every candidate with
`|g| <= U` that the guard is given).  The proof uses only the gate facts
`L <= n`, `u <= n` and the trivial `n <= nL`, `L <= nL`, `L^2 <= nL`
(`stageCost_le`); below the gate the bound is `4 + L <= 1024(nL) + L + 64`.

**What remains for E43.** The cost function is a model-level accounting, not
an operational refinement: there is no `CleanRAMMachine.Code` program for
`psiOK` with a `Runs` derivation `Runs prog s t k` and `k <= guardCost`,
nor a proof that the final register holds `psiOK`.  The exact decisions are
noncomputable Lean functions over real-valued definitions; extracting an
instruction sequence from them (and proving its cost) is the remaining
work.  All stages remain in that sense; the decision itself is complete.

E43 stays OPEN: no `CleanRAMMachine.Code` program with a `Runs` derivation
computing the guard is in the repository, so the `O(nL)` runtime is not yet
operationally refined.

## 3. Word size

The clean model uses `W n L = Nat.log 2 (n * L + L + 2) + 8` and
`width n L = 16 * W n L` (`AssemblyP1.CleanTableCost`,
`AssemblyP1.CleanRAMArithmetic`).

* **Gate implies `W >= 35`** (`gate_facts`): `n >= 10^7 L (u + ceil(log2 L) + 3)`
  gives `n >= 6 * 10^7 L`, hence `nL + L + 2 >= 2^27` and `W >= 35`.
* **Thresholds** (`Thresholds_fit`, under `W >= 35`):
  `2^28 < 2^width`, `2^29 < 2^width`, `Lambda = 10^5 < 2^width`,
  `C_G = 10^6 < 2^width`, `10^7 < 2^width`.
* **Counters**: `n`, `L`, `u`, `nL`, `letterSum`, `letterSqSum`,
  `groupLetterSum`, `groupLetterSqSum`, `lagCount`, `countSmall`, `Bsmall`,
  `xiSum`, `fhatInt` are all at most a fixed power of `P = 2^W`
  (`gate_facts`, `letterSum_le`, `letterSqSum_le`, `groupLetterSum_le`,
  `groupLetterSqSum_le`, `lagCount_le`, `countSmall_le`, `Bsmall_le`,
  `xiSum_abs`, `fhatInt_abs`).
* **Cross products of every exact comparison** fit in one word: for a
  numerator `<= P^a`, denominator `<= P^b`, threshold numerator `<= P^c`,
  denominator `<= P^d` with `2a + d < 16` and `c + 2b < 16`, both
  `num^2 * t.den` and `t.num * den^2` are `< 2^width` (`sqLe_cross_fit`,
  `pw_pow_lt_width`).  The exponents per stage are `(6,3,6,2)` for `(V)`,
  `(5,2,3,1)` for `(UM)`, `(5,2,5,1)` for `(BND)`, `(7,3,5,1)` for `(Q)`,
  `(6,4,7,1)` for `(S)`, and `(5,5)` for `(U')`; the verifier checks
  `2a + d < 16` and `c + 2b < 16` for each.
* The small-`L` stage uses `59^16 <= 2^96` and `56^16 < 2^96` so that
  `59^(L-1)` and `2 * 56^(L-1)` fit `P^3` for `L <= 17` (`pow59_le_pw`).

Thus every counter and threshold the guard uses fits the word size assumed
by the clean model, including `2^28`, `2^29`, `Lambda = 10^5` and
`C_G = 10^6`.

## 4. Verification

Environment: `billy-dev`, Lean `v4.34.0`, `LEAN_NUM_THREADS=2`, one build at
a time.  `.lake` was copied from `/home/lubko/ap1-506/check` with `cp -a`
(the originals were not modified), so Mathlib was not built from source.

* `lake build --wfail AssemblyP1.Noisy5BLGuardExact` -- success.
* `lake build --wfail AssemblyP1.Noisy5BLGuardCost` -- success, 9367 jobs.
* `lake build --wfail AssemblyP1` -- success, 10051 jobs, no warnings, with
  the `#print axioms` block for the sixteen endpoints above; each reports
  only `[propext, Classical.choice, Quot.sound]`.
* `python3 docs/research/verify_506_guard_q8.py` -- `OK`.
* Forbidden-construct grep over both modules (`sorry`, `admit`, `axiom`,
  `native_decide`, `implemented_by`, `unsafe`): clean.
* `python3 docs/research/verify_506_m2_gap_map.py` -- `OK`.
* `python3 scripts/check-research-docs.py` -- passes.

## 5. Limitations

* **No independent review of this packet.** The label is PROVED-UNAUDITED,
  not PROVED-AUDITED.
* **E43 stays OPEN.** The cost function is not refined to a
  `CleanRAMMachine.Code` program with `Runs`; there is no instruction-level
  derivation, so the cost is a model-level bound, not an executed count.
* The per-stage constants are accounting choices (not verified upper
  bounds), as in `CleanLinearRuntime`; they are not measured or compiled.
* `psiOK_iff` assumes `2 <= n` (the guard's gate makes this automatic above
  the gate, but the equivalence is stated with the hypothesis).
* `(BND)` and `(UM)` are exact decisions for all `L`, matching `otherConj`,
  which includes them at `L >= 18` and `(UM)` at `L <= 17` only through the
  small test; the `Psi_long` variant (which adds `(UM)`/`(BND)` for
  `L <= 17`) is not the object formalized here.
* No soundness, no `(GUARD)`, no Theorem SG/SP, no lower bound and no
  milestone completion is claimed.  The finite verifier crosses exact
  arithmetic, it is not a proof.

## Ledger

- **Question.** Is the guard `Psi_U'` an `O(nL)` program in the repository's
  existing cost model, with an explicit constant and explicit word-size
  assumptions (gap-map E43)?
- **Result.** `psiOK` decides all stages of the guard exactly (including the
  small-`L` `SconjSmall` test) and is proved equal to the concrete `PsiUc`
  (`psiOK_iff`); its stage cost satisfies `guardCost <= 1024(nL) + L + 64`
  for all `n >= 1`, `L >= 2`, `u >= 3` (`guardCost_le`); every threshold and
  comparison intermediate fits the clean word width (`W >= 35` under the
  gate).  E43 stays OPEN because no `Runs`-level RAM program is proved.
- **Epistemic class.** Kernel-checked Lean (PROVED-UNAUDITED), plus exact
  finite computation.
- **Assumptions.** Exactly `epsilon = 1/20`; `L >= 2`, `u >= 3`, `n >= 1`;
  the gate for the word-size facts; the clean word-RAM model with
  `W = log2(nL+L+2)+8`, `width = 16W`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardExact.lean`,
  `AssemblyP1/Noisy5BLGuardCost.lean`; `lake build --wfail` for both modules
  and the root; the `#print axioms` block in `AssemblyP1.lean`;
  [verify_506_guard_q8.py](verify_506_guard_q8.py);
  [verify_506_m2_gap_map.py](verify_506_m2_gap_map.py);
  `scripts/check-research-docs.py`.
- **Failed approaches.** A direct `CleanRAMMachine.Code` program for the
  guard was not attempted within this packet: the guard's stages are
  real-valued filters over `Fin n -> DNARead L` with `sqrt`/`log` thresholds,
  so the exact integer reformulation had to come first.  A `4,000,000`
  heartbeat elaboration of one grouping proof was killed for memory; the
  proof was restructured with explicit exponent lemmas instead.
- **Recommended next packet.** Operational refinement: a `CleanRAMMachine`
  program for `psiOK` with a `Runs` derivation costing `<= guardCost`, on
  the same input encoding as the clean pipeline; then E43 could be marked
  PROVED-UNAUDITED.  Independent Lean review of both modules.
- **Branch and commit.** `research/506-s50-leanq8-20261215`, based on
  `origin/optimal-noisy` (`7548f761`).
