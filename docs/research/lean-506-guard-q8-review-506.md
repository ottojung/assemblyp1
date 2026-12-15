# Independent review of the exact guard program and its stage-cost bound (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **PASS with repairs R1-R3 (documentation only).** Session 50,
2026-12-15, review branch `research/506-s50-leanq8chk-20261215`, based on
`origin/research/506-s50-leanq8-20261215` (`a14eebfd`) merged with
`origin/optimal-noisy` (`4ddf082e`). The reviewed source commit is
`a14eebfd`: the modules `AssemblyP1/Noisy5BLGuardExact.lean` and
`AssemblyP1/Noisy5BLGuardCost.lean`, the note
[lean-506-guard-q8-506.md](lean-506-guard-q8-506.md), the finite verifier
[verify_506_guard_q8.py](verify_506_guard_q8.py), the sixteen `#print axioms`
entries in `AssemblyP1.lean`, and gap-map entry E43. Exactly
`epsilon = 1/20`; no other noise rate is considered. No milestone completion,
`(GUARD)`, Theorem SG/SP, runtime theorem or general lower bound is claimed or
implied, and E43 remains OPEN.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506;
exactly `eps = 1/20`; `h >= L >= 2`; estimator gets neither `h` nor `B`;
uniform-in-`B` sample target; `O(nL)` worst-case word-RAM). This review changes
no goal: every mathematical statement cited here is either kernel-checked in
the reviewed modules or an exact finite computation.

Independent checker: [verify_506_guard_q8_review.py](verify_506_guard_q8_review.py)
(standard library only, exact `int`/`fractions.Fraction`; written independently
of the author's `verify_506_guard_q8.py`; it checks the arithmetic claims of
this review, not the proofs).

## Verdicts

| Packet check | Verdict | Evidence |
|---|---|---|
| (1) Build both new modules and the root with `lake build --wfail`; no forbidden constructs; `#print axioms` on every new endpoint | **PASS** | Section 1: `Noisy5BLGuardExact`, 9166 jobs (214 s); `Noisy5BLGuardCost`, 9367 jobs (226 s); `AssemblyP1`, 10051 jobs; no warnings, no `sorryAx`. The sixteen registered endpoints all report `[propext, Classical.choice, Quot.sound]`. Comment-stripped scan: no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque`, `extern`. |
| (2) `psiOK` matches the mathematical guard stage by stage; `psiOK_iff` connects to the `PsiUc` of the accept theorem, not a look-alike | **PASS** | Section 2: eight stages compared one by one with the Q5-Q7 definitions (gate, primitivity, `(V)` at `u+2`, `(S)` at `u+34`, `(UM)`, `(BND)`, `(Q)`, `(U')`). The right-hand side of `psiOK_iff` is literally `PsiUc u hL (fun r => SconjSmall hL hL2 (u + 34) n g r) g r`, the same term as in `PsiUc_accept_rotate_le_noS`. No mismatch found. |
| (3) `guardCost` is a faithful count of `psiOK`'s work; hypotheses non-vacuous; word-size facts proved | **PASS with repairs R2-R3** | Section 3: `guardCost_le` is proved, the hypotheses are satisfiable, and the word fits are proved from the gate (`gate_facts`, `sqLe_cross_fit`, the six `*Fit` theorems). But `guardCost` is a free-standing formula with no theorem linking it to `psiOK`'s evaluation, and the `(Q)` charge `8u+8` is below `G_Q = 6u+25` for `u <= 8`; the per-stage "upper bound" wording is repaired (R2). The operational `Runs` refinement is entirely absent. |
| (4) E43 correctly left OPEN; the note does not overstate; nothing else upgraded | **PASS** | Section 4: the packet diff changes only E43's `NOTE`/`STATUS`, label still `OPEN`, and the quoted status says so verbatim. This review adds an `AUDIT`/`AUDIT-STATUS` to E43 keeping the label OPEN. No other gap-map entry is touched. |

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R3
(documentation only; applied on this review branch). `psiOK` is proved to
decide the concrete `PsiUc` of `PsiUc_accept_rotate_le_noS`; `guardCost_le` is a
proved arithmetic envelope of a model-level accounting with no `Runs`
refinement, so E43 stays OPEN.

## 1. Builds and axioms (check 1)

Independent rerun on `billy-dev` (Lean `v4.34.0`, `LEAN_NUM_THREADS=2`, one
build at a time, memory well under 6 GB). The worktree's `.lake/packages` and
`.lake/build` were copied from `/home/lubko/ap1-506/check` with `cp -a` (the
originals were not modified), so Mathlib was not built from source.

* `lake build --wfail AssemblyP1.Noisy5BLGuardExact` -- success,
  `Built AssemblyP1.Noisy5BLGuardExact (214s)`, 9166 jobs, no warnings.
* `lake build --wfail AssemblyP1.Noisy5BLGuardCost` -- success,
  `Built AssemblyP1.Noisy5BLGuardCost (226s)`, 9367 jobs, no warnings.
* `lake build --wfail AssemblyP1` -- `Build completed successfully
  (10051 jobs)`, zero `warning:`/`error:` lines and zero `sorryAx` in the log.

The root build prints the sixteen new `#print axioms` reports
(`AssemblyP1.lean:1965-1980`): `psiOK_iff`, `vConjOK_iff`, `uOK_iff`,
`umConjOK_iff`, `bndConjOK_iff`, `qConjOK_iff`, `smallConjOK_iff`,
`primOK_iff`, `guardCost_le`, `varFit`, `umFit`, `bndFit`, `qFit`, `smallFit`,
`uFit`, `Thresholds_fit`. Every report is exactly
`[propext, Classical.choice, Quot.sound]`; none contains `sorryAx`.

A comment-stripped scan of both modules finds no `sorry`, `admit`, `axiom`,
`native_decide`, `implemented_by`, `unsafe`, `opaque` or `extern`. The six
`set_option maxHeartbeats` uses only raise the elaboration limit; they do not
hide a failed proof, since the build is kernel-checked.

## 2. Exactness of the stages (check 2)

`psiOK` is compared with `PsiUc` through `PsiUc_eq_true`: `PsiUc` is
`PsiU (OtherFull u hL Sconj g) r` and `PsiU` is `decide (Other r) && Udecide r`,
so `PsiUc` accepts exactly when the gate, primitivity, `otherConj` and `U'`
all hold. Stage by stage:

| Stage | Guard definition | Exact decision | Match |
|---|---|---|---|
| gate | `gate L u n` in `OtherFull` | `gate L u n` | same term |
| primitivity | `primitiveOk g = true` | `primOK g` via `primOK_iff` : `IsPrimitive g` | trial division over every divisor `H < L`; `H = 0` is excluded by `L % 0 = L`, `H = 1` is a period only for constant `g`, and `IsPrimitive` is "no `H*q = L`, `q > 1`, `H`-periodic" |
| `(V)` | `Vconj (u+2) g r` | `vConjOK hn (u+2) g r` | `Varhat r a <= Va g a + tauV L n (u+2)`; `varDiff` and `tauVSq` are proved equal to `Varhat - Va` and `tauV^2` |
| `(S)` | `Sconj r` for `L <= 17` | `smallConjOK (u+34) g r` | `SconjSmall hL hL2 (u+34) n g r` = `gateSmall`, `UMsmall`, linear test over `suppSmall`; each part has its own iff (`smallConjOK_iff`) |
| `(UM)` | `UMconj u g r` for `18 <= L` | `umConjOK hn hL u g r` | absolute deviation from `lam5 * readFreq + 1/60` against `tauUM = sqrt(256(u+3)/(nL))` |
| `(BND)` | `BNDconj u hL g r` for `18 <= L` | `bndConjOK hn hL u g r` | `|xibar - lagRead (s+1) b a| <= tauB`, `tauB^2 = 64(u+4+ceilLog2(16L))/n` |
| `(Q)` | `Qconj u r` for `18 <= L` | `qConjOK hn u r` | `G_Q/2 + 1 <= #{j : Qhat_j <= 29L/300 + tauQ}`; groups are the consecutive balanced `qGroup`, `Qhat_j = groupQhat` |
| `(U')` | `Udecide r = true` | `uOK r` | `Ustat <= Theta`; `uOK` multiplies `180` and uses `Theta = 37L/180` (proved); `uOK_iff` assumes `2 <= n` |

The exponents are the ones of `otherConj` and of the accept theorem: `(V)` at
`u+2`, `(S)` at `u+34`, `(UM)`/`(BND)`/`(Q)` at `u`, gate at `u`. Empty `(Q)`
groups (possible for small `n`) have `Qhat = 0` and pass both sides; the proof
covers that case explicitly. The `(BND)` orientation `lagRead ... (s+1) b a`
matches the exact `lagCount ... (s+1) b a` by `rfl` (`lagRead_eq`).

The right-hand side of `psiOK_iff` is literally the guard used in
`PsiUc_accept_rotate_le_noS` (same `PsiUc`, same `SconjSmall (u+34)`), so this
is a connection to the accept theorem, not to a look-alike definition. I did
not re-audit the Q5-Q7 definitions themselves; that is the scope of the Q7
review.

No mismatch was found.

## 3. The cost bound and the word fits (check 3)

`guardCost n L u` is `stageCost n L u` above the gate and `4 + L` below it.
`guardCost_le` proves `guardCost n L u <= 1024 * (n * L) + L + 64` for
`n >= 1`, `L >= 2`, `u >= 3`. The hypotheses are satisfiable (the verifier
checks the smallest gate-satisfying input `n = 14 * 10^7`, `L = 2`, `u = 3`,
and that one read fewer fails the gate), so the statement is not vacuous. The
below-gate case is immediate. Above the gate, the proof uses `L <= n`, `u <= n`
(from the gate) and `n <= nL`, `L <= nL`, `L^2 <= nL`.

Word size. `W` is `AssemblyP1.CleanTableCost.wordBits` and `width` is
`AssemblyP1.CleanRAMArithmetic.width = 16 * W`, i.e. exactly
`W n L = Nat.log 2 (n * L + L + 2) + 8`. `gate_facts` proves from the gate
that `W >= 35`, `n`, `L`, `u`, `nL <= P = 2^W`, and `2^35 <= P`.
`Thresholds_fit` places `2^28`, `2^29`, `10^5`, `10^6`, `10^7` below
`2^width`; the six `*Fit` theorems bound every numerator, denominator and
cross product of the exact comparisons by `P^a`, then `sqLe_cross_fit` and
`pw_pow_lt_width` give both products `< 2^width`. The exponent pairs all
satisfy `2a+d < 16` and `c+2b < 16`. These are proved facts under the gate,
not assumptions.

What is *not* established: `guardCost` is a free-standing formula. No theorem
relates it to the evaluation of `psiOK`; there is no `CleanRAMMachine.Code`
program for the guard, no `Runs` derivation, no register-level input encoding,
and no proof that a final register holds `psiOK`. The per-stage charges are
accounting estimates argued in prose, and at least one is provably short:

* `(Q)`: `stageCost` charges `8u+8`, but `qConjOK` evaluates `groupOK` on all
  `G_Q = 6u+25` groups and then selects a median of `G_Q` values. For
  `u = 3`, `G_Q = 43 > 32 = 8u+8`; the charge is below `G_Q` for every
  `u <= 8` (verifier [C]). A valid charge would be e.g. `16u+64`.
* `(BND)`: the charge `16(nL) + 16L^2 + 8` counts one product per read and
  coordinate, but each `xiInt` also does two `mInt` lookups and each exact
  comparison does several word multiplications; the constant is optimistic.
* The letter pass `8nL` must also absorb the per-group accumulators and the
  `(V)`, `(UM)` comparisons; the note says so, but nothing proves it.

The shortfalls are `O(nL)` with constants far below `1024`, so the final
constant is not in danger; the point is that the decomposition, not just the
final inequality, is unverified. Distance to the operational refinement: the
entire `Runs` layer is missing. In the existing model
(`AssemblyP1.CleanRAMMachine`: `Code`, `Runs`, a word RAM with a fixed
instruction set) other parts of the clean pipeline do have `Runs`
derivations; for the guard nothing at that level exists, so the bound is a
statement about a function we defined, not about an executed program. E43
correctly remains OPEN.

## 4. Gap map (check 4)

The packet branch changes only E43 (and no tree line): `NOTE` moves from the
Q6 note to [lean-506-guard-q8-506.md](lean-506-guard-q8-506.md) §2. Runtime,
the label stays `OPEN`, and the `STATUS` quote is the note's verbatim
sentence that the `O(nL)` runtime is not yet operationally refined. The note
does not claim E43 closed, and no other entry is upgraded.

This review adds an `AUDIT`/`AUDIT-STATUS` to E43 (part of the review
deliverable, not a repair of the packet) with the label still `OPEN`.
`python3 docs/research/verify_506_m2_gap_map.py` prints
`OK: 796 gap-map checks passed` after the edit, and
`python3 scripts/check-research-docs.py` passes.

## 5. Repairs applied

* **R1** (documentation, Q8 note): the sentence introducing the endpoint table
  said every listed endpoint is registered with `#print axioms`. Only sixteen
  are; seven listed names (`le_sqrt_iff`, `abs_le_sqrt_iff`, `Frac.leSqrt_iff`,
  `Frac.absLeSqrt_iff`, `Varhat_eq`, `Ustat_eq`, `Xbar_eq`) are not registered.
  The sentence now lists the sixteen registered names and marks the others as
  module-checked only.
* **R2** (documentation, Q8 note): the per-stage charges are called accounting
  estimates rather than proved upper bounds, and the `(Q)` shortfall
  (`8u+8 < G_Q` for `u <= 8`) is named next to the cost table.
* **R3** (documentation, header of `Noisy5BLGuardCost.lean`): the stale bound
  `8192 * (n * L) + L + 32` is corrected to `1024 * (n * L) + L + 64`, the
  bound actually proved by `guardCost_le`.

No Lean proof was changed; the build stays clean after R3 (the module comment
change is rebuilt).

## Ledger

- **Question.** Is the guard `Psi_U'` of #506 milestone 3 an exact integer
  program deciding the same event as the concrete `PsiUc` of the accept
  theorem, and is its worst-case cost `O(nL)` with an explicit constant and
  explicit word-size assumptions (E43)?
- **Result.** Yes for the decision: `psiOK_iff` proves `psiOK` equals the
  concrete `PsiUc` stage by stage, with no mismatch. The cost bound
  `guardCost <= 1024(nL) + L + 64` is proved, and the word fits are proved
  under the gate. The cost function is a model-level accounting only: it is
  not linked to `psiOK`, the `(Q)` charge is below `G_Q` for `u <= 8`, and no
  `Runs` derivation exists. E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean (build verified here) plus exact
  finite arithmetic; the cost-faithfulness claim is not proved.
- **Assumptions.** Exactly `epsilon = 1/20`; `n >= 1`, `L >= 2`, `u >= 3`;
  the gate for the word-size facts; the clean word-RAM model with
  `W = log2(nL+L+2)+8`, `width = 16W`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardExact.lean`,
  `AssemblyP1/Noisy5BLGuardCost.lean`; the builds and `#print axioms` block
  above; [verify_506_guard_q8.py](verify_506_guard_q8.py);
  [verify_506_guard_q8_review.py](verify_506_guard_q8_review.py) (`OK`);
  `verify_506_m2_gap_map.py` (`OK`); `scripts/check-research-docs.py`.
- **Failed approaches.** No independent `Runs`-level guard program was
  attempted here; the gap between a Bool function over real-valued
  definitions and a `Code` program is the remaining work, not a hidden step.
- **Recommended next packet.** Operational refinement of `psiOK`: a
  `CleanRAMMachine.Code` program with a `Runs` derivation whose step count is
  bounded by a corrected stage cost (at least `16u+64` for `(Q)`, with the
  `(BND)` lookups counted), then E43 can be reconsidered. Independent review
  of the exact-decision module is done here; the Q5-Q7 mathematical
  definitions remain covered by the Q7 review.
- **Branch and commit.** `research/506-s50-leanq8chk-20261215`, based on
  `origin/research/506-s50-leanq8-20261215` (`a14eebfd`) merged with
  `origin/optimal-noisy` (`4ddf082e`).

Overall for merge into `optimal-noisy`: **PASS with repairs**
