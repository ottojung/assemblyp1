# `X10'` rest repair and an `E_16^c` witness in `U ∩ H_SING16` (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note: repair of one audited claim plus an exact finite witness and a targeted finite search; not Lean-checked; no milestone completion, no general lower bound, no claim about `L >= 400` beyond the exact negative instance recorded.** Session 50, 2026-12-14, branch `research/506-s50-x10restfix-20261214`, based on `origin/research/506-s50-x10restaudit-20261214` at `15fe3196` with `origin/optimal-noisy` (`780d3273`) merged in.

This packet repairs [x10-rest-506.md](x10-rest-506.md) after its independent audit [x10-rest-audit-506.md](x10-rest-audit-506.md), and then reopens the exact question the audit left open: is `U ∩ H_SING16 ∩ E_16^c` nonempty? It is, already at `L = 33` (Theorem 2 below).

## Controlling scope

Exactly `eps = 1/20` symmetric substitution ([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), owner directive 2026-12-08): primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. This packet works at the `X10'` slice `h = L` (`B = L`). No other noise rate is considered.

## 0. Setting and imported definitions

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `M = K^{-1}` (`M(a,a) = 59/56`, `M(a,b) = -1/56`), `u >= 3` an integer, and `C_506`, `H_10`, `N*`, Definition P and Definition V are as in [composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2, 3.2 (imported audited). `[S]` is the rotation class. At `B = L` and `h = L`, `C_506(L) = H_10(L)` is the set of primitive length-`L` words and the own-length `L`-spectrum fibre is a singleton (I-SPEC).

For `k >= 9`, `H^(k) = {S in H_10 : the L cyclic k-windows of S are pairwise distinct}`, `k*(S) = min{k >= 9 : S in H^(k)}`, `E_k` is the order-`k` Eulerian class of [x10-t16-506.md](x10-t16-506.md) Section 2, and (definitions of [x10-decoder-half-506.md](x10-decoder-half-506.md) Section 2, imported audited)

```
T_16 = {S in RES \ H_R1 : k*(S) >= 16},
A    = (H_V u H_ACAG^bal) u A_dag u H_R1,
P    = {k* >= 16} cap (NP1-home \ A),
U    = {k* >= 16} cap (SUPERLIN \ [NP1-home u A]),
SING = {some letter has multiplicity 1},  SUPERLIN = SING u C2odd u C3neq u REFL,
```

and `H_SING16 := SING ∩ H^(16)`. Since `U` requires `k* >= 16` while `H^(16)` forces `k* <= 16`, `U ∩ H_SING16 = {k* = 16} ∩ SING ∩ SUPERLIN \ [NP1-home u A]`. At `B = L` and `L < 400` the classes `H_V` (needs `L >= 100`), `H_ACAG^bal` (needs `L >= 1600`), `A_dag` (defined `400 <= L <= 4^9`) and `NP1-home` (defined `L >= 2000`) are vacuous, so there `A = H_R1` exactly; at `L >= 400` the class `A_dag` is live and must be checked.

Companion finite verifier: [verify_506_x10_rest_fix.py](verify_506_x10_rest_fix.py) (standard library and `fractions.Fraction` only; exact integer/`Fraction` arithmetic; no randomness; no floating point in any decision or printed value; 64 recorded checks).

## 1. Repair of `x10-rest-506.md` after the audit

The audit found that the witness `S = C A^15 D A^15` (`L = 32`) is **in** `E_16`, not in `E_16^c`: its `G_16` has one branch vertex `A^15` with `indeg = outdeg = 2`, and the two linear orders of the two excursions are rotations of one Eulerian circuit. I re-verified this exactly (verifier block [R]):

* BEST theorem: `prod_e mult(e)! = 1` (all 16-windows distinct, hence all edges distinct), `prod_v (outdeg(v)-1)! = 1`, and the directed arborescence count by the Matrix-Tree theorem is `t_w = 1`; hence `Phi_16(S) = 1`.
* Brute-force enumeration of Eulerian circuits up to rotation gives exactly `1`.
* Therefore `S in E_16`, and Lemma 2.2 of [x10-remainder-506.md](x10-remainder-506.md) (Section 2) applies with `m = 1` copy of one excursion plus the other excursion, predicting uniqueness.

[x10-rest-506.md](x10-rest-506.md) is repaired accordingly: a dated notice at its top withdraws the `E_16^c` claim; Lemma 1.1 item 4 and Theorem 1 are restated as `S in U ∩ H_SING16 ∩ E_16` (so `U ∩ H_SING16` is nonempty at `L = 32`); the sentence asserting that Lemma 2.2 does not apply is deleted; and the unsupported clause "certifies the part of `U \ E_16` inside `H^(16)`" is withdrawn. The audit's FAIL verdict remains visible in [x10-rest-audit-506.md](x10-rest-audit-506.md), which gains a dated repair record without editing its verdicts.

## 2. An exact `E_16^c` witness in `U ∩ H_SING16` at `L = 33`

**Witness.** `W33 = C A^15 G A^16`, length `L = 33`, read cyclically (counts `A = 31`, `C = 1`, `G = 1`).

**Lemma 2.1 (properties of `W33`; proved here, verified exactly).**

1. `W33` is primitive. (`33` has divisors `1, 3, 11`; `C` at position `0` and `G` at position `16` contradict periods `3` and `11`, and period `1` is impossible.)
2. `W33` is `SING`: `C` and `G` each have multiplicity `1`.
3. `k*(W33) = 16`: all `33` cyclic 16-windows are distinct (`H^(16)`), while the 15-window `A^15` occurs at positions `1`, `17`, `18` (`H^(15)` fails).
4. `W33 notin H_R1`: on `G_9(D_9(W33))` the 8-mer `A^8` has the two non-loop out-edges `A^8 C` and `A^8 G` (besides the loop `A^8 A`), so `R1mult` fails.
5. `Phi_16(W33) = 2`, so `W33 in E_16^c`: `G_16(D_16(W33))` has exactly one branch vertex `A^15`, with `indeg = outdeg = 3` (out-edges followed by `A`, `C`, `G`; in-edges preceded by `A`, `C`, `G`), and every other vertex has `indeg = outdeg = 1`. Hence `t_w = 1` (each non-root vertex has a forced out-edge and the forced paths reach `A^15`) and `prod_v (outdeg(v)-1)! = 2! = 2`; BEST gives `Phi_16 = 2`, and brute-force circuit enumeration agrees.
6. `W33 notin A`: at `L = 33`, `H_V`, `H_ACAG^bal`, `A_dag` and `NP1-home` are vacuous by their imported scopes, so `A = H_R1`; item 4 gives `W33 notin A`. Also `W33 in SUPERLIN` via `SING`, and `k* = 16 >= 16`, so `W33 in U`.

**Theorem 2 (witness; proved here).** `W33 = C A^15 G A^16` lies in `U ∩ H_SING16 ∩ E_16^c`. In particular `U ∩ H_SING16 ∩ E_16^c` is **nonempty**, and the possible inclusion `H_SING16 ∩ U ⊆ E_16` is **false**.

*Proof.* Items 1-6 of Lemma 2.1; `H_SING16` is item 2 plus item 3. `[]`

**On Lemma 2.2 as a route to the inclusion.** Lemma 2.2 proves `E_16` membership when the `u`-excursions consist of `m >= 1` copies of one block plus at most one other block. `W33` has three excursions at `A^15` and `Phi_16 = 2`, so its excursions are not of that form; Lemma 2.2 cannot establish `H_SING16 ∩ U ⊆ E_16`, and that inclusion is in fact refuted by Theorem 2.

**Scope.** `L = 33 < 400` lies in the range covered by `SHORT` (tag 10) in the composition. Theorem 2 is a statement about the imported definitions, not a closure of O4/O5 at `L >= 400`.

## 3. Targeted search at `L = 17..64`

The search is targeted, not a complete census over the four-letter alphabet; the following families are checked exactly by [verify_506_x10_rest_fix.py](verify_506_x10_rest_fix.py).

* **`A`-run family `A^p X A^q Y A^r`, `X, Y in {C,G,T}`, `p+q+r = L-2` (at most two non-`A` letters).** Exhaustive for every `L = 17..32`: no witness of `U ∩ H_SING16 ∩ E_16^c` (every candidate is checked for primitivity, `H^(16)`, `k* = 16`, `H_R1` and exact `Phi_16`). At `L = 33` the family contains `W33` (Theorem 2).
* **Three-`A^15` family `(A^15 f_1 A^b_1)(A^15 f_2 A^b_2)(A^15 f_3 A^b_3)` with `b_1+b_2+b_3 <= 3` and `{f_1,f_2,f_3} = {C,G,T}`.** Exact census: witnesses at `L = 48` and `L = 49`; none at `L = 50` or `L = 51`.

Other families (periodic hubs, more than two non-`A` letters, general four-letter words) were not exhausted. The finite results above are evidence for the listed families only.

## 4. Structured families at `L >= 400`: an exact obstruction, no witness

For `L >= 400` the class `A_dag` is live. The natural scaled family is built from a binary de Bruijn cycle of order `9` over `{C,G}`: take three disjoint arcs `B_1, B_2, B_3` of `128` letters ending in `C, G, T`, insert `D` once, and set

```
W435 = A^15 C B_1 A^15 G B_2 A^15 T B_3,    L = 435.
```

**Lemma 4.1 (verified exactly).** `W435` is primitive, `SING` (`D` occurs once), `H^(16)`, `k* = 16`, `notin H_R1`, has the single branch vertex `A^15` with `indeg = outdeg = 3`, and `t_w = 1`; hence `Phi_16(W435) = 2` and `W435 in E_16^c`.

**But `W435` is not in `U` at `L = 435`.** The 9-mer `AAAAACCCC` occurs exactly once and its exact false-match weight is

```
W(AAAAACCCC) = 350267247782597 / 10077696000000000 = 0.034756... <= 1/20,
```

so `W435 in A_dag`; since `A_dag` is a summand of `A`, `W435 in A`, hence `W435 notin U`. (The other `A` summands are handled exactly: `notin H_R1` implies `notin H_V`; `W435` contains `D` and `T`, so it is not of the `H_ACAG^bal` form; `NP1-home` is vacuous at `L = 435 < 2000`.)

So this family produces `E_16^c` words but no `U` word at `L >= 400`. **No `L >= 400` witness of `U ∩ H_SING16 ∩ E_16^c` was found**, and no proof that this set is empty at `L >= 400` is given: `U ∩ H_SING16 ∩ E_16^c` at `L >= 400` remains **OPEN**.

## 5. Finite verifier

`python3 docs/research/verify_506_x10_rest_fix.py` (64 exact checks): block [A] channel constants `K M = I` at `eps = 1/20`; block [R] the repair of `S = C A^15 D A^15` (`Phi_16 = 1` by BEST and brute force, `S in E_16`, `S in U ∩ H_SING16`); block [S] the `A`-run family for `L = 17..32` (no witness), the explicit `W33` witness (all memberships, BEST `= 2`, brute force `= 2`, `E_16^c`), and the three-`A^15` family census at `L = 48..51`; block [L400] the `W435` family (all memberships except `A_dag`, exact `W(AAAAACCCC) <= 1/20` and hence `A_dag`). Recorded output: all checks pass.

## 6. Honesty: proved vs checked, failed approaches

**Proved (analytical, modulo imported audited definitions and the exact BEST/Matrix-Tree identity):** Theorem 2 (`W33 in U ∩ H_SING16 ∩ E_16^c`); the repaired statement `S in U ∩ H_SING16 ∩ E_16`; the refutation of `H_SING16 ∩ U ⊆ E_16`.

**Checked (finite evidence, exact verifier):** every membership, letter count, window-distinctness and Eulerian circuit count quoted above, over exact integers/`Fraction`s: `Phi_16(S) = 1`, `Phi_16(W33) = 2`, the `L = 17..32` family census, the `L = 48..51` family census, and the `W435` properties including `W(AAAAACCCC)`. These are finite computations, not general proofs.

**Not proved / open:** whether `U ∩ H_SING16 ∩ E_16^c` is nonempty for `L >= 400`; `P \ E_16`; `T_16 \ E_16`; full `(P-sound)` for `B > L`. I claim none of these.

**Failed approaches / ruled-out routes (not repeated):** `Phi_16 >= 2` from two non-cyclically-equal excursions (refuted by the audit; the two orders are rotations); a proof of `H_SING16 ∩ U ⊆ E_16` via Lemma 2.2 (refuted by Theorem 2, since `W33` has three distinct excursions); naive `A`-rich families at `L >= 400` (they land in `A_dag`, as `W435` does). These are finite or method-level statements, not lower bounds.

## Ledger

- **Question.** For #506 milestone 2 at exactly `eps = 1/20`, gap-map leaves O4/O5: repair the audited `E_16^c` claim of [x10-rest-506.md](x10-rest-506.md), then decide whether `U ∩ H_SING16 ∩ E_16^c` is nonempty (witness) or whether `H_SING16 ∩ U ⊆ E_16`.
- **Result.** The repair is applied: `S = C A^15 D A^15` has `Phi_16(S) = 1` (BEST and brute force), so it lies in `U ∩ H_SING16 ∩ E_16`; the `E_16^c` claim and the "certifies `U \ E_16` inside `H^(16)`" clause are withdrawn. The inclusion `H_SING16 ∩ U ⊆ E_16` is **false**: `W33 = C A^15 G A^16` (`L = 33`) lies in `U ∩ H_SING16 ∩ E_16^c` with `Phi_16(W33) = 2` (BEST and brute force). The targeted `A`-run family has no witness for `L = 17..32`. At `L >= 400` no witness was found: the scaled `W435` family is in `A_dag` (exact `W(AAAAACCCC) = 350267247782597/10077696000000000 <= 1/20`), hence not in `U`.
- **Epistemic class.** Analytical research note plus exact finite verification: Theorem 2 proved here from the definitions and the exact BEST/Matrix-Tree identity; all quoted counts verified exactly. Not Lean-checked. No milestone completion, no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `h = L` (`B = L`) slice; imported audited definitions of [x10-decoder-half-506.md](x10-decoder-half-506.md), [x10-t16-506.md](x10-t16-506.md), [x10-remainder-506.md](x10-remainder-506.md) and the repaired statements of [x10-rest-506.md](x10-rest-506.md) / [x10-rest-audit-506.md](x10-rest-audit-506.md).
- **Evidence.** Sections 1-4 and [verify_506_x10_rest_fix.py](verify_506_x10_rest_fix.py) (64 recorded checks, all passing); the repaired [verify_506_x10_rest.py](verify_506_x10_rest.py) (41 recorded checks); the audit [verify_506_x10_rest_audit.py](verify_506_x10_rest_audit.py) (47 recorded checks, one deliberate FAIL of the withdrawn claim).
- **Failed approaches.** `Phi_16 >= 2` from non-cyclically-equal excursions; Lemma 2.2 as a proof of `H_SING16 ∩ U ⊆ E_16`; `A`-rich scaled families at `L >= 400` (`A_dag`).
- **Recommended next packet.** (a) Settle `U ∩ H_SING16 ∩ E_16^c` at `L >= 400`: a structured family outside `A_dag`, or a proof that `H_SING16 ∩ U ⊆ A_dag` there. (b) `P \ E_16` slice `(P-sound)`. (c) `T_16 \ E_16` outside the C1/C2/CL families.
- **Branch and commit.** `research/506-s50-x10restfix-20261214`, based on `origin/research/506-s50-x10restaudit-20261214` at `15fe3196` with `origin/optimal-noisy` (`780d3273`) merged in; signed commits per AGENTS.md, pushed to `origin`.
