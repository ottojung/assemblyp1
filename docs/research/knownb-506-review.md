# Independent audit: knownb-506.md (the `B`-known variant of M2, #506)

**Date:** 2026-12-23
**Branch:** `research/506-s51-knownbaudit-20261223`
**Base:** `origin/research/506-s51-knownb-20261223` (target `0c8de747`), merged with `origin/optimal-noisy` before push
**Audit target:** [knownb-506.md](knownb-506.md) and [verify_506_knownb.py](verify_506_knownb.py) at `0c8de7477d53a6490dba6604f4e52a2fa9b194a7`
**Scope lock:** exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B` (the audited note is the `B`-known sub-variant, where `B` is an input); target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rate, no general lower bound, no milestone-2 completion claim.

## Method

I re-derived the note from the definitions rather than from its prose: Definition P and Definition V in [composition3-promise-506.md](composition3-promise-506.md) §3.2, `X2'`-`X5` (§X2'-§X5), the `B`-known reduction of Proposition R in [m2-plugin-506.md](m2-plugin-506.md) §5 with its audit [m2-plugin-506-review.md](m2-plugin-506-review.md) (`R-M2PL-1..6`), the shared-verify composition [shared-verify-composition-506.md](shared-verify-composition-506.md) §3-§4, the short-read composition [short-read-shared-verify-506.md](short-read-shared-verify-506.md) §5, the operational model of [clean-operational-minimax-506.md](clean-operational-minimax-506.md), and the merged labels of [m2-gap-map-506.md](m2-gap-map-506.md) entries `E04`-`E10`, `E13`-`E23`, `E26`-`E32`, `E40`-`E43`.

I then tried to break each claim: the `k` accounting of the selector, the `B = L` boundary, the `h > L` half of `(P-sound)`, the constant envelope, the `C = 3` obstruction, the confidence encoding, and the `R4` part of the finite sweep. I reran the target verifier and wrote an independent one, [verify_506_knownb_audit.py](verify_506_knownb_audit.py) (standard library only, no shared code), which checks the finite claims by different algorithms (binary-search `K`, fourth-root search `K4`, an exact sweep of every `B`).

The audit branch is merged with `origin/optimal-noisy`; the only content newer than the target's base `a1e7b5a1` is the O7 `klbound` NOTE and its `AUDIT-STATUS` (O7 stays OPEN), so no status cited by `knownb-506.md` changes in the merge.

## 0. Verdicts

| Item | Verdict |
|---|---|
| 1. `B`-known `O(nL)` selector design (call counting, `B_hat = B`, no hidden exponential step) | **PASS with repairs** `R-KNB-1`, `R-KNB-2`, `R-KNB-3` |
| 2. Exactness/completeness of the `X7'`-`X10'` dependency list and its statuses | **PASS with repairs** `R-KNB-4` |
| 3. Honesty of the constant table and the `C` claim (no `C = 3` from branch composition) | **PASS with repairs** `R-KNB-5`, `R-KNB-6`, `R-KNB-7` |
| 4. No milestone-2 completion claim, exactly `epsilon = 1/20`, no new axiom/sorry/admit | **PASS** |
| 5. Verifier pinned and non-vacuous, plus an independent audit verifier | **PASS with repairs** `R-KNB-8` |

No item FAILs. The mathematical design and the dependency reconciliation are correct; the repairs are about exactness of the schedule description, of the constant justification, and of two verifier claims.

## 1. Selector design and runtime

**What is correct (re-derived).**

* The selector is `X3'` applied to the `B`-known schedule. With `k` scheduled branches, `s = ceil(log2(k+1))`, `u = ti+s`, the union bound is `(k+1) 2^-u <= 2^-t` (`X2'(b)`), the yardstick conversion is `N*(B,L,2^-u) <= 5^{ceil((u-t)/2)} N*(B,L,delta)` (`X2'(c)`), the read counts are `N_q <= c_q 5^{ceil((u-t)/2)} N*` and `C_0,q N*(2^-u) <= n`, and the guards `n >= L`, `n >= t` follow from `X5(2)` for `B > L` and `X5(3)` for `B = L`. Hence `C(F) = max{10^8, 5^{ceil((1+s)/2)} c_q, 5^{ceil((1+s)/2)} C_0,q for every q in F}` is the right bookkeeping; `10^8 = 1/c_=` is exactly the `B = L` guard term. Theorem 2's arithmetic is correct.
* `B_hat = B` is justified: `B` is an input, so there is no search; admissibility only needs `n >= N*(B,L,delta)`, which is the promise. Proposition R item (a) is indeed trivial with `N~ = N*`, `K = 1`, and `X5(5)`/`O8` is not needed. `X1'` and the `B = L` gate are not needed either (the `c_q` of each branch already bounds its read count at `B = L` through `X5(4)`).
* No hidden exponential step: `A_B` computes no `U`, `K`, `K4` or `B_hat`. The optional pruning variant computes `K`; the merged [composition3-promise-506.md](composition3-promise-506.md) §2.4 (line 185) records binary search over `O(L)`-bit integers in `O(L^2)` word operations, which is `O(nL)` for `n >= L`. The linear scan in the verifier's `K_of` is a finite test at `L <= 40`, not the algorithm.
* The `R4` gate: replacing `B >= K4` by `B >= 64K` never skips an inhabited `R4` (if `B >= K4` then `B >= 64K`), though it may schedule `R4` when `B in [64K, K4)`. That is the direction the note needs; the original sentence was ambiguous and is repaired.

**What was not exact (repairs).**

* `R-KNB-1`. The literal `F` of §2.1 is the five families `out_6..out_10`, and Theorem 1's proof said `|F| <= 5`; but §4.2 uses the `SHORT` branch at `L < 400` (its constant is `2^4140`, not inside `1.4 x 10^13`) and the shared-verify instantiation has `k <= 9`. Every scheduled call must be counted: the actual instantiations are `k = 2` (`SHORT`+`G*`, `s = 2`) at `L < 400`, `k = 3` (`G*`,`B_R1*`,`B_gamma3`, `s = 2`) at `L >= 400`, `k <= 5` (`s <= 3`) for the conditional one-branch-per-regime family, and `k <= 9` (`s = 4`) for the shared-verify family. All are `<= 16`. I made the instantiations explicit in §2.1, repaired `|F| <= 5` to the design cap in the proof of Theorem 1, and repaired the `R4` gate sentence of §2.3.
* `R-KNB-2`. The runtime claim `t := log2(1/delta)` with cost `O(min(t,n+1)) after saturation` is not justified for an arbitrary-precision real `delta`: deciding whether `t` is an integer can require all bits of `delta`. The merged operational model supplies `s_conf = ceil(log2(1/delta))` on a confidence tape instead. I added a paragraph: for a fixed-width `delta` the cost is `O(1)`; with `s_conf` one sets `ti = max(3,s_conf)` and no logarithm is computed, and since `2^{-s_conf} <= delta` and `N*` is monotone in `delta`, Theorem 2 goes through with `t` replaced by `s_conf`.
* `R-KNB-3`. The target `N_A <= C N*` is the integer-threshold form: the theorem gives error `<= delta` for every `n >= C N*`, hence `N_A <= ceil(C N*) <= (C+1) N*`. I added this convention to §1.2 (the `+1` is already carried in the short-read `2^4149`).

**Not verified here:** the branch statements themselves (`X7'`-`X10'` are open) and the `O(nL)` work clauses of the audited branches; both are imported at their audited scopes.

## 2. The `X7'`-`X10'` dependency list

**Statuses against the merged map (all correct).** `X7'` `E10` **OPEN**, `X8'` `E13` **OPEN**, `X9'` `E16` **OPEN**, `X10'` `E18` **OPEN** with `E23` **OPEN** (slice `(P-sound)` at `B = L`), `E22` **OPEN** (decoder remainder), `E43` **OPEN**; `X6'` `E09` **PROVED-AUDITED**; `X2'` `E04`, `X3'` `E05`, `X4` `E06`, `X5(1-4)` `E07`, `VERIFY_u` `E26` **PROVED-AUDITED**; the `X10'` guard `E20`, the `H_R1` slice `E19`/`E29` and the `(Q)` chain `E40`-`E42` are audited. I checked each against the entry text. The note does **not** claim `X8'` or `X9'` closed: §3.1 keeps all four OPEN, §5 lists them as remaining, and the ledger says none is proved.

**Exactness/completeness.** With `B` known, the four full-home-class obligations `X7'`(R3), `X8'`(R2), `X9'`(R1), `X10'`(R0) are necessary and sufficient over `C_506` (home classes partition `{h >= L}` by `X4`, and each regime is inhabited for some `B`), together with the proved interface `X2'`, `X3'`, `X4`, `X5(1-4)` and `VERIFY_u`. They subsume the shared-verify conditions on the `R2` band and the near-periodic bands (those classes lie inside `R2` and `R0` respectively), so nothing is missing there. `X1'`, `X5(5)`/`O8` are correctly not needed. `O7` is correctly listed as optional.

**What was not exact.**

* `R-KNB-4`. The `X10'` row said `(P-sound)` on the slice `B = L` "suffices for every `B` by monotonicity of `N*` in `B`". That is true for truths with `|S| = L`, but Definition P's `(P-sound)` quantifies over **every** truth `|S| <= B`. For `|S| > L` the slice argument does not apply; the missing half is the audited guard `E20` (`SG-ALL` from `SG-LONG` + `SG-2L`). The gap map's `O4` entry states exactly the needed fact: for a branch with `|g| = L` and `Psi_long`, the `B > L` clause is equivalent to the `B = L` slice clause plus the guard at `C_0 >= 25 x 2^200` (`2^205` for general `delta`). I repaired the row to "`(P-sound)` on the slice `B = L` for the `h = L` truths plus the `|S| > L` guard half (`E20`)", added `E18, E20, E22, E23` as entries, stated the slice-plus-guard equivalence in the bullet, and marked the subclass lists as representative rather than exhaustive. (Editorial: `X7'` is `O1`, not `O3`.)

## 3. Constants

**Arithmetic verified exactly.** `25 x 1.4e13 = 3.5e14`; `125 x 1.4e13 = 1.75e15 <= 2e15`; `5 x 2e12 = 1e13`; `5 x 215040000 = 1075200000 > 3`; `25 x 2^42 = 109951162777600 > 3`; `2^4149 = 2 x 2^4148` and `2^4149 > 25 x 2^4140` and `2^4149 > 125 x 2^4140`; `2^4149 > 2e15`; the minimum audited branch constant is `215040000` (`B_R1*`, `B*` in the shared-verify table); the dense constant is `2^42`. The `C = 3` claim is honest: the branch constants block it, no impossibility is claimed, and the guard obstruction is correctly labelled as not a proof of failure.

**What was not exact.**

* `R-KNB-5`. The sentence "the merged constant envelope `c_q, C_0,q <= 1.4 x 10^13`" is the shared-verify envelope of the branches that fit Theorem 4.6; it is not universal. The merged `ADM` branch has `c_q = 10^18` and `C_0 = 2^205` (registered only at `2^4149`), and `SHORT` has `c_q = 2^4140`. I qualified the sentence. The conditional table itself is a correct conditional (`c_q, C_0,q <= 1.4e13` is a named hypothesis).
* `R-KNB-6`. `2^4149` is the merged short-read composition's constant (from `N_A <= (2^4148+1) N*`), not a constant derived for `A_B` as literally scheduled. It is a valid upper bound once the `SHORT` branch is in the family: at `L < 400` the family `{SHORT, G*}` has `k = 2`, `s = 2`, so `25 x 2^4140 < 2^4149`. I stated this derivation. Similarly, the line "with the `V` branch alone ... constant `10^13`" is per-branch arithmetic for `H_V`, which is a proper subset of `R0`; I added the audited two-branch `C_BL = 3 x 10^14` (Corollary 4.5, conservative factor `125`) as the composition that actually exists.
* `R-KNB-7`. "To reach `C = 3` one would need `c_q, C_0,q <= 3/125`" is the `k <= 9` (`s = 4`) threshold; at `k = 5` (`s = 3`) the threshold is `3/25 = 0.12`. I made the `k`-dependence explicit. Both are far below every current branch.

## 4. Scope

**PASS.** The note considers exactly `epsilon = 1/20` (the only rate in the text; the verifier's `1/10` appears only as a `--mutate` control). It is a documentation note with a standard-library verifier: no Lean, hence no new `axiom`, `sorry` or `admit` (none occurs in the text). It explicitly says "Milestone 2 complete: **NO**", "no leaf upgraded", "no milestone completion", and the ledger says "Milestone 2 is not complete". The "one concrete `O(nL)` algorithm: YES" row is about the selector skeleton and is immediately qualified by the CONDITIONAL error row and by §3.3 ("the algorithm is therefore `O(nL)` but not yet proved to satisfy `N_A <= C N*` for all truths"). No lower bound is claimed. The `B`-known variant is a sub-variant of the length-blind milestone and the note does not present it as the milestone.

## 5. Verifier

**Target verifier rerun.** `python3 docs/research/verify_506_knownb.py` -> `OK: 16708 exact checks passed (knownb)` (pinned count reproduced), `--mutate` -> `OK: 12/12 semantic mutations caught`, about `0.05` s and `12` MB peak.

**Non-vacuity.** Every block executes real checks: `[A]` sweeps `h` and `B` and compares the table with an independently written predicate list; `[B]` checks `2^s >= k+1`, the `ti` inequalities and the factor tables; `[C]` checks the constant bookkeeping; `[D]` checks the guard inequalities; `[E]` checks the `1/20` channel exactly; `[F]` models a monotone yardstick. The mutation set touches every block and all mutations are caught. There is only one conditional skip (`K-1 >= ceil(6L/5)`), and it is the condition under which the assertion exists.

**Limits (repair `R-KNB-8`).** `[A]`'s brute-force `B` range stops at `Hcap = min(K4-1, K+30, 3000)`, while `R4` starts at `K4 >= 192`; so the `R4` nonemptiness is never compared with brute force, and the three `R4` boundary checks compare the closed form with itself. `[F]` checks the "largest admissible `B`" step of the m2-plugin reduction, not `A_B`'s `B_hat = B` (which is trivial). `[D]`'s `t` grid is sparse, though its inequalities are monotone in `t`. I narrowed the corresponding §6 sentences of the note; no target-verifier code was changed, so the pin `16708` is unchanged.

**Independent audit verifier.** [verify_506_knownb_audit.py](verify_506_knownb_audit.py): standard library only, no shared code with the target, `OK: 30544 exact audit checks passed (knownb)`, `15/15` audit mutations caught, about `9` s and `12` MB peak. It checks:

* `K` by binary search (pinned at `L = 40, 100, 300`: `116, 1423, 862666`) and `K4` by an exact fourth-root search; `5K >= 6L`, `K4 >= 64K`, `K < K4`, and the boundary conventions for `L = 2..300`;
* the exact `B`-nonemptiness set of all five home classes against the §2.3 table: every `B` in `[L, K]` is compared one by one, and `B in {K4-1, K4, K4+1}` covers the rest by the threshold definitions, for `L = 2..300`; the full `h` scan including `R4` is done for `L <= 20`; `R1` empty for `L <= 5` and `R2` empty at `L = 5` are checked;
* the selector arithmetic on a `120`-point rational grid `t = 21/7..140/7`, the exact union bound for integer `t = 3..30` and `k = 1..16`, and the factor tables;
* the constants (including that the envelope is not universal: `10^18` and `2^205` exceed it) and the exact `C = 3` failure;
* the exact `4 x 4` substitution channel (`K = (14/15) I + (1/60) J`, eigenvalue `14/15` with multiplicity three, determinant `(14/15)^3`) and monotone `B_hat` models with the `B^4` yardstick shape.

The audit verifier checks finite arithmetic and the exact threshold table; it does not re-prove the analytic selector argument (that is Theorem 2, re-derived above) and does not check the branch theorems.

## Repairs

* **`R-KNB-1`** (§2.1, §2.2, §2.3): instantiate `F` explicitly (`k = 2/3/5/9` in the four compositions), count every scheduled call, repair `|F| <= 5` to the `k <= 16` design cap, and state the `R4` gate `B >= 64K` in the correct direction.
* **`R-KNB-2`** (§2.1): confidence encoding; `s_conf = ceil(log2(1/delta))` or a fixed-width `delta`, no arbitrary-precision logarithm.
* **`R-KNB-3`** (§1.2): `N_A <= ceil(C N*) <= (C+1) N*`.
* **`R-KNB-4`** (§3.1): `X10'` needs slice `(P-sound)` **plus** the `|S| > L` guard `E20`; entries `E18, E20, E22, E23`; lists are representative; `O1` naming.
* **`R-KNB-5`** (§4.1): the `1.4 x 10^13` envelope is the shared-verify envelope of the fitting branches, not universal (`ADM` `10^18`/`2^205`, `SHORT` `2^4140`).
* **`R-KNB-6`** (§4.1, §4.2): `2^4149` is an imported upper bound, derived for the `{SHORT, G*}` family; the `10^13` line is per-branch for `H_V`, with the audited `C_BL = 3 x 10^14` recorded.
* **`R-KNB-7`** (§4.3): the `C = 3` per-branch threshold is `3/125` at `k <= 9` and `3/25` at `k = 5`.
* **`R-KNB-8`** (§6): `[A]`'s `R4`/brute-force claim narrowed, `[F]` labelled as the m2-plugin reduction rather than an `A_B` step; the independent audit verifier performs the exact sweep.

## Ledger

**Question.** Is the `B`-known note's `O(nL)` selector design correct (all scheduled calls counted, `B_hat = B`, no hidden exponential step), is its `X7'`-`X10'` dependency list exact and correctly labelled, is its constant table honest about `C = 3`, is it in scope, and is its verifier pinned and non-vacuous?

**Result.** Yes: overall **PASS with repairs** `R-KNB-1..8`. The selector argument (Theorem 2) and the runtime argument (Theorem 1) are correct, the four obligations are exactly `X7'`-`X10'` (all still OPEN) plus the proved interface, the `C = 3` obstruction is honestly stated, and no milestone completion is claimed. The repairs concern the explicit schedule and `k` counts, the confidence encoding, the integer ceiling, the `X10'` `(P-sound)` guard half, the scope of the `1.4e13` envelope and of `2^4149`, the `k`-dependent `C = 3` threshold, and two verifier claims.

**Epistemic class.** Audit of a research note: mathematical re-derivation of the composition and the dependency reconciliation (not Lean-checked), plus exact finite computation in two stdlib verifiers. The gap-map labels are imported at their audited scopes; the branch theorems are not re-proved.

**Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`; Definition P with Definition V; `N*` as in composition3 §1.2 (comparator knows `B`, not `h`); the merged gap map and the repaired/audited forms of the cited notes; the `k <= 16` design cap.

**Evidence.** The re-derivations in items 1-4; `verify_506_knownb.py` rerun (`OK: 16708`, `--mutate 12/12`, `12` MB); the independent `verify_506_knownb_audit.py` (`OK: 30544`, `15/15`, about `9` s, `12` MB, no shared code); `verify_506_m2_gap_map.py` and `scripts/check-research-docs.py` pass on this branch.

**Failed approaches.** Trying to find a missing obligation beyond `X7'`-`X10'` (none: `X1'`, `X5(5)`/`O8` are bypassed by `B` being known; the `R2` band and near-periodic bands are inside `X8'`/`X10'`). Trying to make the slice `(P-sound)` at `B = L` suffice for `h > L` (it does not; the guard `E20` is needed). Trying to derive `C = 3` from the composition (blocked exactly by the branch constants). Trying to justify `1.4e13` as a universal envelope (refuted by the merged `ADM` branch at `10^18`). Trying to read `2^4149` as a constant of `A_B` as literally scheduled (it is the short-read composition's, and holds a fortiori). Trying to make the target verifier's `[A]` cover `R4` (it does not; the audit verifier does).

**Recommended next packet.** `X10'` on the remainder `RES \ H_R1` (or `NP1-home \ VC`) together with the `O5` slice `(P-sound)`, since that leaf has the most audited infrastructure; then a correct general `R3` branch for `X7'`. The shared `(P-sound)` self-check `O7` would discharge the `(P-sound)` halves at once.

**Branch and commit.** `research/506-s51-knownbaudit-20261223`, based on `origin/research/506-s51-knownb-20261223` at `0c8de747` and merged with `origin/optimal-noisy`; this review, the repairs and [verify_506_knownb_audit.py](verify_506_knownb_audit.py) are committed there (signed commit, `Co-authored-by` per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs** `R-KNB-1..8` (repairs applied on this audit branch); every packet item passes after the repairs, no leaf is upgraded, and milestone 2 is not complete.
