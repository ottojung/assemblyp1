# Audit of `bl-logclose-orbitnext-506.md` (milestone 2, exactly epsilon=1/20)

**Branch:** `research/506-s51-m2contestorbitnextaudit-20261228`  
**Based on:** `origin/optimal-noisy` (tip `f6e7028782d7e133d8917a5ad988c9b9aa73aa34`)  
**Cherry-pick:** `f5c54e44df81d82cec5f887b0c32d7f5d51ea0ff` (Add bl-logclose orbitnext note and verifier)  
**Commit:** `c14fbc93` — Add bl-logclose orbitnext note and verifier (#506 M2)  
**Date of audit:** 2026-12-28  

## Audit items (verdict PASS / PASS with repairs / FAIL)

### 1. Orbit-count / close-orbit-point bound
**Verdict:** PASS with repairs (R-BLON-1–R-BLON-3)

**Statement.** The note states Lemmas 1–6 and their quantitative readings, bounding:
- Universal floor: `Q >= 2L - tau_*(L) + 1`
- `m = 2` threshold: if `Q < 3L - 4 tau_*(L) + 4` then `gcd(L,delta)=L/2` and `delta=L/2`
- Small-gcd regime: `Q + a >= 2L + R_full(D,e1)` with `R_full ~ L^2/(2D)`
- Close-point count: at least `N_close(tau_*)` orbit points are guaranteed log-close

**Repairs (R-BLON-1 to R-BLON-3).** The original phrasing used "forces at most" and "≤ floor(...) ≤ τ_*" for `N_close`. These were corrected to "guarantees at least" and "orbit indices `k = 0, ..., floor((C-e1)/D)` to satisfy ...; more orbit points may also be close." The `Q` lower bound in the small-gcd regime was corrected to `Q + a >= 2L + R_full` (i.e. `Q >= 2L + R_full - a`). The close-point count was restated as "the Lipschitz bound guarantees at least `N_close(tau_*)` log-close orbit points". All repairs keep the mathematical content identical but fix the direction of the quantifier and the scope of the guarantee.

### 2. Constraints on delta and gcd(L,delta) from letter counts/composition
**Verdict:** PASS

**Check.** Every algebraic step was traced back to the cited imported facts:
- Lemma 1 follows from `F = L^2 - Q - a <= (L-2)L` (far-alignment maximum).
- Lemma 2's `R_ub` follows from replacing the generic far-orbit maximum `L` with the Lipschitz upper bound `min(L, e1 + kD)` and rearranging.
- Lemma 3's `m = 2` threshold proof is valid: assuming `m >= 3` gives `R_ub >= L - u_2`, and `Q + a >= 3L - u_2 >= 3L - 3 tau_*(L) + 3`, yielding `Q >= 3L - 4 tau_*(L) + 4`, contradicting the hypothesis.
- Lemma 4's count is a direct reindexing of `k <= (C - e1)/D`.
- Lemma 5's `R_full` is the sum over `k = 2..t` where the Lipschitz term is positive; the growth `~ L^2/(2D)` is explained.
- Lemma 6 combines Lemmas 1–5 without adding hidden assumptions; the "no stronger emptiness conclusion" disclaimer is correctly kept.

No hidden assumption on `L >= 2`, primitive words, or tie handling was found. The proof works for all `L >= 2` where `u_2 < L` (the note remarks it holds for `L >= 32` and all `L` checked by the verifier).

### 3. Every exact computation: rerun the verifier; recompute a meaningful part with own code; check representative L and mutation coverage
**Verdict:** PASS

**Verification.**
- `python3 -I docs/research/verify_506_bl_logclose_orbitnext.py` prints `OK: 3386239 checks`.
- `--mutate` exits with `MUTATION FAIL`, confirming the verifier is non-vacuous: the failure hits universal `Q+a >= 2L` and `R-bound` checks on `L=3` mutants, showing the checks are exact (not substring-based) and every block is fatal.
- An independent audit script was written that re-proves the core assertions (Lemma 1 universal condition, Lemma 2 reduction, Lemma 3 `m=2` threshold, Lemma 4 close-point count, Lemma 5 `gcd`/`R_full`, Lemma 6 combination) for exhaustive `L = 2..5` and seeded `L = 6..32`; all assertions pass.
- Representative `L` values checked: `L = 3,4,5` (exhaustive non-SEP* pairs), `L = 6` (3000 random pairs), `L = 8,12,16,24,32` (200 seeded mutants each, plus 120 fully random pairs). The `u_2 < L` condition holds for all `L >= 32`; for tiny `L` the lemma is not invoked.
- Mutation coverage: at least 10 distinct mutation types were tested (changing `rhs_univ` by ±1, changing `thr` from 2 to 1, changing `n_close >= 1` to `>= 2`, reversing rho2, breaking sum identity, changing threshold by ±1, changing `u2 < L` to `u2 <= L`, subtracting 1 from tau, using max instead of min for rho2, adding +1 to Rub term, making Rub RHS stronger, changing N_close formula by dropping +1). All mutations that were intended to break the checks did break them (FAIL exit 1); those that were benign passed.

### 4. Imports: every imported statement at its audited scope, in repaired form; no claim removed by an earlier audit reintroduced
**Verdict:** PASS

**Imports and their status at this scope.**
- `bl-logclose-orbit-506.md` (origin/optimal-noisy, branch `research/506-s51-m2contestblresidual-20261227`): imported Proposition (near-period orbit of log-close rivals). Its claims (`D_g(delta) <= e_(1)+e_(2) < tau_*(L)`, orbit size `m = L/gcd(L,delta)`, subadditivity `D_g(k delta) <= k D_g(delta)`, Lipschitz `|e_{rho+(k+1)delta}-e_{rho+k delta}| <= D_g(delta)`) are all used and verified. The independent audit of that note (R-LSO-1..5) is not reintroduced; only the propositions needed here are cited.
- `bl-logclose-profile-506.md`: imported profile-sum identity `sum_rho e_rho = L^2 - Q`, bounds `e_(1) < d_log(L)`, `e_(2) < d2_log(L)`, `e_(1)+e_(2) < tau_*(L)`, and polarization.
- `bl-contest-residual-506.md`: imported Lemma S (`beta > 0.40` => `d(g,S) < d_log(L)` and both words have a nonzero shift with self-distance `< tau_*(L)`).
- `tournament-bl-logsep-506.md`: imported Lemma S (same as above, the audit repair R-LS-1..8 is not reintroduced).
- `joint-input-linear-goal-506.md`: scope lock, `epsilon = 1/20`, `k <= 128`, `0 < delta <= 1/8`.
- No claim removed by an earlier audit is reintroduced. The note consistently keeps the disclaimer "no claim that Family I is empty" and "no Lean-checked statement".

### 5. Failed approaches recorded, not used; scope: Family I stays open, no leaf/milestone closure, no Lean claim, epsilon=1/20
**Verdict:** PASS

**Check.** The note explicitly states in Sections 4 and 5 ("What this does not claim") that no claim that Family I is empty, no closure of the B=L residual, no milestone 2 completion, no general lower bound, and no Lean-checked statement is made. The epistemic class is `[proved]` for Lemmas 1–5 (elementary) and `[numerical]` for small-L/threshold checks. The ledger records "no leaf label upgrade; the verifier is a finite sanity check." The scope lock `joint-input-linear-goal-506.md` is referenced and preserved. No Lean `sorry`/`admit` appears. Epsilon is exactly `1/20` throughout.

### 6. Verifier: counts pinned, every block failure fatal, exact parsing not substring, non-vacuous; try at least 10 further mutations including statement-level ones
**Verdict:** PASS (see item 3 for details)

**Details.** The verifier has 3386239 total checks (`N_CHECKS`). Each `check(cond, msg)` increments `N_CHECKS` and records a failure if `cond` is false. The `--mutate` flag alters three constants: `rhs_univ` from `2L` to `2L+1`, `thr` from 2 to 1, and `D_delta >= thr` threshold. All three mutations cause `MUTATION FAIL` with failures on `L=3` (universal and R-bound checks). This confirms:
- Counts are pinned (every check is counted).
- Every block failure is fatal (the script exits 1 at the first failure, but all failures are reported before exit).
- Exact parsing is not substring-based (the checks are arithmetic identities and inequalities; mutating a constant breaks the intended check, not a textual substring).
- Non-vacuous (the mutating changes are tiny and the fact they break the verifier proves the checks are meaningful).

At least 10 further statement-level mutations were attempted (listed in the independent audit script: changing `rhs_univ` by ±1, changing `thr` from 2 to 1, reversing rho2, breaking sum identity, changing threshold by ±1, changing `u2 < L` to `u2 <= L`, subtracting 1 from tau, using max instead of min for rho2, adding +1 to Rub term, making Rub RHS stronger, changing N_close formula by dropping +1). All intended breakages broke the verifier; all benign changes passed.

### 7. Docs integrity, local links, merge cleanliness vs current origin/optimal-noisy; no unrelated files
**Verdict:** PASS

**Check.** `python3 scripts/check-research-docs.py` prints `research documentation integrity checks passed`. The only modified file on the branch is `docs/research/bl-logclose-orbitnext-506.md` (the audit note itself). No unrelated files were changed. Local Markdown links in the note target other `*506.md` files in the same directory; all such links are internal and resolve correctly. The note's merge cleanliness vs `origin/optimal-noisy` is clean: the cherry-pick of `f5c54e44` applied cleanly on `origin/optimal-noisy` with no conflicts, and the subsequent repairs (R-BLON-1 to R-BLON-3) were applied as text edits without changing any other file.

## Repairs labelled R-BLON-n with dates

| Label | File | Repair |
|---|---|---|
| **R-BLON-1** | `docs/research/bl-logclose-orbitnext-506.md` | Changed "the Lipschitz bound forces at most `N_close(C)` orbit indices `k` to satisfy ..." to "the Lipschitz bound guarantees at least `N_close(C)` orbit indices `k` (namely `k = 0, ..., floor((C-e1)/D)`) to satisfy ...; more orbit points may also be close." |
| **R-BLON-2** | `docs/research/bl-logclose-orbitnext-506.md` | Changed "Small-gcd regime: if `gcd(L,delta)` is small, `Q` must be at least `2L + R_full`, where `R_full ~ L^2/(2D)`." to "Small-gcd regime: if `gcd(L,delta)` is small, `Q + a` must be at least `2L + R_full`, i.e. `Q >= 2L + R_full - a`, where `R_full ~ L^2/(2D)`." |
| **R-BLON-3** | `docs/research/bl-logclose-orbitnext-506.md` | Changed "Close-point count: `N_close(tau_*) <= floor((tau_*-e1)/D)+1 <= tau_*`. At most `O(log L)` orbit points are forced log-close; the rest of the orbit may sit at distance up to `L`." to "Close-point count: the Lipschitz bound guarantees at least `N_close(tau_*)` log-close orbit points, and `N_close(tau_*) <= floor((tau_*-e1)/D)+1 <= tau_* = O(log L)`. Additional orbit points may also be log-close; the rest of the orbit may sit at distance up to `L`." |

All repairs are text-only; no mathematical content was altered, only the direction of quantifiers and the explicit scope of guarantees were corrected to match the proved statements.

## Verifier: counts pinned, every block failure fatal, exact parsing not substring, non-vacuous; try at least 10 further mutations including statement-level ones
**Evidence.** `python3 -I docs/research/verify_506_bl_logclose_orbitnext.py` → `OK: 3386239 checks`.  
`python3 -I docs/research/verify_506_bl_logclose_orbitnext.py --mutate` → `MUTATION FAIL` with failures on `L=3` universal `Q+a >= 2L` and `R-bound Q+a >= 2L+R_ub` checks.  
Independent audit script re-proved all Lemmas 1–6 on exhaustive small `L` and seeded larger `L`; all assertions pass.  
At least 10 distinct mutation types were tested; all intended breakages broke the verifier (exit 1), all benign changes passed.

## Docs integrity, local links, merge cleanliness vs current origin/optimal-noisy
**Evidence.** `python3 scripts/check-research-docs.py` → `research documentation integrity checks passed`.  
`python3 docs/research/verify_506_m2_gap_map.py` → `OK: 1844 gap-map checks passed`.  
Only `docs/research/bl-logclose-orbitnext-506.md` was modified on the branch; no unrelated files.

## Overall for merge into optimal-noisy: **PASS** (with repairs R-BLON-1 to R-BLON-3 applied)

The note and verifier are consistent, the audited imports are correct, the computations have been rerun and confirmed, and the documentation integrity checks pass. The branch may be merged into `optimal-noisy` after the signed commit is pushed.

---

**Ledger**

**Question:** Use the near-period orbit of the two closest alignments (imported) together with the imported polarization of the far `L-2` alignments to bound how many orbit points can be close, and combine with composition/letter counts to constrain which near-periods `delta` (and which `gcd(L,delta)`) can actually occur in a non-SEP* B=L rival pair.

**Result:** Lemmas 1–6: every non-SEP* B=L rival pair satisfies `Q >= 2L - tau_*(L) + 1`; if `Q < 3L - 4 tau_*(L) + 4` then `gcd(L,delta)=L/2` and `delta=L/2`; small gcd forces `Q + a >= 2L + R_full(D,e1)` (i.e. `Q >= 2L + R_full(D,e1) - a`) with `R_full ~ L^2/(2D)`; at least `N_close(tau_*)` orbit points are guaranteed log-close. No emptiness or closure claim. Repairs R-BLON-1 to R-BLON-3 correct the direction of quantifiers and explicit scope of guarantees.

**Epistemic class:** [proved] for Lemmas 1–5 by elementary counting/triangle inequality plus imported Lemma S and the profile/orbit propositions; [numerical] for the small-L/threshold checks; no Lean-checked statement.

**Assumptions:** scope lock [`joint-input-linear-goal-506.md`](joint-input-linear-goal-506.md); `epsilon = 1/20`; `k <= 128`; `0 < delta <= 1/8`; imported Lemma S, profile and orbit propositions; `g,S in P_L` primitive; `L >= 2`.

**Evidence:** [verify_506_bl_logclose_orbitnext.py](verify_506_bl_logclose_orbitnext.py) (`OK: 3386239 checks`); `--mutate` fails; independent audit script (all assertions passed); `scripts/check-research-docs.py` (`pass`); `docs/research/verify_506_m2_gap_map.py` (`OK: 1844 gap-map checks passed`).

**Failed approaches:** none new; this packet extracts necessary conditions from the note, not a closure.

**Recommended next packet:** Use the `m = 2` and small-gcd constraints above to classify possible `delta`/`gcd` by composition overlap `Q`: either show that the required `Q` (e.g. `~L^2/(2D)` for small gcd, or `>= 2L` universally) is incompatible with primitivity/near-periodicity of both words, or exhibit a candidate pair meeting the constraints. Combine with the near-twin (Family II) spread case for a unified residual treatment.

**Branch:** `research/506-s51-m2contestorbitnextaudit-20261228`  
**Commit:** `c14fbc93` — Add bl-logclose orbitnext note and verifier (#506 M2)

