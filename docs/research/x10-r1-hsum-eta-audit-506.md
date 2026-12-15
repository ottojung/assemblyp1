# Independent audit of the `H_SUM^eta` sampling note (x10-r1-hsum-eta-506.md, #506 milestone 2, exactly `eps = 1/20`)

Audited note: [`x10-r1-hsum-eta-506.md`](x10-r1-hsum-eta-506.md) on branch
`research/506-s50-hsumeta-20261214` at `62456890`, with `origin/optimal-noisy`
merged in. The author of this audit wrote none of the audited note.
Audit branch: `research/506-s50-hsumetaaudit-20261215`, based on
`origin/research/506-s50-hsumeta-20261214` with `origin/optimal-noisy` merged in.
Independent checker: [`verify_506_x10_r1_hsum_eta_audit.py`](verify_506_x10_r1_hsum_eta_audit.py)
(85 exact checks, written from the definitions; shares no code with
`verify_506_x10_r1_hsum_eta.py`).

Scope lock honored: exactly `eps = 1/20`, the `h = L = B` slice of `R1 (3C)`,
common read length `L`, estimator gets neither `h` nor `B`, worst-case word-RAM
`O(nL)`. No general lower bound and no milestone completion is claimed;
`H_SUM^eta` computability remains open.

## 0. Verdicts

| Item | Verdict | Summary |
|---|---|---|
| (1) `H_SUM^eta` uses repaired branch-scale definition (R-H1) | **FAIL as written → PASS with repair** | As received, `H_SUM^eta` was quantified over every input `(reads, L, x, b)` (universal `m`), which is EQUIV-strength at `m = 1` (rounding recovers exact sums). Repaired: restricted to `m = n0(L,u)`, `n < n0` abstention added, universal-`m` collapse documented. |
| (2a) Theorem SAMP constants: `1/(2 eta^2) = 200 b^2/9` | **PASS** | Re-derived exactly with `Fraction`s; identity holds for all tested `b`. |
| (2b) Theorem SAMP per-class sufficient `s_J >= (100/9) b^2 L^2 (u+5)` | **PASS** | Re-derived exactly; follows from Hoeffding + `ln(2M/delta) >= (u+5)/2` (certified `ln 2 > 1/2`). |
| (2c) Theorem SAMP total sufficient `>= (100/9) b L^2 (L-2)(u+5)` | **PASS** | Sums over `M = ceil((L-2)/b)` classes; `M >= (L-2)/b`. |
| (2d) Ratio to input = `Theta(L/b)`, unbounded in `L` | **PASS** | Verified at `L = 2^30` and `2^40`; ratio grows linearly in `L/b`. |
| (2e) Comparison fairness: capped/branch input is the right `O(nL)` budget | **PASS** | Input size at `n = n0` is `n0*L`; reading the input costs `Omega(n0 L)` bit-reads, so comparing sampling cost to `n0*L` is the right budget comparison. |
| (2f) Binary inspection as cost unit | **PASS with clarification** | Binary inspection is a bit-level cost unit; word-RAM packing gives a `log(nL)` factor, but `L/b` is unbounded so the conclusion holds. Note should state this explicitly. |
| (3) Nothing stated as a lower bound | **PASS** | Note repeatedly labels counts "sufficient-condition" (7 not-lower-bound statements, 3 sufficient-condition disclaimers); no general lower bound claimed. |
| (4) t-reuse: sufficient positions `> L` | **PASS** | `(100/9) b^2 L^2 (u+5) > L` for all `b >= 1, u >= 3, L >= 1`; more positions than exist. |
| (5) Union bound: `M <= L`, `2^-(u+5) + 2^-(u+5) = 2^-(u+4)` | **PASS** | Verified exactly with `Fraction`s on multiple instances. |
| (6) Replication: `eta = 3/20 < 1/2` at `b = 1`, cost `Omega(L^2 log L)` | **PASS** | Rounding valid at `b = 1`; `m0/L = C_s(u+k/2)` unbounded in `k`; `m0*L = Omega(L^2 log L)`. |
| (7) Missed sampling/sketching scheme fitting `O(nL)` | **PASS (none found)** | No scheme fitting `O(nL)` was found; per-class independent sampling, shared-position sampling, prefix-sum class sums, FFT, and direct computation all exceed the budget when `L/b` is unbounded. `H_SUM^eta` remains open. |
| (8) Timing script claims are only op counts | **PASS** | Wall-clock times are printed but never asserted; all `assert` statements are on exact integer operation counts. |

One repair was applied to the audited note (R-H1, §1): the branch-scale
restriction of `H_SUM^eta`. No lower-bound claim, no milestone completion,
and no general impossibility result appears anywhere in the note.

## 1. Item (1): `H_SUM^eta` definition — FAIL as written, PASS with repair R-H1

As received (commit `62456890`, before repair), §1 defined `H_SUM^eta(b,B0)`
"on inputs `(reads, L, x, b)` only" with `O(mL)` time, quantifying over **every**
number of reads `m`. This is the universal-`m` definition that the hsum audit
(R-H1) showed to be EQUIV-strength: at `m = 1`, each `X_J` is an integer
divided by `|J| <= b`, and `eta`-accuracy with `eta = 3/(20b)` gives
`| |J| X~_J - (integer) | <= |J| eta <= 3/20 < 1/2`, so rounding recovers
exact class sums in `O(L)`. Universal-`m` `H_SUM^eta` ⟺ linear BIN-CORR ⟺
exact `H_SUM` (per fixed `b`), i.e. it is **not** the weakened hypothesis
BRANCH-CHI needs.

**Repair R-H1 applied (signed commit on this branch):**

- `H_SUM^eta` is now quantified **only** at the branch scale
  `m = n0(L,u) = ceil(C_s L (u + ln L))`, `C_s = 10^7 b^2` — the only
  scale BRANCH-CHI invokes (stage 1 at `xhat` on `n_cap = n0` reads when
  `n >= n0`). Worst-case time `O(n0 L)`, space `O(L)`.
- The branch abstains for `n < n0`, preserving the `O(nL)` work bound
  (no completeness is required below `N_q >= n0`).
- §1 now states the universal-`m` collapse explicitly (rounding at `m = 1`)
  and explains why the branch-scale restriction is needed: the hypothesis
  would otherwise be EQUIV-strength, not a weakening.
- Strictness of the branch-scale version relative to EQUIV remains open;
  only formal weakness is claimed, not proved non-equivalence.

With this repair, item (1) is **PASS**. Without it, the note's central
hypothesis is the wrong (too strong) statement.

## 2. Item (2): Theorem SAMP — PASS (all counts re-derived exactly)

Theorem SAMP gives Hoeffding sufficient counts, not lower bounds. Every
constant was re-derived independently with `Fraction`s (checker [A]–[G]):

**Normalization.** `X_J ∈ [0, L]`, so estimating `X_J` to `eta` means
estimating `mu_J = X_J / L ∈ [0, 1]` to `eps_hat = eta/L = 3/(20bL)`.
Hoeffding for `[0,1]` means:
`Pr[|muhat_J - mu_J| >= eps_hat] <= 2 exp(-2 s_J eps_hat^2)`.
Setting this `<= delta/M` with `delta = 2^{-(u+5)}` gives:

```
s_J >= (L^2 / (2 eta^2)) * ln(2M/delta)
    = (200/9) b^2 L^2 * ln(2M/delta)        [1/(2 eta^2) = 200 b^2/9]
    >= (200/9) b^2 L^2 * (u+5)/2             [ln 2 > 1/2, ln(2M) >= 0]
    = (100/9) b^2 L^2 (u+5).
```

**Total over `M` classes:** `sum_J s_J >= M * (100/9) b^2 L^2 (u+5)
>= (100/9) b L^2 (L-2)(u+5)` (using `M >= (L-2)/b`).

**Input budget at branch scale:** `n0 = ceil(C_s L (u + ln L)) <= C_s L (u + ln L) + 1`,
so `n0 * L <= (C_s L (u + ln L) + 1) L`. At `L = 2^k`, `ln L < 7k/10`
(certified `ln 2 < 7/10`), giving the displayed upper bound.

**Ratio:** `sum_J s_J / (n0 L) = Theta(L/b)`, unbounded as `L → infinity`
at fixed `b`. Verified at `L = 2^30` and `L = 2^40` for `(b,u) ∈ {(1,3),(2,3),(5,5)}`;
the ratio grows by essentially `2^10 * (u+21)/(u+28)` when `L` goes from
`2^30` to `2^40`, matching the `Theta(L/b)` prediction.

All checks pass: 85 exact checks in [`verify_506_x10_r1_hsum_eta_audit.py`](verify_506_x10_r1_hsum_eta_audit.py),
plus the original 47 checks in `verify_506_x10_r1_hsum_eta.py`.

## 3. Item (3): Is the comparison fair? — PASS

**Is the capped/branch input the right `O(nL)` budget? Yes.** The scope-lock
target is worst-case word-RAM `O(nL)` for `n >= 1`. At the branch scale
`n = n0`, the input contains `n0` reads of length `L`, i.e. `n0 * L` bits.
Any algorithm must read the input, costing `Omega(n0 L / log(nL))` word-RAM
operations (word size `Theta(log(nL))`), which is `O(n0 L)`. Comparing the
Hoeffding sufficient count to `n0 * L` is therefore the correct budget
comparison: if sampling needs `Theta(L/b)` times the input size in bit-reads,
it cannot fit in `O(n0 L)` word-RAM time when `L/b` is unbounded (the
word-packing factor `log(nL)` does not rescue an unbounded ratio).

**Is binary inspection the right cost unit?** Binary inspection is a bit-level
cost unit (one triple evaluation reads up to 3 bits). In word-RAM with word
size `Theta(log(nL))`, bits are packed into words, so a read of `L` bits costs
`Theta(L / log(nL))` word operations, not `Theta(L)`. The note counts binary
inspections, not word operations. This is conservative for the note's
conclusion: converting binary inspections to word-RAM operations divides by
`log(nL)`, but `L/b / log(nL)` is still unbounded as `L → infinity` at fixed
`b`, so the overage conclusion holds. **Clarification:** the note should state
that binary inspection is a bit-level unit and that word-RAM packing only
adds a `log(nL)` denominator, which does not change the unbounded-`L/b`
conclusion.

## 4. Item (4): Nothing stated as a lower bound — PASS

The note explicitly and repeatedly disclaims lower-bound status:

- "This is a *sufficient-condition* calculation... Hence SAMP shows the naive
  sampling route does not fit; it is not a lower bound against all estimators
  and none is claimed." (§2, Remarks (1))
- "all framed as sufficient-condition counts, not lower bounds" (§0 verdict)
- "they are not impossibility proofs" (§5)

My structural check (checker [F]) found 7 explicit "not a lower bound"
statements and 3 "sufficient-condition" disclaimers. No occurrence of
"lower bound", "no algorithm", "impossible", or "necessary" is used to claim
a general lower bound for `H_SUM^eta`. **PASS.**

## 5. Item (5): t-reuse and union bound — PASS

**t-reuse:** Sampling `s_t` positions and reusing across all lags of a class
gives per-position slice `Z_t = sum_{a in J} Y_{t,a} ∈ [0, |J|]`,
normalized `W_t = Z_t / |J| ∈ [0,1]`. The same Hoeffding number applies:
`s_t >= (100/9) b^2 L^2 (u+5)`. For `b >= 1, u >= 3, L >= 1`:
`(100/9) b^2 L^2 (u+5) >= (800/9) L^2 > L`. More distinct positions than
the read contains; exact scan of all `L` positions is cheaper. **PASS.**

**Union bound:** `M = ceil((L-2)/b) <= L-2 < L` competitors. Stage-1 failure
`<= 2^{-(u+5)}`, refinement `<= 2^{-(u+5)}`, total `2^{-(u+4)}`. If a
randomized sketch with failure `delta_sk` were used, the total would become
`2^{-(u+4)} + delta_sk` unless the budget is re-split. Per-class sketch
failure `<= delta_sk/M` with `delta_sk <= 2^{-(u+5)}`, giving
`ln(2M/delta_sk) >= (u+5) ln 2` as used in §2. Verified exactly with
`Fraction`s. **PASS.**

## 6. Item (6): Replication route — PASS

At `b = 1`, `eta = 3/20 < 1/2`, so rounding an `eta`-accurate normalized
sum determines the exact integer profile. Replicating one read
`m0 = ceil(10^7 L (u + ln L))` times costs `O(m0 L) = Omega(L^2 log L)`
(`m0/L = C_s(u + k/2)` at `L = 2^k`, unbounded in `k`). This route yields
convolution only in `Omega(L^2 log L)`, not in `O(L)`. Hence EQUIV-type
hardness for exact sums does not transfer to the eta version. **PASS.**

## 7. Item (7): Missed sampling/sketching schemes fitting `O(nL)` — PASS (none found)

The task asked to look for a sampling or sketching scheme the note missed
that fits `O(nL)`. I examined the following:

**(a) Reusing each read for many classes at once (shared positions).**
Sample `s` positions `(r, t)` and compute `Z_t^{(J)} = (1/|J|) sum_{a in J} Y_{t,a}^{(r)}` for ALL classes `J` from the same position. Cost per position: read `u_t, u_{t+x}` once (2 bit reads), then `u_{t+x+a}` for every `a ∈ A_x` (L-2 bit reads), total ~`L` bit reads per position. Each class gets `s` samples, so `s >= (100/9) b^2 L^2 (u+5)`. Total bit reads: `s * L ≈ (100/9) b^2 L^3 (u+5)`. Compared to the note's per-class independent total `(100/9) b L^2 (L-2)(u+5) ≈ (100/9) b L^3 (u+5)`, the shared approach is worse by a factor of `b`. **Not an improvement.**

**(b) Prefix sums + per-class dot products.**
For each read, compute prefix sums of `u` (O(L)), then for each class `J = [a_start, a_end]`, `S_t^{(J)} = P[t+x+a_end+1] - P[t+x+a_start]` (O(1) per `t`), and `sum_t v_t * S_t^{(J)}` (O(L) per class). M classes: O(M·L) = O(L²/b) per read, O(nL²/b) total. At `b = 1`: O(nL²), worse than O(nL). **Not O(nL).**

**(c) FFT for all class sums.**
Full-profile FFT per read: Θ(L log L). Total: Θ(nL log L). Over budget by Θ(log L). **Not O(nL).**

**(d) Direct computation of all F_a.**
O(L²) per read, O(nL²) total. **Not O(nL).**

**(e) Using the reads' own randomness.**
The reads are fixed once observed; the algorithm sees actual bits, not fresh random samples. Deterministic position selection requires a non-Hoeffding argument (e.g. discrepancy), and no such argument is available for the worst-case guarantee `H_SUM^eta` must provide on arbitrary binary inputs. **No scheme found.**

**Conclusion:** No sampling or sketching scheme fitting `O(nL)` was found.
`H_SUM^eta` computability at branch scale `m = n0` remains **open**. This is
consistent with the note's own position; nothing in the note overclaims.

## 8. Item (8): Timing script — PASS (op counts only)

`verify_506_x10_r1_hsum_eta_timing.py` prints wall-clock times via
`time.perf_counter`, but **never asserts on them**. All `assert` statements
are on exact integer operation counts:
- `assert prev == 2000 * 800` (fixed-lag scan op count);
- `assert t400 // t200 == 7 or t400 // t200 == 8` (cubic scaling of sufficient total).

The docstring states: "Timings are NOT decisions and NOT proof: every asserted
statement is an exact integer operation count." **PASS.** Timings are not used
in any verdict.

## 9. Independent checker

[`verify_506_x10_r1_hsum_eta_audit.py`](verify_506_x10_r1_hsum_eta_audit.py)
(85 exact checks, standard library + `Fraction` only, no floating point in
decisions, no randomness):

- **[A]** Certified `ln 2` brackets `1/2 < ln 2 < 7/10` by exact series bounds.
- **[B]** `1/(2 eta^2) = 200 b^2/9` exactly; per-class sufficient
  `(100/9) b^2 L^2 (u+5)`; total `>= (100/9) b L^2 (L-2)(u+5)`;
  ratio `Theta(L/b)` verified at `L = 2^30` and `2^40` (growth matches
  `2^10 * (u+21)/(u+28)` when `L` goes `2^30 → 2^40`).
- **[C]** t-reuse sufficient count `(100/9) b^2 L^2 (u+5) > L`.
- **[D]** `M <= L` on all instances; `2^{-(u+5)} + 2^{-(u+5)} = 2^{-(u+4)}`.
- **[E]** `eta(b=1) = 3/20 < 1/2`; `m0/L = C_s(u+k/2)` unbounded;
  replication cost `m0*L = Omega(L^2 log L)`.
- **[F]** Structural check: no lower-bound claims (7 not-lower-bound, 3
  sufficient-condition disclaimers found).
- **[G]** Capped/branch input is the `O(nL)` budget; ratio `Theta(L/b)`
  unbounded in `L` at fixed `b`.

All 85 checks pass. The original verifier (`verify_506_x10_r1_hsum_eta.py`,
47 checks) and timing verifier also pass.

## 10. Repairs applied

**R-H1** (load-bearing, applied to `x10-r1-hsum-eta-506.md`, §1):
- Restrict `H_SUM^eta` to branch scale `m = n0(L,u)`.
- Add `n < n0` abstention clause.
- Document universal-`m` collapse at `m = 1` (EQUIV-strength by rounding).
- Update verdict table, §2, §5, and ledger references from `O(mL)` /
  "capped reads" to `O(n0 L)` / "branch-scale reads".

Not repaired (not small edits, and not claimed): an `O(nL)` algorithm for
the branch-scale eta sums (`H_SUM^eta` computability stays open); `B > L`
completeness; leaf O3 proper.

## 11. Ledger

- **Question.** Independent audit, before merging into `optimal-noisy`, of the
  #506 milestone-2 `H_SUM^eta` sampling result at exactly `eps = 1/20`:
  branch-scale definition (R-H1), all Hoeffding counts and constants,
  fairness of the input-size comparison, cost unit, absence of lower-bound
  claims, missed `O(nL)` schemes, timing-script op-count-only status.
- **Result.** Item (1) **FAIL as written → PASS with repair R-H1** (universal-`m`
  definition replaced by branch-scale `m = n0`). Items (2a)–(2f), (3)–(8)
  all **PASS**. All counts re-derived exactly with `Fraction`s; the note's
  sufficient-condition counts are correct and no lower bound is claimed.
  `H_SUM^eta` branch-scale computability remains **open**; no milestone
  completion.
- **Epistemic class.** Research audit. Theorems re-derived here from
  Hoeffding's inequality plus certified `ln 2` brackets; finite checks are
  verified-finite evidence for listed instances only. No Lean/kernel check.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; `R1 (3C)` at
  `h = L = B`, `L > L1`, `x in [1,B0]`; imports (I-GAPR), (I-VAR),
  (I-PEAK), (I-CHI), (I-GATE), (I-KINDS), (I-REF), EQUIV, ETA-SUFF at
  their audited scopes; word size `Theta(log(nL))`; per-fixed-`b` reading
  of `H_SUM^eta(b,B0)` at branch scale `m = n0(L,u)` (R-H1).
- **Evidence.** Hand re-derivations (§§2–8);
  `verify_506_x10_r1_hsum_eta_audit.py` (85 independent exact checks);
  `verify_506_x10_r1_hsum_eta.py` (47 checks, re-run);
  `verify_506_x10_r1_hsum_eta_timing.py` (op counts only, re-run);
  `git merge-tree` into `origin/optimal-noisy` clean;
  `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** Shared-position sampling (worse by factor `b`);
  prefix-sum class sums (O(nL²/b), not O(nL) at b=1); FFT (Θ(log L) over);
  direct F_a (O(nL²)); reads' own randomness (no worst-case argument
  available). None fits O(nL) when L/b is unbounded.
- **Recommended next packet.** (a) Branch-scale `H_SUM^eta` computability:
  an `O(m0 L)`, `O(L)`-space algorithm at `m = n0` to error `3/(20b)`
  outside kinds (i)–(iv) and refuted first stages, or a proof that even the
  branch-scale version is EQUIV-strength; (b) a length-`h` accepting
  certificate for `B > L`; (c) `X9'` on `R1reg ∖ W_R1`.
- **Branch and commit.** `research/506-s50-hsumetaaudit-20261215`, based on
  `origin/research/506-s50-hsumeta-20261214` with `origin/optimal-noisy`
  merged in; signed commits (Otto Jung, GPG `-S`); pushed to origin
  (verified with `git ls-remote`); no merge into `main`; no GitHub post.
