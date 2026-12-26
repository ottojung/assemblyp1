# Contest residuals beyond `C/R(k)` (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (obstruction statement); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-25, branch `research/506-s51-contestresid2-20261225`, based on `origin/optimal-noisy`. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

This note is the priority-6 consolidation: it states, in one place, the single residual family that can remain after the cheap phase settles every truth with `|S| <= C/R(k)` (`k <= 128`, via LC-K). It does not claim that the residual is empty, does not claim milestone 2, and does not claim a general lower bound. It combines:

- the `B = L` log-close rivals residual of [bl-contest-residual-506.md](bl-contest-residual-506.md) (audited, repairs R-BLCR-1..3), and
- the `B > L` near-twin residual of [near-twin-residual-506.md](near-twin-residual-506.md) (audited, repairs R-NR-1..8).

## 1. Setting (imported)

As in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): primitive circular DNA genomes of unknown length `G >= L >= 2`, singleton own-length `L`-spectrum fibre, branching permitted; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `G` nor `B`; channel `epsilon = 1/20`. `N*(B, L, delta)` unrestricted minimax sample requirement; `t = log2(1/delta) >= 3`; `k` fast-family size; `R(k) = 4.02/ln 2 + 42 + 6 log2 k`; family constant `C` (`C >= 18*2^4140 + 1` when the family contains SHORT).

Cheap phase (LO-CP, imported from [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §4 and [length-ordered-tournament-506.md](length-ordered-tournament-506.md)): every listed truth with

`|S| <= L_cp(C,k) := (1 - 10^-6)(1 - 1/C) * C / R(k)`

is resolved. At `|S| = L` this is `L <= L_cp(C,k)`. For `k <= 128` this is the stated `C/R(k)` scale (up to the `(1-10^-6)(1-1/C)` factor).

## 2. The residual (precise obstruction)

A truth `S` can remain unresolved by the cheap phase only if it falls in (at least) one of the two residual families below. Both are necessary-condition (obstruction) statements, not failure certificates.

### 2.1 Family I — `B = L` log-close rivals

Imported from [bl-contest-residual-506.md](bl-contest-residual-506.md), Proposition (B=L residual boundary). Fix `k <= 128` and admissible `C`. For `S in P_L`, `|S| = L`, `n >= C N*(L,L,delta)`:

`S in U_BL` implies all of:

- `L > L_cp(C,k)`;
- `S` is not `tau_*(L)`-separated: some `s != 0` has `D_S(s) < tau_*(L) = ceil((ln(2.5L)+ln(8.7L))/1.255)`;
- there exists a length-`L` rival `g in P_L`, not a rotation of `S`, with `(g,S)` not SEP* (`beta^ > 0.405`, hence `beta(g,S) > 0.40`);
- the LO-F guards: `4^L (L+1) > n` and no `B' > L` has `n >= C N*(B', L, delta)`.

And for every such rival `g` (Lemma S):

- `d(g,S) = min_rho mm(g, rot_rho S) < d_log(L) := ln(L/0.40)/1.255`; and
- both `S` and `g` have a non-zero shift with self-distance `< tau_*(L)` (each is `O(ln L)`-near-periodic).

So Family I is a **log-close, log-near-periodic** same-length rival condition.

### 2.2 Family II — `B > L` near-twin residual

Imported from [near-twin-residual-506.md](near-twin-residual-506.md), Theorem R. Let `g` be a near-twin of truth `S` in the residual class (R1)-(R3) of Theorem 5 of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md). Then necessarily:

1. Lengths: `g0 = gcd(|S|,|g|) < sqrt(L / 5.5 x 10^8)`, and both quotients `a,b > sqrt(5.5 x 10^8 L) > 5.5 x 10^8`. In particular `g0 = 1` whenever `L < 2.2 x 10^9`.
2. Short first difference: `k(S,g) <= g0 < sqrt(L/5.5 x 10^8)`; the two genomes have different level-`g0` laws.
3. Wide shifts: the menu separating set `J` has diameter `k-1`, `N = L - k + 1 > L(1 - 2 x 10^-9)`; and (R3) for `f_*` forces

   `beta(f_*) > 2.09 x 10^7` (more precisely `> 2.1 x 10^7 g0^2 (1 - 2 x 10^-9) - 1`), with every product contrast failing its certificate too.
4. Spread-out difference: all but at most `g0` of the distinct `L`-windows of `S` (and of `g`) carry non-zero `D`; windows with `D = 0` have counts positive multiples of `a > 5.5 x 10^8`.
5. Low short-range complexity (if `k >= 2`): at most `g0` distinct `(k-1)`-windows, with counts multiples of `|S|/|d| >= a`.

So Family II is a **tiny-gcd, short-first-difference, huge-spread** cross-length pair condition.

### 2.3 What is NOT in the residual (proved closures)

- Every truth with `|S| <= L_cp(C,k)` (Family I closed below the size threshold).
- Every `tau_*(L)`-separated `B = L` truth (SEP* cheap vote).
- Equal `(L-1)`-window-law pairs: `g0 >= L`, so (R2) fails (Corollary N1); the explicit family `A^a (A^{L-2}C)^a` vs `A^{a+1}(A^{L-2}C)^{a+1}` is a near-twin for `a >= 2.55 x 10^13` but gain `<= 8.07 x 10^4 < G0`.
- All Theorem P pairs (any two members) and all one-`C` pairs, adjacent or not (Corollary F').
- In the two-region model (judgement only), no residual pair for any `L`.

## 3. Unified obstruction statement

**Proposition (contest residuals beyond `C/R(k)`).** [composition of imported audited statements; no new proof]

Fix `epsilon = 1/20`, `k <= 128`, admissible `C`, `0 < delta <= 1/8`, `n >= C N*`. A truth `S` (of length `|S| <= B`) is NOT settled by the cheap phase and the SEP*/near-twin sufficient conditions only if it satisfies (at least) one of:

- **(I)** `|S| = L > L_cp(C,k)` together with the Family I conjunction of §2.1 (a non-`tau_*`-separated `S` with a log-close, log-near-periodic non-rotation rival `g` with `beta(g,S) > 0.40`, plus the LO-F guards); or
- **(II)** `S` has a near-twin `g` of length `> L` satisfying Theorem R (§2.2): `gcd(|S|,|g|) < sqrt(L/5.5 x 10^8)`, first difference at level `<= gcd`, `N > L(1 - 2 x 10^-9)`, and spread `beta(f_*) > 2.09 x 10^7 gcd^2`, with every menu score failing.

No member of either residual family is known beyond the fixed sizes settled by the cheap phase. In particular, no word with `L > L_cp(C,k)` satisfying the Family I conjunction has been exhibited, and no pair satisfying Theorem R has been exhibited. The residual is therefore an **obstruction-shaped** open condition, not a constructed family.

## 4. What this does not claim

- No claim that `U_BL` or the near-twin residual is empty.
- No claim of milestone 2 completion.
- No general lower bound; (I)-(II) are necessary conditions, not failure certificates.
- No Lean-checked statement; this is a research note.
- No new probabilistic or combinatorial closure; everything is composition of audited imported statements plus arithmetic.

## 5. Evidence / verifier

Finite verifier: [verify_506_contest_residuals_beyond.py](verify_506_contest_residuals_beyond.py). Checks:

- [A] `R(k)` formula and table values; `L_cp` thresholds and monotonicity.
- [B] `f` bracket, `ln(1/f) >= 1.255`, `d0`/`d_log`/`tau_*` formulas.
- [C] `B = L` conjunction arithmetic (`d_log < tau_*` on a grid).
- [D] Lemma S finite witness (small + sampled `L`).
- [E] Theorem R arithmetic (`g0` bound, quotient bound, `N` bound, spread bound, `g0 = 1` regime).
- [F] Near-twin constants (`U < G0`, `a0`, one-`C` constant, Corollary N1).
- [G] Small finite witnesses for Lemmas MH, K, GJ, DV.

Run: `python3 -I docs/research/verify_506_contest_residuals_beyond.py` (prints `OK`). Mutation: `python3 -I docs/research/verify_506_contest_residuals_beyond.py --mutate` (prints `MUTATION FAIL`, exit 1).

`python3 scripts/check-research-docs.py` passes.

## 6. Recommended next packet

Close the spread case: either prove, for pairs with `gcd < sqrt(L/5.5 x 10^8)` and first difference at level `k <= gcd`, the Phi-kept inequality `(1 + beta(f_*)) Gamma <= c_m N Phi(f_*)`, or enlarge the menu with scores that remove background drift (marginal contest with exact `D_B`, stratified aggregated counts, control variates from level-`(k-1)` patterns). For `L < 2.2 x 10^9` the residual has `gcd = 1`, `k = 1` (different letter compositions): target is single-letter contrasts with spread above `2.1 x 10^7`.

## References

- [bl-contest-residual-506.md](bl-contest-residual-506.md); [bl-contest-residual-506-review.md](bl-contest-residual-506-review.md)
- [near-twin-residual-506.md](near-twin-residual-506.md); [near-twin-residual-506-review.md](near-twin-residual-506-review.md)
- [contest-residuals-506-review.md](contest-residuals-506-review.md)
- [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md); [length-ordered-tournament-506.md](length-ordered-tournament-506.md)
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md); [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** State one precisely stated result or obstruction for the two priority-6 residual families beyond `C/R(k)` (`B = L` log-close rivals and `B > L` near-twin residual), with no closure claim.

**Result:** The residual is characterized as the obstruction conjunction (I) of §2.1 and Theorem R (II) of §2.2; no member is known beyond the fixed sizes settled by the cheap phase. Families of equal `(L-1)`-laws, Theorem P, and one-`C` pairs are proved closed.

**Epistemic class:** Composition of imported audited statements plus arithmetic; research note, not Lean-checked. Finite verifier passes (`OK: 70747 checks`); `--mutate` fails.

**Assumptions:** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon = 1/20`; `k <= 128`; `0 < delta <= 1/8`; imported audited lemmas (LO-CP, SEP*, Lemma S, Theorem R, Theorem 5, Corollaries N1/F').

**Evidence:** [verify_506_contest_residuals_beyond.py](verify_506_contest_residuals_beyond.py) (`OK`); `scripts/check-research-docs.py` passes; audits of the two sub-notes (R-BLCR-1..3, R-NR-1..8).

**Failed approaches:** None new in this packet; it composes existing audited results. (See sub-notes for failed approaches: equal `(L-1)`-law pairs cannot reach the residual; crude chi-square bounds; background-with-`D=0` defect-only contrasts.)

**Recommended next packet:** Close the spread case (Phi-kept inequality or enlarged menu) and the `gcd = 1` single-letter-contrast target for `L < 2.2 x 10^9`.

**Branch:** `research/506-s51-contestresid2-20261225`
**Commit:** (to be filled after commit)