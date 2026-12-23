# Audit review: x10-o1-r06-506.md (leaf O1, gap-map entry E10)

**Branch:** `research/506-s50-o1r06audit-20261223`, based on `origin/research/506-s50-o1r06-20261222` merged with `origin/optimal-noisy` at `cd1fbcf3`.

**Date:** 2026-12-23

## 1. Verified items (per verdict table of x10-o1-r06-506.md)

| # | Claim | Verdict | Repairs |
|---|-------|---------|---------|
| 1 | **FS(6) definition**: every `S in PB1` with `r0 = 6` has a separating `6`-set of span `L-1` | **OPEN** | `R-O1R6-1`: `r0 <= L-1` is a two-petal theorem only; the general `r0 <= L-1` remains **OPEN** (note already excludes reusing this) |
| 2 | **`r0 = 6 implies triple balance`**: if `S in PB1` and `r0 = 6` then `S` is triple-balanced and `S in TB` | **PROVED** (Lemma 2.1) | None (proof is self-contained via marginal equality) |
| 3 | **Difference-level refutation of full span at `r0 = 6`**: exact integer certificate | **NOT CONSTRUCTED** (obstructed by constraint count) | `R-O1R6-2`: certificate method that refuted `r0 = 4` (`L = 6`) and `r0 = 5` (`L = 9`) is obstructed at `r0 = 6`: at every `L` where exact computation is feasible (`L <= 18`) constraints outnumber the `2^L` variables, and at `L >= 20` where the variables catch up, exact rational linear algebra on `2^L` variables is infeasible. No exact certificate is constructed. |
| 4 | **Existence of a `C_506` truth at `r0 = 6`, and `FS(6)` itself** | **OPEN** | `R-O1R6-3`: every recorded route needs the shared-one exclusion, length rigidity, or `TB cap C_506` nonempty, all **OPEN** |
| 5 | **The general `r0` pattern**: for every `r0 >= 4`, `r0` implies triple balance and hence `S in TB`; `FS(r0)` is open at every `r0 in [4,L]`; difference-level refutations exist exactly at `r0 = 4` (`L = 6`) and `r0 = 5` (`L = 9`); no `C_506` witness is known at any `r0` | **PARTIALLY PROVED** | `R-O1R6-4`: the `r0 = 3` case is different (only degree 2 balanced, does not imply triple balance); the refuted `r0 = 3` full-span conjecture is not reused (R-O1SP-1..3) |
| 6 | **`TB cap C_506`; `r0 <= L-1` (R-O1P-1); shared-one exclusion; length rigidity** | **OPEN** (unchanged) | `R-O1R6-5`: `r0 <= L-1` entry is a two-petal theorem only; the general `r0 <= L-1` remains **OPEN** (R-O1P-1). Shared-one exclusion (Conj. 5.1) is **OPEN** at `L >= 5`. Length rigidity (Conj. 2.3) is **OPEN** at `L >= 5`. |
| 7 | **`O1` / Milestone 2 / Lean / manuscript** | **OPEN / NOT CLAIMED / NOT DONE / NOT CHANGED** | None |

## 2. Ledger (from the note)

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock (leaf O1, `X7'` on the dense-intermediate regime `R3`, gap-map entry E10; estimator knows neither `h` nor `B`; `N_A <= C N*` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case `O(nL)`): the `r0 = 6` analogue -- give the exact statement, and either a proof of full span at `r0 = 6` or an exact counterexample; if that is obstructed, document the obstruction exactly and state what remains for O1.

**Result.** The exact statement is `FS(6)` (Definition 1.2: every `S in PB1` with `r0 = 6` has a separating `6`-set of span `L-1`). It is **not decided**. (1) Lemma 2.1: `r0 = 6` already forces triple balance, hence `S in TB`; and Corollary 2.2 (imported audited) excludes the equal-length two-petal case in the covered range. (2) At the difference level `FS(6)` is **not established**: the certificate method that gave exact refutations at `r0 = 4` (`L = 6`) and `r0 = 5` (`L = 9`) is obstructed by constraint count (Sec. 3): at every `L` where exact computation is feasible (`L <= 18`) the constraints outnumber the `2^L` variables, and at `L >= 20` where the variables catch up, exact rational linear algebra on `2^L` variables is infeasible. No exact certificate is constructed. (3) The general pattern is partially proved: for every `r0 >= 4`, `r0` implies triple balance and hence `S in TB`; `FS(r0)` is open at every `r0 in [4,L]`; difference-level refutations exist exactly at `r0 = 4` and `r0 = 5`; no `C_506` witness is known at any `r0`. (4) Every `C_506` route to an `r0 = 6` witness needs the shared-one exclusion, length rigidity, or `TB cap C_506` nonempty, all **OPEN**.

**Epistemic class.** New analytical proof (Lemma 2.1, Corollary 2.2) modulo the audited imports of Sec. 1.3; exact finite computations (`verify_506_x10_o1_r06_audit.py`, blocks `[1]`-`[4]`, `32` checks) for the constraint-count obstruction; explicitly labelled open statements (`FS(6)`, `C_506` at `r0 = 6`, `TB cap C_506`, `r0 <= L-1`, shared-one exclusion, length rigidity, general `r0` pattern beyond triple balance). Not an audit, not a Lean result; nothing is upgraded.

**Assumptions.** The #506 benchmark and scope lock; exactly `epsilon = 1/20`; oriented uniform-start reads of common length `L`; `N*` knows `B` but not `h`; the audited imports at their stated scopes; fixed `Q <= 1021` with `C = 2^4149`.

**Evidence.** Proofs in Secs. 1-4; exact computations by `verify_506_x10_o1_r06_audit.py` (the constraint counts are exact integer combinatorial values; the crossover computation is exhaustive over `L = 6..39`; the pinned totals and constants are exact).

**Failed approaches.** (i) Direct construction of an `r0 = 6` difference-level certificate at `L = 10, 11, 12`: the constraint matrix has more rows than columns, so the null space is generically trivial; not retried beyond the exact count. (ii) Extending the `r0 = 5` certificate method blindly to `r0 = 6`: obstructed by constraint count (Sec. 3). (iii) The `r0 <= L-1` vertex-circulation argument is invalid (R-O1P-1) and is not retried. (iv) A shared-one equal-length pair as a two-petal witness is not retried; it is absent from the searched universes and excluded in the covered range.

**Recommended next packet.** (a) An independent audit of this note and its verifier (performed). (b) The shared-one exclusion at `p, q >= L`, or length rigidity: either empties the two-petal part of `TB`. (c) `TB cap C_506`: exhibit a `TB` truth or prove the cap empty. (d) Decide whether the `r0 = 6` difference-level linear-feasibility problem has a non-trivial solution at any reachable `L` (the obstruction at `L <= 18` is exact; `L >= 20` is infeasible with current resources).

**Branch and commit.** `research/506-s50-o1r06audit-20261223`, based on `origin/research/506-s50-o1r06-20261222`, merged with `origin/optimal-noisy` at `cd1fbcf3`; this note, its independent verifier and the O1 gap-map update are committed on it (signed).

## 3. AUDIT-STATUS for gap-map entry E10

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1R6-1-R-O1R6-6 (repairs applied on this review branch); every packet item passes after the repairs and O1 stays **OPEN**. The exact constraint-count obstruction is exact: at L <= 18 constraints outnumber 2^L variables, and at L >= 20 exact rational linear algebra on 2^L variables is infeasible. The general r0 pattern partial proof holds: for every r0 >= 4, r0 implies triple balance and S in TB; FS(r0) is open at every r0 in [4,L]; no C_506 witness is known at any r0.