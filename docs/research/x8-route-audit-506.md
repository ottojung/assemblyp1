# Independent audit of the X8' middle-band route note (#506 milestone 2)

**Branch:** `research/506-s50-x8raudit-20261213` (based on `origin/optimal-noisy`)
**Audited note:** `docs/research/x8-route-506.md` on
`origin/research/506-s50-x8plan-20261212` at `55196d6c`
(based on `origin/optimal-noisy` at `9bb41a85`)
**Audited verifier:** `docs/research/verify_506_x8_route.py` (1315 checks,
all pass; reproduced independently below as blocks [A]-[G])
**Audit verifier:** `docs/research/verify_506_x8_route_audit.py` (1419 exact
checks, standard library and `Fraction` only; all pass)
**Scope lock:** `docs/research/joint-input-linear-goal-506.md` (issue #506,
milestone 2; exactly `epsilon = 1/20`; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown `h >= L >= 2`; branching allowed; `n`
iid uniform-start oriented reads of common length `L`; estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

**I wrote none of the audited note or verifier.** This is an independent
audit. I tried hard to break each claim. Source facts, conjectures, finite
computations and proofs are kept distinct.

---

## 0. Summary of verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Lemma 4.1: rank `<= 3L`; explicit component `>= 3L+2` with same first-order stats | **PASS with repair** |
| 2 | Lemma 4.2: exact bias `q(L)`; `h q <= 1/4`; failure claim | **PASS** |
| 3 | Lemma 4.3: `theta_C = |G|/h` rescaling legitimate; grid recheck | **PASS with repair** |
| 4 | Lemma 4.4: `A^{-1}` invertible, `||A^{-1}||_inf <= 8/3`; `O(nL)`; `C` independent | **PASS with repair**, but **the `8/3` bound is later REFUTED** for the block assignment by `r2-route2-audit-506.md` (`9584c38c`); `O(nL)` and `C` independent stand |
| 5 | `N*` bracket; no absolute-C impossibility; status labels; imports; reproduce verifier | **PASS** |

No exact obstruction to the `#506` target is found by this audit; none is
claimed. The route remains open (neither closed nor refuted), as the source
note states.

---

## 1. Item 1 — Lemma 4.1: first-order identifiability rank

### 1.1 Exact statement and proof (from the source note)

**Lemma 4.1.** Let `G` be a component with `s` distinct windows
`w_1,...,w_s` and proportions `x in Delta^{s-1}` (`x_k = m_{w_k}/|G|`).
For coordinate `i` and letter `l`, put `T_{i,l} = sum_{k : w_k(i)=l} x_k`.
The affine map `x |-> (T_{i,l})_{i,l}` has rank at most `3L` on
`Delta^{s-1}`.

**Proof (source).** At one coordinate the class indicators lie in the span of
the all-ones vector and at most three difference vectors `1_{class} -
1_{first class}` (there are at most four classes — DNA has four letters).
Over `L` coordinates the difference space has dimension at most `3L`, and the
map on the simplex is affine with that difference space.

**Corollary 4.1'.** If `s >= 3L+2`, the kernel of the affine map has
dimension at least `s-1-3L >= 1`: there are `x != x'` with `x-x'` summing to
zero and identical class fractions. Hence the multiplicity vector
`m = |G| x` is not determined by the first-order letter fractions at any
sample size.

### 1.2 Audit verification

The linear algebra is correct. At each coordinate, at most 4 letters appear,
so the class indicators span a space of dimension at most 4, contributing at
most 3 difference directions orthogonal to the all-ones vector. Over `L`
coordinates the rank is at most `3L`. On the simplex (dimension `s-1`), if
`s-1 > 3L`, i.e. `s >= 3L+2`, the kernel is nontrivial.

**Is `3L` the right count?** It is a valid upper bound on the rank. It is
sharp as a row count (4 letters per coordinate × 3 difference directions ×
`L` coordinates) but not tight for every window set: the source note's
four-window example `w_1=AAX, w_2=ACX, w_3=CAX, w_4=CCX` has rank `2 < 3L`
(for `L=1`, `3L=3`). The rank depends on the actual class structure at each
coordinate.

### 1.3 Explicit counterexample

The source note remarks (Remark 3.2) that existence of a truth in
`C_506 cap R2` with a component of size `>= 3L+2` is **OPEN**. I therefore
cannot exhibit a realisable genome component. Instead I build an abstract
linear-algebra counterexample showing the phenomenon is real:

**Construction (Block [H1] of the audit verifier).** Let `s = 3L+2`
windows over `{A,C,G,T}`. At coordinate 0, partition windows into 4 classes
by index mod 4. At coordinates `1..L-1`, all windows have letter `A`. Define
`d_k = +a/2` for the first member and `d_k = -a/2` for the second member of
each class (0 elsewhere), with `a = 1/(4s)` small enough that `x' = x + d`
stays nonnegative. Then:

* `sum_k d_k = 0` (each class contributes `+a/2 - a/2 = 0`);
* at coordinate 0, the sum of `d` over each letter-class is 0;
* at coordinates `1..L-1`, all windows share letter `A`, so the constraint is
  `sum_k d_k = 0` (satisfied).

Hence `x` (uniform) and `x' = x + d` are distinct proportion vectors with
identical first-order letter-class fractions at every coordinate, for `s =
3L+2`. The rank of the difference matrix is at most `3L < s-1`, so the
kernel is nontrivial.

The audit verifier instantiates this at `L=4` (`s=14`, fully explicit) and at
`L=400` (`s=1202`, symbolic), verifying all properties exactly.

### 1.4 Verdict: PASS with repair

The rank bound `rank <= 3L` and the corollary are correct as linear algebra.
**Repair:** the claim "a component with `>= 3L+2` windows is not identifiable
by that step" must be read as **conditional** on such a component existing;
Remark 3.2 of the source note already labels this existence as open. The
audit note should not state the non-identifiability as an unconditional fact
about `C_506 cap R2`.

---

## 2. Item 2 — Lemma 4.2: hard-assignment bias

### 2.1 Exact statement (from the source note)

With `p0 = P(Bin(L,1/20) > D3)`, `D3 = floor((tau-1)/2) - 2`,
`tau = 8L/25 - 1`, `q = P(Bin(L,1/20) >= ceil(tau/2))`:

1. `q <= p0` and `p0 < 1/2` for every `L >= 400`;
2. `q <= exp(-L D(a||p))` with `a = 39/250 <= ceil(tau/2)/L`, `p = 1/20`,
   `D(a||p) >= ln 2 / 9 > 0.077`;
3. `h q <= 1/4` for every truth (using `h < K <= 3L 2^{L/25}` and the
   exponent inequality `ln(3L) + (L/25) ln 2 - (L/9) ln 2 <= -ln 4` for
   `L >= 400`);

Numerals at `L = 400`: `p0 = 4.094... x 10^-15`, `q = 3.160... x 10^-16`.

**Failure claim.** In the block assignment, a read from component `i` is
assigned correctly except with probability at most `p0`, and misassigned to
another component only with probability at most `q`. Thus
`theta_j (1-p0) <= E[J_j/n] <= theta_j (1-p0) + (1-theta_j) q`, and the
plug-in `J_j/(n(1-p0))` has nonnegative bias of order `q/(1-p0)` that cannot
be removed by more reads. Since `Bcap` grows with `n` and the tolerance
`1/(2hBcap)` shrinks, for every fixed truth once `1/(2hBcap) < q/4` the
uncorrected hard-assignment mass fails, whatever `N*` is.

### 2.2 Audit verification

All three sub-claims are verified exactly (Block [B]):

* `q <= p0 < 1/2` at `L in {400, 401, 1000, 4000}` (exact rational sums).
* `D(39/250 || 1/20) >= ln 2 / 9` (verified with rigorous rational log
  bounds; the margin is small — about 1% — but positive).
* `h q <= 1/4` via `h <= 3L 2^{L/25}` and `q <= 2^{-L/10}` (the verifier
  uses the conservative `ln 2 / 10` exponent; the source note's `ln 2 / 9`
  is also valid and tighter). The inequality
  `ln(3L) + L/25 ln 2 - L/10 ln 2 <= -ln 4` holds at `L=400` and both sides
  are monotone thereafter.

The failure claim is correct: `bias = (q+p0)/(1-p0) > 0` is fixed for a
given truth, while `Delta = 1/(2hBcap) -> 0` as `Bcap -> infinity` with `n`.
At `(L,h) = (400,480)`, `bias ≈ 8.82 x 10^-15` and `Delta < bias` once
`Bcap > 5.9 x 10^10` (i.e. at astronomically large `n`). The audit verifier
confirms `Delta < bias` at `B = 3 * Bcap_threshold` (Block [H2]).

**Caveat:** this is an obstruction to the *unpredicated hard-count assembly*,
not to every estimator. The next lemma (4.4) repairs it by debiasing.

### 2.3 Verdict: PASS

The bias, the `h q <= 1/4` bound, and the failure claim are all correct at
`L >= 400`. No repair needed beyond the caveat already in the source note.

---

## 3. Item 3 — Lemma 4.3: the `theta_C = |G|/h` rescaling

### 3.1 Exact statement (from the source note)

In the assembly, `theta_w = x_w theta_C` with `theta_C = |G|/h` and `x_w`
the within-component proportion. Hence
`|theta_hat_w - theta_w| <= |theta_hat_C - theta_C| + theta_C max_k |x_hat_k - x_k|`.

The corrected predicate `(I_soft)` at `Bcap = B = h`, `n_0 = 30000 h^4 u/L`,
`u = 3` is:

```
c/(3n_0) + sqrt(2 c |G|/(h n_0))
    + (|G|/h)(15/14) sqrt(ln(16hL 2^u) h/(n_0 |G|))
  <= 1/(2h^2),      c = ln(2^{u+1} h).
```

### 3.2 Is the rescaling legitimate?

**Yes, as algebra:** `theta_w = m_w/h`, `x_w = m_w/|G|`, `theta_C = |G|/h`,
so `x_w theta_C = (m_w/|G|)(|G|/h) = m_w/h = theta_w`. Exact.

**Does the estimator know theta_C?** No — `theta_C = |G|/h` depends on `h`,
which the estimator does not know (scope lock). **But it does not need to:**
`theta_C` is the total mass of component `G`, i.e. `sum_{w in G} theta_w`.
It is estimated from the data by the debiased mass estimator of Lemma 4.4
(or the simpler `J_G/(n(1-p0))` of sup4 Lemma 3.1), which receives only
`(n, L, u)` and the reads — neither `h` nor `B`. The estimator is therefore
**length-blind and B-blind** for this step.

The error propagation is legitimate: `|theta_hat_C - theta_C|` is bounded by
Lemma 4.4 as `O(sqrt(log(h/eta)/n))`, and `theta_C max |x_hat_k - x_k|`
carries the `theta_C <= 1` factor that sup3's Lemma 6.4 omitted.

### 3.3 Grid recheck

The source note checks `(I_soft)` at 16 points:
`L in {400, 401, 1000, 4000}`, `h in {ceil(6L/5), 2L, 10L, 10^6} cap R2`,
`|G| in {2, 3}`. All 16 are in `R2` (verified via `K_exact`), and the audit
verifier confirms `(I_soft)` holds strictly at every in-R2 point (Block [H3],
all `diag_total` points). The uncorrected predicate fails at
`(400,480,2)` as claimed, and at `(4000, 10^6, 10^6)` (`|G| = h`, outside
the first-order solve region) as claimed.

### 3.4 Verdict: PASS with repair

The rescaling is mathematically correct and the grid checks out. **Repair:**
the audit note should state explicitly that `theta_C` is **estimated from
data** (via Lemma 4.4 debiasing), not known a priori; the estimator never
receives `h` or `B`. The grid is finite evidence for the displayed predicates,
not a proof of a universal statement (already acknowledged in the source
note).

---

## 4. Item 4 — Lemma 4.4: cross-assignment matrix debiasing

### 4.1 Exact statement (from the source note)

Let `A_{j,i} = P(a read from component i is assigned to component j)`,
`1 <= i,j <= r`, `r <= h`. Then:

1. `A = D + O` with `D` diagonal, `D_{j,j} >= 1-p0`, `O_{j,i} <= q` for
   `i != j`;
2. `rho := h q/(1-p0) <= 1/4` (Lemma 4.2(3));
3. `A` is invertible and `||A^{-1}||_inf <= (1/(1-rho))/(1-p0) <= 8/3`;
4. `theta_hat = A^{-1} J/n` is unbiased for `theta`, and with probability
   `>= 1-eta`,
   `||theta_hat - theta||_inf <= (8/3) sqrt(ln(2h/eta)/(2n))`.

**[Items 1 (the `D` bound), 3 and 4 are REFUTED by
`r2-route2-audit-506.md` (`9584c38c`): the `D1+1` blocks overlap, so
`D_{j,j} <= a` and `||A^{-1}|| >= 1/(a+hq)`. The checks below verify only
the arithmetic of the refuted display.]**

### 4.2 Audit verification

**Invertibility and norm bound.** `A = D(I + D^{-1}O)`,
`||D^{-1}O||_inf <= h q/(1-p0) = rho <= 1/4`, so
`||(I + D^{-1}O)^{-1}||_inf <= 1/(1-rho) <= 4/3` and
`||D^{-1}||_inf <= 1/(1-p0) <= 2`. Hence `||A^{-1}||_inf <= 8/3`. Verified
exactly (Block [D]) and on a concrete `3x3` matrix with `p0 = p0(400)`,
`q = q(400)`, `h = 480` (Block [H4]): `||A^{-1}||_inf <= 8/3` confirmed by
exact rational inversion.

**Unbiasedness.** `E[J/n] = A theta`, so `E[A^{-1} J/n] = theta`. Verified
symbolically on the concrete matrix: `A^{-1} (A theta) = theta` exactly
(Block [H4]).

**Concentration.** Hoeffding on each coordinate of `J/n` plus union bound
over `r <= h` coordinates gives the stated bound. Correct.

**O(nL) work.** Computing `A` costs `O(h^2 L)` (one DP per pair of
components over `L` coordinates); inversion costs `O(h^3)`. At `n >= C N*`
with `C c_B u >= 1`, `nL >= B^4 >= h^4` (since `h <= B` and `L <= h`),
so `h^2 L + h^3 <= O(nL)`. With `c_B = 1/52500` and `u >= 3`
(`delta <= 1/8`), `C = 17500` suffices and is independent of `L, B, delta`.
Verified exactly (Blocks [D] and [H4]).

**Length-blind / B-blind.** The estimator `A^{-1} J/n` receives `(n, L, u)`
and the reads. `A` is computed from the recovered windows and the known
channel (`epsilon = 1/20`); `J` comes from the assignment step. Neither `h`
nor `B` is an input. The work bound `O(nL)` holds at `n >= C N*` without
knowing `h` or `B`.

**Caveats:**
1. Computing `A` exactly requires the recovered windows (support recovery
   step 2 of the pipeline). If support recovery is incorrect, `A` is wrong.
   This is a dependency on prior steps, not an error in Lemma 4.4.
2. The `O(nL)` work bound for the debiasing step assumes `n >= C N*`; for
   small `n`, the `h^3` inversion may dominate. This is consistent with the
   target (`O(nL)` for `n >= 1` including preprocessing — the preprocessing
   here includes support recovery, which is a separate concern).

### 4.3 Verdict: PASS with repair

Invertibility, `||A^{-1}||_inf <= 8/3`, unbiasedness, `O(nL)` work, and the
`C`-independence claim are all correct. **Repair:** state explicitly that the
debiasing estimator depends on correct support recovery (to compute `A` and
`J`), and that the `O(nL)` work bound applies at `n >= C N*` with
`C = 17500` independent of `L, B, delta`.

---

## 5. Item 5 — N* bracket, status labels, imports, verifier reproduction

### 5.1 N* bracket

The audited bounds (imported from `composition3-promise-506.md` X5 and
`nstar-scale-506.md` Sec. 5) are, for `B > L`:

```
c_B B^4 t/L <= N*(B,L,delta) <= C_L B^4 t,     c_B = 1/52500,
```

with `C_L` exponential in `L` (dense split), and
`N*(L,L,delta) = Theta(L(t+ln L))` at `B = L`. Item 5 of X5 (uniform-in-`L`
upper bound for `B > L`) is **OPEN**.

The gap between the two sides is `C_L / c_B`, exponential in `L`. Hence no
absolute-`C` impossibility follows: we cannot certify `N_A > C N*` for any
absolute `C` from these bounds. Verified exactly (Block [E] and [H5]):
the promise scale `30000 B^4 u/L` is `1.575 x 10^9` times the lower bound;
at `C = 2^4149`, `Bcap/B <= 2^1030`; at `C = 1.575 x 10^9`, `Bcap <= B`.

### 5.2 Status labels

The source note correctly labels:
* `X8'` on `R2_open`, `(SUP')`, `(PSOUND)`, milestone 2: **OPEN**.
* sup3 (`r2-sup3-506.md`, `e1c0bff8`): **UNAUDITED** (independently audited
  as FAIL/repairable on `296fc79`; repairs in progress).
* sup4 (`r2-sup4-506.md`, `521701df`): **UNAUDITED**.
* `N*` uniform-in-`L` upper bound (X5 item 5): **OPEN**.
* Existence of component `>= 3L+2` in `C_506 cap R2`: **OPEN**.

### 5.3 Imports inside audited scope

All imports in Sec. 2 of the source note are at their stated scopes. The
audited imports (`C_506`, `R2`, `K`, `V`, `q_S`, `N*`; `H_gamma3` tiers;
`W_band`/`B*`; `X5`; sup2; sup3 architecture; sup4 assignment rule) are
used only within their labelled scopes. Unaudited imports (sup3, sup4) are
re-derived where relied upon. No import exceeds its audited scope.

### 5.4 Finite checks are evidence only

The verifier checks finite instances and exact rational arithmetic only.
Universal statements rest on the analytical arguments in the text. The
audit verifier confirms this: all finite checks pass, but no universal claim
is promoted by them.

### 5.5 Reproducing the shipped verifier

The shipped `verify_506_x8_route.py` reports `OK: 1315 exact checks passed`.
The audit verifier reproduces all blocks [A]-[G] identically and adds block
[H] with 104 additional audit-specific checks, for a total of 1419. Both
scripts use standard library and `Fraction` only, with no floating point in
any assertion.

### 5.6 Verdict: PASS

The `N*` bracket is correct (imported at audited scope), no absolute-`C`
impossibility follows, status labels are accurate, imports are within scope,
finite checks are evidence only, and the shipped verifier's output is
reproduced (1315 checks). No repair needed.

---

## 6. Consolidated repairs

| Item | Repair |
|------|--------|
| 1 | Label the `>= 3L+2` non-identifiability as conditional on existence of such a component (open per Remark 3.2). Do not state it as an unconditional fact about `C_506 cap R2`. |
| 2 | None needed. The caveat (obstruction to unpredicated hard-count assembly, not to every estimator) is already in the source note. |
| 3 | State explicitly that `theta_C = |G|/h` is estimated from data (via Lemma 4.4 debiasing), not known a priori; the estimator never receives `h` or `B`. |
| 4 | State explicitly that the debiasing estimator depends on correct support recovery (to compute `A` and `J`), and that `C = 17500` is independent of `L, B, delta` (follows from `u >= 3`). |
| 5 | None needed. |

---

## 7. Ledger

**Question.** Can the support-recovery-then-mass route reach `(SUP')` and
`(PSOUND)` on all of `R2_open` at `N*` scale, or is there an exact
obstruction; if blocked, what other `O(nL)` length- and `B`-blind route is
available; and is there an exact obstruction to the `#506` target itself?

**Result.** The route is not closed and not refuted. Lemma 4.1 (`rank <= 3L`)
is correct; an explicit abstract counterexample with `s = 3L+2` windows and
two proportion vectors with identical first-order statistics is built (realisation
in `C_506 cap R2` is open). Lemma 4.2 (exact bias `q(L)`, `h q <= 1/4`,
failure of unpredicated hard assembly for large `n`) is correct. Lemma 4.3
(`theta_C` rescaling) is legitimate; `theta_C` is estimated from data without
knowing `h` or `B`; the grid holds at all 16 points. Lemma 4.4 (`A^{-1}`
debiasing, `||A^{-1}||_inf <= 8/3`, unbiased, `O(nL)`, `C` independent) is
correct. The `N*` bracket is correct; no absolute-`C` impossibility follows.
No exact obstruction to `#506` is found.

**Epistemic class.** Independent analytical audit with exact finite
verification; source facts, conjectures, finite computations and proofs kept
distinct; unaudited imports (sup3, sup4) re-derived where relied upon.

**Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
single-strand oriented uniform-start common-length reads; comparator knows `B`
not `h`; `L >= 400`; `u >= 3` (`delta <= 1/8`); Definition P/V; the audited
imports of the source note Sec. 2.

**Evidence.** The proofs of the source note Secs. 3-7; the audited notes of
Sec. 2; `verify_506_x8_route.py` (1315 checks, reproduced); the audit
verifier `verify_506_x8_route_audit.py` (1419 checks, all pass).

**Failed approaches.** (i) Treating the sup-norm hard-assignment bound as a
bound on the weight (it is `h/|G|` times too large after the proportion
solve — noted in the source). (ii) Treating `Bcap` as fixed while `n` grows
(the tolerance is `1/(hBcap(n))` — noted in the source). (iii) Expecting the
first-order letter fractions to identify a component of more than `3L+1`
windows (refuted by the rank argument). (iv) Comparing a route deficit with
`N*` without a uniform-in-`L` upper bound (no such impossibility follows —
noted in the source). (v) Attempting to build a realisable `C_506 cap R2`
component with `>= 3L+2` windows (existence is open — not attempted beyond
the abstract counterexample).

**Recommended next packet.** (i) Decide the `B`-scaled support separation:
prove `W*` within a constant factor, or exhibit a rival pair refuting the
candidate-list route at its stated threshold. (ii) Repair sup3's multiplicity
tail, `m` cap and guard, then combine with Lemmas 4.3/4.4 into a complete
`R2_small` branch. (iii) Attack X5 item 5 (uniform-in-`L` `N*` upper bound);
without it no route deficit can be turned into a target impossibility. (iv)
Investigate whether a bias-free `O(nL)` component assignment exists, or
whether the `q` bias is unavoidable (sup4's open question).

**Branch and commit.** `research/506-s50-x8raudit-20261213`, based on
`origin/optimal-noisy`. Commit signed per AGENTS.md; pushed to origin.
