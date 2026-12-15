# Sampling cost of `H_SUM^eta` at `eps = 1/20`: Hoeffding sufficient counts exceed `O(nL)` by `Theta(L/b)`; computability stays open (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note, not independently audited.** Packet `hsum-eta`
(issue #506, milestone 2), branch `research/506-s50-hsumeta-20261214`,
based on `origin/optimal-noisy` at `4aeeede9`. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) —
exactly `eps = 1/20` symmetric substitution, primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads
of common length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output. No other noise rate is considered; no general lower bound and
no milestone completion is claimed.

Question: Theorem ETA-SUFF of [x10-r1-hsum-506.md](x10-r1-hsum-506.md)
`§3` reduces BRANCH-CHI `(P-complete)` at `h = L = B` to the weakened
hypothesis `H_SUM^eta(b,B0)`: normalized class sums to additive error
`eta = 3/(20b)` in worst-case `O(nL)` time. Can sampling (triple
sampling, position reuse, capped reads) supply the `eta`-sums inside
the `O(nL)` budget, or does the sampling analysis already show the
standard sufficient counts do not fit? What is the exact union-bound
budget over the competitor classes?

## 0. Verdict

| Item | Verdict | Where |
|---|---|---|
| `H_SUM^eta(b,B0)` statement | Imported verbatim from the hsum note, repaired by R-H1 (`eta = 3/(20b)`, `O(n0 L)` time at branch scale `m = n0`, `O(L)` words) | `§1` |
| Hoeffding sufficient triple-sampling total | `sum_J s_J >= (100/9) b L^2 (L-2)(u+5)` binary inspections (lower bound on the *sufficient* count; dropping `ln(2M)`); scope-lock input at capped reads is `<= (10^7 b^2 L(u+ln L)+1)L`; ratio `Theta(L/b)`, unbounded in `L` | Theorem SAMP (`§2`), **proved here** |
| Position-reuse (`t`-sampling across lags) | Hoeffding sufficient sampled positions `>= (100/9) b^2 L^2 (u+5) > L` for every `b >= 1`, `u >= 3`, `L >= 1`: more positions than exist; exact scan of all `L` positions is cheaper than the sufficient count | Theorem SAMP (`§2`), **proved here** |
| Union-bound budget | At most `M = ceil((L-2)/b) <= L` competitors; sketch failure `delta_sk` must fit inside the `2^{-(u+4)}` allocation alongside statistical `2^{-(u+5)} + 2^{-(u+5)}` | `§3` |
| Replication route | `eta = 3/20 < 1/2` at `b = 1` rounds to exact integers, but at cost `m0 L = Omega(L^2 log L)` with `m0 = ceil(10^7 L(u+ln L))`; no linear-time convolution from `H_SUM^eta` | `§4`, counts checked |
| `H_SUM^eta` computability in `O(nL)` | **Open.** The sampling calculations are *sufficient-condition* counts (Hoeffding upper-tail shape); they show the naive sampling route does not fit, not that no algorithm fits | `§5` |
| Exact `H_SUM` | Equivalent to linear-time binary cross-correlation (imported EQUIV); neither proved nor refuted | `§5`, imported |

So this packet finishes the sampling analysis named in the hsum-eta
task: the standard per-class sampling budget sums to `Theta(L/b)`
times the available read budget, and the `t`-reuse sufficient count is
unsatisfiable within the population. Neither is an impossibility proof:
Hoeffding gives a sufficient sample size, not a necessary one. The
single remaining hypothesis of BRANCH-CHI `(P-complete)` is still
`H_SUM^eta`, still open as a computability statement. **No milestone
is complete.**

Companion verifiers:
[`verify_506_x10_r1_hsum_eta.py`](verify_506_x10_r1_hsum_eta.py)
(exact integers/`Fraction`s; 47 checks) and
[`verify_506_x10_r1_hsum_eta_timing.py`](verify_506_x10_r1_hsum_eta_timing.py)
(illustrative timings; asserted statements are exact op counts).

Labels: **proved here**, **imported audited**, **verified finite**
(listed instances only), **open**, **context**.

## 1. Exact setting (imports)

Throughout `eps = 1/20`, `x0 = 19/20`, `y0 = 1/60`, `B0 = 2000`,
`L1 = 5000`. `R1 (3C)` word family, lag set
`A_x = Z_L \ {0,-x}` with `|A_x| = L-2`, balanced consecutive
partition into `M = ceil((L-2)/b)` classes of size `<= b`, per-read
triple counts `F_a(u) = #{t : u_t = u_{t+x} = u_{t+x+a} = 1}`, and
normalized class sums `X_J = (1/m) sum_r (1/|J|) sum_{a in J} F_a^{(r)}`
are as in [x10-r1-hsum-506.md](x10-r1-hsum-506.md) `§1` (imported).
Branch-scale reads `m = n0 = ceil(C_s L (u + ln L))`, `C_s = 10^7 b^2`,
`u >= 3`, are as in ETA-SUFF (imported). The branch abstains for
`n < n0` (R-H1); when `n >= n0` exactly `n0` reads are supplied to
`H_SUM^eta`.
Hypothesis `H_SUM^eta(b,B0)` (imported verbatim from the hsum note,
repaired by R-H1): defined **only** at the branch scale
`m = n0(L,u) = ceil(C_s L (u + ln L))`, `C_s = 10^7 b^2` — the only
scale BRANCH-CHI invokes (stage 1 at `xhat` on `n_cap = n0` reads when
`n >= n0`). Output `X~_J` for every class with
`max_J |X~_J - X_J| <= eta := 3/(20b)` in worst-case `O(n0 L)`
word-RAM time and `O(L)` words of streaming space, on inputs
`(reads, L, x, b)` with exactly `n0` reads. Deterministic worst-case
error is required as stated; a Monte Carlo sketch with failure
`delta_sk > 0` satisfies a strictly different (randomized) statement
`H_SUM^eta-rand`, whose failure must be folded into the `2^{-(u+4)}`
budget (`§3`); no such randomized variant is claimed here.

**Branch-scale restriction (R-H1).** The branch abstains for `n < n0`,
preserving the `O(nL)` work bound (no completeness is required below
`N_q >= n0`). The universal-`m` variant (every supplied number of reads)
is *not* the hypothesis used here: at `m = 1`, each `X_J` is an integer
divided by `|J| <= b`, and an `eta`-accurate `X~_J` satisfies
`| |J| X~_J - (integer) | <= |J| eta <= 3/20 < 1/2`, so rounding
recovers the exact class sums in `O(L)`, making universal-`m`
`H_SUM^eta` EQUIV-strength (exact `H_SUM` iff linear binary
cross-correlation), not a weakening. This collapse is why the hypothesis
is restricted to `m = n0`; strictness of the branch-scale version
relative to EQUIV remains open.

Imports used: (I-GAPR) gap `>= (3/5)/b_max`, (I-VAR) class-difference
variance `<= 2000L` and range `<= 2L`, (S-BERN) Bernstein,
(I-GATE) `n0 <= 2*10^15 b^2 N*`, (I-KINDS) kinds (i)-(iv) costs
`Theta(nL^2/b)`, `Theta(nL log L)`, `Theta(nL^2)`, `Theta(nL^2/w)`,
(I-REF) refuted first-stage shapes (`ANCHOR-POS`, `SVOTE`,
`SPARSE-EXACT`, `BLOCK_M` fixed `M`, `A0`, scoped `SS-FFT`, `UC` /
`ADAPT-UC`, HT thinning PSK\* sub-range, `STAGE1-BLOCK` at
`n1 <= 2^{-27} L ln L`), all from the hsum note `§1.4` and its cited
bounded/fast notes (imported audited). EQUIV (exact `H_SUM` iff
linear-time binary cross-correlation) and ETA-SUFF (same `n0`, gates,
`2^{-(u+4)}` allocation under deterministic `eta` error) are imported
proved statements of the hsum note.

## 2. Theorem SAMP: Hoeffding sufficient sampling counts do not fit `O(nL)`

Write the normalized per-read class mean as `mu_J^{(r)} = X_J^{(r)}/L`,
where `X_J^{(r)} = (1/|J|) sum_{a in J} F_a^{(r)} in [0,L]`, so
`mu_J^{(r)} in [0,1]` is the mean of the `L|J|` binary triple
indicators `Y_{t,a} = u_t u_{t+x} u_{t+x+a}`. Averaging over `m` reads,
`mu_J = X_J/L in [0,1]`. Estimating `X_J` to `eta` is estimating
`mu_J` to `eps_hat := eta/L = 3/(20bL)`.

**Theorem SAMP (proved here).** *Fix `b >= 1`, `u >= 3`. Let
`delta = 2^{-(u+5)}` (one half of the stage budget, `§3`) and
`M = ceil((L-2)/b)`. Any estimator that certifies
`max_J |X~_J - X_J| <= eta` via the Hoeffding union shape
`Pr[|muhat_J - mu_J| >= eps_hat] <= 2 exp(-2 s_J eps_hat^2) <= delta/M`
per class needs, per class, at least*

```
s_J >= (L^2/(2 eta^2)) ln(2M/delta) = (200/9) b^2 L^2 ln(2M/delta),
```

*binary triple inspections, hence with `ln(2M/delta) >= (u+5) ln 2 >
(u+5)/2` (certified `ln 2 > 1/2`, verifier [B])*

```
s_J >= (100/9) b^2 L^2 (u+5),   sum_J s_J >= (100/9) b L^2 (L-2)(u+5).
```

*At branch-scale reads (`m = n0`) the scope-lock input size is
`n0 L <= (10^7 b^2 L (u + ln L) + 1) L`. At `L = 2^k`,
`ln L < 7k/10` (certified `ln 2 < 7/10`), so*

```
sum_J s_J / (m0 L) >= [(100/9) b L^2 (L-2)(u+5)]
                       / [(10^7 b^2 L (u+7k/10) + 1) L] = Theta(L/b),
```

*unbounded in `L` at fixed `b`. The same Hoeffding shape applied to
`t`-reuse (sample `s_t` positions `T0`, reuse across all lags of the
class; per-position slice `Z_t = sum_{a in J} Y_{t,a} in [0,|J|]`,
normalized `W_t = Z_t/|J| in [0,1]`) needs
`s_t >= (100/9) b^2 L^2 (u+5) > L` for every `b >= 1`, `u >= 3`,
`L >= 1`: more distinct positions than the read contains.*

*Proof.* `1/(2 eps_hat^2) = L^2/(2 eta^2)` by definition of `eps_hat`;
`eta = 3/(20b)` gives `L^2/(2 eta^2) = (200/9) b^2 L^2` exactly
(verifier [B] checks the identity `1/(2 eta^2) = 200 b^2/9`).
Hoeffding for `[0,1]` means gives the per-class sufficient `s_J`
displayed. `ln(2M/delta) = ln(2M) + (u+5) ln 2 >= (u+5)/2` uses only
`ln(2M) >= 0` and the certified `ln 2 > 1/2`
(`e^{1/2} < 2` by exact series upper bound, verifier [B]); no upper
bound on `M` is needed for this direction. Summing over `M` classes
with `M >= (L-2)/b` gives the total. The input-size upper bound is
`m0 = ceil(C_s L (u+ln L)) <= C_s L (u+ln L) + 1` with
`C_s = 10^7 b^2`. At `L = 2^k`, `ln L = k ln 2 < 7k/10` by the
certified `ln 2 < 7/10` (`e^{7/10} > 2` by exact series lower bound).
Dividing gives the ratio; its leading term is
`(100/(9*10^7))(L/b)((u+5)/(u+7k/10))`, i.e. `Theta(L/b)` with an
absolute constant, unbounded as `L -> infty` at fixed `b`. The
`t`-reuse count is the same Hoeffding number (one `[0,1]` sample per
position), and `(100/9) b^2 L^2 (u+5) >= (800/9) L^2 > L` for
`b >= 1`, `u >= 3`, `L >= 1`. `[]`

Remarks. (1) This is a *sufficient-condition* calculation: Hoeffding's
`2 exp(-2 s eps^2)` is one particular upper-tail shape. A smaller
sample might suffice under a sharper analysis (Bernstein with the true
variance, non-uniform sampling, or an estimator that is not a plain
sample mean). Hence SAMP shows the naive sampling route does not fit;
it is not a lower bound against all estimators and none is claimed.
(2) Counting in full-`F_a` evaluations is strictly worse: each
evaluation costs `L` binary inspections (scan over `t`), so per-class
`Omega((L^2/eta^2) log)` binary cost becomes `Omega((L^3/eta^2) log)`
if evaluations are not shared, and sharing evaluations across lags is
exactly the full profile (kind (i), `Theta(L^2)` per read). (3) The
`Theta(L/b)` overage is in the same spirit as the FFT `Theta(log L)`
overage (imported hsum `§4.2`) but polynomially larger; both are
proof-relative remarks about named algorithmic shapes, not
obstructions. (4) Deterministic `H_SUM^eta` is the statement used by
ETA-SUFF; a randomized sketch would additionally need its failure
budget accounted (`§3`).

## 3. Union-bound budget over competitor classes

There are at most `M = ceil((L-2)/b) <= L-2 < L` competitor classes
(`b >= 1`; verifier [C] checks `M <= L` on instances; the inequality
is elementary). ETA-SUFF applies Bernstein per competitor at deviation
`t0 = 3/(10b)` with exponent `>= 224 (u+ln L)` and union-bounds over at
most `L` competitors, reaching stage-1 failure `<= 2^{-(u+5)}`;
refinement contributes `<= 2^{-(u+5)}`; total `2^{-(u+4)}` (imported;
verifier [C] rechecks the halving shape). If a randomized class-sum
sketch with failure `delta_sk` were used instead of deterministic
`eta`-sums, the total would become `2^{-(u+4)} + delta_sk` unless the
budget is re-split (e.g. three thirds `2^{-(u+5)}` each with adjusted
exponents, not done here). In Hoeffding-sampling language this forces
per-class sketch failure `<= delta_sk/M` with
`delta_sk <= 2^{-(u+5)}`, i.e. `ln(2M/delta_sk) >= (u+5) ln 2` as used
in `§2`. Verifier [C] checks `M <= L` and the halving identities with
exact `Fraction`s; no floating point enters.

## 4. Replication route (no linear-time convolution from `H_SUM^eta`)

At `b = 1`, `eta = 3/20 < 1/2` (verifier [D]), so rounding an
`eta`-accurate normalized sum determines the exact integer profile.
Replicating one read `m0 = ceil(10^7 L (u+ln L))` times and applying a
hypothetical `H_SUM^eta` algorithm costs `O(m0 L) = Omega(L^2 log L)`
(`m0/L = 10^7(u+ln L)` unbounded; verifier [D] checks the identities
and `m0 >> L`). The scope-lock budget at `n = m0` is itself
`Theta(m0 L)`, so this route is allowed but yields convolution only in
`Omega(L^2 log L)`, not in `O(L)`. Hence EQUIV-type hardness for exact
sums does not transfer to the `eta` version (imported hsum `§4.3`;
counts rechecked here). Whether any `O(nL)` algorithm outside kinds
(i)-(iv) and (I-REF) computes the `eta`-sums is precisely the open
`H_SUM^eta` (`§5`).

## 5. Exact remaining open set

1. **`H_SUM^eta(b,B0)` computability** (weakest form): an `O(n0 L)`-time,
   `O(L)`-space algorithm for the normalized class sums to additive
   error `3/(20b)` at the branch scale `m = n0(L,u)`, on branch-scale
   inputs (exactly `n0` reads), outside kinds
   (i)-(iv) and the refuted first-stage shapes (I-REF). Single
   hypothesis of BRANCH-CHI `(P-complete)` at the slice. **Open.**
2. **Exact `H_SUM(b,B0)`**: equivalent to linear-time binary
   cross-correlation for every fixed `b` (imported EQUIV). Open in both
   directions; no lower bound known.
3. `B > L` completeness for a bounded branch: open (imported).
4. `X9'` on `R1reg \ W_R1` (leaf O3 proper), `R0`, `N_rem`: untouched.

Sampling shapes analyzed here (independent triple sampling,
`t`-reuse across lags, capped-read replication) join the list of
routes that do not fit or do not give linearity *under the stated
sufficient-count / counting analysis*; they are not impossibility
proofs. Sampled-anchor/position sketches of `ANCHOR-POS`/`SVOTE` type
remain refuted as estimators at the `N*` scale (I-REF), independently
of the accuracy with which their statistics are evaluated. No leaf
changes status. Milestone 2 is not complete.

## 6. Finite evidence

`python3 docs/research/verify_506_x10_r1_hsum_eta.py` (standard
library, exact integers/`Fraction`s, no floating point in decisions, no
randomness; 47 checks):

- **[A]** Eta-condition finite checks: exact class sums have error `0
  <= eta` on patterned small cases (`L in {6,7,8}`, `b in {1,2,3}`);
  a one-triple-per-class sketch `Xhat_J = L*Y_{0,0,a0}` exceeds `eta`
  on an explicit witness read found by exhaustive search over
  `{0,1}^L` (`L = 7, b = 2` and `L = 6, b = 1`). Finite difficulty
  witness only.
- **[B]** Hoeffding sufficient-cost arithmetic: certified brackets
  `1/2 < ln 2 < 7/10` by exact series bounds; identity
  `1/(2 eta^2) = 200 b^2/9`; per-class sufficient
  `(100/9) b^2 L^2 (u+5)` lower bound; total-vs-budget ratio exceeds
  `10x` at `L = 2^30` for `(b,u) in {(1,3),(2,3),(5,5),(1,8)}`
  (`Theta(L/b)` shape); `t`-reuse sufficient count exceeds `L`.
- **[C]** Union-bound bookkeeping: `M <= L` on instances;
  `2^{-(u+5)} + 2^{-(u+5)} = 2^{-(u+4)}` halving shape.
- **[D]** Replication counts: `eta(b=1) = 3/20 < 1/2` rounding validity;
  `m0/L = C_s(u+k/2)` growth and `m0*L = C_s L^2(u+k/2)` cost
  identities at `L = 2^k`; `m0 >> L`.

`python3 docs/research/verify_506_x10_r1_hsum_eta_timing.py`
(illustrative; asserted statements are the op counts): fixed-lag scan
scales linearly in `nL`; Hoeffding sufficient totals scale cubically
(`~8x` per doubling of `L`) against a quadratic budget scale, so the
ratio doubles per doubling. Finite evidence only.

## 7. Ledger

- **Question.** #506 milestone 2, exactly `eps = 1/20`, scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
  finish the sampling analysis for `H_SUM^eta` (total per-class
  sampling cost vs `O(nL)` read budget; union-bound budget
  `2^{-(u+4)}` over competitor classes).
- **Result.** (1) Theorem SAMP (**proved here**): Hoeffding sufficient
  binary-inspection total `>= (100/9) b L^2 (L-2)(u+5)` vs branch-scale
  input `<= (10^7 b^2 L(u+ln L)+1)L`, ratio `Theta(L/b)` unbounded;
  `t`-reuse sufficient positions exceed `L`. Both are sufficient-condition
  counts, not lower bounds. (2) Union budget recorded (`§3`): at most
  `M <= L` competitors; sketch failure must fit inside `2^{-(u+4)}`
  alongside `2^{-(u+5)} + 2^{-(u+5)}`. (3) Replication gives no
  linear-time convolution (`§4`). `H_SUM^eta` computability stays
  **open**; exact `H_SUM` stays equivalent to linear-time convolution
  (imported); no milestone completion.
- **Epistemic class.** Research note. Theorem SAMP is **proved here**
  from Hoeffding's inequality plus certified `ln 2` brackets; finite
  checks are **verified finite** evidence for listed instances only.
  Not independently audited; no Lean/kernel check.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; `R1 (3C)` at
  `h = L = B`, `L > L1`, `x in [1,B0]`; imports (I-GAPR), (I-VAR),
  (I-PEAK), (I-CHI), (I-GATE), (I-KINDS), (I-REF), EQUIV, ETA-SUFF at
  their audited scopes; word-RAM model as imported; per-fixed-`b`
  reading of `H_SUM^eta(b,B0)` at branch scale `m = n0(L,u)` (R-H1).
- **Evidence.** Sections 1-5; verifiers
  [verify_506_x10_r1_hsum_eta.py](verify_506_x10_r1_hsum_eta.py) (47
  exact checks) and
  [verify_506_x10_r1_hsum_eta_timing.py](verify_506_x10_r1_hsum_eta_timing.py);
  `python3 scripts/check-research-docs.py` passes; `git merge-tree`
  into `origin/optimal-noisy` clean (recorded at commit time).
- **Failed approaches.** Independent triple sampling: Hoeffding
  sufficient total exceeds the read budget by `Theta(L/b)`. `t`-reuse:
  sufficient positions exceed the population. Replication: valid
  rounding but `Omega(L^2 log L)` cost. FFT: exact but `Theta(log L)`
  over budget at `n = n0` (imported). Subsampled FFT breaks the audited
  union-bound proof (imported, proof-relative). None is a lower bound.
- **Recommended next packet.** (a) `H_SUM^eta`: an `O(nL)`,
  `O(L)`-space streaming/capped algorithm for the class sums to error
  `3/(20b)` outside kinds (i)-(iv) and (I-REF), or a proof that the
  `eta` version is also equivalent to a named open problem; (b) a
  length-`h` accepting certificate for `B > L`; (c) `X9'` on
  `R1reg \ W_R1`. An independent audit of this note (especially the
  Hoeffding normalization `eps_hat = eta/L` and the ratio constants)
  should precede any merge into `optimal-noisy`.
- **Branch and commit.** `research/506-s50-hsumeta-20261214`, based on
  `origin/optimal-noisy` at `4aeeede9`; commits signed (Otto Jung,
  GPG `-S`, co-authored-by the managed agent identity); pushed to
  origin; no merge into `main`; no GitHub post.
