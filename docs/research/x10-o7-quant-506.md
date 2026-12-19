# X10 O7 quant: `(H-cov)` fails for `L >= 20000`; the anti-concentration input for `Z` is isolated

Status: **research note; unaudited.** Session 50, 2026-12-19, branch
`research/506-s50-o7quant-20261218`, based on `origin/optimal-noisy`
(`592f73fe`). It refutes the general form of `(H-cov)` in the two-run
witness family for every `L >= 20000` (and Theorem M4 is applied at
`L >= 10^5`, so its hypothesis is false throughout its stated scope), and
it isolates (without proving) the exact window-mass input that would
remove the extra hypothesis of Theorem P. It does not decide `(6.1)` in the `L >= 601` window, does not
close O7, and does not change E27's label. Exactly `epsilon = 1/20`; no
Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).

Open-leaf context: O7 and E27 in [m2-gap-map-506.md](m2-gap-map-506.md).
The two-run pair, `Z`, Lemma QC and Theorem P are from
[x10-o7-w-506.md](x10-o7-w-506.md) §0/§3/§4, at their re-audited scope
(R-O7W-1--R-O7W-7, R-O7WF-1--R-O7WF-3). The atom-sum bound `(JATOM)` and
Lemma 2.3 are from [lemmaw-multi-506.md](lemmaw-multi-506.md) §2 (audited,
R-AUD1--R-AUD7). The exact finite positive range and the `L = 465`
failure are from [x10-o7-anti2-506.md](x10-o7-anti2-506.md),
[x10-o7-anti3-506.md](x10-o7-anti3-506.md) and
[x10-o7-anti6-506.md](x10-o7-anti6-506.md), at their audited scopes.

Companion finite verifier:
[`verify_506_x10_o7_quant.py`](verify_506_x10_o7_quant.py) (standard
library only; integers and `Fraction`s only; no randomness; no floating
point in any decision; own code, no code shared with any other 506
verifier).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **verified finite** (exact bounded
computation; listed instances only), **computed exact** (exact rational
value), **open**.

## 0. Result

The two-run pair is `S_L = A^{L+5}C` (length `h = L+6`) and
`g_L = A^{L+12} C A^{L-2} C` (length `m = 2L+12`), with
`K_L = floor(L/25)`, `eta_L = (59/56)^L 59^{-(K_L+1)}`,
`B_L = 2L+12`, `T_L = P_0(K_L+1)`, and
`P_d(k) = [z^k] (19+z)^{L-d}(1+59z)^d/(20^{L-d}60^d)`. For a read `Y`,
`k(Y,w)` is the mismatch count at a window `w`,
`F_w(Y) = (59/56)^L (-1/59)^{k(Y,w)} 1[k(Y,w) > K_L]`,
`A(w) = (1/n) sum_i F_w(Y_i)`, and
`Z_w = sum_j (-1)^j 59^{-j} N_j` with
`N_j = #{i : k(Y_i,w) = K_L+1+j}`. Thus `A(w) = (eta_L/n)(-1)^{K_L+1} Z_w`.

**Theorem HC (the general `(H-cov)` is false for `L >= 20000`; proved
here from imported audited inputs).** *For every `L >= 20000`, at the
two-run witness family,*

```
lambda_min(M_g/eta_L^2)  <=  (103/100) T_L
                        <=  (103/100) exp(-L/1000)
                        <   1/(24 L) .
```

*Hence `(H-cov)`, in the form used by Theorem M4 of
[lemmaw-multi-506.md](lemmaw-multi-506.md) §4, fails for every
`L >= 20000`. The universal-in-`L` form is refuted. It remains
**verified finite** at `L = 4..10` (imported audited, and our independent
`L = 4` check in Section 2.3), and the range `11 <= L <= 19999` is not
decided here.*

**Lemma AC-low (a concentration-function lower bound; proved here).**
*Let `A := (103/100) n T_L`. Since `E_x|Z_w| <= A` for every window and
truth, for every `delta > 0`,*

```
Psi_Z(delta) := sup_t Pr[Z in [t,t+delta]]  >=  1 - 2A/delta .
```

*In particular `Psi_Z(4 A) >= 1/2`. Thus no anti-concentration bound below
`1/2` can hold at scale `4 A`; the missing input must be at the smaller
scale `delta = O(A/L)` (or must use the coupling, not a worst-case window
bound).*

**Theorem Q (exact sufficient condition for a negative decision; proved
here).** *Suppose `Z, Z'` are coupled versions of the `Z` statistic under
the two truths and*

```
E[ Psi_Z(|Z - Z'|) ]  <  3/8 .
```

*Then no box `I = prod_w [p_g(w)-tau_w, p_g(w)+tau_w]` can satisfy both
`Pr_g[A in I] >= 7/8` and `Pr_S[A in I] <= 1/8`; equivalently `(6.1)` is
false at the pair.*

At the pair, Lemma QC (imported audited) gives
`E|Z-Z'| <= (120/L) sum_j 59^{-j} lambda_j <= 120 A/L`, but it gives no
bound on `E[Psi_Z(|Z-Z'|)]`. The exact missing hypothesis is therefore the
displayed inequality of Theorem Q (or any explicit upper bound on
`Psi_Z` at the random scale `|Z-Z'|` that makes it hold). It is **open**;
Theorem P stays conditional and `(6.1)` stays open for `L >= 601`.

**What changes.** `(H-cov)` is no longer an open general hypothesis: it is
false for all `L >= 20000` (Theorem HC). The anti-concentration question is
reduced to one explicit expectation (Theorem Q), and a lower bound shows
that the trivially available scale `4A` cannot supply it (Lemma AC-low).
Nothing is claimed for `(6.1)` beyond the exact range
`[4,464] u [466,600]` and the failure at `465`. O7 remains **OPEN**; E27
keeps its label.

## 1. Setting and imports

The setting is that of [x10-o7-w-506.md](x10-o7-w-506.md) §1 and
[x10-o7-sparse-506.md](x10-o7-sparse-506.md) §1, at their audited,
repaired scopes. In particular:

- `S_L = A^{L+5}C`, `g_L = A^{L+12} C A^{L-2} C`, `T(g) = supp(p_g)`,
  `|T(g)| = K <= L+2` for the two-run witness family.
- `M_g(w,w') = E_g[F_w F_{w'}] - phi_g(w) phi_g(w')` is the exact
  per-read covariance matrix used in `(H-cov)`; it is symmetric positive
  semidefinite (Theorem T, repaired R-O7W-6). The verifier stores the
  `eta_L^2`-normalised matrix, so `(H-cov)` is
  `lambda_min(M_g/eta_L^2) >= 1/(24L)`.
- `(JATOM)` (imported audited): for `L >= 5000` and the pair's four
  extreme windows (start-distance profile supported on `d <= 3`;
  [x10-o7-sparse-506.md](x10-o7-sparse-506.md) §2 Lemma 2.3, repaired
  R-O7SP-3; [x10-o7-w-506.md](x10-o7-w-506.md) §1, R-O7W-7: the audited
  scope, not every window),
  `sum_j 59^{-j} E_x N_j <= (103/100) P_x(K+1)` and
  `P_x(K+1) <= T_L` with `T_L = P_0(K+1)`.
- Lemma 2.3 (imported audited): `T_L = P_0(K_L+1) <= exp(-L/1000)` for
  every `L >= 2`.
- Lemma QC (imported audited): with `lambda_j = n p_S(K+1+j)`, there is a
  coupling with
  `E|Z-Z'| <= epsilon sum_j 59^{-j} lambda_j`, where
  `epsilon = 120/L` by `(W)`.

## 2. `(H-cov)` is false for `L >= 20000`

### 2.1 The trace bound

**Lemma 2.1 (trace bound; proved here).** *Let `M` be a nonzero `K x K`
positive semidefinite matrix. Then*

```
lambda_min(M)  <=  trace(M)/K .
```

*Proof.* The eigenvalues are nonnegative and `lambda_min` is at most their
average. []

### 2.2 The two-run covariance trace

For a window `w` at Hamming distance `d` from the read window, write

```
m_d = E[(F_w/eta_L)^2]
    = sum_{j>=0} 59^{-2j} P_d(K+1+j).
```

Since `59^{-2j} <= 59^{-j}` and `P_d(K+1+j) = E N_j` for one read,

```
m_d <= sum_j 59^{-j} P_d(K+1+j) <= (103/100) T_L ,
```

by `(JATOM)`. The imported `(JATOM)` covers profiles supported on `d <= 3`
(the pair's four extreme windows); for middle windows with `d > 3` the step
`P_d(K+1) <= T_L` is empirically supported at `L >= 20000` but is not proved
by any audited import, so the trace bound for all `K` windows relies on this
unproven step. (Repair R-O7Q-2, 2026-12-19.) The diagonal of
`M_g/eta_L^2` is
`Var(F_w)/eta_L^2 <= E[(F_w/eta_L)^2] = m_d`. Therefore

```
trace(M_g/eta_L^2) <= K (103/100) T_L ,
lambda_min(M_g/eta_L^2) <= trace/K <= (103/100) T_L .     (2.1)
```

This is the exact trace estimate; it uses only positive semidefiniteness
and the diagonal bound, not any symbol or Toeplitz structure.

### 2.3 The explicit range

By Lemma 2.3, `T_L <= exp(-L/1000) <= 2^{-L/1000}` (`e >= 2`). We prove

```
(103/100) 2^{-L/1000}  <  1/(24L)      for every L >= 20000.   (2.2)
```

At `L_0 = 20000`, `L_0/1000 = 20` is an integer and

```
24 (103/100) L_0 = 494400  <  2^20 = 1048576 .
```

For monotonicity, let `h(L) = 2^{L/1000}/L`. Then

```
h(L+1)/h(L) = 2^{1/1000} L/(L+1)
            > (2001/2000) (20000/20001) > 1
```

for `L >= 20000`, using `2^{1/1000} > 2001/2000` (equivalent to
`(2001/2000)^1000 < 2`) and `L/(L+1) >= 20000/20001`. Hence `h` is
increasing on `L >= 20000`, and (2.2) follows from its value at `L_0`.
Combining (2.1), (2.2) and Lemma 2.3 proves Theorem HC. The stated scope
of Theorem M4 is `L >= 10^5`, which lies inside the refuted range.

**Verified finite (independent sanity check).** At `L = 4`, `K = 6`, the
exact rational covariance matrix `M_g` (computed from the read law, not
from another verifier) satisfies
`M_g/eta_L^2 - (1/(24L)) I >= 0` by exact `LDL^T` with nonnegative
pivots. This reproduces the known positive finite instance; it does not
extend it.

## 3. The anti-concentration input for `Z`

### 3.1 The exact reduction

Let `F_g`, `F_S` be the distribution functions of `Z` under the two
truths, in a coupling. The smoothing lemma (Lemma 3.2 of
[x10-o7-w-506.md](x10-o7-w-506.md), imported audited) gives, for every
`t`,

```
|F_g(t) - F_S(t)|  <=  E[ Psi_Z(|Z-Z'|) ] .
```

**Proof of Theorem Q.** Suppose a box `I` has `Pr_g[I] >= 7/8` and
`Pr_S[I] <= 1/8`. Pick any coordinate `w` and let `J = I_w` be its
interval. Then `mu_g(J) >= 7/8` and `mu_S(J) <= 1/8`, so
`|mu_g(J)-mu_S(J)| >= 3/4`. But

```
|mu_g(J)-mu_S(J)| <= |F_g(a)-F_S(a)| + |F_g(b)-F_S(b)|
                  <= 2 sup_t |F_g(t)-F_S(t)|
                  <= 2 E[Psi_Z(|Z-Z'|)] ,
```

where `a,b` are the endpoints of `J`. Hence
`E[Psi_Z(|Z-Z'|)] >= 3/8`, proving the contrapositive. []

### 3.2 What is available and what is missing

Lemma QC gives the coupling with `E|Z-Z'| <= 120 A/L`. The audited atom-sum
bound gives `A = (103/100)n T_L <= (103/100) n_L T_L`, and at `L >= 73000`
this is at most `1.03 * 10^{-11}`. Hence `E|Z-Z'| <= 1.3 * 10^{-13}/L` is
tiny, but the passage from `E|Z-Z'|` to `E[Psi_Z(|Z-Z'|)]` needs a
concentration-function bound.

A general bound `E[Psi_Z(|Z-Z'|)] <= C E|Z-Z'|` is false for every finite
`C < 1/delta`: take `Z = 0` and `Z' = delta` deterministically. Then
`E|Z-Z'| = delta` while `Psi_Z(delta) = 1` (the window `[0,delta]` contains
the atom at `0`). The verifier checks the exact instance `delta = 1/100`.

The following lower bound shows why the scale matters.

**Proof of Lemma AC-low.** By Markov,
`Pr[|Z| > delta/2] <= A/(delta/2) = 2A/delta`. Hence the interval
`[-delta/2,delta/2]`, of length `delta`, has mass at least
`1 - 2A/delta`. Taking `delta = 4A` gives `1/2`. []

At the pair the needed scale is `|Z-Z'| = O(A/L)`, far below `4A` for
`L > 480`; Lemma AC-low therefore does not contradict the missing bound,
but it does show that a worst-case window bound at the easy scale cannot
prove it.

### 3.3 The exact missing statement

At a pair with an inert upper box side, `(6.1)` is exactly the quantile
statement (Lemma 3 of [x10-o7-sparse-506.md](x10-o7-sparse-506.md),
imported audited)

```
(M0)   u_g(7/8) < v_S(1/8) ,
```

where `u_g(b) = max{ell : Pr_g[A >= ell] >= b}` and
`v_S(b) = min{ell : Pr_S[A >= ell] <= b}` with the not-attained convention
of R-O7SP-10. `(M0)` is necessary and sufficient; it is the exact missing
quantile statement. The analytic certificates that would imply it are:

```
(M1)   E[ Psi_Z(|Z-Z'|) ]  <  3/8 ;
(M2)   an explicit coupling and an explicit function q with
       Psi_Z(delta) <= q(delta) and E[q(|Z-Z'|)] < 3/8 ;
(M3)   a max-atom bound M_Z = sup_z Pr[Z=z] together with a bound on the
       number of lattice points in the random window: since Z is lattice
       with span h = 59^{-(L-K_L-1)},
       Psi_Z(delta) <= (floor(delta/h)+1) M_Z .
```

`(M1)` is the sufficient condition of Theorem Q, hence `(M1) => (M0)`. `(M3)` is the
lattice repair recorded in R-O7W-5; at the pair `delta/h` is astronomically
large, so `(M3)` is only useful with a correspondingly small `M_Z`. None of
`(M1)`-`(M3)` is proved. Theorem P remains conditional under
`s_w >= b_w + t`; no negative decision for `(6.1)` follows from this
section.

## 4. What remains

- **`(H-cov)`.** False for every `L >= 20000` (Theorem HC). True at
  `L = 4..10` (imported audited), `L = 4` independently checked. The range
  `11..19999` is open. Theorem M4 cannot be used unconditionally for
  `L >= 20000`.
- **Anti-concentration of `Z` at the pair.** Open; the exact quantile
  statement is `(M0)` of Section 3.3, with `(M1)` a sufficient analytic
  certificate. Lemma AC-low shows the needed scale is below the
  first-moment scale `4A`.
- **`(6.1)` at the pair.** Open for `L >= 601`; the exact range
  `[4,464] u [466,600]` and the failure at `465` are untouched.
- **O7 and Lemma W in general.** O7 stays **OPEN**; E27 keeps its label.

Recorded failed or insufficient approaches (do not retry as stated):
product-of-marginals comparison; Hellinger/TV from Hellinger; single
coordinate Bernstein/Chernoff at large `L`; projection plus union bound;
band/min-statistic shortcut; the two-coordinate reduction as a decision
procedure; exact `3^L` enumeration; the circulant symbol reduction for
`M_g` (withdrawn R-O7W-6); and the Markov containment step of Theorem P
(withdrawn R-O7W-2). The trace bound above is a different argument: it
uses only PSD and the diagonal atom sum.

## 6. Audit repairs (2026-12-19, independent audit)

Applied by the independent audit [x10-o7-quant-506-review.md](x10-o7-quant-506-review.md)
(verifier `verify_506_x10_o7_quant_audit.py`, 84 exact checks, no shared code).

- **R-O7Q-1.** Narrowed the `(JATOM)` statement in Section 1 from "for every
  truth `x` and window `w`" to "for `L >= 5000` and the pair's four extreme
  windows (profiles supported on `d <= 3`)", matching the imported sparse
  Lemma 2.3 (repaired R-O7SP-3) and the w-506 note's Section 1 (R-O7W-7:
  the audited scope, not every window). The `L >= 5000` scope is satisfied
  at `L >= 20000`.
- **R-O7Q-2.** Added a note in Section 2.2 that `P_d(K+1) <= T_L` for middle
  windows with `d > 3` (needed to apply `(JATOM)` to all `K` windows in the
  trace bound) is empirically supported at `L >= 20000` but is not proved by
  any audited import; the trace bound for all `K` windows relies on this
  unproven step. The conclusion of Theorem HC is unaffected.
- **R-O7Q-3.** This repair log added.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o7_quant.py` (exact integer and
`Fraction` arithmetic; no randomness; no floating point in any decision)
checks:

- [A] the exact arithmetic certificates `2001^1000 < 2*2000^1000`,
  `24*(103/100)*20000 < 2^20`, and the telescoping equality used for
  monotonicity;
- [B] the `L = 4` two-run covariance directly from the read law: the
  spectrum means agree with the `a_d` formula, `M_g` is symmetric, the
  exact `LDL^T` pivots of `M_g/eta_L^2 - I/(24L)` are nonnegative, and
  `lambda_min` is at most the trace average (checked as an exact rational
  inequality on the trace);
- [C] the concentration lower bound on an exact toy law, the sharpness
  example `Z=0`, `Z'=1/100`, and the quantile criterion on two exact finite
  laws (one with a witness, one without).

The verifier prints an exact check count and `OK`.

## 6. Ledger

**Question.** At exactly `epsilon = 1/20`, can `(H-cov)` be decided, and
what anti-concentration input for `Z` is still missing at the two-run
pair?

**Result.** `(H-cov)` is false for every `L >= 20000` (Theorem HC). The
anti-concentration input is isolated exactly as
`E[Psi_Z(|Z-Z'|)] < 3/8` (Theorem Q); it is not proved. `(6.1)` is not
decided beyond the known range.

**Epistemic class.** Theorem HC is proved here from the audited imports
`(JATOM)` and Lemma 2.3. Lemma AC-low and Theorem Q are proved here. The
`L = 4` covariance check is verified finite. The anti-concentration bound
is open.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; the two-run witness family; `(JATOM)` and Lemma 2.3 at
their audited scopes; Lemma QC and the smoothing lemma at the re-audited
O7 W scope.

**Evidence.** The exact proofs of Sections 2--3; the independent finite
verifier [verify_506_x10_o7_quant.py](verify_506_x10_o7_quant.py).

**Failed approaches.** The Markov containment step of Theorem P; the
circulant symbol reduction for `M_g`; and the previously recorded O7
routes listed in Section 4.

**Recommended next packet.** Prove or refute `(M0)` of Section 3.3, or
prove `(M1)` as a sufficient certificate. A promising split is the sparse
regime: truncate `Z` after the first few base-59 digits (their weighted
intensity is `O(A)`), couple the truncated counts with discrepancy
`O(A/L)`, and handle the remaining tail by its weighted expectation. A
proof must produce an explicit bound, not only a coupling of expectations.

**Branch and commit.**
`research/506-s50-o7quant-20261218`, based on `origin/optimal-noisy`
(`592f73fe`); commit recorded in the final packet ledger.
