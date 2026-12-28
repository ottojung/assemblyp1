# h=L spread near-periodic: explicit O(L)-per-read k-lag correlation statistic and the all-lag obstruction formula (#506, M2)

Status: research note; not audited; not Lean-checked. 2026-12-28, written against
`origin/optimal-noisy` at `48560b3d`. It builds on
[spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md),
[spread-nearl-506.md](spread-nearl-506.md),
[spread-nearl2-506.md](spread-nearl2-506.md),
[spreadnearperiodic4-sparsepair-506.md](spreadnearperiodic4-sparsepair-506.md),
[spread-defect-sep-506.md](spread-defect-sep-506.md),
[spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md),
and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
No leaf label is changed and milestone 2 is not claimed.

Scope lock: exactly `epsilon = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output. No other noise rates.

Labels: **[proved]** (proved here / direct finite-exact check), **[numerical]**
(exact arithmetic on stated instances), **[judgement]** (interpretation), **[open]**.

## Question

For `h = L` spread near-periodic (near-constant, few defects) words, is there an
explicit `O(L)`-per-read all-lag correlation statistic with exact formulas/cost
and a stated certification? If not, give a precise obstruction/counterexample
formula.

## Setup (fixed)

`L = h >= 400` (small-`L` finite checks also use smaller `L`), `S` a circular
word with background letter `a` and defect set `P = {x : S_x != a}`,
`f = |P| <= L/8`. A read is `Y_j = S_{R+j}` with iid symmetric substitution
noise, `epsilon = 1/20`. Define the mark `z_j = [Y_j != a]` and the chi feature

```
chi_j = (60 z_j - 3) / 56,    A := 57/56 (z_j=1),  B := -3/56 (z_j=0).
```

Channel constants (exact, DNA alphabet size 4):
`p_bg = P(z_j=1 | S_{R+j}=a) = 3/60 = 1/20`,
`p_def = P(z_j=1 | S_{R+j}=b!=a) = 59/60`,
`E[chi_j | bg] = 0`, `E[chi_j | def] = 1`,
`s0 := E[chi_j^2 | bg] = 171/3136`, `s1 := E[chi_j^2 | def] = 3195/3136`.
[proved: direct rational arithmetic; verifier [A].]

For a lag `d != 0 mod L`, define the per-read lag correlation

```
X_d(Y) = sum_{j in Z_L} chi_j chi_{j+d},   c_P(d) = #{x in P : x+d in P}.
```

## 1. Explicit O(L)-per-read k-lag statistic (formula/cost/certification)

**Lemma 1 (single-lag statistic: O(L) work, unbiased).** [proved; verifier [B]]

For every fixed rotation `R` and every `d != 0`,

```
E[X_d(Y) | R] = c_P(d).
```

`X_d(Y)` is computable by one pass over `j = 0, ..., L-1` in `O(L)` word-RAM
work per read (one modular index, two table lookups/chi values, one multiply/add
per position; integer/rational scaled form is equivalent). It uses only the read
and `a,d`; it does not use placement, `h`, or `B`.

*Proof.* `chi_j` depends only on `Y_j`, and positions are conditionally
independent given `R`. For `d != 0`, indices `j` and `j+d` differ, hence
`E[chi_j chi_{j+d} | R] = E[chi_j | R] E[chi_{j+d} | R] = [S_{R+j}!=a][S_{R+j+d}!=a]`.
Summing over `j` gives `c_P(d)`. The cost is one `O(L)` pass.  ∎

**Corollary 1a (explicit k-lag O(kL)-per-read statistic).** [proved]

For any lag set `D subset Z_L \ {0}` with `|D|=k`, the vector statistic
`T_D(Y) := (X_d(Y))_{d in D}` is computable in `O(kL)` word-RAM work per read and
is unbiased: `E[T_D(Y) | R] = (c_P(d))_{d in D}`. In particular `k = O(1)` gives
an explicit `O(L)`-per-read statistic, and `k = L-1` gives the full all-lag
correlation in `O(L^2)` per read.

This is the explicit statistic requested in option (a), but only for `k` lags at
cost `O(kL)`; it is an `O(L)`-per-read *all-lag* statistic only if `k = O(1)`,
which does not certify the full lag profile.

## 2. Exact variance and per-lag SNR

**Lemma 2 (null variance, exact).** [proved; verifier [C]]

On the null word `a^L` (`f=0`, `c_P(d)=0`), for `d != 0`,

```
E[X_d] = 0,
Var(X_d) = L * s0^2            if 2d != 0 mod L,
Var(X_d) = 2 * L * s0^2        if 2d == 0 mod L (half lag, even L).
```

*Proof.* As in the standard paired-covariance calculation: `E[X_d]=0` by
independence and null mean. In `E[X_d^2] = sum_{j,k} E[chi_j chi_{j+d} chi_k chi_{k+d}]`,
a term is nonzero only when the four indices form two equal pairs. The pairing
`j=k` contributes `s0^2` per `j` (`L` terms). The pairing `j=k+d, j+d=k` occurs
iff `2d == 0 mod L` and contributes another `L*s0^2`; otherwise its indices
leave a singleton mean-zero factor.  ∎

**Corollary 2a (per-read / combined SNR formula).** [proved in the Gaussian
surrogate reading of detection threshold; exact for the moments; verifier [D]]

For a true defect distance `d0` with `c_P(d0)=1` and null elsewhere among
candidates (the two-defect unique-difference case; Lemma 4), one read gives mean
gap `1` and null variance `>= L*s0^2` (equality when `2d0 != 0`), hence per-read
SNR

```
SNR_1(d0) = c_P(d0)^2 / Var_null(X_{d0}) = 1 / (L * s0^2)   (non-half lag).
```

For `r` independent reads all evaluating lag `d0`, the averaged statistic has
mean `1` and variance `L*s0^2/r`, so combined SNR is

```
SNR_r(d0) = r / (L * s0^2).
```

(The half-lag case is worse by factor 2 in the denominator.)  [proved for the
moments; the use of SNR as a detection proxy is a standard Gaussian-surrogate
reading, not a finite-sample theorem here.]

## 3. Precise all-lag obstruction formula

Consider `n` reads, and a schedule that evaluates lag `d` on `r_d` reads
(`r_d >= 0` integer; `sum_d r_d` is the total number of lag-evaluations). One
lag evaluation costs `O(L)` work (Lemma 1), so total work is

```
W = L * sum_{d in D_all} r_d   (word-RAM operations, up to a constant).
```

Let `m_u := |D_all|` be the number of candidate undirected nonzero lags
(`m_u = (L-1)/2` for odd `L`, `L/2 - 1` non-half lags plus one half lag for
even `L`).

**Proposition 3 (coverage/SNR obstruction).** [proved for the algebra; numerical
for the threshold interpretation; verifier [D]]

Fix `L` odd, `m_u=(L-1)/2`. Assume `n <= C L (u + ln L)` reads (a read budget
consistent with the #506 target, `C>0` constant), and suppose a certifier needs
combined SNR at least

```
T(L,delta) := 2 ln(m_u / delta)
```

at the true lag to separate it from `m_u - 1` null lags by a union/Gaussian max
threshold (Gaussian-surrogate detection threshold; [judgement]). Then:

(a) Per-lag requirement: `r_d >= R_* := L * s0^2 * T(L,delta)`.

(b) Total lag-evaluations: `sum_d r_d >= m_u * R_*`.

(c) Per-read lag count under the read budget:
`k_avg := (sum_d r_d) / n >= m_u * L * s0^2 * T(L,delta) / (C L (u+ln L))
       = m_u * s0^2 * T(L,delta) / (C (u+ln L))`.

(d) Work/read constraint: if each read evaluates at most `k` lags (so
`W <= n*k*L = O(nL)` when `k=O(1)`), then certification requires
`k >= m_u * s0^2 * T(L,delta) / (C (u+ln L))`.

Since `m_u ~ L/2` and `T(L,delta)/(u+ln L) -> 2` for fixed `u,delta`, this is
`k >= (1-o(1)) * (s0^2 / C) * L`. For fixed `C,u,delta,k` this fails for all
sufficiently large `L` (crossover scale `L ~ C*k/s0^2 ~ 5.05e6 * k` at
`C=15000`; the exact threshold is smaller by the log ratio
`(u+ln L)/T(L,delta)`). Equivalently, certifying all lags by direct per-lag
evaluation needs `k_avg = Theta(L)` lag-evaluations/read, i.e. `Theta(L^2)`
work/read and `Theta(L^3 ln L)` total work. [proved algebra; the
detection-threshold reading is Gaussian-surrogate/judgement.]

*Counterexample (explicit).* [proved; verifier [E]] Let `L=11`, `P={0,3}`. Then
`c_P(3)=c_P(8)=1` and `c_P(d)=0` for other `d!=0`. The single-lag `O(L)` statistic
`X_1` has exact mean `E[X_1|R]=c_P(1)=0` (same as null) for every read, so no
number of evaluations of `X_1` alone can certify the true lag `3`. This is the
minimal failure mode of option (a) when "all-lag" is weakened to one fixed lag.

## 4. Noise-pair obstruction for sparse enumeration

A different O(L)-per-read hope is to enumerate marked pairs (only positions with
`z_j=1`) and increment lag counters. The count of ordered marked pairs is
`Z(Z-1)`, `Z=sum_j z_j`.

**Lemma 4 (noise-pair density).** [proved; verifier [F]]

For every `L>=2` and every `f>=0`,

```
E[Z] = (L-f)*p_bg + f*p_def = L/20 + 14f/15,
E[Z(Z-1)] = Var(Z) + E[Z]^2 - E[Z] >= L^2/400 - L/400,
```

with equality at `f=0`. (Here `Var(Z)=(L-f)p_bg(1-p_bg)+f p_def(1-p_def)`,
`p_bg(1-p_bg)=19/400`, `p_def(1-p_def)=59/3600`.) Thus expected pair-enumeration
work is `Theta(L^2)` per read for all `f <= L/8`, including the sparse-defect
regime.

This blocks the pair-enumeration route but not a hypothetical non-enumerative
all-lag linear-time correlation algorithm.

## 5. What this certifies / does not certify

* Certifies [proved]: `X_d` is an explicit `O(L)`-per-read unbiased estimator of
  `c_P(d)` for any fixed lag `d`; `T_D` is an explicit `O(kL)` unbiased estimator
  of all lags in `D`.
* Certifies [proved]: the direct all-lag vector `(X_d)_{d!=0}` is explicit but
  costs `O(L^2)` per read by direct evaluation; sparse pair enumeration is also
  `Theta(L^2)` in expectation (Lemma 4).
* Obstruction [proved algebra + Gaussian-surrogate threshold]: under
  `n <= C L (u+ln L)` reads and direct per-lag evaluation, certifying every one
  of the `m_u` lags needs `k >= (s0^2/C)L` (up to the log ratio), so fixed
  `k=O(1)` (which gives total work `O(nL)`) fails for all sufficiently large
  `L`; direct all-lag certification needs `Theta(L^2)` work/read. This is a
  route obstruction, not a word-RAM lower bound.
* Does not certify / open: no word-RAM lower bound for binary autocorrelation is
  proved; no non-quadratic statistic is ruled out; no FFT/sub-quadratic
  all-lag method is exhibited here; milestone 2 is not closed.

## Evidence

* `python3 -I docs/research/verify_506_spread_nearperiodic_correlation.py`
  (stdlib-only, exact `Fraction` arithmetic for [A]–[C],[E],[F] and concrete
  arithmetic for [D]; `--mutate` flips one obstruction assertion and exits 1).

## References

* [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md)
* [spread-nearl-506.md](spread-nearl-506.md)
* [spread-nearl2-506.md](spread-nearl2-506.md)
* [spreadnearperiodic4-sparsepair-506.md](spreadnearperiodic4-sparsepair-506.md)
* [spread-defect-sep-506.md](spread-defect-sep-506.md)
* [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md)
* [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
