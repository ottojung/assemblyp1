# h=L spread near-periodic: all-lag certification boundary and sharper O(L)-per-read obstruction (#506 M2)

Status: research note; not audited; not Lean-checked. 2026-12-30, written
against `origin/optimal-noisy` (packet branch
`research/506-s51-bl-balanced-spread-nearperiodic-alllag-20261230`). It
sharpens the route obstruction in
[spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md)
and [bl-balanced-spread-nearperiodic-audit-506.md](bl-balanced-spread-nearperiodic-audit-506.md)
for the spread near-periodic `h=L` subcase. No merged note is edited, no leaf
label is changed, and milestone 2 is not claimed.

Scope lock: exactly `epsilon = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output. No other noise rates.

Labels: **[proved]** (proved here / direct finite-exact check), **[numerical]**
(exact arithmetic on stated instances), **[judgement]** (interpretation/model
reading), **[open]**.

## Question

For spread near-periodic (near-constant, few defects) words with `h = L`, is
there an explicit `O(L)`-per-read all-lag correlation/statistic with a
certification argument compatible with the #506 budget, or a sharper obstruction
showing why any such statistic requires `omega(L)` work per read / fails
certification under the stated model?

## Definitions (made precise for this note)

`L = h >= 2`, circular word `S` over a DNA alphabet of size 4 with background
letter `a`, defect set `P = {x : S_x != a}`, `f = |P|`. Read
`Y_j = S_{R+j}`, `R` uniform on `Z_L`, iid symmetric substitution
`epsilon = 1/20`. Mark `z_j = [Y_j != a]`, chi feature
`chi_j = (60 z_j - 3) / 56`, `p_bg = 1/20`, `p_def = 59/60`,
`E[chi|bg]=0`, `E[chi|def]=1`, `s0 := E[chi^2|bg] = 171/3136`.

- **Lag profile.** `c_P(d) := |{x in P : x+d in P}|`, `d in Z_L \ {0}`. The
  *full all-lag profile* is the family `(c_P(d))_{d != 0 mod L}` (equivalently
  the undirected profile on `m_u(L)` undirected nonzero lags: `m_u=(L-1)/2` for
  odd `L`, else `L/2-1` non-half lags plus one half lag).
- **Per-read lag statistic.** A function of one read `Y` (and known `a,L`).
  It is *explicit `O(L)`-per-read* if a stated word-RAM algorithm computes it in
  `O(L)` worst-case operations on `O(log L)`-bit words.
- **All-lag (profile) evidence.** A per-read output is *all-lag* when it
  supplies evidence about every nonzero lag (not merely one fixed lag). A direct
  per-lag evaluator computes one scalar score per selected lag; a global
  all-lag evaluator computes scores/decisions for all lags in one routine.
- **Certificate (finite-sample, #506-compatible).** A decision rule using `n`
  reads outputs a claim (a lag value/profile decision or a proposer candidate)
  with `P(error) <= delta` uniformly over the target class and over
  `B >= L`, `0 < delta <= 1/8`, under the read budget
  `n <= C N*(B,L,delta)` (equivalently, for this note's asymptotic accounting,
  `n <= C L (u + ln L)` up to the absolute `N*` constants). "Certification" means
  this finite-sample error guarantee; moment-unbiasedness alone is not a
  certificate.

## 1. What is already certified (inherited)

**Lemma 1 (single-lag, per-read, unbiased).** [proved, imported]
For fixed `R` and `d != 0`, `X_d(Y) := sum_{j in Z_L} chi_j chi_{j+d}` has
`E[X_d(Y)|R]=c_P(d)` and is computable in `O(L)` word-RAM work by one pass.
[spread-nearperiodic-correlation-506.md, Lemma 1].

**Lemma 2 (k-lag cost).** [proved, imported] `T_D(Y)=(X_d(Y))_{d in D}`,
`|D|=k`, costs `O(kL)` per read and is unbiased coordinatewise; hence `O(L)` per
read only when `k=O(1)`. [correlation note, Corollary 1a].

**Lemma 3 (noise-pair density).** [proved, imported] `E[Z(Z-1)] >= L^2/400-L/400`
for all `f>=0` (`Z=sum_j z_j`), so observed marked-pair enumeration is
`Theta(L^2)` expected per read even at `f=0`.
[correlation note Lemma 4 (authoritative for the #506 4-ary mark model); spreadnearperiodic4-sparsepair-506.md states the same lower bound but uses a mismatched p_def convention for this mark indicator].

These give explicit `O(L)`-per-read *single-lag* (or `O(1)`-lag) statistics, not
an all-lag `O(L)`-per-read certificate.

## 2. Target family forcing all-lag attention

**Lemma 4 (two-defect unique-lag family).** [proved]
For odd `L>=5` and `d0 in D_u(L)={1,...,(L-1)/2}`, let
`P_{L,d0}={0,d0}` (background `a`, one defect letter at two positions). Then
`c_{P_{L,d0}}(d0)=c_{P_{L,d0}}(L-d0)=1` and `c_{P_{L,d0}}(d)=0` for every other
nonzero `d mod L`.

*Proof.* `0+d=d0` iff `d=d0`; `d0+d=0 mod L` iff `d=L-d0`; no other translate of
a defect lands on a defect.  QED.

**Corollary 4a (fixed-lag blindness).** [proved, expectation level]
For fixed `d!=0` and any `d0 in D_u(L)\{d,L-d}`,
`E[X_d(Y)|R,S_{L,d0}] = 0 = E[X_d(Y)|R,a^L]`, while
`E[X_{d0}(Y)|R,S_{L,d0}] = 1`. Thus no single fixed lag certifies the family
`{S_{L,d0}: d0 in D_u(L)}`; an all-lag certifier must cover every candidate lag
that may be the unique true one.

## 3. Sharper obstruction: schedule-optimal direct-chi all-lag certification

This sharpens Proposition 3 of the correlation note by making the minimax
schedule explicit (non-uniform allocations are no better).

Let `L` be odd, `m_u=(L-1)/2`. Consider any direct per-lag chi-quadratic
evaluation schedule: on read `i` evaluate a set `D_i` of undirected lags at cost
`O(|D_i|L)`, with `r_d := |{i : d in D_i}|` evaluations of lag `d` and
`S_e := sum_{d=1}^{m_u} r_d = sum_i |D_i| <= k_avg * n` total lag-evaluations.

**Lemma 5 (per-lag null/alternative moments).** [proved, imported]
On null `a^L`, `E[X_d]=0`, `Var(X_d)=L*s0^2` when `2d!=0 mod L` (and `2L*s0^2`
for a half lag). On `S_{L,d0}`, `E[X_{d0}|R]=1` and `E[X_d|R]=0` for
`d notin {d0,L-d0}`. [correlation note Lemmas 1-2; Lemma 4 here].

**Proposition 6 (schedule-optimal direct certification bound).** [proved algebra
+ Gaussian-surrogate threshold; judgement for the threshold reading]

Assume `n <= C L (u+ln L)` reads (`C>0` constant). Let a certifier be based on
direct chi scores `X_d` at evaluated lags and require, for the true unique lag
`d0` of a member of the two-defect family, combined signal-to-noise at least
`T(L,delta) := 2 ln(m_u/delta)` against `m_u-1` null lags (Gaussian-surrogate
union threshold; `delta in (0,1/8]`). Then:

1. (Per-lag requirement) `r_{d0} >= R_* := L * s0^2 * T(L,delta)`.
2. (Minimax uniformity) Because `d0` is unknown and may be any element of
   `D_u(L)`, a certifier with worst-case error <=delta over the family must have
   `r_d >= R_*` for every `d in D_u(L)` (otherwise place the true lag at an
   under-evaluated coordinate).
3. (Total evaluations) `S_e >= m_u * R_*`.
4. (Per-read lag count) `k_avg = S_e/n >= m_u * R_* / (C L (u+ln L))
   = m_u * s0^2 * T(L,delta) / (C (u+ln L))`.
5. (Asymptotic) Since `m_u ~ L/2` and `T(L,delta)/(u+ln L) -> 2` for fixed
   `u,delta`, this is `k_avg >= (1-o(1)) (s0^2/C) L`.

*Proof.* (1) Averaging `r_{d0}` independent evaluations gives mean gap `1` and
null variance `L*s0^2/r_{d0}` (Lemma 5; non-half lag), so combined SNR is
`r_{d0}/(L*s0^2) >= T(L,delta)`. (2) is the minimax adversary over `d0`.
(3)-(5) are algebra. QED.

**Corollary 6a (direct-route obstruction, sharpened).** [proved algebra +
surrogate threshold]
Under the stated model/budget, no direct per-lag chi-quadratic all-lag
certifier for the two-defect unique-lag family can use `k_avg = O(1)` lag
evaluations per read for all sufficiently large `L`; it needs `k_avg = Omega(L)`
and therefore `Omega(L^2)` work per read and `Omega(L^3 log L)` total work.
The bound is schedule-optimal (uniform allocation is minimax-optimal over the
unknown true lag). This is a route/class obstruction, not a word-RAM lower
bound.

## 4. QS total-SNR budget (chi-quadratic class)

**Proposition 7 (total chi-quadratic SNR budget).** [proved here; finite-checked]

For any translation-invariant chi-quadratic statistic
`Q_K(Y)=sum_{j!=j'} K(j'-j) chi_j chi_{j'}` with symmetric kernel
`K^s(d)=K(d)+K(-d)`,
`sum_{d0!=0} SNR_K(d0) = 2/(L*s0^2) = 19668992/(29241*L) = 672.65.../L` per
read on the unique-lag two-defect profile. Consequently a family of `q`
independent per-read chi-quadratic lag measurements has total SNR budget
`2q/(L*s0^2)` per read; certifying one unknown lag among `m_u=Theta(L)`
equi-plausible candidates at threshold `ln(m_u/delta)` needs
`q*n >= L*s0^2*m_u*ln(m_u/delta)/2`, i.e. `q >= Omega(L)` when
`n <= C L (u+ln L)`.

*Proof.* As in Proposition QS: on null, distinct unordered pairs are
uncorrelated, `Var(Q_K)= (L*s0^2/2) sum_{d!=0} K^s(d)^2`, and `E_{d0} Q_K -
E_null Q_K = K^s(d0)`, so the SNR sum is `2/(L*s0^2)`. The budget consequence
is the same pigeonhole/minimax counting as Proposition 6. QED.

**Scope of Proposition 7.** [judgement] This bounds the chi-quadratic class (the
class used by the direct correlation route). It does not bound non-quadratic
statistics, nonlinear sparse-set operations, FFT-based global convolutions (cost
`O(L log L)`, not `O(L)`), or arbitrary word-RAM computations.

## 5. Boundary summary (A/B answer)

**(A) not established.** No explicit `O(L)`-per-read all-lag
correlation/statistic with a #506-compatible finite-sample certificate for the
full spread near-periodic `h=L` class is exhibited here.

**(B) established only as a class/route obstruction.** For the two-defect
unique-lag family (a spread near-constant subfamily, `f=2`), any direct per-lag
chi-quadratic all-lag certifier requires `Omega(L)` lag-evaluations per read
(`Omega(L^2)` work/read) under `n=O(L log L)` (Proposition 6, schedule-optimal).
More generally, chi-quadratic all-lag evidence has total SNR budget
`672.65/L` per read, forcing `Omega(L)` quadratic lag-units per read for
all-lag certification (Proposition 7). Pair enumeration is also `Theta(L^2)`
expected (Lemma 3).

**Open (not implied by B).** A non-quadratic `O(L)`-per-read all-lag statistic;
an `O(L)` word-RAM global convolution/correlation; an FFT `O(L log L)` route
(cheaper in total but still not `O(L)` per read and not a certificate as stated);
a finite-sample (non-surrogate) certificate for the direct route; or a true
word-RAM lower bound proving `omega(L)` per read for *every* admissible
statistic. Milestone 2 remains open.

## Evidence

- `python3 -I docs/research/verify_506_bl_balanced_spread_nearperiodic_alllag.py`
  (stdlib-only, exact `Fraction` arithmetic; checks constants, Lemma 4, exact
  unbiasedness/variance on small instances, schedule-optimal bound arithmetic,
  QS SNR identity, and pair-count lower bound; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md)
- [bl-balanced-spread-nearperiodic-audit-506.md](bl-balanced-spread-nearperiodic-audit-506.md)
- [spreadnearperiodic4-sparsepair-506.md](spreadnearperiodic4-sparsepair-506.md)
- [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** For h=L spread near-periodic, is there an explicit O(L)-per-read
all-lag correlation/statistic with a #506-compatible certification argument, or
a sharper obstruction?

**Result:** (A) No explicit O(L)-per-read all-lag certificate exhibited. (B)
Sharper class obstruction proved: for the two-defect unique-lag family, direct
per-lag chi-quadratic all-lag certification is schedule-optimally
`Omega(L)` lag-evaluations/read (`Omega(L^2)` work/read) under `n=O(L log L)`
(Proposition 6); chi-quadratic total SNR is `2/(L*s0^2)=672.65/L` per read so
any q quadratic lag-units/read need `q=Omega(L)` for all-lag certification
(Proposition 7). Pair enumeration is `Theta(L^2)` expected. No word-RAM lower
bound for arbitrary statistics; milestone 2 open.

**Epistemic class:** proved (constants, Lemma 4, moments/variance identities,
schedule algebra, QS identity, pair-count formula) + judgement (Gaussian-surrogate
threshold, chi-quadratic class scope) + open (non-quadratic/word-RAM/FFT gap).

**Assumptions:** scope lock in joint-input-linear-goal-506.md; epsilon=1/20;
h=L spread near-periodic (two-defect unique-lag family as witness); branching
allowed; estimator blind to h,B; n <= C L (u+ln L) read-budget accounting.

**Evidence:** verify_506_bl_balanced_spread_nearperiodic_alllag.py (OK, --mutate
fails); check-research-docs.py passes.

**Failed approaches / non-claims:** direct per-lag all-lag evaluation
(Theta(L^2)/read); pair enumeration (Theta(L^2) expected); fixed O(1) lags
(blind on unique-lag family). No general word-RAM lower bound, no FFT
construction, no finite-sample non-surrogate theorem, no milestone-2 closure.

**Recommended next packet:** Either (1) exhibit an explicit non-quadratic or
structural O(L)-per-read global all-lag certificate for the h=L near-periodic
class and prove its finite-sample error under #506 budget, or (2) prove a
word-RAM/cell-probe lower bound for all admissible per-read statistics (much
harder), or (3) show a constant-size true-candidate lag set can be extracted
within budget (reducing to O(1) certified lags).

**Branch:** `research/506-s51-bl-balanced-spread-nearperiodic-alllag-20261230`
**Commit:** (this commit)
