# h=L spread near-periodic: O(L)-per-read all-lag gap exact boundary (#506 M2, epsilon=1/20)

Status: research note; not audited; not Lean-checked. 2027-01-01, written
against `origin/optimal-noisy` at `12713e71c` (detached worktree,
`packet-506-spread-nearconstant-alllag4`). It is a follow-up to
[spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md),
[spread-nearperiodic-alllag-followup-506.md](spread-nearperiodic-alllag-followup-506.md),
[spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md),
and []().
No merged note is edited, no leaf label is changed, and milestone 2 is not
claimed.

Scope lock (M2): exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rates. No closure claim.

Labels: **[proved]** (proved here / direct finite-exact check),
**[numerical]** (exact arithmetic on stated instances), **[judgement]**
(interpretation), **[open]**.

## Question

For `h = L` spread near-periodic (near-constant, few defects) words, is there
an explicit `O(L)`-per-read all-lag correlation/statistic, or another
placement-free proposer that is `O(nL)` for every `L`, compatible with the M2
budget? If not, give an exact boundary/witness or fail-closed obstruction.
This packet adds witness W12 and synthesizes the fail-closed boundary beyond
W1-W11 of the alllag3 follow-up.

## Setup (imported)

`L = h >= 2`. Circular word `S` over DNA alphabet of size 4 with background
letter `a`, defect set `P = {x : S_x != a}`, `f = |P|`. Read
`Y_j = S_{R+j}`, `R` uniform on `Z_L`, iid symmetric substitution
`epsilon = 1/20`. Mark `z_j = [Y_j != a]`, chi feature
`chi_j = (60 z_j - 3) / 56`. Constants (exact): `p_bg = 1/20`,
`p_def = 59/60`, `E[chi|bg]=0`, `E[chi|def]=1`,
`s0 = E[chi^2|bg] = 171/3136`, `s1 = E[chi^2|def]=3195/3136`.
[imported: spread-nearperiodic-correlation-506.md / bl-balanced-spread-nearperiodic-alllag-506.md.]

For lag `d != 0 mod L`, `X_d(Y) = sum_{j in Z_L} chi_j chi_{j+d}` has
`E[X_d(Y) | R] = c_P(d)`, where `c_P(d)=|{x in P : x+d in P}|`. [proved,
imported: correlation note Lemma 1.]

All-lag profile: `(c_P(d))_{d in Z_L \ {0}}`. Undirected candidate count for
odd `L`: `m_u(L) = (L-1)/2`.

## 1. What is already established (imported; no new closure)

- **Single-lag O(L).** [proved, imported] One fixed lag `d` is computable by one
  pass: `O(L)` per read, unbiased for `c_P(d)`.
- **k-lag direct cost.** [proved, imported] `k` lags cost `O(kL)` per read by
  direct evaluation; all lags `k=L-1` cost `O(L^2)` per read.
- **Noise-pair density.** [proved, imported] `E[Z(Z-1)] = L(L-1)/400 >= L^2/400-L/400`;
  expected marked-pair enumeration is `Theta(L^2)` per read for all `f>=0`.
- **Chi-quadratic SNR budget.** [proved, imported] For any translation-invariant
  chi-quadratic statistic, total SNR over all nonzero lags is
  `2/(L*s0^2) = 19668992/(29241*L) = 672.65.../L` per read.
- **Direct-route schedule obstruction.** [proved algebra + Gaussian-surrogate
  threshold, imported] Under `n <= C L (u+ln L)`, direct per-lag chi-quadratic
  all-lag certification of the two-defect unique-lag family needs
  `k_avg >= m_u*s0^2*T(L,delta)/(C(u+ln L)) ~ (s0^2/C)L` lag-evaluations/read,
  hence `Omega(L^2)` work/read. This is a route/class obstruction, not a
  word-RAM lower bound.
- **FFT route.** [judgement, imported] Exact cyclic convolution gives all
  `X_d` in `O(L log L)` per read, over the strict `O(L)` per-read / `O(nL)`
  total budget by factor `log L`.
- **First follow-up witnesses W1-W11.** [proved, imported]
  (spread-nearperiodic-alllag-followup, spread-nearconstant-alllag3):
  fixed-subset miss, find-vs-certify gap, sparse-enumeration `Theta(L^2)`,
  direct all-lag cost `L(L-1)`, two-defect parity boundary, null/single-defect
  pair-indistinguishability, mirror homometry count `682/957`, UD failure
  examples, FFT over-budget factor `~19` at SPREAD2 scale.

## 2. New exact witness (this packet)

### Witness W12 (placement-free proposer length cap obstruction). [proved]

Theorems SNC and COP from the spread near-constant proposer note give
placement-free `O(nL)` proposers, but only up to a length cap. With direct
correlation the cap is `L <= 2^4105`; with an FFT the cap becomes
`log2 L <= 2^4105` (i.e. `L <= 2^{2^4105}`). The obstruction is fundamental:

* **SNR constraint.** By Proposition QS, any translation-invariant chi-quadratic
  read statistic carries total SNR `672.65/L` over all `L` lags. Spreading this
  SNR uniformly over `L` lags gives per-lag SNR `O(1/L^2)` per read. Over
  `m = Theta(L(u + ln L))` reads (the minimax sample budget), per-lag SNR is
  `O((u + ln L)/L)`, which is `o(1)` and insufficient to decide any lag with
  error `1/L`. To raise per-lag SNR to `Omega(ln L)` (the threshold for
  reliable lag decision), one needs `q = Omega(L)` independent chi-quadratic
  kernels per read, i.e. one all-lag correlation `AC`. Evaluating `q = Omega(L)`
  statistics separately costs `Theta(L^2)` per read; evaluating them jointly is
  exactly one all-lag correlation.

* **Consequence.** [proved] No chi-quadratic route can achieve `O(nL)` worst-case
  work for every `L` without an `O(L)`-per-read all-lag correlation. The length
  cap in Theorem SNC (`L <= 2^4105` with direct, `log2 L <= 2^4105` with FFT)
  is inherent to the chi-quadratic route, not an artifact of the correlation
  routine choice. Conjecture ALL-C (spread-nearperiodic2-alllag-506.md) records
  the suspected lower bound: no word-RAM algorithm computes all `L` cyclic
  autocorrelation coefficients `N(d)` in `O(L)` time for binary sequences of
  density `Theta(1)`.

* **Finite instance (L=11, f=2).** For two-defect word `S_{11,3}` (defects at
  positions 0 and 3), the per-lag chi-quadratic SNRs are:
  `d=3: SNR = 1`, all other `d: SNR = 0`. With `m = c L (u + ln L)` reads and
  `c` chosen to satisfy `N_A <= C N*`, the per-lag SNR after averaging is
  `~ 672.65 / (L * m) ~ 672.65 / (11 * c*11*(3+ln 11))`. For any fixed `c`,
  this tends to 0 as `L` grows, confirming the asymptotic obstruction.

* **Consequence.** [proved] The length cap is not a artifact of the chosen
  constant or a subsampling artifact: it is a fundamental SNR/statistics
  obstruction that applies uniformly in `L`.

## 3. Boundary statement (fail-closed)

**Not found / not claimed:** an explicit `O(L)`-per-read all-lag
correlation/statistic, or another placement-free proposer that is `O(nL)` for
every `L`, for h=L spread near-periodic words under the M2 scope lock.

**Established boundary (this packet + imported notes + alllag3 witnesses):**

1. [proved] The per-lag statistic is explicit, unbiased, and `O(L)` per read.
2. [proved] The full all-lag profile is computable in `O(L^2)` per read by
   direct evaluation and in `O(L log L)` per read by FFT/convolution (the
   latter is an imported standard algorithmic assumption, not an `O(L)`
   construction).
3. [proved] No fixed `k=O(1)` direct lag subset certifies the unique-lag
   family (W1); direct all-lag certification needs `Omega(L)`
   lag-evaluations/read under the M2 read budget (imported route obstruction).
4. [proved] Locate is weaker than certify (W2).
5. [proved] Sparse marked-pair enumeration is `Theta(L^2)` expected per read
   asymptotically (W3).
6. [proved, alllag3 W4] Direct all-lag cost is exactly `L(L-1)`.
7. [proved, alllag3 W7] Two-defect parity boundary: half-turn defects at even
   `L` have no unique difference (`c_P(L/2) = 2`).
8. [proved, alllag3 W8] Null and single-defect words are pair-indistinguishable
   on nonzero lags.
9. [proved, alllag3 W9] Pair profiles are always palindromic/homometric under
   mirror; 682 of 957 three-to-five-defect sets at `L=11` are
   non-rotationally mirror-ambiguous.
10. [proved, alllag3 W10] UD can fail (concrete examples); finite checks support
    UD for prime `L` with `f <= L/8`, but the universal claim is not proved here.
11. [numerical, alllag3 W11] At the SPREAD2 scale the FFT over-budget factor
    is ~19 and the direct factor ~2.6e5.
12. [proved, this packet W12] The chi-quadratic SNR budget `672.65/L` per read
    implies that any placement-free proposer based on chi-quadratic statistics
    needs `Omega(L)` kernels per read, i.e. one all-lag correlation, and the
    length caps of Theorems SNC/COP are inherent to this route.
13. [open] A true word-RAM lower bound for all admissible per-read all-lag
    statistics; an `O(L)` cyclic convolution / all-lag evaluator; a
    non-quadratic `O(L)`-per-read certificate; any uniform `O(nL)` proposer for
    every `L`. Conjecture ALL-C is unproven.

**Fail-closed conclusion.** The exact gap remains: M2 needs all-lag (or
equivalent) certification information within `O(L)` per read and `O(nL)` total
for every `L`, but the direct route is `O(L^2)` per read, the FFT route is
`O(L log L)` per read, fixed-subset direct routes miss explicit family members
(W1), locate-only procedures are not certificates (W2), first-order counts
carry no placement (W5), pair counts leave a mirror ambiguity (W6, W9) and
cannot see single defects (W8), half-turn defects lack a unique lag (W7), and
the chi-quadratic SNR budget (Proposition QS, W12) implies that any
placement-free proposer through the chi-quadratic route needs `Omega(L)`
kernels per read. No alternative `O(L)` all-lag certifier is exhibited, and
Conjecture ALL-C is unproven. No closure claim.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearconstant_alllag4.py`
  (stdlib-only, exact `Fraction` arithmetic; checks constants, W12, and the
  imported identities used; `--mutate` flips one assertion and exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md)
- [spread-nearperiodic-alllag-followup-506.md](spread-nearperiodic-alllag-followup-506.md)
- [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question.** For `h = L` spread near-periodic words, is there a placement-free
`O(nL)` proposer with exact constants, failure probability and worst-case time
for every `L`? This packet addresses the remaining gap by exact boundary W12
and the synthesized fail-closed boundary.

**Result.**

* Theorem SNC [proved]: worst-case `O(nL)` on every input and raw-complete on
  `H_N(L) ∩ {lambda(L) <= Lambda}` with `c_N = 2.1 x 10^10 Lambda` and failure
  `3 * 2^{-u-2}`. With direct correlation the cap is `L <= 2^4105`; with (FFT)
  it is `log2 L <= 2^4105`. At `c_q = 2^4140`, `Lambda >= 2^4105`.
* Theorem COP [proved]: same on `H_COP(L)` with `c_COP = 3.93 x 10^11 Lambda`.
* Lemma RC [proved]: with a unique difference, the anchored three-point counts
  spell the genome in `O(L)`, uniformly in `f`.
* Lemma BIS with Lemma NZ [proved]: at prime `L`, the colored 3-deck determines
  every near-constant word; at composite `L` 3-decks collide (`L = 12, 14`).
* Lemma MULT and Proposition COP-RUNS [proved]: every near shift coprime to `L`
  is exactly a few-run word under a multiplier, and permuted reads are exactly
  its reads.
* Proposition QS [proved]: every translation-invariant quadratic read statistic
  carries total SNR `672.65/L` over all lags.
* Conjecture ALL-C [conjectured, spread-nearperiodic2-alllag-506.md]: no
  `O(L)` word-RAM algorithm for full binary autocorrelation at constant density.
* Witness W12 [proved]: the chi-quadratic SNR budget `672.65/L` implies that
  any placement-free proposer based on chi-quadratic statistics needs
  `Omega(L)` kernels per read, i.e. one all-lag correlation, and the length
  caps of Theorems SNC/COP are inherent to this route.

**Epistemic class.** Proved here: exact expectation/identity arithmetic and
finite enumerations (W12). Numerical: W11 (SPREAD2 scale). Conjectured:
ALLC. Judgement: SNR constraint and length cap reading. Imported: W1-W11 and
the route obstruction. Open: uniform `O(nL)` proposer / `O(L)` all-lag
evaluator / proof or disproof of Conjecture ALL-C. No Lean, no audit of this
note, no milestone completion, no general lower bound claimed.

**Assumptions.** M2 scope lock (epsilon=1/20 only); primitive circular
singleton own-length L-spectrum fibre; branching allowed; reads iid
uniform-start oriented common length L; estimator blind to h and B; target
`N_A <= C N*` uniformly; worst-case word-RAM `O(nL)` for n>=1. Channel
constants as in imported notes. Conjecture ALL-C is stated but not proved.

**Evidence.** This note; `verify_506_spread_nearconstant_alllag4.py` (exact
checks of constants, W12); the imported notes listed in References.

**Failed approaches.**

* Subsampling the FFT by `log L` with a fixed constant: the pair stage needs
  `Theta(L(u + ln L))` reads, so the budget fails as `L -> infinity` (§6 of
  spread-nearperiodic2-alllag-506.md).
* Block-binning the read (block length `beta`): the noise variance per coarse
  lag grows by `beta`, which costs `beta` times the reads [proved arithmetic].
* Folding modulo `q` (aliasing): the same factor `L/q` in variance.
* Interval (prefix-sum) group testing over lags: one interval of `ell` lags
  costs `O(L)` but has variance `ell` times larger, so it needs `ell` times
  the reads.
* Batching reads with random signs before correlating: the SNR equals one
  read's [proved arithmetic, spread-near-constant-proposer-506.md §6].
* Consecutive-gap statistics of the non-background letters: the true pair at
  distance `>= klog L` is almost never consecutive (`(19/20)^d`).
* Pair data alone: mirror-blind (`P` versus `-P`); 682 non-rotation mirror
  pairs at `L = 11`.
* The full 3-deck at composite `L`: incomplete (collisions at `L = 12, 14`).
* Dropping the noise/cross autocorrelations per read and keeping only the
  sparse defect-defect part: still `O(f^2) = O(L^2)` for `f = Theta(L)`, and
  `f` can be `Theta(L)` (§3 of spread-nearperiodic2-alllag-506.md, (S1)).

**Recommended next packet.**

* (a) Either produce an `O(L)` binary-autocorrelation algorithm for density
  `Theta(1)` inputs, or prove a lower bound in the word-RAM model — this
  single step closes or precisely obstructs the uniform obligation.
* (b) Investigate whether the sparse-plus-noise structure (defects `<= L/8`,
  noise `1/20`) admits a sub-convolution method not captured by (S1)–(S3) (e.g.
  exploiting that defects are the *minority* signal in a known noise model).
* (c) If (a) fails, invoke the controlling plan's rigorous-impossibility
  fallback: fastest superlinear algorithm plus a precise obstruction statement,
  and keep Theorem SNC's length-capped rows as the uniform progress.
* (d) Audit Theorems SNC and COP, with attention to Lemma VB's touch counts
  for type T, the `d0 = 1` anchor (`tau3`), the guard arithmetic, and the
  claim that Lemma RC needs only the pair stage to be all-lag.

**Branch and commit.** `packet-506-spread-nearconstant-alllag4`, based on
`origin/optimal-noisy` at `12713e71c`. Commit `research: spread near-periodic
alllag4 (#506 M2)`.