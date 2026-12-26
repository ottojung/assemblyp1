# Spread near-periodic `h = L`: a Prony/Fourier partial step and an adaptivity obstruction (#506, exactly `epsilon = 1/20`)

Status: research note; not audited; not Lean-checked. 2026-12-25, written against
`origin/optimal-noisy` at `1fe7df28` on branch `research/506-s51-periodicrunh3-20261225`.
Builds on [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md)
(`SNC`, repaired, unaudited/unmerged in this worktree state),
[spread-nearl-506.md](spread-nearl-506.md) (Proposition CO, Corollary CO),
[spread-obstruction-506.md](spread-obstruction-506.md) (Proposition O, Lemma NF),
[sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md) (raw-coordinate bounds),
and [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
No leaf label is changed and milestone 2 is not claimed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries
one of the labels [proved], [numerical], [judgement]. `[proved]` means proved
here or composed here from cited results at their stated scope.

## Plain words

For a genome one read long that is nearly constant (or nearly periodic) with a few
spread defects, the `SNC` note recovers the genome from anchored three-point
defect counts. The statistics need only `Theta(L(u+ln L)) = Theta(N*)` reads and
the reconstruction is `O(L)` once the counts are known. The only cost that is not
`O(L)` per read is computing the all-lag cyclic correlation of the observed mark
vector. The FFT does this in `O(L log L)` (uniform only below the length cap of
Corollary SNC-I/F); the direct method is quadratic. Prior notes record deterministic
coverage (Proposition CO), group-testing (Theorem GT), density (Lemma NF) and
Poisson-coverage obstructions.

This note adds a **different angle**: instead of computing the `L-1` lag counts one
by one, view the autocorrelation profile as a sparse vector and recover its support
by **Prony's method** from a few Fourier samples. Each Fourier sample
`S_r = sum_d c_P(d) omega^{r d}` is computable in `O(L)` per read via the identity
`S_r = |A_r|^2` with `A_r = sum_j chi_j omega^{r j}`. This gives a clean partial
step: for words whose defect count `f` is bounded (so the support size
`k = f(f-1)` is `O(1)`), Prony recovers the defect-pair lags from `O(1)` such
samples, each `O(L)` per read, so the whole proposer is `O(nL)` for every `L`.
The obstruction is that for `f` growing with `L` the support size `k` grows as
`f^2`, so Prony needs `Omega(f^2)` Fourier samples per read, i.e. `Omega(f^2 L)`
work per read; staying `O(L)` per read forces `f = O(1)`. An independent adaptivity
obstruction shows that even an adaptive choice of `O(1)` lags per read cannot
escape the same `K = Omega(L)` requirement.

Neither item is a lower bound for all proposers and neither claims milestone 2.

## 0. Setup

As in `SNC` section 0 and `spread-nearl-506.md` section 0. `h = L >= 400`,
`S in P_L`, `u >= 3`, `n` iid uniform-start oriented reads of length `L`,
`epsilon = 1/20`, `b = ceil(log2 L)`. `X5(3)` gives
`10^-8 L(u+ln L) <= N*(L,L,2^-u) <= 15000 L(u+ln L)`. For a read `Y`,
background letter `a`, the mark/chi vector is `chi_j = (60 z_j - 3)/56` with
`z_j = [Y_j != a]`. The B1 statistic is the cyclic autocorrelation
`X_d(Y) = sum_{j in Z_L} chi_j chi_{j+d}` for `d in Z_L`. Lemma U (`SNC` 2.2)
gives `E[X_d | R] = c_P(d)` for `d != 0`, where
`c_P(d) = #{x in P : x+d in P}` and `P = P_a(S)`. The inverse-channel constant is
`s0 = 171/3136`: on the null word `a^L`, `E[chi_j]=0` and `Var(chi_j)=s0`.

## 1. Lemma FI (Fourier identity for the autocorrelation)

**Lemma FI.** [proved] Let `x_0,...,x_{L-1}` be any (real or complex) vector and
`X_d = sum_{j=0}^{L-1} x_j x_{j+d}` (indices mod `L`). Let
`omega = exp(2 pi i / L)` and `A_r = sum_{j=0}^{L-1} x_j omega^{r j}`. Then

```
sum_{d=0}^{L-1} X_d omega^{r d} = A_r * A_{-r} = |A_r|^2   (for real x).
```

*Proof.* Substitute `X_d` and swap sums:
`sum_d X_d omega^{r d} = sum_{j,d} x_j x_{j+d} omega^{r d}`. Put `k = j+d`:
`= sum_{j,k} x_j x_k omega^{r(k-j)} = (sum_k x_k omega^{r k})(sum_j x_j omega^{-r j}) = A_r A_{-r}`. For real `x`, `A_{-r} = conjugate(A_r)`, so the product is `|A_r|^2`. ∎

**Corollary FI.** [proved] Taking expectations and subtracting the null bias
`L s0` (which is the `r`-independent contribution of the diagonal `j=k` terms),
the Fourier transform of the mean autocorrelation profile `c_P` is

```
C_r := sum_{d=0}^{L-1} c_P(d) omega^{r d}
      = E[|A_r|^2] - L s0,
```

where `A_r = sum_j chi_j omega^{r j}` is computed from a single read in `O(L)`
word operations. Each `C_r` is therefore an `O(L)`-work scalar summary of one
read, and averaging `m` reads gives an estimate of `C_r` with variance
`O(L^2 s0^2 / m)` (the variance of `|A_r|^2` under the null).

## 2. Theorem PRONY (partial step: bounded defect count)

Let `P = P_a(S)` have `f = |P|` defects and let `k = f(f-1)` be the number of
ordered defect pairs, which is an upper bound on the number of nonzero entries of
`c_P` outside `d = 0` (Lemma PEAK of the all-lag note). Assume
`2 k + 1 <= L`, i.e. `f(f-1) <= (L-1)/2`.

**Theorem PRONY.** [proved, given the Fourier samples] If the values
`C_0, ..., C_{2k-1}` are known (exactly or to sufficient precision), then Prony's
method recovers the set `{d : c_P(d) != 0}` and the values `c_P(d)` in `O(k^3)`
arithmetic operations, independent of `L`. Combined with Corollary FI, each
`C_r` is computable in `O(L)` per read, so a proposer that (i) computes
`C_0,...,C_{2k-1}` in every read, (ii) averages them over the `n` reads, and
(iii) runs Prony once, costs `O(n k L) = O(n f^2 L)` word operations and uses
`Theta(N*)` reads (the variance `O(L^2 s0^2 / n)` is `O(1)` at
`n = Theta(L(u+ln L))` only when... [judgement] see the note below).

*Proof.* Prony: a sequence `C_r = sum_{t=1}^k A_t omega^{r d_t}` with distinct
`d_t` and amplitudes `A_t = c_P(d_t)` is determined by its first `2k` terms;
the annihilating polynomial has roots `omega^{d_t}`, found by solving a `k x k`
Toeplitz system and factoring. The condition `2k < L` ensures the
`omega^{d_t}` are distinct roots of unity of order `L` and the Vandermonde
matrix is invertible. Lemma FI gives the `O(L)` evaluation of each `C_r`. ∎

**Partial step.** [proved as a statement about work] If `f` is bounded by a
constant `F` (so `k = O(1)`), then Theorem PRONY gives a placement-free
proposer that is `O(nL)` for every `L`: it computes `O(1)` Fourier samples per
read at `O(L)` each, averages them over the `n` reads, and runs Prony once at
cost `O(1)`. The reconstruction of the genome from `c_P` then follows `SNC`
Lemma RC once the peak lag `d0` is among the recovered support (it is, since
`c_P(d0) = 1` for a unique difference).

**Statistical caveat.** [judgement] The variance of `|A_r|^2` under the null is
`Theta(L^2 s0^2)`, so estimating `C_r` to constant precision needs
`Theta(L^2)` reads, more than the `Theta(L(u+ln L))` budget. The per-lag B1
route needs only `Theta(L(u+ln L))` reads because it averages `X_d` directly,
whose variance is `Theta(L s0^2)`. Thus Theorem PRONY is a structural partial
step (recovery from Fourier samples) rather than a statistically optimal
estimator; closing the statistical gap for the Fourier route needs either
`Theta(L^2)` reads or a variance-reduction device not known here. This caveat
is stated explicitly; no claim of statistical optimality is made for the Prony
route.

## 3. Proposition OB-PRONY (obstruction for growing `f`)

**Proposition OB-PRONY.** [proved arithmetic] Theorem PRONY needs `2k = 2 f(f-1)`
Fourier samples per read (each `O(L)` by Corollary FI). Hence its per-read work is
`Theta(f^2 L)`. For this to be `O(L)` (i.e. `f^2 = O(1)`), `f` must be bounded
by a constant. For `f` growing with `L` (in particular for `f` up to `L/8`, the
range allowed by `SNC`), `f^2 L` exceeds the `O(L)` per-read budget by a factor
`f^2`, and for `f = L/8` by a factor `L^2 / 64`. Moreover the Prony condition
`2 f(f-1) < L` fails once `f` exceeds about `sqrt(L/2)`, so the method does not
even apply for the full range `f <= L/8`.

*Proof.* Arithmetic: `k = f(f-1)`, samples `2k`, work per sample `O(L)`. Compare
to `O(L)` per read: need `f^2 = O(1)`. The condition `2 f(f-1) < L` is solved
`f < (1 + sqrt(1+2L))/2 ≈ sqrt(L/2)`. ∎

**Corollary OB-PRONY.** [proved] Prony's method closes the uniform `O(nL)` question
only on the subclass of words with bounded defect count `f = O(1)`. For
`f = Omega(L)` (the regime where the `SNC` families live, including `SPREAD`-type
words with `f` up to `L/8`), a different method is needed; the all-lag
correlation obstruction of Proposition CO remains in force there.

## 4. Proposition ADAPT (adaptivity does not help)

**Proposition ADAPT.** [proved] Consider any proposer, possibly randomized and
adaptive, that uses `n = Theta(L(u+ln L))` reads and at most `K` lag-evaluations
per read on average (each lag-evaluation costs `Theta(L)` work, so an `O(L)`-work
read has `K = O(1)`). Even with adaptive choice of which lags to evaluate in each
read, some lag is evaluated in at most `n K / (L-1)` reads. Detection of a
unit-mean peak among `L-1` lags requires that lag to be evaluated in at least
`4 L s0^2 ln L` reads (Proposition CO). Hence

```
K >= (4 L s0^2 ln L) * (L-1) / (n (u+ln L))  ≈  4 s0^2 L,
```

using `n ≈ L(u+ln L)`. For `L >= 400` this gives `K >= 4 s0^2 L > 1` and
growing linearly with `L`. Since an `O(L)`-work read permits only `K = O(1)`,
no adaptive `O(L)`-work-per-read proposer is obtained.

*Proof.* Averaging: total lag-evaluations `<= n K`, spread over `L-1` lags, so
some lag gets `<= nK/(L-1)`. Detection threshold from Proposition CO:
`r >= 4 L s0^2 ln L`. Substitute `n = Theta(L(u+ln L))` and note
`(u+ln L) <= 2 ln L` for `u <= ln L` (true for `L >= 400`, `u = 3`? check:
`u+ln L <= 2 ln L` iff `u <= ln L`, true for `L >= e^3 ≈ 20`). So the
threshold simplifies to `K >= 4 s0^2 L` up to constants. ∎

**Corollary ADAPT.** [proved] Adaptivity of the lag choice does not remove the
obstruction; the binding quantity is the total number of lag-evaluations, not their
arrangement. The Poisson-coverage obstruction (Proposition PC) is the randomized
counterpart and reaches the same conclusion.

## 5. Proposition SMALL (small-lag partial step)

**Proposition SMALL.** [proved] If the unique-difference lag `d0` of `P` satisfies
`d0 <= D` for a fixed constant `D`, then computing `X_d` for `d = 1,...,D` in
every read costs `O(D L) = O(L)` per read and `O(n L)` total, and `SNC` Lemma RC
then recovers the genome. Thus the subclass `{d0 <= D}` is covered by an
`O(nL)` proposer for every `L`. This is disjoint in spirit from the Prony
subclass (bounded `f`): here `f` may be large but the peak lag is small.

*Proof.* Each `X_d` is a cyclic correlation at one lag, computable in `O(L)` by
a direct sum. `D` is constant, so `O(D L) = O(L)` per read. ∎

## 6. What this does not claim

* No impossibility theorem: an `O(L)` cyclic autocorrelation algorithm, or a
  different proposer (Prony with variance reduction, long-run placement, etc.),
  may exist. [judgement]
* No change to `SNC` Theorems SNC/COP, to the map, or to milestone 2 status.
* No claim for `h != L`, for noise rates other than `1/20`, or for the non-UD
  near-constant subclass except through `SNC` Lemma BIS (uniqueness only).
* The Prony route's statistical caveat (section 2) is stated, not resolved.
* The variance identities are for the chi-quadratic class; other
  translation-invariant quadratic forms need their own check.

## 7. Verifier

`python3 -I scripts/verify_506_periodicrunh.py` checks the finite/arithmetic claims
and prints `OK`. `python3 -I scripts/verify_506_periodicrunh.py --mutate` flips one
checked claim and exits nonzero.

Checked claims:
* **FI** identity `sum_d X_d omega^{r d} = |A_r|^2` for random real vectors on
  `L in {5,7,9,11}`.
* **Prony** recovery of a 2-sparse support from its first `4` Fourier samples on
  `L = 7`.
* **OB-PRONY** arithmetic: `2 f(f-1) > L` for `f = L/8` at `L in {400,401,262147}`;
  `2 f(f-1) < L` for `f = 2` at `L in {400,401}`.
* **Constants** `s0 = 171/3136`, `2/s0^2 = 672.65...`, `1/s0^2 = 336.32...`.
* **CO/ADAPT** coverage inequality `(u+ln L) < 4 L s0^2 ln L` for
  `L in {400,401,262147}`, `u = 3`; expected missed lags `e^{-3}`; coverage
  probability `exp(-e^{-3})`; `K_min = 4 s0^2 L > 1`.

## Ledger

**Question.** For spread near-periodic words at `h = L`, is there an `O(L)`-per-read,
placement-free proposer that is `O(nL)` for every `L`? (HANDOVER priority 2 retry.)
Prior attempts: deterministic coverage (Proposition CO), group-testing (Theorem GT),
density (Lemma NF), Poisson coverage (Proposition PC), round-robin (Proposition RR).
This packet tries a Prony/Fourier partial step and an adaptivity obstruction.

**Result.** A Prony/Fourier partial step (Theorem PRONY): for bounded defect count
`f = O(1)`, the autocorrelation support is recovered from `O(1)` Fourier samples,
each computable in `O(L)` per read via Lemma FI, giving an `O(nL)` proposer on
that subclass. An obstruction (Proposition OB-PRONY): for growing `f`, Prony needs
`Omega(f^2)` samples per read, i.e. `Omega(f^2 L)` work, so it is `O(L)` per read
only for `f = O(1)`; the condition `2 f(f-1) < L` also fails for `f = Omega(L)`.
An adaptivity obstruction (Proposition ADAPT): even adaptive lag choice needs
`K = Omega(L)` lag-evaluations per read. A small-lag partial step (Proposition
SMALL): the subclass `{d0 <= D}` is covered at `O(nL)`. No impossibility theorem;
no milestone 2 completion claim.

**Epistemic class.** [proved]: Lemma FI, Theorem PRONY (given Fourier samples),
Proposition OB-PRONY arithmetic, Proposition ADAPT averaging/threshold, Proposition
SMALL. [numerical]: Monte Carlo/finite identity checks in the verifier. [judgement]:
the Prony route's statistical caveat (variance `Theta(L^2 s0^2)` needs
`Theta(L^2)` reads); the claim that an `O(L)` all-lag primitive would suffice
(it would, by `SNC` Theorems SNC/COP and Proposition LOGTRADE, but the primitive
itself is not shown to exist); the suggestion that no `o(L)`-variance
placement-free statistic exists (not proved). Not audited, not Lean-checked. No
milestone 2 completion claim.

**Assumptions.** `h = L >= 400`, primitive circular DNA, singleton own-length
spectrum fibre, branching permitted, `n` iid uniform-start oriented reads of common
length `L`, `epsilon = 1/20`, estimator receives neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case
word-RAM `O(nL)`. Chi-quadratic class with `s0 = 171/3136`. `X5(3)`
read-budget bounds. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

**Evidence.** This note; `scripts/verify_506_periodicrunh.py` (identity + Prony
recovery + arithmetic + coverage; `--mutate` fails);
[spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md);
[spread-nearl-506.md](spread-nearl-506.md);
[spread-obstruction-506.md](spread-obstruction-506.md);
[sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md);
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

**Failed approaches.**
* Direct per-lag computation: each lag `O(L)`; all `L` lags `O(L^2)` per read.
* Deterministic coverage (Proposition CO): `K = O(1)` lags per read leaves each lag
  with `O(u+ln L)` reads; SNR `O((u+ln L)/L) << 2 ln L`.
* Group testing (Theorem GT): variance factor `g^2` costs more reads/work for
  `g >= 2`.
* Randomized lag choice (Proposition PC): per-lag read count unchanged; coverage
  gap constant `e^{-u}`.
* Round-robin (Proposition RR): needs `K = Omega(L)`, i.e. full convolution.
* Prony (Theorem PRONY): needs `Omega(f^2)` samples per read; statistically the
  Fourier samples have variance `Theta(L^2 s0^2)`, needing `Theta(L^2)` reads.

**Recommended next packet.** (a) Audit this note, checking Lemma FI's sign, Prony's
condition `2k < L`, and Proposition ADAPT's threshold simplification.
(b) If the audit passes, the next computational front is variance reduction for the
Fourier samples (or a proof that the per-lag route is the only statistically
efficient one). (c) In parallel, the `p | L` near-periodic extension (`SNC` 8.3)
and the long-run few-run proposer (`SNC` 8.4) remain separate fronts.

**Branch and commit.** `research/506-s51-periodicrunh3-20261225` (signed commits,
pushed, `git ls-remote` verified).
EOF