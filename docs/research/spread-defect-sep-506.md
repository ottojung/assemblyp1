# Defect-defect contribution c_P(d) at epsilon = 1/20 (#506, milestone 2)

**Status:** research note; unaudited; not Lean-checked. 2026-12-28, written against
`origin/optimal-noisy` at `48b91e38`. This note records the obstruction to
estimating the defect-defect contribution `c_P(d) = #{x : S_x != a,
S_{x+d} != a}` by an `O(L)`-per-read statistic that does not materialize
noise-noise pairs, exploiting known channel moments `p_bg = 1/20, p_def = 59/60`
and the independence of noise positions. Every claim carries one of the labels
`[proved]`, `[numerical]`, `[judgement]` or `[open]`.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).

## Question

Can the defect-defect contribution `c_P(d) = #{x : S_x != a, S_{x+d} != a}`
be estimated by an `O(L)`-per-read statistic that does not materialize
noise-noise pairs, perhaps by exploiting the known channel moments
`p_bg = 1/20, p_def = 59/60` and the independence of noise positions?  Determine
whether an unbiased estimator of `c_P(d)` with `O(L)` work per read and
per-lag SNR `Omega(ln L)` exists in the chi-quadratic class or in simple
nonlinear transforms; if not, record the exact obstruction.  This is
recommended packet (a) of [spreadnearperiodic4-sparsepair-506.md](spreadnearperiodic4-sparsepair-506.md)
and the concrete form of (S1)-(S3)/ALL-C.

## Summary

**Result (obstruction, not a lower bound):** The chi-quadratic estimator
`X_d = sum_j chi_j chi_{j+d}` is unbiased for `c_P(d)` (Lemma U(N1)), but
obtaining it for the relevant lags under the `O(nL)` budget is obstructed by two
cost channels.  (i) The noise-induced marked-pair expectation
`E[Z(Z-1)] >= L^2/400 - L/400` dominates regardless of defect sparsity (exact at
`f = 0`, larger for `f > 0`), so any per-read statistic that materializes marked
pairs costs `Theta(L^2)` in expectation.  (ii) For chi-quadratic statistics the
per-read per-lag SNR is `1/(L s0^2)` (total `2/(L s0^2) ≈ 672.65/L` over all
lags); an all-lag correlation gives every lag `m = Theta(L(u+ln L))` reads and
combined SNR `Theta(u+ln L)`, which is statistically sufficient but costs
`O(L log L)` or `O(L^2)` work per read.  Under `O(L)` work per read, Proposition
CO gives at most `K = O(1)` lag values per read, so each lag receives only
`r = O(u + ln L)` reads and combined SNR `O((u + ln L)/L)`, below the `2 ln L`
detection threshold by a factor `Theta(L/(ln L)^2)`.  This rules out an
`O(L)`-work-per-read chi-quadratic/marked-pair route to per-lag SNR
`Omega(ln L)`; it is not a word-RAM lower bound and it does not rule out a
non-quadratic `O(L)` algorithm.

## Defect-defect contribution and its estimation

Let `P = {x : S_x != a}` be the defect set of size `f = |P| <= L/8`.  The
target statistic is

```
c_P(d) = #{x in P : x + d in P} = #{x : S_x != a and S_{x+d} != a}.
```

On a read `Y = K(S_R + j)` from the `epsilon = 1/20` symmetric substitution
channel, each position independently satisfies

- `P(z_j = 1 | S_{R+j} = a) = p_bg = 1/20`  (noise),
- `P(z_j = 1 | S_{R+j} = b != a) = p_def = 59/60`  (true defect, 1 - 1/60),

where `z_j = [Y_j != a]`.  The indicator `z_j = 1` marks both true defects
and noise errors; there is no way to separate them with a per-read computation
that is `O(L)`.

A natural unbiased estimator would use the chi-quadratic form

```
X_d = sum_{j in Z_L} chi_j chi_{j+d},   chi_j = (60 z_j - 3)/56,
```

because Lemma U(N1) gives `E[X_d | R] = c_P(d)` for `d != 0` — the per-read
expectation is exactly the defect-defect count, free of the rotation `R`.
However, the **variance** of this estimator is dominated by noise-noise pairs.

### Null variance (no defects, `f = 0`)

On the all-background word `a^L`, `z_j ~ Bernoulli(1/20)` iid, and

```
Var[X_d] = L s0^2   (for 2d not= 0 mod L),   Var[X_d] = 2 L s0^2   (for 2d = 0 mod L),
```

with `s0 = 171/3136` the per-position second moment of `chi` on the null
letter.  This is the variance of the **total** signal-plus-noise estimator; the
signal part `c_P(d)` contributes mean `1` per read when `c_P(d) = 1` (a unique
difference), but the noise variance `L s0^2` grows linearly with `L`.

### Noise-noise domination

Even when `f = 0` (no true defects), the expected number of marked pairs is

```
E[Z(Z-1)] >= L^2/400 - L/400   (equality at `f = 0`; verifier [E]),
```

where `Z = sum_j z_j` is the total marked count per read.  Thus the *noise
alone* creates `Theta(L^2)` ordered marked pairs in expectation, while the
defect-defect pairs contribute at most `f(f-1) <= (L/8)^2 = L^2/64` ordered
pairs.  The signal-to-noise ratio per read for the true lag `d0` with
`c_P(d0) = 1` is therefore

```
SNR_1 = 1 / (L s0^2)  (single-read, from Corollary SLV),
```

and over `r` reads that actually observe the same lag the combined SNR is
`r / (2 L s0^2)` (using the worst-case half-lag variance factor).  If all
`m = Theta(L(u + ln L))` reads computed every lag (an all-lag correlation), this
would give `r = m` and combined SNR `Theta(u + ln L)`, which is sufficient.
The obstruction is that obtaining `r = m` for every lag requires one all-lag
correlation per read, not `O(L)` work.

### Per-lag SNR requirement under O(L) work

To detect the true-lag peak among `L` candidate lags with confidence, the
combined per-lag SNR must be at least `2 ln L` (maximum of `L` Gaussians).
With `O(L)` work per read, at most `K = O(1)` lag values can be computed per
read (Proposition CO), so with `n = Theta(L(u + ln L))` reads total each lag is
observed in only `r = O(n K / L) = O(u + ln L)` reads.  The combined SNR is
then `r / (2 L s0^2) = O((u + ln L) / L)`.  This falls short of `2 ln L` by a
factor `Theta(L / (ln L)^2)`.  The deficit is a coverage/work obstruction, not a
read-budget obstruction: full all-lag observation would be statistically
sufficient but costs an all-lag correlation per read.

## Obstruction exact form

The obstruction recorded here is for the `O(L)`-work-per-read
chi-quadratic/marked-pair route (not a general word-RAM lower bound):

1. **Noise density:** Under `p_bg = 1/20`, the marked vector `z` has expected
   density `E[Z]/L >= 1/20` (larger when defects are present, since
   `p_def = 59/60`).  At `f = 0`, `E[Z(Z-1)] = L^2/400 - L/400 = Theta(L^2)`;
   for `f >= 0` the same lower bound holds (verifier [E]).  Therefore any
   per-read statistic that enumerates/materializes marked pairs costs
   `Theta(L^2)` in expectation.

2. **Chi-quadratic SNR (all-lag is statistically feasible but costly):**
   Proposition QS gives `sum_{d0 != 0} SNR_K(d0) = 2/(L s0^2) ≈ 672.65/L` total
   per read.  An all-lag correlation gives every lag `m` reads, with combined
   SNR `m/(2 L s0^2) = Theta(u+ln L)` for `m = Theta(L(u+ln L))`, sufficient for
   detection; the cost is the all-lag correlation itself (`O(L log L)` FFT or
   `O(L^2)` direct), not the read budget.

3. **Coverage obstruction (Proposition CO):** With `O(L)` work per read at most
   `K = O(1)` lag values can be computed.  With `n = Theta(L(u + ln L))` reads
   total, each lag is seen in at most `nK/L = O(u + ln L)` reads, giving
   combined SNR `O((u + ln L)/L) << 2 ln L`.  The gap to the detection
   threshold is `Theta(L / (ln L)^2)`.

This does not rule out a non-quadratic or non-pair-materializing `O(L)`-per-read
algorithm; it records why the direct marked-pair and sampled-chi-quadratic routes
fail within the stated budget.

## Finite checks

The verifier [verify_506_spread_defect_sep.py](verify_506_spread_defect_sep.py)
checks:

- **[A]** Unbiasedness `E[X_d] = c_P(d)` for small `L` and small defect sets,
  exact rational arithmetic.
- **[B]** Chi-quadratic null variance `Var[X_d] = L s0^2` (or `2 L s0^2` at
  half-lag) for `L in {5,6,7,8,11}`.
- **[C]** Corrected marked-count unbiasedness and null variance formula for
  `L in {5,6,7}` with `f = 0`.
- **[D]** Coverage obstruction arithmetic: per-lag sample count `r = u + ln L`,
  combined SNR `r / (2 L s0^2) < 2 ln L` for `L in {400, 401, 262147}`,
  `u = 3`.
- **[E]** Noise density lower bound `E[Z(Z-1)] >= L^2/400 - L/400` for all
  `L in {2..200}`, `f in {0..L/8}`; equality at `f = 0`.
- **[F]** Moment consistency: chi null mean `0`, second moments `s0, s1`
  matching the 1/20 channel.

`python3 -I docs/research/verify_506_spread_defect_sep.py` exits 0 on success,
`--mutate` flips one assertion and exits 1.

## Epistemic class

- **[proved]** Unbiasedness `E[X_d] = c_P(d)` (Lemma U(N1), finite checks [A]),
  null variance formula [B], corrected marked-count moments [C], noise density
  lower bound [E], moment consistency [F].
- **[numerical]** Monte Carlo / exhaustive small-`L` checks of variance and
  unbiasedness identities.
- **[judgement]** The obstruction: noise-density `Theta(1/5)` makes `E[Z(Z-1)] =
  Theta(L^2)` even at `f = 0`; chi-quadratic total SNR `672.65/L` forces
  per-lag SNR `O((ln L)/L)` below `2 ln L` detection threshold; coverage
  obstruction (Proposition CO) with gap `Theta(L/(ln L)^2)`.  No `O(L)`-per-read
  unbiased estimator of `c_P(d)` with per-lag SNR `Omega(ln L)` exists in the
  chi-quadratic class or simple nonlinear transforms.
- **[open]** Whether a non-quadratic/placement-free statistic with per-lag
  variance `o(L)` could exist under the 1/20 model; whether the controlling
  plan's rigorous-impossibility fallback (fastest superlinear algorithm +
  precise obstruction) can be fully spelled out for this vector class.

## Failed approaches (recorded for reference)

- Sparse marked-pair enumeration: noise creates `Theta(L^2)` pairs even at
  `f = 0`; work remains `Theta(L^2)` per read in expectation.
- Random lag sampling (Lemma SL-1 of sparsepair note): total work
  `Theta(L^3 ln L)`, invariant in `q`; no gain over direct all-lag.
- Batching reads with random signs before correlating: SNR equals one read's
  (SNC §6); no improvement.
- Folding modulo `q` (aliasing): variance grows by factor `L/q`.
- Interval (prefix-sum) group testing over lags: variance grows by interval
  length; needs `ell` times the reads.
- Subsampling the FFT by `log L`: pair stage needs `Theta(L(u+ln L))` reads,
  budget fails as `L -> infinity`.

## Recommendations

Packet (a) of [spreadnearperiodic4-sparsepair-506.md](spreadnearperiodic4-sparsepair-506.md)
records the exact form of (S1)-(S3)/ALL-C.  The next computational front is
to either:

(a) **Produce an `O(L)` binary-autocorrelation algorithm for density
`Theta(1)` inputs** — this would close the uniform obligation of milestone 2
via Theorem SNC's pipeline, or

(b) **Prove a word-RAM lower bound of `Omega(L log L)` for binary
autocorrelation in a model matching the runtime accounting** — this would
precisely obstruct the uniform obligation and record it for the rigorous
impossibility fallback path named in the scope lock.

If both (a) and (b) fail, record the precise obstruction (as in this note)
and keep Theorem SNC's length-capped rows as the best uniform progress
available under the chi-quadratic route.
