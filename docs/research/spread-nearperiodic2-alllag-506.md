# All-lag correlation at `O(L)` per read for `h = L` spread near-periodic words: investigation and obstruction (#506, milestone 2)

Status: research note; unaudited; not Lean-checked. Session 51, 2026-12-26, written against `origin/optimal-noisy` at `78b63e2a`. It builds on the audited/merged notes [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) (Theorems SNC, COP, Lemma RC, Proposition QS), [spread-gain-506.md](spread-gain-506.md), [psound-nonspread-506.md](psound-nonspread-506.md) and [band-end-anchor-next-506.md](band-end-anchor-next-506.md), and on the controlling plan [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited, no leaf label is changed, milestone 2 is not claimed. Every claim carries one of the labels [proved], [numerical], [judgement], [conjectured] or [open].

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

Companion finite verifier: [verify_506_spread_nearperiodic2_alllag.py](verify_506_spread_nearperiodic2_alllag.py) (standard library only; `python3 -I`; exact rationals in the algebraic checks; under a second). It checks the finite instances and constant arithmetic of §§2–4; it checks no analytical proof.

## Plain-words summary

The spread note (Theorem SNC) gives a placement-free `O(nL)` proposer for `h = L` near-constant words, but only up to a length cap: with direct correlation the cap is `L <= 2^4105`, with an FFT `log2 L <= 2^4105`. The reason is that the reconstruction (Lemma RC) needs, for every lag `d`, an estimate of `c_P(d) = #{x in P : x + d in P}` (the number of defect pairs at distance `d`). Estimating all `L` of these from reads is an **all-lag autocorrelation** of the per-read marked vector. The known ways to compute it are `O(L^2)` per read directly or `O(L log L)` per read by FFT; neither is `O(L)`. The uniform question — `O(nL)` for *every* `L` — is exactly the question of whether an `O(L)`-per-read all-lag correlation exists (Proposition QS and §6 of the spread note).

This note investigates that question. Its findings:

1. **The all-lag object is well defined and irreducible to a smaller one.** The per-read statistic is the autocorrelation of the two-level vector `chi_j = (60 z_j - 3)/56`, where `z_j = [Y_j != a]`. The affine reduction (§2) shows this autocorrelation is, up to an `O(L)` correction that costs one pass, the autocorrelation of the binary vector `z`. So the problem is exactly the all-lag autocorrelation of a binary sequence of length `L` with density about `1/5`.

2. **No `O(L)` exact algorithm is known, and none is found here.** Direct enumeration costs `Theta(n L (L/5)) = Theta(L^3 ln L / 5)` (per-lag route) or `Theta(n (L/5)^2) = Theta(L^3 ln L / 25)` (pair route) total over `n = Theta(L ln L)` reads; the FFT costs `Theta(n L log L) = Theta(L^2 ln L log L)`, which is `Theta(log L)` over the `O(nL)` budget. Neither meets the budget uniformly (Lemma ALL-2).

3. **The chi-quadratic route needs the all-lag correlation.** By Proposition QS, every translation-invariant quadratic read statistic carries total SNR `672.65/L` over all `L` lags; deciding every lag needs `Omega(L)` independent kernels per read, which is one all-lag correlation (§3). Batching reads with random signs does not reduce the work: the SNR equals one read's.

4. **Alternative proposers do not remove the obstruction.** Bounded-`f` 3-deck reconstruction (Lemma BIS) still needs `d0`, which is an all-lag quantity. The `p | L` periodic route (spread note §8.3) needs all-lag counts restricted to `p Z_L`. The COP/few-run route (Theorem COP) has the same all-lag stage 0. Long-run single-read placement (§8.4 of the spread note) needs `g*`, again an all-lag minimum of `D(S, s)`.

5. **Conjecture (stated, not proved).** No word-RAM algorithm computes the full all-lag autocorrelation of a binary sequence of length `L` and density `Theta(1)` in `O(L)` time. Equivalently, the length cap in Theorem SNC is inherent to the chi-quadratic route, not an artifact of the chosen correlation routine. If this conjecture holds, a uniform `O(nL)` proposer for `h = L` spread words must be non-quadratic or must exploit a property of these words not captured by Proposition QS.

6. **What is open.** Whether a non-quadratic placement-free proposer exists at all (the rigorous-impossibility fallback of the controlling plan remains available but uninvoked); whether the conjecture has a lower bound in any model; and whether the specific sparse-plus-noise structure (defects `<= L/8`, noise `1/20`) admits a sub-convolution algorithm.

## 0. Conventions

As in [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) §0:

* `L >= 2` read length, `h = L` genome length, channel `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `lambda = 14/15`. `M(w,y)` is the inverse-channel estimator of [almost-constant-proposer-506.md](almost-constant-proposer-506.md) (Lemma S): `M(w,y) = 59/56` if `y = w`, else `-1/56`.
* `z_j = [Y_j != a]`, `chi_j = (60 z_j - 3)/56 = sum_{b != a} M(b, Y_j)`. Values: `chi_j = 57/56` if `z_j = 1`, `-3/56` if `z_j = 0`.
* `N(d) = #{j : z_j = z_{j+d} = 1}` (cyclic), `Z = sum_j z_j`, `X_d = sum_j chi_j chi_{j+d}`.
* `s0 = 171/3136` (per-position variance, i.e. second moment, of `chi` on the background letter); the QS variance formula uses `s0^2 = (171/3136)^2`.
* `AC` is a routine returning the exact cyclic cross-correlation in at most `kappa L lambda(L)` word operations: (I) direct, `lambda(L) = L`; (FFT), `lambda(L) = ceil(log2 L)`.

## 1. The all-lag object

**Definition (all-lag autocorrelation of a read).** Given one read `Y` of length `L` and a background letter `a`, form `z_j = [Y_j != a]` for `j in Z_L`. The all-lag autocorrelation is the vector

```
N(d) = sum_{j in Z_L} z_j z_{j+d},   d in Z_L,
```

equivalently the cyclic convolution of `z` with itself. The chi-level autocorrelation is `X_d = sum_j chi_j chi_{j+d}`.

**Lemma ALL-1 (affine reduction).** [proved; verifier [A]]

```
X_d = L B^2 + 2 (A - B) B Z + (A - B)^2 N(d),
```

with `A = 57/56`, `B = -3/56`, `(A - B) = 15/14`. In particular `X_d` is an affine function of `N(d)` plus the two scalars `L, Z`, both computable in `O(L)` per read. Hence computing the vector `(X_d)_{d}` for one read is exactly as hard as computing `(N(d))_{d}`.

*Proof.* Substitute `chi_j = B + (A-B) z_j` and expand the product; `sum_j z_{j+d} = Z`. ∎

**Consequence.** The all-lag problem is the all-lag autocorrelation of a **binary** sequence. The values `z_j` are `0/1`; the density is `E[z_j] ≈ 1/20` on background positions and `≈ 19/20` on defect positions, so a typical read has about `L/5` ones. [proved; verifier [A] checks the identity exactly on small sequences.]

**Lemma ALL-2 (cost of the known routes).** [proved, counting]

* Direct: for each lag `d`, summing over the `D ≈ L/5` marked positions costs `O(D)` per lag, total `O(L D) = O(L^2/5)` per read; over `n = Theta(L ln L)` reads, `Theta(n L^2) = Theta(L^3 ln L)`.
* FFT: one convolution of length `L` costs `Theta(L log L)` per read; over `n` reads, `Theta(n L log L) = Theta(L^2 ln L log L)`.
* The budget is `Theta(n L) = Theta(L^2 ln L)`.

The FFT route is `Theta(log L)` over budget; the direct route is `Theta(L)` over budget. [proved arithmetic; verifier [D] checks the ratios for the `SPREAD2` scale `L = 262147`.]

## 2. Why the chi-quadratic route needs all `L` lags

**Proposition QS (reproduced).** [proved; verifier [B] checks the arithmetic] For any translation-invariant kernel `K` and `Q_K(Y) = sum_{j != j'} K(j'-j) chi_j chi_{j'}`, on the null word `a^L` we have `E Q_K = 0` and `Var Q_K = (L s0^2/2) sum_{d != 0} (K(d)+K(-d))^2`; on a two-defect word with defect distance `d0`, `E Q_K = K(d0)+K(-d0)`. Therefore

```
sum_{d0 != 0} SNR_K(d0) = 2/(L s0^2) = 19668992/(29241 L) ≈ 672.65/L.
```

*Scope.* This identity is for the chi-quadratic class. Fixed-letter forms have their own (different) total SNR; the argument below uses chi because it is the form whose null variance is `s0^2` and whose mean is the defect indicator. [proved; see [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) §6, Proposition QS and its scope note.]

**Proposition ALL-3 (linear-algebraic necessity, chi-quadratic route).** [proved given QS; judgement on the "necessity" reading] A method that, per read, computes `q` translation-invariant chi-quadratic statistics on `m = Theta(L(u+ln L))` reads must take `q = Omega(L)` to give per-lag SNR `Omega(ln L)` at the true defect distances (the only distances with nonzero mean). Evaluating `q` such statistics separately costs `Theta(q L) = Theta(L^2)` per read; evaluating them jointly is exactly one all-lag correlation `AC`. Therefore the chi-quadratic route needs one `AC` per read.

*Proof.* Total SNR over all lags is `O(1/L)` per read (QS). Spread over `L` lags, a single statistic gives per-lag SNR `O(1/L^2)` per read; over `m` reads this is `O(m/L^2) = O((u+ln L)/L)`, below the `Omega(1)` needed to decide a lag. To raise the true-distance SNRs to `Omega(ln L)` while keeping null-distance SNRs below `O(1)`, one needs `Omega(L)` independent kernels, i.e. `q = Omega(L)`. ∎

**Lemma ALL-4 (batching does not help).** [proved arithmetic, same variance count] Correlating a batch of `B` reads with random signs before taking the correlation has SNR equal to one read's: the cross terms between distinct reads have the same size as the signal terms and cancel in expectation. [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) §6.]

## 3. Can the all-lag correlation be done in `O(L)` per read?

This is the core question. We state what is known, what is conjectured, and what is open.

**Known.** In the algebraic / FFT model the all-lag autocorrelation of a length-`L` sequence is computable in `O(L log L)` and no `O(L)` algorithm is known for general sequences. Direct enumeration is `O(L * D)` where `D` is the number of ones, which is `Theta(L^2)` here (`D ≈ L/5`). [imported: standard convolution bounds; not re-proved here.]

**Structure available here.** The sequence is binary with density `≈ 1/5`, and it decomposes as (sparse defects, probability `≈ 19/20` of being `1`) plus (noise on background, probability `≈ 1/20` of being `1`). Three structural observations:

* (S1) The defect part is sparse: at most `L/8` ones. Its autocorrelation is computable in `O(f^2) = O(L^2)` in the worst case (`f` up to `L/8`), and in `O(1)` when `f = O(1)`. It is not `O(L)` for `f = Theta(L)`.
* (S2) The noise part is i.i.d. Bernoulli(`1/20`); its per-read autocorrelation is a random perturbation of the constant `L/400`. Its contribution to the *mean* over reads is the constant `L/400` at every lag, computable in `O(1)` once `L` is known; only its per-read fluctuation matters, and that fluctuation cancels over `m = Theta(L ln L)` reads. [judgement: the cancellation is the same CLT argument as Lemma B; a rigorous bound on the residual after dropping the noise autocorrelation is not written here.]
* (S3) The cross (defect × noise) part has mean proportional to `f` and fluctuation `O(sqrt(f L/20))` per read; over `m` reads it is `O(sqrt(f L/(20 m))) = O(sqrt(f/(20 ln L)))`, small for `f <= L/8` and large `L`.

**What these observations give.** They suggest that one *might* drop the noise and cross autocorrelations per read and recover them from their means, computing only the sparse defect-defect autocorrelation. But (S1) says the defect-defect part is `O(f^2)`, which is `O(L^2)` for `f = Theta(L)`. Since `f` can be as large as `L/8` (and `N*` does not grow with `f`, so a growing `f` cannot be paid for [spread note §7]), this does not yield an `O(L)` method for the whole class. It yields an `O(L)` method only for `f = O(sqrt(L))`, a proper subclass.

**Conjecture ALL-C (stated, not proved).** [conjectured] No word-RAM algorithm computes, for every binary sequence of length `L` with density `Theta(1)`, all `L` cyclic autocorrelation coefficients `N(d)` in `O(L)` time. Equivalently, the all-lag autocorrelation problem has no linear-time algorithm in the word-RAM model, even for binary inputs of constant density.

*Status.* This is a conjecture, not a theorem. No lower bound is proved here or cited from the literature in a form that applies (the known convolution lower bounds are in the algebraic decision-tree model and concern general, not binary, sequences). Failed constructions are not impossibility proofs (scope lock); this conjecture is offered as the natural reading of the obstruction, not as a result.

**What would settle it.** Either (i) an `O(L)` algorithm for binary autocorrelation (which would close milestone 2's uniform obligation via Theorem SNC's pipeline), or (ii) a lower bound of `Omega(L log L)` for binary autocorrelation in a model that matches the word-RAM accounting used by the runtime claim. Neither is available.

## 4. Do alternative proposers remove the obstruction?

Each route below is checked against the all-lag requirement.

* **Bounded `f` (3-deck, Lemma BIS).** At prime `L`, the colored 3-deck determines the word. But inverting it needs the counts on `D x D` where `D = {d : c_P(d) >= 1}`, costing `O(|D|^2)` statistics per read and a search of size `binom(|D|, f-1) 3^f`. For `f = O(1)` this is `O(L)` per read *given* `D`, but `D` is exactly the set of lags with `c_P(d) >= 1`, an all-lag quantity. Finding `D` without all-lag correlation is the same problem. [proved: [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) §3, Lemma BIS and its judgement note.]

* **Modulo `p` periodic route (spread note §8.3).** For `p | L`, defects are measured relative to `V^{L/p}`; the autocorrelation is restricted to lags in `p Z_L`, i.e. `L/p` lags. This is still an all-lag problem at step `p`, and the conditional-bias bound is not proved. [judgement, sketch; not proved.]

* **COP / few-run route (Theorem COP).** Stage 0 computes `D(S, s)` for all units `s`, i.e. an all-lag autocorrelation of the transition indicator. Same obstruction, same length cap. [proved: Theorem COP.]

* **Long-run single-read placement (spread note §8.4).** For words whose runs are all longer than `C log L`, transitions are findable per read in `O(L)` and `g*` follows by matching run lengths — but only *if* `g*` can be found cheaply. Finding `g*` is `argmin_s D(S, s)`, again an all-lag quantity. The saving applies only after `g*` is known. [judgement.]

* **Non-quadratic / non-placement-free methods.** The controlling plan's rigorous-impossibility fallback (fastest superlinear algorithm + precise obstruction) is available but uninvoked; no such algorithm is proposed here. [open.]

**Conclusion of §4.** No route considered removes the all-lag requirement. The length cap of Theorem SNC is not an artifact of the correlation routine (I) vs (FFT): it is the same cap under both, differing only in whether `L` or `log2 L` is bounded (Corollary SNC-I/F). [proved: [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) §5.]

## 5. What is proved, what is conjectured, what is open

**Proved here.**

* Lemma ALL-1: the affine reduction `X_d` to `N(d)`. [proved; verifier [A].]
* Lemma ALL-2: cost accounting of direct vs FFT vs budget. [proved; verifier [D].]
* Proposition ALL-3: the chi-quadratic route needs `Omega(L)` kernels, i.e. one all-lag correlation per read, given Proposition QS. [proved given QS.]
* Lemma ALL-4: batching reads with random signs does not reduce the work. [proved; cited from the spread note.]
* The combinatorial fact that a two-defect set `{0, d}` with `2d != 0 mod L` has a unique difference (`c_P(d) = 1`). [proved; verifier [E], small L.]
* The total-SNR identity `sum_{d0} SNR = 2/(L s0^2)` for the constant kernel. [proved; verifier [B].]

**Conjectured.**

* Conjecture ALL-C: no `O(L)` word-RAM algorithm for full binary autocorrelation at constant density. [conjectured; not proved.]

**Open.**

* Whether Conjecture ALL-C holds in any model (no lower bound available).
* Whether a non-quadratic placement-free proposer exists for `h = L` spread words for all `L` (the uniform obligation of milestone 2).
* Whether the sparse-plus-noise structure (defects `<= L/8`, noise `1/20`) admits a sub-convolution algorithm that is not captured by (S1)–(S3).
* The conditional-bias bound for the `p | L` periodic route (spread note §8.3, item (b)).
* Inversion of the 3-deck for non-UD words at prime `L` (spread note §8.3, item (e)).

**Not claimed.** No milestone completion, no general lower bound, no Lean verification, no extension to other noise rates or other `h`. The length cap of Theorem SNC remains the best uniform progress available through the chi-quadratic route.

## 6. Finite verifier

[verify_506_spread_nearperiodic2_alllag.py](verify_506_spread_nearperiodic2_alllag.py) (standard library; `python3 -I`; exact rationals in [A], [B], [E]; under a second) checks:

* **[A]** the affine reduction `X_d = L B^2 + 2(A-B)B Z + (A-B)^2 N(d)` exactly, for all binary sequences of length up to `8` (all `2^L` of them) and all lags `d`, against a direct computation of `sum_j chi_j chi_{j+d}`.
* **[B]** the total-SNR identity `sum_{d0} SNR_K(d0) = 2/(L s0^2)` for the constant kernel `K(d) = 1` at `L = 5..12`, exactly in rationals, with `s0 = 171/3136` (so `s0^2 = (171/3136)^2` and the total is `19668992/(29241 L) ≈ 672.65/L`).
* **[C]** the guard/read-constant arithmetic of Theorem SNC: `m1 = ceil(6 L (u + b + 4))`, `m2 = ceil(17 L (u + b + 5))` at `u = 3`, `L in {400, 1000, 4096, 65536}` (spot checks); the safe-ceiling ratios `209.74` (N) and `3928.24` (COP) as upper bounds on `(m1+6 m2)/(L(u+ln L))` and `(4 m0 + m1 + 20 m2)/(L(u+ln L))`; and `Lambda = 2^4105 <= floor(2^4140 / (2.1e10))`, `2^4101 <= floor(2^4140 / (3.93e11))`.
* **[D]** the cost ratios of Lemma ALL-2 at `L in {400, 1000, 262147}`: direct cost `L * (L//5 + 1)^2 > L`; FFT ratio `log2 L` over the linear budget; `L = 262147` gives `log2 L ≈ 18`.
* **[E]** the unique-difference fact for two-defect sets: for `L = 7` and `P = {0, d}` with `d = 1..3`, `c_P(d) = 1` and `c_P(2d) = 0` (mod `L`), i.e. `2d != 0`.

`python3 -I verify_506_spread_nearperiodic2_alllag.py --mutate` flips one assertion per block and exits `1`.

## Ledger

**Question.** For `h = L` spread near-periodic words, is there a placement-free proposer running in worst-case `O(nL)` for *every* `L`? Equivalently, can the all-lag autocorrelation of a read be computed in `O(L)` per read, and does that yield a raw-complete proposer (Theorem SNC's pipeline with the length cap removed)?

**Result.** No `O(L)`-per-read all-lag correlation is known, and none is found here. The all-lag object is exactly the binary autocorrelation of the marked vector `z` (Lemma ALL-1); the known routes cost `O(L^2)` (direct) or `O(L log L)` (FFT) per read, the latter `Theta(log L)` over the `O(nL)` budget (Lemma ALL-2). The chi-quadratic route needs one such correlation per read (Proposition ALL-3, Lemma ALL-4). Alternative proposers (bounded `f`, periodic, COP, long-run) do not remove the all-lag requirement (§4). The best available remains Theorem SNC's length-capped proposer. Conjecture ALL-C records the suspected lower bound; it is not proved.

**Epistemic class.** [proved]: Lemmas ALL-1, ALL-2, ALL-4, the combinatorial unique-difference fact, the total-SNR arithmetic. [proved given QS]: Proposition ALL-3. [conjectured]: ALL-C. [judgement]: (S2), (S3) and the long-run/COP readings. [open]: the lower bound, the uniform proposer, the periodic conditional-bias bound, non-UD inversion. No Lean, no audit of this note, no milestone completion, no general lower bound claimed.

**Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths; `h = L`; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`.

**Evidence.** The proofs of §§1–4; [verify_506_spread_nearperiodic2_alllag.py](verify_506_spread_nearperiodic2_alllag.py) (exact checks [A]–[E]); [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) (Theorems SNC, COP, Lemma RC, Proposition QS); [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) §5.

**Failed approaches.** Dropping the noise/cross autocorrelations per read and keeping only the sparse defect-defect part: still `O(f^2) = O(L^2)` for `f = Theta(L)`, and `f` can be `Theta(L)` (§3, (S1)). Batching reads with random signs: SNR equals one read's (Lemma ALL-4). Subsampling the FFT by `log L`: fails as `L -> infinity` (spread note §6). Interval/prefix-sum group testing over lags: variance grows by the interval length. Folding modulo `q`: variance grows by `L/q`.

**Recommended next packet.** (a) Either produce an `O(L)` binary-autocorrelation algorithm for density `Theta(1)` inputs, or a lower bound in the word-RAM model — this single step closes or precisely obstructs the uniform obligation. (b) Investigate whether the sparse-plus-noise structure (defects `<= L/8`, noise `1/20`) admits a sub-convolution method not captured by (S1)–(S3) (e.g. exploiting that defects are the *minority* signal in a known noise model). (c) If (a) fails, invoke the controlling plan's rigorous-impossibility fallback: fastest superlinear algorithm plus a precise obstruction statement, and keep Theorem SNC's length-capped rows as the uniform progress.

**Branch and commit.** `research/506-s51-spreadnearperiodic2-20261226`, based on `origin/optimal-noisy` at `78b63e2a`.
