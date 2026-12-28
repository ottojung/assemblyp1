# Sparse-pair all-lag correlation and sampled-lag tradeoff for spread near-periodic reads (#506, milestone 2)

Status: research note; unaudited; not Lean-checked. Session 51, 2026-12-27, written against `origin/optimal-noisy` at `43f383a0`. It builds on [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md) (Lemmas ALL-1/ALL-2, Proposition ALL-3, Conjecture ALL-C), [spreadnearperiodic3-tradeoff-506.md](spreadnearperiodic3-tradeoff-506.md) (kernel-budget/folding tradeoff) and [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) (Theorem SNC, Proposition QS). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths; `h = L >= 2`; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`). This note does **not** prove Conjecture ALL-C, does **not** give a word-RAM lower bound, and does **not** close milestone 2. Every claim carries one of [proved], [numerical], [judgement] or [open].

## Question

Can the sparsity of the per-read marked vector `z_j = [Y_j != a]` (density about `1/5` at `epsilon = 1/20`) be used to compute the full all-lag autocorrelation `N(d) = sum_j z_j z_{j+d}` in `O(L)` per read, or to obtain a cheaper placement-free proposer component? This is the next concrete step suggested by [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md) §3 (S1)–(S3) and recommended packet (b).

## 0. Conventions

As in the all-lag note: `z_j in {0,1}`, `Z = sum_j z_j`, `N(d) = sum_{j in Z_L} z_j z_{j+d}`, `A = 57/56`, `B = -3/56`, `chi_j = B + (A-B) z_j`, `s0 = E_{null}[chi_j^2] = 171/3136`. A read is produced by the `epsilon = 1/20` symmetric substitution channel on a circular genome `S` of length `L` with defect set `P = {x : S_x != a}`, `f = |P|`. On a background position (`S_x = a`), `P(z=1) = p_bg = 1/20`; on a defect position, `P(z=1) = p_def = 19/20`. Positions are independent given the genome.

## 1. Sparse-pair all-lag correlation is correct

**Lemma SP-1 (sparse-pair routine, correctness and cost).** [proved; verifier [A], [D]]

Let `pos(1) < ... < pos(Z)` be the marked positions of `z`. The routine

```
N(d) := 0 for d in Z_L
for i in 1..Z: for j in 1..Z: N((pos(j)-pos(i)) mod L) += 1
```

returns the exact all-lag autocorrelation `N(d) = sum_{j in Z_L} z_j z_{j+d}`. It performs `O(L)` work to zero/initialize and collect positions and exactly `Z^2` pair increments (of which `Z` are diagonal, giving `N(0)=Z`, and `Z(Z-1)` are off-diagonal). In particular `sum_d N(d) = Z^2` and `sum_{d!=0} N(d) = Z(Z-1)`.

*Proof.* Every pair `(j,k)` with `z_j=z_k=1` is enumerated exactly once and contributes `1` to `d = k-j mod L`; pairs with a zero endpoint contribute nothing to `N`. This is exactly the definition of `N(d)`. The count identities are the same enumeration summed over `d`. ∎

## 2. The noise forces `Z^2 = Theta(L^2)` in expectation

**Lemma SP-2 (exact marked-count moments).** [proved; verifier [B]]

For any defect set of size `f` (`0 <= f <= L`),

```
E[Z]      = (L-f) p_bg + f p_def = L/20 + 9f/10,
E[Z(Z-1)] = (E[Z])^2 + L * 19/400 - E[Z].
```

*Proof.* `Z = sum_j z_j` with independent Bernoulli variables, `E[z_j]=p_bg` or `p_def`. `Var(z_j)=p_bg(1-p_bg)=p_def(1-p_def)=19/400` (both equal because `p_def = 1-p_bg`). Hence `Var(Z)=L*19/400` and `E[Z(Z-1)] = E[Z^2]-E[Z] = Var(Z) + (E[Z])^2 - E[Z]`. The formula for `E[Z]` is direct. ∎

**Corollary SP-3 (sparse-pair is noise-forced quadratic).** [proved; verifier [C]]

For every `L >= 2` and every `f >= 0`,

```
E[Z(Z-1)] >= L^2/400 - L/400,
```

with equality at `f = 0`. In particular, for `L >= 400`, `E[Z(Z-1)] >= 399 L / 400` and the expected off-diagonal pair count is `Theta(L^2)` (independently of `f`).

Consequently the sparse-pair routine of Lemma SP-1 has expected cost `Theta(L + L^2) = Theta(L^2)` per read under the `epsilon = 1/20` channel, for every defect count `f in [0, L/8]`. It is `O(L)` per read only on realizations with `Z = O(sqrt(L))`, an event whose probability is exponentially small in `L` because `E[Z] >= L/20`. [judgement: the exponential-smallness claim is a standard Chernoff bound for a sum of independent Bernoulli variables; not re-proved here.]

*Proof.* Let `x = E[Z] = L/20 + 9f/10` and `x0 = L/20` (the value at `f = 0`). Then `E[Z(Z-1)] = x^2 - x + 19L/400`. At `f = 0`, `x = x0` and `E[Z(Z-1)] = x0^2 - x0 + 19L/400 = L^2/400 - L/20 + 19L/400 = L^2/400 - L/400`, giving equality. For `f >= 1`,

```
E[Z(Z-1)] - (L^2/400 - L/400)
  = (x^2 - x + 19L/400) - (x0^2 - x0 + 19L/400)
  = (x - x0)(x + x0 - 1)
  = (9f/10)(L/10 + 9f/10 - 1).
```

Since `f >= 1` and `L >= 2`, `L/10 + 9f/10 - 1 >= (2 + 9)/10 - 1 = 1/10 > 0`, so the difference is strictly positive. Thus `E[Z(Z-1)] >= L^2/400 - L/400` for all `f >= 0`, with equality at `f = 0`. ∎

**What this rules out (and what it does not).** [judgement] Lemma SP-3 rules out the "enumerate marked pairs" route as an `O(L)`-per-read all-lag correlation method for the `epsilon = 1/20` read model: the channel noise alone creates `Theta(L^2)` marked pairs in expectation, even on a defect-free word. This sharpens (S1) of [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md): sparsity of the *defects* (`f <= L/8`) does not make the observed marked vector sparse. It does **not** rule out an algorithm that exploits the noise structure in a way other than pair enumeration (e.g. by separating signal from noise without materializing all noise-noise pairs); that remains [open] (Conjecture ALL-C).

## 3. Sampled-lag placement-free component: read-cost / per-read-work tradeoff

This is a placement-free proposer component (chi-quadratic, no placement), included to make the QS budget concrete for random lag sampling.

**Lemma SL-1 (sampled-lag SNR tradeoff).** [proved; verifier [E]]

Let `L` be odd and let `m_u = (L-1)/2` be the number of undirected cyclic lag classes. For a symmetric single-lag chi-quadratic statistic at an undirected lag `r` (`K(r)=K(-r)=1`, else `0`), the null/shift SNR for the true defect distance `r` is `1/(L s0^2)` (QS). If a proposer samples `q` independent uniform undirected lags per read **with replacement** (equivalently, evaluates `q` independent single-lag statistics at iid uniform lags) and evaluates the corresponding `O(L)`-cost single-lag statistic, then the expected SNR per read for the true lag is

```
(q / m_u) * 1/(L s0^2) = 2q / (L (L-1) s0^2),
```

and the number of reads needed to reach per-lag SNR `>= ln L` is `m_reads = L (L-1) s0^2 ln(L) / (2q)`. The total work proxy `m_reads * q * L` is therefore `Theta(L^3 ln L)`, invariant in `q` and matching the direct all-lag route's `Theta(L^3 ln L)` accounting (Lemma ALL-2). (For even `L`, the same formula holds over the `L/2-1` non-half undirected lags; the self-inverse half lag is a separate one-lag class.)

*Proof.* The `q` lags are iid uniform draws **with replacement** from the `m_u` undirected classes, so the expected number of hits of the true lag is `q/m_u` by linearity of expectation. Conditioned on a hit the single-read SNR is `1/(L s0^2)` by QS; conditioned on a miss it is `0`. Linearity gives the expectation. The read count and total-work product are algebra. ∎

**Interpretation.** [judgement] Random lag sampling does not beat the direct all-lag route in total work: it trades reads for per-read work along the same `Theta(L^3 ln L)` curve. The FFT all-lag route is cheaper (`Theta(L^2 ln L log L)`) because it computes all lags jointly. A true `O(nL)=Theta(L^2 ln L)` proposer would need either an `O(L)` all-lag routine or a non-quadratic/structural method that escapes this tradeoff; neither is provided here.

## 4. Finite verifier

[verify_506_spreadnearperiodic4_sparsepair.py](verify_506_spreadnearperiodic4_sparsepair.py) (standard library only; `python3 -I`; exact `Fraction` arithmetic; no randomness; under a second) checks:

* **[A]** SP-1 correctness: sparse-pair routine equals the direct `N(d)` definition for all binary vectors of lengths `2..9` and several larger structured cases; `sum_d N(d)=Z^2`.
* **[B]** SP-2 exact moments: algebraic identities `p_bg(1-p_bg)=p_def(1-p_def)=19/400` and exhaustive channel-probability enumeration for `L=2..10`, `f<=4` (all `2^L` read realizations weighted by exact channel probabilities) matching `E[Z]` and `E[Z(Z-1)]`.
* **[C]** SP-3 lower bound `E[Z(Z-1)] >= L^2/400 - L/400` for `L<=499`, `f<=L`, equality at `f=0`, and the minimum-at-`f=0` check at `L in {400,1000,4096,262147}`.
* **[D]** pair-count accounting `N(0)=Z`, `sum_{d!=0}N(d)=Z(Z-1)` on the exhaustive small cases.
* **[E]** SL-1 identity: symmetric single-lag SNR `1/(L*s0^2)`, directed sum `2/(L*s0^2)`, sampled-lag expected per-read SNR formula for odd/even `L`, and the total-work invariant sanity check at `L=400,401`.

`python3 -I verify_506_spreadnearperiodic4_sparsepair.py --mutate` flips one assertion per block and exits `1`.

## Ledger

**Question.** Can sparse pair enumeration or random lag sampling give an `O(L)`-per-read all-lag correlation / placement-free proposer component for `h=L` spread near-periodic reads at `epsilon=1/20`?

**Result.** Sparse-pair enumeration is correct and costs exactly `Z^2` ordered-pair increments (Lemma SP-1). Under the `1/20` channel, `E[Z(Z-1)] >= L^2/400 - L/400` for every defect count `f>=0` (Lemma SP-2, Corollary SP-3), so the sparse-pair route is `Theta(L^2)` in expectation per read, not `O(L)`. Random sampling of `q` undirected lags per read gives a placement-free chi-quadratic component with expected true-lag SNR `2q/(L(L-1)s0^2)` per read and invariant total work `Theta(L^3 ln L)` (Lemma SL-1), no better than direct all-lag in total work and worse than FFT.

**Epistemic class.** [proved] Lemmas SP-1, SP-2, SP-3, SL-1 and the finite checks. [judgement] Chernoff smallness of the `Z=O(sqrt(L))` event; interpretation of the tradeoffs. [open] Conjecture ALL-C and any non-quadratic/structural `O(L)` all-lag method.

**Assumptions.** #506 scope lock; exactly `epsilon=1/20`; primitive circular singleton own-length `L`-spectrum fibre truths; `h=L`; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`.

**Evidence.** This note; [verify_506_spreadnearperiodic4_sparsepair.py](verify_506_spreadnearperiodic4_sparsepair.py); [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md); [spreadnearperiodic3-tradeoff-506.md](spreadnearperiodic3-tradeoff-506.md); [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md).

**Failed approaches.** Sparse marked-pair enumeration for the observed `z` (noise forces `E[Z(Z-1)] = Theta(L^2)`, independent of defect sparsity). Random lag sampling (read-cost/per-read-work product invariant at `Theta(L^3 ln L)`, no gain over direct; FFT remains `Theta(L^2 ln L log L)` but needs all-lag FFT).

**Recommended next packet.** (a) A structural method that computes the defect-defect contribution without materializing noise-noise pairs (or a lower bound showing it cannot separate them at `O(L)` per read) — this is the concrete form of (S1)–(S3) / ALL-C. (b) A non-quadratic placement-free proposer component that uses the sparse-plus-noise structure (e.g. a statistic nonlinear in `z`) with an explicit SNR/cost calculation. (c) If (a),(b) fail, record the precise obstruction for the rigorous-impossibility fallback path named in the scope lock.

**Branch and commit.** `research/506-s51-m2spreadperiodic4-20261226`, based on `origin/optimal-noisy` at `43f383a0`.
