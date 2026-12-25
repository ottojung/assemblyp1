# Spread near-periodic `h = L`: uniform `O(nL)` obstruction and a noise-floor partial step (#506, exactly `epsilon = 1/20`)

Status: research note; not audited; not Lean-checked. 2026-12-25, written against `origin/optimal-noisy` at `6b6c2dfa` (worktree, detached), using [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) (repaired, unaudited/unmerged in that worktree state; cited as `SNC`), [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (`U(a)`, `SPREAD`, unaudited/unmerged in this worktree), [composition3-promise-506.md](composition3-promise-506.md) (`X5(3)`), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) §5. No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved] means proved here or composed here from cited results at their stated scope; [numerical] means computed by a finite check; [judgement] means an open algorithmic interpretation, not a lower bound.

## Plain words

For a genome that is one read long and nearly constant (or nearly periodic) with a few spread defects, the `SNC` note gives a placement-free way to recover the genome from pair/triple defect counts. The statistics need only `Theta(L(u+ln L)) = Theta(N*)` reads and the reconstruction is `O(L)` once the counts are known. The only cost that is not `O(L)` per read is computing the all-lag cyclic correlation of the observed mark vector. The fast Fourier transform does this in `O(L log L)`, which gives `O(nL)` only up to a huge length cap (`LOGTRADE`). The direct method is quadratic. This note records that bottleneck precisely and adds one small partial step: noise makes the observed mark vector dense (about `L/20` marked positions, independently of how few true defects there are), so sparse-correlation shortcuts do not remove the `L^2` noise floor. It is an obstruction to this route, not a proof that no uniform `O(nL)` proposer exists.

## 0. Setup

As in `SNC` §0. `h = L >= 400`, `S in P_L`, `u >= 3`, `n` iid uniform-start oriented reads of length `L`, `epsilon = 1/20`, `b = ceil(log2 L)`. `X5(3)` gives `10^-8 L(u+ln L) <= N*(L,L,2^-u) <= 15000 L(u+ln L)`. For a read `Y`, background letter `a`, the `SNC` mark vector is `z_j = [Y_j != a]` and the B1 statistic is the cyclic autocorrelation `N_Y(d) = (z ⋆ z)(d) = sum_{j in Z_L} z_j z_{j+d}`. The B2 stage uses six cross-correlations of `z, w_j=z_j z_{j+d0}, y^b_j=[Y_j=b]` (`SNC` §4). A cyclic cross-correlation primitive `AC` returns `(x ⋆ y)(d)` for all `d in Z_L` in at most `kappa L lambda(L)` word operations.

The target class in this note is the spread near-periodic `h=L` family: `H_N(L)` (near-constant, unique difference) and `H_COP(L)` (a unit near shift becomes few-run; `SNC` Definitions N/T/COP), together with the `p|L` near-periodic extension sketched in `SNC` §8.3. The last case is named only as an obstruction target below; no completeness theorem is proved for it here.

## 1. Reduction to one primitive

**Proposition R (SNC reduction).** [proved, by citation] Assume an exact cyclic cross-correlation primitive `AC` with cost `<= kappa L lambda(L)` per length-`L` 0/1 (or bounded-integer) vector pair.

* (N) `SNC-N` uses one `AC` call per B1 read and six per B2 read, plus `O(L)` word operations per read and `O(L)` post-processing. It is worst-case `O(nL)` on every input when the `LOGTRADE` guard `n >= lambda(L)(m1+6m2)` holds, and raw-complete on `H_N(L) ∩ {lambda(L) <= Lambda}` with `c_N(Lambda)=2.1 x 10^10 Lambda` (`SNC` Theorem SNC).
* (COP) `SNC-COP` uses four `AC` calls per B0 read, one per B1 read and at most twenty per B2 read, plus `O(L log L)` for the unit test/inverse, and is worst-case `O(nL)` under the corresponding guard, raw-complete on `H_COP(L) ∩ {lambda(L) <= Lambda}` with `c_COP(Lambda)=3.93 x 10^11 Lambda` (`SNC` Theorem COP).
* (uniform conditional) If `lambda(L)=O(1)`, both are uniform `O(nL)` for every `L >= 400` (take `Lambda` a constant). If `lambda(L)=L` (direct), the cap is `L <= Lambda`; if `lambda(L)=b=ceil(log2 L)` (FFT, standard exact-convolution assumption), the cap is `log2 L <= Lambda` (`SNC` Corollary SNC-I/F).

*Proof.* This is `SNC` Theorems SNC/COP and Proposition LOGTRADE, read as a reduction: every non-`AC` step is `O(L)` per read (`SNC` §4, §5), and the only per-read superlinear term is `kappa L lambda(L)` times a constant number of `AC` calls. ∎

**Corollary R-LOG.** [proved] For the FFT instance `lambda(L)=b`, the `SNC-N` guard is implied by `n >= c_N(Lambda) N*(L,L,2^-u)` whenever `c_N(Lambda) >= 2.1 x 10^10 b`, i.e. whenever `b <= Lambda`. Equivalently, at fixed family constant `c_q = 2.1 x 10^10 Lambda` (the smallest admissible scale above), the route is uniform in `L` only up to `L <= 2^Lambda`; at `c_q=2^4140` this is `L <= 2^4105` (`SNC` Corollary SNC-I/F).

*Proof.* `SNC` verifier [D] gives $m1+6m2 <= 209.74 L(u+ln L)$ and $X5(3)$ gives $N* >= 10^{-8}L(u+ln L)$. Thus `b(m1+6m2) <= n` is implied by `2.0974 x 10^{10} b N* <= n`. ∎

## 2. Noise-floor obstruction to sparsity

Let $Z(Y)=sum_{j in Z_L} z_j$ be the number of marked positions in one read. For $S in H_N(L)$ with $f=|P|$ defects over background $a$, $p_j := Pr(z_j=1) = 1/20 + (14/15)[S_{R+j}!=a]$ given $R$ (that is, $1/20$ on background and $59/60$ on a defect), and unconditionally $E[Z] = L q_f$ where

$$q_f = 1/20 + 14 f/(15L), \qquad 1/20 <= q_f <= 1/6 \quad (f <= L/8).$$

**Lemma NF (noise floor).** [proved] For every $S in H_N(L)$, every $L>=400$, and every rotation $R$:

* (a) $E[Z|R]=L q_f >= L/20$ and $Var(Z|R)= (L-f)\cdot 19/400 + f\cdot 59/3600 \le 19L/400$.
* (b) $Pr(Z <= L/40 | R) <= exp(-L/320)$.
* (c) For the sparse pair-enumeration autocorrelation (enumerate all marked pairs and increment their lag), the per-read work is `W_sparse(Y)=Z(Y)(Z(Y)-1)/2` and `E[W_sparse | R] >= E[Z | R] * (E[Z | R] - 1) / 2 >= (L/20) * (L/20 - 1) / 2`.

*Proof.* (a) Sum of independent Bernoulli variables with means $p_j in {1/20,59/60}$ and average $q_f$. (b) Chernoff lower tail: $Pr(Z <= (1-delta)E[Z]) <= exp(-delta^2 E[Z]/2)$ with $delta=1/2$, $E[Z]>=L/20$. (c) $W_sparse=binom(Z,2)$ is convex; Jensen gives $E[binom(Z,2)] >= binom(E Z,2)$, and $E Z>=L/20$. The formula for pair enumeration is exact because every pair of marked positions contributes one lag. ∎

**Corollary NF2 (sparsity does not help under the noise model).** [proved] For every $S in H_N(L)$, every fixed defect count $0 <= f <= L/8$, and every read, the observed mark density is at least $1/20$ in expectation; therefore no autocorrelation algorithm whose cost is proportional to the square of the number of marked positions is $o(L^2)$ in expectation on any $H_N$ input. In particular the direct sparse method is $\Theta(L^2)$ in expectation (constant-factor better than dense $L^2$ only by at most $(20)^2$), not $O(L)$.

*Proof.* Immediate from Lemma NF(c): the lower bound is independent of $f$. Dense direct correlation is $O(L^2)$ and also computes the same profile; sparse enumeration is worse unless $Z$ is much smaller than $L$, which Lemma NF(b) excludes except with exponentially small probability. ∎

## 3. The uniform obstruction (precise statement)

**Proposition O (uniform obstruction for the SNC route).** [judgement: obstruction to this route; not a lower bound for all proposers] Consider the placement-free anchored-triple route of `SNC` for spread near-periodic $h=L$ words: B0/B1 compute all-lag cyclic autocorrelations/cross-correlations of the observed mark/letter-indicator vectors; B2 computes anchored cross-correlations and reconstructs by Lemma RC (`SNC` Lemma RC, [proved]).

1. **Statistical/read side: closed.** The read budget is $Theta(L(u+ln L))=Theta(N*)$ and the reconstruction is $O(L)$ once exact lag profiles are known (`SNC` Lemmas B, RC, U, VB). [proved, by citation]
2. **Work side: open uniformly.** The only superlinear per-read term identified by `SNC` is the all-lag exact cyclic correlation primitive. Standard exact implementations give $lambda(L)=L$ (direct, $O(L^2)$) or $lambda(L)=ceil(log2 L)$ (FFT, $O(L log L)$, assumption as in `SNC` §0). Under $X5(3)$ and `LOGTRADE`, both give worst-case $O(nL)$ only below the corresponding length cap; neither gives a proved uniform $O(nL)$ bound for every $L$. [proved for the cap; judgement for "only identified"]
3. **Noise floor: sparsity unavailable.** By Lemma NF, the observed mark vectors are dense ($E[Z]>=L/20$) on every $H_N$ input, including the sparsest-defect cases ($f=2$), so sparse pair enumeration does not change the quadratic order. [proved]
4. **$p|L$ periodic extension: an additional obstruction.** For near-periodic words with period $p|L$, `SNC` §8.3 sketches mod-$p$ alignment plus the same anchored-triple statistics, but the conditional bias of alignment on the same read is not bounded there; even after that bias is controlled, the same all-lag correlation obstruction remains. [judgement, by citation to `SNC` §8.3]

Consequently, closing the uniform $O(nL)$ question for this route requires either an $O(L)$ exact cyclic correlation primitive in the relevant word-RAM model, or a different placement-free statistic/reconstruction that avoids full all-lag profiles while keeping $O(L(u+ln L))$ reads. No such uniform route is proved here.

## 4. What this does not claim

* No impossibility theorem: an $O(L)$ cyclic autocorrelation algorithm, or a different proposer, may exist. [judgement]
* No claim about other routes (e.g. different statistics, non-correlation placement-free tests, or the $p|L$ alignment route). 
* No change to `SNC` Theorems SNC/COP, to the map, or to milestone 2 status.
* No claim for $h!=L$, for noisy rates other than $1/20$, or for the non-UD / no-unique-difference near-constant subclass except through `SNC` Lemma BIS (uniqueness only).

## 5. Verifier

`python3 -I scripts/verify_506_spread_obstruction.py` checks the finite/arithmetic claims below and prints `OK`. `python3 -I scripts/verify_506_spread_obstruction.py --mutate` makes one checked claim false (flips the noise-floor bound to $L/10$) and exits nonzero.

Checked claims:
* `NF-a/b/c` exact/inequality checks for $q_f$ and the Chernoff/Jensen steps on representative $(L,f)$ pairs, including $f=2$ and $f=floor(L/8)$.
* `NF-enum` exhaustive small-$L$ check: sparse pair enumeration count equals $Z(Z-1)/2$ and equals the sum of cyclic autocorrelation values minus $Z$.
* `LOGTRADE-cap` arithmetic: the $m1+6m2$ ceiling and $X5(3)$ implication used in Corollary R-LOG.
* `SNC-reduction` consistency: B1/B2/ B0 call counts match `SNC` §4 (1,6,4,1,20).
