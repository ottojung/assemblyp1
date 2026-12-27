# Quantitative kernel budget and the folding tradeoff for `h = L` spread near-periodic words (#506, milestone 2, exactly `epsilon = 1/20`)

Status: research note; unaudited; not Lean-checked; not a milestone completion. Session 51, 2026-12-27, written against `origin/optimal-noisy` at `0ce10c34`. It follows up [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md) (Proposition ALL-3, Conjecture ALL-C, recommended next packet (d) and (a)) and uses [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) (Theorems SNC, COP, Proposition QS and its scope note, failed folds/blocks), [spread-gain-506.md](spread-gain-506.md), [spread-obstruction-506.md](spread-obstruction-506.md) and the controlling plan [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited and no leaf label is changed.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths; `h = L >= 400`; spread near-periodic words; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`). This note does **not** prove Conjecture ALL-C, does **not** give a word-RAM lower bound, and does **not** close milestone 2. Its new lower-bound statement is for a fixed collection of chi-quadratic kernels under an explicitly labelled Gaussian surrogate; its new folding statements are for cyclic quotient folds and are exact combinatorics plus a read-multiplier accounting.

Every claim carries one of [proved], [proved in the Gaussian surrogate], [numerical], [judgement] or [open].

## Plain-words summary

1. **How many quadratic kernels per read?** Proposition ALL-3 of the all-lag note said the chi-quadratic route needs `q = Omega(L)` kernels per read. §1 makes the budget quantitative and exact in the linear-algebraic part. For a symmetric translation-invariant kernel `w` put `Q_w(Y) = (1/2) sum_j sum_{d != 0} w(d) chi_j chi_{j+d}`. Under the exact channel, `E Q_w = w(d)` on a two-defect word at distance `d` and `Var Q_w = s0^2 sum_d N_d w(d)^2` on `a^L` with `s0 = 171/3136`. For `q` kernels the average (over the `m = floor((L-1)/2)` candidate defect distances) Gaussian-surrogate Mahalanobis signal per read is at most `2q/(s0^2 L m)`. Fano's inequality for uniform distance and `n` reads gives the explicit budget inequality

   ```
   n q / (m s0^2 L) >= (1 - P_e) ln m - H_2(P_e).
   ```

   Thus, on the `O(L (u + ln L))` read budget with `P_e <= 1/L`, any fixed kernel collection needs `q >= (s0^2/(2C)) L` up to a `1 - o(1)` factor when `n <= C L ln L`. Since `s0^2 = (171/3136)^2 ≈ 0.002974`, this linear lower bound is asymptotic but has a small explicit constant (`≈ 0.00149/C`); it is not a claim that `q` must be a large fraction of `L`. It is not a lower bound outside the chi-quadratic kernel class, and the Fano step is proved only for the Gaussian surrogate with the exact covariance.

2. **Folding modulo `q` trades resolution for aliases and reads.** For `q | L`, `K = L/q`, and folded counts `u_r = sum_{j == r mod q} z_j`, the folded autocorrelation equals `sum_{a=0}^{K-1} N(r + a q)` (Lemma FOLD-1: exact). Hence the defect pair at distance `d` and the pair at `d + q` give read-fold distributions that are identical for all reads, so no method using only `q`-folded reads can distinguish them (Lemma FOLD-2: exact). A quotient-symmetric kernel has null variance inflated by a factor between `K/2` and `K` relative to a single-lag kernel of the same weight, so restoring its per-lag signal-to-noise costs `Theta(K)` times as many reads (Lemma FOLD-3). At prime `L`, the only cyclic quotient sizes are `1` and `L`: there is no nontrivial cyclic folding (Lemma FOLD-4). This explains the failure of folding listed in [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) §9.

3. **What remains open.** Conjecture ALL-C and a uniform `O(nL)` placement-free proposer for every `L` remain open. Non-quadratic/invariant statistics, adaptive kernels, and genuine lower bounds outside the Gaussian kernel surrogate are not addressed.

## 0. Conventions and imported facts

As in [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) §0 and [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md) §0: `L >= 400` (some finite checks use smaller `L`); background letter `a`; `z_j = [Y_j != a]`; `chi_j = (60 z_j - 3)/56`, so `chi_j = A = 57/56` when `z_j = 1` and `B = -3/56` when `z_j = 0`; on `a^L`, `E chi_j = 0` and `E chi_j^2 = s0 = 171/3136`; at a true defect (true letter `!= a`), `E chi_j = 1` and `E chi_j^2 = t0 := (59 A^2 + B^2)/60` (computed exactly in verifier [A]). Different positions are independent given the genome.

Let `D_all = {1, ..., floor(L/2)}`, with `N_d = L` for `d < L/2` and `N_{L/2} = L/2` when `L` is even. These are the unordered cyclic lag classes and the number of unordered position pairs in each class. Let `D_hyp = {1, ..., m}`, `m = floor((L-1)/2) <= D_all`, exclude the half lag.

For a symmetric real weight `w` on `D_all` (extended by `w(-d) = w(d)` and `w(0) = 0`), define

```
Q_w(Y) = (1/2) sum_{j in Z_L} sum_{d in Z_L, d != 0} w(d) chi_j chi_{j+d}
       = sum_{unordered pairs {j,j'}} w(j' - j) chi_j chi_{j'}.
```

**Lemma KB-1 (exact mean and null covariance).** [proved; verifier [A]]

1. On the null word `a^L`, `E Q_w = 0` and, for two kernels `w, v`,
   `Cov(Q_w, Q_v) = s0^2 sum_{d in D_all} N_d w(d) v(d)`.
2. On a genome with two defects at `{0, d}`, `d in D_all`, `E Q_w = w(d)`. (The two defects may carry the same letter `b != a`; the value of `E chi_j = 1` at a defect does not depend on `b`.)
3. In particular `Var(Q_w) = s0^2 sum_{d in D_all} N_d w(d)^2`.

*Proof.* (1) Independence and `E chi = 0` kill cross terms; each unordered pair with difference class `d` contributes `w(d)^2 s0^2`, and there are `N_d` such pairs. (2) Only the ordered pair `(0,d)` and `(d,0)` survives, giving `(1/2)w(d) + (1/2)w(-d) = w(d)`. (3) Set `v = w`. ∎

**Hypotheses `H_d`.** For `d in D_hyp`, `H_d` is the rotation class of a word with two defects at `{0,d}` (say letter `C != a` on `a^L`). For a given read, `Q_w` is rotation-invariant, so its law depends only on the rotation class.

## 1. Quantitative kernel budget under the Gaussian surrogate

Let `w_1, ..., w_q` be `q` fixed symmetric kernels on `D_all`. Put `A_{k,d} = w_k(d)` (`q x |D_all|`), `N = diag(N_d)`, vector `Q = (Q_{w_1}, ..., Q_{w_q})`. Write `mu_d = A e_d in R^q` for the mean vector under `H_d`. Then by Lemma KB-1,

```
C := Cov_null(Q) = s0^2 A N A^T,       E_{H_d} Q = mu_d.
```

**Lemma KB-2 (Mahalanobis trace bound).** [proved; exact rational check verifier [B]] For every collection `w_1,...,w_q`,

```
sum_{d in D_hyp} mu_d^T C^+ mu_d  <=  2 q / (s0^2 L),
```

where `C^+` is the Moore–Penrose inverse. If `L` is odd, the sharper equality `sum_{d in D_all} mu_d^T C^+ mu_d = q/(s0^2 L)` holds (for full row rank, or with `rank A` in place of `q`).

*Proof.* Let `B = A N^{1/2}` so `C = s0^2 B B^T`, `mu_d = A e_d`. Since `col(A) subset col(B)`, `C^+ = (1/s0^2) (B B^T)^+` on `col(B)` and

```
sum_d mu_d^T C^+ mu_d = (1/s0^2) sum_d (1/N_d) b_d^T (B B^T)^+ b_d,
```

where `b_d = B e_d`. The matrix `P = B^T (B B^T)^+ B` is the orthogonal projection onto `row(B)`, so its diagonal entries satisfy `0 <= P_{dd} <= 1` and `trace P = rank(B) <= q`. Since `N_d >= L/2` for all `d`, the sum is at most `(2/(s0^2 L)) trace P <= 2q/(s0^2 L)`. When `L` is odd, `N_d = L` for all `d` and `D_hyp = D_all`, giving `(1/(s0^2 L)) trace P = rank(A)/(s0^2 L)`. ∎

**Lemma KB-3 (Gaussian-surrogate Fano budget).** [proved in the Gaussian surrogate; numerical Fano constants in verifier [B]] Assume the per-read vector `Q` is replaced by the Gaussian surrogate `N(mu_d, C)` under `H_d`, and the algorithm uses `n` iid reads through the `q` kernels and any decision rule. Let `P_e` be its error probability for uniform `d in D_hyp`, with `P_e < 1/2`. Then

```
n q / (m s0^2 L)  >=  (1 - P_e) ln m - H_2(P_e),
```

where `H_2(p) = -p ln p - (1-p) ln(1-p)`. (For odd `L`, the right-hand side can be replaced by half of it via the sharper constant in Lemma KB-2.)

*Proof.* Let `D` be uniform on `D_hyp` and `X` the `n`-read output. Fano's inequality gives `I(D; X) >= (1-P_e) ln m - H_2(P_e)` (standard form; for `P_e <= 1/L` the second form `ln m - H_2(P_e) - P_e ln(m-1)` is equivalent up to constants). On the other hand, by data processing and the Gaussian likelihood,

```
I(D; X) <= (1/m) sum_{d in D_hyp} KL(P_d^{(n)} || P_0^{(n)})
        = (n/(2m)) sum_{d in D_hyp} mu_d^T C^+ mu_d
        <= (n/(2m)) * 2q/(s0^2 L) = n q/(m s0^2 L),
```

(Here `C^+` is the Moore–Penrose inverse; `mu_d in col(C)`, so the Gaussian KL identity applies on that subspace. This does not change the checked full-row-rank cases.)

using Lemma KB-2. ∎

**Corollary KB-4 (read-budget tradeoff).** [proved from Lemma KB-3; arithmetic verifier [B]] Fix a read budget `n <= C L (u + ln L)` with `C > 0` and `u >= 3` fixed, and target error `P_e <= 1/L`. Then for large `L`, `m = floor((L-1)/2) = (L/2)(1 + o(1))`, `(1-P_e) ln m - H_2(P_e) = (1+o(1)) ln L`, so Lemma KB-3 forces

```
q  >=  (s0^2 / (2 C)) (1 - o(1)) L.
```

In particular, for every fixed `C`, `q = Omega(L)` (with constant proportional to `s0^2/C`). For example, with `n = L ln L` (`C = 1`) the asymptotic constant is `s0^2/2 ≈ 0.001487`. With `n = 15000 L ln L` it is `≈ 9.9 x 10^{-8} L`; the statement is a linear-growth obstruction, not a numerically strong bound. Equivalently, solving for `n` at `q = 1` gives `n = Omega(L^2 ln L)` for the constant kernel, matching the cost accounting in Lemma ALL-2 of [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md).

**Scope and limits.** [judgement] Lemma KB-3 is not a lower bound for the original discrete channel: the exact covariance and mean are from that channel, but the KL term uses the Gaussian surrogate. It applies to a fixed chi-quadratic kernel collection; adaptive kernels, kernels changing with the read history, non-quadratic features (e.g. the three-point counts of Lemma RC) and the fixed-letter quadratic forms with larger null variance are outside its scope. It therefore does not prove Conjecture ALL-C or a word-RAM lower bound.

## 2. Folding modulo `q`: exact aliasing and read multiplier

For `q >= 1` dividing `L`, put `K = L/q`. For a marked binary vector `z in {0,1}^L`, define its folded count vector `u^{(q)} in Z_{\ge 0}^q` by

```
u_r = sum_{j in Z_L, j == r mod q} z_j,     r in Z_q.
```

**Lemma FOLD-1 (exact quotient identity).** [proved; exhaustive check verifier [C]] For every `z in {0,1}^L` and every `r in Z_q`,

```
sum_{s in Z_q} u_s u_{s+r} = sum_{a=0}^{K-1} N(r + a q),
```

where `N(d) = sum_{j in Z_L} z_j z_{j+d}`. Thus a `q`-folded autocorrelation computes exactly the sums of `N` over cosets of the subgroup `q Z_L`; individual lags within a coset are lost.

*Proof.* `sum_s u_s u_{s+r} = sum_{j,k : k-j == r mod q} z_j z_k = sum_{j} sum_{a=0}^{K-1} z_j z_{j+r+aq}` since `q | L`. ∎

**Lemma FOLD-2 (deterministic alias collision).** [proved; witness verifier [C]] Let `q | L`, `q < L`. If `d, d+q in D_hyp` (or more generally `d' == d mod q`), then `H_d` and `H_{d'}` induce exactly the same distribution of the folded marked vector `u^{(q)}` for every read. Consequently no statistic that only uses `q`-folded reads can distinguish the two hypotheses, for any number of reads. The same holds if one folds the full observed letters provided the defect letter is the same.

*Proof.* Under a uniform rotation of the genome, the defect set `{0,d}` projects modulo `q` to the multiset `{0, d mod q}`; `{0,d'}` projects to the same multiset. Noise is iid across positions and invariant under rotation, so the distribution of residue-class letter counts is identical. ∎

**Lemma FOLD-3 (variance inflation from quotient symmetry).** [proved; exact rational check verifier [C]] Let `q | L`, `K = L/q`, and let `w` be a symmetric kernel on `D_all` obtained by pulling back a function on `Z_q`: `w(d) = tilde w(d mod q)` with `tilde w(-r) = tilde w(r)`. For any class `r` with class weight `W_r = sum_{d in class} N_d` (sum over `d in D_all` in the quotient class of `r`), the null variance of `Q_w` restricted to that class is `W_r s0^2 c^2`, while a single-lag kernel of weight `c` at `d0` has variance `N_{d0} s0^2 c^2`. Hence a fixed mean shift at a chosen lag `d0` in that class costs a variance factor `W_r / N_{d0} in [(K-1)/2, K]`. (The lower endpoint is attained at the zero class when it has no half-lag endpoint; generic nonzero classes give ratio `K`.) Restoring the same per-lag SNR therefore costs `Theta(K)` times as many reads, while reducing the FFT length from `L` to `q = L/K`.

*Proof.* Direct from Lemma KB-1 and `sum_{d in class} N_d / N_{d0}`. Each full lag class contributes `K` unordered lags with `N_d = L` (or `K-1` for the zero class, with the half-lag endpoint `L/2` contributing `N_{L/2}=L/2` when present), so `W_r` is between `(K-1)L/2` and `K L` and `N_{d0}` is `L` or `L/2`; in every checked/covered case this gives `W_r/N_{d0} in [(K-1)/2, K]`. ∎

**Lemma FOLD-4 (prime `L` has no nontrivial cyclic folding).** [proved; verifier [C]] If `L` is prime, the only divisors `q` of `L` are `q = 1` and `q = L`. A group homomorphism `Z_L -> Z_q` can be onto only when `q | L`, so there is no nontrivial quotient fold. At `q = 1` all lags are summed (`sum_d N(d) = Z^2`, no distance information); at `q = L` no work is saved. Thus for prime `L` folding cannot produce an `O(L)` per-read all-lag correlation at the `O(nL)` budget.

*Proof.* Subgroups of the cyclic group `Z_L` correspond to divisors of `L`; `q=1` gives one class and `q=L` gives the identity quotient. If `q` does not divide `L`, the relation `j ~ j + L` forces `u` to depend on the representative and is not a rotation-invariant quotient. ∎

**Corollary FOLD-5 (why folding does not remove the all-lag gap).** [proved for the exact statements above; judgement for the route] Folding to `q < L` either (i) keeps unresolved aliases (`H_d` vs `H_{d+q}` are indistinguishable from folded reads) or (ii) to recover all individual lags uses several quotient sizes whose total kernel dimension and variance inflation cannot beat the full all-lag correlation; at prime `L`, only `q=1` and `q=L` exist. Together with Lemma KB-3, this supports (but does not close) the view that the `log L` factor over `O(nL)` in Theorem SNC's FFT route is not removed by cyclic folds.

## 3. Finite verifier

[verify_506_spreadnearperiodic3_tradeoff.py](verify_506_spreadnearperiodic3_tradeoff.py) (standard library only, exact `Fraction` arithmetic in algebraic blocks, no randomness; `python3 -I`; under a few seconds) checks:

* **[A]** the chi moments `E chi = 0`, `E chi^2 = s0 = 171/3136` on background, `E chi = 1` at a defect, and Lemma KB-1 exactly by enumerating all `2^L` marked patterns on `L = 5, 6, 7` for fixed rational symmetric kernels.
* **[B]** Lemma KB-2 exactly in rationals for `L = 5, 6, 7, 8, 9, 10` with several kernel collections: odd `L` equality `q/(s0^2 L)`, even `L` bound `<= 2q/(s0^2 L)`; numerical Fano brackets and the constants `s0^2/2 ≈ 0.001487` at sample `L = 400, 4096, 262147`; the safe inequality `(1-1/L) ln m - H_2(1/L) >= (1/2) ln L` for checked `L >= 64`.
* **[C]** Lemma FOLD-1 exhaustively over all binary vectors for `L <= 10` and all divisors `q | L` (plus `L=12`); the collision witness `L=8, q=2, {0,1}` vs `{0,3}` with identical folded vector and distinct `N` (and `L=6, q=2`); variance ratio checks `W_r / N(d0) in [(K-1)/2, K]` for quotient classes (`L = 8,9,10,12,15,16`); primality/divisor checks for an explicit small prime list including `262147` (deterministic trial division).

Running with `--mutate` flips one assertion per block and exits `1`.

## Ledger

**Question.** For `h = L` spread near-periodic words at `epsilon = 1/20`, does the chi-quadratic route need `q = Omega(L)` kernels per read, and can cyclic folding modulo `q` give an `O(nL)` all-lag route for every `L`?

**Result.** [proved] Lemma KB-1 (exact moments/variance), Lemma KB-2 (Mahalanobis trace bound), Lemmas FOLD-1 (exact quotient identity), FOLD-2 (alias collision), FOLD-3 (variance inflation factor `[(K-1)/2, K]`), FOLD-4 (no nontrivial cyclic fold at prime `L`). [proved in the Gaussian surrogate] Lemma KB-3 (Fano budget `n q/(m s0^2 L) >= (1-P_e)ln m - H_2(P_e)`) and Corollary KB-4 (`q >= (s0^2/(2C))(1-o(1))L` under `n <= C L ln L`, `P_e <= 1/L`). [judgement] scope limits, Corollary FOLD-5 and the interpretation for the all-lag gap. Not proved: Conjecture ALL-C, a word-RAM lower bound, an `O(L)` all-lag algorithm, or a uniform `O(nL)` placement-free proposer for every `L`.

**Epistemic class.** Research note; unaudited; no Lean; no new theorem/closure claim; exact finite checks are [numerical]/[proved] only as labelled in §3. The Gaussian surrogate is an explicit assumption for the Fano step, not a claim about the discrete channel.

**Assumptions.** #506 scope lock; exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths; `h = L`; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`.

**Evidence.** This note; [verify_506_spreadnearperiodic3_tradeoff.py](verify_506_spreadnearperiodic3_tradeoff.py); [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md); [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) (Theorems SNC, COP, Proposition QS); [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

**Failed approaches.** Cyclic folding modulo `q` (aliases `H_d`/`H_{d+q}`, read multiplier `Theta(K)`, no nontrivial fold at prime `L`); fixed chi-quadratic kernel budget below `Omega(L)` at `n = O(L ln L)` (Lemma KB-3 in the Gaussian surrogate); batching reads with random signs (SNR equals one read's, prior note Lemma ALL-4); block binning/interval group testing (variance grows by the bin/interval size, prior note §9).

**Open.** Conjecture ALL-C (word-RAM lower bound or `O(L)` binary autocorrelation algorithm); whether non-quadratic/adaptive methods or the sparse-plus-noise structure escape Lemma KB-3; a uniform `O(nL)` placement-free proposer for every `L`; the periodic `p | L` conditional-bias bound; non-UD inversion at prime `L`.

**Branch and commit.** `research/506-s51-spreadnearperiodic3repair-20261226`, based on `origin/optimal-noisy` (repair of `research/506-s51-spreadnearperiodic3-20261226` per `spreadnearperiodic3-506-audit.md`; R-SNP3-1..R-SNP3-5).
