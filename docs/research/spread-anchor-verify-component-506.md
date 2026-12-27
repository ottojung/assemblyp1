# Spread near-constant `h = L`: an `O(L)` anchor-verifier component, a DFT-moment projection, and the sparse-pair cost decomposition (#506, exactly `epsilon = 1/20`)

Status: small research note; unaudited; not Lean-checked. 2026-12-27, written against `origin/optimal-noisy`. It builds on the merged/accepted notes [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) (SNC; Lemmas U, RC, B, VB, Theorem SNC), [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md) (ALL-1/2/3/4, ALL-C) and [spread-nearl-506.md](spread-nearl-506.md) (coverage obstruction), and the controlling plan [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Every claim is labelled [proved], [numerical] or [judgement]. Links are relative to `docs/research/`.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths; `h = L >= 2`; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`). No other noise rate, no general lower bound, no closure claim.

## Plain words

The SNC proposer has two jobs: find the anchor lag `d0` (a unique difference of the defect set) and then read off the genome from anchored pair counts. The all-lag correlation in SNC does both by computing the whole lag profile. This note isolates a small component that is already `O(L)` per read: **given a candidate anchor `d0`, verify it and reconstruct the genome** in `O(L)` per read, placement-free. This reduces the open uniform problem to candidate generation.

The note also checks two natural `O(L)`-per-read candidate-generation ideas and records why they do not close the gap: a DFT-moment projection is rotation-invariant and `O(L)` per read but its per-read variance is `Theta(L^2)` while the signal is `O(1)`, so it needs far more than the `O(L ln L)` read budget to resolve the `1/L^2` cosine gaps; and the exact sparse-pair all-lag routine is `O(L + M^2)` where `M` is the number of marked positions, which is `Theta(L)` under the `1/20` noise model, so it is `Theta(L^2)` in this regime. Neither is a new lower bound; both are checked finite/component observations.

## 0. Setup

As in SNC §0. `L >= 2`, `h = L`, `S in P_L`, background letter `a`, defect set `P = {x : S_x != a}`, `f = |P|`, `u >= 3`. Read: `Y_j = K(S_{R+j})`, `R` uniform on `Z_L`, `K(b|b)=19/20`, `K(c|b)=1/60` independently. `z_j = [Y_j != a]`, `chi_j = (60 z_j - 3)/56 = sum_{b!=a} M(b,Y_j)`, values `A = 57/56`, `B = -3/56`. `M(w,y)=59/56` if `y==w` else `-1/56`. `E[chi_j | S_{R+j}!=a]=1`, `E[chi_j | S_{R+j}=a]=0`, `E[chi_j^2 | defect]=t1=3195/3136`, `E[chi_j^2 | background]=s0=171/3136`. `N(d)=sum_j z_j z_{j+d}`, `c_P(d)=#{x in P : x+d in P}`.

## 1. Candidate-anchor verifier component (CAV)

**Definition (CAV, two-defect / anchor-letter form).** Input: `L`, `u`, background letter `a`, candidate lag `d0 in {1,...,L-1}`, and reads `Y^(1),...,Y^(m)`. For each read compute in one pass over `j in Z_L`:

```
X_{d0}(Y) = sum_{j=0}^{L-1} chi_j chi_{j+d0},
H_{b,b'}(Y;d0) = sum_{j=0}^{L-1} M(b,Y_j) M(b',Y_{j+d0}),   b,b' in Sigma \ {a}.
```

Average over reads and round: `c^(d0) = round(mean_r X_{d0}(Y^(r)))`, `h^(b,b') = round(mean_r H_{b,b'}(Y^(r);d0))`. Accept `d0` if `c^(d0) == 1` and exactly one defect-letter pair `(b,b')` has `h^(b,b') == 1` while the other defect-letter pairs have value `0`; in that case output the two-defect word `W` with `W_0=b`, `W_{d0}=b'`, `W_x=a` otherwise (a representative of the rotation class). Otherwise reject.

For general `f>2`, the same `O(L)`-per-read single-lag check gives `c^(d0)$ and the anchor letters, but full reconstruction still needs the anchored-triple counts `G_b(d)$ for all `d` (SNC Lemma RC), which is the all-lag/AC cost unless `|D|$ is small (SNC §4). CAV as stated is therefore a complete proposer component for the two-defect UD subclass (`f==2`) and an anchor-verification component in general.

**Lemma CAV-1 (cost and placement-freeness).** [proved] CAV uses `O(L)` word operations and `O(1)` accumulators per read (one pass, fixed alphabet size), hence `O(mL)` total. It is placement-free: `X_{d0}` and `H_{b,b'}` are cyclic sums, so their distributions are invariant under the unknown rotation `R`.

*Proof.* Each term reads `Y_j, Y_{j+d0}` once; the alphabet has size 4 so there are 9 pair accumulators. Cyclic shift invariance is Lemma U of SNC (the same substitution `x = R+j`). ∎

**Lemma CAV-2 (soundness on a true UD anchor).** [proved, by SNC Lemma RC + Lemma B specialization] Let `S in H_N(L)` have a unique difference at `d0` (Definition N of SNC), anchor `p0` with `p0+d0 in P`, and let `d0` be the candidate passed to CAV. With the B2 read count

```
m >= 17 L (u + b + 5),    b = ceil(log2 L),
```

the CAV rounded statistics equal their means except with probability at most `2^{-u-2}`: `c^(d0)=c_P(d0)=1` and `h^(b,b') = [S_{p0}==b][S_{p0+d0}==b']`. Consequently CAV accepts `d0` and recovers the anchor letters and position up to rotation. If `f==2` (the two-defect subclass, including every two-defect word with `2d0 != 0 mod L`, in particular odd-`L` SPREAD2-style words), this output is a rotation of `S`.

*Proof.* By Lemma U (SNC, [imported/audited]), `E[X_{d0}|R]=c_P(d0)=1` and `E[H_{b,b'}|R]=#{x : S_x=b, S_{x+d0}=b'} = [S_{p0}==b][S_{p0+d0}==b']` because `d0` is a unique difference and the two anchor letters are not `a`. The variance/range bounds are the B1/N1 row for `X_{d0}` and the B2/N2 row for the 9 labelled-pair statistics `H_{b,b'}` (`b,b'!=a`) in SNC Lemma B; we use the B2 constant conservatively (`gamma=17`, `s=2`, which dominates B1's `gamma=6`) for the whole 10-statistic family. Bernstein's inequality and the same union bound give failure at most `2^{-u-2}` (as in SNC Lemma B, stated for the full B2 family). For `f==2`, `P={p0,p0+d0}` is the whole defect set, so the anchor letters determine `S` up to rotation (SNC Lemma RC(N), two-defect case). ∎

**Corollary CAV-3 (reduction).** [proved] An `O(L)`-per-read placement-free candidate generator that outputs a set `D(Y)` containing the true UD anchor `d0` of every `S in H_N(L) ∩ H` with probability at least `1-2^{-u-2}`, using `m1` reads and `O(L |D|)` work per read, combines with CAV to give an `O(nL)` proposer on `H` whenever `m1 + m2 <= n` and the generator is `O(L)` per read on average/worst case as required. Conversely, without such a generator, the B1 all-lag problem remains. [judgement: this is a reduction, not a closure.]

## 2. DFT-moment projection (O(L) per read, read-inefficient)

This is a natural `O(L)`-per-read placement-free statistic; it does not close the anchor-generation gap.

**Lemma DFT-1 (exact projection identity).** [proved; verifier [A]] Let `omega = exp(2*pi*i/L)`, `F_k(Y) = sum_{j=0}^{L-1} chi_j(Y) omega^{k j}`, `k in Z`. Then `|F_k(Y)|^2` is rotation-invariant and for every fixed rotation `R`,

```
E[|F_k(Y)|^2 | R] = (L-f) s0 + f (t1 - 1) + G_P(k),
G_P(k) := sum_{d=0}^{L-1} c_P(d) omega^{k d} = |sum_{x in P} omega^{k x}|^2.
```

In particular `E[|F_0|^2]= (L-f)s0 + f(t1-1) + f^2` and, for a two-defect set `P={p0,p0+d0}` with `2d0 != 0`,

```
E[|F_1(Y)|^2] = (L-2) s0 + 2 (t1 - 1) + 2 + 2 cos(2*pi*d0/L).
```

*Proof.* Independence across positions given `R` gives `E[|F_k|^2] = sum_j E[chi_j^2] + |sum_j E[chi_j] omega^{k j}|^2 - sum_j (E[chi_j])^2`. Lemma U/SNC gives `E[chi_j]=[S_{R+j}!=a]` and `E[chi_j^2]=s0` or `t1`. The squared sum is `|omega^{-kR} sum_{x in P} omega^{k x}|^2 = G_P(k)`, independent of `R`. Rotation invariance of `|F_k|^2` itself is `F_k(rot_r Y)=omega^{-k r}F_k(Y)`. The two-defect formula uses `c_P(0)=2, c_P(d0)=c_P(-d0)=1`. ∎

**Lemma DFT-2 (variance obstruction, checked scale).** [proved as a scale calculation; verifier [C]] On the null word `a^L` (`f=0`), `E[|F_k|^2] = L s0`. Moreover `F_k` is a sum of `L` independent centered terms of magnitude `O(1)`, so `|F_k|^2` has per-read fluctuations of order `L s0` (null second-moment scale `Theta(L^2)`). For a two-defect word the signal distinguishing `d0` from `d0+1` in `G_P(1)$ is

```
2|cos(2*pi*d0/L) - cos(2*pi*(d0+1)/L)| = Theta(1/L^2)   (L large, d0 not near 0,L/2).
```

Therefore resolving `d0` from `|F_1|^2` by averaging needs at least `m = Omega(L^6)` reads at this naive moment scale (per-read standard deviation `~ L*s0` against a `~ 1/L^2` signal gap gives `m >> (L / L^{-2})^2 = L^6`; the exponent is a scale calculation, not a proved lower bound); in particular `m = O(L ln L)` is insufficient by a polynomial factor in `L`. This is an obstruction to this DFT-moment route, not a lower bound on all O(L)-per-read proposers. [judgement for the last sentence]

*Proof sketch / evidence.* The mean identity is Lemma DFT-1 with `f=0`. The cosine-gap scale is the mean-value theorem (`sin` is `Theta(d0/L)$ away from the endpoints). Verifier [C] checks the null mean identity by exact enumeration over background-noise patterns (float trig) and the numerical cosine-gap scale for `L=401` (`min_gap < 10^{-3}`, consistent with `4*pi^2/L^2`). A full variance bound is not needed for this note's negative claim beyond the checked scale. ∎

## 3. Sparse-pair exact all-lag component (exact, but not O(L) here)

**Definition (SPARSE-AC).** Input: a read `Y` and background `a`. (1) Scan once to collect the marked list `Mlist = {j : z_j==1}$ in increasing order and `M=|Mlist|$ (`O(L)`). (2) For every ordered pair `(i,k)` with `Mlist_i, Mlist_k in Mlist`, increment `N((Mlist_k-Mlist_i) mod L)$ (`O(M^2)`). Return `N(0),...,N(L-1)$.

**Lemma SPARSE-1 (exactness and cost).** [proved; verifier [D]] SPARSE-AC returns the exact cyclic autocorrelation `N(d)=sum_j z_j z_{j+d}$ for all `d in Z_L`. It uses `O(L+M^2)$ word operations and `O(L)$ space.

*Proof.* Every pair of marked positions contributes exactly 1 to the difference class `d=(k-i) mod L$, and no unmarked position contributes. The loop visits `M^2` ordered pairs; the scan is `O(L)$. Verifier [D] checks equality with the direct convolution on all binary vectors of lengths `2..8$. ∎

**Lemma SPARSE-2 (noise-model density).** [proved; verifier [E]] For any `S in H_N(L)$ with `f <= L/8$ and any rotation,

```
E[Z | R] = (L-f)/20 + 59f/60 = L (1/20 + 14 f / (15L)) in [L/20, L/6].
```

For `L>=1600$, `sqrt(L) <= L/40 <= E[Z]/2$, hence by Chernoff `Pr(Z <= sqrt(L) | R) <= exp(-E[Z]/8) <= exp(-L/160)$. In particular the `M^2 <= L$ sparse-pair regime is exponentially unlikely in the #506 noise model for `L>=1600$; SPARSE-AC is `Theta(L^2)$ in expectation on `H_N(L)$, not `O(L)$.

*Proof.* The mean is the sum of Bernoulli mark probabilities (`1/20$ background, `59/60$ defect). The bounds use `0 <= f <= L/8$. The Chernoff lower tail uses the standard form `Pr(Z <= (1-delta)E[Z]) <= exp(-delta^2 E[Z]/2)$ with `delta=1/2$, giving `Pr(Z <= E[Z]/2) <= exp(-E[Z]/8) <= exp(-L/160)$. Verifier [E] checks the arithmetic thresholds. ∎

## 4. What this gives and what remains open

- **Gives (component).** CAV is an exact `O(L)$-per-read placement-free verifier/reconstructor for a candidate UD anchor (Lemmas CAV-1/2). It packages the B2 side of SNC into a reusable component. [proved]
- **Gives (checked negative).** The DFT-moment route is O(L) per read but read-inefficient for anchor identification (Lemmas DFT-1/2). The sparse-pair all-lag route is exact but `Theta(L^2)$ under the #506 noise floor (Lemmas SPARSE-1/2). [proved/numerical]
- **Does not give.** No `O(L)$-per-read candidate generator for the true UD anchor, no uniform `O(nL)$ proposer for every `L$, no all-lag `O(L)$ convolution, no lower bound, no closure of milestone 2. The open primitive is still the one identified by SNC/ALL-C: produce or rule out an `O(L)$-per-read all-lag/candidate-generation component sufficient for the B1 anchor.

## Verifier

[verify_506_spread_anchor_verify_component.py](verify_506_spread_anchor_verify_component.py) (standard library, exact rationals in algebraic blocks, `python3 -I`) checks:

- **[A]** DFT-moment identity `E[|F_k|^2]=(L-f)s0+f(t1-1)+G_P(k)$ by exact enumeration over all mark/noise patterns and rotations for small `L,P,k$.
- **[B]** single-lag CAV mean `E[X_{d0}]=c_P(d0)=1$ by exact enumeration; labelled-pair identity and UD anchor recovery for a two-defect word.
- **[C]** null mean `E[|F_k|^2]=L*s0$ by exact enumeration over background-noise patterns (float trig) and numerical cosine-gap scale for `L=401$.
- **[D]** SPARSE-AC exactness/cost identity on all binary vectors of lengths 2--8.
- **[E]** noise-model mean bounds and the sparse-regime threshold arithmetic.

`--mutate` flips one assertion per block and exits 1.

## Ledger

- **Question.** Give one small exact checked step toward an O(L)-per-read all-lag correlation or a placement-free proposer component for spread near-constant/near-periodic words, building on merged spread-near-constant notes.
- **Result.** Isolated and verified an O(L)-per-read placement-free candidate-anchor verifier/reconstructor component (CAV): for a supplied UD anchor `d0` it verifies `c_P(d0)=1` and reconstructs the two-defect anchor letters in O(mL) reads/work with the SNC B2 read constant. Also checked two natural O(L)-per-read anchor-generation attempts: the DFT-moment projection identity is exact but read-inefficient (`Theta(L^2)` per-read fluctuation vs `Theta(1/L^2)` cosine gap), and sparse-pair all-lag is exact but `Theta(L^2)$ under the 1/20 noise floor. This reduces the uniform problem to an O(L)-per-read candidate generator; it does not provide one.
- **Epistemic class.** [proved] Lemmas CAV-1/2, DFT-1, SPARSE-1/2 and the CAV reduction; [numerical] cosine-gap scale / finite checks; [judgement] read-inefficiency interpretation and reduction significance.
- **Assumptions.** #506 scope lock; `epsilon=1/20`; `h=L`; primitive circular singleton own-length `L`-spectrum fibre; iid uniform-start oriented reads of common length `L`; unknown `h,B`; O(nL) worst-case word-RAM target.
- **Evidence.** `python3 -I docs/research/verify_506_spread_anchor_verify_component.py` (A-E pass); `--mutate` fails. Built on SNC/ALL-2/ALL-3 notes cited above.
- **Failed approaches.** DFT-moment anchor identification at O(L ln L) reads (variance/gap mismatch); sparse-pair all-lag under 1/20 noise (M=Theta(L)); random-sign batching (prior ALL-4).
- **Recommended next packet.** Find an O(L)-per-read candidate-anchor generator for UD near-constant words (or prove a word-RAM obstruction for the candidate-generation primitive), then compose with CAV; alternatively attack the all-lag binary autocorrelation primitive directly (ALL-C).
- **Branch/commit.** `research/506-s51-m2spreadconst-20261226` (see commit).
