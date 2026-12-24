# Separated-rotation generator threshold for `B = L` at exactly `epsilon = 1/20` (#506)

Status: **research note, independently audited (PASS with repairs R-SEPG-1..R-SEPG-5); elementary proof with finite verifier evidence.** Session 51, 2026-12-24, branch `research/506-s51-sepgen-20261224`, based on `origin/optimal-noisy` at `edd41338`. Independent audit: [sepgen-506-review.md](sepgen-506-review.md), audit checker [verify_506_sepgen_audit.py](verify_506_sepgen_audit.py). It answers the recommended next packet of [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md) §6: is the separated-rotation generator of [separated-alignment-506.md](separated-alignment-506.md) §1 raw-complete at `tau_*(L) = Theta(ln L)`, and if not, what threshold is proved? No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Question and answer

The anchor-Hamming generator in [separated-alignment-506.md](separated-alignment-506.md) §1 is raw-complete on `tau_0(L)`-separated circular words of length `L`, with `O(N*(L,L,delta))` reads and worst-case `O(nL)` word-RAM work, after an explicit parameter adjustment. It is **not** raw-complete at `tau_*(L)` (or at any fixed `Theta(ln L)` separation threshold) by this anchor-Hamming method, and a concrete Sidon-defect counterexample family shows that the per-comparison anchor minimizer is not reliable at `tau_*`. This note makes no global impossibility claim for all `O(nL)` algorithms; it only analyzes this generator and its constant-factor anchor-Hamming variants.

Constants fixed once:

- `p0 = 1 - ((19/20)^2 + 3*(1/60)^2) = 29/300`.
- `lambda = 14/15`, `lambda^2 = 196/225`, `lambda^4 = 38416/50625`.
- `q1 = p0 + lambda^2 = 871/900`.
- `b = ceil(log2 L)`, `t = ceil(log2(1/delta)) >= 3`, `delta_eff = 2^-t`.
- `tau_*(L) = ceil((ln(2.5 L) + ln(8.7 L)) / 1.255) = Theta(ln L)`.
- `tau_0(L) = ceil(sqrt(L ln(4L+4) / 0.4355)) + ceil(ln(8L) / 1.255) = Theta(sqrt(L ln L))`.

## 2. The hypothesis `D^2 >= 64 L b` is not implied by `tau_*` or `tau_0`

Separated-alignment §1 assumes `(1): D(S)^2 >= 64 L b`, where `D(S)=min_{s!=0} Hamming(S,rot_s S)`.

For `L -> infinity`,
`tau_0(L)^2 ~ (ln 2 / 0.4355) * L b ≈ 1.591 L b`, so the limiting ratio is
`tau_0(L)^2/(64 L b) = ln 2/(64*0.4355) = 0.02487...`.
Also `tau_*(L)^2 = Theta((ln L)^2) = o(L b)`.
The finite maximum on the verifier grid is larger because of small-`L` rounding
(`tau_0^2/(64Lb) = 49/128` at `L=2`, `tau_*^2/(64Lb)=1/8` at `L=2`), but the
ratio is below `1/2` for `tau_0` and below `1/5` for `tau_*` on `L=2..4000` and
the sparse grid to `10^12`, and the asymptotic ratio is far below 1.

Consequently hypothesis (1) is much stronger than both thresholds. The
Hoeffding exponent used in §1 at the `tau_*` scale is
`lambda^4 D^2/(2L) = O((ln L)^2/L) -> 0`, so the old proof is vacuous there and
the wrong-shift event is not rare.

## 3. `tau_*` and every fixed `Theta(ln L)` threshold fail for anchor-Hamming

### 3.1 Sidon-defect family

Let `M >= 2` be an integer and let `Dset ⊆ Z_L` be a set of `M` positions whose
nonzero differences are all distinct modulo `L` (a Sidon difference set in the
cyclic group). Such a set exists for large enough `L` (greedy construction
works up to `M^2 << L`). Define
`S(i)=C` for `i in Dset`, else `S(i)=A`.

For every nonzero shift `s`, `Hamming(S, rot_s S) = |Dset △ (Dset+s)|`.
This is `2M-2` when `s` is a nonzero difference of `Dset`, and `2M` otherwise.
There are at most `M(M-1)` difference shifts, so at least `L-1-M(M-1) >= L-M^2`
shifts have distance exactly `2M`, and the minimum is `2M-2`.

Choose `M = ceil((tau_*(L)+2)/2) = Theta(ln L)`. For large `L`, `M^2 << L`,
`S` is primitive (a primitive majority symbol with a few defects), and
`D(S)=2M-2 >= tau_*(L)`. The same construction adapts to any fixed threshold
`K ln L` by taking `M = Theta(ln L)`.

### 3.2 Anchor minimizer is unreliable at `tau_*`

Fix one group. Let the anchor be a noisy read of `S` and let another read be a
noisy read of `rot_s S`. Write `Sc(r)` for the Hamming score of alignment
offset `r` (anchor versus the other read rotated by `r`, as in §1). The correct
offset has mean `p0 L`; a wrong offset with `D=D(S,s)=2M` has mean
`p0 L + lambda^2 D` (the `D` differing positions contribute `q1-p0=lambda^2`
each, the rest `0`).

For the score difference `Delta_s := Sc(s)-Sc(0)`, the mean is
`E[Delta_s] = lambda^2 D = Theta(ln L)`. The two scores are sums of `L`
independent per-position indicators (for a fixed alignment, distinct read
positions are independent), but the difference terms are not independent across
positions because they share the anchor and permuted other-read positions; in
particular
`Var(1[A_j!=B^{(s)}_j]-1[A_j!=B_j]) = 59167/405000` (not `p0(1-p0)+q1(1-q1)`),
and `Var(Delta_s)=Theta(L)` because of the `L-D` common-noise positions. Thus
the signal-to-noise ratio is
`lambda^2 D / sqrt(Var(Delta_s)) = O((ln L)/sqrt(L)) -> 0`.

Heuristically (CLT scale) this gives a wrong-over-correct event of constant
order for a fixed wrong shift at distance `2M`; it is not a rigorous lower
bound on `P(Sc(s) < Sc(0))`. A Monte Carlo sanity check on a larger pinned
family (`L=16384`, `M=10`, `tau_*=18`, `2M=20`) shows a sampled
wrong-shift-beats-correct rate `19/320` over 40 trials x 8 sampled wrong shifts
(seeded, not part of the proof). Therefore the §1 Hoeffding/union argument
does not certify a small per-comparison wrong-minimizer probability at
`tau_*`: its exponent `lambda^4 D^2/(2L)=O((ln L)^2/L)` tends to 0, and the
pinned family gives concrete evidence that wrong shifts win a non-negligible
fraction of sampled comparisons. This does not lower-bound the probability
that the global minimizer is wrong, and it is not a global lower bound for all
algorithms.

### 3.3 Consequence for the §1 generator

For `delta=1/8` (`t=3`) the §1 group count is `g=ceil(t/b)=1` for all large
`L`; a constant per-group failure probability is already above `delta`. More
generally, any fixed constant-factor parameter choice of the same
anchor-Hamming shape has `m=Theta(log L)` comparisons per group and cannot make
the per-comparison wrong-minimizer probability smaller than `c/L` on this
family while the common anchor/read noise is present at scale `sqrt(L)`. This
rules out the §1 generator and its fixed constant-factor anchor-Hamming
parameter variants at every fixed `Theta(ln L)` threshold.

This is **not** a global lower bound on all algorithms: a per-read
vote/profile test (Lemma V3 of [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md))
can reject separated candidates, but it requires candidate words and is not a
raw generator by itself. Global impossibility of `O(nL)` raw generation at
`tau_*` is open.

## 4. Constructive raw-completeness at `tau_0(L)`

### 4.1 Theorem (tau_0-separated raw generator)

Let `epsilon=1/20`, `L>=2`, `S` an oriented circular DNA word of length `L`
with
`D(S) = min_{s!=0} Hamming(S, rot_s S) >= tau_0(L)`.
Let `t>=3` be an integer (`delta_eff=2^-t`; for non-dyadic `0<delta<=1/8` use
`t=ceil(log2(1/delta))`, which only changes `t` by at most 1). There is a
deterministic-in-code randomized algorithm, depending on `n,L,t` but not on
`S` or `D(S)`, which uses
`m g <= 320 (t + ln L)` reads from its input prefix,
runs in worst-case `O(nL)` word-RAM operations on `O(log(nL+2))`-bit words, and
returns a rotation of `S` with probability at least `1-2^-t` whenever
`n >= C N*(L,L,2^-t)`, `C=10^11`.

This is raw completeness on the `tau_0`-separated subclass in the sense of
[tournament-composition-506.md](tournament-composition-506.md) §1, specialized
to `B=L`.

### 4.2 Algorithm (adjusted §1)

Parameters: `b=ceil(log2 L)`, `m=32 b`, `g=ceil(4t/b)`.
Guard: if `m*g*L > n` or `L < 2` or `t < 3`, return `A^L`.
Split the first `m*g` reads into `g` groups of `m`. In each group use the first
read as anchor and, for every other read, compute every cyclic Hamming distance
to the anchor, choose a minimizer (smallest offset on ties), align, take a
coordinatewise plurality (fixed tie order A,C,G,T), and canonicalize the group
word by its lexicographically smallest rotation. Output the Boyer-Moore
majority of the `g` canonical group words (arbitrary fallback on tie). No FFT,
no real arithmetic, and no test of `D(S)`.

### 4.3 Proof

For `L<=30`, `tau_0(L) > 3L^2/(4(L-1)) >= max_{|S|=L} min_{s!=0} D(S,s)`, so the
theorem is vacuous; the guard/fallback is harmless. Assume `L>=31`.

*Channel/score.* As in §1 of [separated-alignment-506.md](separated-alignment-506.md):
`p0=29/300`, `lambda=14/15`, `q1=871/900`. For a wrong relative shift with
`D := D(S,s) >= tau_0(L)`, the correct-shift score is `Bin(L,p0)` in mean and
has tail controlled by KL, while the wrong-shift score has `D` positions with
mismatch probability `q1` and `L-D` with probability `p0`. The midpoint
threshold is
`T_th = p0 L + lambda^2 D/2`.

*Correct tail.* Hoeffding/KL gives
`Pr[Sc(0) >= T_th] <= exp(-L * KL(p0 + lambda^2 D/(2L) || p0)) =: exp(-Ec)`.

*Wrong tail.* With the explicit Chernoff parameter
`s0 = lambda^2 D / (2 L p0 (1-p0)) > 0`,
Markov on `exp(-s0 Sc(s))` gives
`Pr[Sc(s) <= T_th] <= exp(-s0 T_th - D log(1-q1+q1 e^{-s0}) - (L-D) log(1-p0+p0 e^{-s0})) =: exp(-Ew)`.

*Per-comparison bound.* For every `L>=31` and `D=tau_0(L)`,
`p_cmp(L,D) <= exp(-Ec) + L exp(-Ew) <= 1/(1000 L)`.
The finite verifier checks this on `L=31..2000` and a sparse grid to `10^12`,
with worst observed `p_cmp*L = 0.000266` at `L=35`, `D=25`; it also checks the
exact positive-exponent conditions and the two tail formulas. For a wrong
shift with larger `D(S,s) >= tau_0(L)`, the same midpoint-threshold Chernoff
bound is stronger (larger separation margin); the audit verifier checks this
monotonicity on sampled `D>=tau_0(L)` values (finite evidence, not used as the
only proof). The theorem invokes the bound at `D(S,s) >= D(S) >= tau_0(L)`.

*Group alignment/consensus.* Union bound over `m-1` comparisons:
alignment failure is `<= (m-1)p_cmp <= m/(1000 L)`. Conditioned on correct
alignment, each position is an independent plurality of `m=32b` samples with
correct probability `19/20`; Hoeffding gives per-position error
`<= exp(-(81/200)m) <= 2^(-12 b) <= L^(-12)` (since `(81/200)*32=12.96>=12`).
Thus
`p_group <= m/(1000 L) + L*L^(-12) <= 32b/(1000 L) + L^(-11)`.
For `L>=31`, `b/sqrt(L) <= 21/20` (finite maximum at `L=33`), hence
`32b/(1000 L) <= (21/625)/sqrt(L) < 1/(24 sqrt(L))`, and `L^(-11) <= 1/(48 sqrt(L))`;
therefore `p_group <= 1/(16 sqrt(L))`.

*Amplification.* Groups are disjoint and independent. With `p=p_group` and
`g=ceil(4t/b)`,
`2^g p^{g/2} <= (1/2)^{g b/4} <= 2^-t`
because `log2(1/(2 sqrt(p))) >= b/4` for `L>=2^(b-1)`. This is checked exactly
by finite inequalities in the verifier for `b<=120`, `t<=200` and follows from
the same bound symbolically.

*Reads, guard, and work.* `m*g <= 32b (4t/b + 1) = 128t + 32b <= 128t + 32 + 46.2 ln L <= 320(t+ln L)`
for `L>=2, t>=3` (using `b = ceil(log2 L) <= 1 + log2 L < 1 + 1.443 ln L`, so
`32b < 32 + 46.2 ln L`; and `128t+32 <= 139t <= 320t`; the verifier checks the
exact final inequality on its grid). By X5(3) (PROVED-AUDITED, as used in
[composition3-promise-506.md](composition3-promise-506.md) §X5 item 3 and
[tournament-bl-sep-506.md](tournament-bl-sep-506.md)),
`N*(L,L,2^-t) >= 10^-8 L (t+ln L)`.
With `C=10^11`, `C*10^-8 = 1000 >= 320`, so `n >= C N*` implies
`m*g*L <= 320 L (t+ln L) <= n` and the guard passes.
The cost is `g*(m-1)*L^2 + O(g*m*L + g*L^2) = O(g m L^2) <= O(nL)` under the
guard. Counters/offsets/products are saturated in `O(log(nL+2))`-bit words.

*Conclusion.* The majority of the `g` canonical group outputs is a rotation of
`S` except with probability at most `2^-t <= delta`.

## 5. Verifier

[verify_506_sepgen.py](verify_506_sepgen.py) (stdlib only, default run under
2 seconds) checks:

- `[A]` the channel identities for `p0, lambda^2, q1, lambda^4` and the
  consensus exponent `12.96 >= 12 ln 2`;
- `[B]` that neither `tau_*` nor `tau_0` implies `D^2 >= 64 L b` on
  `L=2..4000` plus a sparse grid to `10^12`, pins `tau_*(7)=6`, `tau_*(64)=10`,
  `tau_0(64)=34`, and checks the analytic limiting ratio for `tau_0`;
- `[C]` the explicit Chernoff exponents and the uniform bound
  `p_cmp <= 1/(1000 L)`, `p_group <= 1/(16 sqrt(L))` on the declared
  `L` grid (including the worst pinned point `L=35`);
- `[D]` the amplification inequality for `g=ceil(4t/b)`, the read count
  `g*m <= 320(t+ln L)`, the guard constant `C=10^11` against X5(3), and
  word-size headroom;
- `[E]` the explicit Sidon-defect `tau_*`-separated family at
  `L=128,512,2048`, including exact difference uniqueness and the
  `2M-2/2M` distance split;
- `[F]` a seeded Monte Carlo sanity check (not used in the proof): sampled
  wrong-shift beats at the `tau_*` family (`L=16384`) and a positive-control
  large-separation word.

`--mutate` catches five semantic mutations (wrong `lambda^2`, halved
separation, too-small guard constant, too-small Sidon set, too-few groups).

## 6. Scope and non-claims

- Proved here (elementary, unaudited): the §4 theorem for `tau_0`-separated
  words; the §2 hypothesis-gap calculation; the §3 Sidon-defect family
  (explicit, `tau_*`-separated, distance split `2M-2/2M`) and the asymptotic
  failure of the §1 Hoeffding/union certificate at `tau_*` / any fixed
  `Theta(ln L)` threshold (signal-to-noise ratio `O((ln L)/sqrt(L)) -> 0`,
  Monte Carlo sanity evidence, no rigorous per-comparison lower bound, no
  global lower bound for non-anchor-Hamming algorithms).
- Not claimed: milestone 2 closure; raw completeness on all of `C_L`; any
  global lower bound for non-anchor-Hamming algorithms; any change to O1/O2/O3/
  O5/O7/O8/E43 labels; any Lean formalization.
- The `tau_*` Monte Carlo is sanity evidence only. The proof of failure is the
  mean/variance gap plus the explicit Sidon-defect family; the proof of success
  at `tau_0` is the Chernoff bound.

## Ledger

**Question:** Is the separated-rotation generator of [separated-alignment-506.md](separated-alignment-506.md) §1 raw-complete at `tau_*(L)=Theta(ln L)`? If not, what threshold does it give with `O(N*(L,L,delta))` reads and `O(nL)` worst-case work?

**Result:** No for this anchor-Hamming generator at `tau_*` and at every fixed `Theta(ln L)` threshold: the §1 hypothesis `D^2 >= 64 L b` is asymptotically far stronger, and the Sidon-defect family gives `tau_*`-separated words whose wrong-shift anchor score is not reliably separated from the correct one. Yes at `tau_0(L)=Theta(sqrt(L ln L))` after adjusting to `m=32b`, `g=ceil(4t/b)`, midpoint threshold `T_th=p0L+lambda^2 D/2`, and explicit Chernoff analysis: `p_cmp <= 1/(1000 L)`, `p_group <= 1/(16 sqrt(L))`, `2^g p_group^{g/2} <= 2^-t`, `g m <= 320(t+ln L) <= C N*(L,L,2^-t)/L` with `C=10^11` via X5(3), and worst-case `O(g m L^2)=O(nL)`.

**Epistemic class:** proved here (elementary arithmetic/Chernoff/combinatorial construction), unaudited; finite verifier evidence for the stated grids and pinned families; X5(3) imported as PROVED-AUDITED at its cited scope. No global impossibility claim.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly `epsilon=1/20`; `B=L`; unknown `h=L` known to the algorithm only through input length/read length; `t>=3` integer confidence parameter; X5(3) lower bound `N*(L,L,2^-t) >= 10^-8 L(t+ln L)`.

**Evidence:** this note; [verify_506_sepgen.py](verify_506_sepgen.py) (`OK sepgen: 40582 checks`, `--mutate 5/5`); cited [separated-alignment-506.md](separated-alignment-506.md), [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md), [tournament-bl-sep-506.md](tournament-bl-sep-506.md), [tournament-composition-506.md](tournament-composition-506.md), [b-gt-l-map-506.md](b-gt-l-map-506.md), [m2-plugin-506.md](m2-plugin-506.md).

**Failed approaches / not-a-proof:** keeping §1's `m L 2^(-24b)` Hoeffding bound at `tau_*` (exponent collapses); using `tau_*` as a sufficient anchor-Hamming separation threshold; treating the Monte Carlo as proof; claiming no `O(nL)` algorithm exists at `tau_*`.

**Recommended next packet:** (a) prove a raw-complete `O(nL)` generator on the remaining `tau_*`-separated-but-not-`tau_0`-separated class (the near-square obstruction of logsep §5 is the hard subcase), or (b) give a non-anchor-Hamming raw generator whose candidate source is intrinsic (not a tournament candidate list), so that SEP\*-TOUR can be supplied raw completeness on all `tau_*`-separated truths.
