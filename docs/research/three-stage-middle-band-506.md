# The middle band at exactly 5%: budget ceiling, a three-stage estimator architecture, and the m-sequence family (#506)

Status: **independently audited, central claims fail as stated**
(`middle-band-audit-506.md`, commit `29df621`, 2026-12-11): the budget ceiling,
the separation lemma and the autocorrelation identity pass; the composition
theorem, the clustering lemma, `(CR)`, general `(MIX)` and the open-lemma list
fail as stated. Use the audit's corrected statements. Analytical note with
finite exact checks, SubQ Savant
1.4 Free (managed agent identity), 2026-12-11 UTC. Issue #506, milestone 2,
at exactly `eps = 1/20` symmetric substitution noise. It builds on the
accepted notes on `main`, on the middle-band note of
`research/506-s49-midband-20261211` (commit `c0ae234`), the coverage map of
`research/506-s49-coverage-20261211` (`c2a7d91`), the selector note of
`research/506-s49-selector-20261211` (`6aa137d`) and the `N*` scale note of
`research/506-s49-nstar-20261211` (`847c9bd`). It contains **no Lean
formalization**, **no uniform minimax theorem**, and **no completed
milestone**. It proves a budget-ceiling lemma, a composition theorem for a
three-stage length-blind estimator, a stage-1 theorem for the m-sequence
family of the band and of the near-full band (from a sketched clustering
lemma), a conditional degree-one separation lemma, and it states the exact
open lemmas that remain.

Companion bounded verifier:
[`verify_506_three_stage.py`](verify_506_three_stage.py) (standard library
only, exact integer/`Fraction` arithmetic; run from the repository root).

## 1. Benchmark, notation, and the band

The benchmark is the controlling one of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): primitive
oriented circular DNA genomes `S` of unknown length `h = |S|`, common read
length `L`, `h >= L >= 2`, singleton own-length `L`-spectrum fibre, branching
permitted; `n` iid oriented uniform-start reads of length `L` with
independent 5% substitutions; the estimator receives neither `h` nor a
length ceiling `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output.

Notation, as in the coverage map and the middle-band note:

    t = ceil(log2(1/delta)),  delta = 2^-t,  t >= 3
    b = ceil(log2 L),  V = 3307/3136,  D = 4^L,  K = ceil(L sqrt(V^L))
    F  = the forward substitution channel,  F(a|a) = 19/20,  F(b|a) = 1/60 (b != a)
    q_S = (1/h) sum_{x in Z_h} F^{tensor L} e_{W_x}   (read law of truth S)
    W_x = the clean length-L window of S at start x

`F = (14/15) I + (1/60) J` has eigenvalue `1` on constants and `14/15` on its
complement. The **middle band** is `B_M = {h : h >= L, 6L/5 <= h < K}`, and
the **near-full band** is `5h < 6L`; the two are disjoint. The recorded
lower bound is `N*(B,L,2^-t) >= c0 B^4 t / L` for `B > L` (adjacent one-C
family, [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
§7).

Evidence labels follow the coverage map: **proved here** is a complete
argument in this note; **imported** is a result of another note at its
stated scope; **sketch** is a proof outline whose finite constants are
checked but whose induction is not written out; **open** is a precise
statement not proved here. Finite checks are exact computations, not
proofs.

## 2. The budget ceiling and what it buys

Throughout, `G >= 1` is an absolute algorithm-design constant (the constant
of the `B>L` branch scales, as in the selector note).

**Definition 2.1** (ceiling). Given `n`, `L`, `t`,

    U = floor( (n L / (G t))^(1/4) ),      U = 0 if n L < G t.

`U` is computable by the estimator from `n`, `L`, `t` alone.

**Lemma 2.2** (ceiling; proved here). If `n >= G B^4 t / L` then `U >= B >= h`,
and `n L >= G t h^4`.

*Proof.* `G B^4 t <= n L` gives `B^4 <= nL/(Gt)`, so `B <= (nL/(Gt))^{1/4}`
and `B <= U` because `B` is an integer. Also `B >= h >= L >= 2` and
`t >= 3 >= 1`, so `h^4 <= B^4 <= B^4 t` and `nL >= G B^4 t >= h^4`. ∎

**Lemma 2.3** (affordability; proved here).

1. Any procedure whose work is `O(U^4)` elementary word operations is
   `O(nL)` time: `U^4 <= nL/(Gt) <= nL`.
2. Any procedure whose work is `O(U^4 L)` is `O(nL)` exactly when
   `U^4 L = O(nL)`, i.e. `U^4 = O(n)`; by part 1 this holds whenever
   `L <= G t`, and it can fail for `L >> t`.
3. `k` reads each compared with at most `U` representatives of length `L`
   costs `k U L`. Taking `k = floor(n/U)` gives `k U L <= nL`, so a
   representative scan over `floor(n/U)` reads is affordable at every
   `L >= 2`.
4. Enumerating all pairs among `U^2` reads costs `U^4 L` and is therefore
   *not* affordable in general; only `O(U^2)` pairwise alignments fit.

*Proof.* (1) `U^4 <= nL/(Gt)`. (2) `U^4 L <= nL` iff `U^4 <= n`; from
`U^4 t <= nL`, `U^4 <= n` when `L <= t`, and when `L > t` take
`n = U^4 t/L < U^4`. (3) `floor(n/U) U L <= nL`. (4) is (2) with
`U^4 L`. ∎

**Remark 2.4** (where the obstacle is). In the competitive regime the
sample count is `C B^4 t / L` with `C` independent of `L`, while the work
budget is `nL >= C B^4 t`. The budget therefore grows with `L` faster than
the sample count: the binding constraint is statistical (separation per
read), not computational. The selector of §6 needs
`n kappa >= t ln 2 + ln M` for separation `kappa` and `M` candidates; at
`kappa = Theta(L/B^4)` and `n = C B^4 t / L` this is
`C kappa B^4 t / L = Theta(t)`, so it is competitive exactly when
`ln M = O(t)` (e.g. a singleton or poly(`1/delta`) list). For a list
growing with `B` at fixed `t` the naive union bound is not competitive;
see Remark 6.5 and open lemma (O3).

## 3. The three-stage architecture

**Definition 3.1** (stage 1: candidate generator). Fix a class `AP` of
benchmark truths (the approximate-period class, §5) and an integer `M`. A
procedure `G` is an `(M, AP)`-candidate generator at confidence `t` if, on
`n` reads from any benchmark truth with `h` in the band (or near-full band),
it uses `O(nL)` work and outputs a set `C` of circular DNA words with
`|C| <= M` such that

    Pr[ (S up to rotation) in C  or  S in AP ] >= 1 - 2^-t/3.

**Definition 3.2** (stage 2: AP branch). A procedure `B` is an
`(AP, M')`-candidate branch if for every `S in AP` it uses `O(nL)` work,
outputs `C'` with `|C'| <= M'`, and `Pr[(S up to rotation) in C'] >= 1 - 2^-t/3`.

**Definition 3.3** (stage 3: selector). For a truth `S` and a finite set `C`
of circular words, the separation is

    kappa(C,S) = min{ KL(q_S || q_T) : T in C, T not a rotation of S }.

The selector evaluates the read likelihood of every candidate and outputs
the maximizer.

**Theorem 3.4** (composition; proved here). Let `G` be an `(M, AP)`
generator, `B` an `(AP, M')` branch, and suppose every output set
`C union C'` of the two satisfies `kappa(C union C', S) >= kappa` for the
truth `S`. If

    n kappa >= t ln 2 + ln(M + M'),

then the selector outputs `S` up to rotation with error at most `2^-t`.
Its work is `O(nL)` for the two stages plus `O((M+M') n L)` for the
selector.

*Proof.* With probability at least `1 - 2^-t/3 - 2^-t/3` the truth is in
the list. Condition on that. For a competitor `T`, the Neyman-Pearson
bound gives `P_S[L_T >= L_S] <= exp(-n KL(q_S||q_T))`; a union bound over at
most `M + M'` competitors gives error at most
`(M+M') exp(-n kappa) <= 2^-t` by the display. ∎

**Remark 3.5** (selector work). The selector's `O((M+M') n L)` term is
`O(nL)` only when `M + M' = O(1)` or the likelihood test is localized to
the coordinates where candidates differ. For the m-sequence family of §4
the list is a singleton, so the selector is vacuous. For the general band
this is interface condition (W) of §7.

## 4. Stage 1: window separation, clustering, and the m-sequence family

**Definition 4.1** (window separation). For `rho in (0,1]`, the truth `S`
satisfies `WinSep(rho)` if

    for all x in Z_h and all d in Z_h \ {0}:
        Hamming(W_x, W_{x+d}) >= rho L.

`WinSep` is exactly the statement that distinct windows are separated in
Hamming distance.

**Lemma 4.2** (m-sequence separation; proved here). Let `q >= 4`,
`h = 2^q - 1`, `L` with `(h+1)/2 < L <= h`, and let `S[x] = Tr(alpha^x)`
be the binary m-sequence embedded in DNA. Then

    WinSep(rho)  holds with  rho L = L - (h-1)/2,

i.e. `rho = 1 - (h-1)/(2L)`, increasing in `L`. For the near-full band
`5h < 6L` (i.e. `L > 5h/6`) it gives `rho > 2/5`; for the band family
`L = floor(5h/6)` it gives `rho >= 2/5 - 1/L`, i.e.
`Hamming(W_x, W_{x+d}) >= 2L/5 - 1` for `d != 0` (checked exactly in the
verifier).

*Proof.* Distinct rotations of an m-sequence differ in exactly
`2^{q-1} = (h+1)/2` positions (the trace of a nonzero field element is one
on half of `GF(2^q)`), so all `(L-1)`-mers are distinct because
`L - 1 > h - 2^{q-1}`. For `d != 0` and `z = x + i`,
`S[z] + S[z+d] = Tr(alpha^z (1 + alpha^d)) = Tr(alpha^{z + e(d)}) = S[z+e(d)]`
for the unique `e(d)` with `alpha^{e(d)} = 1 + alpha^d` (nonzero because
`alpha^d != 1` in characteristic two). Hence
`Hamming(W_x, W_{x+d}) = wt_L(x + e(d))`, the weight of the length-`L`
window of `S` at `x + e(d)`. The total weight of `S` is `2^{q-1}`, so a
window of length `L` has weight at least `L - (h - 2^{q-1}) = L - (h-1)/2`.
∎

**Lemma 4.3** (clustering; sketch with exact constants). Let `L >= L0` be
an absolute constant, let `S` satisfy
`Hamming(W_x, W_{x+d}) >= 2L/5 - 1` for all `d != 0`, let `h < K`, and
let `n >= G B^4 t / L`. Put `m = min(floor(n/U), K * ceil(20 L t))` and
run leader clustering on the first `m` reads: process the reads in order,
keep at most `U` clusters with consensus representatives (abstaining if
the cap is exceeded), assign a read to the cluster maximizing the read
likelihood of its representative (cost `O(U L)` per read and
`m U L <= nL` since `m <= n/U`, by Lemma 2.3), and update the
representative by
per-position majority. Then, in the intended analysis, with probability
at least `1 - 2^-t/6` every consensus representative equals its window
and the representative set is exactly the window set. This lemma is a
**sketch**: the first-seed and outlier details are not written out, and
Theorem 4.6 is conditional on it.

*Sketch.* The expected reads per start are at least `L t`: in the
uncapped case `m/h >= n/(Uh) >= G^{1/4} h^2 t / L >= G^{1/4} (6/5)^2 L t`
by Lemma 2.2 and `h >= 6L/5`, and in the capped case
`m/h >= K * 20 L t / h >= 20 L t` since `h < K`; a Chernoff bound per
start then gives at least `L t` reads per start except with probability
`exp(-c L t)`. Three concentration facts, with
`kl = KL(F_a||F_b) = (14/15) ln 57` for `a != b`:

1. a read from window `W_x` versus a representative at Hamming distance
   `A` from `W_x` has log-likelihood-ratio mean `kl A` and one-coordinate
   variance at most `2.1`, so Bernstein gives error at most
   `exp(-2.13 A)` for the test "belongs to the representative";
2. two noisy reads of the same window have mean distance `0.0967 L`, so
   the first comparison in a cluster has exponent at least `0.12 L`
   (the verifier computes `0.157 L` and checks it exceeds `ln(2h) + 1`
   also at `h = K`, where `ln(2h) <= 0.027 L + ln L + ln 2`);
3. a consensus of `c` reads of one window has per-position error at most
   `exp(-0.83 c)`, and `c >= L t` gives per-position error
   `exp(-0.83 L t)`, so every consensus over `h` clusters is exact with
   probability `1 - h L exp(-0.83 L t) >= 1 - 2^-t/12` for `L >= L0`.

On the good path there are at most `h < K` clusters, so at most `m K`
comparisons matter for the clustering event, with
`ln(mK) <= 2 ln K + ln(20 L t) <= 0.107 L + O(ln L + ln t)` using
`h < K <= L V^{L/2}` and `ln V < 0.0531`; the assignment exponent
`2.13 A >= 2.13 (2L/5 - 1) = 0.85 L - O(1)` and the first-comparison
exponent `0.12 L` dominate this for `L >= L0`. The remaining
`1 - 2^-t/6` is the sum of the three failure probabilities. ∎

**Lemma 4.4** (spectrum and traversal; proved here). Suppose every window
of `S` appears once and exactly one read per start is clustered, with
exact consensus. Then the estimated window multiset equals the true
`L`-spectrum of `S`. If in addition all `(L-1)`-mers of `S` are distinct,
the `L`-spectrum graph is one directed cycle and its Euler circuit is
unique up to rotation: it spells `S`.

*Proof.* The cluster of start `x` contributes `W_x` once; cluster sizes
divided by `m/h` give the multiplicities. Each `(L-1)`-mer is one vertex,
each `L`-window one edge; distinct `(L-1)`-mers and distinct `L`-windows
give out-degree and in-degree one, hence one directed cycle. A directed
cycle has a unique Euler circuit up to rotation. ∎

**Lemma 4.5** (multiplicity selection; proved here). In the setting of
Lemma 4.3 (so the clusters are exact and `size_w ~ Multinomial(m; 1/h)`
under the m-sequence), the generalized likelihood-ratio test

    accept (h', r) with r_w >= 0 integers, sum r_w = h',
    if  KL(r/h' || 1/h) := sum_w (r_w/h') ln( (r_w/h') / (1/h) )
        <= eta0 := (t ln 2 + ln h + 3)/m

returns the true `(h, m)` whenever `m/(2h) >= eta0 + 1/(2h^2)`, and its
failure probability under the truth is at most `2^-t`. Hence `m/(2h) >=
0.3 G t h^2/L >= 32 t h/L` (with `G = 64`, `h >= 6L/5`) suffices, and the
true multiplicity vector is the unique minimizer.

*Proof.* Sanov: for any set `A` of probability vectors,
`P[p_hat in A] <= (m+1)^4 exp(-m inf_A KL(·||uniform))`. With
`eta0 = (t ln2 + ln h + 3)/m >= (t ln2 + 4 ln(m+1))/m`, the null failure is
at most `2^-t`. Power: for `r != m` with `sum r = h'`, either `h' != h`,
and then some coordinate differs by at least one, or `h' = h` and some
coordinate differs; in both cases `KL(r/h'||1/h) >= 1/(2h) - 1/(2h^2)`
(the exact Taylor expansion of `KL((1+u)/h || 1/h)` around `u = 0` with
`u >= -1` and `|u| >= 1/h`). Therefore `m/(2h) >= t ln2 + ln h + 3 + m/(2h^2)`
separates. Since `m/h >= G t h^2/L` by Lemma 2.2 and `h >= 6L/5`,
`m/(2h) >= 0.3 G t h^2/L`. ∎

**Theorem 4.6** (Stage 1 for the m-sequence family; proved here from
Lemmas 4.2, 4.4, 4.5 and the sketched Lemma 4.3). Let `q >= 4`,
`h = 2^q - 1`, `L = floor(5h/6)` (band) or
`5h < 6L <= 6h` (near-full), and let `S` be the m-sequence. Let
`n >= G B^4 t / L` with `B >= h`, `H = h` and all `m_w = 1`. Then the
candidate generator of Lemma 4.3 outputs the singleton `{S}` with
probability at least `1 - 2^-t/3`, in `O(nL)` work. Consequently the
m-sequence family is covered end-to-end by Stage 1 alone, with no selector
and no Stage 2.

*Proof.* By Lemma 4.2, the separation
`Hamming >= 2L/5 - 1` holds; the sketched Lemma 4.3 gives exact
consensuses and the window set; Lemma 4.5 gives `m_w = 1` for all `w`
because `size_w H/m` is concentrated at `1`; then the candidate lengths
`h'` must satisfy `h' m_w / h in Z` for all `w`, i.e. `h'` is a multiple of
`h`. For `h' = c h` the spectrum graph is the `c`-fold cover of a single
cycle, whose unique Euler circuit spells `S^c` (Lemma 4.4), which is not
primitive for `c >= 2`; primitivity is checkable in `O(h')` time and the
candidate is discarded. For `h' = h` the output is `S`. ∎

## 5. Stage 2: the approximate-period structure

**Definition 5.1** (close-start set). For a radius `r`, let
`Close_r(x) = {s : Hamming(W_x, W_s) < r}`.

The accepted branches that handle close starts are:

* **(C)** [filtered-spectrum-506.md](filtered-spectrum-506.md) §1: for
  `a = ceil(sqrt((Q+32) L b))`, `|Close_{12(Q+1)a}(x)| <= Q` for every `x`.
  Under (C) the filtered-spectrum estimator recovers `S` from
  `O_Q(L^3 t)` reads at `B > L` with `O_Q(nL)` work (imported, unaudited).
* **(A)** [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md):
  the close starts lie in a subgroup of order at most `Q` and are
  separated outside it. Under (A) the branch outputs a candidate list
  containing `S` from `O_Q(L^3 t)` reads with `O_Q(nL)` work (imported,
  audited as a candidate list).

**Lemma 5.2** (failure of separation gives close starts; proved here). If
`WinSep(rho)` fails, then some `x` has `|Close_{rho L}(x)| >= 2`. If
`rho L <= 12(Q+1)a` and `|Close_{rho L}(x)| > Q` for some `x`, then (C)
fails.

*Proof.* Immediate from the definitions: a violating pair `x, x+d` gives
`x + d in Close_{rho L}(x)`. ∎

**Lemma 5.3** (exact periodicity is excluded; proved here). A benchmark
truth is primitive, so it has no period `p` with `0 < p < h`; in
particular `Close_r(x)` is never the full circle for `r = 0`.

**Remark 5.4** (the residual class). Lemma 5.2 does not prove
`not WinSep => (C) or (A)`: a violating pair only gives two close starts.
The residual class is

    R = { S : not WinSep(rho), not (C), not (A) },

and it is open whether `R` is empty on the band or is covered by another
branch. Stage 2 as stated covers `(C) union (A)`, and Stage 1 covers
`WinSep`, so the architecture covers `WinSep union (C) union (A)` and the
rest is open.

## 6. Stage 3: separation and the selector

**Lemma 6.1** (conditional degree-one separation). Let `S`, `T` be
circular words of lengths `h, h' <= B` with letter compositions
`pi`, `pi'` and `pi != pi'`. For `u` with `sum_a u_a = 0` let
`f_u(Y) = sum_{i=1}^L u(Y_i)`. Assume the two displayed inputs:

    (MIX)  Var_{q_S}(f_u), Var_{q_T}(f_u) <= C_mix L ||u||_inf^2
           for all such u;
    (CR)   KL(q_S||q_T) >= (E_S f_u - E_T f_u)^2 /
                     (2 max{Var_S f_u, Var_T f_u})  for all such u.

Then `KL(q_S||q_T) >= c L / B^4` with `c = (14/15)^2/(8 C_mix)`.

*Proof of the implication.* For any `u`, the mean of `f_u` under `q_S` is
`L (K pi) . u` and under `q_T` it is `L (K pi') . u`, because each read
position is a uniform genome position passed through the channel. By (CR)
and (MIX),

    KL(q_S||q_T) >= (L (K(pi-pi')).u)^2 / (2 C_mix L ||u||_inf^2)
                  = L ((K delta).u)^2 / (2 C_mix ||u||_inf^2).

Taking `u = K delta / ||K delta||_inf` (so `||u||_inf = 1` and
`(K delta).u = ||K delta||_2^2/||K delta||_inf >= ||K delta||_2 >=
||K delta||_1/2`):

    KL >= L ||K delta||_1^2 / (8 C_mix).

Next `||K delta||_1 >= (14/15) ||delta||_2 >= (14/15) ||delta||_1/2`
(smallest singular value of `K` on the complement of constants is
`14/15`; four coordinates), and `||pi - pi'||_1 >= 2/(h h')` because the
coordinates are rationals with denominator `h h'` and `pi != pi'`. Hence

    KL >= L (14/15)^2 ||delta||_1^2 / (32 C_mix)
        >= L/B^4 * (14/15)^2/(8 C_mix). ∎

(CR) is a Chapman-Robbins-type second-order bound. It is **assumed**, not
proved here: the naive forms with `Var_P` or `Var_Q` alone are false (for
Bernoulli laws with `p = 0.99`, `q = 0.5` and `f` the indicator, the
`Var_P` form overstates `KL` by an order of magnitude), and no proof of
the `max`-variance form for read laws is supplied. (CR) is open lemma
(O1'') in §7. (MIX) for m-sequence laws is proved in Lemma 6.2; (MIX)
for arbitrary competitor laws remains part of (O1'').

**Lemma 6.2** ((MIX) for m-sequences; proved here). For the binary
m-sequence `S` of period `h`, any `L <= h` and any `u` with
`sum_a u_a = 0`, write `g(a) = (14/15) u_a`,
`V(u) = sum_a pi_a Var_{F_a}(u)` and
`rho_d = E_x[g(S[x]) g(S[x+d])] - (E_pi g)^2` for `d in Z_h`. Then
`rho_d = -rho_0/(h-1)` for every `d != 0`, and

    Var_{q_S}(f_u) = L V(u) + L rho_0 (h-L)/(h-1)   (exactly).

In particular `(MIX)` holds with `C_mix = 2` for every `L <= h`.

*Proof.* Conditional on the window (the start `x`), the read positions
are independent, so the law of total variance gives, with
`mu_x = sum_{i=0}^{L-1} g(S[x+i])`,

    Var(f_u) = E_x[ sum_i Var_{F_{S[x+i]}}(u) ] + Var_x(mu_x)
             = L V(u) + sum_{i,j} rho_{j-i},

where `rho` is indexed by `Z_h` (the start is uniform on `Z_h`, so
`Cov_x(g(S[x+i]), g(S[x+j])) = rho_{j-i mod h}`, and each marginal of a
window position is `pi`). Write `g(S[x]) = g_0 + (g_1-g_0) s[x]` with
`s` the binary m-sequence. For `d != 0`, `#{(x) : s[x]=s[x+d]=1} = 2^{q-2}`
(two-level autocorrelation: `s[x] + s[x+d]` is a shift of `s`), so
`E_x[g(S[x])g(S[x+d])]` is the same for every `d != 0`, i.e. `rho_d` is
constant on `Z_h \ {0}`. Also `sum_{d in Z_h} rho_d = 0`, since
`sum_d E_x[g(S[x])g(S[x+d])] = E_x[g(S[x])] * sum_d g = h (E_pi g)^2`.
Hence `rho_d = -rho_0/(h-1)` for `d != 0`. Now

    sum_{i,j} rho_{j-i}
      = L rho_0 + sum_{d=1}^{L-1} (L-d) (rho_d + rho_{-d})
      = L rho_0 - 2 rho_0/(h-1) * L(L-1)/2
      = L rho_0 (h-L)/(h-1).

Finally `V(u) <= ||u||_inf^2` (a variance is at most the second moment)
and `rho_0 = Var_pi(g) <= E_pi[g^2] <= (14/15)^2 ||u||_inf^2 <=
||u||_inf^2`, so `Var(f_u) <= L ||u||_inf^2 (1 + (h-L)/(h-1)) <=
2 L ||u||_inf^2`. ∎

**Remark 6.4** (the hard case). If `pi = pi'` the degree-one term vanishes.
This is exactly the "proportional-composition survivor" case of
`nstar-scale-506.md` (branch `research/506-s49-nstar-20261211`) §4.4, and
the needed statement is
conjecture (ii) there:

    (O1)  KL(q_S||q_T) >= c L / B^4  for all primitive S, T with
          pi_S = pi_T, |S|,|T| <= B, S not a rotation of T.

The one-C adjacent pair has `KL = L v5/(2h^4) + o(L/h^4)` with
`v5 = 45472/855`, so the order `L/B^4` in (O1) is the best possible. The
m-sequence case of (O1) is partially resolved: if the `L`-spectrum of `T`
is proportional to that of an m-sequence `S`, then `T` is non-primitive
(Theorem 4.6), so the exactly indistinguishable competitors are excluded
by the primitivity promise; what remains is the quantitative gap.

**Remark 6.5** (what the factor `L` buys, and the `ln M` limit). With
`kappa = c L/B^4` from Lemma 6.1 (`c = 49/900` at `C_mix = 2`), Theorem
3.4 needs `n >= (t ln 2 + ln M) B^4/(c L)`. At `n = mult * B^4 t / L` the
required multiple is `mult >= (t ln 2 + ln M)/(c t)`: for `M = 1` this is
`ln 2 / c = 12.73`, independent of `t`; but at fixed `t` it grows like
`(ln M)/(c t)`, unbounded in `B` if `M` grows with `B` (checked in the
verifier: at `L = 200`, `M = K`, `t = 3` the multiple is `77.7`). So the
naive union bound over a growing candidate list is **not** competitive.
A competitive selector needs either `ln M = O(t)`, or a refinement that
only unions over the few competitors actually at distance
`Theta(L/B^4)` (adjacent lengths, by the degree-one analysis), with
farther competitors charged their larger separation. That refinement is
part of open lemma (O3). For the m-sequence family `M = 1` and no
selector is used at all (Theorem 4.6).

## 7. What is proved, and the exact open lemmas

Proved in this note: Lemmas 2.2, 2.3, 4.2, 4.4, 4.5, 5.2, 5.3, 6.2 and
Theorem 3.4. Conditional on the sketched Lemma 4.3: Theorem 4.6.
Conditional: Lemma 6.1 (the implication
from (MIX)+(CR), with (MIX) supplied by Lemma 6.2 for m-sequences and
(CR) assumed). Sketched with exact constants: Lemma 4.3. Imported: (C)
and (A) branches of §5.

Open, with exact statements:

* **(O1) separation at equal composition.** The display of Remark 6.4.
  This is conjecture (ii) of the `N*` note; it is the only missing input
  for Stage 3 on composition-matched candidates.
* **(O1'') the second-order step and (MIX) for general competitors.**
  Prove (CR) of Lemma 6.1 for read laws (or a corrected form with an
  explicit constant), and prove (MIX) with `C_mix = O(1)` for arbitrary
  primitive competitor laws `q_T`. Lemma 6.2 proves (MIX) for
  m-sequences with the exact identity
  `Var = L V(u) + L rho_0 (h-L)/(h-1)`; for general truths the
  autocorrelation sum `sum_{i,j} rho_{j-i}` can be as large as
  `Theta(L^2)` (approximately periodic truths), which is exactly the
  residual class `R`.
* **(O2) Stage 1 in the residual class.** Cover `R` of Remark 5.4, or
  prove `R` is empty on the band.
* **(O3) selector sample count and work for a growing list.** Either
  show `ln M = O(t)` for the Stage-1 lists, or union only over
  near competitors at separation `Theta(L/B^4)` (Remark 6.5); and keep
  the selector at `O(nL)` work with `M` growing with `U`, by localizing
  the likelihood test to the coordinates where candidates differ
  (interface (W) of Remark 3.5).
* **(O4) candidate enumeration.** For a general truth the number of
  Eulerian circuits of the estimated spectrum can exceed `U`; the
  m-sequence case is a single cycle (Theorem 4.6), the general case is
  open.

The general-band theorem is therefore **conditional**: if (O1), (O1''),
(O2), (O3) and (O4) hold, then Theorems 3.4 and 4.6 and the branches of
§5 give a length-blind `O(nL)` estimator with `N_A <= C N*` on the whole
band and near-full band. For the m-sequence family the estimate is
unconditional (Theorem 4.6, up to the sketched Lemma 4.3) and needs no
selector.

## 8. Verifier

`python3 docs/research/verify_506_three_stage.py` checks, exactly:

1. band arithmetic for `L = 2..200`: `6L/5 <= K`, band emptiness for
   `L = 2..8`, disjointness of the band from the near-full band;
2. the ceiling arithmetic: `U^4 t <= nL`, `U >= B` whenever
   `n >= G B^4 t / L`, `U^4 <= nL`, and the `O(U^4 L)` versus `O(nL)`
   comparison at `L <= G t` and at an explicit pair with `L > G t`;
3. the m-sequence family for `q = 4..10`: shift-and-add, the window weight
   bounds, `WinSep(2/5)`, band and near-full membership, distinct
   `(L-1)`-mers, the single directed cycle and the unique Euler circuit;
4. the spectrum-cover argument: for `c = 2, 3`, `S^c` has the `c`-fold
   spectrum and is not primitive;
5. the separation constants: `kl = (14/15) ln 57`, the Chernoff constant
   of `F_a` versus `F_b`, the Bernstein exponents of §4, and the
   comparison with `ln n`;
6. the m-sequence autocorrelation identity
   `rho_d = -rho_0/(h-1)` and `Var = L V(u) + L rho_0 (h-L)/(h-1)`, hence
   `C_mix <= 2`, for random zero-sum `u` at `q = 4..7`;
7. the selector arithmetic `n kappa >= t ln 2 + ln M` at
   `kappa = (49/900) L/B^4`: multiple `12.73` at `M = 1`, `t = 3`, and
   `77.7` at `M = K(200)`, `t = 3` (the growing-`M` penalty of
   Remark 6.5).

Recorded output:

    band: band_arithmetic=199;band_empty_L=2..8;band_nonempty_from_L=9
    ceiling: ceiling_cases=84;U4_affordable=1;U4L_only_if_L_le_Gt=1
    m-sequence: m_sequence_family=7;shift_add=1;WinSep_2over5=1;single_cycle=1
    proportional: proportional_cases=6;c_fold_spectrum=1;non_primitive=1
    constants: kl=3.774;chernoff=1.255;min_exponent_margin=160.0
    autocorrelation: autocorrelation_cases=12;rho_d=-rho_0/(h-1);Var=LV+L*rho0*(h-L)/(h-1);Cmix_le_2
    selector: kappa_ratio=0.0544;mult_M1_t3=12.73;mult_MU_t3=77.7
    multiplicity: sanov_multiplicity_margin=1
    OK: three-stage middle-band checks passed

The verifier does not check the analytical proofs, the infinite family, the
clustering induction, or the minimax statements.

## Ledger

* **Question.** In the band `6L/5 <= h < K` (and the near-full band), is
  there a length-blind three-stage `O(nL)` estimator at `O(B^4 t/L)` reads:
  candidate list, approximate-period branch, selector?
* **Result.** (i) The budget ceiling `U = floor((nL/(Gt))^{1/4})` satisfies
  `U >= h` in the competitive regime, so `O(U^4)` work is affordable and a
  representative scan over `floor(n/U)` reads is exactly at budget;
  `O(U^4 L)` work is not affordable in general. (ii) A three-stage
  architecture with a composition theorem: candidate generator plus AP
  branch plus likelihood selector, at `n kappa >= t ln 2 + ln M` reads.
  (iii) Stage 1 is proved for the m-sequence family in the band and the
  near-full band: window separation `2/5` from shift-and-add, exact
  clustering, unit multiplicities, single-cycle traversal, so the list is
  the singleton `{S}` and no selector is needed. (iv) Conditional
  degree-one separation `KL >= (49/900) L/B^4` for
  composition-mismatched candidates, from (MIX)+(CR), with (MIX) proved
  for m-sequences (`C_mix <= 2`). (v) The remaining inputs are stated
  exactly: (O1) equal-composition separation (conjecture (ii) of the
  `N*` note), (O1'') the (CR) second-order step and (MIX) for general
  competitors, (O2) the residual class `R`, (O3) selector sample count
  and work for a growing list, (O4) candidate enumeration.
* **Epistemic class.** Unreviewed analytical note with exact finite
  checks; Stage 1 for m-sequences is proved from a sketched clustering
  lemma; the general-band theorem is conditional; no Lean, no minimax
  theorem, no completed milestone.
* **Assumptions.** The #506 benchmark and scope lock; exactly
  `eps = 1/20`; `t >= 3`; `G >= 1` and `L >= L0` absolute constants;
  `B >= h`; the imported (C) and (A) branches at their stated scopes.
* **Evidence.** `verify_506_three_stage.py`; the middle-band note at
  `c0ae234`; the coverage map at `c2a7d91`; the selector note at `6aa137d`;
  the `N*` note at `847c9bd`; the near-full notes on `main`.
* **Failed approaches.** Hamming-threshold clustering: the exponent
  `0.058 L` is below `ln n <= 0.107 L + O(log)`, so it does not close;
  the full-letter likelihood ratio is needed. Pairwise clustering of
  `U^2` reads: `U^4 L` work exceeds the budget. The count-statistic
  separation loses its `L` factor for periodic truths. The exact-spectrum
  candidate enumeration can be exponential in general.
* **Recommended next packet.** Prove (O1) for m-sequence-like truths by
  a second-order expansion, or find a same-composition pair with
  `KL = o(L/B^4)`; and cover the residual class `R` of the band.
* **Branch and commit.** `research/506-s49-midband2-20261211`; the note and
  verifier are committed on that branch.
