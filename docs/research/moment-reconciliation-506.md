# Moment-deck and rare-heavy reconciliation at exactly 5% (#506)

**Status.** Independently audited reconciliation record, 2026-12-11. This is an analytical
research note for issue #506, milestone 2, at exactly `eps = 1/20` symmetric
substitution noise. It contains **no Lean formalization**, **no uniform
minimax theorem**, **no length selector**, and **no completed milestone**.
It reconciles two session-45 discovery reports with their independent audit,
keeps only the claims that survive, and marks every unproved sketch as a
sketch. Milestone 2 remains open.

Companion bounded verifier:
[`verify_506_moment_reconcile.py`](verify_506_moment_reconcile.py)
(Python standard library only; independent of both session-45 verifiers;
run from the repository root; ends `OK`).

## 0. Inputs, method, and status labels

Reconciled inputs:

- Session-45 `moment-deck-report.md`: adaptive exact deck reconstruction from
  degree `<= 6` queries at a known proposed length `h`, plus length-scanning
  cost (managed agent Muse Ember 1.1 Free).
- Session-45 `rare-heavy-report.md`: proposed weakenings of the bounded
  close-start count `(C*)` in the all-length rare filter (managed agent).
- Session-46 `auditmoment-report.md`: independent audit of both reports
  (managed agent SubQ).
- Repository sources: [`single-placement-moments-506.md`](single-placement-moments-506.md)
  (§§1–4), [`sparse-offset-obstruction-506.md`](sparse-offset-obstruction-506.md)
  §1, [`filtered-all-lengths-506.md`](filtered-all-lengths-506.md) (the note
  the rare-heavy report critiques), and
  [`joint-input-linear-goal-506.md`](joint-input-linear-goal-506.md)
  (controlling plan).

Method: both session-45 verifiers were rerun unchanged; the priority claims
were re-derived independently by a checker that imports neither verifier;
the audit's corrections were checked one by one; the rare-heavy claims were
re-read against the source note they critique. No existing repository note
was modified by this reconciliation.

Status labels used below:

- **proved**: a mathematical argument is written out (possibly relying on a
  separately audited lemma, which is cited).
- **verified finite**: an exact bounded computation; evidence, not generality.
- **arithmetic**: a cost or constant computation, not a lower bound.
- **sketch**: a plausible argument with stated gaps; **not a result**.
- **open**: no proof and no refutation.
- **unaudited**: no independent check exists.

## 1. Bottom line

Two session-45 findings are dependable and are kept in corrected form:

1. **The m-sequence counterexample.** For `h = 127` and
   `S[x] = Tr(alpha^x)` over `GF(128)`, the 5+1 unique-marker anchor
   hypothesis (`H-anchor`) is false: no pattern on five distinct offsets has
   count 1, for any five offsets. The word is primitive and has a singleton
   length-`L` spectrum for every `L` with `5h < 6L`. Corrected wording: the
   five-offset pattern counts are **never 1 or 2** (positive counts are `>= 3`); they are exactly
   3 or 4 when the five offset functionals are independent, in particular for
   arithmetic-progression offsets. Six-offset unique markers do exist; only
   their one-lag extension at degree 6 fails. This does **not** rule out all
   adaptive degree-6 algorithms.
2. **The exact-oracle `Omega(h)` lower bound.** In the exact clean
   query model E (arbitrary functions, at most six distinct offsets), any
   randomized algorithm correct with probability `>= 7/8` on all primitive
   singleton-spectrum near-full-band words at known `h` makes `Omega(h)`
   queries. The proof is sound; the distance-set bookkeeping is corrected to
   the half-range form `|D(T) ∩ [1,(h-1)/2]| <= 15` (as a signed subset of
   `Z_h`, `|D(T)| <= 30`). This is a bound on individual exact queries, not on
   raw-read algorithms, batched computation, or the minimax sample
   requirement.

The conditional `O(h)` anchor, the finite collision tables, and the
length-scanning accounting are kept with their scopes corrected. The
rare-heavy packet contributes one sound counterexample to a specific pilot
design (`V-D` pair-threshold saturation) and one free combinatorial step
(the empty-band argument survives `V-D`), but it produces **no algorithm**:
its band population, pattern-degree claim, two repair directions, and
coverage gap are **sketches or open**. Section 5.5 gives an analytical
proof of the proposed window-multiplicity bound.

## 2. The m-sequence counterexample

### 2.1 Setting

`h = 127` (prime), `alpha` a primitive element of `GF(128)` with
`GF(2)[x]/(x^7 + x^3 + 1)` (in the verifier `alpha = 2`), and
`S[x] = Tr(alpha^x) ∈ {0,1}`, embedded as two DNA letters. `S` is a binary
m-sequence of period 127.

### 2.2 What is proved

**(a) `S` is primitive.** The m-sequence has period 127, so no nonzero
rotation equals `S`.

**(b) Two-level autocorrelation.** For every nonzero shift `d`,
`#{x : S[x] = S[x+d]} = 63`, hence the Hamming distance between any two
distinct rotations is 64.

**(c) Singleton length-`L` spectrum for every `L` with `5h < 6L`.** Here
`5h < 6L` means `L >= 106`, so `L-1 >= 105 > 63`. If two `(L-1)`-mers at
distinct starts were equal, the corresponding rotations would agree on all
`L-1 >= 105` consecutive positions, contradicting (b). Hence all
`(L-1)`-mers are distinct. The de Bruijn multigraph of the length-`L`
spectrum then has each `(L-1)`-mer as a vertex exactly once, with out-degree
1 and in-degree 1 (each vertex has one successor and one predecessor in
`S`), so it is one simple directed cycle of 127 edges. Every Euler circuit
of a single directed cycle is forced, hence the only word with that spectrum
up to rotation is `S`. This counts non-primitive competitors as well, which
matches the Lean `spectrumFibreCard` definition.

**(d) No five-offset pattern has count 1.** Fix five distinct offsets
`t_1,...,t_5`. The pattern map

    y  |->  (Tr(alpha^{t_1} y), ..., Tr(alpha^{t_5} y))

on `GF(128)` is `GF(2)`-linear of rank `r <= 5`. Its nonempty fibres have size
`2^{7-r}`. Starts `x ∈ Z_127` correspond bijectively to `y = alpha^x` in
`GF(128)^*`. The zero pattern's fibre loses `y = 0`, so its count is
`2^{7-r} - 1 >= 3`; every nonzero pattern in the image has a fibre avoiding `y = 0`,
so its count is `2^{7-r} >= 4`; patterns outside the image have count zero.
Hence every positive five-offset pattern count is at least 3: **never 1 or 2**. If `r = 5` the counts are exactly 3 (zero pattern) or
4 (nonzero patterns).

For arithmetic-progression offsets `{0,s,2s,3s,4s}` with nonzero step modulo 127 the rank is 5: a
nontrivial dependence would give `sum c_i alpha^{is} = 0`, a nonzero
polynomial in `alpha^s` of degree at most 4, contradicting that `alpha^s`
has degree 7 over `GF(2)`. So AP offsets always have counts `{3,4}`.

### 2.3 Corrections to the session-45 wording

1. **"Every pattern count is 3 or 4" is false for arbitrary five
   offsets.** When the functionals are dependent, positive counts are larger and unattained patterns have count zero. The
   verifier confirms the rank-4 example `T = {0,1,7,2,3}`: counts are
   `{7,8}` and the zero pattern has count 7. The correct statement is
   "never 1 or 2; exactly 3 or 4 at full rank, in particular for AP
   offsets". Note: the audit's prose justifies the rank-4 example with
   `1 + alpha + alpha^7 = 0`; the actual dependency is
   `1 + alpha^3 + alpha^7 = 0` (verified). The rank and the counts are
   correct.
2. **"The anchor route cannot be the uniform exact algorithm" overstates
   what is proved.** The proof rules out the 5+1 unique-marker anchor. The
   consecutive six-offset zero pattern has count 1 (verified), so
   six-offset unique markers exist; what fails is extending one by a lag,
   which needs seven offsets. Whether another adaptive degree-6 scheme
   (for example stitching several six-offset unique markers) reconstructs
   this word is not addressed. Correct statement: **the 5+1 unique-marker
   anchor cannot be uniform**; the counterexample does not rule out all
   degree-6 adaptive algorithms.
3. **Fourier parenthetical.** The claim that three unit 127th roots cannot
   sum to zero is a characteristic-0 statement: over `C` it would force an
   equilateral triangle, impossible since `3` does not divide `127`. The
   phrase "impossible mod 127" is wrong: over `GF(2^7)` the equation
   `1 + u + v = 0` has many solutions. The remark belongs to the blind
   deconvolution alternative (L3'), which is open anyway.
4. The primality of 127 is used only for the cube-root argument; the rest
   uses the field structure.

### 2.4 Scope

This is a structural counterexample to a fixed family of anchor shapes
(five AP offsets plus one lag), at rotation distance 64 from the truth.
It shows that fixed/AP five-offset marker shapes are insufficient and that
separators must depend on the candidate structure. It does not bound
adaptive algorithms in general, does not give a lower bound, and does not
close milestone 2. The blind-deconvolution alternative (recover the
occurrence set `X` and `S` from lag joint counts for pattern multiplicity
`c >= 3`) is **open**.

## 3. Exact-oracle `Omega(h)` lower bound at known `h`

### 3.1 Two exact-oracle models

- **Model E (arbitrary functions, at most six positions).** A query gives
  distinct offsets `t_1,...,t_r` (`r <= 6`) and functions `g_i` on DNA and
  returns `sum_x prod_i g_i(S[x+t_i])` exactly. This is the model of
  [`sparse-offset-obstruction-506.md`](sparse-offset-obstruction-506.md) §1
  (there the genome length is written `L`; here it is `h`).
- **Model A (audited scalar powers).** `g_i(a) = a^{e_i}` for the encoding
  `f(a) ∈ {1,2,3,4}` and `sum e_i <= 6`, as in
  [`single-placement-moments-506.md`](single-placement-moments-506.md) §1.

Model A is a restriction of model E, so an E lower bound applies to A.

### 3.2 Proposition and proof

**Proposition.** In model E, any randomized exact-oracle algorithm that is
correct with probability `>= 7/8` on every primitive singleton-spectrum
word of length `h` in the near-full band `5h < 6L` makes `Q = Omega(h)`
queries in the worst case.

*Proof.* For `1 <= d < h/2` let `S_d` have `C` at `0,d` and `A` elsewhere.
Each `S_d` is primitive: a stabilizer of the two-element defect set would
force the shift `d` with `2d ≡ 0 (mod h)`, impossible for `0 < d < h/2`.
Each `S_d` is a singleton own-length spectrum in the near-full band; this is
the audited general proof of
[`single-placement-moments-506.md`](single-placement-moments-506.md) §4
(letter counts force exactly two `C`s, and a window containing both defects
fixes the gap `d`).

Fix a query with distinct offsets `T` and write
`g_i(S_d[x+t_i]) = a_i + b_i 1[x+t_i ∈ {0,d}]` with `a_i = g_i(A)` and
`b_i = g_i(C) - g_i(A)`. Expand the product. Terms with zero indicators
contribute `h`; terms with one indicator contribute `2`; terms with three
or more indicators vanish (there are only two defects); terms with exactly
two indicators contribute only when the two offsets are at cyclic distance
`d`, i.e. when `d ≡ ±(t_i - t_j)`. All coefficients are independent of `d`.

Hence for every query the answer is one common generic value for all `d`
outside `D(T) = {±(t_i - t_j)}`, the set of pair distances. As a subset of
`Z_h`, `|D(T)| <= 2 binom(6,2) = 30`. The averaging argument only uses
`D(T) ∩ [1,(h-1)/2]`, whose size is at most `binom(6,2) = 15`: for each
unordered pair at most one of `±(t_i - t_j)` lies in the half-range.
(The verifier's explicit six-offset set hits 22 signed values and 11
half-range values.)

Fix the algorithm's coins and follow the generic transcript. Let `U` be
the union of the half-range distance sets of the queried pairs; `|U| <= 15Q`.
Every `d` outside `U` produces the identical transcript and the same output,
so at most `|U| + 1` of the `M = floor((h-1)/2)` spacings can be answered
correctly. Averaging over coins and the uniform prior on `d` and using
success `>= 7/8` gives

    15Q + 1  >=  (7/8) M,

so `Q = Omega(h)`. ∎

### 3.3 Scope and corrections

- The report's `|D(T)| <= 15` should read "`<= 15` in the half-range
  `[1,(h-1)/2]`", or "`<= 30` as a signed subset of `Z_h`". The proof needs
  the half-range count, and that is what is true.
- This **upgrades the imported premise** of
  [`single-placement-moments-506.md`](single-placement-moments-506.md) §4 for
  model E at known `h`; that note itself is unchanged.
- It is a lower bound on individual exact queries only. It does not bound
  raw noisy reads, simultaneous/batched moment computation, Fourier
  functionals that combine many raw moments, length-shared processing, or
  the minimax sample requirement `N*`. It does rule out `O(1)`/`O(log h)`
  adaptive exact-oracle shortcuts.
- The two-defect family is highly ambiguous (nontrivial rotation distances at most 4), yet the
  anchor of §4 solves it easily (the pair pattern `(C,C)` at distance
  `d != h/2` is unique). Ambiguity alone is not the obstruction;
  algebraic repetition is (§2).

## 4. Conditional anchor, length scanning, and finite enumeration

### 4.1 Conditional `O(h)` anchor (proved conditional)

**Lemma G (generalised placement).** Let `u_i : DNA -> {0,1}` be indicators
and `M = K^{-1}` with `M(a,a) = 59/56` and `M(a,b) = -1/56` for `a != b`.
Put `W_i(y) = sum_a u_i(a) M(a,y)`. Then
`E[W_i(Y) | clean = a] = u_i(a)`, `|W_i| <= 59/56`, and for at most six
distinct offsets with a valid placement `j`,
`E[prod_i W_i(Y[j+t_i])] = h^{-1} sum_x prod_i u_i(S[x+t_i])`.

The proof is the same two steps as the audited scalar case (placement plus
factorisation over distinct read coordinates given the latent start). It is
a genuine generalisation but is **not itself independently audited**.

**Hypothesis `H-anchor(S)`.** For some step `s` with
`T_s = {0,s,2s,3s,4s}` of five distinct residues, some pattern on `T_s`
occurs at exactly one start.

**Algorithm Anchor.** Query all `4^5` pattern counts on `T_s` for
`s = 1,2,...` in fixed order until a rounded count 1 appears; then query the
joint count of that pattern and a letter `a` at each other offset `d`
(six offsets). Query count `Q_h <= 1024(h-1) + 4h = O(h)`.

**Theorem (conditional).** Under `H-anchor`, Anchor is correct at the true
`h` whenever all answers are exact. In the noisy model, on the uniform
query event (family size `O(h^2)`), the output is a rotation of `S` with
probability `>= 1 - 2^{-t}`. Known-`h` work:
`m_h Q_h + W_h = O(h^3(t+b_h)) <= O(nL)` whenever `n >= m_h`, since
`L >= 5h/6`. With `Q_h <= 1028h`, the constant is at most
`1028 * 6/5 = 1233.6`, i.e. **`<= 1.234 * 10^3`**, not `1.3 * 10^3`.

The hypothesis is **false in general** by §2. This is a conditional theorem
only; it is not a uniform algorithm.

### 4.2 Length scanning (arithmetic, not a lower bound)

With `Q_h = Theta(h)` and the fixed schedule `m_h = Theta(h^2(t+b_h))`,

    sum_{h in H} m_h Q_h = Theta(L^4 (t+b)),   b = ceil(log2 L),

while an `O(nL)` target at sample scale `n >~ L^3 t` allows `Theta(L^4 t)`.
At constant `t` the ratio `(t+b)/t ~ log L` is unbounded; at `t >= b` the
orders match. This is an **accounting obstruction for the scheme that scans
every proposed `h` with that fixed per-length schedule**, not a lower bound
on length-blind algorithms and not a gap from a true minimax optimum. The
phrase "log-factor obstruction" must carry that qualifier.

### 4.3 Finite enumeration and representative collisions (verified finite)

The companion verifier enumerates binary necklaces at each listed length and
reproduces the session-45 collision-group counts:

| h | classes | primitive | P | P+Tline | P+Split3 | FullSplit |
|--:|--:|--:|--:|--:|--:|--:|
| 12 | 352 | 335 | 125 | 13 | 2 | 0 |
| 14 | 1182 | 1161 | 435 | 37 | 4 | 0 |
| 16 | 4116 | 4080 | 1574 | 118 | 14 | 0 |
| 18 | 14602 | 14532 | 5579 | 321 | 49 | 2 |

The table counts collision groups over all necklaces, including periodic ones.
Inside the singleton class, P+Tline collisions are 13, 37, 118, 319. All
primitive binary words tested are singleton at the smallest admissible
`L = floor(5h/6) + 1`. The check compares complete cyclic spectra over all
necklaces, including periodic alternatives. A matching spectrum cannot
introduce a third letter, so this also checks singleton fibres over the
four-letter alphabet for these binary words. The representative pairs

- P+Tline, `h=12`: `AAAAAABAABAB` vs `AAAAAABABAAB`,
- P+Split3, `h=12`: `AAAABAAABAAB` vs `AAAABAABAAAB`,
- FullSplit, `h=18`: `AAAAAABAAAAABAAAAB` vs `AAAAAABAAAABAAAAAB`
  (C-gaps `(6,5,7)` vs `(5,6,7)`),

all collide under their stated signature families and are **reversal pairs
up to rotation** (verified), not merely reversal pairs. This is finite
evidence inside the promise; the analytic reason for the FullSplit `h=18`
collision (three defects, two-window signatures see only the distance
multiset) is a proof sketch for that family, and the conclusion "fixed
one-lag `O(h)` shapes are insufficient; separators must depend on candidate
structure" is qualitative.

### 4.4 Full-tensor decoder (unaudited, unaffordable under scanning)

The archived rational six-moment decoder is **unaudited** (the session-45
report says so too). Up to translation the full scalar tensor has
`sum_{r<=6} h^{r-1} = Theta(h^5)` entries; under per-query scanning that
costs `Theta(h^7(t+b_h))` against `O(nL) ~ Theta(h^3(t+b_h))` at `n = m_h`,
a factor `Theta(h^4)`. This is an arithmetic comparison, not a theorem that
no batched decoder exists. Batched alternatives still owe an exact rounding/sample and work analysis.
A single fixed-offset triple-correlation slice can be evaluated by convolution,
but the complete triple-correlation tensor has quadratic output size. No
claim is made for a batched decoder.

## 5. Rare-heavy reconciliation

### 5.1 Source fidelity and reproduction

The rare-heavy report audits the all-lengths condition `(C*)` of
[`filtered-all-lengths-506.md`](filtered-all-lengths-506.md):

    for every a0,  #{s : Hamming(W_a0, W_s) < tau_h} <= Q,          (C*)

with `Q >= 1`, `A = Q + 32`, `b_V = ceil(log2 V)`,
`a(V) = ceil(sqrt(A L b_V))`, `tau_h = 24(Q+1) a(32Qh)`, `lambda = 14/15`,
`p0 = 29/300`. The definitions, the guarded pair pilot, the accept level
`1/(4H)`, and the sufficient budgets `L(t + log L)` (for `h = L`) and
`h^3 t` (for `h > L`) match the source note; the report does not strawman
it. Its bounded verifier was rerun unchanged and reproduces the recorded
numbers: family metrics, all-orbit fibres, zero divisible-multiplicity hits
for `h <= 10`, four merged-leaf spurious reciprocal hits (all
`realizable = False`), pilot pair-pass probability `1.000000` for
`L = 2..50`, and the `tau > L` thresholds.

### 5.2 What survives as proved or verified

1. **Pilot saturation under `V-D` (sound, numerically confirmed).** Under
   `V-D(Q)` (at most `Q` distinct close windows per anchor), the pair pilot
   upper bound degrades to `p_H <= alpha_H + eta_H`, where `alpha_H` is the
   pair-close probability at radius `~a(H)` and can be 1. Concrete: `F1`
   with `L = 2` and `Q >= 3` satisfies `V-D(3)` (distinct close windows
   `AA, AC, CA`), but the threshold at `H = L = 2` is
   `p0 L + 2a(L) = 0.193 + 18 > 2 = max Hamming`, so every pair passes with
   probability 1 and the pilot accepts `H* = 2` regardless of `h`, giving
   `U = 16QH* << h` for `h > 16QL`. For general `L`, `F1` pair distances are
   at most 2 while the threshold exceeds the mean by at least
   `2a(L) - 2 lambda^2`, so the pass probability is
   `>= 1 - exp(-2(2a(L)-2lambda^2)^2/L) -> 1`. **Scope:** this shows that no
   pair-threshold pilot of this form localizes `h` under `V-D`; it is not an
   impossibility for all `V-D` algorithms.
2. **Empty band under `V-D` (combinatorial core sound).** At most `Q`
   distinct close windows means at most `Q` distinct close means, so in each
   grid of `Q+1` bands one band is empty. The sample-size consequences are
   correctly separated: endpoint probabilities `<= (Q+1)/h` become `mu_T`,
   inflating all variance proxies.
3. **Family table for in-regime examples (verified finite).** `F1`, `F2`,
   `F3`, and `Block` rows reproduce `close_count = h`,
   `close_mass_max = 1.000` in the small verified examples (where
   `tau > L`), distinct counts `3,4,11,31` (F1 at
   `L=2,3,10,30`), `10,20` (F2), `14,26,12` (F3), `20,40` (Block), and the
   all-orbit fibres. The `Block` row's `close_count = h` needs `tau > L`;
   its `tau < L` branch ("~2tau distinct near the `A^L` anchor") is analytic
   and unverified. The `F3` formula `1+L+d` is stated for `d < L/2`; the
   `L=10, h=100, d=9` example has `d > L/2` and gives 12, not 20. It must be
   dropped or labelled out of regime. The first two `F3` examples (14, 26)
   do match.
4. **Leaf counts (verified).** `F1` has `L+1` leaves in the all-starts
   cluster, `F2` has `L`, `Block` has `2L`. The mechanical guard
   `leaves <= Qcap` triggers a wrong fallback whenever `L > Qcap`.
5. **`(C*)` implications only for adjusted parameters.** `(C*)` gives
   close mass `<= Q/h`, so it implies `V-M(mu)` only when `h >= Q/mu`, and
   `V-Dgrow` only when `K >= Q/L`. For small `L` or fixed `K` the
   implications fail. `F1` violates `V-D(Q)` whenever `L > Q-1` and
   satisfies `V-Dgrow` with `K = 1`; `F2`/`F3` violate every fixed-`Q`
   variant and `V-M(mu < 1)`.

### 5.3 Sketches (not results)

The following are **unproved**. They must not be quoted as results, and any
downstream numerical consequence inherits the condition.

- **Band population under `V-M`/`V-Dgrow` (§5.3).** Claim: for
  `A^{h-t} C^t` the means `p0 L + lambda^2 i + O(lambda a)` populate every
  band at spacing `8a`, so no stable pair exists. The counting core (mass
  bounds do not bound distinct means; the block spectrum populates
  `Theta(Q)` bands) is exact, but the concentration details (uniform
  good-anchor event, Bernstein fluctuation) are not written out.
- **Pattern degree along the fixed-order scan (§5.4).** Claim: block
  windows `C^i A^{L-i}` get pattern degree `i+1`, up to `Theta(L)`, making
  inverse-statistic block sizes exponential in `L`. This is an analytic
  argument; the verifier does not machine-check the fixed-order scan. The
  two-half genome (periodic on half the circle, generic on the other half)
  is a scaling construction whose singleton-fibre status is **not checked**.
- **Variance inflation (§7.1).** The Bernstein block sizes
  `m0 = Theta(R^2 mu_T U^2 log)` and
  `m1 = Theta(R^2 mu_T U^2 (Q log L + log U))` are arithmetically
  consistent with the source's blocks, but were not re-derived line by
  line. The conclusion that runtime is not the `V-D` obstruction is
  conditional on the guards. Section 5.5 bounds the cluster mass `mu_T`.
- **Pilot repair (§7.2).** A guarded scale-doubling certificate (trial
  scales, leaf/degree guards, reciprocal rounding, integer mass rounding,
  Euler self-consistency). The needed lemma -- no wrong-scale merged
  spectrum passes Euler self-consistency under `spectrumFibreCard = 1` --
  is **open**. Bounded evidence: four merged-leaf spurious reciprocal hits
  at `h <= 10`, all not realizable by a shorter word. The blow-up example
  `S = ACACAA` (`h=6,L=2`) has all multiplicities divisible by 2 but
  all-orbit fibre 2 (the non-primitive `AACAAC`), so it is outside the
  benchmark class.
- **Fine-stage repair (§7.3).** Section 5.6 gives the length estimate and
  its sample bound when a count-one pattern is supplied. **Key open lemma:**
  under `V-D` with `mu_T >> 1/L`, some count-one window has a globally
  isolating pattern of degree `O_Q(1)` with `occ_P(S) = 1`. This is neither
  proved nor refuted.
- **`V-Avg` coverage gap (§5.5).** Under `V-Avg`, a `1/64` fraction of
  anchors can be bad, and a window whose close anchors are all bad is never
  recovered. A genome realizing this together with a hidden count-one
  window is plausible but **not constructed**; `V-Avg` spectrum recovery is
  unproved, not refuted.

### 5.4 What the rare-heavy packet does not establish

- It does **not** produce a uniform algorithm, a length selector, or a
  minimax claim. `V-D` and `V-M` subclasses miss `F1` (for large `L`), `F2`,
  and `F3`, which any uniform proof must handle; `V-Dgrow` and `V-M` include
  them only by degenerating to the open global-recovery problem.
- It does **not** prove that `V-D` is non-competitive as a class. The
  sample arithmetic shows that `mu_T h^4` exceeds the known lower-bound
  scale `h^4/L` by `L/min(L, tau_h)` when `tau_h < L`; that proves the
  comparison used for `(C*)` no longer closes, **not** `N_A > C N*`.
  The true `N*` could exceed the `F1`-pair bound. The averaged-pattern
  estimator, if its key lemma held, would match the bound.
- At `h = L`, `V-D` implies `(C*)` (all multiplicities are 1), so the
  original `O_Q(L(t+log L))` branch stands on that subclass -- but `F2`,
  the standard hard full-length family, is excluded by `V-D` for `L > Q`.
- The `(C*)` constants make the subclass nearly empty for
  `L = O(log h)`; optimizing them is out of scope and would not change the
  `sqrt(L log h)` scaling of `tau`.

### 5.5 Multiplicity bound under `V-D(Q)`

**Independently audited analytical proof.** Consider a primitive
circular word of length `h >= L`. At radius `tau > 0`, assume that every
length-`L` window has at most `Q` distinct spectrum words at Hamming
distance strictly less than `tau`, counting itself. If `w` has
multiplicity `m`, then

    m / h <= Q / min(L, tau).

For a repeated `w`, take any consecutive occurrence gap `p`. Suppose
`Qp < min(L, tau)`. The two copies overlap, making `p` a period of `w`.
Start at the first copy and compare the right-infinite lift of the circle
to the template formed by repeating the first `p` letters of `w`.
There is a first mismatch at `T >= L`: agreement at every index
would make the circle invariant under shift by `p < h`, contradicting
primitivity. The lift permits `T` to fall beyond one lap of the circle.

Let `j0` be the first nonnegative integer such that `T - j0 p < L`.
For `j = j0, ..., j0+Q-1`, the length-`L` window beginning at `jp`
first differs from `w` at `T-jp`. The index lies between `L-Qp`
and `L-1`. All earlier indices agree by the choice of `T` and the
template's invariance under shifts by multiples of `p`. Each window
is at distance at most `Qp < tau` from `w`, and the first mismatch
at a different index distinguishes each one. Together with `w`
these give `Q+1` distinct close words, a contradiction. Thus each
gap is at least `min(L,tau)/Q`. Sum the `m` gaps to obtain the bound.
For `m=1`, it holds directly since `h >= L` and `Q >= 1`.

Any cluster of at most `Q` distinct windows therefore has normalized mass at
most `Q^2 / min(L,tau)`. This supplies the mass bound used in the
variance comparison. Tightness within the singleton-fibre promise,
scale selection, and benchmark-competitive fine recovery remain open.

### 5.6 Conditional fine-stage estimate from one pattern

**Independently audited analytical proof.** Suppose a supplied
pattern has `q >= 1` distinct offsets, the first at zero and the last
at span `s < L`, and exactly one match on the true circle. For fixed
`q`, its count-one promise allows recovery of the unknown length `h`
from `O_q(h^4/(L-s) log(1/delta))` independent noisy reads in `O_q(nL)`
word-RAM time. With `L-s = Omega(L)` the sufficient sample count is
`O_q(h^4/L log(1/delta))`.

Write `m = L-s`. At placement `a` inside a read, form the product of
the `q` single-letter inverse-channel scores for the prescribed letters.
At 5% noise each score is `59/56` on the prescribed letter and `-1/56`
on any other letter. Given the clean read, the product has expectation
equal to the pattern indicator at `a` and absolute value bounded by
`R=(59/56)^q`. Let `Z` be the sum of these products over the `m`
placements. Conditioned on the read start, the expectation of `Z` is
zero or one, since the pattern occurs only once and `m <= h`. Uniform
starts give `E Z = m/h`.

Conditioned on the start, two products are independent when their offset
sets are disjoint. For each placement, at most `q(q-1)` other placements
overlap, since an overlap difference must be the difference of two
distinct pattern offsets. Each conditional variance and each absolute
conditional covariance is at most `R^2`. Thus
`Var(Z | start) <= m(1+q(q-1))R^2` and
`Var(E[Z | start]) <= 1`. The total variance is `O_q(m)` and the
centered score is bounded by `2mR`.

Bernstein's inequality at error tolerance `m/(4h^2)` now gives failure
at most `delta` at the stated sample count. In detail, the required
sample size is bounded by a constant times
`(m + m^2/h^2) h^4/m^2 log(1/delta)`, and `m <= h`.
For the sample mean `Zbar`, return the nearest integer to `m/Zbar` when
`Zbar > 0` (and a fallback otherwise). On the concentration event,
`|m/Zbar-h| <= (1/4)/(1-1/(4h)) < 1/2`, so the estimator does not
need `h` to set a precision parameter. The score sum has denominator
`56^q` and an integer numerator of magnitude `O_q(nL)`. A fixed number
of words suffice for the sum and the final exact reciprocal rounding.

Finding and certifying a suitable bounded-degree pattern with
`L-s = Omega(L)` within the same budget remains open. This estimate
supplies the conditional fine step only.

## 6. Claim-status ledger

| Claim | Status |
|---|---|
| m-sequence: primitive, singleton spectrum for `5h<6L`, no five-offset count-1 pattern | **proved** (+ finite exact check of the specific word) |
| m-sequence: "counts 3 or 4" for arbitrary five offsets | **corrected**: never 1 or 2; exactly 3 or 4 only at full rank (AP always) |
| m-sequence: "anchor route cannot be uniform" | **corrected**: the 5+1 anchor cannot be uniform; six-offset markers exist; all degree-6 schemes not excluded |
| m-sequence Fourier remark "impossible mod 127" | **corrected**: over `C`, since `3` does not divide `127` |
| `Omega(h)` exact-oracle lower bound, model E (hence A), known `h` | **proved**; distance set is `<= 30` signed, `<= 15` half-range |
| Lemma G / Anchor under `H-anchor` | **proved conditional**; hypothesis false in general |
| Anchor noisy work constant | **arithmetic**: `<= 1.234 * 10^3` |
| Length scanning `Theta(L^4(t+b))` vs `Theta(L^4 t)` | **arithmetic obstruction to that per-length schedule only** |
| Collision table, representative pairs | **verified finite**; pairs are reversal up to rotation |
| Full-tensor decoder | **unaudited**; unaffordable under per-query scanning |
| Rare-heavy verifier output | **reproduced** |
| `V-D` pilot saturation | **sound** for this pilot design; not a class impossibility |
| Empty band under `V-D` | **combinatorial core sound**; `(V)` cost inflates |
| Family table (`F1/F2/F3/Block`) | **verified finite for in-regime examples**; `F3` third example out of regime |
| Leaf counts `L+1, L, 2L` | **verified finite** |
| `(C*)` implies `V-M`, `V-Dgrow` | **only for** `h >= Q/mu`, `K >= Q/L` |
| Multiplicity lemma `mu_T = O_Q(1/min(L,tau_h))` | **independently audited** in §5.5; tightness open |
| Band population under `V-M`/`V-Dgrow` | **sketch** |
| Pattern degree `Theta(L)`, two-half genome | **analytic / unchecked** |
| Variance inflation `Theta(mu_T U^2 polylog)` | **derivation**, not independently re-derived |
| Scale-doubling certificate, count-one pattern discovery | **open candidate repairs** |
| Length from a supplied count-one pattern | **independently audited conditional proof** in §5.6 |
| `V-Avg` coverage | **open gap** |

## 7. Handoff and non-claims

Reusable results for the next session, in decreasing dependability:

1. The m-sequence counterexample: a structural failure of AP five-offset
   anchors at `h=127`, with corrected scope.
2. The exact-oracle `Omega(h)` lower bound at known `h` in model E, with the
   half-range bookkeeping.
3. The finite collision census and representative reversal-up-to-rotation
   pairs inside the promise.
4. The `V-D` pilot-saturation counterexample and the empty-band observation
   for `V-D`.

The rare-heavy work still needs band-population concentration, a proof
of the pattern-degree claim, a wrong-scale Euler certificate, discovery
of a short count-one pattern, and resolution of the `V-Avg` coverage
gap. Section 5.5 bounds `mu_T`, and §5.6 gives length recovery when a
pattern is supplied. The `mu_T h^4` comparisons still depend on the
sampling and guard assumptions of the corresponding procedures.

Explicit non-claims: no uniform 5% algorithm, no length selector, no
minimax optimality or impossibility, no Lean statement, and no solved
milestone. No statement here concerns a noise rate other than `1/20` or a
regime other than the #506 benchmark with unknown length, primitive circular
DNA, singleton own-length spectrum fibre, and the `O(nL)` word-RAM target.
Milestone 2 remains open.

## Appendix: reproduction

Run from the repository root:

    python3 docs/research/verify_506_moment_reconcile.py

Recorded output (2026-12-11): all checks `ok`, ending
`OK: all reconciliation checks passed`. Key values: 127 rotations;
nonzero-shift agreements `{63}`; all 105-mers distinct; de Bruijn graph one
directed 127-cycle; rank-4 example `{0,1,7,2,3}` counts `{7,8}` (zero
pattern 7) with dependency `1 + alpha^3 + alpha^7 = 0`; AP counts `{3,4}`;
consecutive six-offset zero pattern count 1; `S_d` primitive and singleton
for `h = 8,10,12,14` and all `d < h/2`; `F2` singleton at `(10,3)` and
`(12,5)`; all four necklace census rows in §4.3; three representative
collisions, all reversal up to rotation; the multiplicity inequality
over 39,680 primitive binary and ternary cases, a boundary that wraps,
and exact conditional moments for a supplied count-one pattern;
signed distance count 22 with half-range count 11 for an explicit
six-offset set; anchor constant `1233.6`; `F3` in-regime formula `1+L+d`
verified and the `L=10,h=100,d=9` example out of regime (12 vs 20).

The session-45 verifiers, rerun unchanged, also reproduce their recorded
tables; this reconciliation reports their surviving content but does not
copy them into the repository.

## Independent reconciliation audit

Independent audit of exact PR #546 head
`28c69565113743686440a2ef4ac5af34b3c4a86e` returned PASS for the
corrected analytic claims, explicit restricted scopes, and committed
verifier. The independent worker reproduced the m-sequence rank and
correlation checks, collision table and exact-oracle argument.
Some older session-45 finite family experiments were not independently
reproducible from the repository alone: their original verifiers are
external session artifacts. Those entries retain their finite evidence
labels and are not imported as general theorems. The audit does not
establish any of the explicitly open rare-heavy repairs.

An independent audit of §§5.5–5.6 at exact head
`eb38accfb480870330ff91d3f7fa80a6d3743cdf` also passed. The reviewer
re-derived the cyclic gap argument including the wrap, the overlap
variance and Bernstein bounds, reciprocal rounding, and word accounting.
The committed verifier reproduced 39,680 multiplicity cases and the
count-one score checks. Independent checks covered 106,650 cyclic gaps
and exact moments of both degree-two and degree-three patterns.
The estimator still requires a supplied count-one pattern.
