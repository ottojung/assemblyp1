# Independent audit of the second-moment length-guard note guard4 (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **independent audit, not the author's note.** Session 49, 2026-12-12,
branch `research/506-s49-g4audit-20261212`, based on the newest
`origin/optimal-noisy` at `69d374ad` (pulled and rebased; the audited guard4
branch is based on its ancestor `2943c0b7`). Audited packet:
`docs/research/full-read-bl-guard4-506.md` at `ff0e24e2` and
`docs/research/verify_506_full_read_bl_guard4.py` at `fac4fe72` of
`origin/research/506-s49-guard4-20261212` (commits `fac4fe72` verifier,
`ff0e24e2` note), read out of the object store; the audited branch is not
edited. Exactly `epsilon = 1/20` symmetric substitution; no other noise rate
is considered. No Lean, no manuscript or slide change, no merge, no GitHub
post. This audit does not complete milestone 2, does not discharge `X10'`,
and claims no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).

Sources read and used at their stated scope:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, `C_506`, `N*`, `X5` items 1-4, `X10'`);
[shared-verify-composition-506.md](shared-verify-composition-506.md) (the
shared `VERIFY_u`, tags 0-9, branch table);
[full-read-length-guard-506.md](full-read-length-guard-506.md) (`(GUARD)`,
Theorem 2 polynomial `N*` bounds);
[full-read-bl-guard-506.md](full-read-bl-guard-506.md) (the `B = L` guard
history and `(GUARD)` obstruction);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) (Lemma 1.1);
[x9-word-soundness-506.md](x9-word-soundness-506.md) (`U_aud'''`,
`C = 2^4149`);
`docs/research/full-read-bl-guard3-506.md` and
`docs/research/verify_506_full_read_bl_guard3.py` on
`origin/research/506-s49-guard3-20261212` at `09539502`;
`docs/research/full-read-bl-guard3-audit-506.md` on
`origin/research/506-s49-g3audit-20261212` at `b6abac8c`;
`docs/research/full-read-bl-guard3-506.md` on
`origin/research/506-s49-g3fix-20261212` at `46989143`;
`docs/research/full-read-bl-guard2-506.md` on
`origin/research/506-s49-guard2-20261212` at `2b72b616`, its repair on
`origin/research/506-s49-g2fix-20261212` at `f040a206`, and
`docs/research/full-read-bl-guard2-reaudit-506.md` on
`origin/research/506-s49-g2reaudit-20261212` at `b68bf2b4`.

Companion finite verifier:
[verify_506_full_read_bl_guard4_audit.py](verify_506_full_read_bl_guard4_audit.py)
(standard library only; exact `Fraction`/integer arithmetic in every decision;
it imports nothing from the shipped verifier; decimal printouts are labelled
NUMERIC). Recorded output is in Section 5.3.

Labels: **proved** (argument here), **imported** (proved in an accepted note
named), **verified finite** (exact bounded computation, evidence only),
**finding** (audit observation), **open**, **heuristic** (labelled scaling
argument, not a proof), **conjecture** (labelled, unproved).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Dependency on guard3 (and guard2): which guard4 statements are conditional, and whether they can be restated unconditionally | **FAIL (exact gap)** in `Theorem S` as stated: the off-`E_9` route imports guard3 `G1`, whose audited form is `G1c`, conditional on `MI`. `Theorem S` states no `MI` hypothesis. Partial repairs: unconditional on `E_9 \ E*`, and unconditional for every pair when `L <= 11856` (Section 2.4). |
| 2 | Completeness of `Psi_2` at `C_G = 10^7`; weak soundness off `E*` at `C_0 = 5 * 2^40`; concentration constants, lag integrality, letter lemma, median-of-means, `O(nL)`; search for a mishandled `C_506` pair | **PASS with repair** on completeness: `Theorem C` as displayed is false because the implemented gate is `n >= 10^7 L(u + ceil(log2 L) + 1)`, strictly above `10^7 L(u + ln L)`; exact counterexample `L = 18`, `u = 3`, `n = 1619999999`. The guard is complete above its gate, and `C_G = 3 * 10^7` repairs the displayed form. Soundness constants re-derive; no mishandled `C_506` pair found; the off-`E_9` gap is item 1. |
| 3 | The `E17` defect family: `C_506` membership, letter/`9`-mer/lag gaps, the CLT-scale letter failure's label, the lag rejection | **PASS** (exact family numbers reproduced independently at `b = 22, 40, 80`; three minor constant slips in the surrounding evidence: `G = 25` in Proposition 7.1 should be `31`, the pure-pattern `Var(T_w)` difference is `1/(3b(b-4)^2)` rather than exactly `8/(3L^3)`, and the per-letter lag split is `1/(3b)+1/(3b)` rather than `2/(3b)+2/(3b)`. None changes a conclusion or a label.) |
| 4 | The open part: exact `E*`-emptiness statement, the two-flip defect-block partial result, the strong form, tags, `U_aud'''`, `C`, nothing open called proved | **PASS** (with the qualification that the note's own Lemma 4.1 already proves `E*` empty for every `L <= 11856`, so the genuinely open range is `L >= 11857`, not all `L`). |
| 5 | Shipped verifier, independent verifier, merge safety with the guard3 branches, merge-commit count | **PASS** (shipped `62 [ok]` and its recorded output matches; independent `48 [ok]`; all pairwise `git merge-tree` merges into the newest `origin/optimal-noisy` clean; `0` merge commits in the guard4 branch range). |

## 1. The guard3 dependency: which statements are conditional on `MI`

### 1.1 The import as written

Guard4 Section 1.3 imports "Guard3 Theorem G1 (`Psi_9`, `L >= 18`,
`Lambda_9 = 10^4`, `Lambda_1 = 256`, `C_G = 10^6`, `C_0 = 2^40`):
completeness `Pr >= 1-2^-u` ...; weak soundness
`Pr[Psi_9 accepts g] <= 2^-u` off `E_9` at `n >= C_0 N*(B,L,2^-u)`."
That is the statement of `origin/research/506-s49-guard3-20261212` at
`09539502`.

The independent audit at `b6abac8c` found that the linear-9 soundness margin
of that proof needs `n >= C_0 L^4 u/52500`, while `X5(2)` at `B >= |S| > L`
gives only `n >= C_0 c_B B^4 u/L >= C_0 L^3 u/52500`, one factor `L` short.
The threshold part of `MI-9` is `Lambda_9 * 3 * 52500 * 64 * L < C_0`, which
holds only for `L <= 10`; at `L = 18` the left side exceeds `C_0` by the exact
factor `221484375/134217728 > 1`, and the failure grows linearly in `L`. The
same factor appears in guard3 Proposition 3.3 (`L <= 17`) and propagates to
Corollary 3.4 in the original note.

The repair at `46989143` restates Theorem `G1c` as follows (guard3-fixed
Section 3.2): for a pair `(S,g)` off `E_9`, with
`gap_a = lambda |p_a(S) - p_a(g)|`, `gap_w = |f_w - F_w|`, `sigma_a^2` the
per-read normalized UM variance, and thresholds `tau_1`, `tau_w`,

```
MI-UM(a):  tau_1 <= gap_a/2
           and n(gap_a/2)^2 / (2 sigma_a^2 + (2/3)(gap_a/2)) >= (u+1) ln 2,
MI-9(w):   tau_w <= gap_w/2
           and n(gap_w/2)^2 / (400(f_w+1/L) + (2/3)(17/10)(gap_w/2)) >= (u+1) ln 2.
```

`MI` is the conjunction over a differing coordinate. `G1c` proves weak
soundness off `E_9` only under `MI`. Its UM threshold part is unconditional;
the LIN9 threshold part is not. The repair also proves `L <= 17`
unconditionally with a different test (Proposition 3.3) and corrects
Lemma 3.1: the UM variance bound `3L/10` is false for arbitrary `h`; the
correct stateable bound is `Var(X_a/L) <= 1/4` (exact counterexample
`A^300 C^300`, `L = 400`, arc-count variance `5555.67`).

### 1.2 Exactly which guard4 statements inherit the condition

`Psi_2` runs guard3's `Psi_9` at exponent `u+2` (guard4 Definition 2.0).
Therefore:

- **`Theorem S` (guard4 Section 6, and the Section 0 bullet)**: the branch
  "off `E_9`: `Psi_9` at `u+2` rejects with probability `>= 1-2^{-(u+2)}`"
  is exactly `G1c`'s soundness clause at exponent `u+2`, hence conditional on
  `MI` at exponent `u+2`. The theorem as stated has no `MI` hypothesis, so it
  is not proved as stated.
- **The `E_9` branches of `Theorem S`** (lag when `Delta != 0`, letter when
  `Delta = 0` and the letter gap is large) do **not** use guard3 soundness.
  They are unconditional modulo guard4's own Lemmas 4.1-4.3 and 4.2/6.2.
  Hence on `E_9 \ E*` the rejection is proved for all `L >= 18`.
- **Section 8.1** says "`Psi_2` proves completeness ... and weak soundness off
  `E*` (Theorem S)" and "if (`E*`-emptiness) held, `Psi_2` would prove the weak
  form of `(GUARD)`". With the `MI` dependency, `E*`-emptiness alone is not
  sufficient: the off-`E_9` case would still need `MI`. The note's conditional
  sentence is therefore missing one hypothesis.
- **`Theorem C` (completeness)** uses only guard3's completeness, which is
  unconditional (Section 1.1 of guard3-fixed). It does not inherit `MI`.
- The defect-family statements (Sections 5 and 7) and Proposition 7.1 do not
  use guard3 soundness.

The `X2'(c)` shift used to compare exponents is `N*(2^{-(u+2)}) <= 5
N*(2^-u)` for integer `u`, which is the shift-2 factor `5`, not the factor
`25` that the guard3 audit flagged for the packet's non-integer
`t = log2(1/delta)` in Corollary 3.4. That particular use is unaffected.

### 1.3 guard2 imports

Guard4 Section 1.3 and Section 8.1 also quote guard2:

- **guard2 Theorem A** ("no pairwise obstruction"). The guard2 re-audit at
  `b68bf2b4` keeps the theorem but records that it must be stated for a
  distinct pair with `q_S != q_T` (`rho < 1`), not merely distinct words; the
  blanket implication from distinct rotation classes to `q_S != q_T` is not
  proved in the note. The correct constants are `C_s = 3.3539...` and
  `C_ML = 5.0308...` at `delta = 1/8`. Guard4 uses it only as an information
  statement, not for a tag upgrade.
- **guard2 Proposition 3.2** (`h >= 2L`, strong form, `C_G = C_0 = 2^28`).
  The re-audit found the completeness half false as stated (finding N1: the
  exponent does not grow with `u`), with the one-line repair
  `tau_{n,u} = 6L sqrt(0.05 L u/n)` at the same constants; the soundness half
  survives after proof repairs N2-N3. Guard4 uses it only in the Section 8.1
  combination remark, not in the `L < h < 2L` theorem.

### 1.4 Can guard4 be restated unconditionally?

Not as stated, and not for all `L` with the present `Psi_2`:

- The `E_9`-restricted form is unconditional: for `(S,g)` in `E_9 \ E*`,
  `Psi_2` rejects with probability `>= 1-2^{-(u+2)}` at
  `n >= C_0^{(2)} N*(B,L,2^-u)` (lag or letter route).
- For `18 <= L <= 11856`, the letter component alone rejects every pair
  unconditionally, so the weak `(GUARD)` is proved in that range
  (Section 2.4). This is a new consequence of guard4's own Lemma 4.1 and
  Lemma 4.2, not a claim of the note.
- For `L >= 11857`, the off-`E_9` case with `gap_full < 1/(250 sqrt L)` remains
  conditional on `MI` (or on a new separator for the case where only order 9
  differs and all read-boundary lag gaps vanish).

## 2. Completeness and soundness constants

### 2.1 Completeness at `C_G = 10^7`: the gate gap

`Psi_2`'s gate (Definition 2.0) rejects when
`n < 10^7 L (u + ceil(log2 L) + 1)`. `Theorem C` is stated with
`n >= 10^7 L (u + ln L)`. Since `ceil(log2 L) + 1 >= ln L`, the gate threshold
is at least the theorem threshold, and strictly larger unless `L` is a power
of two and `ln L = log2 L + 1` (never for `L >= 2`). Hence there is a nonempty
interval in which the theorem claims acceptance `>= 1-2^-u` but the guard
rejects with probability one.

Exact counterexample: `L = 18`, `u = 3`, `n = 10^7 * 18 * 9 - 1 = 1619999999`.
Since `e^{29/10} > sum_{k=0}^{8} (29/10)^k/k! > 18`, we have
`ln 18 < 29/10`, so `n > 10^7 * 18 * (3 + 29/10) > 10^7 * 18 * (3 + ln 18)`;
but `n` is below the gate `1620000000`, so `Psi_2` rejects. Thus `Theorem C`
as displayed is **false**; the repair is to state it at the gate (or to take
`C_G = 3 * 10^7`, since `ceil(log2 L) + 1 <= 2(u + ln L)` for `u >= 3` and
`log2 L <= 2 ln L`, so the gate is at most `3 * 10^7 L(u + ln L)`). The
underlying completeness property above the gate is what the proof actually
establishes.

### 2.2 Re-derived concentration constants

- **Psi_9 component at `u+2`.** Above the gate,
  `10^7 L(u+ln L) >= 10^6 L(u+2+ln L)` because `9u >= 2` and `ln L >= 0`.
  Guard3 completeness is unconditional; failure `<= 2^{-(u+2)}`.
- **Letter component, completeness.** Given the clean window `W_i`,
  `E[X_{i,a}|W_i] = lambda c_a(W_i) + L/60 = mu_a(g)` for `g` a rotation of
  `S`, so `E[Z_i|W_i] = sum_a Var(X_{i,a}|W_i) = 29L/300` exactly
  (`sum_a q_a(1-q_a) = 1 - 271/300 = 29/300` per position). With
  `H_i = sum_j eta_j`, `Var(||eta||^2) <= E||eta||^4 = 15737/90000 <= 1/5`
  and `<C_s,C_t>_F <= 137/30000 <= 1/200`, so
  `Var(Z_i|W_i) <= L/5 + L^2/100 <= L^2/9`
  (the last needs `1/(5L) + 1/100 <= 1/9`, i.e. `900 <= 455L`, true at
  `L >= 2`).
- **Median-of-means.** `G = 6u+13` is odd. Above the gate, group size
  `m >= n/(2G)`. Chebyshev at deviation `tau_L/2` gives per-group failure
  `4 Var(Z)/(m tau_L^2) <= 8G/(441u) <= 1/4` (`416 <= 249u`). Hoeffding at
  threshold `G/2` for indicators of mean `<= 1/4` gives
  `exp(-G/8) <= 2^{-(u+2)}` because `G/8 >= (u+2) ln 2` and `ln 2 < 7/10`.
  The median is within `tau_L` if fewer than half the groups deviate.
- **Lag component, completeness.** `xi` takes values among
  `{3481/3136, -59/3136, 1/3136}`, so range `< 2` and
  `Var(xi) <= E[xi^2] <= (3307/3136)^2 < 4`. At `tau_lag^2 = 64u/n` and
  `n >= 10^7 L(u+ln L)`, `tau_lag <= 1/500`, the Bernstein denominator is
  `< 9`, and the exponent is `>= 64u/9 >= (u+10) ln 2`. The union over
  `128` components costs `2^7`, giving `2^{-(u+2)}`.
- **Cost.** Below the gate, `O(L) = O(nL)` for `n >= 1`. Above it,
  `nL >= 10^7 * 18^2 * 3 > 36 * 4^9`, so the `4^9` tensor sweep is absorbed;
  counting, UM, letter counts and lag products are `O(nL)`; `G = O(u)`
  group accumulators and the median selection are `O(G) <= O(nL)`. The
  candidate preprocessing `c_a(g)`, `R_g(s;.,.)` is `O(L)`. The `O(nL)`
  claim re-derives.

### 2.3 Weak soundness at `C_0 = 5 * 2^40`

The two `E_9` routes re-derive:

- **Lag integrality.** On `E_9`, for `s = 1..8`,
  `Delta_{s,a,b} = R_S(g_0+s;b,a) - R_g(s;b,a)
  = R_S(g_0+s;b,a) - R_S(s;b,a)`, a difference of two rationals with
  denominator `h`; nonzero means `|Delta| >= 1/h > 1/(2L)`. At
  `n >= C_0 N* >= C_0 c_B B^4 u/L >= 5 * 2^40 L^3 u/52500`, one has
  `tau_lag < 1/(4L) < |Delta|/2`, and the Bernstein exponent is at least
  `4.4 * 10^7` at the worst case `u = 3`, `L = 18` (exact in the verifier),
  far above `(u+3) ln 2`.
- **Letter lemma at `gap >= 1/(250 sqrt L)`.** With `gap = lambda^2 W_block`
  on `E_9`, `E[Z] = 29L/300 + gap`, `Var(Z) <= L^2(1+3 gap)`, and at
  `n >= 5 * 2^40 N*` the checks `tau_L <= 1/(500 sqrt L)` and
  `n >= 32 G L^2 (1+3 gap)/gap^2` both hold; the median argument then gives
  rejection with probability `>= 1-2^{-(u+2)}`.

No `C_506` pair with `L < h < 2L` off `E*` that `Psi_2` mishandles was
found. The only unproved case is the one in Section 1: off `E_9` where the
differing coordinate does not satisfy `MI`.

### 2.4 A new unconditional range: `L <= 11856`

The note's Lemma 6.2 restricts to `E_9`, but its argument only uses the
mean and variance identities of Sections 4.1-4.2, which hold for every
`S`, `g`. Define

```
gap_full = lambda^2 [ W_block(S) + L^2 sum_a (p_a(S) - p_a(g))^2 ].
```

Then `E[Z] = 29L/300 + gap_full` and `Var(Z) <= L^2(1+3 gap_full)`
(Lemma 4.2), so the Lemma 6.2 proof verbatim gives: **if
`gap_full >= 1/(250 sqrt L)`, the letter component rejects with probability
`>= 1-2^{-(u+2)}` at `n >= C_0^{(2)} N*(B,L,2^-u)`.** This is a proved
generalization of the note's lemma (the note only states the `E_9` case).

By Lemma 4.1, `W_block(S) >= 1/h > 1/(2L)`. Hence
`gap_full >= lambda^2/(2L) = 98/(225L)`, and

```
98/(225L) >= 1/(250 sqrt L)  iff  225^2 L <= 24500^2,
```

which holds exactly for `L <= 11856` (`225^2 * 11856 = 600210000 <=
600250000 = 24500^2`, while `225^2 * 11857 = 600260625 > 600250000`).
The remaining condition of the generalized lemma,
`n >= 32 G L^2 (1+3 gap)/gap^2` at `gap = 1/(250 sqrt L)`, was checked at
`L = 18`, `u = 3`; after dividing by `n >= 5 * 2^40 L^3 u/52500` its ratio is
proportional to `G (1+3 gap)/u`, which increases as `L` decreases and
decreases as `u` increases, so `L = 18`, `u = 3` is the worst case.
Consequently:

- `E*` is **empty** for every `L <= 11856` (the note lists this only as a
  conjecture);
- for `18 <= L <= 11856`, `Psi_2` is a weak `(GUARD)` at
  `(C_G, C_0) = (3 * 10^7, 5 * 2^40)` unconditionally: completeness above the
  gate, and letter rejection for every candidate `g` (the `E_9`/`MI` split is
  not needed).

This is a partial result only. It does not cover `L >= 11857`, does not give
the strong form, and is not a milestone claim. It is the answer to the packet's
"look for a mishandled pair": within this range every pair is handled, and no
pair outside it was found.

## 3. The `E17` defect family

### 3.1 Membership and `E17`

For even `b >= 22`, `L = 2b`, `H = 3b`:

```
S_b = alternating 0101... with segments 0101 replaced by 0011 at 0, b-2, 2b-2,
T_b = the same with segments at 0, b-2.
```

My independent code rebuilds the words by flipping positions `d+1`, `d+2`,
and checks, at `b = 22, 40, 80` (and, as extra evidence, at every even
`b = 22..300`):

- `|S_b| = 3b`, `|T_b| = 2b`, both primitive (all rotations distinct);
- all `3b` cyclic `(L-1)`-mers of `S_b` are distinct, so the order-`(L-1)`
  de Bruijn graph is a single cycle and the own-length `L`-spectrum fibre is a
  singleton: `S_b in C_506(L)`;
- `T_b` is primitive of length `L`, hence `T_b in C_506(L)` by Lemma 1.1 of
  `full-read-nstar-sharp-506.md`;
- the cyclic `k`-mer frequencies of `S_b` and `T_b` agree for every
  `k = 1..17` (exact cross-multiplication), so `E17` and hence `E_9` hold.

The analytic membership proof for `S_b` in the note is sound. One minor
off-by-one: the complementary arc `Miss` of the window has `b+2` adjacency
positions, not `b+1` (the window has `2b-2` adjacencies out of `3b`). Since
`2b-4 > b+2` for `b >= 7`, the conclusion "at most two defect segments are
met, hence at most four doubles are deleted" is unchanged.

### 3.2 Exact gaps

My independent exact computations reproduce, at `b = 22, 40, 80`:

| Quantity | Value |
|---|---|
| `W_block` | `8/(3b)` |
| letter gap `lambda^2 W_block` | `3136/(675L)` |
| aggregate `9`-mer second-moment gap `Delta_mu` | `16/(3L(L-8)^2)` |
| lag letter-equality gaps `Delta_1, Delta_2, Delta_3` | `4/(3L)`, `8/(3L)`, `-4/(3L)` |

For `Delta_mu` I recomputed the per-pattern variance differences of the linear
`9`-mer window counts: both pure patterns differ by `4/(3b)` count units and
every defect pattern agrees exactly, so the total is
`2 * 4/(3b) / (L-8)^2 = 16/(3L(L-8)^2)`. For the lags I used the letter
equality counts directly. The note's Section 5.3 formulas are correct.

### 3.3 The CLT-scale letter failure: labels and two constant slips

Proposition 7.1 is labelled **failed approach** in the title of Section 7, and
its Scope paragraph says explicitly that it refutes proofs from `X5(2)` alone
and the letter statistic as a `(GUARD)` component **conditionally on
`N* = o(L^4)` for this `B, L`**, while at `n >> L^4` the same statistic
separates the pair. That is the correct scope: it is not an impossibility
proof, and the note says so. The population gap and the `N*` bounds used are
exact.

Two constant slips in its proof:

- The guard's group count is `G = 6u+13`, so at `u = 3` it is `31`, not the
  `25` printed in Proposition 7.1. With `G = 31`, the ratio
  `tau_L/SD_g = sqrt(49*3/(G c_2)) = 25.668...` (NUMERIC), still far above
  `1`, so the conclusion "accepts with probability tending to 1" is
  unchanged.
- The line `Var(Z) >= E[Var(Z|W)] >= 2 inner_diff L(L-1) - 1` is not
  justified as written: the covariance term is `O(L)`, not `O(1)` (its exact
  form is `-(532/1125) lambda sum_a count_a(W) dev_a(W)`). The final bound
  `Var(Z) >= L^2/400` for `L >= 102` still holds at the exactly evaluated
  points I checked: the full decomposition gives
  `Var(Z)/L^2 = 0.011694...` at `L = 44`, `0.009372...` at `L = 80`, and
  `0.008820...` at `L = 104` (NUMERIC), all in `[1/400, 1/25]`, with the
  limit `c_2 = 583/81000 = 0.0071975...`. A repaired proof needs to keep the
  positive `4 Var(M.H)` term (or argue the cancellation directly); the
  statement itself is not refuted.

The `Delta_mu` fluctuation-scale remark in Section 7 stays labelled
heuristic. The exact pure-pattern `Var(T_w)` difference is
`(4/(3b))/(2b-8)^2 = 1/(3b(b-4)^2)`, which is `8/(3L^3) * (L/(L-8))^2`, not
exactly `8/(3L^3)`; the order is the same and the remark is evidence only.

### 3.4 The lag component rejects the family at every `n >= C N*`

`E17` gives `E_9`. The letter-equality lag gap is `Delta_1 = 4/(3L) >= 1/h
= 1/(3b)` (the per-letter split is `Delta_{1,A,A} = Delta_{1,C,C} = 1/(3b)`,
summing to `2/(3b) = 4/(3L)`; the note prints `2/(3b)` for each letter, which
is the un-subtracted `R_S(b+1;A,A)`, not the gap). By Lemma 4.3 and the
Bernstein bound of Section 6.1, the lag component rejects at
`n >= C_0^{(2)} N*(B,L,2^-u)` with probability `>= 1-2^{-(u+2)}`. This part
is unconditional and reproduces.

## 4. The open part

### 4.1 `E*`-emptiness, exactly

The note's statement is exact:

> `(E*-emptiness)`: every `(S,g)` with `S` primitive in `C_506`,
> `L < h < 2L`, `E_9(S,g)`, `Delta_{s,a,b}(S,g) = 0` for all `s = 1..8`, all
> `a,b`, satisfies `lambda^2 W_block(S) >= 1/(250 sqrt L)`.

This is equivalent to `E*` being empty for the set
`E* = {E_9 and Delta = 0 and letter gap < 1/(250 sqrt L)}`. Section 2.4 above
proves it for `L <= 11856`; for `L >= 11857` it remains **conjecture** (the note
labels it as such), and no inhabiting pair is constructed.

### 4.2 The two-flip defect-block partial result

For two-flip defect-block words with even average spacing `b` and all spacings
in `[b-2,b+2]`, the note's Section 5.4 proves that they are **not** in `E*`:
the letter-equality gaps are
`Delta_s^{eq} = (2/H)(-1)^s [P_S(b+s) - P_S(s)]`, and `Delta_1 = Delta_2 = 0`
would force all spacings equal to `b`, hence period `b`, contradicting
primitivity. The statement is correctly scoped as a partial result; irregular spacings are
explicitly not covered.

### 4.3 Strong form, tags, `U_aud'''` and `C`

- The strong form of `(GUARD)` (existence over `g`, a union bound over all
  `4^L` candidates) is correctly left **open**: the per-candidate exponents do
  not supply the `2^L`-style union cost. The note calls this a proof-technique
  gap, not an impossibility.
- Tags 7, 8, 11 are **not** upgraded. The note keeps their refuted full
  `(P-sound)`, home classes `H_ACAG^bal`, `R1`, `A_dag`, and gives only a
  conditional table at `5 max(C_0^{slice}, C_0^g)`. The conditional constants
  `25 * 2^40` and `1.5 * 10^14` are arithmetic, not an upgrade.
- `U_aud'''` and `C = 2^4149` are unchanged: `125 * (5 * 2^40) < 2^4148 <
  2^4149`.
- Nothing open is called proved: `(GUARD)` is OPEN, `E*`-emptiness is a
  conjecture (with the new range above), and `X10'` stays open even under the
  conditional strong form because the guarded home classes do not cover
  `H_10 = {S : |S| = L}`.

## 5. Verifiers and merge safety

### 5.1 Shipped verifier

`python3 verify_506_full_read_bl_guard4.py` at `ff0e24e2` runs in about
`0.25 s`, prints `62 [ok]` lines and ends `OK: all guard4 checks passed`. Its
output matches the note's Section 9 recorded block line for line (diff empty
after removing formatting). As in the guard3 audit, some `[ok]` lines check a
true constant inequality; my independent verifier checks the actual claimed
inequalities directly.

### 5.2 Independent verifier

[verify_506_full_read_bl_guard4_audit.py](verify_506_full_read_bl_guard4_audit.py)
imports nothing from the shipped verifier. It inverts `K` by its own
Gauss-Jordan code, rebuilds the defect family, recomputes `E17`, `W_block`,
the window-count variances, `Delta_mu` and the lag gaps, evaluates the full
`Var(Z)` decomposition exactly at `b = 22, 40, 52`, checks every `Psi_2`
concentration inequality at its worst case, exhibits the completeness-gate
counterexample, checks the exact `E*`-emptiness range, the Proposition 7.1
scale constants and the composition bookkeeping. It prints `48 [ok]` lines.

### 5.3 Recorded output (independent verifier)

```
== [A] channel constants ==
[ok] K rows sum to 1; Gauss-Jordan inverse M = K^{-1} has 59/56 on the diagonal and -1/56 off it
[ok] lambda = 1 - eps*4/3 = 14/15
[ok] ||q||^2 = 271/300 and E||eta||^2 = 1 - ||q||^2 = 29/300
[ok] inner_same = 137/30000, inner_diff = 2131/810000, tr(C_s) = 29/300
[ok] CLT coefficient c_2 = inner_same + inner_diff = 583/81000
[ok] E||eta||^4 = 15737/90000 <= 1/5
[ok] ln2 in (0.693147, 0.693148), hence 1/2 < ln2 < 7/10
== [B] E17 defect family ==
[ok] b=22: |S|=66=3b, |T|=44=2b, both primitive; S has all 66 cyclic (L-1)-mers distinct, so S in C_506
[ok] b=22: cyclic frequencies agree at every order 1..17 (E17, hence E9)
[ok] b=22: W_block = 4/33 = 8/(3b); letter gap lambda^2 W = 784/7425 = 3136/(675L)
[ok] b=22: pure-pattern variance gaps 4/(3b) each, defect patterns agree, Delta_mu = 1/10692 = 16/(3L(L-8)^2)
[ok] b=22: lag letter-equality gaps 1/33, 2/33, -1/33 = 4/(3L), 8/(3L), -4/(3L)
[ok] b=22: per-letter Delta_1 is 1/(3b) for A and C (sum 2/(3b)); the note prints 2/(3b) each
[ok] b=40: |S|=120=3b, |T|=80=2b, both primitive; S has all 120 cyclic (L-1)-mers distinct, so S in C_506
[ok] b=40: cyclic frequencies agree at every order 1..17 (E17, hence E9)
[ok] b=40: W_block = 1/15 = 8/(3b); letter gap lambda^2 W = 196/3375 = 3136/(675L)
[ok] b=40: pure-pattern variance gaps 4/(3b) each, defect patterns agree, Delta_mu = 1/77760 = 16/(3L(L-8)^2)
[ok] b=40: lag letter-equality gaps 1/60, 1/30, -1/60 = 4/(3L), 8/(3L), -4/(3L)
[ok] b=40: per-letter Delta_1 is 1/(3b) for A and C (sum 2/(3b)); the note prints 2/(3b) each
[ok] b=80: |S|=240=3b, |T|=160=2b, both primitive; S has all 240 cyclic (L-1)-mers distinct, so S in C_506
[ok] b=80: cyclic frequencies agree at every order 1..17 (E17, hence E9)
[ok] b=80: W_block = 1/30 = 8/(3b); letter gap lambda^2 W = 98/3375 = 3136/(675L)
[ok] b=80: pure-pattern variance gaps 4/(3b) each, defect patterns agree, Delta_mu = 1/693120 = 16/(3L(L-8)^2)
[ok] b=80: lag letter-equality gaps 1/120, 1/60, -1/120 = 4/(3L), 8/(3L), -4/(3L)
[ok] b=80: per-letter Delta_1 is 1/(3b) for A and C (sum 2/(3b)); the note prints 2/(3b) each
[ok] b=22 (L=44): exact Var(Z) = 0.011694 L^2 (NUMERIC), in [L^2/400, L^2/25]
[ok] b=40 (L=80): exact Var(Z) = 0.009372 L^2 (NUMERIC), in [L^2/400, L^2/25]
[ok] b=52 (L=104): exact Var(Z) = 0.008820 L^2 (NUMERIC), in [L^2/400, L^2/25]
== [C] Psi_2 constants, gate, and letter range ==
[ok] gate: 36*4^9 < 10^7*18^2*3 (the 4^9 tensor sweep is absorbed)
[ok] Psi_9 at exponent u+2: 10^7*L*(u+lnL) >= 10^6*L*(u+2+lnL) (9u >= 2)
[ok] Theorem C threshold gap: L=18,u=3, n=1619999999 satisfies n >= 10^7 L(u+ln L) (ln18 < 29/10) but n < gate=1620000000, where Psi_2 rejects
[ok] repair: C_G = 3*10^7 suffices (gate <= 3*10^7 L(u+ln L); using log2 L <= 2 ln L)
[ok] lag completeness: tau_lag <= 1/500
[ok] lag completeness Bernstein denominator < 9, exponent >= 64u/9
[ok] lag completeness: 64u/9 >= (u+10) ln2 at u=3 (ln2 < 7/10)
[ok] lag soundness: worst-case exponent 4.407e+07 (NUMERIC) >= (u+3) ln2
[ok] letter completeness Var(Z) <= L^2/9 at L=2
[ok] letter median-of-means: group failure 8G/(441u) <= 1/4 at u=3
[ok] letter median failure exp(-G/8) <= 2^{-(u+2)} at u=3 (G=31, ln2 < 7/10)
[ok] gate gives group size m >= n/(2G)
[ok] letter rejection (i): tau_L <= 1/(500 sqrt L) at n >= 5*2^40 N*
[ok] letter rejection (ii): n >= 32 G L^2 (1+3gap)/gap^2 at gap=1/(250 sqrt L), worst case L=18,u=3
[ok] completeness allocation: three failures <= 2^{-(u+2)} give <= 2^-u
[ok] E*-emptiness by Lemma 4.1 for every L <= 11856 (225^2 L <= 24500^2), open only at L >= 11857
== [D] Proposition 7.1 scale constants ==
[ok] at u=3 the guard's group count is G = 6u+13 = 31 (the note's Proposition 7.1 prints G = 25)
[ok] tau_L/SD_g at u=3 is sqrt(11907000/18073) = 25.668 (NUMERIC) > 1, so the CLT acceptance conclusion is unchanged
== [E] composition bookkeeping ==
[ok] 125*(5*2^40) < 2^4148 < 2^4149 (U_aud''' and C = 2^4149 unchanged)
[ok] conditional tag constants 25*2^40 and 1.5e14 (conditional, not an upgrade)
OK: all independent guard4-audit checks passed
```

### 5.4 Merge safety and merge commits

All merges were tested with `git merge-tree --write-tree` against the newest
`origin/optimal-noisy` at `69d374ad` (the rebased base; the audited branches
are based on its ancestor `2943c0b7`):

- `optimal-noisy` + guard4: clean, tree `27c90579...`;
- `optimal-noisy` + guard3: clean, tree `64fdb80f...`;
- `optimal-noisy` + g3audit: clean, tree `581ad270...`;
- `optimal-noisy` + g3fix: clean, tree `914a0912...`;
- every pairwise merge among guard4, guard3, g3audit, g3fix: clean;
- sequential guard4 + g3audit + g3fix on `optimal-noisy`: clean, final tree
  `9b5228ff...`.

A naive sequential merge of guard3 and then g3fix conflicts on the guard3
note and verifier, because g3fix already contains guard3's commits
(add/add against the common base); this is an ordering artifact, not a branch
defect (the pairwise guard3 x g3fix merge is clean, and g3fix alone merges
cleanly).

Merge commits in the branch range
`origin/optimal-noisy..origin/research/506-s49-guard4-20261212`: **0**
(two commits, `fac4fe72` and `ff0e24e2`). The same count is `0` for guard3,
g3audit, g3fix, guard2, g2fix and g2reaudit, and `0` for this audit branch in
`origin/optimal-noisy..HEAD` (the rebase onto the newer `optimal-noisy` adds
no merge); the reverse range contains `origin/optimal-noisy`'s own merge
history, not the branch's.

## 6. Findings

- **F1 (blocking, item 1).** `Theorem S`'s off-`E_9` route imports guard3
  `G1`, but the audited form is `G1c`, conditional on `MI`. The theorem states
  no `MI`. Exact missing hypothesis: `MI` at exponent `u+2` for a differing
  coordinate. The `E_9` routes are unconditional. Partial repair: `E*` is
  empty for `L <= 11856` and `Psi_2` is a weak guard there unconditionally
  (Section 2.4).
- **F2 (item 2, completeness).** `Theorem C` is stated at
  `10^7 L(u+ln L)` but the guard's gate is `10^7 L(u+ceil(log2 L)+1)`; exact
  counterexample `L = 18`, `u = 3`, `n = 1619999999`. Repair: state at the
  gate, or use `C_G = 3 * 10^7`.
- **F3 (item 3, minor).** Proposition 7.1 prints `G = 25`; the guard has
  `G = 6u+13 = 31` at `u = 3`. Its `Var(Z) >= ... - 1` line hides an `O(L)`
  covariance term. Neither changes the labelled failed-approach conclusion.
- **F4 (item 3, minor).** The pure-pattern `Var(T_w)` difference is
  `1/(3b(b-4)^2)`, not exactly `8/(3L^3)`; same order. The per-letter
  `Delta_1` split is `1/(3b)+1/(3b)`, not `2/(3b)+2/(3b)` (the aggregate
  `2/(3b) = 4/(3L)` is correct).
- **F5 (item 4).** `E*`-emptiness is already proved for `L <= 11856` by the
  note's own Lemma 4.1; the note records it as open/Conjecture without the
  range. The exact statement and the two-flip partial result are correct.
- **F6 (item 5, PASS).** Shipped output matches; independent verifier
  reproduces; all merges clean; `0` merge commits in the guard4 range.

## Limitations

- This audit re-derives the finite family and the concentration constants; it
  does not re-prove the imported `X5`, Lemma 1.1, guard2 Theorem A, or the
  branch soundness of tags 7, 8, 11.
- The `MI` gap is a proof gap, not a refutation: no pair off `E_9` that
  `Psi_2` mishandles was found. Deciding it needs either `MI` for all such
  pairs, a new separator for the order-9-only disagreement, or a realisable
  pair with a certified `n >= C N*` (which would need the open upper bound on
  `N*`, `X5(5)`).
- The new `L <= 11856` range is weak-form only and does not address the
  strong form or `L >= 11857`.
- No Lean, no milestone claim, no general lower bound.

## Ledger

- **Question.** Does guard4's `Psi_2` really give completeness at
  `C_G = 10^7` and weak soundness off `E*` at `C_0 = 5 * 2^40` at exactly
  `eps = 1/20`, are its imports from guard3/guard2 at audited statements, does
  the `E17` defect family have the stated exact gaps and labels, is the open
  part stated exactly, and do the verifiers and merges check out?
- **Result.** **Item 1 FAIL (exact gap), item 2 PASS with repair (completeness
  gate), item 3 PASS (three minor constants), item 4 PASS (with the new
  `L <= 11856` range), item 5 PASS.** `Theorem S` is conditional on `MI` off
  `E_9`; `Theorem C` as displayed is false between `10^7 L(u+ln L)` and the
  gate; the defect-family numbers `8/(3b)`, `3136/(675L)`,
  `16/(3L(L-8)^2)`, `4/(3L), 8/(3L), -4/(3L)` reproduce exactly; `E*` is empty
  for `L <= 11856`; tags 7/8/11, `U_aud'''` and `C = 2^4149` are unchanged;
  nothing open is called proved.
- **Epistemic class.** Independent audit: exact algebraic findings, exact
  finite verification, one new proved partial range (Section 2.4), no new
  general theorem beyond that range, no refutation of the guard, no lower
  bound.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; Definition P
  with Definition V; single-strand oriented uniform-start common-length
  reads; `N*` comparator knows `B` not `h`; audited `X5` items 1-4; Lemma 1.1;
  guard3 `G1c` (conditional) and Proposition 3.3; guard2 Theorem A and
  Proposition 3.2 at their repaired statements.
- **Evidence.** Sections 1-5; the shipped verifier (`62 [ok]`) and
  [verify_506_full_read_bl_guard4_audit.py](verify_506_full_read_bl_guard4_audit.py)
  (`48 [ok]`); `git merge-tree` clean for every pairwise combination into
  `origin/optimal-noisy`; `0` merge commits in the guard4 branch range.
- **Failed approaches.** Trying to close the off-`E_9` case by `E*`-emptiness
  alone: it does not supply `MI`. Trying to prove `MI` from `X5(2)` with the
  crude bounds: the threshold condition is `Lambda_9 * 3 * 52500 * 64 * L <
  C_0`, false for every `L >= 11` (even with guard4's five-fold larger
  `C_0`, the `L` factor remains). Trying to refute the letter statistic at the
  true `N*` scale: blocked by the open `N*` exponent `X5(5)`; the note's
  Proposition 7.1 is correctly scoped to the certified lower-bound scale.
- **Recommended next packet.** (i) Decide the remaining `E_9`-free case:
  prove `MI` for pairs where only order 9 differs and all lag gaps vanish, or
  construct a `C_506` pair there with a certified `n >= C N*`; (ii) extend the
  `E*` range beyond `11856` (a letter-gap bound using `gcd(h,L)` or the defect
  structure would do it); (iii) strong-form uniformity for `Psi_2`.
- **Branch and commit.** `research/506-s49-g4audit-20261212`, based on
  `origin/optimal-noisy` at `69d374ad` (rebased after it advanced from
  `2943c0b7`); the audit note and verifier are committed on it (signed) and
  pushed to origin. Not merged.
