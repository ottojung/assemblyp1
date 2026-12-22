# The calibrated margin for the selection step of Lemma 5.2: exact thresholds, the exact mean obstruction, and a rule-independent two-point obstruction (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **research note, partial result; exact thresholds and exact obstructions.**
Session 50, 2026-12-22, branch `research/506-s50-o2selrule-20261222`, based on
`origin/optimal-noisy` (merged tip `a873b406`; the prompt's reading tip was
`dc4e9b46`). Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion.
**`O2`, `E13`, `X8'`, `(P-complete)` and `(P-sound)` on `R2_open`, `(SUP')`
and milestone 2 remain open; no leaf is upgraded.** Independent audit
(2026-12-22): [x10-o2-selrule-506-review.md](x10-o2-selrule-506-review.md),
overall PASS with repairs `R-O2SR-1..10`, applied below with dated notes;
the `O2`/`E13` labels stay `OPEN`.

This note is the packet recommended as (b) by
[x10-o2-uniform-506-review.md](x10-o2-uniform-506-review.md) §11 (and as (c) by
[x10-o2-supclose-506-review.md](x10-o2-supclose-506-review.md) §12): "a
different selection rule (margin `O(1)` instead of `L`, or a
likelihood-ratio threshold calibrated by the profile) on `R2_small` below
`H_0`". It works on [r2-sup3-506.md](r2-sup3-506.md) §5.2 in its repaired
form (audits [r2-sup3-audit-506.md](r2-sup3-audit-506.md),
[r2-sup3-reaudit-506.md](r2-sup3-reaudit-506.md); repairs `R1-R14` in
force), on [x10-o2-uniform-506.md](x10-o2-uniform-506.md) with
`R-O2U-1..7`, and on [x10-o2-supclose-506.md](x10-o2-supclose-506.md) with
`R-O2SC-1..10`. It does not reopen any recorded failed approach.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`).

Companion finite check:
[`verify_506_x10_o2_selrule.py`](verify_506_x10_o2_selrule.py) (standard
library only; exact `int`/`Fraction` arithmetic; logarithms as certified
rational intervals from the positive `atanh` series with an adaptive
geometric remainder; square roots as exact rational brackets from integer
square roots; no floating point in any decision; no randomness; every block
fatal on failure; `330` checks by default and `8329` with `--slow`,
including thirteen semantic mutations of real inputs; about `15` s and `30`
MB peak). It checks finite instances and the exact arithmetic of Sec. 2-Sec. 5;
it checks no analytical proof.

## 0. Verdicts, in packet order

| # | Item | Verdict |
|---|---|---|
| 1 | A different selection rule: margin `O(1)`, or a profile-calibrated likelihood-ratio threshold | **STATED EXACTLY AND PARTIALLY PROVED; NOT BELOW `H_0`.** The two rules coincide: a margin rule with margin `M` *is* the likelihood-ratio threshold rule with threshold `M` (Definition 2.1), and the profile calibration gives exactly `M = G(x)` (Lemma 2.2, **proved here**): `G(x)` is the smallest margin that the profile e-value bound certifies, and `G(50) in (146.77, 146.78) < L` at `L = 400`, `J = Jmax` (**computed exact**). The exact criterion at `M = G(x)` (Theorem 3.1) certifies the separation at `L = 400`, `J = Jmax`, `t = 50 ln 2` for `h <= H_1 = 32767` (one-word submodel, proved coefficient `20` and crude variance `K_2`) and `h <= H_2 = 2286` (one-word submodels at the Pinsker floor; the two-word `chi2_max` is not bounded by `K_2 s_W^2`, `R-O2SR-4`); at the exact-variance limit coefficient `K_1/2` (one differing coordinate, `|U| = 1`) it would reach `H_1* = 117540`, which is **computed exact** only (`K_1/2` is a limit, not a finite-`s` lower bound, `R-O2SC-4`). With the same worst-case additive term the `M = L` values are `32129`, `2282`, `105178` (the supclose review's table, using the per-row `k`, gives the audited `32203`, `2283`, `106435`, `R-O2SR-9`). Below `H_0` the rule is **not** certified: Theorem 4.1 (**proved here**, at one differing coordinate `d = 1`, `R-O2SR-3`) shows that for every instance with mass deficit `s <= 1/Hs = 1/144493` and every margin `M >= G(x)` the mean separation cannot be paid, `Jmax kappa(W) <= M + A(t)`. |
| 2 | If obstructed: the exact obstruction at the same-deficit pair | **PROVED (rule-independent) WITH EXACT CONSTANTS, CONDITIONAL ON `s`.** Theorem 5.1 (**proved here**): for *every* selection rule and the same-deficit pair of Sec. 5.1, the sum of the two error probabilities is at least `1 - sqrt(z)` with `z = J (1 - rho)`, `rho` the Hellinger affinity, bracketed exactly from both sides (`rho_lo <= rho <= rho_hi`; the `z <= 1/4` pins use `rho_lo`). At `J = Jmax`, `m = 4`: `z in (99,100)` at `h = H_0`; `z <= 1/4` (hence error sum `>= 1/2`) for every `h >= 60215014`; at `J = 30L` the threshold is `H30 = 6915` (**computed exact**). The bound weakens with `s` and is vacuous at the audited ladder masses (`V_2`/`V_3`: `KL in (0.34,0.35)` at `J = 30L`, **computed exact**). What decides the force is `s`, whose minimum on `R2_small` is **open**. |
| 3 | The weight clause `(I)` | **NOT REOPENED; IMPORTED AUDITED REFUTATION.** `(I)` fails at `V_2`, `V_3`, `V_4` for every admissible parameter for the audited route ([x10-o2-support-506.md](x10-o2-support-506.md) Theorem 6.1, **imported audited** via `R-O2SU`); a different weight estimator is **open** and is not decided here. |
| 4 | What is proved and what remains for `O2` | **`O2` stays OPEN.** Proved here: Lemma 2.2 (calibration), Theorem 3.1 (criterion at `M = G(x)`, with the narrowed selection conclusion of `R-O2SR-5`), Theorem 3.2 (the `H_1` row with the case split of `R-O2SR-4`; the `H_2` row at one-word submodels; `H_1*` computed exact only), Lemma 4.1 (monotone `KL_1`, with the corrected identity `R-O2SR-1`), Lemma 4.2 (`kappa <= d KL_1(s)`, `R-O2SR-2`), Theorem 4.1 (mean obstruction at `d = 1`, `R-O2SR-3`), Theorem 5.1 (two-point), Theorem 5.4 (the coefficient identity). Computed exact (evidence only): the threshold table of Sec. 3, the KL series of Sec. 5.1, the `z` pins. Open: the minimum mass deficit on `R2_small`, the sup over weights, `(SUP')` on `R2_open`, the branch `X8'`, `O2`, `E13`, milestone 2. |

Nothing open is called proved. No lower bound for general `O(nL)`
word-RAM algorithms is claimed.

Labels: **proved here** is a mathematical argument in this note;
**imported audited** a statement of a merged note with its recorded audit
status; **computed exact** a finite exact computation, evidence for the
listed instances only; **computed float** is not used for any decision;
**open** no proof.

## 1. Setting and imports

### 1.1 The selection step (imported audited)

`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`;
`C_506 = C_506(L)` is the class of primitive circular DNA words `S` with
`h = |S| >= L >= 2` and singleton own-length `L`-spectrum fibre; reads are
`n` iid oriented uniform-start length-`L` windows with every coordinate
independently substituted with probability `1/20`; `R2 = {S in C_506 :
ceil(6L/5) <= h < K}`, `K = ceil(L sqrt(V^L))`, `V = 3307/3136`;
`R2_open = R2 \ (W_band u H_gamma3)` at `L >= 400`; `Kguard(L) = L 2^{ceil(L/25)} + L`
and `K <= Kguard` ([r2-open-wspec-506.md](r2-open-wspec-506.md) §1.1,
[r2-sup2-506.md](r2-sup2-506.md), **imported audited**).

On the slice: `S in C_506 cap R2`, `L >= 400`, `tau = 8L/25 - 1`, `G_tau`
the graph on the distinct `L`-windows with edges `d(w,w') < tau`, `G` a
component of `G_tau` with at most `3` distinct windows and diameter at most
`2` (the class `R2_small` of [r2-sup5-506.md](r2-sup5-506.md), **imported
audited with repairs**), `m_w >= 1` the multiplicities, `c_G = |{w in G}|`,
`M_G = sum_{w in G} m_w`, `beta*_w = m_w/M_G`, so `c_G <= M_G <= h`,
`sum_w beta*_w = 1`. Let `U` be the set of coordinates at which the windows
of `G` are not all equal; `|U| <= 3` ([r2-sup3-506.md](r2-sup3-506.md)
Lemma 5.1, **imported audited**).

A cluster is a set of `J` reads, iid from the mixture

```
q(y) = sum_{w in G} beta*_w q_w(y),   q_w(y) = prod_{i in U} K(w_i, y_i),
y in Z_4^U.                                                       (1.1)
```

on an exact cluster ([r2-sup3-506.md](r2-sup3-506.md) Lemma 4.1(2),
**imported audited**). Candidate models are `W`, at most three distinct
words of the form (plurality word outside `U`, letters `a(i)` at `i in U`),
with weights `beta` on the simplex,

```
p_{W,beta}(y) = sum_{w in W} beta_w prod_{i in U} K(w_i, y_i),
loglik(W) = max_beta sum_{r=1}^J log p_{W,beta}(Y_r).              (1.2)
```

The selection rule with margin `M` is: the smallest model whose `loglik` is
within `M` of the maximum over all models, ties broken lexicographically
([r2-sup3-506.md](r2-sup3-506.md) §5.2 with `R4` and the selection condition
of `R-O2FL-4`, **imported audited**).

For a model `W` of `k = |W|` words and `beta` in its simplex put

```
p_beta = p_{W,beta},   ell_beta = log(p_beta/q),
Z_beta = sum_{r=1}^J ell_beta(Y_r),   KL_beta = -E_q ell_beta,
chi2_beta = chi2(q||p_beta) = sum_y (q-p_beta)^2/p_beta,
kappa(W) = min_{beta in Delta_W} KL_beta.                          (1.3)
```

`(DET)` is the split-set condition `J/h^2 >= 2 ln(8 L Bcap/eps)` of Lemma
5.1 (ibid., **imported audited**), and `J <= m <= 60 L Kguard` with
`Bcap_eff >= h` ([x10-o2-support-506.md](x10-o2-support-506.md) §1.2,
**imported audited**).

### 1.2 Imports at their repaired scope

* The benchmark, `C_506`, `R2`, `K`, `Kguard`, `R2_small`, `tau`, `G_tau`,
  `c_G <= 3`, diameter `<= 2`, `|U| <= 3`, the cluster lemma, the selection
  rule and `(DET)`: [r2-sup2-506.md](r2-sup2-506.md),
  [r2-sup3-506.md](r2-sup3-506.md) §1-§5.2 with `R1-R14` and `R-O2FL-4`,
  [r2-sup5-506.md](r2-sup5-506.md) (**imported audited with repairs**).
* `Var(ell_beta) <= chi2_beta`: [x10-o2-fluct-506.md](x10-o2-fluct-506.md)
  Theorem 4.1 with `R-O2FL-1..6` (**imported audited**).
* The `h`-uniform floor `K >= 1/60` and `b_beta <= B = 6 ln 60 + ln 3 < 25.67`,
  and the profile e-value bound
  `P(max_{W,beta} sum_r log(p_beta/q) >= G(x)) <= e^{-x}`,
  `G(x) = 1 + x + 2 ln(1944000 J) + 18 ln 2`:
  [x10-o2-uniform-506.md](x10-o2-uniform-506.md) Theorem 2.1 and Theorem 3.2
  with `R-O2U-1..7` (**proved there, audited**).
* The localized profile Bernstein bound and the exact criterion:
  [x10-o2-supclose-506.md](x10-o2-supclose-506.md) Theorem 3.3 and
  Theorem 4.1 with `R-O2SC-1..10` (**proved there, audited**; the union
  bound over models is repaired by `R-O2SC-2`).
* The Pinsker floor and the exact one-word formula:
  [x10-o2-supclose-506.md](x10-o2-supclose-506.md) Lemma 5.1 (with
  `R-O2SC-7`), Theorem 2.2, Lemma 2.3 (**proved there, audited**).
* `(I)` is refuted at the ladder for the audited route:
  [x10-o2-support-506.md](x10-o2-support-506.md) Theorem 6.1 with
  `R-O2SU-1..7` (**imported audited**).

### 1.3 Not repeated

Recorded failed approaches are not retried: the sup-norm union bound over
the simplex, deriving the selection from `(DET)`, treating the profile
maximum as a `sqrt(J t)` fluctuation, using the unproved `26/h^2` constant
([x10-o2-uniform-506.md](x10-o2-uniform-506.md) §7), and the general-mixture
use of `K_1` ([x10-o2-supclose-506.md](x10-o2-supclose-506.md) §7). The
weight clause `(I)` is not reopened for the audited route.

## 2. The calibrated margin

**Definition 2.1 (the rules). [proved here, definitions]**
For `M >= 0` the `M`-rule is the selection rule of Sec. 1.1 with margin `M`.
Since `loglik(W) >= max - M` is the same condition as
`2 (max - loglik(W)) <= 2M`, the `M`-rule is exactly the likelihood-ratio
threshold rule with threshold `T = 2M` on `2 (loglik(max) - loglik(W))`.
A *profile-calibrated* rule is an `M`-rule whose `M` is calibrated by the
profile e-value bound of Sec. 1.2.

**Lemma 2.2 (calibration). [proved here from imported audited]**
In the setting of Sec. 1, on the e-value event
`E_x = {max_{W,beta} sum_r log(p_beta/q) <= G(x)}` (probability
`>= 1 - e^{-x}`),

```
max_W loglik(W) - loglik(G) <= G(x),                               (2.1)
```

because `loglik(G) >= sum_r log q(Y_r)` (`beta*` is feasible for `G`).
Consequently

1. every `M`-rule with `M >= G(x)` has `G` among its candidates on `E_x`,
   for every `J`, `L`, `S` and mass vector;
2. `M = G(x)` is the smallest margin for which this follows from the
   profile bound alone: for `M < G(x)` the event `E_x` gives no bound on
   `max - loglik(G)` below `G(x)`;
3. `G` is finite and independent of `h`: at `L = 400`, `J = Jmax`,
   `x = 50`, `G(50) in (146.77, 146.78)` (**computed exact**), so the
   calibrated margin is below `L = 400` by more than `253`.

*Proof.* (1) and (2) are (2.1). (3): `G(50) = 51 + 2 ln(1944000 Jmax) +
18 ln 2` with `Jmax = 629155200000`; the brackets are verifier Block B.
`[]`

The margin `O(1)` rule of the packet is therefore the `M`-rule with
`M = G(50)` (or any constant `M >= G(x)`), and the profile-calibrated
likelihood-ratio rule is the same rule: there is no second rule to
calibrate, only the constant `M`.

## 3. The exact criterion at the calibrated margin

**Theorem 3.1 (criterion at `M = G(x)`). [proved here from imported audited,
narrowed by `R-O2SR-5`]** Let `M = G(x)`. If for every strict submodel `W`
(`|W| < c_G`, `k = |W|`)

```
J kappa(W) - M > sqrt(2 J chi2_max(W) t) + (2/3) B t + 3
                  + (k-1) ln(3 J) + ln 7,                          (3.1)
chi2_max(W) = max_beta chi2(q||p_{W,beta}),
```

then, with probability at least `1 - e^{-x} - 7 e^{-t}`, every strict
submodel is outside the margin and `G` is a candidate, so the `M`-rule
selects a model of size at least `c_G` (it selects `G` if `G` is the
lexicographically first size-`c_G` candidate, `R-O2SR-5`).

*Proof.* Theorem 4.1(1) of [x10-o2-supclose-506.md](x10-o2-supclose-506.md)
with `R-O2SC-2` (the sum over the at most `7` strict submodels gives
`7 e^{-t}`), and Lemma 2.2(1) for the candidate property of `G`. `[]`

R-O2SR-5 (audit, 2026-12-22). The selection conclusion needs two
bookkeeping inputs that the proof does not supply. (a) The "at most `7`"
strict submodels are the subsets of `G`; the candidate family contains every
model of at most three words from the `4^{|U|}` available words, so a
union bound over all of them has `ln(#models)` (at most `ln(43744)` at
`|U| = 3`), not `ln 7`. (b) A model `W' != G` of the *same* size `c_G` that
is within `M` of the maximum and lexicographically first is selected by the
rule, and (3.1) only covers `|W| < c_G`. The theorem's conclusion is
therefore narrowed: under (3.1) the rule selects a model of size at least
`c_G` (and `G` if `G` is the first size-`c_G` candidate). A same-size `W'`
misses a true word of mass `beta*_w`, and its outside mass is
`s_{W'} >= beta*_w`, so whether it is separated is part of the open
mass-deficit question of Sec. 6.

**Theorem 3.2 (exact thresholds at `L = 400`). [proved here from Theorem
3.1; computed exact, verifier Block C]** At `L = 400`, `J = Jmax =
629155200000`, `x = 50`, `t = 50 ln 2`, the criterion (3.1) is certified
with the proved constants for

```
h <= H_1 = 32767      (one-word submodel, kappa >= 20 s^2 for s <= 1/400,
                      Pinsker floor beyond, chi2 <= K_2 s^2),
h <= H_2 = 2286       (one-word submodel, kappa >= (98/75) s_W^2,
                      chi2 <= K_2 s^2),
```

and, with the exact one-word variance `chi2 = K_1 s^2` at one differing
coordinate (`|U| = 1`) and the limit coefficient `K_1/2` (not a proved
finite-`s` lower bound, `R-O2SC-4`), `h <= H_1* = 117540` (computed exact
only). Both sides of every threshold
are pinned: the criterion holds at `H_i` and fails at `H_i + 1`. In the
same bookkeeping with the margin `M = L` the values are `32129`,
`2282` and `105178`, so the calibrated margin improves them by exactly
`638`, `4` and `12362` (these are not the quoted values of `R-O2SC-6`,
`32203`, `2283`, `106435`, which use a slightly different convention; the
comparison above is like for like). Every one of these is far below
`H_0 = 3014267`.

*Proof.* Theorem 3.1 with `kappa(W) >= 20 s_W^2` (Lemma 2.3 of supclose,
at `s_W >= 1/h`) or `kappa(W) >= (98/75) s_W^2` (Lemma 5.1 there), the
variance bound `chi2 <= K_2 s_W^2` (Theorem 2.2 there), `s_W >= 1/h`,
`J <= Jmax`, `k <= 3`; the threshold comparison is the exact quadratic
inequality with rational log brackets (verifier Block C). `[]`

R-O2SR-4 (audit, 2026-12-22). Three range restrictions are missing.
(i) `kappa >= 20 s_W^2` is Lemma 2.3 only for `s_W <= 1/400`; at `s = 1/48`
the exact value is below `20 s^2` (audit verifier Block C). The proof is
repaired by a case split: for `s_W <= 1/400` use Lemma 2.3 (the criterion
is increasing in `s` above `1/h`); for `s_W >= 1/400` use the Pinsker
floor, whose criterion at `1/400` is already satisfied at `h = H_1`
(checked exactly). (ii) `chi2_max(W) <= K_2 s_W^2` is Theorem 2.2 for a
one-word `W` only; for a two-word `W` it is false: at
`G = {(0,0),(0,1),(1,1)}`, `beta* = (4/10,5/10,1/10)`,
`W = {(0,0),(0,1)}`, `s_W = 1/10`, the exact maximum is
`876552376/18275625 = 47.96... > K_2 s_W^2 = 29.34...` (audit verifier
Block C). The `H_2` row is narrowed to one-word submodels. (iii)
`chi2 = K_1 s^2` is exact only at one differing coordinate
(`|U| = 1`, Theorem 2.2); `H_1*` is narrowed there and remains computed
exact only.

**Remark 3.3. [proved here]** The thresholds of Theorem 3.2 are not a
uniform range: `H_1` uses the one-word submodel only, `H_2` the Pinsker
floor for a one-word submodel, and `H_1*` an unproved coefficient at
`|U| = 1`. None of them reaches `H_0`; the reason is Sec. 4.

## 4. The exact mean obstruction at the calibrated margin

**Lemma 4.1 (`KL_1` is increasing). [proved here]** With
`q_s = (1-s) p + s r` on one coordinate (`p = q_{w_1}`, `r = q_{w_2}`),

```
KL(q_s || p) =: KL_1(s),      d/ds KL_1(s) = KL(r||p) + KL(p||q_s) - KL(r||q_s).
```

The derivative is `>= 0` (the lemma's conclusion), by convexity of
`s -> KL(q_s||p)` and derivative `0` at `s = 0`; see `R-O2SR-1`.

*Proof.* `d/ds KL(q_s||p) = sum (r-p) ln(q_s/p) = sum (r-p) ln q_s
- sum (r-p) ln p` and `sum (r-p) = 0`; the exact identity is
`d/ds KL(q_s||p) = KL(r||p) + KL(p||q_s) - KL(r||q_s)`. Positivity also
follows directly: `s -> KL(q_s||p)` is convex (`KL` is convex in its first
argument and `q_s` is affine) and its derivative at `s = 0` is `0`. `[]`

R-O2SR-1 (audit, 2026-12-22). The delivered last step claimed
`sum r ln(q_s/p) = KL(r||p)`; the missing term is `-KL(r||q_s)` (exact
log-linear check at `s = 1/3` in the audit verifier). The monotonicity of
`KL_1` is unaffected (convexity, derivative `0` at `0`).

**Lemma 4.2 (`kappa` upper bound). [proved here]** Let `G = {w_1, w_2}` be a
two-window component with `M_G <= h` and masses `(M_G - m, m)`, so
`s = m/M_G`, and let `W = {w_1}` be the one-word strict submodel. Then

```
kappa(W) <= KL(q||q_{w_1}) = d KL_1(s),   s >= 1/h,                 (4.1)
```

with `d` the number of coordinates at which `w_1` and `w_2` differ.

*Proof.* `kappa(W) = min_beta KL(q||p_beta) <= KL(q||q_{w_1})` at
`beta = e_{w_1}`, and `q = (1-s) q_{w_1} + s q_{w_2}` is `q_s` on each of
the `d` differing coordinates, so `KL = d KL_1(s)` (Theorem 2.2's last
line); `s >= 1/h`. The delivered `KL_1(s) <= KL_1(1/h)` had the wrong
direction (`s >= 1/h` and `KL_1` is increasing); what is used below is
`KL_1(s) <= KL_1(1/Hs)` for `s <= 1/Hs`. `[]`

R-O2SR-2 (audit, 2026-12-22). `kappa(W) = KL_1(s)` needs `d = 1`
(`R-O2SC-4`); for `d >= 2` the value is `d KL_1(s)`, and the chain
`KL_1(s) <= KL_1(1/h)` is false since `s >= 1/h`. The statement is
narrowed to (4.1).

**Theorem 4.1 (mean obstruction). [proved here; computed exact, verifier
Block C]** At `L = 400`, `Jmax = 629155200000`, for every `h >= Hs` with
`Hs = 144493` (`J KL_1(1/Hs) <= G_lo + A_lo < J KL_1(1/(Hs-1))`, both sides
pinned) and every instance of Lemma 4.2 with `s <= 1/Hs` and `d = 1`, and
for every margin `M >= G(x)`,

```
Jmax kappa(W) <= G(x) + A(t),      A(t) = (2/3) B t + 3 + 2 ln(3 Jmax) + ln 7,
                                                                  (4.2)
```

so (3.1) fails: no margin satisfies the mean condition. With the limit
coefficient `(K_1/2)/h^2` in place of `KL_1(1/h)` the corresponding boundary
is `Hcrit = 144503` (the two agree to `10`, the difference being the
bracket widths and `KL_1(s) < (K_1/2) s^2` at finite `s`, `R-O2SC-4`).

*Proof.* `kappa(W) <= KL_1(s) <= KL_1(1/Hs)` (Lemma 4.1, Lemma 4.2 with
`d = 1`, `s <= 1/Hs`), `Jmax KL_1(1/Hs) <= G+ A` by the pinned comparison,
and `M >= G(x)`. `[]`

R-O2SR-3 (audit, 2026-12-22). At `d >= 2` the bound `kappa(W) <= KL_1(s)`
is false (Lemma 4.2 gives `d KL_1(s)`), and the theorem is narrowed to
`d = 1`. It is not a technicality: at `h = Hs` and `d = 2` the claimed
conclusion fails, `Jmax 2 KL_1(1/Hs) > G + A` (exact brackets, audit
verifier Block C). For `d = 2, 3` the obstruction would start at a smaller
`h`; that case is not proved here.

**What this means. [proved here]** With the calibrated margin the selection
step is certified up to `H_1 = 32767` (Theorem 3.2) and the mean obstruction
starts at `Hs = 144493` for instances of mass deficit at most `1/Hs`
(Theorem 4.1). Neither number is `H_0`; the range in between is governed by
the mass deficit `s`, see Sec. 6.

## 5. The rule-independent two-point obstruction

**Theorem 5.1 (two-point, every selection rule). [proved here]**
Let `q_1`, `q_2` be the read laws (1.1) of two possible instances with true
components `G_1 != G_2`, and let `R` be any selection rule (any function of
the `J` reads). Then

```
P_{q_1^J}(R != G_1) + P_{q_2^J}(R != G_2) >= 1 - TV(q_1^J, q_2^J)
                                              >= 1 - sqrt(1 - rho^J),
rho = sum_y sqrt(q_1(y) q_2(y)),                                    (5.1)
```

and for `rho in (0,1]`, `sqrt(1 - rho^J) <= sqrt(J (1-rho))`, hence

```
P_{q_1^J}(R != G_1) + P_{q_2^J}(R != G_2) >= 1 - sqrt(z),
z = J (1 - rho).                                                    (5.2)
```

In particular a pinned `z <= (1-eta)^2` gives a sum of errors at least
`eta` (so `z <= 1/4` gives at least `1/2`).

*Proof.* The first inequality is Le Cam's two-point bound. The second is
the Hellinger bound `TV <= H`, `H^2 = 1 - rho_J`, at the product level
`rho_J = rho^J`. For (5.2): Bernoulli, `(1-u)^J >= 1 - J u` for `u in [0,1]`,
gives `rho^J >= 1 - J(1-rho)`, hence `H^2 <= J(1-rho)`; replacing
`1-rho` by its certified upper bound `1-rho_hi` gives `z = J(1-rho_hi)`. `[]`

**Remark 5.2 (the theorem is rule-independent and the model choice is irrelevant).**
No margin, no penalty, no profile calibration and no threshold enters
(5.1): the bound is on the sum of the error probabilities over the two
instances for *every* rule. It is the exact obstruction of the packet's
question in the sense that it shows the rule cannot be the lever; the
lever is the read law, i.e. the instance, i.e. `s`.

### 5.1 The same-deficit pair and its exact constants

**Definition 5.3 (the same-deficit pair). [proved here]** Fix `h`, an even
`m >= 2`, `s = m/h`, and `|U| = 2` with words `w_1 = (0,0)`, `w_2 = (0,1)`,
`w_3 = (1,1)` (`d(w_2,w_3) = 1`). Instance 1: `G_1 = {w_1, w_2}` with masses
`(h-m, m)` and read law `q_1 = (1-s) q_{w_1} + s q_{w_2}`. Instance 2:
`G_2 = {w_1, w_2, w_3}` with masses `(h-m, m/2, m/2)` and read law
`q_2 = (1-s) q_{w_1} + (s/2) q_{w_2} + (s/2) q_{w_3}`. Both components have
total mass `h` and mass deficit `s`, `c_G <= 3` and diameter `<= 2`.

**Theorem 5.4 (exact two-point constants). [proved here for the identity;
computed exact, verifier Block E]** For the pair of Definition 5.3,

```
KL(q_1||q_2) = c_2 s^2 + c_3 s^3 + c_4 s^4 + O(s^5),
c_2 = (1/8) sum_y (q_{w_3}(y)-q_{w_2}(y))^2/q_{w_1}(y) = 263322668/731025,
c_3 = -2824963528142336/7125300675,   c_4 = 3810929290122005033696/7716700631025,
```

and `z = J(1-rho)` has the exact rational brackets of verifier Block E; at
`J = Jmax`, `L = 400`:

| `h` | `m` | `z` pin | consequence |
|---|---|---|---|
| `H_0 = 3014267` | `1` | `(6, 7)` | `1 - sqrt(z)` negative: no conclusion |
| `H_0` | `2` | `(24, 25)` | no conclusion at `Jmax` |
| `H_0` | `4` | `(99, 100)` | no conclusion at `Jmax` |
| `10^7` | `2` | `(2, 3)` | no conclusion |
| `10^5` | `4`, `J = 30L` | `< 1/100` | sum of errors `>= 9/10` |
| `60215014` | `4`, `J = Jmax` | `<= 1/4` | sum of errors `>= 1/2` |
| `6915` | `4`, `J = 30L` | `<= 1/4` | sum of errors `>= 1/2` |

The thresholds are exact: `z > 1/4` at `h = 6914` (`J = 30L`) and at
`h = 60215013` (`J = Jmax`).

R-O2SR-6 (audit, 2026-12-22). The `J = Jmax`, `m = 4` row is
`h = 60215014`, not `60191641`: the delivered verifier used an *upper*
bracket of the affinity in `z = J(1-rho_hi)`, which only *lower*-bounds
the true `z = J(1-rho)`; at `h = 60191641` the true value is
`z = 0.250194... > 1/4` (audit verifier Block E). With two-sided brackets
at scale `10^40` the exact thresholds are `6915` (`J = 30L`) and
`60215014` (`J = Jmax`), each pinned from both sides. The heading
"tightest" is not proved and is renamed: Definition 5.3 is one
same-deficit pair. At the audited ladder masses the bound is
vacuous: `KL(q_{V_2}||q_{V_3}) in (0.34, 0.35)` and `z > 81/19` at
`J = 30L` (**computed exact**); at `s = 1/2` the same.

**Remark 5.5 (what this decides). [proved here]** At `J = 30L` and mass
deficit `s = 4/h` the selection step is obstructed, for every rule, for
every `h >= 6915`; at `J = Jmax` the same holds for `h >= 60215014`. The
first range starts below the certified `H_1 = 32767` (at a different `J`,
so there is no conflict: `H_1` is computed at `J = Jmax`), and it covers
`H_0`; the second starts far above `H_0`. The obstruction weakens as
`s` grows and disappears at the audited masses. Whether mass vectors with
`s` small are realizable on `R2_small` is the open question of Sec. 6.

## 6. The mass-deficit floor and what remains open

**Imported floor. [imported audited]** `s = (M_G - m_max)/M_G >= 1/h`:
`M_G <= h` and `m_max <= M_G - 1` (`c_G >= 2`), and `s = 1/h` is not
attained ([x10-o2-uniform-506.md](x10-o2-uniform-506.md) `R-O2U-7`,
**imported audited**). No bound beyond `1/h` is recorded.

**What is open. [open]** The exact minimum of `s` on `R2_small`. It is the
only remaining lever of the selection question (Theorem 5.1): an instance
with `s <= 1/Hs = 1/144493` obstructs every margin (Theorem 4.1), an
instance with `s <= 2/60215014` obstructs every rule at `J = Jmax`
(Theorem 5.4), and the recorded floor `s >= 1/h` excludes none of these for
`h >= 144493`. Whether `R2_small` admits mass vectors with `s` small is the
same question as the realizability of the local data of Definition 5.3,
which the O2 series records as open.

## 7. What is proved and what remains for `O2`

**Proved here.** Lemma 2.2 (calibration), Theorem 3.1 (criterion at the
calibrated margin, under `R-O2SR-5`), Theorem 3.2 (the `H_1` row with the
case split of `R-O2SR-4`; the `H_2` row at one-word submodels; `H_1*` is
computed exact only), Remark 3.3, Lemma 4.1 (with `R-O2SR-1`), Lemma 4.2
(narrowed by `R-O2SR-2`), Theorem 4.1 (mean obstruction at `d = 1`,
`R-O2SR-3`), Theorem 5.1 (two-point), Remark 5.2, Definition 5.3, Theorem
5.4 (the coefficient identity and the bracket comparisons), Remark 5.5.

**Imported audited.** The setting, `R2_small`, `|U| <= 3`, the cluster
lemma, the selection rule, `(DET)`, `J <= m <= 60 L Kguard`,
`Var(ell) <= chi2`, the `h`-uniform floor and profile e-value bound, the
localized Bernstein bound and the exact criterion (with `R-O2SC-2`), the
Pinsker floor and the one-word formula, and the `(I)` refutation for the
audited route.

**Computed exact (evidence only).** `G(50)`, `B`, `t`, `A`; the thresholds
`H_1`, `H_2`, `H_1*`, `Hcrit`, `Hs` and the audited-margin values; the KL
series coefficients and the `z` pins of Theorem 5.4.

**Open.** The exact minimum of the mass deficit `s` on `R2_small` (the only
remaining lever, by Theorem 5.1); the sup over weights for `h < H_0`; the
whole of `(SUP')` on `R2_open`; the weight clause `(I)` for a different
estimator; the branch `X8'` with `(P-complete)` and `(P-sound)`; `O2`,
`E13` and milestone 2. `O2` stays **OPEN**.

## 8. Failed approaches

* **Closing the sup over weights by a smaller margin alone.** Reducing
  `M` from `L` to `G(x)` improves the exact thresholds only from `32129` to
  `32767` (one word), `2282` to `2286` (floor) and `105178` to `117540`
  (limit): the additive Bernstein term `(2/3) B t + 3 + (k-1) ln(3J) + ln 7`
  and the fluctuation, not the margin, dominate. The mean obstruction of
  Theorem 4.1 shows that no margin repairs the small-`s` instances.
* **A selection rule chosen to prefer the larger model.** It cannot beat
  Theorem 5.1: the bound is on the sum of the errors over two instances and
  every rule pays it (Remark 5.2).
* **A rule calibrated by the observed profile curvature.** The threshold
  enters the upper-bound side only through `G(x)` (Lemma 2.2), and the
  obstruction is a two-point statement about the laws, independent of the
  threshold.
* **Treating `s = 1/h` as attained, or `kappa(W) = KL_1(s)`.** Both are
  removed claims (`R-O2U-7`, `R-O2SC-4`, `R-O2SC-5`); this note uses only
  `s >= 1/h` (`R-O2U-7`) and `kappa <= KL_1`.

## 9. Ledger

* **Question.** On `R2_small` below `H_0`, is there a different selection
  rule (margin `O(1)`, or a profile-calibrated likelihood-ratio threshold)
  that can be certified, and if not, what is the exact obstruction?
* **Result.** The two rules coincide, and the calibrated margin is exactly
  `M = G(x) = 146.77...` at `L = 400`, `J = Jmax` (Lemma 2.2). With the
  proved constants the criterion certifies `h <= 32767` (one word) and
  `h <= 2286` (floor, one word), and at most `h <= 117540` at `|U| = 1`
  with the unproved limit coefficient; all far below `H_0 = 3014267`. For
  every instance with mass deficit `s <= 1/144493`, `d = 1`, and every
  margin `M >= G(x)` the mean separation cannot be paid (Theorem 4.1). The selection step is obstructed for every
  rule: the two-point bound gives a sum of errors at least `1/2` for
  `h >= 6915` at `J = 30L` and for `h >= 60215014` at `J = Jmax` at mass
  deficit `4/h` (Theorem 5.4). The recorded floor is `s >= 1/h`
  (`R-O2U-7`), and the exact minimum is open.
* **Epistemic class.** Proved in this note: Lemma 2.2, Theorem 3.1 (under
  `R-O2SR-5`), Theorem 3.2 (the `H_1` row with the case split of `R-O2SR-4`;
  the `H_2` row at one-word submodels), Lemma 4.1 (monotonicity; the
  delivered identity is corrected by `R-O2SR-1`), Lemma 4.2 (narrowed by
  `R-O2SR-2`), Theorem 4.1 (at `d = 1`, `R-O2SR-3`), Theorem 5.1, Theorem
  5.4 (the identity), Remark 5.2. Imported audited: the setting and the
  cited bounds.
  Computed exact: the threshold table and the `z` pins. Open: the minimum
  of `s` and everything listed in Sec. 7. No general lower bound for
  `O(nL)` algorithms is claimed.
* **Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `L >= 400`;
  `S in C_506 cap R2`; `R2_small` (`c_G <= 3`, diameter `<= 2`);
  `tau > 2`; the exact cluster of Lemma 4.1; `Uhat = U` where the selection
  rule is used; `J <= m <= 60 L Kguard`; the local mass vectors of
  Definition 5.3 are not shown realizable.
* **Evidence.** The proofs above and
  [`verify_506_x10_o2_selrule.py`](verify_506_x10_o2_selrule.py) (`330`
  exact checks by default, `--slow` adds a monotone scan, thirteen semantic
  mutations).
* **Failed approaches.** Recorded in Sec. 8.
* **Recommended next packet.** The exact minimum of `s` on `R2_small`
  (equivalently: which mass vectors of a component are realizable by a
  primitive word), since Theorem 5.1 reduces every selection-rule question to it;
  and, independently, the exact interior infimum of `kappa(W)/s_W^2`
  (packet (a) of the supclose review).
* **Branch and commit.** `research/506-s50-o2selrule-20261222`, based on
  `origin/optimal-noisy` (merged tip `a873b406`).
