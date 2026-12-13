# Independent audit of the R1 argmax note before merge into `optimal-noisy` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit**, session 50, 2026-12-13, branch
`research/506-s50-r1argmaxaudit-20261213`, based on
`origin/research/506-s50-r1argmax-20261213` at `1f7dcda6` (unaudited), which is
based on `origin/optimal-noisy` at `b8e7badd`. The audited packet is
[x10-r1-argmax-506.md](x10-r1-argmax-506.md) with verifier
[verify_506_x10_r1_argmax.py](verify_506_x10_r1_argmax.py).
**This audit wrote none of it.**

Headline: the main conclusion survives. The note's Theorem T (`<= 5/16 < 7/8`
success on each mirror for exact-argmax `GROW` at class size `ceil(log2 L)`)
and its Corollary (every `b_max -> infinity` fails) are not refuted by this
audit, and the two new variance lemmas have correct constants. Several
justifications do **not** survive as written, and one is substantial:

- the `CCK` step quotes the `n^{-1/6}` hyperrectangle CLT but cites a
  different paper, and drops the theorem's truncation term, which the note
  does not control; the `n^{-1/6}` rate is not available from its
  fourth-moment input. Using the maxima paper's Theorem 2.2 (the paper the
  note cites) with `γ = e^{-6}/(2C_CCK)` gives a rigorous `n^{-1/8}`
  transfer, at most
  `C_CCK[(L^{-1/8} + L^{-1/4})(ln L)^{3/4} + e^{-6}]`, so the `5/16` bound is
  unchanged and (L6) becomes an explicit condition, e.g.
  `L >= (5000 C_CCK)^8`;
- the gap upper bound `3332/(3375 b_max) < 1/b_max` is arithmetically wrong:
  with the displayed `b_{J*} >= b_max/2` the correct numerator is `6076`, and
  `6076/3375 > 1`. Using the equal-partition fact `b_min >= b_max - 1` gives
  `3038/(3375(b_max-1)) < 1/b_max` for `b_max >= 60`, so the claim is true but
  not by the displayed computation;
- the mean formula omits the pair `(0,9)`: `common` must include
  `y0 d0^2 N_pair(9)` (it is `1` for both mirrors) for the gap formula to be
  exact;
- the Sudakov citation is wrong (`Vershynin, Thm. 8.5.2` is generic chaining;
  Sudakov is Theorem 7.4.1, stated with covering number);
- the CCK transfer display carries spurious `sqrt(n0)` factors;
- the `[F]` labelled instance mixes `c_S = 1` (for `(L4)`) with `c_S = 1/4`
  (for `(L5)`), so the printed `~2*10^13` for `(L4)` is off by the factor `16`.

No headline bound, mirror, or open-set statement changes. No general word-RAM
or cell-probe lower bound is claimed by the audited note or by this audit;
`R_rem ∪ N_rem` remains open; milestone 2 is not achieved. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered.

Companion finite verifier (this audit's own, independent):
[verify_506_x10_r1_argmax_audit.py](verify_506_x10_r1_argmax_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness; exhaustive or
deterministic checks labelled finite evidence for the listed instances only).
257 checks.

## 0. Verdict summary

| # | Item | Verdict |
|---|---|---|
| 1 | `GROW` class and "exact class sums free" match Theorem G | PASS (§1) |
| 2 | Sudakov: hypotheses and application | PASS with repair (R-T2; §2.1) |
| 3 | Borell-TIS: hypotheses and constant | PASS (§2.2) |
| 4 | CCK: exact hypotheses, dimension, dependence, moments | PASS with repair (R-T3; §2.3) |
| 5 | CCK approximation error small enough to transfer the Sudakov bound | PASS with repair (R-T3; §2.3-2.4) |
| 6 | Minimum pairwise distance `d_min` | PASS (§3.1) |
| 7 | The gap (`pairsum <= 6`, gap `< 1/b_max`) | PASS with repair (R-T1; §3.2) |
| 8 | Variance bounds and every constant (`c1`, `c2`) | PASS (§4; verifier label R-T5) |
| 9 | Corollary: every `b_max -> infinity`, no range gap | PASS with repair (R-T4, R-T6; §5) |
| 10 | `L0(C_s)` explicit and correct | PASS with repair (R-T3, R-T5; §6) |
| 11 | Verifier coverage | PASS with repair (R-T5; §7) |
| 12 | Status honesty | PASS with repair (R-T6; §8) |
| 13 | What changes in gap-map leaf O3 | PASS: nothing closes; record the GROW case (§8) |

## 1. Interface: the `GROW` class is Theorem G's, not a weaker one

Definition `GROW(M,C_W)` of the growing-class note (audited, repairs
R-B1-R-B8) is: a lag partition of `A_9 = {1,...,L-1}\{L-9}` into `M`
consecutive classes with sizes `floor/ceil((L-2)/M)`; stage 1 computes the
exact normalized sums `S_J/|J|` by any method; it selects an argmax class;
stage 2 outputs any lag in that class by any computation with any reuse of
the reads; total work at most `C_W n L`.

The audited note fixes `s = ceil(log2 L)`, `M = ceil((L-2)/s)` and the same
partition (its Section 0), and Theorem T quantifies over every
`GROW(M,C_W)` estimator for that partition. This is literally a member of the
growing note's class: `M >= 2` for `L >= 2`, the partition is the equal
consecutive one, stage 1 is free in the proof, and neither stage 2 nor `C_W`
is used. The success event ("outputs the spike lag") implies the argmax class
is the class `J*` of the spike, which is exactly the event the proof bounds
(`(FAIL)`). Giving the anchor `x = 9` gratis and fixing `h = B = L` only
strengthen the estimator. **PASS.**

One inherited convention (not a defect of this note, already recorded in the
growing audit Section 1): `(P-complete)` asks for a certificate for a rotation
of `S`, while the theorem bounds the probability of the spike lag. Under the
anchored-candidate convention (`N_3(a) = 1` iff `g_a` is a rotation of `S`)
the two events coincide.

## 2. The three standard theorems

### 2.1 Sudakov

The note cites "Vershynin, *High-Dimensional Probability*, Thm. 8.5.2". In
the first edition Theorem 8.5.2 is not a theorem (8.5.2 is a subsection
heading in Section 8.5, and Exercise 8.5.2 is a `gamma_2` exercise); in the
second edition Theorem 8.5.2 is the generic chaining bound. Sudakov's
minoration is **Theorem 7.4.1** in both editions and is stated with the
covering number `N(T,d,eps)`:

```
E sup_{t in T} X_t >= c eps sqrt(log N(T,d,eps)).
```

The note states the packing-number form. That form is a valid consequence
(apply the theorem to a maximal `eps`-separated subset, for which the
covering number at `eps` is its cardinality), and in the application the
covering number at `eps = d_min/2` is at least `Q` directly, because the `Q`
points of `𝒬` are pairwise at distance `>= d_min > eps`, so each
`eps`-ball contains at most one of them. Hence
`E sup >= c_S (d_min/2) sqrt(log Q)` is valid. The process `(Ĥ_j)` is a
finite centred Gaussian process and the canonical metric is used.
**PASS with repair R-T2** (citation only).

### 2.2 Borell-TIS

(S-BT) is the standard one-sided Borell-TIS inequality for a centred Gaussian
process with `sigma_+^2 = sup_t Var(G_t) < infinity`:
`P(sup G <= E sup G - t) <= exp(-t^2/(2 sigma_+^2))`, `t >= 0`
(Borell 1975; Tsirelson-Ibragimov-Sudakov 1976). In the application `T` is
finite, `sigma_+^2 <= c2 L/(b_max n0) < infinity`, and `t = (E sup)/2 >= 0`
because `E sup >= 0`. The step `P(sup > (E sup)/2) >= 3/4` follows when
`(E sup)^2/(8 sigma_+^2) >= ln 4`, which is the note's concentration
condition. **PASS.**

### 2.3 CCK: the substantial repair

**What is cited.** The note cites "Chernozhukov-Chetverikov-Kato, *Gaussian
approximations and multiplier bootstrap for maxima of sums of high-dimensional
random vectors*, Ann. Statist. 2017, Thm. 2.1". That paper is
arXiv:1212.6906, published in *Ann. Statist.* **41 (2013)**, 2786-2819; its
Theorem 2.2 gives a Kolmogorov bound of order
`n^{-1/8}(M_3^{3/4} v M_4^{1/2}) log^{7/8}(pn/gamma) + ...`, not the quoted
rate.

**What is quoted.** The displayed bound
`((log Q)^{7/2} B / sqrt(n))^{1/3}` is the first term of Theorem 2.1 of the
hyperrectangle CLT paper (Chernozhukov-Chetverikov-Kato, *Central limit
theorems and bootstrap in high dimensions*, arXiv:1412.3661; published
version *Ann. Probab.* 45 (2017)). In the abstract form, with
`X_1,...,X_n` iid centred in `R^p`, `S = n^{-1/2} sum_i X_i`,
`L_n = max_j n^{-1} sum_i E|X_ij|^3`, and

```
M_{n,X}(phi) = n^{-1} sum_i E[ max_j |X_ij|^3 1{ max_j |X_ij| > sqrt(n)/(4 phi log p)} ],
M_n(phi) = M_{n,X}(phi) + M_{n,Y}(phi),
```

Theorem 2.1 states (for every admissible parameter `A >= L_n`)

```
rho_n(Are) := sup_{A hyperrectangle} |P(S in A) - P(G in A)|
   <= K1 [ (A^2 log^7 p / n)^{1/6} + M_n(phi_A)/A ],
   phi_A = K2 (A^2 log^4 p / n)^{-1/6}.
```

**The gap.** The note's (S-CCK) is the first term with `A = L_n = B`
(`B <= 20000`), and omits `M_n(phi_A)/A`. The omitted term is not bounded in
the note. From the only moment inputs it has (`E|X_j|^3 <= 20000`,
`E|X_j|^4 <= 531441`), the crude bound is
`M_n <= E[max_j |X_j|^3] <= sum_j E|X_j|^3 <= 20000 Q`, so
`M_n/A <= Q`, which is vacuous. Even optimising `A` with the fourth moment
bound does not give a vanishing bound (the balance gives `A ~ Q^{3/5}` and a
first term of order `Q^{1/5} n^{-1/6} = L^{1/30}` up to logs). So the quoted
Gaussian approximation does not follow from the cited theorem and the note's
inputs.

**Why the `n^{-1/6}` form is not available from the note's inputs.** The
hyperrectangle CLT (Proposition 2.1) needs a tail scale `B_n` with
`E[(max_j |X_j|/B_n)^q] <= 2` for some `q > 0`, and its second term is
`(B_n^2 log^3(Qn)/n^{1-2/q})^{1/3}`. The only moment input is the
fourth-moment bound `E|X_j|^4 <= 531441`, which gives
`E[max_j |X_j|^4] <= Q 531441`; this yields `(E.2)` only for `q <= 4`. At
`q = 4` the second term is at least
`(729 Q^{1/2} log^3/n^{1/2})^{1/3} = 9 Q^{1/6} log/n^{1/6}`, which is
`~ log^{2/3}`, not small. So the `n^{-1/6}` rate is not established from the
fourth-moment bound alone (it would need a high-moment or exponential-tail
bound the note does not prove).

**Exact repair: use the paper the note cites.** The maxima paper's
Theorem 2.2 (Ann. Statist. 41 (2013)) is exactly for `max_j S_j`: with
`c1 <= E[x_ij^2] <= C1` (here the coordinates are scaled to variance `1`),
`M_k = max_j (E|X_ij|^k)^{1/k}`, `u(γ)` the `1-γ` quantile of
`max_j |X_ij|`, and `C` an absolute constant,

```
rho <= C { n^{-1/8}(M_3^{3/4} v M_4^{1/2}) log^{7/8}(Q n/γ)
           + n^{-1/2} log^{3/2}(Q n/γ) u(γ) + γ }.
```

By (I-R1)/Lemma HC, `M_3 <= 20000^{1/3}` and `M_4 <= 531441^{1/4}`, so
`M_3^{3/4} v M_4^{1/2} <= max(20000^{1/4}, 27^{1/2}) < 12`. By the fourth
moment and a union bound, `u(γ) <= (Q 531441/γ)^{1/4} = 27 γ^{-1/4} Q^{1/4}`.
Take `γ = e^{-6}/(2C_CCK)` (absorbed in `C_CCK`). For
`Q <= 2L/ln L`, `n0 >= L ln L`, `log(Q n0/γ) <= 4 ln L` (for large `L`), the
terms are at most

```
C_CCK L^{-1/8} (ln L)^{3/4},
C_CCK L^{-1/4} (ln L)^{3/4},
C_CCK e^{-6},
```

using `T^{3/4}/L^{1/8} <= 2` at `T = ln L` (maximum at `T = 6`). All go to
`0`, so `err <= 1/16` once

```
L^{1/8} >= 2600 C_CCK (ln L)^{3/4}   and
L^{1/4} >= 16500 C_CCK (ln L)^{3/4}  and
ln L >= ln(4 C_s) + 6,
```

an explicit condition on `L`; in particular `L >= (5000 C_CCK)^8` suffices
(for `C_CCK >= 1`, `C_s` fixed). This replaces (L6)
`L >= (9664 C_CCK)^12`; the constant and exponent change, the existence of
an explicit `L0` does not, and the `5/16` conclusion is unchanged.
**PASS with repair R-T3.**

### 2.4 The transfer display

The note writes `S_j = sqrt(n0)(Z_j - Z_{J*})/sigma_j`,
`G = sqrt(n0) Ĥ_j/sigma_j` and `x = sqrt(n0) tau_+`. This is off by a factor
`sqrt(n0)`. With `sigma_j^{per-read} = sqrt(Var(D_{rj})) = sqrt(n0) sigma_j`
the scaled summands have variance one, and

```
S_j = n0^{-1/2} sum_r Y_{rj} / sigma_j^{per-read}
    = (Z_j - Z_{J*}) / sigma_j,
G_j = Ĥ_j / sigma_j,
x   = tau_+.
```

The final inequality (TRANS) and the `5/16` conclusion are correct with this
correction; only the display is wrong. The event
`max_j (Z_j - Z_{J*})/sigma_j > tau_+` implies `X_j > X_{J*}` for some `j`
because `tau_+ >= gap_j/sigma_j`. **PASS with repair R-T3** (display).

## 3. `d_min` and the gap

### 3.1 Minimum pairwise distance

`d_min = sigma_- = sqrt(c1 L/(b_max n0))`. For `j,k in 𝒬`,
`||Ĥ_j - Ĥ_k||_2^2 = Var(Z_j - Z_k) = Var(D_{rj,k})/n0 >= c1 L/(b_max n0)`
by Lemma VL (the two classes are distinct, of sizes in `[b_min,b_max]`).
**PASS.**

### 3.2 The gap

For `J in 𝒬`, `N_3(J) = 0` and `pairsum_J = 0`, so
`gap_J := E X_{J*} - E X_J = y0 d0^2 pairsum_{J*}/b_{J*} + d0^3/b_{J*}` --
provided the pair `(0,9)` is treated as common. It is not in the note's
`common = L y0^3 + 9 y0^2 d0`: by (I-C3) Lemma 4.1,
`P(a) = N_pair(9) + N_pair(a) + N_pair(9+a)`, and `N_pair(9) = 1` for both
mirrors. The term is `y0 d0^2` per lag, independent of `a`, so it cancels
between classes only if it is added to `common` outside the `1/b_J`
normalization (which is what `common` is). **Repair R-T1:**
`common := L y0^3 + 9 y0^2 d0 + y0 d0^2 N_pair(9)`, and `P(a)` stays the
non-common part `N_pair(a) + N_pair(9+a)`.

The lower bound `gap_J >= d0^3/b_max` is then correct. The upper bound is
not:

- as displayed (`1/b_{J*} <= 2/b_max` on both terms)
  `gap_J <= (2744 + 49*6) * 2/(3375 b_max) = 6076/(3375 b_max) > 1/b_max`;
  the note's `3332 = 2744 + 49*6*2` applies the factor `2` only to the pair
  term;
- with the equal-partition fact `b_{J*} >= b_min >= b_max - 1`,
  `gap_J <= (2744 + 294)/(3375(b_max-1)) = 3038/(3375(b_max-1)) < 1/b_max`
  for `b_max >= 60` (`337 b_max > 3375`), which is what (L3) gives.

The note's `tau_+ sigma_+ <= sqrt(c2/c1)/b_max` and (L4) are unchanged by
this repair. **PASS with repair R-T1.**

Lemma P itself is rechecked exhaustively at `L = 6100, 10000, 12345, 65536`
for both mirrors, every interval of length up to `max(s, floor(sqrt(L)/2))`:
the worst pair sum is `4 <= 6`, and the Theta partition has at most 8 bad
classes (`<= 12`). Its stated scope "`b_max <= s`" is narrower than what the
proof gives: the proof only needs `b_max < L - 6018`, which holds for
`b_max <= s` under (L1) and also for the Corollary's `b_max <= sqrt(L)/2`.
**PASS with repair R-T4** (statement scope).

## 4. Variance bounds and constants

**Lemma VL.** I re-derived the degree-3 count: non-progression triples
`{t,t+9,t+9+a}` have a unique representation (a second forward-9 pair forces
`a in {9, L-18}` and the progression `{t,t+9,t+18}`); a class of size `b`
contributes at least `(b-2)L` of them; they are disjoint across the two
classes; each has `|c_T| >= 1/b_max` and `prod v_i >= (59/3600)^3`. Hence
`Var(D_r) >= (2 b_min - 4) L b_max^{-2} (59/3600)^3
>= (L/b_max)(19/10)(59/3600)^3` for `b_max >= 60`. The constant
`c1 = 3902201/466560000000 > 1/524288` is exact. **Correct.**

**Lemma VU.** I re-derived the three degree contributions and the exact total
at `b_min = 45` with coefficient `22`: `224350841/72000000 <= 4`, decreasing
in `b_min` (with the exact degree-1 coefficient `2147/100` it is
`1104244489/360000000`). The clause `b_min >= b_max/2` used throughout is
the equal-partition fact. **Correct**, `c2 = 4`.

Independent finite evidence: I expanded `D_r` exactly (multilinear monomial
coefficients, `Fraction` arithmetic) for both mirrors, several class pairs,
at `(L,M) = (122,2), (200,2), (200,3), (400,6)`, all with
`b_min >= 45` and `b_max >= 60`, and checked
`c1 L/b_max <= Var(D_r) <= 4 L/b_max` in every instance. The smallest
observed ratio `Var/(L/b_max)` is about `8.5*10^{-5}` (lower) and the largest
about `1.9*10^{-4}` (upper), both well inside `[c1, 4]`.

**Constants.** `c1` and `c2` are correct. The audited note's verifier [F]
mixes labelled instances: `4096/(3c1^2) ~ 1.95*10^13` and
`8192/(3c1^2) ~ 3.90*10^13` are the values at **`c_S = 1`**, while
`5760/c1 ~ 6.89*10^8` is the value at **`c_S = 1/4`** (`360/c_S^2 = 5760`).
The note's text "At the labelled instance `c_S = 1/4`, (L4) reads
`b_max >=~ 2*10^13 C_s`" is therefore wrong by the exact factor `16`: at
`c_S = 1/4`, (L4) reads `b_max >=~ 3.12*10^14 C_s`. **Repair R-T5** (label,
not the lemma).

## 5. The Corollary

The two ranges are exhaustive for large `L`: if `b_max <= sqrt(L)/2`
eventually, Theorem T applies once `b_max` exceeds its (L4) threshold and
`L >= L0`; if `b_max > sqrt(L)/2` infinitely often, then along those `L`,
`sqrt(L)/2 >= 715827883 C_s (3+ln L)` eventually (as `ln L <= 14 L^{1/14}`),
so Theorem G applies. There is no gap in between for large `L`, since the
two ranges overlap. Both conclusions are `< 7/8`. This part is correct.

Two repairs:

- **R-T4.** The Corollary says the proof uses the partition only through
  `b_min >= b_max-1`, `b_min >= 45`, `b_max >= 60`, `Q >= sqrt(L)` and
  `b_max >= (L4)`. It also uses Lemma P, whose proof needs
  `b_max < L-6018`; that holds under `b_max <= sqrt(L)/2` for `L >= 2^64`
  but must be listed (and Lemma P's statement extended).
- **R-T6.** "The remaining `GROW` case is exactly bounded class size
  `b_max = O(1)`" is too strong: the complement of `b_max -> infinity` is
  "not tending to infinity", which includes sequences that are unbounded
  but have bounded subsequences. The correct statement is "the remaining
  case is `b_max` not tending to infinity, in particular the open bounded
  case `b_max = O(1)`".

**PASS with repairs R-T4, R-T6.**

## 6. `L0(C_s)`

`L0(C_s)` is defined as the least integer satisfying (L1)-(L6); each holds
eventually, so it is well defined and explicit in `C_s, c_S, C_CCK, c1, c2`.
The arithmetic of (L1), (L4), (L5) is correct as re-derived in Sections 2-4
(and verifier [E], [G]). Three precision points:

1. **R-T5.** The `c_S` labelled instance (audited note Section 4.3): the `(L4)`
   number is a `c_S = 1` value, the `(L5)` number a `c_S = 1/4` value.
2. **R-T5.** "(L2) and (L3) ... implied by (L4)" needs `c_S^2 <= ~2.12*10^11`
   (verifier [G]); the Sudakov constant is certainly small, but the note
   carries `c_S` symbolically. Since `L0` is the least integer satisfying
   the whole list, `(L2)`/`(L3)` are conditions in their own right; the note
   should either say so or add the `c_S` bound.
3. **R-T3.** The `(L6)` threshold is replaced by the `n^{-1/8}` condition of
   Section 2.3 (e.g. `L >= (5000 C_CCK)^8`), not `(9664 C_CCK)^12`.

**PASS with repair.**

## 7. The finite verifier

`python3 docs/research/verify_506_x10_r1_argmax.py` passes (42 checks at
`1f7dcda6`, 45 after the repairs R-T1-R-T5 below). It is exact
(integers/Fraction only). Coverage concerns:

- `[A]` encodes the wrong gap numerator: it checks
  `(2744 + 49*12)/3375 = 3332/3375 < 1`, which is the note's arithmetic,
  not the correct `6076/3375` (with `b_max/2`) or
  `3038/(3375(b_max-1)) < 1/b_max` (with `b_min >= b_max-1`);
- `[F]` mixes `c_S = 1` and `c_S = 1/4` as described (R-T5);
- `[B]`'s `72*(7/5) <= 101` is not used anywhere in the note;
- `[E]` checks one instance `L = 10000` (b = 14) and only exact-length intervals,
  not the general claim or the Corollary's `b_max <= sqrt(L)/2`;
- there is no finite check of the mean formula (which would expose the
  missing `N_pair(9)`), no expansion-level check of Lemmas VL/VU, and no
  check of the gap's `1/b_max` claim.

**PASS with repair R-T5** (fix the `[A]` numerator, split the `c_S` labels,
drop the dead check; the additions of this audit's verifier cover the rest at
finite instances).

## 8. Status honesty and gap-map leaf O3

The audited note is honest about its scope: it claims only a statistical
obstruction for the delimited class `GROW` with exact sums free; it says no
general word-RAM or cell-probe lower bound is proved; it says goal (2) and
milestone 2 are not achieved; it lists what remains (`b_max = O(1)`,
non-argmax/sketch selectors, `B > L`, `R0`, `N_rem`). The `5/16` and `7/8`
numbers are right.

Gap-map leaf O3 (`X9'` on the full near-full band `R1`, only `(P-complete)`
on `W_R1` done, no `(P-sound)`) is not closed by this note, and the note says
so. Correctly, what changes is only one entry in O3's "already ruled out"
list: exact-argmax `GROW` with growing class size is now refuted on each
mirror; O3 stays open for every method outside `GROW` with growing classes,
for `GROW` at bounded class size, and for `(P-sound)`. **PASS.** (Recommendation:
add that one line to O3 in a later gap-map update; this audit does not edit
the gap map.)

Minor wording repairs (R-T6): "exactly bounded class size" (Section 5) and
the bounded-class paragraph of Section 6 ("both the pairwise ratio and the
maximum ratio tend to constants"): with `b = O(1)`, `gap = Theta(1)`,
`sigma_j = Theta(1/sqrt(b C_s ln L))`, so `gap/sigma_j` grows like
`sqrt(ln L)` and the maximum of the `Q` centred fluctuations has expectation
`Theta(1)`; the outcome is a `b_max`- and `C_s`-dependent constant-order
question, not one with ratios tending to constants. It is a heuristic, not a
claim, and should be labelled so.

## 9. Repairs (exact)

Applied to the audited note and its verifier as separate signed commits after
this audit commit.

- **R-T1 (common term and gap, Section 2).** Replace
  `common = L y0^3 + 9 y0^2 d0` by
  `common = L y0^3 + 9 y0^2 d0 + y0 d0^2 N_pair(9)` and add "(the pair
  `(0,9)` is common to every candidate and cancels in the normalized
  difference; `N_pair(9) = 1` for both mirrors)". Replace the gap display
  `gap_J <= (2744 + 49*6*2)/(3375 b_max) = 3332/(3375 b_max) < 1/b_max` by
  `gap_J <= (2744 + 49*6)/(3375(b_max-1)) = 3038/(3375(b_max-1)) < 1/b_max`
  for `b_max >= 60` (using `b_min >= b_max - 1`; using only
  `b_min >= b_max/2` gives `6076/(3375 b_max) > 1/b_max`, so the sharper
  equal-partition fact is needed).
- **R-T2 (Sudakov citation, Section 1).** `Vershynin, HDP, Thm. 8.5.2` ->
  `Thm. 7.4.1`; note that it is stated with the covering number and that the
  packing form follows (or is applied with `N(T,d,d_min/2) >= Q`).
- **R-T3 (CCK and transfer, Sections 1, 4.2, 4.3).** Correct the (S-CCK)
  citation and statement to the maxima paper's Theorem 2.2
  (Ann. Statist. 41 (2013)): `rho <= C_CCK{n^{-1/8}(M_3^{3/4} v M_4^{1/2})
  log^{7/8}(Qn/γ) + n^{-1/2}log^{3/2}(Qn/γ)u(γ) + γ}`. Do not use the
  `n^{-1/6}` hyperrectangle form: its truncation term is uncontrolled, and
  with the fourth-moment bound its tail condition is available only up to
  `q = 4`, where its second term does not vanish. With
  `u(γ) <= 27 γ^{-1/4}Q^{1/4}`, `γ = e^{-6}/(2C_CCK)`, the error is at most
  `C_CCK[L^{-1/8}(ln L)^{3/4} + L^{-1/4}(ln L)^{3/4} + e^{-6}]`; replace
  (L6) by the explicit condition (in particular `L >= (5000 C_CCK)^8`);
  correct the transfer display to `S_j = (Z_j-Z_{J*})/sigma_j`,
  `G_j = Ĥ_j/sigma_j`, `x = tau_+`.
- **R-T4 (Lemma P scope, Sections 2 and 5).** State Lemma P for every
  interval of `A_9` of length `b_max < L - 6018` (in particular `b_max <= s`
  and `b_max <= sqrt(L)/2`), and add that condition to the list of
  partition facts used by the Corollary.
- **R-T5 (constants and verifier, Sections 4.3, 7 and verifier [A], [F]).**
  Split the labelled instance into `c_S = 1` for `(L4)`/`(L4)'` and
  `c_S = 1/4` for `(L5)` (at `c_S = 1/4`, `(L4)` is
  `~3.12*10^14 C_s`, not `~2*10^13 C_s`); fix the `[A]` gap numerator; say
  that `(L2)`/`(L3)` are conditions of `L0` (or add
  `c_S^2 <= ~2.12*10^11`); drop the unused `72*(7/5) <= 101` check.
- **R-T6 (wording, Sections 5, 6 and status).** "remaining `GROW` case is
  exactly bounded class size" -> "remaining case is `b_max` not tending to
  infinity, in particular the open bounded case `b_max = O(1)`"; label the
  bounded-class ratio discussion as a heuristic with the correct scalings
  `gap = Theta(1)`, `gap/sigma = Theta(sqrt(ln L))`, `E sup = Theta(1)`;
  update the status line to record this independent audit.

## 10. Ledger

- **Question.** Independent audit, before merge into `optimal-noisy`, of the
  unmerged #506 milestone-2 result `x10-r1-argmax-506.md` at `1f7dcda6`
  (exactly `eps = 1/20`): does Theorem T (`<= 5/16 < 7/8` on each mirror for
  exact-argmax `GROW` at class size `ceil(log2 L)`), its Corollary for every
  `b_max -> infinity`, Lemma P (`pairsum <= 6`), Lemma VL (`c1`), Lemma VU
  (`c2 = 4`), the `L0(C_s)` conditions and the gap-map O3 statement survive
  independent checking against the merged R1 notes and audits?
- **Result.** The headline survives: Theorem T and the Corollary are not
  refuted, `c1 = 3902201/466560000000` and `c2 = 4` are correct, Lemma P and
  the partition arithmetic are correct at their scopes. Justification
  repairs: the CCK theorem is mis-cited and its truncation term is dropped
  (repaired by Theorem 2.2 of the cited maxima paper, `n^{-1/8}` with
  `γ = e^{-6}/(2C_CCK)`, giving an explicit `(L6)` condition); the displayed gap upper
  bound is arithmetically wrong (correct `6076/3375` with `b_max/2`, or
  `3038/(3375(b_max-1)) < 1/b_max` with `b_min >= b_max-1`); the mean formula
  omits `N_pair(9)` from `common`; the Sudakov citation is wrong; the CCK
  transfer display has spurious `sqrt(n0)` factors; Lemma P's scope must be
  extended for the Corollary; the `[F]` labelled instance mixes two `c_S`
  values; two wording overstatements. No headline bound changes.
- **Epistemic class.** Independent audit note; the re-derivations here use
  the audited note's imports at their audited scopes plus the named standard
  theorems (Sudakov, Borell-TIS, the CCK maxima CLT) re-checked at
  their exact statements; finite verifier evidence (257 exact checks) for
  listed instances only; no kernel check; no milestone completion.
- **Assumptions.** The #506 scope lock (exactly `eps = 1/20`; primitive
  singleton-fibre truths; branching; `n` iid uniform-start oriented reads;
  estimator blind to `h`/`B`; `N_A <= C N*` uniformly in `B >= L`,
  `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`); Definition P/V and `N*`
  as in composition3; the mirrors at the slice `B = L`, `u = 3`, anchor `9`
  gratis.
- **Evidence.** Sections 1-8 above; the audit verifier
  `verify_506_x10_r1_argmax_audit.py` (257 exact checks: gap arithmetic,
  mirror pair structure, exhaustive Lemma P at four `L`, partition algebra
  at five `L`, exact variance expansions at four instances, `L0` constant
  algebra, finite mirror instance); the audited note's verifier re-run
  (42 checks at `1f7dcda6`, 45 after the repairs, passing); the growing
  note's verifier re-run (55 checks,
  passing) and the R1 note's verifier re-run (65 checks, passing);
  `scripts/check-research-docs.py` passes.
- **Failed approaches (in this audit).** Attempts to refute Theorem T or the
  Corollary failed: the `GROW` interface is exactly Theorem G's, the
  Sudakov/Borell-TIS argument is valid once the process and packing number
  are identified, the variance lemmas survive exhaustive expansion at
  finite instances, and the two-range Corollary has no gap. Confirmed
  defects were justification-level: the CCK truncation term (exact repair
  by the cited maxima paper), the gap numerator, the missing `N_pair(9)`, the
  Sudakov citation, the `sqrt(n0)` display, the Lemma P scope, the
  `[F]` labels and the wording.
- **Recommended next packet.** Merge the repaired argmax note into
  `optimal-noisy`. Next research: `GROW` at bounded class size `b_max = O(1)`
  (the heuristic above suggests the spike may win there for small `b_max`,
  but nothing is proved), non-argmax selectors on the class-sum vector, or a
  delimited word-RAM lower bound separating `O(nL)` from `O(nL log L)` for
  the anchored profile.
- **Branch and commit.** `research/506-s50-r1argmaxaudit-20261213`, based on
  `origin/research/506-s50-r1argmax-20261213` at `1f7dcda6` (itself based on
  `origin/optimal-noisy` at `b8e7badd`); audit commit signed (Otto Jung,
  GPG `-S`, co-authored-by the managed agent identity), repairs as separate
  signed commits; pushed to origin (verified with `git ls-remote`); no merge
  into `main`; no GitHub post.
