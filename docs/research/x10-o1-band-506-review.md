# Independent audit of the band-padding packet (#506, milestone 2, leaf O1, `X7'` on `R3`, gap-map entry E10)

Status: **independent audit; PASS with repairs R-O1B-1-R-O1B-7, applied on
this branch to [x10-o1-band-506.md](x10-o1-band-506.md), to
[verify_506_x10_o1_band.py](verify_506_x10_o1_band.py) (R-O1B-6) and to the O1
entry of [m2-gap-map-506.md](m2-gap-map-506.md); no Lean; no manuscript
change.** Session 50, 2026-12-21, branch
`research/506-s50-o1bandaudit-20261221`, based on
`origin/research/506-s50-o1band-20261221` at `3351c757` with
`origin/optimal-noisy` at `e70ac6bc` merged first. Exactly `epsilon = 1/20`
symmetric substitution; no other noise rate. Milestone 2 is **not** claimed,
no general lower bound is proved, and leaf O1 stays **OPEN**.

Audited target: [x10-o1-band-506.md](x10-o1-band-506.md) with its exact
verifier [verify_506_x10_o1_band.py](verify_506_x10_o1_band.py), and the O1
paragraph it added to [m2-gap-map-506.md](m2-gap-map-506.md).

Inputs read at their audited scope (only repaired forms are used, and every
earlier repair stays in force): the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O1 and
E10 entries of [m2-gap-map-506.md](m2-gap-map-506.md) with all
`AUDIT-STATUS` paragraphs;
[x10-o1-tb2-506.md](x10-o1-tb2-506.md) /
[x10-o1-tb2-506-review.md](x10-o1-tb2-506-review.md) (R-O1TB2-1-R-O1TB2-5);
[x10-o1-pair-506.md](x10-o1-pair-506.md) /
[x10-o1-pair-506-review.md](x10-o1-pair-506-review.md) (R-O1P-1-R-O1P-3);
[x10-o1-rig2-506.md](x10-o1-rig2-506.md) /
[x10-o1-rig2-506-review.md](x10-o1-rig2-506-review.md) (R-O1R2-1-R-O1R2-3);
[x10-o1-d0-506.md](x10-o1-d0-506.md) /
[x10-o1-d0-506-review.md](x10-o1-d0-506-review.md) (R-O1D-1-R-O1D-3);
[x10-o1-tbdec-506.md](x10-o1-tbdec-506.md) /
[x10-o1-tbdec-506-review.md](x10-o1-tbdec-506-review.md) (R-O1T-1-R-O1T-8);
[x10-o1-jp-506.md](x10-o1-jp-506.md) /
[x10-o1-jp-506-review.md](x10-o1-jp-506-review.md) (R-O1JP-1-R-O1JP-7);
[x10-o1-rig-506.md](x10-o1-rig-506.md) /
[x10-o1-rig-506-review.md](x10-o1-rig-506-review.md) (R-O1R-1-R-O1R-6);
[x10-o1-lens-506.md](x10-o1-lens-506.md) /
[x10-o1-lens-506-review.md](x10-o1-lens-506-review.md) (R-O1L-1-R-O1L-7);
[x7-q3-506.md](x7-q3-506.md) / [x7-q3-audit-506.md](x7-q3-audit-506.md)
(R1-R5); and [x7-balance-506.md](x7-balance-506.md) for context.

Independent verifier written for this audit (no code reuse):
[verify_506_x10_o1_band_audit.py](verify_506_x10_o1_band_audit.py) (standard
library only; exact integers and `Fraction`s, no floating point in any
decision; `5571` checks with a pinned total, about `26` s and `38` MB peak
RSS). It rebuilds the channel and its inverse from scratch, recomputes the
kernels over all configurations of degree `<= 3`, re-derives the padded
numerator identity on an instance with the lower-marginal vanishing checked,
re-derives the chain bound on a pinned chain through the read law, recomputes
every crossover by exact binary search, re-runs the localization function for
four `(L, r0)` cases, redoes the `R3` arithmetic, reconstructs `S_401`'s
window structure, repeats the `L = 5` census, checks the exact
full-window moments and optimal ratio against read enumeration, and runs
`20` mutations of the packet verifier on copies.

## 0. Verdicts

| # | Packet item | Audit verdict |
|---|---|---|
| 1 | The band `17 <= r0 <= L-2`: exact range and side conditions; is the band decided? | **PASS with repairs** R-O1B-1 (Theorem 2.3 silently assumed `span A <= L-2`) and R-O1B-7 (the census is over primitive words); the padded form is decided on the pinned range, the literal same-degree statement stays **OPEN** as the note says |
| 2 | The localization function and the refutation of "zero marginals alone" | **PASS with repair** R-O1B-5 (the proof of item 3 sums over the wrong coordinate; the statement is true and checked exhaustively) |
| 3 | The full-span conjecture at `r0 >= 3`: labelled a conjecture, evidence exact | **PASS with repair** R-O1B-3 (the `r0 = 2` mechanism instance is not pair-balanced; `r0 = 2` contradicts pair balance) |
| 4 | The exact optimal full-window joint weight | **PASS with repair** R-O1B-4 (the matrix identity is exact for the second moment with `P_H` the read law; the displayed optimal ratio is not the exact optimum) |
| 5 | Every exact computation: rerun, `751` checks, counts pinned, blocks fatal | **PASS with repair** R-O1B-6 (the census assertion did not test the note's per-pair claim; strengthened, count unchanged) and two caveats |
| 6 | Imports at their audited scope, in repaired form; no removed claim reintroduced | **PASS** |
| 7 | The failed approaches recorded, not used | **PASS** |
| 8 | Scope: O1 OPEN, `TB` cap, `r0 <= L-1`, shared-one and length rigidity unchanged, milestone 2 not complete, exactly `epsilon = 1/20`, no axiom/sorry/admit | **PASS** |
| 9 | The verifier: exact parsing, non-vacuous, at least `10` further mutations | **PASS with caveats** (`20` mutations tried, `19` caught, one recorded survivor; see Sec. 9) |
| 10 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repairs** R-O1B-1/R-O1B-7 wording narrowed in place; the `751`, the constants and the open list reproduce; an `AUDIT-STATUS` is appended |

The honest summary: the new mathematics of the packet is correct after the
repairs. The padding construction is sound: translating a separating set into
`[0, L-2]` is a genuine symmetry of `T_A` (only translations that stay inside
the window are used), the tensor expansion really cancels every term below
`r0`, the family sum is `(1 - 4 beta) T_{A'}(E)(phi')`, and the extra
uncentered coordinate has kernel at most `M(beta) = beta^2 + 59/3136`, so the
chain maximum is at most `mu^{r0} M(beta)` and the four weights give an
`O(nL)` arm at span `L-1`, `q = 1`. The crossovers `8208484465` / `147753722246`
/ `13303259578` / `21560218108` are exact. The defects are local: a missing
span hypothesis in Theorem 2.3 (the case `span A = L-1` is the centered weight
of the tb2 packet), a sign slip in the `beta` threshold, a contradictory
"pair-balanced with `r0 = 2`" label, a heuristic optimal-weight formula that is
not exact, a proof sentence that sums over a constrained coordinate, and a
census that is primitive-only. Nothing is upgraded: the literal band,
`TB cap C_506`, `r0 <= L-1`, the shared-one exclusion and length rigidity are
all still open, and `O1` stays **OPEN** on `Res400`.

## 1. The band `17 <= r0 <= L-2` (item 1) -- PASS with repairs R-O1B-1, R-O1B-7

**What is claimed.** The note proves, for a separating `A` at the minimal
degree `r0` with `span A <= L-2`, that the four padded product weights at
`B = A' u {L-1}` have `|B| = r0+1`, span `L-1`, `q = 1`, some numerator
`>= (4 beta-1)/4`, chain maximum `<= mu^{r0} M(beta)`, and hence `S in J*`
whenever (2.1) holds (Theorem 2.3); and that with `beta = 1024` (2.1) holds for
the whole band up to `L = 8208484465` at `C'` and `L = 147753722246` at
`C_Q(3)` (Corollaries 3.1-3.2). It explicitly does **not** decide the literal
same-degree statement (`r0 (L - span A) = O(L)` for some separating `A` at
degree `r0`), which is `OPEN` and is Conjecture 4.2.

**What the audit finds.** The ranges and side conditions are correct:
`r0 in [17, L-2]` gives `|B| = r0+1 <= L-1` and `q = 1`; the `r0 = 17` row is
binding because `mu < 1`; `8208484465 < 8212494130` (the unpadded
`R-O1TB2-4` crossover) so the padded row is genuinely weaker; `C_eff >= C'`
is the standing branch scope of the jp/x7-q3 imports. The crossovers are
recomputed exactly by binary search in my verifier, at the pinned value and at
`L+1` (fails), for all four rows, together with `f = 219115260/219222293`
(the note's parenthetical after `f` describes the loss `1 - f`, about
`4.9 * 10^{-4}`, not `f` itself; wording only).

**R-O1B-1 (missing hypothesis).** Theorem 2.3 as written takes any separating
`A` of size `r0`. If `span A = L-1`, then translating gives `A'` with
`max A' = L-1`, so `B = A' u {L-1} = A'`, `|B| = r0` (not `r0+1`) and the two
factors at offset `L-1` collide; the proof's `|B| = r0+1`, `span B = L-1`,
`q = 1` and the Lemma 2.1 expansion are all for the padded set of Sec. 2.1
which assumes `b <= L-2`. The repair adds `span A <= L-2` to the statement.
The case `span A = L-1` is not a loss: `q = 1` and the centered weight of
[x10-o1-tb2-506.md](x10-o1-tb2-506.md) Theorem 3.1 is already an `O(nL)` arm
with the stronger threshold `560 L mu^{r0} <= C_eff` (crossover `8212494130`
at `C'`), and the two cases exhaust `A subseteq [0, L-1]`. The same sentence
is added to the corollary's justification.

**R-O1B-7 (census class).** The census bullet says "binary circular words";
the verifier enumerates primitive necklaces, and without primitivity the count
at `L = 5`, `h <= 12` is `49`, not `4` (e.g. `00000` with the loop `0` is
pair-balanced). `C_506` is a primitive class, so "primitive" is imported into
the sentence.

**Verdict on the question.** The band is decided only in the padded sense:
given a separating `A` at `r0`, some `O(nL)` arm lands in `J*` for
`L <= 8208484465` at `C_eff = C'` (and much further at `C_Q(3)`), but the
literal same-degree statement, and the threshold beyond those `L`, are not
decided. The note says exactly this and does not claim otherwise.

## 2. The localization function (item 2) -- PASS with repair R-O1B-5

Proposition 4.1 gives, for `L >= 3` and `3 <= r0 <= L`, a function
`E(e) = prod_{i<r0} a_i(e_i)` on `L`-windows with zero-sum nonzero vectors
`a_i`; it has every marginal of order `< r0` zero, its `[0, r0-1]`-marginal is
the nonzero function `4^{L-r0} prod a_i`, and every `r0`-set of span `> r0-1`
has zero marginal. Hence an abstract window function with the full
zero-marginal structure can have all its separating sets clustered, so the
zero-marginal structure alone cannot prove the literal band.

I checked it exhaustively at `(L, r0) = (4,3), (5,3), (5,4), (6,3)` for two
vector families: all marginals of order `< r0` vanish, all `r0`-marginals of
span `> r0-1` vanish, and the `[0, r0-1]` marginal equals
`4^{L-r0} prod_i a_i(phi_i)` at every pattern (and is nonzero). The conclusion
`r0 (L - span A) = Theta(L^2)` at `r0 = floor(L/2)` follows.

**R-O1B-5.** The proof of item 3 says "summing `E` over `e_t` (which does not
occur in the product) gives `0`", but `T_A(E)(phi)` carries the constraint
`1[e_t = phi(t)]` at `t in A`, whose sum is `1`. The true reason is
pigeonhole: `|A| = r0` and some `t in A` has `t >= r0`, so some `j < r0` is
missing from `A`, and `e_j` is summed unconstrained against `sum_x a_j(x) = 0`.
The statement is unchanged.

The note correctly scopes this as an abstract function on windows, "not a
circular-window difference and not a `C_506` truth"; that scope is what keeps
it a refutation of a method rather than a statement about `PB1`.

## 3. The full-span conjecture (item 3) -- PASS with repair R-O1B-3

Conjecture 4.2 ("every `S in PB1` with `r0 >= 3` has a separating `A` at
degree `r0` with span `L-1`") is labelled **CONJECTURE (open)** in the verdict
table and in the text, and no proof is claimed. The evidence is exact finite
computation:

* `S_401`: among the `398` triples `(0, a, 399)` exactly `(0,1,399)` and
  `(0,398,399)` separate, both with numerator `401`. `S_401 = C^m W` has
  `|W| = p = 401`; I checked the window-multiset identity
  `c_S = (m-1) c_C + c_{CW}` at `m = 2, 3, 10`, which gives
  `p d_h - h e = p d_1 - 2 p e` for every pattern and every `m`, so the
  computation is independent of the huge pinned `m`. I also checked pair
  balance: `M_t(CW) = 2 M_t(C)` for every `t < L`, which is exactly
  `M_t(S)/h = M_t(C)/p`. The `CCC` triple at `(0,1,3)` has numerator `401`.
* The `L = 5`, `h <= 12` census: my own primitive-necklace enumeration finds
  exactly `4` pair-balanced pairs, each with `r0 = 3` and spans `{3, 4}`, so
  maximal span `4 = L-1` for every pair.
* The `r0 = 2` mechanism instance: `r0 = 2` and every separating `2`-set has
  span `3 < L-1 = 4`, so the `r0 >= 3` threshold is not cosmetic.

**R-O1B-3.** The note said the mechanism instance "is pair-balanced with
`r0 = 2`", which is self-contradictory (`r0 = 2` means a pair marginal
separates) and false: `S = 0110111111`, `C = 01111` fails at lag `3`
(`(0,0)` occurs once in `S` and never in `C`). The label is removed; the span
content stands. The note's earlier statement that "at `r0 = 2` clustering is
realized by a mechanism instance" is kept, since it does not claim pair
balance.

## 4. The full-window joint weight (item 4) -- PASS with repair R-O1B-4

The claim is in the recommended next packet: "at the truth its ratio is
`p^2 sum_y (P_S(y) - (h/p) P_C(y))^2 / P_S(y)` (the covariance matrix is
`M^{tensor L} diag(P_H) (M^{tensor L})^T`, so the inverse is explicit)".

At the full window (`r = L`, `q = 1`) the product weights span every function
on windows, so the optimal ratio is an exact sup. With `P_S = c_S/h`,
`P_C = c_C/p`, `mu = K^{tensor L} P_S` and `mu_C = K^{tensor L} P_C`, one
read's statistic is `Z_v = sum_y N_y u(y)` with `u = M^{tensor L} v`, so
`N_v = p h |<P_S - P_C, v>|` and `Var(Z_v) = <mu, u^2> - <mu, u>^2`. Optimizing
exactly (the optimizer `u = (mu - mu_C)/mu` has mean zero) gives

```
sup_v N_v^2 / Var(Z_v) = p^2 h^2 sum_y (mu(y) - mu_C(y))^2 / mu(y)
                     = p^2 h^2 (K^{tensor L}(P_S - P_C))^T
                       diag(mu)^{-1} K^{tensor L}(P_S - P_C).
```

I checked this on `L = 2`, `S = AAC`, `C = AC`: the read-model mean equals
`F_v(S)/h`, the second moment equals the support-sum formula, the optimal
ratio is attained at the optimizer and is not exceeded by `200` random
weights. The displayed expression of the note is different on the same
instance (`11/2` against `8646682688/560949875`).

**What is exact in the matrix claim.** With `P_H := mu` (the read window law),
`M^{tensor L} diag(mu) (M^{tensor L})^T` is exactly the second-moment matrix
of `Z_v` in the weight coordinates (checked as matrices at `L = 2`), its
inverse is exactly `K^{tensor L} diag(mu)^{-1} K^{tensor L}`, and
`M^{tensor L} mu = P_S`; the covariance is that matrix minus `P_S P_S^T`.
So the parenthetical is exact for the second moment with `P_H = mu`, and the
inverse is explicit; only the displayed ratio is wrong.

## 5. The exact computations (item 5) -- PASS with repair R-O1B-6

The packet verifier reruns: `OK: 751 checks passed`, about `4.3` s here
(`CHECKS_PINNED = 751`, asserted at the end; every block failure raises, so
blocks are fatal; every decision is `==` on integers, `Fraction`s, tuples or
sets, no substring test). My own verifier recomputes, independently:

* the channel, `M = K^{-1}`, the four raw kernel values and both support sums;
* `G_2^v` for every pattern of degree `<= 3`, the exact maximum `mu`, and
  `mu < V`;
* `G_2^{u_c,u_c}` at every `x, c` against the raw double sum and the closed
  form, for `beta = 1024, 29/56, 1/2`: the maximum is `M(beta)` exactly at
  `beta >= 29/56` and exceeds `beta^2 + 59/3136` at `beta = 1/2` (sharp);
* the padded numerator identity on `S = CACAAAAA`, `C = AACA`, `L = 4`
  (`r0 = 2`, `A = (0,2)`, `span 2 = L-2`): lower marginals zero, family sum,
  pairing equals `F_v` form, padded lower bound;
* the chain rational form against the read law on a pinned chain
  (`H_k = 8 + 4k`, `k <= 3`) and the bound `mu^{r0} M(beta)`;
* every crossover of Corollary 3.1 and the unpadded `8212494130` / `5067339331`;
* the localization function (Sec. 2 above);
* `K = 16356417` at `L = 400`, the exact `K4`, `4^105 > K4 > 4^104`, hence
  `r0 >= 296`, and `V^25 < 4` for the slope `> 0.745`;
* `S_401` and the census (Sec. 3 above);
* the cost inequalities: `q = 1`, `4(r0+1) <= 4L`, `16(r0+1) <= 2^28 U^3`
  at `U = L >= 400`.

**R-O1B-6 (verifier).** The census assertion
`check_eq(sorted(set((r, tuple(s)) ...)), [(3, (3, 4))], ...)` does not test
the note's per-pair claim "all have ... maximal separating span `4`": one pair
with spans `(3,)` and another with `(3, 4)` would pass it. It is replaced by
`check_eq(sorted((r, max(s)) ...), [(3, 4)] * 4, ...)`, which is what the note
claims; the count is unchanged (`751`).

Caveats (not failures): the `[B]` instance `001011001101 / 00101` is not a
`PB1` truth and the verifier does not check that its lower marginals vanish
(it is an algebraic identity check; I checked the marginals on my instance);
and the `[G]` `beta = 1/4` mutation is the ad hoc identity
`(1 - 4*(1/4))*(7/2) = 0`, not the family-sum assertion at the instance (at
`beta = 1/4` the padded lower bound is vacuous).

## 6. Imports (item 6) -- PASS

Each import is used at its audited scope and in its repaired form:

* tb2 Lemmas 2.1-2.3 (R-O1TB2-1-R-O1TB2-5): the centered kernel, isolation and
  chain bound; the note's Lemma 2.2 reproduces the chain bound with the
  uncentered last coordinate, and the `mu^{r0}` threshold restriction
  (R-O1TB2-4) is respected (`8208484465 <= 8212494130`).
* jp Definition 3.1, Definition 5.2, Theorems 3.2, 4.1-4.2, 5.1, 5.3, 6.1
  (R-O1JP-1-R-O1JP-7): the product-weight family, the exact moments, the chain
  form, the `J*` threshold, soundness, completeness and the cost theorem. The
  `J*` use is Definition 5.2, not an upgraded statement.
* tb Corollary 4.3 (R-TB1) and pair Corollary 4.2 (R-O1P-1): the note states
  `r0 <= L` and `r0 in [4,L]` for triple-balanced truths only, together with
  `r0 >= 3` in general, and it never claims `r0 <= L-1`: the circulation
  nonnegativity argument removed by R-O1P-1 is not retried.
* x7-q3 Secs. 2-5 (R1-R5): the constants `C' = 1252698796`, `C_eff`,
  `52500 C_eff`, `105000 C_eff`, the group guard `2^14 max(K_Q,K') U^4/L`
  and the absorption are quoted in the audited form.

No claim removed by an earlier audit is reintroduced: `r0 <= L-1` stays
`OPEN`; `TB` keeps its `PB1 \ A3*` definition; the `r0 in [4,L]` statement is
qualified; the full-window base stays `V^L` (R-O1T-2); the `L = 465` delta
bound is recorded as a failed approach, not used; the shared-one
equal-`(2,3)` pairs are recorded as searched and open; the rotation of an
offset set is recorded as not a symmetry when it wraps, and only non-wrapping
translations are used.

## 7. The failed approaches (item 7) -- PASS

Recorded in the Ledger and used in no proof: (i) rotation of an offset set
inside the window (the wrapped offset refers to `x - L`, not `x`, when `h` is
not a multiple of `L`) -- the padding translates only into `[0, L-2]`, no
wrap; (ii) proving the literal band from zero marginals alone -- refuted by
Proposition 4.1; (iii) enlarging `A` with a centered coordinate -- the family
sum is then zero, which is exactly the tb2 Ledger (ii) / R-O1TB2-5 record;
(iv) shared-one equal-`(2,3)` pairs as a `TB` truth -- none in the searched
universes, not retried; (v) extending the delta full-window bound past
`L = 465` at `C'` -- recorded in [x10-o1-d0-506.md](x10-o1-d0-506.md), not
retried. Each is consistent with the repaired source note and none reappears
in a proof step.

## 8. Scope (item 8) -- PASS

`O1` stays **OPEN** on `Res400`; `TB cap C_506` is neither shown empty nor
nonempty; `r0 <= L-1` (R-O1P-1) stays `OPEN`; the shared-one exclusion and
length rigidity stay `OPEN` and unchanged; `C_506`, the `TB` cap and the
branch constants are unchanged; milestone 2 is not claimed; exactly
`epsilon = 1/20` appears (no other rate); and neither the note nor the
verifier contains `axiom`, `sorry` or `admit` (exact word scan in my
verifier).

## 9. The verifier (item 9) -- PASS with caveats

`python3 docs/research/verify_506_x10_o1_band.py` prints
`OK: 751 checks passed` in about `4.3` s and under `30` MB. The total is
pinned, every block failure is fatal, and every decision is exact equality
(no substring tests). It is non-vacuous overall: my independent verifier
reproduces the kernel values, the padded identity, the crossovers, the
localization example, the `S_401` triples and the census.

Further mutations on copies (`20` tried, statement-level ones included),
run by my verifier: `19` are caught -- the pinned total; `M_BETA`'s last
digit; the `M(beta)` pin; `mu < V` reversed; the family-sum sign; the
crossover-at-`L` assertion replaced by `L+1`; the `r0 = 17` crossover pin;
the `7` 3-sets count; the spanning condition `>` to `>=` in the localization
block; the census pair count; the mechanism `r0` and its spans; the `S_401`
triple list; `K` at `L = 400`; `4^105 > K4` replaced by `4^104 > K4`; a raw
kernel value; the `beta >= 29/56` comparison reversed; the second-moment
bound; and the `beta = 1/4` identity. One survives: the padded lower bound
raised from `(4 beta - 1)/4` to `(4 beta + 1)/4` still holds on the instance
because its numerator is far above the bound - a coverage weakness
(strengthening), not a false statement.

## 10. The gap-map update (item 10) -- PASS with repairs

The O1 paragraph states the `751` checks (pinned total, fatal blocks,
semantic mutations), the padded construction, `beta >= 29/56`, `M(beta)`,
`mu^{r0} M(beta)`, the threshold `560 L mu^{r0} (beta^2 + 59/3136) <=
((4 beta - 1)^2/16) C_eff`, the cost `4(r0+1) <= 4L` / `16(r0+1) <= 2^28 U^3`,
the four crossovers and the binding `r0 = 17` row, and it lists `TB cap
C_506`, `r0 <= L-1`, the threshold beyond the crossovers, shared-one and
length rigidity as `OPEN`. It is labelled "not independently audited" (true
before this audit) and upgrades no label: `O1` stays **OPEN** and ENTRY E10
stays `LABEL: OPEN`. Two clauses are narrowed in place under the note's
repairs: "the whole band is in `J*`" now says "the band" with the padded arm
and the centered case (R-O1B-1), and the pair census is qualified
"primitive" (R-O1B-7). An `AUDIT-STATUS` paragraph is appended to the O1
entry.

## Repairs applied (2026-12-21)

* **R-O1B-1 (Theorem 2.3 and Corollary 3.2).** `span A <= L-2` added to the
  theorem; the corollary records the `span A = L-1` centered case. No
  conclusion is weakened: the two cases exhaust the band, and the centered
  threshold is stronger.
* **R-O1B-2 (Lemma 2.2 proof).** `V + 59/3136 <= 2 beta` replaced by
  `V - 59/3136 <= 2 beta`; `V - 59/3136 = 29/28` exactly, so `beta >= 29/56`
  is the correct and sharp sufficient bound.
* **R-O1B-3 (Conjecture 4.2 evidence).** The `r0 = 2` mechanism instance is
  no longer called pair-balanced; it is not (lag `3`).
* **R-O1B-4 (recommended next packet (b)).** The displayed optimal ratio is
  replaced by the exact `p^2 h^2 sum_y (mu - mu_C)^2 / mu`; the matrix
  identity is stated for the second moment with `P_H = mu`, its exact
  inverse `K^{tensor L} diag(mu)^{-1} K^{tensor L}`, and the covariance
  `- P_S P_S^T`.
* **R-O1B-5 (Proposition 4.1 proof, item 3).** The pigeonhole reason replaces
  the incorrect "sum over `e_t`" sentence.
* **R-O1B-6 (packet verifier).** The census assertion now tests the per-pair
  maximal span; the check count is unchanged.
* **R-O1B-7 (census).** "primitive" added to the census class.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1B-1-R-O1B-7 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**.
