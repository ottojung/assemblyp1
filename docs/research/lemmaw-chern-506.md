# The DF window at the Bernstein scale: far-average envelopes, exact
# in-window margins, and the precise open `phi`-gap criterion
# (#506, milestone 2, leaf O7)

Status: **research note; independently audited 2026-12-16, PASS with
repairs R-CH-1--R-CH-9 in
[lemmaw-chern-506-review.md](lemmaw-chern-506-review.md).** Session 50,
2026-12-16, branch `research/506-s50-o7chern-20261216`, based on
`origin/optimal-noisy`. It attacks gap-map leaf O7 (Lemma W outside `F_A`,
at `B` near `L`), building on Theorem NearDF of
[lemmaw-near-506.md](lemmaw-near-506.md) (audited PASS with repairs
R-NEAR-1--R-NEAR-5 in [lemmaw-near-506-review.md](lemmaw-near-506-review.md))
and Theorem MU / Corollary MU-obs of [lemmaw-mu-506.md](lemmaw-mu-506.md)
(audited PASS with repairs R-MU-1--R-MU-9 in
[lemmaw-mu-506-review.md](lemmaw-mu-506-review.md)). It does **not** prove
Lemma W in general, does not close O7 (O7 stays **OPEN**, E27 keeps its
label), proves no general lower bound, and claims no milestone completion.
Exactly `epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md); Lemma W
in [b-gt-l-width9-506.md](b-gt-l-width9-506.md); Theorem SpanPos /
Theorem SpanObs / Lemma Typ / Lemma F2 in
[lemmaw-span-506.md](lemmaw-span-506.md) (audited PASS with repairs
R-SPAN-1--R-SPAN-6 in [lemmaw-span-506-review.md](lemmaw-span-506-review.md));
Theorems NearNF / NearDF / NearPos in [lemmaw-near-506.md](lemmaw-near-506.md)
(audited PASS); Theorem MU and Corollary MU-obs in
[lemmaw-mu-506.md](lemmaw-mu-506.md) (audited PASS); Lemma Upoly in
[psound-wide-506.md](psound-wide-506.md) (audited).

Companion finite verifier:
[`verify_506_lemmaw_chern.py`](verify_506_lemmaw_chern.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **imported standard** (textbook inequality in
explicit form, not re-proved), **verified finite** (exact bounded
computation; listed instances only), **evidence**, conjectures labelled
**open**.

## 0. Result

Fix `L >= 2`, `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`M = K^{-1}`, `M(a,a) = 59/56`, `M(a,b) = -1/56` (`a != b`),
`T_w(Y) = prod_{i=0}^{L-1} M(w_i, Y_i) = (59/56)^L (-1/59)^{k(Y,w)}` with
`k(Y,w) = #{i : Y_i != w_i}`, `Pdec(w) = (1/n) sum_i T_w(Y_i)`,
`p_x(w) = D_w(x)/|x|`, `K_L = floor(L/25)`,
`eps_L = e^{-L/10}` (window half-width) and the exact rational far envelope

```
eta_L = (59/56)^L 59^{-(K_L+1)}.
```

For a truth `x` write `F(Y) = T_w(Y) 1[k(Y,w) > L/25]` (far part),
`N(Y) = T_w(Y) 1[k(Y,w) <= L/25]` (near part),
`phi_x(w) = E_x[F]` (unnormalised far mean) and
`Z_w = cap_{i=1}^n {k(Y_i,w) > L/25}` (no near read at `w`).
Class DF0 is class DF of [lemmaw-near-506.md](lemmaw-near-506.md)
Section 1.1: candidate-only `T(g)`, read-independent thresholds `tau_w`,
acceptance `|Pdec(w) - p_g(w)| <= tau_w` for every tested `w`, run at
`u = 3`, `n = n_L >= C0 N*(B_L,L,1/8)` with `B_L = 2L+12` as in
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2.

**Theorem CHERN-1 (Bernstein far average; proved here modulo a standard
Bernstein statement).** *`A(w) = (1/n) sum_i F(Y_i)` satisfies, for every
truth `x`, every `w` and every `t > 0`:*

```
Pr_x[ |A(w) - phi_x(w)| >= t ] <= 2 exp(-n t^2/(2 eta_L^2 + (40/59) eta_L t)).
```

*Here the centred summand `F(Y) - phi_x(w)` has variance proxy `eta_L^2`
and centred range exactly `(60/59) eta_L` (Lemma 2.1 and the repair
R-CH-1: `F` takes the values `(59/56)^L (-1)^j 59^{-(K_L+1+j)}`,
`0 <= j <= L-K_L-1`, so its maximum minus minimum is
`eta_L (1 + 1/59)`). In particular, with `s_H(n) = 3 eta_L sqrt(ln 64/n)`,
for every `n >= 1` the tail at `s_H(n)` is at most `1/32`; and with
`s_B(n,T) = 3 eta_L sqrt(ln(64|T|)/n)` the tail is at most `1/(32|T|)`
whenever `49n >= 24 + 4 bitlen(|T|)` (`bitlen` = bit length). The envelope
facts `|F| <= eta_L`, `E[F^2] <= eta_L^2` and
`e^{-gamma L}/59 <= eta_L <= e^{-gamma L}` (hence
`eta_L <= eps_L/2` for `L >= 100`) are proved here; Bernstein's inequality
for bounded summands is an imported standard tool.*

**Theorem CHERN-2 (decomposition; proved here).** *`Pdec(w) = A(w) + B(w)`
with `B(w) = (1/n) sum_i N(Y_i)`; `B(w) = 0` on `Z_w`; on `Z_w`,
`Pdec(w) = A(w)` and `|Pdec(w)| <= eps_L`. Per coordinate
`Pr_x[Z_w^c] <= n e^{-L/1250}` (imported Lemma Typ); jointly
`Pr_x[union_w Z_w^c] <= |T(g)| n e^{-L/1250} <= 1/8` under (T-D). A near
read contributes `(59/56)^L (-1/59)^k/n`, `k <= L/25`, a huge spike of sign
`(-1)^k` (positive for even `k`, negative for odd `k`; repair R-CH-3); both
signs can only add rejections at in-window thresholds, and the near event is
counted in `Pr[Z_w^c]` under every truth: both the completeness and the
soundness analysis reduce to the far average `A` plus the counted
near-event probability.*

**Theorem CHERN-3 (in-window margins; proved here).** *Let
`ell_w = p_g(w) - tau_w`, `U_w = p_g(w) + tau_w`. On `Z_w`, acceptance at
`w` is `A(w) in [ell_w, U_w]`, and the upper side never rejects on `Z_w`
for `L >= 100` (`U_w >= eta_L >= A(w)`; verified finite base plus
25-step induction). Then:*

- *(i) If some tested `tau_w < p_g(w) - eps_L`, the check is incomplete
  (rejects `g` on `Z_w`; hence every fixed-`kappa` rule
  `tau_w = kappa p_g(w)`, `0 < kappa < 1`, fails completeness for all
  large `L`; finite instances in Section 5).*
- *(ii) If every tested `tau_w > p_g(w) + eps_L`, the check accepts under
  every truth with probability `>= 7/8` (unsound); the SD/PD_c floors of
  Theorem SpanObs fail by this alternative (imported audited).*
- *(iii) In-window in the weak sense (`tau_w >= p_g(w) - eps_L` for all
  tested `w`, at least one `tau_w <= p_g(w) + eps_L`; repair R-CH-6):
  above-window coordinates are inert on `Z_w` (they accept under every
  truth), so rejection of a wrong truth on `Z_w` must come from an
  in-window coordinate. Completeness (joint acceptance under `g`
  `>= 7/8`) forces `ell_w < phi_g(w) + s_H(n)` at every tested `w`.*
- *(iv) A complete check (hence (iii)) whose thresholds satisfy
  `ell_w <= phi_S(w) - s_B(n,|T|)` at every tested `w` accepts a wrong
  truth `S` with probability `>= 13/16` (soundness fails). Hence a
  complete and sound check must thread a `phi`-gap:
  at some tested `w`,
  `phi_S(w) - s_B < ell_w < phi_g(w) + s_H`.
  This is necessary, not sufficient for separation. The sufficient
  `mu`-condition of Theorem NearDF is dead at Hoeffding scale (imported
  MU-obs, which rules out that condition with its constant `2 sqrt(32)`,
  not every use of a `phi`-gap; repair R-CH-4); at the Bernstein scale
  used here its exploitability is exactly the open `phi`-margin question
  of Section 6: it needs `phi_g(w) - phi_S(w)` positive of order
  `eta_L/sqrt(n)`, while the imported uniform upper bound is
  `2e^{-gamma L}`, i.e. larger by a factor of order `sqrt(n)` — neither
  horn is decided uniformly.*

*Consequences (imported audited, re-derived in the `Z_w` language).*
SD and PD_c of Theorem SpanObs fail by alternative (ii); every
`p_g`-scaled adaptive deconvolved rule with
`tau_w <= (1-kappa) p_g(w)`-deficit (in particular
`tau_w = kappa p_g(w)` and the Poisson-scale rule
`tau_w = c sqrt(p_g(w) z/n)` when `n p_g(w) >> z`) fails by (i).
No DF check with a tested threshold below the window, or with all tested
thresholds above it, satisfies Lemma W near `B ~ L`.

Lemma W in general and O7 remain **OPEN**; E27 keeps its label; no other
leaf is upgraded.

## 1. Setting, definitions, imports

Benchmark, read law, `C_506`, `N*`, `U`, Definition P/V and Lemma W are
as in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) Sections 0--1 and
[composition3-promise-506.md](composition3-promise-506.md) Sections 1--3
(imported at their audited scopes). Class DF0 is class DF of
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1.1 (candidate-only
subsets, read-independent thresholds, header `L <= |g| <= U`); Lemma W
itself stays **OPEN**. Throughout, `m' = |g|` is the length of the
candidate under test; the obstruction instantiates `g` as one of the
two-run witnesses `g'_L = A^{L+5}G` or `g_L = A^{L+12}CA^{L-2}C` (in class
by (J6)), so for the witness `L <= m' <= 2L+12` (repair R-CH-7); the
check class itself is all of DF0, with candidates of length up to `U`.

Imported audited inputs, at their stated scopes:

- (J10) Lemma Typ of [lemmaw-span-506.md](lemmaw-span-506.md) Section 3
  (audited): `Pr[k <= L/25] <= e^{-L/1250}` per read; on `{k > L/25}`,
  `|T_w(Y)| <= e^{-L/10}`.
- (J5) Lemma Upoly of [psound-wide-506.md](psound-wide-506.md)
  Section 4.1 (audited): `N*(B,L,2^{-u}) <= 4 B^4 (B+u)`.
- (JNEAR) Theorem NearDF, Lemmas DF-small/DF-large and Section 1.2
  setup of [lemmaw-near-506.md](lemmaw-near-506.md) (audited PASS with
  repairs R-NEAR-1--R-NEAR-5): the `(T-N)`, `(T-D)` and header regime at
  `B_L = 2L+12`, `n_L`, `u = 3`; SD/PD_c floors above
  `p_g(w) + e^{-L/10}`; `p_g`-scaled rules below the window incomplete.
- (JMU) Theorem MU (`|E_x[T_w 1_far]| <= e^{-gamma L}`,
  `gamma = ln 56 - (24/25) ln 59`), `gamma >= 11/100`,
  `e^{11/4} <= 16`, and the Poisson-binomial window decomposition of
  [lemmaw-mu-506.md](lemmaw-mu-506.md) Sections 2--3 (audited PASS with
  repairs R-MU-1--R-MU-9).
- (JMUb) Corollary MU-obs of [lemmaw-mu-506.md](lemmaw-mu-506.md)
  Section 4 (audited): the Hoeffding-scale sufficient `mu`-separation
  condition fails at `n = C N*` on the polynomial-`B` slice.

Everything else is proved here or is finite (verifier). The per-read
identity `T_w(Y) = (59/56)^L (-1/59)^{k(Y,w)}` is Lemma 2.1 of
[lemmaw-mu-506.md](lemmaw-mu-506.md) (audited).

## 2. The far envelope and the Bernstein bound

**Lemma 2.1 (envelope; proved here).** *For every `x, w`:*

```
|F(Y)| <= eta_L,  E_x[F(Y)^2] <= eta_L^2,
e^{-gamma L}/59 <= eta_L <= e^{-gamma L},  eta_L <= eps_L/2 (L >= 100).
```

*Proof.* `|F| = (59/56)^L 59^{-k} 1[k >= K_L+1] <= (59/56)^L 59^{-(K_L+1)}
= eta_L`; squaring gives `F^2 <= eta_L^2` pointwise, hence in mean.
`eta_L/e^{-gamma L} = 59^{L/25 - K_L - 1} = 59^{frac(L/25)-1}` with
`frac in [0,1)`, so the ratio lies in `[1/59, 1]`. Finally
`eta_L <= e^{-gamma L} <= e^{-11L/100} = eps_L e^{-L/100} <= eps_L/2`
for `L >= 100` since `e^{L/100} >= 2` (from `e >= E20 >= 5/2`;
verifier block [B]). []

**Theorem CHERN-1.** *Bernstein's inequality for bounded summands
(imported standard tool, exact hypotheses below) applied to the iid
summands `X_i = F(Y_i) - phi_x(w)` gives, with
`A(w) = (1/n) sum_i F(Y_i)` and `phi_x(w) = E_x[F]`:*

```
Pr_x[ |A(w) - phi_x(w)| >= t ] <= 2 exp(-n t^2/(2 eta_L^2 + (40/59) eta_L t)).
```

*The textbook statement used is: for independent `X_i` with
`E X_i = 0`, `|X_i| <= D` almost surely and `sum_i E X_i^2 <= v`,*
`Pr[|sum_i X_i| >= s] <= 2 exp(-s^2/(2v + 2Ds/3))`. *Here `X_i` are iid,
`E X_i = 0`, `E X_i^2 = Var(F) <= eta_L^2` so `v = n eta_L^2`, and the
centred range is `D = (60/59) eta_L`, not `eta_L` (repair R-CH-1: the
values of `F` are `(59/56)^L (-1)^j 59^{-(K_L+1+j)}` for
`0 <= j <= L-K_L-1`, so `max F - min F = eta_L (1 + 1/59)`).*
*With `s_H(n) = 3 eta_L sqrt(ln 64/n)` the exponent is at least `ln 64`
for every `n >= 1` (numerator `9 eta_L^2 ln 64`; denominator
`eta_L^2 (2 + (120/59) sqrt(ln 64/n)) <= eta_L^2 (2 + (120/59)(21/10))`
using `ln 64 = 6 ln 2 <= 4.2` from `ln 2 <= 0.7` and
`ln 64 >= 33/8` from `e^{11/4} <= 16`; verifier block [B]), so the tail
is at most `1/32`. With `s_B(n,T) = 3 eta_L sqrt(ln(64|T|)/n)` the
exponent is at least `ln(64|T|)` whenever
`ln(64|T|) <= n (413/120)^2 = 11.845... n`, in particular when
`49n >= 24 + 4 bitlen(|T|)` (using `ln 64 <= 4.2` and
`ln |T| <= bitlen(|T|) ln 2 <= (7/10) bitlen(|T|)`; verifier [B]), so the
per-coordinate tail is at most `1/(32|T|)`. The upper-side threshold
`U_w` needs no tail bound at all (Section 3). []

*Remark (scale; proved here).* The Hoeffding form used in
[lemmaw-near-506.md](lemmaw-near-506.md) Section 3.3 has range `eps_L`;
the Bernstein centred range here is `(60/59) eta_L <= (60/59) e^{-gamma L}`
(repair R-CH-1), smaller by the factor
`(60/59) e^{-(gamma-1/10)L} <= e^{-L/100}` for `L >= 100`. The
fluctuation scale drops from `eps_L/sqrt(n)` to `eta_L/sqrt(n)`. Since
`eta_L >= e^{-gamma L}/59`, the new scale is tight up to the absolute
factor `59`.

## 3. Decomposition and the near-event union bound

**Theorem CHERN-2.** *`Pdec(w) = A(w) + B(w)` with
`B(w) = (1/n) sum_i N(Y_i)`; `B(w) = 0` on
`Z_w = cap_i {k(Y_i,w) > L/25}`, and there `Pdec(w) = A(w)` with
`|Pdec(w)| <= eps_L` by (J10). Per coordinate
`Pr_x[Z_w^c] <= n e^{-L/1250} <= 1/16` (union bound plus (J10); the
`1/16` uses (T-D) with `m' >= 2`); jointly over `T(g)`,
`Pr_x[union_w Z_w^c] <= |T(g)| n e^{-L/1250} <= 1/8` by (T-D) of
(JNEAR). A near read contributes `(59/56)^L (-1/59)^k/n` with
`k <= L/25`, a huge spike of sign `(-1)^k` (positive for even `k`,
negative for odd `k`; repair R-CH-3); both signs only add rejections at
in-window thresholds, and the near event is counted in `Pr[Z^c]` under
every truth. Both sides of the analysis therefore reduce to the far
average `A` plus the counted `Pr[Z^c]` terms. The upper acceptance side
needs no concentration bound in the in-window (or above-window) regime:
for `L >= 100`, `tau_w >= p_g(w) - eps_L` and `m' = |g| <= 2L+12`,
`U_w - eta_L >= 2p_g(w) - eps_L - eta_L >= 1/m'` is **not** what the
hypotheses give (repair R-CH-2); they give
`2p_g(w) - eps_L - eta_L >= 2/m' - 2/(2L+12) >= 0` (since
`p_g(w) >= 1/m'` on support and `eps_L + eta_L <= 2/(2L+12)`; verifier
block [E] base at residues `5000..5024` plus 25-step induction with
factors `(24/65)^2 <= 7/50` and `59^{24} <= 56^{25}/16`), which suffices:
on `Z_w` (with `A(w) <= eta_L` pointwise) `A(w) <= eta_L <= U_w`, so the
upper side never rejects; its only failure mode is the counted
`Pr[Z_w^c]`. []*

## 4. In-window margins

Write `ell_w = p_g(w) - tau_w`, `U_w = p_g(w) + tau_w`. On `Z_w`,
acceptance at `w` is `A(w) in [ell_w, U_w]`.

**Lemma 4.1 (CHERN-0: inert coordinates; proved here).** *On `Z_w`, a
tested coordinate with `tau_w > p_g(w) + eps_L` accepts under every
truth (`|A(w)| <= eps_L`, deviation `<= p_g(w) + eps_L < tau_w`); a
tested coordinate with `tau_w < p_g(w) - eps_L` rejects truth `g`
(`|A(w)| <= eps_L`, deviation `>= p_g(w) - eps_L > tau_w`). Hence (i)
and (ii) of Theorem CHERN-3, and: a complete check with every tested
`tau_w >= p_g(w) - eps_L` can only reject a wrong truth at an in-window
coordinate on the far event `Z_w` (off it rejection is charged to the
counted `Pr[Z_w^c]`; repair R-CH-6).*

*Proof of (i).* `Pr_g[accept] <= Pr_g[Z_w] + ... `: rejection at `w`
occurs on all of `Z_w`, so `Pr_g[accept] <= Pr_g[Z_w^c] <= 1/16 < 7/8`.
*Proof of (ii).* Acceptance at every tested `w` occurs on all of
`cap_w Z_w`, of probability `>= 7/8` by (T-D). []

*Proof of (iii).* Joint acceptance under `g` `>= 7/8` implies
`Pr_g[reject at w] <= 1/8` for every tested `w`. But
`reject_w` contains `Z_w cap {A(w) < ell_w}`, so
`Pr_g[reject_w] >= Pr_g[A(w) < ell_w] - Pr_g[Z_w^c]`. If
`ell_w >= phi_g(w) + s_H(n)`, Bernstein (Theorem CHERN-1) gives
`Pr_g[A(w) < ell_w] >= 1 - 1/32`, whence
`Pr_g[reject_w] >= 31/32 - 1/16 = 29/32 > 1/8`, contradiction. So
`ell_w < phi_g(w) + s_H(n)` at every tested `w`. The upper side is
absorbed: it only adds rejections, and the lower side alone already
forces the conclusion. []

*Proof of (iv).* Assume completeness (so (iii) holds) and
`ell_w <= phi_S(w) - s_B(n,|T|)` at every tested `w` (the `s_B` validity
condition `49n >= 24 + 4 bitlen(|T|)` holds with wide margin since
`n = n_L >= 4 B_L^4 (B_L+3)` and `|T| <= 4^L`, so
`bitlen(|T|) <= 2L + 1`). Joint acceptance
under `S` satisfies
`>= 1 - sum_w Pr_S[Z_w^c] - sum_w Pr_S[A(w) < ell_w] - sum_w Pr_S[A(w) > U_w]`.
The first sum is `<= 1/8` by (T-D); each middle term is `<= 1/(32|T|)`
by Theorem CHERN-1 (total `<= 1/32`); each upper term is `0` on `Z_w`
(Section 3) hence `<= Pr_S[Z_w^c]`, already counted. Total:
`>= 1 - 1/8 - 1/32 = 27/32 > 1/8`; soundness fails. Contrapositively, a
complete and sound in-window check threads the gap at some tested `w`:
`phi_S(w) - s_B < ell_w < phi_g(w) + s_H`. []

**Comparison with MU-obs (imported).** By (JMUb) the sufficient
`mu`-separation condition with its constant `2 sqrt(32)` cannot hold at
Hoeffding scale on the polynomial-`B` slice (`L >= 5000`, `C <= 10^13`);
MU-obs does not rule out every possible use of a `phi`-gap (repair
R-CH-4). At the Bernstein scale here, threading needs
`phi_g(w) - phi_S(w)` positive of order `eta_L/sqrt(n)` (up to the
explicit `s_H + s_B` constants and the union width), while the imported
uniform upper bound is `|phi_g - phi_S| <= 2e^{-gamma L}` (from (JMU),
no denominator in the unnormalised form), larger by a factor of order
`sqrt(n)`. The sign and size of `phi_g - phi_S` at this resolution are
pair-dependent and uncomputed in general: Section 6.

**Corollaries (imported audited).** By (JNEAR) Sections 3.1--3.2 and 3.4:
SD/PD_c floors fail by (ii); every `p_g`-scaled adaptive deconvolved
rule with a tested `tau_w <= p_g(w) - e^{-L/10}` (fixed-`kappa`
`tau_w = kappa p_g(w)`, Poisson-scale) fails by (i); finite `kappa`
instances are rechecked in verifier block [D].

## 5. Finite instances

Two-run family `S_L = A^{L+5}C`, `g_L = A^{L+12}CA^{L-2}C`,
`w = A^L`, `L = 4..10`: exact `phi = E[T 1_far]` (Theorem 2.5
re-evaluation as in [lemmaw-mu-506.md](lemmaw-mu-506.md) Section 2),
`|phi| <= eta_L`, mean identity `E[T] = p`, sign `(-1)^{K_L+1}`,
margin `|phi_g - phi_S| <= 3 eta_L/20`, which upper-bounds
`s_H(10^4) + s_B(10^4, |T|)` (evidence only; verifier block [C]; the pair
is certified in class only at `L = 10` by (J6), smaller `L` are
illustrative). Fixed-`kappa` DF-small instances
`L in {100, 200, 300}`, `kappa in {1/2, 9/10}`:
`(1-kappa)/(2L+12) >= 2(24/65)^{L/10}` (exact), plus the induction step
`24(2L+32) <= 65(2L+12)` at `L = 100` with the ratio
`(2L+32)/(2L+12)` decreasing in `L` (verifier block [D]), so for the
witness candidate (`m' <= 2L+12`, repair R-CH-7)
`tau_w = kappa p_g(w)` fails completeness for all `L >= 100` at those
`kappa`. Obstruction-regime instances: exhibited
`L* = 163872·5040·1250^7`, header `3·10^9 m'^4 <= n_L L`, and the
`U_w >= eta_L` base at residues `5000..5024` with the 25-step induction
(verifier block [E]).

## 6. What remains open (precise)

1. **The `phi`-margin at Bernstein scale.** Whether
   `phi_g(w) - phi_S(w) >= s_H(n) + s_B(n,|T|)` holds at a tested
   in-window coordinate for some in-class pair `(S,g)` near `B ~ L`
   (a sufficient form of threading; threading itself needs only
   `phi_g - phi_S > -(s_H + s_B)` at some tested `w`, and it is
   necessary, not sufficient, for separation; repair R-CH-5).
   Typicality plus Bernstein cannot decide it: the signal, if any, is
   the exact far-mean difference at resolution `eta_L/sqrt(n)`,
   exponentially below the window width.
2. **Anti-concentration of the far average.** A lower bound on the
   spread of `A(w)` (variance lower bound on `F` restricted to an
   in-class family) would sharpen the necessary side (iii) from
   `s_H(n)` toward the exact quantile; none is proved here.
3. **Upper-tail (near-spike) separation.** Near reads are huge spikes of
   sign `(-1)^k` (repair R-CH-3); they only add rejections at in-window
   thresholds and the near event has probability `<= 1/8` under every
   truth, so they cannot by themselves supply the `7/8` rejection that
   soundness needs; a check deliberately using the upper side
   (thresholds below the window) is incomplete by (i). The near-event
   asymmetry between `S` and `g` is counted in (i)--(iv), not separated:
   whether it can sharpen the far-average criterion is not analysed.
4. **Unchanged residues:** read-dependent thresholds/subsets (outside
   DF0 by definition, as in [lemmaw-near-506.md](lemmaw-near-506.md)
   Section 6); the cross-length `lcm` residual; order-`>= 3` uniform
   selectors; out-of-class candidates; `U < L` completeness. Imported
   as stated; nothing new claimed.

No general lower bound is claimed: the obstruction covers exactly class
DF0 (read-independent thresholds, candidate-only subsets) outside the
threaded-`phi`-gap subclass, which is delimited explicitly in (iv) and
left open in items 1--2 above.

## 7. Finite verifier

`python3 docs/research/verify_506_lemmaw_chern.py` (exact
integer/`Fraction` arithmetic; no randomness; no floating point in any
decision):

- [A] Channel and envelope: `K M = I_4` entrywise; `M(a,a) = 59/56`,
  `M(a,b) = -1/56`; exact `eta_L` values on `L = 2..40`; the 25-step
  decay `eta_{L+25}·59·56^{25} == eta_L·59^{25}` (exact) and the integer
  certificate `16·59^{24} <= 56^{25}`.
- [B] Bernstein scaffolding: `E10 >= 2718/1000` (exact partial sum) and
  `2718^7 >= 1024·1000^7` (`ln 2 <= 0.7`); `E20 >= 65/24` and
  `E20 >= 5/2` (exact partial sums); the `s_H` certificate
  `9·(33/8) >= (42/10)·2·(31/10)` with `(21/10)^2 >= 42/10`
  (tail `<= 1/32` for every `n >= 1`); `(29/10)^2 >= 84/10` (used in
  [C]); the `s_B` union condition `49n >= 24 + 4 bitlen(|T|)` on a grid;
  Bernstein exponent instances `(n, t/eta_L) = (100, 1), (10, 2), (4, 3)`
  with exact `Fraction` exponents `>= 37, 12, 9` and tail conversions
  `64·24^k <= 65^k` at `k in {37, 12, 9}` (exact integers).
- [C] Two-run instances `L = 4..10`, `w = A^L`: mean identity
  `E_x[T] = p_x`; Theorem 2.5 far-mean re-evaluation
  (`far_t == M^L sum_v p(v) G_v`); `|phi| <= eta_L`;
  `mu` cross-checked against the aggregate mismatch law
  (`far mean / far mass`, repair R-CH-9); sign `(-1)^{K_L+1}` with
  `mu != 0` unguarded; margin
  `|phi_g - phi_S| <= 3 eta_L/20`, which upper-bounds
  `s_H(10^4) + s_B(10^4, |T|)` via `(21/10)^2 >= 42/10`,
  `(29/10)^2 >= 84/10` and `ln 2 <= 0.7` (evidence only).
- [D] DF-small `kappa` instances: exact
  `(1-kappa)·65^{L/10} >= 2(2L+12)·24^{L/10}` for
  `L in {100, 200, 300}`, `kappa in {1/2, 9/10}`; the induction step
  `24·232 <= 65·212` (ratio `(2L+32)/(2L+12)` decreasing in `L`).
- [E] Regime instances: exhibited `L* = 163872·5040·1250^7` (exact);
  header `3·10^9 m'^4 <= n_L L` at `(C0, L*) = (1, L*)` (exact big
  integers); the `U_w >= eta_L` base
  `(24/65)^{floor(L/10)} + eta_L <= 2/(2L+12)` at residues
  `5000..5024` (exact `Fraction`s) with step factors
  `(24/65)^2 <= 7/50` and `59^{24} <= 56^{25}/16` (exact integers).

The computations are the finite instances and exact constants listed;
the all-parameter statements are Theorems CHERN-1--CHERN-3, Lemma 2.1,
Lemma 4.1 and the induction arguments above.

## 8. Ledger

**Question.** At exactly `epsilon = 1/20`, near `B ~ L`: decide the
near-event DF window left open by Theorem NearDF and Corollary MU-obs.
Give exact (non-asymptotic) Chernoff-type bounds for `Pdec(w)` under both
truths at in-window thresholds, accounting for the near reads (small `k`)
that the `mu`-condition ignores. Then either (a) prove an explicit
in-window DF check, worst-case `O(nL)`, with explicit `C`
(`N_A <= C N*` uniform in `B >= L`, `0 < delta <= 1/8`), on a named class
beyond `H2^{sl}`; or (b) extend the obstruction to every DF check of a
precisely defined class.

**Result.** Bernstein-scale window analysis (proved here modulo audited
imports and one textbook Bernstein statement): the far-per-read envelope
`eta_L = (59/56)^L 59^{-(K_L+1)}` with
`e^{-gamma L}/59 <= eta_L <= e^{-gamma L}`; far-average tails at scale
`eta_L/sqrt(n)` with explicit quantiles `s_H(n)` (tail `1/32`) and
`s_B(n,|T|)` (tail `1/(32|T|)`); `Pdec = A + B` with `B = 0` on `Z_w`
and near spikes of sign `(-1)^k` only adding rejections; above-window thresholds inert on
`Z_w` (rejection must come from in-window coordinates); below-window
fails completeness, all-above fails soundness (SD/PD_c by the latter,
every `p_g`-scaled rule by the former; finite `kappa` instances plus
induction for all `L >= 100`); completeness forces
`ell_w < phi_g(w) + s_H(n)` everywhere tested; soundness fails unless a
`phi`-gap of explicit size `s_H + s_B` is threaded. Horn (b) for the
precisely defined class DF0 outside the threaded-gap subclass; the
threaded subclass itself is delimited, not closed: Hoeffding-scale
exploitation is dead by imported MU-obs, Bernstein-scale exploitation
needs a pair-dependent `phi`-margin of order `eta_L/sqrt(n)` whose
sign/size is uncomputed in general (open item 1). No (a)-check is proved.
Lemma W in general and O7 remain **OPEN**; E27 keeps its label; no other
leaf is upgraded.

**Epistemic class.** Proved here modulo audited imports: Lemma 2.1,
Theorems CHERN-1 (Bernstein form imported standard) through CHERN-3,
Lemma 4.1, the induction arguments of Sections 3 and 5. Imported
audited: Lemma Typ (J10), Lemma Upoly (J5), NearDF window setup and
corollaries (JNEAR), Theorem MU / Corollary MU-obs / window
decomposition / `e^{11/4} <= 16` (JMU, JMUb). Verified finite: verifier
blocks [A]--[E]. Heuristic: none load-bearing (the `phi`-margin
evidence of block [C] is labelled evidence only). Open: Section 6 items
1--2 (the `phi`-margin sign/size and far-average anti-concentration);
imports cover the rest. Not Lean. No general word-RAM or benchmark lower
bound is claimed; the obstruction covers exactly class DF0 outside the
explicitly delimited threaded-gap subclass.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon = 1/20`; Lemma W quantifiers of
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1 (`B > L`,
`L <= |g| <= U`, failure `2^-u`, arbitrary `delta` via (J8));
class DF0 as defined (read-independent thresholds, candidate-only
subsets, `u = 3`, `n = poly(L)` at `B = 2L+12`); Bernstein's inequality
for bounded summands in the explicit form stated.

**Evidence.** Sections 2--5 proofs;
`verify_506_lemmaw_chern.py` blocks [A]--[E] (exact rational/integer
arithmetic).

**Failed approaches.**
- *Hoeffding-scale closure.* The imported MU-obs kills the sufficient
  `mu`-condition at scale `eps_L/sqrt(n)`; at the correct Bernstein
  scale `eta_L/sqrt(n)` the sufficient margin is smaller than the
  uniform upper bound by `~sqrt(n)`, so neither horn closes uniformly.
  Sharpening the scale was necessary and is done here; closing the gap
  needs pair-dependent `phi` computations, not better concentration.
- *Upper-tail (near-spike) separation.* Near reads are huge spikes of
  sign `(-1)^k`, but they occur with probability `<= n e^{-L/1250}`
  (counted), and at in-window thresholds they only add rejections; they
  cannot by themselves rescue an unsound check, and exploiting them
  deliberately (thresholds below the window) is incomplete by (i).
- *Union-free soundness argument.* A single in-window coordinate with
  threshold near its far mean accepts/rejects with intermediate
  probability under both truths; joint soundness over `|T|` coordinates
  needs the union bound, hence the `s_B` width and the `bitlen(|T|)`
  condition — no coordinate-free shortcut was found.
- *Proportionality/shift `phi ~ p`.* Not used and not needed: the
  margins are stated in `phi` directly; whether `phi_x(w)` is a function
  of `p_x(w)` alone is not decided here (cf. R-MU-6).
- *An (a)-check on a named class beyond `H2^{sl}`.* Not proved: every
  candidate in-window rule routes through the open `phi`-margin
  question; the positive result of this packet is the precise
  criterion, not a check.

**Recommended next packet.** (i) Compute `phi_g(w) - phi_S(w)` exactly
for in-class pair families near `B ~ L` (two-run, Blind prime-`h`,
order-2-equal): either exhibit a family with margin `>= s_H + s_B`
uniformly at `C N*` (first in-window DF separation) or prove the margin
is `<= 0` on a named class (closing DF there). (ii) Far-average
anti-concentration (variance lower bounds for `F` on in-class
families) to sharpen (iii) to exact quantiles. (iii) Cross-length
`{lcm > Lambda}` residual with `h_min` recovery, unchanged. (iv)
Out-of-class candidate gate (`Phi_L` decision in `O(mL)`), unchanged.

**Branch and commit.** `research/506-s50-o7chern-20261216`, based on
`origin/optimal-noisy`; this note, `verify_506_lemmaw_chern.py`, and the
O7 gap-map entry are committed on it (signed; see branch history). Not
merged into `optimal-noisy` or `main` by this packet.

## 9. Audit repairs (2026-12-16)

Applied by the independent audit
[lemmaw-chern-506-review.md](lemmaw-chern-506-review.md) (PASS with
repairs R-CH-1--R-CH-9); the audit's independent verifier is
[`verify_506_lemmaw_chern_audit.py`](verify_506_lemmaw_chern_audit.py)
(no shared code with `verify_506_lemmaw_chern.py`).

- **R-CH-1 (Bernstein centred range, §0 and §2).** The summand
  `F(Y) - phi_x(w)` has centred range `(60/59) eta_L`, not `eta_L`: the
  values of `F` are `(59/56)^L (-1)^j 59^{-(K_L+1+j)}`,
  `0 <= j <= L-K_L-1`, so `max F - min F = eta_L (1 + 1/59)`. The quoted
  textbook statement (independent `X_i`, `E X_i = 0`, `|X_i| <= D`,
  `sum E X_i^2 <= v`: `Pr[|sum X_i| >= s] <= 2exp(-s^2/(2v+2Ds/3))`) gives
  `2 exp(-n t^2/(2 eta_L^2 + (40/59) eta_L t))`, not
  `2 exp(-n t^2/(2 eta_L^2 + 2 eta_L t/3))`. Both tail conclusions are
  unchanged: the `s_H` exponent is `9 Lambda/(2 + (120/59) sqrt(Lambda/n))`
  `>= Lambda` because `sqrt(Lambda) <= 21/10` implies
  `(120/59) sqrt(Lambda) <= 4.272 <= 7`; for `s_B` the union condition
  `49n >= 24 + 4 bitlen(|T|)` still suffices with
  `ln(64|T|) <= 4.2 + (7/10) bitlen(|T|)`. The scale remark becomes
  `(60/59) e^{-(gamma-1/10)L} <= e^{-L/100}` for `L >= 100`.
- **R-CH-2 (`U_w` upper side, §3).** `U_w - eta_L >= 1/m'` does not follow
  from `p_g(w) >= 1/m'` and `eps_L + eta_L <= 2/(2L+12)`; it gives
  `2/m' - 2/(2L+12) >= 0` (with equality possible at `m' = 2L+12`). That
  non-strict bound is all the proof uses (`A(w) <= eta_L <= U_w` on
  `Z_w`).
- **R-CH-3 (sign of near spikes, §0 and §3).** `T_w 1_near =
  (59/56)^L (-1/59)^k 1[k <= L/25]` is a huge spike of sign `(-1)^k`,
  positive only for even `k`; it is not always positive. Both signs only
  add rejections at in-window thresholds, and the near event is counted
  in `Pr[Z_w^c]`, so the reductions to `A` plus counted terms stand.
- **R-CH-4 (scope of MU-obs, §4).** Corollary MU-obs rules out the
  sufficient `mu`-separation condition with its constant `2 sqrt(32)`
  (at `L >= 5000`, `C <= 10^13`, `B <= 4L`), not every possible use of a
  `phi`-gap at Hoeffding scale; the sentence is narrowed.
- **R-CH-5 (§6 item 1).** Threading needs `phi_g - phi_S > -(s_H + s_B)`
  at some tested `w` and is necessary, not sufficient, for separation;
  the displayed positive-margin condition is a sufficient form, and
  "equivalently" is removed.
- **R-CH-6 (Theorem CHERN-3(iii) hypothesis, §0 and §4).** The proof
  uses only `tau_w >= p_g(w) - eps_L` for every tested `w` (mixed
  above-window/in-window thresholds), not that all thresholds are
  in-window; the statement is narrowed to the weak in-window sense. In
  the same direction Lemma 4.1's phrase "can only reject a wrong truth at
  an in-window coordinate" is qualified to the far event `Z_w`; off it
  the near event is counted.
- **R-CH-7 (`m'`, §1 and §5).** `m'` was undefined. It is `|g|` for the
  candidate under test, and the obstruction fixes the in-class two-run
  witnesses `g'_L = A^{L+5}G` or `g_L = A^{L+12}CA^{L-2}C`, of length
  `<= 2L+12`; this is what justifies `p_g(w) >= 1/m'` and
  `|T(g)| <= m' <= 2L+12`. The check class remains the full DF0, with
  candidates of length `L <= |g| <= U`.
- **R-CH-8 (§6 item 3).** The near-event asymmetry between `S` and `g`
  is counted in (i)--(iv), not separated; the near event has probability
  `<= 1/8` under every truth, so it cannot by itself supply the `7/8`
  rejection that soundness needs, but whether it can sharpen the
  far-average criterion is not analysed. "No near-spike route is left
  open" is withdrawn.
- **R-CH-9 (packet verifier [C]).** Fourteen checks of the form
  `mu == far_t / far_p` were tautologies (the function returns exactly
  that quotient). They now compare `mu` with the far mean over the far
  mass computed from the aggregate mismatch law, and the sign check is
  unguarded (`mu != 0` is part of the check). The count stays `233`.
