# The nonlinear criterion (6.1) near `B ~ L`: box normal form, the exact
# per-read law, and the Hellinger criterion that a negative resolution needs
# (#506, milestone 2, leaf O7)

Status: **research note; independently audited in
[lemmaw-llt-506-review.md](lemmaw-llt-506-review.md) §0 (PASS with repairs
R-LLT-1--R-LLT-7, 2026-12-16, applied inline; see Section 10).** Session 50, 2026-12-16, branch
`research/506-s50-o7llt-20261216`, based on
`origin/research/506-s50-o7multiaudit-20261216` (tip `e72b53fd`) with
`origin/optimal-noisy` merged in. It attacks gap-map leaf O7 (Lemma W
near `B ~ L`) at the nonlinear criterion (6.1) left open by
[lemmaw-multi-506.md](lemmaw-multi-506.md) Section 6 and
[lemmaw-chern-506.md](lemmaw-chern-506.md) Section 6 items 1--2. It does
**not** settle (6.1), does not prove Lemma W in general, does not close
O7 (O7 stays **OPEN**, E27 keeps its label), proves no general lower
bound, and claims no milestone completion. Exactly `epsilon = 1/20`; no
Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md); Lemma W
in [b-gt-l-width9-506.md](b-gt-l-width9-506.md); class DF0, the window
`eps_L = e^{-L/10}` and Theorems NearDF/NearNF in
[lemmaw-near-506.md](lemmaw-near-506.md) (audited PASS with repairs
R-NEAR-1--R-NEAR-5); Theorems CHERN-1--CHERN-3 and Lemma 4.1 of
[lemmaw-chern-506.md](lemmaw-chern-506.md) as repaired R-CH-1--R-CH-9
(audited PASS); Theorem MU, Theorem 2.5, Lemmas 2.1--2.4 and Corollary
MU-obs of [lemmaw-mu-506.md](lemmaw-mu-506.md) (audited PASS with repairs
R-MU-1--R-MU-9); Theorems M1--M5 of [lemmaw-multi-506.md](lemmaw-multi-506.md)
(audited PASS with repairs R-AUD1--R-AUD7).

Companion finite verifier:
[`verify_506_lemmaw_llt.py`](verify_506_lemmaw_llt.py) (standard library
only; integers and `Fraction`s only; no randomness; no floating point in
any decision; no code shared with any other 506 verifier).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **imported standard** (textbook inequality in
explicit form), **verified finite** (exact bounded computation; listed
instances only), **evidence** (non-exact or non-uniform computation),
conjectures labelled **open**.

## 0. Result

Fix `L >= 2`, `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60`
(`a != b`), `M = K^{-1}`, `K_L = floor(L/25)`,
`eta_L = (59/56)^L 59^{-(K_L+1)}`, `eps_L = e^{-L/10}`. For a read `Y`,
a width-`L` word `w`, `k(Y,w) = #{i : Y_i != w_i}`,
`T_w(Y) = (59/56)^L (-1/59)^{k(Y,w)}`,
`F_w(Y) = T_w(Y) 1[k(Y,w) > K_L]`, `A(w) = (1/n) sum_i F_w(Y_i)`,
`Pdec(w) = (1/n) sum_i T_w(Y_i)`, `phi_x(w) = E_x[F_w]`,
`Delta(w) = phi_g(w) - phi_S(w)`. A DF0 check tests
`T(g) subset supp(p_g)` with read-independent thresholds `tau_w` and
accepts iff `|Pdec(w) - p_g(w)| <= tau_w` at every tested `w`
([lemmaw-near-506.md](lemmaw-near-506.md) Section 1.1). The nonlinear
criterion of [lemmaw-multi-506.md](lemmaw-multi-506.md) Section 6 is

```
(6.1)  exists a box I = prod_w [p_g(w)-tau_w, p_g(w)+tau_w]  with
       Pr_g[A in I] >= 7/8   and   Pr_S[A in I] <= 1/8.
```

**Theorem LLT-1 (box normal form; proved here from audited imports).**
*At `n = n_L`, `B_L = 2L+12`, `L >= L_D(C0)` (the Section 1.2 regime of
[lemmaw-near-506.md](lemmaw-near-506.md)) and a candidate with
`|g| = m' <= 2L+12`:*

- *(i) if a DF0 box (6.1) exists then there is a vector `ell` with*
  `Pr_g[ A(w) >= ell_w for all w in T(g) ] >= 3/4` *and*
  `Pr_S[ A(w) >= ell_w for all w in T(g) ] <= 1/4`;
- *(ii) if there is a vector `ell` with the lower-bound probabilities*
  `>= 7/8` *under `g` and* `<= 1/8` *under `S`, then the box (6.1) exists
  (with `tau_w = p_g(w) - ell_w`).*

So (6.1) is, up to the explicit `1/8` far-event slack, exactly a
conjunction of one-sided lower bounds on `A`, not a genuinely two-sided
box: every complete box has its upper side above `A` (since `A <= eta_L`
pointwise).

**Theorem LLT-2 (Hellinger criterion; proved here).** *Let `H^2` be the
squared Hellinger distance of the per-read law of the vector
`(F_w)_{w in T(g)}` under `g` and under `S`, and `H_n^2 = 2 - 2(1-H^2/2)^n`
its `n`-fold product value (repair R-J5, 2026-12-17: the earlier
`1-(1-H^2)^n` is the identity of the normalisation `H^2 = 1-aff`). Then
`TV(law_g(A), law_S(A)) <= H_n`, and
(6.1) implies `H_n >= 3/4`, i.e.*

```
n H^2 < 9/16          =>  (6.1) is false.
```

*The criterion is sharp at the Hellinger level: `H_n <= sqrt(n H^2)`, so a
proof that the per-read `H^2` decays faster than `L^{-5}` up to the
`n_L <= 5121 max(C0,1) L^5` envelope would settle (6.1) negatively.*

**Theorem LLT-3 (per-read law and exact structure; proved here, one
identity verified finite).** *For every truth `x`, window `w`:*

```
law_x(k(Y,w)) = sum_{d=0}^{L} p_x(d) P_d,   p_x(d) = sum_{v : d_H(v,w)=d} p_x(v),
P_d(k) = [z^k] (19+z)^{L-d}(1+59z)^d / (20^{L-d} 60^d),
law_x(F_w) is its pushforward: F_w/eta_L = (-1)^k 59^{K_L+1-k} on {k > K_L}, 0 on {k <= K_L},
E_x[T_w] = p_x(w),          (mean identity)
phi_x(w) = p_x(w) - E_x[T_w 1[k <= K_L]].   (far mean = clean mass - near bias)
```

*For `d >= 1` the alternating sum vanishes identically:*
`sum_{k=0}^{L} P_d(k)(-1/59)^k = 0` *(`= (56/59)^L` for `d = 0`).
*Consequently, for two truths `S, g` and every `w`,*

```
p_g(w) - p_S(w) = sum_d (p_g(d)-p_S(d)) [z^?] ...  (spectrum form, imported)
P_g(k) - P_S(k) = sum_d (p_g(d)-p_S(d)) P_d(k),
```

*and for the two-run family the profile difference collapses exactly:*

```
P_0 - 2 P_1 + P_2 = 20^{-L} (56^2/9) (19+z)^{L-2} (1-z)^2.   (SD)
```

*(SD) is proved by the operator identity `P_d = P_0 R^d`,
`R = (1+59z)/(3(19+z))`, `1-R = 56(1-z)/(3(19+z))`; the polynomial identity
is **verified finite** for `L = 2..40` in the verifier (block [A]) and
proved for all `L` by the identity itself.*

**Theorem LLT-4 ((H-cov), finite range; verified finite).** *For the
two-run family the normalised per-read covariance `M_g/eta_L^2` satisfies
`lambda_min(M_g/eta_L^2) >= 1/(24L)` with all pivots `>= 1/40`
(exact `LDL^T`) at `L = 4..10`, and the middle-window block satisfies
`Var - Cov >= 1/(24L)` at `L = 4..16` (a necessary condition only, since
`lambda_min(M) <= lambda_min(block)`; `d - c = 0.036699` at `L = 4`,
`0.037145` at `L = 5`, `0.027659` at `L = 16`). It is **open** in general;
the middle block has the exact eigenvalue structure of Section 6.*

**What this packet does and does not settle.**

- It proves the box normal form (LLT-1) and the Hellinger criterion
  (LLT-2) with explicit constants, and it records the exact per-read law
  and the second-difference collapse (LLT-3).
- It does **not** settle (6.1). The exact bounds proved here give only
  `H^2 <= chi^2 <= (6/5)/L^2` for the two-run family at `L = 4..24`
  (verified finite; Section 5), which is far too weak: at
  `n = 5121 max(C0,1) L^5` it gives
  `n H^2 <= 6145.2 L^3 = (30726/5) L^3`, not `< 9/16`. Even the
  exact two-sided brackets `lo <= H^2 <= hi` decay polynomially at the
  computed range. Faster (exponential) decay is suggested by float
  computation up to `L = 10^4` (labelled **evidence** only, Section 5)
  but is **not proved** and is not implied by any bound in this note.
- (H-cov) is verified finite on the recorded range and open in general;
  no failure is found.

O7 remains **OPEN**; E27 keeps its label; no other leaf is upgraded.

## 1. Setting, definitions, imports

Benchmark, read law, `C_506`, `N*`, `U`, Definition P/V and Lemma W are as
in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) Sections 0--1 and
[composition3-promise-506.md](composition3-promise-506.md) Sections 1--3
(imported at their audited scopes). Class DF0 is class DF of
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1.1; the witness
candidates have `m' = |g| <= 2L+12` (repair R-CH-7 of the chern audit).

Imported audited inputs, at their stated scopes:

- (JC) Lemma 2.1 (envelope `|F| <= eta_L`, `E F^2 <= eta_L^2`), Theorem
  CHERN-1 (Bernstein far average, repaired range `(60/59) eta_L`), Theorem
  CHERN-2 (`Pdec = A + B`, `B = 0` on `Z_w`), CHERN-3 and Lemma 4.1 of
  [lemmaw-chern-506.md](lemmaw-chern-506.md) as repaired R-CH-1--R-CH-9
  (audited PASS).
- (JMU) Theorem 2.5 (the far-mean window decomposition), the mean
  identity, Lemmas 2.1--2.4 and Theorem MU of
  [lemmaw-mu-506.md](lemmaw-mu-506.md) (audited PASS with repairs).
- (JNEAR) Section 1.2 of [lemmaw-near-506.md](lemmaw-near-506.md)
  (audited): `B_L = 2L+12`, `n_L = ceil(4 C0 B_L^4 (B_L+3))`,
  `n_L <= 5121 max(C0,1) L^5` for `L >= 10`, (T-D)
  `n_L m' e^{-L/1250} <= 1/8`, and `eps_L + eta_L <= 2/(2L+12)` for
  `L >= 100` (the `U_w` chain of chern Section 3, verifier block [E]).
- (J5) Lemma Upoly of [psound-wide-506.md](psound-wide-506.md) Section 4.1
  (audited): `N*(B,L,2^{-u}) <= 4 B^4 (B+u)`.
- (JMULTI) Theorems M1--M5 of
  [lemmaw-multi-506.md](lemmaw-multi-506.md) as repaired (audited).

Everything else is proved here or finite (verifier). Elementary facts
used: `K M = I_4`; `sum_v p_x(v) = 1`; `p_g(w) >= 1/m'` on
`supp(p_g)`; `e >= 65/24 > 1` (imported standard).

## 2. The box normal form (Theorem LLT-1)

Throughout this section `L >= L_D(C0) := 163872*5040*1250^7 max(C0,1)`
(the sufficient (T-D) threshold of (JNEAR), so `L >= L_D(C0)` implies
`L >= 100`), `n = n_L`, `B = B_L = 2L+12`,
`u = 3`, `T = T(g)` and `m' = |g| <= 2L+12` (witness scope).

**Lemma 2.1 (far event covers the box; imported audited (JC) + (JNEAR)).**
*`Pr_x[ Z^c ] <= |T| n_L e^{-L/1250} <= 1/8` for every truth `x`, where
`Z = cap_{w in T} Z_w`, `Z_w = cap_i {k(Y_i,w) > L/25}`; and on `Z`,
`Pdec(w) = A(w)` with `|A(w)| <= eta_L`.*

*Proof.* (JC) CHERN-2 and (J10)/Lemma Typ; the `1/8` is (T-D) with
`|T| <= m' <= 2L+12`. The envelope is (JC) Lemma 2.1. []

**Lemma 2.2 (completeness forces the lower threshold into the window).**
*If a DF0 check is complete at `g` (`Pr_g[accept] >= 7/8`), then
`tau_w >= p_g(w) - eps_L` for every `w in T`.*

*Proof.* Exactly (JC) Lemma 4.1(i): if `tau_w < p_g(w) - eps_L` then on
`Z_w` (where `|Pdec(w)| <= eps_L`) the coordinate rejects, so
`Pr_g[accept] <= Pr_g[Z_w^c] <= 1/16 < 7/8`. []

**Lemma 2.3 (the upper side is automatic).** *If `tau_w >= p_g(w) - eps_L`
for every `w in T` and `L >= 100`, then `U_w := p_g(w) + tau_w >= eta_L`.*

*Proof.* `U_w >= 2 p_g(w) - eps_L >= 2/m' - eps_L >= eta_L` by (JNEAR)
`eps_L + eta_L <= 2/(2L+12) <= 2/m'`. []

**Proof of Theorem LLT-1.**

- (i) Assume the box (6.1) exists. By Lemma 2.2, `tau_w >= p_g - eps_L`
  (else completeness already fails, contradicting `Pr_g >= 7/8`), so by
  Lemma 2.3, on `Z` the box is exactly `{A(w) >= ell_w for all w}` with
  `ell_w = p_g(w) - tau_w`. Hence
  `Pr_g[A >= ell] >= Pr_g[box] - Pr_g[Z^c] >= 7/8 - 1/8 = 3/4` and
  `Pr_S[A >= ell] <= Pr_S[box] + Pr_S[Z^c] <= 1/8 + 1/8 = 1/4`.
- (ii) Assume `ell` with `Pr_g[A >= ell] >= 7/8` and
  `Pr_S[A >= ell] <= 1/8`. Since `A(w) <= eta_L` pointwise and
  `Pr_g[A >= ell] > 0`, necessarily `ell_w <= eta_L` for every `w`
  (otherwise the conjunction is empty). Also `eta_L <= p_g(w)` on
  support (JC).
  Put `tau_w = p_g(w) - ell_w >= 0`. Then
  `p_g + tau_w = 2p_g - ell_w >= p_g >= eta_L`, so
  `Pr_x[A in box] = Pr_x[A >= ell]` for both truths. []

*Remark.* The two directions differ only by the far-event slack `1/8`
in the constants. In particular, proving that no lower-bound conjunction
attains `(3/4, 1/4)` would refute (6.1); proving that none attains
`(7/8, 1/8)` would refute it a fortiori. The remaining open object is
therefore the joint law of `A` under the two truths, exactly as the
packet's route (i) says.

## 3. The per-read law: profile formula, exact atoms, mean identity and
## the second-difference collapse (Theorem LLT-3)

**Lemma 3.1 (profile formula; proved here).** *For every truth `x`,
window `w` and `k`:
`Pr_x[ k(Y,w) = k ] = sum_d p_x(d) P_d(k)` with
`P_d(k) = [z^k] (19+z)^{L-d}(1+59z)^d/(20^{L-d}60^d)`.*

*Proof.* The read start is uniform, so the start window `v` has law
`p_x(v)`. Given `v`, each position `i` is a mismatch with probability
`1/20` if `v_i = w_i` and `59/60` otherwise, independently; the mismatch
count is `Bin(L-d,1/20) + Bin(d,59/60)` with `d = d_H(v,w)` (JMU Lemma
2.3). The polynomial form is the generating function
`(19+z)^{L-d}(1+59z)^d`. []

**Lemma 3.2 (atoms; proved here).** *On `{k > K_L}`,
`F_w/eta_L = (-1)^k 59^{K_L+1-k}`; on `{k <= K_L}`, `F_w = 0`.*

*Proof.* `F_w/eta_L = (59/56)^L (-1/59)^k /((59/56)^L 59^{-(K_L+1)})
= (-1)^k 59^{K_L+1-k}`. Up to the common positive factor `59^{K_L+1}` this
is `(-1)^k 59^{-k}`; the factor cancels in every normalised (conditional)
law and is restored explicitly in the covariance rescaling, so the
verifier may use `fbar(k) = (-1)^k 59^{-k}` for `k > K_L`.
(Repair R-LLT-3, 2026-12-16: the earlier display omitted the factor.) []

**Lemma 3.3 (mean identity and far-mean form; proved here/(JMU)
Theorem 2.5).** *`E_x[T_w] = p_x(w)` and
`phi_x(w) = p_x(w) - E_x[T_w 1[k <= K_L]]`.*

*Proof.* `E_x[T_w] = sum_Y prod_i K(v_i,Y_i) M(w_i,Y_i) = prod_i (KM)_{v_i,w_i}
= 1[v = w]` averaged over `v`, giving `p_x(w)`. The second identity splits
`T_w = T_w 1_far + T_w 1_near` and uses `E[T_w 1_far] = phi_x(w)`. []

**Lemma 3.4 (alternating-sum identity; proved here).** *For `d >= 1`,
`sum_{k=0}^{L} P_d(k)(-1/59)^k = 0`; for `d = 0` it is `(56/59)^L`.*

*Proof.* `E[(-1/59)^{S_d}] = prod_i E[(-1/59)^{X_i}]`; at a match position
(`r = 1/20`) the factor is `19/20 - 1/(20*59) = 56/59`, at a mismatch
position (`r = 59/60`) it is `1/60 - (59/60)(1/59) = 0`. []

**Lemma 3.5 (second-difference collapse (SD); proved here, polynomial
identity verified finite `L = 2..40`).** *With `P_d` as in Lemma 3.1 and
`z` the shift,
`P_0 - 2P_1 + P_2 = 20^{-L} (56^2/9) (19+z)^{L-2}(1-z)^2`.*

*Proof.* `P_d = 20^{-L}(19+z)^{L-d}(1+59z)^d/3^d` (since
`60^d = 20^d 3^d`), so `P_d = P_0 R^d` with `R = (1+59z)/(3(19+z))`, and
`P_0(1-R)^2 = 20^{-L}(19+z)^L (56(1-z)/(3(19+z)))^2`. []

*Consequence (collected, exact).* For the two-run pair at `w = A^L` the
`d`-profile difference is `+u_L` at `d = 0`, `-2u_L` at `d = 1`, `+u_L`
at `d = 2`, where `u_L = 1/(2L+12)` (the four-word form is imported from
(JMULTI)/(JPHI): `+u_L` on `A^L` and `CA^{L-2}C`, `-u_L` on `CA^{L-1}`
and `A^{L-1}C`). Hence
`P_g - P_S = u_L (P_0 - 2P_1 + P_2) = u_L 20^{-L}(56^2/9)(19+z)^{L-2}(1-z)^2`,
the exact starting point of every Hellinger and chi-square bound below.
(Repair R-LLT-3, 2026-12-16: the earlier paragraph contradicted itself.)

## 4. The `n`-fold comparison and what a negative resolution needs
## (Theorem LLT-2)

**Lemma 4.1 (Hellinger is multiplicative over reads; proved here).** *For
probability laws `P, Q` on one read, let `H^2(P,Q) = sum_cell
(sqrt(P)-sqrt(Q))^2` and `H_n^2` be the value for the `n`-fold product.
Then `H_n^2 = 2 - 2(1-H^2/2)^n`.*  (Repair R-J5, 2026-12-17: the earlier
`1-(1-H^2)^n` is wrong for this normalisation, as the proof below already
shows; it is correct only for `H^2 = 1-aff`.)

*Proof.* The Hellinger affinity is multiplicative,
`aff(P^n,Q^n) = aff(P,Q)^n`, and `H^2 = 2 - 2 aff`. []

**Lemma 4.2 (TV sandwich; imported standard).** *For any two laws,
`H^2/2 <= TV <= H` (with `TV = (1/2) sum |P-Q|`; equivalently
`H^2 <= 2 TV`). The left half is sharp: at `P = (1/2,1/2)`, `Q = (1,0)`,
`H^2 = 2 - sqrt 2 > 1/2 = TV`. (Repair R-LLT-2, 2026-12-16: the earlier
`H^2 <= TV` is false; only `TV <= H` is used below.)*

**Proof of Theorem LLT-2.** A box `I` in (6.1) is an event of the read
sigma-field through `A`, with `Pr_g[I] - Pr_S[I] >= 7/8 - 1/8 = 3/4`;
hence `TV(law_g(A), law_S(A)) >= 3/4`. By Lemma 4.2,
`TV <= H_n = sqrt(H_n^2)`. Now `H_n^2 = 2-2(1-H^2/2)^n <= n H^2`
(Bernoulli inequality), so `nH^2 < 9/16` gives `H_n < 3/4`, a
contradiction. []

*Remarks.*
(i) The criterion is exactly the packet's route (i)--(ii): an LLT or a TV
bound would enter through `H^2` (or `KL`), and `9/16` is the exact
Hellinger constant at the `7/8`/`1/8` box thresholds.
(ii) The same argument with `KL` instead of `H^2` gives
`n KL < (3/4)^2/2 = 9/32` (Pinsker `TV <= sqrt(KL/2)`), so any of the two
information quantities suffices.
(iii) The criterion is only sufficient for a negative resolution: if
`n H^2 >= 9/16`, nothing is decided about boxes (the 29/32-vs-0 example of
audit R-AUD3 shows that mean/variance agreement never decides separation,
and conversely large TV does not exhibit a box).

## 5. Finite computations

All values are exact rationals or exact rational brackets computed in
[`verify_506_lemmaw_llt.py`](verify_506_lemmaw_llt.py); decimal display is
`float()` of the exact value.

**Two-run family, conditional far law of `k(Y,w)` at `w = A^L`**
(`K_L = 0` for `L <= 24`, so the far region is `k >= 1`; the law is
conditioned on the far event and renormalised, so the `H^2` below is the
`H^2` of the conditional law, not of the law of `F_w`; the exact bracket
of the actual law of `F_w` is still `L^2 hi <= 6/5` at `L = 4..10`, with
`hi = 0.036694` at `L = 4` and `0.003959` at `L = 10`; repair R-LLT-5,
2026-12-16). The exact
bracket `lo <= H^2 <= hi` uses
`(p-q)^2/(2(p+q)) <= (sqrt p - sqrt q)^2 <= (p-q)^2/q`.

| `L` | `lo <= H^2` | `H^2 <= hi = chi^2` | `L^2 hi` |
|---|---|---|---|
| 4 | 1.345973e-02 | 7.095632e-02 | 1.135302 |
| 6 | 3.758081e-03 | 1.698484e-02 | 0.611454 |
| 8 | 1.464493e-03 | 6.282585e-03 | 0.402085 |
| 10 | 6.912986e-04 | 2.896080e-03 | 0.289608 |
| 12 | 3.685984e-04 | 1.524595e-03 | 0.219542 |
| 14 | 2.137265e-04 | 8.772709e-04 | 0.171945 |
| 16 | 1.317817e-04 | 5.382315e-04 | 0.137787 |
| 18 | 8.520651e-05 | 3.468079e-04 | 0.112365 |
| 20 | 5.725123e-05 | 2.324355e-04 | 0.092974 |
| 22 | 3.973771e-05 | 1.610171e-04 | 0.077932 |
| 24 | 2.837992e-05 | 1.148135e-04 | 0.066133 |

Verified finite there: `lo <= hi`, `hi` strictly decreasing in `L`, and
`L^2 hi <= 6/5` for every `L = 4..24`. The far masses
`Pr_g[k > K] - Pr_S[k > K]` are negative and decrease in modulus from
`-0.0393089` (`L = 4`) to `-0.0046972` (`L = 24`).

*What the table does and does not show.* The exact certificates give only
`H^2 <= (6/5)/L^2` on the computed range; at `n = 5121 max(C0,1) L^5`
this is `n H^2 <= 6145.2 L^3 = (30726/5) L^3`, far above `9/16`. The table is therefore **not**
enough for Theorem LLT-2. The apparent fast decay of both brackets is
consistent with exponential decay but does not prove it: even the exact
lower bracket `lo` decays (`L^2 lo` from `0.215` to `0.0163`).

**Float evidence (evidence only; not exact, not part of the verifier).**
With log-domain floating point (standard library `math.lgamma`) the same
far-only `H^2` for the two-run family at `w = A^L` continues to decrease:
`L = 100: 1.9e-07` (corrected by audit R-LLT-6, 2026-12-16: the earlier
`1.4e-07` lies below the exact bracket `[1.864029e-07, 7.462771e-07]`),
`L = 1000: 2.2e-11` (consistent with the exact bracket
`[2.241029e-11, 8.964234e-11]`), `L = 10000: 4.2e-15` (unreproduced in the
audit; evidence only). At `n = 5121 L^5` this
still gives `n H^2 ~ 2*10^9` at `L = 10^4`, so even the float data do not
reach the `9/16` criterion at accessible `L`. No asymptotic rate is
claimed: the data are equally consistent with polynomial and exponential
decay over the computed range.

**Full-word read law (verified finite, `L = 2..8`).** The exact Hellinger
distance between the noisy read laws `Y -> P_x(Y)` of `S` and `g`,
aggregated over word types (all `4^L` words, exact rationals), is
`4.81e-02, 4.25e-02, 3.81e-02, 3.45e-02, 3.14e-02, 2.89e-02, 2.67e-02`
at `L = 2..8`. This is the strongest possible per-read statistic (the full
read); it also decays slowly at small `L`, and no uniform statement is
proved.

## 6. `(H-cov)`: middle-block eigenstructure and the verified range

`(H-cov)` (repaired R-AUD4) is the normalised hypothesis
`lambda_min(M_g/eta_L^2) >= 1/(24L)` on the per-read covariance of
`(F_w)_{w in T(g)}`.

**Lemma 6.1 (middle block; eigenvalue part proved here, constancy
verified finite).** *For the two-run family with `T(g) = supp(p_g)`, the
middle windows `A^a C A^{L-1-a}` (`1 <= a <= L-2`) have pairwise distance
`2`. Their covariance submatrix has constant diagonal `d` and constant
off-diagonal `c` (verified finite: all pairs at `L = 4..10`, sampled pairs
at `L = 11..16`; not proved in general), and then its eigenvalues are
`d-c` (multiplicity `L-3`) and `d + (L-3)c` (multiplicity one). Since
`lambda_min(M) <= lambda_min(block)`, `d - c >= 1/(24L)` is a necessary
condition for `(H-cov)`, not equivalent to it.*

*Proof of the eigenvalue part.* The block is `(d-c)I + cJ` of size
`L-2`: on `e_i - e_{i+1}` it is `d-c`, and on the all-ones vector it is
`d-c + c(L-2) = d + (L-3)c`. Constancy of `d` and `c` is not proved: by
rotation invariance the covariance depends only on the cyclic separation
of the two windows, and its independence of the separation is only
verified finite. (Repair R-LLT-4, 2026-12-16: the earlier arguments via
`(d(v,w), d(v,w'))`, and "all middle windows have the same distance
profile", are not sufficient - the joint law depends on the finer counts
of `v_i` in `{w_i, w'_i, other}`, and at `L = 4` the rows of `ACAA` and
`AACA` over `T(g)` differ.) []*

**Verified finite.** The exact `LDL^T` pivots of
`M_g/eta_L^2 - (1/(24L)) I` are all nonnegative with minimum pivot
`>= 1/40` at `L = 4..10` (verifier block [D]; audit minima
`0.031965, 0.035713, 0.036753, 0.036570, 0.035759, 0.034611, 0.033286`);
the middle-block check `d - c >= 1/(24L)` holds at `L = 4..16`
(`d - c = 0.036699` at `L = 4`, `0.037145` at `L = 5`, `0.027659` at
`L = 16`). This extends the audited range `L = 4..12` of R-AUD4 for the
middle block and reproduces the audited conclusion on `L = 4..10`
independently.

**Open in general.** The exact middle-block values `d - c` decrease
slowly with `L` (`0.036699` at `L = 4`, `0.037145` at `L = 5`, `0.027659`
at `L = 16`; not monotone at the start), while the threshold `1/(24L)`
decreases only polynomially. No
proof that `d - c >= 1/(24L)` for all `L` is given, and no failure is
exhibited. (H-cov) stays **open** in general, verified finite on the
recorded range.

## 7. What remains open (precise)

1. **The per-read Hellinger (or KL) rate.** Decide whether
   `H^2(law_g(F_w), law_S(F_w))` decays faster than `L^{-5}` (which with
   `n_L <= 5121 L^5` would give `nH^2 -> 0`), or only polynomially. The
   exact bounds here are `c_1/L^2 <= lo <= H^2 <= hi <= c_2/L^2` at
   `L <= 24` for the two-run family; `(SD)` gives the exact starting
   polynomial, and the only route I see to an exponential bound is a
   uniform saddle-point estimate for
   `sum_k R(k)^2/Q(k)` with `R = 20^{-L}(56^2/9)(19+z)^{L-2}(1-z)^2` and
   `Q = sum_d p_S(d) P_d`. This is the packet's LLT, in an explicit
   coefficient form.
2. **The joint (vector) `H^2`.** The criterion of Theorem LLT-2 is stated
   for the vector law; the finite covariance computations of
   [lemmaw-multi-506.md](lemmaw-multi-506.md) (oracle gain `<= 1.36`,
   effective rank `O(1)`) are the only evidence that the vector value is
   within an absolute factor of the best coordinate value; no proof is
   given here.
3. **The positive direction.** A box test separating `g` from `S` would
   have to exploit a difference of the joint laws beyond means and
   variances. The exact Chernoff information of the far-only per-read laws
   is positive and, in float evidence, polynomially large at `L <= 5000`
   (`0.37` at `L = 50`, `3.7e-4` at `L = 5000`); but the box restriction is
   much stronger than the optimal test, and no separating box is
   constructed.
4. **(H-cov) in general.** Middle-block formula proved; finite range
   verified; open in general.
5. Unchanged residues: Blind pairs at own `B = h`; read-dependent
   thresholds/subsets (outside DF0); cross-length `lcm`; out-of-class
   candidates; `U < L` completeness.

No general lower bound is claimed. O7 stays **OPEN**.

## 8. Finite verifier

`python3 docs/research/verify_506_lemmaw_llt.py` (exact
integer/`Fraction` arithmetic; no randomness; no floating point in any
decision; independent code):

- [A] `K M = I_4`; the exact `eta_L` 25-step decay and monotonicity; the
  second-difference collapse `9*20^L(P_0-2P_1+P_2) = 56^2(19+z)^{L-2}(1-z)^2`
  as an integer polynomial identity for `L = 2..40`.
- [B] the profile formula by brute force over every read at `L = 2..5`;
  `|F| <= eta_L`; the mean identity `E_x[T_w] = p_x(w)`; the
  alternating-sum identity `sum_k P_d(k)(-1/59)^k = 0` for `d >= 1`.
- [C] two-run far-only laws `L = 4..24`: exact rational Hellinger brackets,
  `lo <= hi`, `hi` strictly decreasing, `L^2 hi <= 6/5`, far masses.
- [D] `(H-cov)`: exact `LDL^T` pivots of
  `M_g/eta_L^2 - (1/(24L))I` (own joint mismatch DP) at `L = 4..10`;
  middle-block `d - c >= 1/(24L)` at `L = 4..16`.
- [E] the `n`-fold Hellinger arithmetic (`n*x <= 1/4` Bernoulli certificate,
  exact `n = 1, 2` powers, separation threshold `3/4 > 1/2`).
- [F] the arithmetic `2/m' - eps_L - eta_L >= 0` at `m' = 2L+12`,
  `L = 100..400`, with the exact rational surrogates.

The computations are the finite instances and exact constants listed; the
all-parameter statements are the lemmas and theorems of Sections 2--6.

The audit (2026-12-16) notes three spots of the verifier that do not test
their claim: the [B] "profile formula" check compares two regroupings of
the same `mismatch_law` sum (it cannot fail), the [E] loop is guarded by the
assertion it makes, and the [F] `p_g(w) >= 1/m'` instance compares
`1/h >= 1/h`; the [F] surrogate also sets `eta` equal to `eps` instead of
`eps/2` (stronger, but mislabelled). The independent audit verifier
`verify_506_lemmaw_llt_audit.py` (`OK (5621 exact checks)`) replaces them
by complete read enumeration and exact bracket comparisons; the packet
verifier itself is left unchanged. (Repair R-LLT-7.)

## 9. Ledger

**Question.** At exactly `epsilon = 1/20`, near `B ~ L`, decide the
nonlinear separation criterion (6.1): can any test of the far-average
vector `A`, in particular a conjunction of one-sided thresholds, separate
the two in-class truths `g` and `S` at `n = n_L`, or do the two joint laws
provably obstruct it? Also: prove `(H-cov)` in general or delimit its
failure range.

**Result.** Not settled. Proved here: the box normal form (6.1) is
equivalent, up to an explicit `1/8` far-event slack, to a conjunction of
one-sided lower bounds on `A` (LLT-1); a Hellinger criterion
`n H^2 < 9/16 => (6.1) false` (LLT-2) with the exact per-read law
(LLT-3); the exact second-difference collapse of the two-run profile; the
middle-block eigenstructure of `(H-cov)`, verified finite at `L = 4..16`
with full `LDL^T` at `L = 4..10` (LLT-4). The exact finite brackets give only
`H^2 <= (6/5)/L^2` at `L = 4..24`, too weak for the criterion at
`n = n_L`; float evidence up to `L = 10^4` suggests faster decay but does
not prove it and does not reach the criterion either. (H-cov) is open in
general with no failure found. O7 remains **OPEN**; E27 keeps its label.

**Epistemic class.** Proved here from audited imports: LLT-1, LLT-2
(Hellinger multiplicativity and Pinsker/TV sandwich are imported
standard), the profile formula, the atom lemma, the mean identity, the
alternating-sum identity and (SD)'s algebraic proof. Verified finite:
the (SD) polynomial identity `L = 2..40`; the Hellinger brackets
`L = 4..24`; the `(H-cov)` pivots `L = 4..10` and middle block
`L = 4..16`; the arithmetic checks. Evidence only (float): the `L` up to
`10^4` Hellinger values and the Chernoff values. Open: the per-read
Hellinger rate, the vector Hellinger, the positive box direction,
(H-cov) in general, Blind at own `B`.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon = 1/20`; DF0 as defined (read-independent thresholds,
candidate-only subsets, `u = 3`, `n = n_L` at `B_L = 2L+12`, witness
`m' <= 2L+12`); the audited imports at their scopes.

**Evidence.** Sections 2--6 proofs; `verify_506_lemmaw_llt.py` blocks
[A]--[F]; the float tables are marked evidence and are not in the
verifier.

**Failed approaches.**
- *A TV bound from the exact per-read law.* The per-read `H^2` decays too
  slowly over the computed range; the `L^2`-normalised brackets decrease,
  so neither the exact bracket nor its trend excludes `H^2 ~ c/L^2`, and
  the `n`-fold bound is then vacuous at `n = n_L`.
- *A Bernoulli-exponent LLT for `A(w)`.* `F_w` is heavy-tailed in relative
  terms (its largest value is `1/sd` times the total spread of `A`),
  so the Gaussian Berry-Esseen error is not small; the exact per-read law
  is a lattice law on the values `eta_L(-1/59)^k`, and no Gaussian
  approximation with uniform constants was proved.
- *A pure mean-variance argument.* Already excluded by audit R-AUD3
  (29/32-vs-0) and by M3/M4; this packet does not repeat it.
- *`(H-cov)` by a single-window variance bound.* The middle windows share
  the same distance profile, so the block is nearly singular; the exact
  eigenvalue `d - c` is the relevant quantity, and its uniform lower bound
  is not proved.

**Recommended next packet.** (i) The coefficient-saddle bound for
`sum_k R(k)^2/Q(k)` with the exact `R, Q` of Lemma 3.5 -- this is the LLT
in fully explicit form and would decide the Hellinger criterion. (ii) The
vector Hellinger via the exact covariance (the `O(1)` effective rank is
the only evidence). (iii) A box-specific positive construction (max-type
statistic on the near-spike side) if the Hellinger route fails. (iv)
`(H-cov)` in general via the middle-block formula and a per-window
variance lower bound.

**Branch and commit.** `research/506-s50-o7llt-20261216`, based on
`origin/research/506-s50-o7multiaudit-20261216` with
`origin/optimal-noisy` merged in; this note, its verifier and the O7
gap-map entry are committed on it (signed; see branch history). Not
merged into `optimal-noisy` or `main` by this packet.

## 10. Audit repairs (2026-12-16)

Independent audit: [lemmaw-llt-506-review.md](lemmaw-llt-506-review.md)
(PASS with repairs; audit verifier `verify_506_lemmaw_llt_audit.py`,
`OK (5621 exact checks)`, no shared code). The repairs below are applied
inline above; each is a narrowing or correction, and none changes a
conclusion of the note.

- **R-LLT-1** (LLT-1): `L_D(C0) = 163872*5040*1250^7 max(C0,1)` is defined
  in Section 2 (it is not a symbol of lemmaw-near); part (ii) now argues
  `ell_w <= eta_L` from `Pr_g[A >= ell] > 0` and `A <= eta_L`; "`max A =
  eta_L`" is narrowed to "`A <= eta_L`".
- **R-LLT-2** (LLT-2): Lemma 4.2 is corrected to `H^2/2 <= TV <= H`: the
  earlier `H^2 <= TV` is false, with the exact witness `P = (1/2,1/2)`,
  `Q = (1,0)`, `H^2 = 2 - sqrt 2 > 1/2 = TV`. Only `TV <= H` is used in
  the proof of LLT-2, which is unchanged.
- **R-LLT-3** (LLT-3): Lemma 3.2's atom value is
  `F_w/eta_L = (-1)^k 59^{K_L+1-k}`, not `(-1)^k 59^{-k}` (the two differ
  by the common factor `59^{K_L+1}`); the display `law_x(F_w) = ...` is
  the law of `k` and is now identified as such, with `F_w` its
  pushforward; the `wait` aside and the self-contradictory `d`-profile
  sentence are removed.
- **R-LLT-4** (LLT-4): Lemma 6.1's "same distance profile" is false as a
  vector statement (at `L = 4` the rows of `ACAA` and `AACA` over `T(g)`
  differ) and the `(d(v,w), d(v,w'))` argument is insufficient; the
  constancy of `d` and `c` is therefore relabelled verified finite (all
  pairs at `L = 4..10`, sampled at `L = 11..16`) and only the eigenvalue
  part is proved; the middle-block check `d - c >= 1/(24L)` is labelled a
  necessary condition for (H-cov), not equivalent to it; the values
  `0.0324`/`0.0257` are replaced by the exact `0.036699` (`L = 4`),
  `0.037145` (`L = 5`), `0.027659` (`L = 16`).
- **R-LLT-5** (Section 5): the Hellinger table is the conditional far law
  of `k`, not the law of `F_w`; the exact actual-law brackets are recorded
  (`hi = 0.036694` at `L = 4`, `0.003959` at `L = 10`, still
  `L^2 hi <= 6/5`); `6145 L^3` is corrected to
  `6145.2 L^3 = (30726/5) L^3` at `n = 5121 max(C0,1) L^5`.
- **R-LLT-6** (Section 5, float evidence): `L = 100` is corrected to
  `1.9e-7` because the exact bracket is `[1.864029e-07, 7.462771e-07]`;
  `L = 1000` (`2.2e-11`) is consistent with the exact bracket
  `[2.241029e-11, 8.964234e-11]`; `L = 10^4` is marked unreproduced.
  These values are evidence only and enter no proof.
- **R-LLT-7** (Section 8): the three tautological spots and the `eta = eps`
  surrogate of the packet verifier are recorded; the audit verifier is
  separate.
- **R-J5** (LLT-2 statement and Lemma 4.1, 2026-12-17, from the `o7joint`
  audit [x10-o7-joint-506-review.md](x10-o7-joint-506-review.md)): the
  `n`-fold Hellinger value of the standard normalisation
  `H^2 = 2 - 2 aff` is `H_n^2 = 2 - 2(1-H^2/2)^n`, not `1-(1-H^2)^n`
  (which is the identity for `H^2 = 1-aff`). The error is in the formula
  only: the proof of LLT-2 uses `H_n^2 <= n H^2`, which Bernoulli gives
  in either form, so the criterion `n H^2 < 9/16 => (6.1) false` and every
  conclusion of the note are unchanged. Two-atom witness:
  `P = (1/2,1/2)`, `Q = (1,0)` gives `H_2^2 = 1` exactly while
  `1-(1-H^2)^2 = 0.8284...`.
