# Independent audit of the `R2` fixed-point note: contraction refutation, `Bcap(n)` read count, two-block blindness (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **independent audit; item 1 PASS with repair, item 2 FAIL (read
count PASS with repair, `N*` comparison FAIL), item 3 PASS with repair,
status honesty PASS with repair.** Session 50, 2026-12-13, branch
`research/506-s50-r2fpaudit-20261213`, based on
`origin/research/506-s50-r2fp-20261213` at `a8cabeb4` (the audited note
[r2-mass-fp-506.md](r2-mass-fp-506.md) and verifier
[verify_506_r2_mass_fp.py](verify_506_r2_mass_fp.py)). Exactly
`epsilon = 1/20` symmetric substitution throughout; no other noise rate
is considered. No Lean, no manuscript change, no milestone completion.
Nothing here is a general lower bound: the audit only checks the stated
claims, and the obstruction audited is for a stated statistic family.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Lemma 2.1, idempotence, fixed set, Lipschitz constant | **PASS with repair.** Lemma 2.1 and the idempotence of `Phi` are correct and exactly re-checked. The fixed set has dimension `|A|-r`, not `h-r`; `r<h` must be `r<|A|`; the Lipschitz constant is proved `>=1`, not `=1`; the witness's `pi*` values quoted in Sec. 2.3 are `theta*`; the merged region is a ball in the mass variable, and its radius `1/(2h)` uses the `n` threshold, not `(I_7)` alone. The `L=9, h=11` instance itself passes. |
| 2a | Read count with `Bcap = Bcap(n)` | **PASS with repair.** The scales `Theta(A^2 h^8 L/u)` (uncapped) and `Theta(A h^4 Kguard^2)` (capped) follow exactly. The step `Bcap(n_seed) >= h` as written needs `A L^3 >= 480000u`, not `A h^2 L >= 30000u`; the stronger inequality holds. The note's `Bcap(h^6) = 10723` is wrong: the exact value is `10733`. The quoted slope `3.3101` and exponent `0.3395` are the linearised values; at `h = K//2` the exact `k` is `98` and the exact exponent lies in `(1/2, 1)`. |
| 2b | Comparison with `N*` | **FAIL.** The recorded dense-split upper bound at `B = h = K//2` is `C[4^L + t h^4 V^L(...)]`, and `4^L` dominates `h^4 V^L` by more than `10^200` at `L=400`. Even the repaired `n_seed >= A h^6` is below `4^L` by more than `10^180`. The claimed `n_seed/N* -> infinity` does not follow; it would follow from the **open** uniform bound `X5(5)`, `N* <= C B^4 t/L`. |
| 3 | Theorem 4.1 and Proposition 4.2 | **PASS with repair.** Theorem 4.1's statement has an off-by-one: the correct extent condition is `E <= k0` (equivalently `span(P) <= k0-1`, as in the merged Theorem 4.1), not `E <= k0-1`. Its proof already proves `E <= k0`, and the note's own "in particular, extent at most `L-1`" uses `E <= k0`. Proposition 4.2 is exactly verified. |
| -- | Status honesty | **PASS with repair.** The family obstruction is honestly labelled. But "no `C` works on this route" is not proved (2b), and `n_seed` is a sufficient read count, not a proved lower bound for `N_A`; `N_A <= C N*` is not refuted. `(FP)` is honestly called open; only its contraction route is refuted. |

## 1. Inputs and method

* **Audited:** [r2-mass-fp-506.md](r2-mass-fp-506.md) and
  [verify_506_r2_mass_fp.py](verify_506_r2_mass_fp.py) at `a8cabeb4`
  (three commits over `bb5ac8ab`: `78e09adc`, `3c0dff30`, `a8cabeb4`).
* **Merged base:** [r2-mass-506.md](r2-mass-506.md) at `bb5ac8ab`. It is
  unchanged on `origin/optimal-noisy` through `21743dd1` (checked with
  `git diff`), so the definitions audited here are the merged ones. Also
  used: [nstar-scale-506.md](nstar-scale-506.md) Sec. 5,
  [dense-split-certificate-506.md](dense-split-certificate-506.md)
  Eq. (1), [composition3-promise-506.md](composition3-promise-506.md)
  Sec. 1 and `X5`, and the scope lock
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
* **Independent verifier:**
  [verify_506_r2_mass_fp_audit.py](verify_506_r2_mass_fp_audit.py), 191
  exact checks, written from scratch (own window, component, Gaussian
  elimination and enumeration code), `int` and `Fraction` only, no float
  in any decision, no randomness. Run
  `python3 docs/research/verify_506_r2_mass_fp_audit.py`.
* **Independence.** The audit was not written by the authors of the
  audited note. I read the audited note and verifier, then re-derived the
  finite claims with separate code; the analytic claims are checked
  against the merged definitions.

## 2. Item 1: Lemma 2.1, idempotence, fixed set, Lipschitz constant

### 2.1 What is correct

**Lemma 2.1 is correct.** With `M(theta)_{G,G'} = (1/mu_{G'}) sum_{w in G'} theta_w R_{G,w}`
and `pi_w = theta_w/mu_{G(w)}`, one has
`M(theta)_{G,G'} = sum_{w in G'} pi_w R_{G,w}`, and
`M(theta) mu = R theta`. Both identities are exactly re-checked on the
`L=9` witness and on `CCAACA` at `L=4`, and `M` is unchanged when `mu`
is scaled at fixed `pi`. This matches [r2-mass-506.md](r2-mass-506.md)
Lemma 3.1.

**Proposition 2.2(1)-(2) is correct.** For `Phi(theta) = pi(theta) . mu(pi(theta))`
with `mu(pi) = Norm(M(pi)^{-1} T/n)`, one has `pi(Phi(theta)) = pi(theta)`
and `Phi(Phi(theta)) = Phi(theta)`; both are exactly re-checked at `pi*`
and at a far `pi`. The same holds for the unnormalised mass map
`mu -> (20/19)^k M(mu)^{-1} T/n`, because `pi(mu)` is scale-invariant.

**The witness passes.** `CAAAAACAAAA` at `L=9, h=11`:

* `h >= L`, it is primitive, and the exhaustive enumeration over its union
  alphabet (`2^11` words) finds a single rotation class with the same
  own-length `L`-spectrum, so it is in `C_506`;
* `ceil(6L/5) = 11 <= h = 11 < K = 12`, so it is in `R2` by the formula;
* its support has `10` distinct windows in `8` components: six singletons
  and two Hamming-distance-1 pairs, with `AAAACAAAA` of multiplicity two;
* `M(pi*)` is invertible, `mu(pi*) = mu*`, and at `t = 1/4` the competing
  fixed point `theta(pi_t)` is a positive weight vector summing to one,
  with exact `max_w |theta(pi_t)_w - theta*_w| <= 1/(2h) = 1/22` and
  `max_G |mu(pi_t)_G - mu*_G| >= 1/100`.

**The no-contraction conclusion is correct for `Phi`.** Two distinct fixed
points exclude a contraction with constant `<1` on any set containing
both, in any metric (if `x != y` are fixed, `d(x,y) = d(Phi x, Phi y) <= q d(x,y)`
forces `q >= 1`). The specific iteration of
[r2-mass-506.md](r2-mass-506.md) Sec. 3.3 is also excluded: `M` depends
only on `pi(mu)`, so at fixed `pi` the map is constant in `mu`, hence
idempotent.

### 2.2 The class of procedures actually ruled out

Ruled out:

* any contraction (any metric) on a region containing two fixed points of
  `Phi`, hence the Banach fixed-point argument for `Phi`;
* the Picard/fixed-point iteration of `Phi` and of the unnormalised mass
  map `mu -> (20/19)^k M(mu)^{-1} T/n`: it reaches a fixed point in one
  step and the point is selected by the initial `pi`, not by the truth.

**Not ruled out:**

* Newton-type iterations on `theta - Phi(theta) = 0`: a continuum of zeros
  does not prevent Newton's method from converging to a particular one;
* monotone iterations: no monotonicity is proved, and even with it a
  monotone iteration can converge to a fixed point selected by its start;
  the packet item mentions "contraction or monotone iteration", but the
  note only addresses the contraction, and its Corollary 2.3 states only
  the contraction case;
* any method that supplies `pi` from outside, e.g. the assignment-based
  `t_P`, `t_T` step, or a proof that the support determines `pi` (the
  note's dichotomy, which is honest).

### 2.3 Repairs

1. **Fixed-set dimension.** Proposition 2.2(3) says "a union of simplices
   of total dimension `h-r`". The parameter `pi` runs over
   `prod_G Simplex(G)`, of dimension `sum_G (|G|-1) = |A|-r`, and
   `pi -> theta(pi)` is injective (`pi(theta(pi)) = pi`). The correct
   dimension is `|A|-r`. For the witness, `|A|-r = 2` while `h-r = 3`.
   The support is the set of *distinct* windows (`|A| <= h`), not "the `h`
   distinct length-`L` windows" as Sec. 2.1 says.
2. **The hypothesis `r<h`.** Corollary 2.3 assumes "some component has at
   least two windows (`r < h`)". The correct equivalent is `r < |A|`
   (a component with two windows forces `r <= |A|-1`); `r < h` is
   necessary but not sufficient when `|A| < h`.
3. **"Lipschitz constant exactly 1".** Proposition 2.2(4) proves
   `||Phi(x)-Phi(y)|| = ||x-y||` for two fixed points, i.e. a Lipschitz
   constant `>= 1`; it also gives exactly `1` on the fixed set, where
   `Phi` is the identity. No upper bound of `1` is proved on a larger set,
   so "exactly 1" should be "at least 1 on any set containing two fixed
   points (exactly 1 on the fixed set)". The conclusion "no constant `<1`"
   is unaffected.
4. **The `pi*` values.** Sec. 2.3 says "the window `AAAACAAAA` occurring
   twice, so `pi*` is not uniform (`pi* = 2/11` there and `1/11`
   elsewhere)". These are `theta*` values. In fact `pi* = 1` at the
   duplicated window (it is a singleton component of mass `2/11`),
   `pi* = 1/2` on the four windows of the two two-window components, and
   `pi* = 1` on the six singleton windows. The non-uniformity of `pi*`
   comes from the two-window components, not from the multiplicity.
5. **The merged region is in the mass variable.** The region of
   [r2-mass-506.md](r2-mass-506.md) Sec. 3.3 is the ball of radius
   `2 E_seed` around the truth for the map in `mu`, not a ball in `theta`.
   The fixed-point continuum exists for that map too
   (`mu(pi) = (20/19)^k M(pi)^{-1} T/n` and `pi(mu(pi)) = pi`), so the
   conclusion survives, but the statement should be made in `mu` (or both
   parameterisations). The radius bound `2 E_seed <= 1/(2h)` uses
   `E_seed <= Delta/2`, which is the `n` threshold of (3.1), not
   `(I_7)` alone (`(I_7)` gives only `E_seed <= Delta`, hence
   `2 E_seed <= 1/h`).
6. **Scope remark.** The witness is at `L=9`, below the `L>=400` regime
   where the sup interface is used. `R2` is defined by the formula for
   every `L`, and the fixed-point phenomenon uses none of the `L>=400`
   machinery, so this is an illustration rather than an interface
   instance; it should be labelled as such.

## 3. Item 2: the read count and `N*`

### 3.1 The read count is correct as a scale (with one repaired step)

From [r2-mass-506.md](r2-mass-506.md) Theorem 3.2 and repair `2f`,
`(I_7)` holds under `(FP)` at every `n` with

```
n >= A h^4 Bcap_eff(n)^2,   A = 8*57^4 Lambda (20/19)^{2k}/(1-rho)^2,
n >= (16200/49) ln(8hL/eps) h^2 Bcap_eff(n)^2,
Bcap(n) = max{L, max{b : 30000 b^4 u <= nL}},   Bcap_eff = min(Bcap, Kguard).
```

Substituting `Bcap^4 <= nL/(30000u)` into the first line gives
`n_seed >= A^2 h^8 L/(30000u)` in the uncapped regime; the matching upper
bound follows from monotonicity, so `n_seed = Theta(A^2 h^8 L/u)`. Once
`Bcap_eff = Kguard`, `n_seed = Theta(A h^4 Kguard^2)`. Both are
`h^{8+Theta(1)} L/u` and `h^{4+Theta(1)} Kguard^2`. This part is correct.

**The step `Bcap(n_seed) >= h`.** The note argues: "Because
`A h^2 L >= 30000u`, `n_seed >= A h^6`; otherwise `Bcap_eff(n_seed) < h`
and ... gives `A h^2 L < 30000u`, a contradiction." The arithmetic of the
contradiction is off. With `n = n_seed` and `b = Bcap_eff(n) < h` (so
`b = Bcap`):

* if `b > L`: `nL < 30000u (b+1)^4 <= 30000u h^4` and
  `n >= A h^4 b^2 >= A h^4 L^2`, hence `A L^3 < 30000u`;
* if `b = L`: `nL < 30000u (L+1)^4 <= 30000u * 16 L^3` and
  `n >= A h^4 L^2`, hence `A L^3 < 480000u`.

So the needed inequality is `A L^3 >= 480000u`, not `A h^2 L >= 30000u`.
It holds: `A >= 8*57^4*Lambda >= 8*57^4*11` (the last needs
`Lambda > 11`; `Lambda = ln(2h/eta) >= ln(64h) >= 17 ln 2 > 11` using the
audited `ln 2 >= 2/3` and `64h >= 2^17`), and
`8*57^4*11*L^3 >= 480000u` is an exact integer check (the left side is at
least `5.9 x 10^16`). Hence `Bcap_eff(n_seed) >= h` and then
`n_seed >= A h^4 Bcap_eff^2 >= A h^6`. The conclusion is true; the written
proof must be replaced by this one.

**A wrong finite value.** The note says `Bcap(h^6) = 10723` at
`L=400, h=1200, u=3`. The exact value is `10733`:
`30000*10733^4*3 <= 1200^6*400 < 30000*10734^4*3`, and `10724` is also
admissible, so `10723` is not the maximum. The audited verifier checks
only `b > h`, never the value, so its 68 passing checks do not catch this.

**A wrong slope and exponent.** The note quotes
`k(Bcap,1/4)/ln Bcap -> L/((56/57)(tau-4)) = 3.3101...` and
`(20/19)^{2k} = h^{0.3395+o(1)}`, with the verifier's comment "only the
rigorous bracket `1/4 < exponent < 1/2`". At `h = K//2` the exact seed
size is `k = 98`, and exactly
`h^{1/2} < (20/19)^{2k} < h`: the exponent at the checked point lies in
`(1/2, 1)`, not in `(1/4, 1/2)`. The slope formula linearises
`ln(1-x) ~ -x` at `x = (56/57)k/L = 0.2407`, where the linearisation is
not valid (the exact value is `98/ln h`, not `3.3101`). The qualitative
conclusion "the exponent is not `o(1)`" is unaffected: `k = Theta(L)`
(at `L=400`, `k/L = 0.245`).

### 3.2 The `N*` comparison fails

The note uses `N* <= c h^4 t V^L` with an absolute `c` at `B = h = K//2`.
The recorded dense-split upper bound is, exactly,
`C[4^L + t G^4 W_G]` with `G <= B` and `W_G = U V^{L-1} + V^L/G <= (1+c') V^L`
([dense-split-certificate-506.md](dense-split-certificate-506.md) Eq. (1),
[coverage-map-506.md](coverage-map-506.md) P1). It is `O(B^4 t V^L)` with
an absolute constant only if `B^4 V^L` dominates `4^L`. It does not at
`B = h = K//2`:

* `L=400`: `K = 16356417`, `h = 8178208`, and
  `4^L > 10^200 h^4 V^L` (exact integers:
  `12544^L > 10^200 h^4 3307^L`), indeed `3 h^4 V^L < 4^L`; `t >= 3` and
  the factor `1+c'` only worsen the ratio, far inside the `10^200`
  margin;
* the same comparison holds uniformly in the regime used: `h = K//2`
  satisfies `ln h = (L/2) ln V + O(ln L)`, so
  `ln(h^4 V^L) = 3L ln V + O(ln L)` while `ln 4^L = L ln 4`, and
  `ln 4 - 3 ln V > 0` (with `ln 2 >= 2/3` and `ln(1+x) <= x`:
  `ln 4 - 3 ln V >= 4/3 - 3*(171/3136) > 0`); hence
  `4^L/(h^4 V^L) = exp(Theta(L))` for all large `L`.

So the recorded upper bound at `B = K//2` is `O(4^L)`, not
`O(h^4 t V^L)`. Even the repaired lower bound `n_seed >= A h^6` is below
it: `A_floor h^6 < 10^{-180} 4^L` at `L=400` (exact integers). Therefore
the recorded bound gives only
`n_seed/N* >= n_seed/O(4^L)`, which does not diverge; the claimed
`n_seed/N* >= c h^{1/4} L^2 -> infinity` is not established.

The note is right that an **upper** bound on `N*` is the correct direction
for this conclusion (a lower bound cannot refute `N_A <= C N*`). The
problem is the size of the bound at `B = K//2`. The claimed conclusion
does follow from the **open** uniform bound `X5(5)`,
`N* <= C B^4 t/L`: then `n_seed/N* >= A h^2 L/(C t) -> infinity`. It must
therefore be labelled conditional on `X5(5)`, not proved.

**`n_seed` is sufficient, not necessary.** `n_seed` is the smallest `n` at
which the displayed sufficient conditions for `(I_7)` are proved. Nothing
shows the estimator needs that many reads, so `N_A >= n_seed` is not
proved and "the seed route cannot satisfy `N_A <= C N*` for any `C`" is
stronger than the evidence. The honest statement is: the analysed
sufficient read count is far above `C N*` (were the `N*` comparison valid),
so this analysis does not establish competitiveness.

## 4. Item 3: Theorem 4.1 and Proposition 4.2

**Theorem 4.1: PASS with an off-by-one repair.** The note states: "extent
`E = p_s - p_1 + 1`. If `E <= k0 - 1`, then the joint law ... is the
same." The proof says all used positions lie in `[p_1, p_1+E]` and the
tuple is a function of the `k0`-mer starting at `p_1`; that needs
`E <= k0` (a `k0`-mer has `k0` positions), and the merged Theorem 4.1 is
stated with `span(P) <= k0-1`, which is `p_s-p_1 <= k0-1`, i.e. `E <= k0`.
The note's "in particular ... blind whenever it is at most `L-1` (taking
`k0 = L-1`)" is correct only with `E <= k0`, and the audited verifier's
own Block D tests `d+b <= L-1`, i.e. `E <= k0`. Repair: replace
`E <= k0-1` by `E <= k0` in the statement and proof. The theorem itself
(and the multi-block extension) is correct.

**Proposition 4.2: PASS.** For
`S = v AC v GT v CA`, `T = v GT v AC v CA` at `L=400`, `h=1200`, the
`(L-1)`-profiles are equal and the `L`-spectra differ; the extent-`L`
statistic with blocks `[0,1)` and `[L-1,L)` has different exact joint count
vectors on the pair (exact `Counter` comparison).
So the blindness boundary is exact: extent `<= L-1` is blind, extent `L`
separates this pair. The small pair `AACACC`/`AACCAC` at `L=4, h=6` is also
valid: equal `3`-profiles, different `4`-spectra, and every two-block
statistic of extent `<= 3` is blind.

## 5. Status honesty

* The note is honest that the obstruction is for a stated statistic
  family, not a lower bound for all algorithms (Sec. 0 and Sec. 4.3 of
  the merged note). PASS.
* `(FP)` itself (`M(theta)` computable) is **not** refuted; only the
  contraction route is. The note's "Open" paragraph says this correctly,
  the title "no contraction" is accurate, and "refuted as a contraction"
  is accurate as long as it is not read as a refutation of `(FP)`.
* The `N*` comparison is presented as proved and is not (Sec. 3.2). FAIL
  on that point.
* `N_A <= C N*` is not refuted, because `n_seed` is a sufficient count
  (Sec. 3.2). Overstated.
* No general lower bound or milestone completion is claimed. PASS.

## 6. Finite verifier

`python3 docs/research/verify_506_r2_mass_fp_audit.py` -- 191 exact
checks, standard library and `Fraction` only, no float in any decision,
no randomness:

1. Lemma 2.1 (`M = sum pi R`, `M mu = R theta`, `M` unchanged at fixed
   `pi`), `Phi` idempotent, the fixed-set dimension `|A|-r` (and
   `|A|-r != h-r` for the witness), two distinct fixed points.
2. The witness: primitive, singleton fibre by exhaustive enumeration,
   `R2` membership with the exact `K`, the support/multiplicity/
   component data, `pi*` values, the exact noisy-read enumeration
   `E[T_G]/n = (19/20)^k (M mu)_G`, `M(pi*)` invertible,
   `mu(pi*) = mu*`, and the perturbed fixed point with
   `theta`-distance `<= 1/22` and mass gap `>= 1/100`.
3. The read-count arithmetic: `tau = 127`, `k = 74` (and `73`, `52`),
   `Bcap(h^6) = 10733` (and `10723` not maximal), `Kguard`, `K`,
   `h = K//2`, `k(h) = 98`, `h^2 >= L^2 V^L/9`, `A L^3 >= 480000u`,
   `Lambda > 11`, and `h^{1/2} < (20/19)^{2k(h)} < h`.
4. The `N*` comparison: `4^L > 10^200 h^4 V^L`, `3 h^4 V^L < 4^L`,
   `A_floor h^6 < 10^{-180} 4^L`.
5. Two-block statistics: the small pair with every extent `<= k0`
   two-block statistic blind (including extent exactly `k0`), and the
   explicit pair separated at extent `L` by the (first, last) statistic.

The audited verifier's 68 checks pass, but they do not cover the failing
claims: Block A's comment "Lipschitz constant exactly one" only checks two
distinct fixed points and a positive distance; Block C never checks the
value `10723`; no block checks the `N*` comparison or the fixed-set
dimension `h-r`.

## 7. Consolidated repairs

* **R1.** Prop. 2.2(3): dimension `h-r` -> `|A|-r = sum_G(|G|-1)`; "the `h`
  distinct windows" -> "the distinct windows (`|A| <= h`)".
* **R2.** Cor. 2.3: `r<h` -> `r<|A|`.
* **R3.** Prop. 2.2(4), Sec. 0, ledger: "Lipschitz constant exactly 1" ->
  "at least 1 on any set containing two fixed points; exactly 1 on the
  fixed set".
* **R4.** Sec. 2.3: `pi* = 2/11`/`1/11` -> these are `theta*`; the actual
  `pi*` is `1` at the duplicated window, `1/2` in the two-window
  components, `1` on the singletons.
* **R5.** Cor. 2.3: state the merged region in the mass variable `mu`, and
  derive `2 E_seed <= 1/(2h)` from `E_seed <= Delta/2` at the `n` of
  (3.1), not from `(I_7)` alone.
* **R6.** Sec. 3.3: replace the `Bcap(n_seed) >= h` proof by the `A L^3`
  argument of Sec. 3.1.
* **R7.** Sec. 3.2 and Block C: `Bcap(h^6) = 10723` -> `10733`.
* **R8.** Sec. 3.3: the `N*` comparison is not proved; either delete it or
  make it conditional on the open `X5(5)`. With the recorded dense-split
  bound the ratio does not diverge (Sec. 3.2).
* **R9.** Sec. 3.3 and ledger: "no `C` works on this route" / `N_A <= C N*`
  -> "the analysed sufficient read count is not within `C N*` (conditional
  on `X5(5)`); no lower bound on `N_A` is proved".
* **R10.** Theorem 4.1: `E <= k0-1` -> `E <= k0`.
* **R11.** Label the `L=9` witness as an illustration below the `L>=400`
  interface regime.
* **R12.** Sec. 3.2 and Block C: the slope `3.3101` and exponent `0.3395`
  -> the exact `k(h) = 98` and the exact bracket
  `h^{1/2} < (20/19)^{2k(h)} < h`; present `3.31` only as the small-`x`
  approximation `ln(1-x) ~ -x`, not as the value at `h = K//2`.

## 8. What this audit proves, imports, and leaves open

**Proved here.** R1-R4, R7, R10 and R12 are backed by exact finite
checks; R5, R6, R8 and R9 are the arguments of Secs. 2-3; R11 is a
labelling. The
`L=9, h=11` witness is valid; Lemma 2.1 and the idempotence of `Phi` are
valid; the blindness boundary `E = L-1` versus `E = L` is valid.

**Imported (audited).** The definitions of `R2`, `C_506`, `N*`,
`K`, `V`, `Bcap`, `Kguard`; [r2-mass-506.md](r2-mass-506.md)
Lemma 3.1, Theorem 3.2 (conditional on `(FP)`), Theorem 4.1 and 4.2;
`X5(1)`-`X5(4)`; the dense-split upper bound; `ln 2 >= 2/3`.

**Finite computations.** 191 exact checks in the verifier; 68 in the
audited one.

**Open.** Whether the seed route is within `C N*` (needs `X5(5)` or a
better upper bound); the actual `N_A` of the estimator; whether the
support determines `pi`; `(FP)` itself; `(SUP')` on `R2_open`;
`(PSOUND)`; `X8'`; the bounded-word `O(nL)` time; milestone 2.

## Ledger

* **Question.** Audit, independently and exactly, the R2 fixed-point note
  [r2-mass-fp-506.md](r2-mass-fp-506.md) and its verifier: Lemma 2.1, the
  idempotence and fixed-set claims, the `L=9, h=11` instance, the class of
  procedures ruled out, the `Bcap(n)` read count and its `N*` comparison,
  Theorem 4.1, Proposition 4.2 and status honesty (#506 milestone 2,
  exactly `epsilon = 1/20`).
* **Result.** Lemma 2.1, the idempotence, the witness (membership, fibre,
  fixed points, `1/100` gap) and Proposition 4.2 pass. Repairs: the fixed
  set has dimension `|A|-r` (not `h-r`); `r<h` should be `r<|A|`; only a
  Lipschitz lower bound `1` is proved; the quoted `pi*` values are
  `theta*`; the merged region is in the mass variable; the
  `Bcap(n_seed) >= h` step needs `A L^3 >= 480000u`; `Bcap(h^6) = 10733`
  (not `10723`); the exact exponent at `h = K//2` is in `(1/2,1)` (not
  `0.3395` from the linearised slope); Theorem 4.1 needs `E <= k0` (not
  `k0-1`). The `N*`
  comparison **fails**: at `B = h = K//2` the recorded dense-split bound is
  `4^L`-dominated, and even `n_seed >= A h^6` is below `4^L` by more than
  `10^180`; the claimed divergence needs the open `X5(5)`. The note's
  family-obstruction status is honest; "no `C` works on this route" and
  `N_A <= C N*` are not proved.
* **Epistemic class.** Independent audit with exact finite computations
  plus analytic argument; no Lean, no milestone completion, no general
  lower bound.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `R2`/`C_506`/`N*` definitions as merged; `u >= 3`; `L >= 400` where the
  sup interface is used; `(FP)` only where the audited note uses it.
* **Evidence.** [verify_506_r2_mass_fp_audit.py](verify_506_r2_mass_fp_audit.py)
  (191 exact checks); [verify_506_r2_mass_fp.py](verify_506_r2_mass_fp.py)
  (68 exact checks, run); the merged statements cited in Sec. 1.
* **Failed approaches.** Treating the nstar-scale `B>=2L` row as an
  absolute `O(B^4 t V^L)` at `B = K//2` (the `4^L` term of the dense-split
  certificate dominates there); deriving `Bcap(n_seed) >= h` with the
  constant `30000u` at scale `h^2 L` (the argument gives `L^3` and
  `480000u`); using the linearised slope `3.3101` at `x = 0.241`, where
  `ln(1-x) ~ -x` is not valid (the exact exponent at `h = K//2` is in
  `(1/2,1)`); trusting the audited verifier's passing 68 checks for the
  `Bcap(h^6)` value or the `N*` comparison (it checks neither); reading
  `r<h` as "a component has two windows" (`r<|A|` is the right condition).
* **Recommended next packet.** (i) Decide whether the support determines
  `pi`, or prove a better `N*` upper bound (`X5(5)`) in the `B = K//2`
  regime, to settle the seed-route comparison; (ii) prove or refute a
  lower bound on `N_A` for the fixed-point estimator (as opposed to the
  sufficient count `n_seed`); (iii) the bounded-word `O(nL)` accounting;
  (iv) close `(SUP')` on `R2_open`.
* **Branch and commit.** `research/506-s50-r2fpaudit-20261213`, based on
  `origin/research/506-s50-r2fp-20261213` (`a8cabeb4`); verifier commit
  `dc45a1f5`; this note is committed on the same branch.
