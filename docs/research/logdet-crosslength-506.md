# Cross-length log-det / geometric obstruction after the equal-length case (#506, exactly `epsilon = 1/20`)

Status: **small exact research note; proved elementary bound plus explicit obstruction witness; not Lean-checked.** Session 51, 2026-12-28, branch `research/506-logdet-crosslength-20261228`, based on `origin/optimal-noisy` at `b0ea3a6f`. It isolates the cross-length (`|g| != |S|`) geometric/lattice obstacle left after the equal-length separation argument. No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Plain-words summary

For two allowed genomes of the same length `h`, the difference of their window laws lives on the `1/h` lattice: every nonzero coordinate is at least `1/h` in size, so the noisy read laws cannot be too close. For two genomes of different lengths `h != h'`, the same argument works only after putting both laws on the common denominator `lcm(h, h')`. That common denominator can be as large as `h h'` (when the lengths share no factor), which squares the lattice mesh and weakens the lower bound from order `1/h^2` to order `1/lcm(h,h')^2`, possibly as small as `1/B^4`. This is the cross-length geometric/log-det obstruction: the equal-length log-volume term `log h` becomes `log lcm(h,h')`, and no stronger bound can be obtained from this lattice argument alone.

## 1. Setting

As in [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) and [near-twin-narrow-506.md](near-twin-narrow-506.md): `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda)Pi`, finite alphabet `Sigma` (`|Sigma|=4` for DNA). For a circular word `w` of length `|w| >= L`, `c_w(x)` is the cyclic `L`-window count, `p_w = c_w/|w|` the window law, `q_w = K^{tensor L} p_w` the read law. For lengths `h, h'` write

```
g0 = gcd(h,h'),  a = h/g0,  b = h'/g0,  lcm(h,h') = a b g0 = h h'/g0,
gcd(a,b)=1,  1 <= a,b <= B,  L <= lcm(h,h') <= B^2.
```

For a signed measure `D` on `Sigma^L`, `D_J` is its marginal on coordinate set `J`, and `m(D) = min{|J| : J != empty, D_J != 0}` when `D != 0`.

## 2. Equal-length baseline (the case after which the obstruction remains)

**Proposition E (equal-length lattice bound).** [proved; nstar6 Lemmas 1--3 and Theorem] Let `S,T` be circular words of the same length `h`, `L <= h`, with different `L`-window laws, and let `m = m(p_S-p_T)`. Then every nonzero entry of `(p_S-p_T)_J` is an integer multiple of `1/h`, `||(p_S-p_T)_J||_1 >= 2^m/h`, and

```
KL(q_S || q_T) >= (1/2) (4 lambda^2)^m / h^2 >= 8 lambda^4 / h^2   (m >= 2).
```

The denominator is the single genome length `h`. The geometric content is a lattice-volume lower bound: the difference has `2^m` nonzero coordinates on the `1/h` lattice.

## 3. Cross-length lattice obstruction

**Lemma Q (cross-length quantization).** [proved] Let `S,g` be circular words of lengths `h=|S|`, `h'=|g|`, `h != h'`, `h,h' >= L`, with `D := p_S-p_g != 0`. For every `J` and every window `v`,

```
D_J(v) = (b * c_{S,J}(v) - a * c_{g,J}(v)) / lcm(h,h')  in  (1/lcm(h,h')) * Z.
```

Consequently every nonzero entry of `D_J` has absolute value at least `1/lcm(h,h')`, and if `m = m(D)` then `|supp(D_J)| >= 2^m` (Lemma 1 of nstar6, alphabet-general, same-length-free) and

```
||D_J||_1 >= 2^m / lcm(h,h')   for |J|=m, D_J != 0.
```

*Proof.* `p_S = c_S/h = b c_S/lcm` and `p_g = c_g/h' = a c_g/lcm`, and the same identity holds after marginalization because marginal counts are integer sums of window counts. The support bound is exactly Lemma 1 of [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md), which uses only that `D_J` is a nonzero signed measure whose lower marginals vanish. ∎

**Proposition X (cross-length geometric/log-det lower bound).** [proved] Under the hypotheses of Lemma Q, with `m=m(D)`,

```
KL(q_S || q_g) >= (1/2) (4 lambda^2)^m / lcm(h,h')^2.
```

Equivalently, in the log-separation (Bhattacharyya / information-volume) scale,

```
D_B(q_S,q_g) >= lambda^{2m} / (2 lcm(h,h')^2),    TV(q_S,q_g) >= lambda^m / lcm(h,h'),
```

and for every `m>=1` this is the equal-length form with `h` replaced by `lcm(h,h')`.

*Proof.* Data processing to the `J`-marginal (`|J|=m`, `D_J!=0`), Lemma 2 of nstar6 (marginal collapse, which uses only zero lower marginals and zero total mass): `(q_S)_J-(q_g)_J = K^{tensor m}D_J = lambda^m D_J`. Pinsker gives `KL >= (1/2)||lambda^m D_J||_1^2`, and Lemma Q gives the `l1` bound. The `D_B`/`TV` form is the same calculation with `TV >= (1/2)||.||_1` and `D_B >= TV^2/2` (Le Cam), as in Lemma S of [near-twin-narrow-506.md](near-twin-narrow-506.md). ∎

**Remark (naming).** The obstruction is "geometric/log-det" in the following lattice sense: the log-volume of the admissible difference lattice is `-log lcm(h,h')` per nonzero marginal coordinate (instead of `-log h` in the equal-length case), so the squared separation carries the denominator `exp(2 log lcm(h,h')) = lcm(h,h')^2`. No determinant of a channel matrix is claimed here; the note only uses this lattice-volume interpretation of the denominator.

## 4. The obstruction is real (explicit coprime-length witness)

**Proposition O (coprime-length denominator blow-up).** [proved] For every pair with `gcd(h,h')=1`, `lcm(h,h') = h h'`, so Proposition X gives

```
KL(q_S || q_g) >= (1/2) (4 lambda^2)^m / (h h')^2 >= (1/2) (4 lambda^2)^m / B^4.
```

This is weaker than the equal-length bound at length `h` by the factor `(h'/gcd(h,h'))^2` (and by `(lcm(h,h')/h0)^2` for a reference length `h0` in general): cross-length comparison inflates the denominator from `h` to `lcm(h,h') = h h'/gcd(h,h')`.

*Explicit witness family.* Let `L>=2`, `h>=L`, `h'=h+1`, `S_h := A^{h-1}C`, `g_{h+1}:=A^h C`. Then `gcd(h,h+1)=1`, `lcm=h(h+1)`, `D = p_S-p_g` is nonzero at the `L`-windows containing `C` and at `A^L`, and

```
D(A^L) = -L/(h (h+1)),   D(x) = 1/(h (h+1)) for each of the L windows x containing the single C,
```

so the minimum nonzero mass is exactly `1/lcm(h,h')` (attained). Proposition X applies with `m>=1` (in fact `m=1` because the one-letter marginals differ: `p_S(C)-p_g(C)=1/h-1/h' = 1/lcm`). Therefore

```
KL(q_{S_h} || q_{g_{h+1}}) >= 2 lambda^2 / (h (h+1))^2,
TV(q_{S_h} || q_{g_{h+1}}) >= lambda / (h (h+1)),
D_B(q_{S_h} || q_{g_{h+1}}) >= lambda^2 / (2 h^2 (h+1)^2).
```

The denominator is exactly the squared coprime lcm: no equal-length-style `1/h^2` bound is available from the lattice argument after the lengths are made different.

*Proof.* The window counts are `c_{S_h}(A^L)=h-L`, `c_{S_h}(A^{L-1-j} C A^j)=1` for the `L` positions containing the single `C` (`j=0,...,L-1`), and zero otherwise; similarly for `g_{h+1}`. Thus `D(A^L)=(h-L)/h-(h+1-L)/(h+1)=-L/lcm` and `D(A^{L-1-j}C A^j)=1/h-1/(h+1)=1/lcm`. The `m=1` marginal is `(1/h-1/h', -(1/h-1/h'))` on `(C,A)`. ∎

## 5. What this leaves open (obstacle only)

[proved obstruction] After the equal-length case, the cross-length lattice argument cannot by itself yield a bound better than order `1/lcm(h,h')^2`: the difference `D` may lie on the coarser `1/lcm` lattice and may have minimum nonzero mass exactly `1/lcm` (Proposition O).

[open] This does **not** prove that cross-length pairs are information-theoretically inseparable at that scale, and it does **not** close milestone 2. Stronger cross-length lower bounds may come from structure not used here (e.g. the proportional/lcm refinement of [nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md), which gives the same `1/lcm^2` denominator but with an explicit `g^2/(h^2 h'^2)=1/lcm^2` factor and a `k^*`-dependent constant; or from pair-specific arguments such as [near-twin-narrow-506.md](near-twin-narrow-506.md) / [near-twin-residual-506.md](near-twin-residual-506.md)). The obstacle is only that the equal-length denominator `h` is unavailable once `|g|!=|S|`.

## 6. Verifier

[verify_506_logdet_crosslength.py](verify_506_logdet_crosslength.py) (standard library, `python3 -I`) checks:

* Lemma Q quantization identity on all primitive circular-word pairs over alphabets of size 2 and 3 up to lengths 7/6 (exact integer arithmetic on counts).
* The `l1` lower bound `||D_J||_1 >= 2^m/lcm` and the exact `m` on the same exhaustive set.
* Proposition X / Lemma S consequences (`TV >= lambda/lcm`, `D_B >= lambda^2/(2 lcm^2)`, and the KL form via Pinsker on the noisy marginal) on the same set.
* The coprime witness family `A^{h-1}C` vs `A^h C` for `2 <= L <= 8`, `L <= h <= 20`, including exact minimum mass `1/lcm` and `m=1`.
* A mutation check: replacing `lcm` by `h` in the cross-length bound fails on a coprime pair.

## Ledger

**Question:** after the equal-length case, what is the exact cross-length (`|g|!=|S|`) geometric/log-det obstacle?

**Result:** the equal-length lattice denominator `h` becomes `lcm(h,h')=h h'/gcd(h,h')` (Lemma Q). This gives the exact cross-length bound `KL(q_S||q_g) >= (1/2)(4 lambda^2)^{m(D)}/lcm(h,h')^2` and the `TV/D_B` forms (Proposition X), but for coprime lengths `lcm=h h'` the denominator is squared relative to either length (Proposition O, witnessed exactly by `A^{h-1}C` vs `A^h C`). The obstacle is the common-denominator inflation `h -> lcm(h,h')`; no closure claim.

**Epistemic class:** proved elementary bounds and an explicit witness family; finite exhaustive verifier.

**Assumptions:** exact `epsilon=1/20`, `lambda=14/15`; circular words of lengths `>=L`; different window laws / nonzero `D`; the support lemma of nstar6 (alphabet-general) is cited for the `2^m` factor.

**Evidence:** proofs above; `docs/research/verify_506_logdet_crosslength.py`.

**Failed approaches:** using the equal-length denominator `h` directly on cross-length pairs (false: coprime witness gives minimum mass `1/(h h')`, much smaller than `1/h`).

**Recommended next packet:** combine this denominator obstruction with a cross-length structural invariant (e.g. a nonzero marginal whose mass is forced above `c/lcm` by more than the support count, or a pair-specific spread argument as in near-twin-residual) to rule out the coprime-near-twin regime; keep the scope to `epsilon=1/20`.
