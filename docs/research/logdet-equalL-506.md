# Equal-length (B = L) log-likelihood / geometric separation bound (#506, exactly `epsilon = 1/20`)

Status: **small research note, proved here by specialization of audited lemmas; not Lean-checked.** 2026-12-28, branch `research/506-logdet-equalL-20261228`, based on `origin/optimal-noisy` at `73bfc21a`. It records the equal-length full-read case (`B = L`, so `|S| = |g| = L`) of the same-length separation bounds already used in [near-twin-narrow-506.md](near-twin-narrow-506.md) and [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md). No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

**Plain-words summary.** When two allowed genomes have the same length as the read (`B = L`, so every read is one noisy rotated copy of the whole genome), the two read distributions cannot be almost identical. The reason is geometric/lattice: their window-count vectors differ by at least one whole count out of `L`, and the 5% noise channel turns that integer gap into an explicit log-likelihood/Bhattacharyya gap of order `1/L^2`. This is enough to rule out same-length near-twins at `B = L`; it is not by itself a decision algorithm or a milestone-2 closure.

## 1. Setting

Fix the scope lock: exactly `epsilon = 1/20` symmetric substitution on `Sigma = {A,C,G,T}`, `lambda = 1 - 4 epsilon/3 = 14/15`. Let `L >= 2` be the read length and let `B = L`.

Let `S, g in C_506(L)` be primitive circular singleton-fibre truths of the same length

```
|S| = |g| = L = B,
```

with `g` not a rotation of `S`. For a circular word `w` of length `L`, `c_w(x)` is the number of cyclic starts whose length-`L` window is `x` (equivalently the number of rotations equal to `x`), `p_w = c_w/L` is its window law, and

```
q_w = K^{tensor L} p_w
```

is its read law. Here `D_Bh(p,q) = -ln BC(p,q)`, `BC(p,q) = sum_y sqrt(p(y)q(y))`, `TV` is total variation, and `KL` is Kullback--Leibler divergence.

## 2. Geometric / lattice input

**Lemma G (equal-length geometric separation).** [proved; specialization of Lemma D of [near-twin-narrow-506.md](near-twin-narrow-506.md), audited PASS] For `S,g` as above,

1. `p_S != p_g`.
2. `D := p_S - p_g` is nonzero, has total mass `0`, and every entry lies in `(1/L) Z`:
   `D(x) = (c_S(x) - c_g(x))/L`.
3. (Sharper B=L geometry.) Since `S` is primitive of length `L`, its `L` rotations are pairwise distinct, so `c_S` is the indicator of the rotation class of `S` and `p_S` is uniform on that class. Because `g` is not a rotation of `S`, the two rotation classes are disjoint; hence
   `D(x) in {-1/L, 0, 1/L}`, with support exactly `2L` (`+1/L` on rotations of `S`, `-1/L` on rotations of `g`), and `||D||_1 = 2`.
4. Let `m >= 1` be the first (global) nonzero marginal order of `D`: some marginal `D_J` with `|J|=m` is nonzero and all marginals of order `< m` vanish. For any such witness `D_J`, every nonzero entry is an integer multiple of `1/L` and hence has absolute value at least `1/L`; Lemma 1 of [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) (audited, applicable because lower-order marginals vanish) gives `|supp(D_J)| >= 2^m`, and Lemma 3 of nstar6 (audited, specialized to `h=L`) gives `||D_J||_1 >= 2^m/L`.

*Proof.* (1) is Lemma D of near-twin-narrow: same-length members with equal window laws would lie in the same singleton fibre and hence be rotations. (2) is the definition of `p_w=c_w/L`. (3) primitivity gives distinct rotations: `rot_i(S)=rot_j(S)` would imply a proper period. Disjointness is equivalent to "not a rotation of". (4) Fix a witness marginal `D_J` at the global first nonzero order `m=|J|` (so lower-order marginals vanish, as required by Lemma 1). Its entries are integer multiples of `1/L`; Lemma 1 of nstar6 gives `|supp(D_J)| >= 2^m`, and Lemma 3 of nstar6 (audited, specialized to `h=L`) gives `||D_J||_1 >= 2^m/h = 2^m/L`.  QED.

This is the geometric input: two disjoint rotation orbits of size `L`, giving a nonzero integer difference vector on a lattice of mesh `1/L`.

## 3. Log-likelihood / Bhattacharyya separation bound

**Proposition B (explicit equal-length bound).** [proved; direct specialization of Lemma S of [near-twin-narrow-506.md](near-twin-narrow-506.md) and the Theorem of [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md), both audited] For `S,g` as above,

```
TV(q_S, q_g) >= lambda / L,
D_Bh(q_S, q_g) >= lambda^2 / (2 L^2) = 98/225 / L^2.
```

Moreover, letting `m >= 1` be the first nonzero marginal order of `D`,

```
KL(q_S || q_g) >= (1/2) (4 lambda^2)^m / L^2 >= 2 lambda^2 / L^2 = 392/225 / L^2.
```

If in addition the one-letter compositions agree (`m >= 2`, equivalently `k* >= 2`), then

```
KL(q_S || q_g) >= 8 lambda^4 / L^2 = 307328/50625 / L^2.
```

*Proof.* Since `|S|=|g|=L`, `lcm(|S|,|g|)=L`. Lemma S of near-twin-narrow (proved there from the marginal-collapse identity and Le Cam's inequality) gives `TV >= lambda/lcm = lambda/L` and `D_Bh >= TV^2/2 >= lambda^2/(2L^2)`. The KL lower bounds are the Theorem/Corollary of nstar6 specialized to `h=L`.  QED.

**Numerical constants (exact rational).** `lambda=14/15`, `lambda^2/2 = 98/225 = 0.43555...`, `2*lambda^2 = 392/225 = 1.74222...`, `8*lambda^4 = 307328/50625 = 6.07067...`.

## 4. Consequence and obstruction

**Corollary N (no equal-length near-twins at B=L).** [proved; same argument as Corollary 1 of [near-twin-narrow-506.md](near-twin-narrow-506.md)] For `B=L` and any two distinct non-rotation members `S,g in C_506(L)` of length `L`,

```
D_Bh(q_S, q_g) >= 98/225 / L^2  >>  kappa L / B^3 = kappa / L^2,
```

since `kappa = 18.08/(C c_B) < 1.1*10^-8` at the scope-locked constant. Therefore no same-length B=L pair is a near-twin.

**What this does not give (precise obstruction / missing input).** This is a pairwise information-separation bound only.

- It does **not** give a contest decision rule, a sample-complexity upper bound for the M2 selector, or a worst-case `O(nL)` runtime argument by itself (those are separate M2 obligations).
- It does **not** use or provide finer Hamming/rotation geometry beyond the nonzero lattice difference; a Hamming-sensitive bound could be stronger for far-apart pairs, but the worst pairwise case is already captured by the `1/L^2` scale.
- It does **not** extend to cross-length pairs (`|S| != |g|`); the cross-length case is the actual near-twin obstruction (see near-twin-narrow/residual notes) and needs different input.
- No closure claim: this note records the equal-length geometric-to-log-likelihood separation only.

## 5. Evidence

The included stdlib verifier [verify_506_logdet_equalL.py](verify_506_logdet_equalL.py) checks, for small exact instances over the DNA alphabet:

- Lemma G quantization/support on exact equal-length primitive non-rotation pairs;
- the explicit TV / D_Bh / KL inequalities of Proposition B (KL by exact rational read laws where feasible and by high-precision float where stated);
- the `B=L` non-near-twin inequality against the scope-locked `kappa` threshold;
- a mutation check that breaks the constant/quantization and fails.

## Ledger

- **Question.** Give an explicit log-det/geometric separation bound for the equal-length (`B=L`, `|g|=|S|`) primitive non-rotation pair case under `epsilon=1/20`, or state the precise obstruction/missing geometric input.
- **Result.** Proved explicit bound: for distinct non-rotation `S,g in C_506(L)`, `|S|=|g|=L=B`, the geometric lattice gap `D=p_S-p_g in (1/L)Z \ {0}` implies `TV(q_S,q_g) >= lambda/L` and `D_Bh(q_S,q_g) >= lambda^2/(2L^2)=98/225/L^2`; also `KL >= (1/2)(4*lambda^2)^m/L^2` (`>=8*lambda^4/L^2` when compositions agree). This rules out equal-length near-twins at `B=L`.
- **Epistemic class.** Proved by specialization of audited Lemmas D/S (near-twin-narrow) and Lemmas 1-3/Theorem (nstar6); finite exact checks in verifier. No Lean.
- **Assumptions.** Scope lock (`epsilon=1/20`, `lambda=14/15`); `B=L`; `S,g` primitive singleton-fibre members of `C_506(L)`; not rotations.
- **Evidence.** Proof above; `python3 docs/research/verify_506_logdet_equalL.py`.
- **Failed approaches / not attempted.** No new Hamming-sensitive bound (not needed for this pairwise separation); no cross-length extension; no contest/runtime construction.
- **Recommended next packet.** If needed, connect this equal-length bound to the actual R0 contest/sample argument as a cited lemma (no new math), or move to the cross-length near-twin geometric input (the real obstruction).
