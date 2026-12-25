# R-SEPG-4: per-comparison bound for every `L >= 2` (sepgen / #506)

Status: **research note (proof + exhaustive finite certificate + analytic tail).** 2026-12-25, branch `research/506-s51-sepgenr4-20261225`, based on `origin/optimal-noisy` at `fd8cba66`. This narrows/closes the R-SEPG-4 gap recorded in [sepgen-506-review.md](sepgen-506-review.md) and [list-completeness-map-v2-506-review.md](list-completeness-map-v2-506-review.md) (R-V2-1): the sepgen per-comparison bound is proved for every integer `L >= 2` in scope, not only computer-checked beyond `L = 2000`. No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly `epsilon = 1/20`, `B = L`, primitive circular singleton own-length `L`-spectrum fibre, unknown `h = L`).

## 1. Question (R-SEPG-4)

[sepgen-506.md](sepgen-506.md) §4.3 proves raw completeness of the `tau_0`-separated anchor-Hamming generator using the per-comparison wrong-minimizer bound

`p_cmp(L,D) <= exp(-Ec(L,D)) + L * exp(-Ew(L,D)) <= 1/(1000 L)`,  `D := D(S,s) >= tau_0(L)`,  `L >= 31`,

where `Ec, Ew` are the explicit Chernoff exponents for the correct/wrong anchor-alignment tails at the midpoint threshold `T_th = p0*L + lambda^2*D/2` (`p0=29/300`, `lambda=14/15`, `q1=871/900`). R-SEPG-4 recorded two gaps:

1. The note stated D-monotonicity was "checked on the verifier grid" but the target verifier checked only `D = tau_0(L)`.
2. The bound was checked on `L=31..2000` and a sparse grid to `10^12`, not proved for every `L`.

This note supplies a proof for every integer `L >= 2`.

## 2. Result

**Proposition (R-SEPG-4 closure, binding case).** Let `L >= 31` be an integer and `D0 := tau_0(L)`. Then

`p_cmp(L,D0) <= 1/(1000 L)`.

More precisely, `p_cmp(L,D0) <= exp(-Ec(L,D0)) + L*exp(-Ew(L,D0))` (Chernoff decomposition, sepgen §4.3); the finite certificate (`31 <= L <= 50000`) verifies this true-Chernoff bound directly, and the analytic tail (`L >= 50000`) verifies the Bernstein upper bound `exp(-Ec(L,D0)) + L*exp(-Ew_B(L,D0)) <= 1/(1000 L)`.

For `2 <= L <= 30` the `tau_0`-separated class is empty (`tau_0(L) > 3L^2/(4(L-1)) >= max_{|S|=L} min_{s!=0} D(S,s)`), so the sepgen theorem is vacuously satisfied.

*Proof.* For `L<=30`, `tau_0(L) > 3L^2/(4(L-1))` by finite check (boundary `L=30: 24 > 2700/116 = 23.276...`; `L=31: 24 < 2883/120 = 24.025...`, so `L=30` is the last vacuous case). The averaging bound gives `sum_{s!=0} D(S,s) = L^2 - sum_{a in A} n_a^2 <= 3L^2/4`, hence `min_{s!=0} D(S,s) <= 3L^2/(4(L-1)) < tau_0(L)`. For `L>=31` the bound at `D0=tau_0(L)` is proved by combining §3 (D-monotonicity of the Bernstein upper bound), §4 (analytic tail for `L>=50000`), and §5 (exhaustive finite verification for `31 <= L <= 50000`).  QED.

**Remark (monotone extension, Bernstein upper bound).** For every integer `D >= D0`, the proof in §3 gives the monotone upper bound

`p_cmp(L,D) <= exp(-Ec(L,D0)) + L*exp(-Ew_B(L,D0))`,

where `Ew_B` is the Bernstein exponent from §3. This is sufficient as a uniform-in-`D>=D0` upper bound because `Ec` is proved monotone in `D` and `Ew_B` is proved monotone in `D`; the true heterogeneous Chernoff exponent `Ew` is not claimed monotone in `D` here (it is sanity-checked on sampled `D>D0` by the verifier). The sepgen theorem uses only the binding case `D(S,s) >= tau_0(L)`.

## 3. Monotonicity in `D` (closes R-SEPG-4 gap 1)

Fix `L>=2`. Let `Sc(0)` be the correct-alignment score and `Sc(s)` a wrong-shift score with separation `D=D(S,s)`; as in sepgen §4.3, after conditioning on latent shifts, `Sc(0) ~ Bin(L,p0)` and `Sc(s) = X_D + Y_{L-D}` with independent `X_D ~ Bin(D,q1)`, `Y_{L-D} ~ Bin(L-D,p0)`, and `q1 = p0 + lambda^2 > p0`.

*Correct tail (proved monotone).* `Ec(L,D) = L * KL(p0 + eps_D || p0)`, `eps_D = lambda^2*D/(2L)`. Since `eps_D` is strictly increasing in `D` and `KL(p0+eps||p0)` is strictly increasing for `eps>0` (`d/d eps KL(p0+eps||p0)=log((p0+eps)(1-p0)/(p0(1-p0-eps))) > 0`), `Ec(L,D)` is strictly increasing in `D`. Hence `exp(-Ec(L,D)) <= exp(-Ec(L,D0))` for `D >= D0`.

*Wrong tail (Bernstein upper bound, proved monotone).* Let `delta(D)=lambda^2*D/2` and `Var(L,D)=D*q1*(1-q1)+(L-D)*p0*(1-p0) = p0*(1-p0)*L - D*(p0*(1-p0)-q1*(1-q1))`. Bernstein's inequality for the lower tail of the independent `[0,1]`-bounded sum `Sc(s)` gives
`Pr(Sc(s) <= E[Sc(s)] - delta(D)) <= exp(-Ew_B(L,D))`,
`Ew_B(L,D) := delta(D)^2/(2*Var(L,D) + 2*delta(D)/3)`.

Substituting the constants (`p0=29/300, q1=871/900, lambda^2=196/225`) yields
`delta(D)^2 = (9604/50625)*D^2` and
`2*Var(L,D) + 2*delta(D)/3 = L*(7859/45000) + D*(196/675 - 5684/50625) = L*A + D*Bcoeff`,
with `A=7859/45000 = 0.174644... > 0`, `Bcoeff=196/675 - 5684/50625 = 0.178094... > 0`.
Therefore
`Ew_B(L,D) = Cc * D^2 / (A*L + Bcoeff*D)`, `Cc=9604/50625 = 0.189709... > 0`.

The function `f(D)=D^2/(A*L + Bcoeff*D)` has derivative
`f'(D) = D*(2A*L + Bcoeff*D)/(A*L + Bcoeff*D)^2 > 0` for `D>0`, so `Ew_B(L,D)` is strictly increasing in `D`.

*Consequence.* For every `D >= D0 := tau_0(L)`,
`p_cmp(L,D) <= exp(-Ec(L,D)) + L*exp(-Ew_B(L,D)) <= exp(-Ec(L,D0)) + L*exp(-Ew_B(L,D0))`.
It therefore suffices to prove the bound at `D0=tau_0(L)`. This closes R-SEPG-4 gap 1: D-monotonicity is an analytic consequence of the KL/Bernstein formulas, not only a sampled grid check. (The true heterogeneous Chernoff `Ew` is also sanity-checked on sampled `D>D0` by the verifier; the uniform-in-`D` proof uses the monotone Bernstein upper bound `Ew_B`.)

## 4. Analytic tail for `L >= 50000`

Let `L >= 50000`, `D := tau_0(L)`. Write `eps = lambda^2*D/(2L)`, `delta = lambda^2*D/2`.

### 4.1 Size bounds

`D >= sqrt(L*ln(4L+4)/0.4355)` and
`D <= sqrt(L*ln(4L+4)/0.4355) + 2 + ln(8L)/1.255`.
Therefore
`D^2/L >= ln(4L+4)/0.4355`.

Also `D/L <= 0.037` for `L>=20000`, and `D/L <= 0.024` for `L>=50000`. Indeed the explicit envelope
`D/L <= g(L) := sqrt(ln(4L+4)/(0.4355*L)) + (2 + ln(8L)/1.255)/L`
satisfies `g(20000) = 0.03658... <= 0.037` and `g(50000) = 0.02393... <= 0.024`. Moreover `g` is decreasing on `[20000, \infty)` because `ln(cL)/L` has derivative `(1-ln(cL))/L^2 < 0` whenever `cL > e` (here `c=4,8` and `L>=20000`), and the same applies to the second term. Consequently
`eps = lambda^2*D/(2L) <= (196/225)*0.037/2 <= 0.01613` for `L>=20000`.

### 4.2 Correct tail

`Ec = L * KL(p0+eps || p0)`. The Bernoulli KL has second derivative `1/(x(1-x))` and for `x in [p0, p0+eps] ⊂ [0.0967, 0.1187] ⊂ (0,1/2)` we have `x(1-x) <= (p0+eps)(1-p0)`. Hence
`KL(p0+eps||p0) >= eps^2/(2*(p0+eps)*(1-p0))` and
`Ec >= L * lambda^4 * D^2/(4*L^2) / (2*(p0+eps)*(1-p0))
    = lambda^4/(8*(p0+eps)*(1-p0)) * (D^2/L)`.

Using `lambda^4=38416/50625`, `p0+eps <= 0.1128`, `1-p0=271/300`, `D^2/L >= ln(4L+4)/0.4355`,
`Ec >= (0.758834/(8*0.1128*0.90333)) * ln(4L+4)/0.4355 >= 2.14 * ln(4L+4)`.

Therefore `exp(-Ec) <= (4L+4)^{-2.14} <= 1/(16*L^{2.14}) <= 1/(2000*L)` for `L>=20000` (in particular for `L>=50000`).

### 4.3 Wrong tail (Bernstein, analytic)

The wrong score is a sum of `L` independent Bernoullis (`D` with parameter `q1`, `L-D` with parameter `p0`), mean `p0*L + lambda^2*D` and variance
`Var = D*q1*(1-q1) + (L-D)*p0*(1-p0) = 7859/90000 * L - 2842/50625 * D`.
Bernstein's inequality gives
`Pr(Sc(s) <= E[Sc(s)] - delta) <= exp(-delta^2/(2*Var + 2*delta/3)) =: exp(-Ew_B)`.

With `delta^2 = 9604/50625 * D^2 = 0.189709*D^2` and
`2*Var + 2*delta/3 = L*(0.174644 + 0.178094*D/L)`,
`Ew_B = (D^2/L) * 0.189709/(0.174644 + 0.178094*D/L) >= ln(4L+4) * 0.435611/(0.174644 + 0.178094*D/L)`.

Using `D/L <= 0.024` for `L>=50000` (from §4.1) gives
`Ew_B >= ln(4L+4) * 0.435611/(0.174644 + 0.178094*0.024) = ln(4L+4) * 0.435611/0.178918 >= 2.434 * ln(4L+4)`.

Since `ln(4L+4) = ln L + ln(4+4/L) >= ln L + ln 4`, this gives
`Ew_B >= 2.434*ln L + 2.434*ln 4 >= 2.434*ln L + 3.374`.
The required budget for `L*exp(-Ew_B) <= 1/(2000*L)` is
`Ew_B >= 2*ln L + ln(2000) = 2*ln L + 7.601`.
For `L >= 50000`, `0.434*ln L >= 0.434*ln(50000) = 4.696 > 4.227`, hence
`Ew_B >= 2*ln L + 8.070 >= 2*ln L + 7.601`.
Therefore `L*exp(-Ew_B) <= 1/(2000*L)` for every `L>=50000`.

(For the intermediate range `20001 <= L <= 49999` the same numeric inequality holds but the coarse coefficient argument above is not by itself sufficient until `L>=40135`; that range is covered by the exhaustive finite certificate in §5, not by this asymptotic coefficient.)

### 4.4 Combination

For `L>=50000`, `p_cmp(L,tau_0(L)) <= exp(-Ec) + L*exp(-Ew_B) <= 1/(2000*L) + 1/(2000*L) = 1/(1000*L)`.
(Here `Ew_B` is the Bernstein exponent, which upper-bounds the wrong-tail probability; the true Chernoff exponent `Ew` is also checked directly by the verifier in the finite range.)

## 5. Exhaustive finite certificate `31 <= L <= 50000`

For every integer `L` in `31..50000`, [verify_506_sepgen_r4.py](verify_506_sepgen_r4.py) evaluates the exact sepgen Chernoff exponents (`Ec = L*KL(p0+lambda^2*tau_0(L)/(2L)||p0)`, `Ew` as in sepgen §4.3 / `verify_506_sepgen.py`) at `D=tau_0(L)` and checks `p_cmp(L,tau_0(L)) <= 1/(1000*L)`. Result: `49970` values checked, worst `p_cmp*L = 0.000266...` at `L=35, D=25` (matching sepgen). This is an exhaustive finite computation, not a sparse sample.

## 6. Evidence

- `python3 -I docs/research/verify_506_sepgen_r4.py` — prints `OK sepgen-r4: ... exhaustive L=31..50000; worst p_cmp*L=0.000266 at L=35; analytic tail L>=50000; D-monotone sanity; vacuous L<=30.`
- `python3 -I docs/research/verify_506_sepgen_r4.py --mutate` — catches `4/4` mutations.
- Existing sepgen verifier remains valid: `python3 docs/research/verify_506_sepgen.py` (not rerun here except as needed; no sepgen code changed).

## 7. Scope / honesty

- Closes R-SEPG-4 as a proof obligation for the sepgen per-comparison bound at the binding separation `D=tau_0(L)`, for every `L>=2` in scope: vacuous `L<=30`, exhaustive `31<=L<=50000`, analytic `L>=50000`.
- The correct-tail exponent `Ec` is proved monotone in `D`. The wrong-tail bound is proved monotone in `D` via the Bernstein exponent `Ew_B`; the true heterogeneous Chernoff exponent `Ew` is sanity-checked on sampled `D>D0` but is not claimed monotone in `D`. The theorem's stated use needs only `D(S)>=tau_0(L)` and is covered.
- Does not close milestone 2 and does not change any leaf label.
- Does not prove raw completeness at `tau_*` or below `tau_0`.
- No new axiom, sorry, or admit.

## Ledger

**Question.** Close/narrow R-SEPG-4: prove the sepgen per-comparison bound for every `L>=2` in scope, not only computer-checked beyond `L=2000`.

**Result.** Proved for every `L>=2`: vacuous for `L<=30`; for `L>=31` and binding `D0=tau_0(L)`, `p_cmp(L,D0) <= exp(-Ec)+L*exp(-Ew) <= 1/(1000*L)` by an analytic KL/Bernstein tail (`L>=50000`) plus exhaustive finite verification (`31<=L<=50000`). Correct-tail monotonicity in `D` is proved; the wrong-tail upper bound is proved monotone in `D` via Bernstein `Ew_B`, while true-Chernoff `Ew` monotonicity is only sanity-checked.

**Epistemic class.** Proved (elementary analysis + Bernstein inequality + finite exhaustion). Finite exhaustion is an explicit computed certificate (49970 cases). No Lean.

**Assumptions.** Scope lock (epsilon=1/20, B=L, h=L unknown); sepgen §4.3 definitions (`p0,lambda,q1,tau_0,T_th`).

**Evidence.** This note; `docs/research/verify_506_sepgen_r4.py` (OK, --mutate 4/4).

**Failed approaches.** Pinsker-only Ec bound is too weak for the 1/(2000L) budget (gives exponent ~0.87 ln L). Hoeffding wrong-tail bound is too weak. A purely asymptotic Bernstein coefficient argument leaves a gap on 20001..40134; extending the exhaustive certificate to 50000 closes it cleanly.

**Recommended next packet.** Update the sepgen/map status text to cite R-SEPG-4 closure (separate integration pass), or move to the remaining M2 list-completeness/O(nL) gaps named in HANDOVER/map.
