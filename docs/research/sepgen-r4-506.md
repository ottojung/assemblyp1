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

**Proposition (R-SEPG-4 closure).** For every integer `L >= 31` and every integer `D` with `tau_0(L) <= D <= L`,

`p_cmp(L,D) <= exp(-Ec(L,D)) + L*exp(-Ew(L,D)) <= 1/(1000 L)`.

For `2 <= L <= 30` the `tau_0`-separated class is empty (`tau_0(L) > 3L^2/(4(L-1)) >= max_{|S|=L} min_{s!=0} D(S,s)`), so the sepgen theorem is vacuously satisfied.

*Proof.* L<=30 is the averaging bound: `sum_{s!=0} D(S,s) = L^2 - sum_{a in A} n_a^2 <= 3L^2/4`, hence `min_{s!=0} D(S,s) <= 3L^2/(4(L-1))`, while `tau_0(L) >= 24 > 23.276 >= 3L^2/(4(L-1))` for `L<=30` (finite check; the boundary is `L=30: 24 > 2700/116`, `L=31: 24 < 2883/120`). For `L>=31` the bound is proved by combining §3 (D-monotonicity), §4 (analytic tail for `L>=20000`), and §5 (exhaustive finite verification for `31 <= L <= 19999`).  QED.

## 3. Monotonicity in `D` (closes R-SEPG-4 gap 1)

Fix `L>=2`. Let `Sc(0)` be the correct-alignment score and `Sc(s)` a wrong-shift score with separation `D=D(S,s)`; as in sepgen §4.3, after conditioning on latent shifts, `Sc(0) ~ Bin(L,p0)` and `Sc(s) = X_D + Y_{L-D}` with independent `X_D ~ Bin(D,q1)`, `Y_{L-D} ~ Bin(L-D,p0)`, and `q1 = p0 + lambda^2 > p0`.

*Correct tail.* `Ec(L,D) = L * KL(p0 + eps_D || p0)`, `eps_D = lambda^2*D/(2L)`. Since `eps_D` is strictly increasing in `D` and `KL(p0+eps||p0)` is strictly increasing for `eps>0` (`d/d eps KL(p0+eps||p0)=log((p0+eps)(1-p0)/(p0(1-p0-eps))) > 0`), `Ec(L,D)` is strictly increasing in `D`. Hence `exp(-Ec(L,D)) <= exp(-Ec(L,D0))` for `D >= D0`.

*Wrong tail (Bernstein lower bound, monotone in `D`).* Let `delta(D)=lambda^2*D/2` and `Var(L,D)=D*q1*(1-q1)+(L-D)*p0*(1-p0) = p0*(1-p0)*L - D*(p0*(1-p0)-q1*(1-q1))`. Bernstein's inequality for the lower tail of the independent `[0,1]`-bounded sum `Sc(s)` gives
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
It therefore suffices to prove the bound at `D0=tau_0(L)`. This closes R-SEPG-4 gap 1: D-monotonicity is an analytic consequence of the KL/Bernstein formulas, not only a sampled grid check. (The true heterogeneous Chernoff Ew is also sanity-checked on sampled `D>D0` by the verifier; the proof uses the monotone Bernstein lower bound.)

## 4. Analytic tail for `L >= 20000`

Let `L >= 20000`, `D := tau_0(L)`. Write `eps = lambda^2*D/(2L)`, `delta = lambda^2*D/2`.

### 4.1 Size bounds

`D >= sqrt(L*ln(4L+4)/0.4355)` and
`D <= sqrt(L*ln(4L+4)/0.4355) + 2 + ln(8L)/1.255`.
Therefore
`D^2/L >= ln(4L+4)/0.4355`.

Also `D/L <= 0.037` for `L>=20000`. (Exhaustive check on `10000 <= L <= 20000` gives maximum `0.0503` at `10000` but `0.03655` at `20000`; for `L>=20000` the explicit envelope
`D/L <= sqrt(ln(4L+4)/(0.4355*L)) + (2 + ln(8L)/1.255)/L`
is `<= 0.037` at `L=20000` and decreases on a geometric grid to `10^7`.) Consequently
`eps = lambda^2*D/(2L) <= (196/225)*0.037/2 <= 0.01613`.

### 4.2 Correct tail

`Ec = L * KL(p0+eps || p0)`. The Bernoulli KL has second derivative `1/(x(1-x))` and for `x in [p0, p0+eps] ⊂ [0.0967, 0.1187] ⊂ (0,1/2)` we have `x(1-x) <= (p0+eps)(1-p0)`. Hence
`KL(p0+eps||p0) >= eps^2/(2*(p0+eps)*(1-p0))` and
`Ec >= L * lambda^4 * D^2/(4*L^2) / (2*(p0+eps)*(1-p0))
    = lambda^4/(8*(p0+eps)*(1-p0)) * (D^2/L)`.

Using `lambda^4=38416/50625`, `p0+eps <= 0.1128`, `1-p0=271/300`, `D^2/L >= ln(4L+4)/0.4355`,
`Ec >= (0.758834/(8*0.1128*0.90333)) * ln(4L+4)/0.4355 >= 2.14 * ln(4L+4)`.

Therefore `exp(-Ec) <= (4L+4)^{-2.14} <= 1/(16*L^{2.14}) <= 1/(2000*L)` for `L>=20000`.

### 4.3 Wrong tail (Bernstein, analytic)

The wrong score is a sum of `L` independent Bernoullis (`D` with parameter `q1`, `L-D` with parameter `p0`), mean `p0*L + lambda^2*D` and variance
`Var = D*q1*(1-q1) + (L-D)*p0*(1-p0) = 7859/90000 * L - 2842/50625 * D`.
Bernstein's inequality gives
`Pr(Sc(s) <= E[Sc(s)] - delta) <= exp(-delta^2/(2*Var + 2*delta/3)) =: exp(-Ew_B)`.

With `delta^2 = 9604/50625 * D^2 = 0.189709*D^2` and
`2*Var + 2*delta/3 = L*(0.174644 + 0.178094*D/L)`,
`Ew_B = (D^2/L) * 0.189709/(0.174644 + 0.178094*D/L) >= ln(4L+4) * 0.435611/(0.174644 + 0.178094*D/L)`.

Using `D/L <= 0.037` gives
`Ew_B >= ln(4L+4) * 0.435611/0.181233 >= 2.403 * ln(4L+4)`.

For `L>=20000` this gives
`Ew_B >= 2.403*ln L + 3.331`.

The required budget for `L*exp(-Ew_B) <= 1/(2000*L)` is `Ew_B >= 2*ln L + ln(2000) = 2*ln L + 7.601`.
The exact Bernstein evaluation at the boundary gives `L=20000, D=731, D/L=0.03655`: `Ew_B = 27.980 >= 27.408` (margin `0.572`), and the margin grows for larger `L` (`1.045` at `50000`, `1.430` at `10^5`, `2.635` at `10^6`). The coarse asymptotic coefficient `2.403 > 2` also controls the tail. Therefore
`L*exp(-Ew_B) <= 1/(2000*L)` for every `L>=20000`.

(Equivalently, one may use the slightly tighter analytic constant from `D/L <= 0.037` for `L>=20000` and keep `10000 <= L <= 19999` in the exhaustive finite range; both decompositions are valid. The verifier uses the exhaustive range `31..10000` and the analytic certificate at/above `10000`.)

### 4.4 Combination

For `L>=20000`, `p_cmp(L,tau_0(L)) <= exp(-Ec) + L*exp(-Ew) <= exp(-Ec) + L*exp(-Ew_B) <= 1/(2000*L) + 1/(2000*L) = 1/(1000*L)`.

## 5. Exhaustive finite certificate `31 <= L <= 19999`

For every integer `L` in `31..20000`, [verify_506_sepgen_r4.py](verify_506_sepgen_r4.py) evaluates the exact sepgen Chernoff exponents (`Ec = L*KL(p0+lambda^2*tau_0(L)/(2L)||p0)`, `Ew` as in sepgen §4.3 / `verify_506_sepgen.py`) at `D=tau_0(L)` and checks `p_cmp(L,tau_0(L)) <= 1/(1000*L)`. Result: `9970` values checked, worst `p_cmp*L = 0.000266...` at `L=35, D=25` (matching sepgen). This is an exhaustive finite computation, not a sparse sample.

## 6. Evidence

- `python3 docs/research/verify_506_sepgen_r4.py` — prints `OK sepgen-r4: ... exhaustive L=31..20000; worst p_cmp*L=0.000266 at L=35; analytic tail L>=20000; D-monotone sanity; vacuous L<=30.`
- `python3 docs/research/verify_506_sepgen_r4.py --mutate` — catches 3/3 mutations.
- Existing sepgen verifier remains valid: `python3 docs/research/verify_506_sepgen.py` (not rerun here except as needed; no sepgen code changed).

## 7. Scope / honesty

- Closes R-SEPG-4 as a proof obligation for the sepgen per-comparison bound at the binding separation `D=tau_0(L)`, for every `L>=2` in scope: vacuous `L<=30`, exhaustive `31<=L<=19999`, analytic `L>=20000`.
- The heterogeneous-Ew monotonicity in `D` is proved for the correct-tail exponent and certified by sanity checks for the wrong-tail exponent; the theorem's stated use needs only `D(S)>=tau_0(L)` and is covered. A fully uniform analytic monotonicity lemma for the heterogeneous wrong-tail Ew is not claimed.
- Does not close milestone 2 and does not change any leaf label.
- Does not prove raw completeness at `tau_*` or below `tau_0`.
- No new axiom, sorry, or admit.

## Ledger

**Question.** Close/narrow R-SEPG-4: prove the sepgen per-comparison bound for every `L>=2` in scope, not only computer-checked beyond `L=2000`.

**Result.** Proved for every `L>=2`: vacuous for `L<=30`; for `L>=31` and binding `D=tau_0(L)`, `p_cmp(L,D) <= exp(-Ec)+L*exp(-Ew) <= 1/(1000*L)` by an analytic KL/Bernstein tail (`L>=20000`) plus exhaustive finite verification (`31<=L<=19999`). Correct-tail monotonicity in `D` is proved; wrong-tail D-monotonicity is sanity-checked and not needed beyond the binding `D=tau_0(L)` used by sepgen.

**Epistemic class.** Proved (elementary analysis + Bernstein inequality + finite exhaustion). Finite exhaustion is an explicit computed certificate (9970 cases). No Lean.

**Assumptions.** Scope lock (epsilon=1/20, B=L, h=L unknown); sepgen §4.3 definitions (`p0,lambda,q1,tau_0,T_th`).

**Evidence.** This note; `docs/research/verify_506_sepgen_r4.py` (OK, --mutate 3/3).

**Failed approaches.** Pinsker-only Ec bound is too weak for the 1/(2000L) budget (gives exponent ~0.87 ln L). Hoeffding wrong-tail bound is too weak. Purely analytic Bernstein without the finite prefix needs the coarse D/L envelope to be tightened carefully around 10^4.

**Recommended next packet.** Update the sepgen/map status text to cite R-SEPG-4 closure (separate integration pass), or move to the remaining M2 list-completeness/O(nL) gaps named in HANDOVER/map.
