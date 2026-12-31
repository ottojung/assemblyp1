# BAL pair-meter combined AA+CC certified subclass on the BAL-AC family (#506 M2, epsilon=1/20)

**Status.** Small exact note + verifier. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular
singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`,
branching permitted, n iid uniform-start oriented reads of common length L, the
estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output. Only the BAL (pair meter) residual inside
XREP-RM / BL-balanced is in scope.

## 0. Question

[bal-pairmeter-aa-exact-boundary-506.md](bal-pairmeter-aa-exact-boundary-506.md)
defines the AC-balanced binary J=1 class, the exact AA+CC combined Bernstein
certificate, and shows its certified abundant-AA subclass is empty for
`h < H_spat` (about `8.53e6`) because of the spatial term. This note introduces
the BAL-AC family `S_{w,t}` (a concrete primitive member of that class) and
applies the combined AA+CC certificate to it, giving an explicit certified
subclass (with a concrete witness) and the complementary sharp obstruction. No
M2 closure claim.

(Note: the BAL-AC family and its realization identities are stated here so the
note is self-contained; they are adapted from the AC-balanced binary J=1 class
of the aa-exact-boundary note.)

## 1. Sources

- [bal-pairmeter-aa-exact-boundary-506.md](bal-pairmeter-aa-exact-boundary-506.md)
  (combined formula, `V2({AA,CC})`, thresholds, spatial obstruction).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md)
  (Lemma CPU/CMB, Proposition BLB).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness).
- [bl-balanced-residual-map-506.md](bl-balanced-residual-map-506.md).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Fix `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `lnB := ln(8192)`,
`p = 2`, `L >= 2`, `m = p*floor((L-1)/p)`.

**BAL-AC family.** [definition, introduced here; adapted from the AC-balanced binary J=1 class] For integers
`w >= 2` and `1 <= t <= w-1`, let

`S_{w,t} := A^{t+1} C^{t+1} (AC)^{w-t-1}` (circular word), of even length
`h = 2w`.

**Lemma BAL-AC (realization and pair counts).** [proved finite/structural]
For every `w >= 2`, `1 <= t <= w-1`:

1. `S_{w,t}` is a primitive circular word over `{A,C}` of length `h = 2w`.
2. `N_A = N_C = w`, hence `delta_A = delta_C = 0` (single-letter balanced).
3. The cyclic pair counts are `f_AA = f_CC = t`, `f_AC = f_CA = w - t`; in
   particular the route-A pair `AA` is absent from the run word `P=AC`
   (`n_AA = 0`) and has signal `f_AA = t >= 1`, while `delta_AA = 2t`.
   Consequently the combined absent-pair set is `Q = {AA,CC}` with
   `f_Q = f_AA + f_CC = 2t` and `delta` contribution `2t` per pair.

*Proof.* Count letters and boundaries directly. QED.

The combined certificate below uses `V2({AA,CC}) = 1.1130441254945858...`
(finite channel evaluation; see [bal-pairmeter-aa-exact-boundary-506.md](bal-pairmeter-aa-exact-boundary-506.md)
block A).

## 3. Combined AA+CC certificate on BAL-AC

For `Q = {AA,CC}`, the route-A (Lemma PM/CMB) Bernstein sufficient count for

`|Z_Q - f_Q/h| <= f_Q/(3h^2)` at failure probability `<= 2^{-12}` is

`Bpair(Q) = ceil((54*V2(Q)*h^4/(m*f_Q^2) + 18*h^3/m + 2*(|Q|*R^2+1)*h^2/f_Q) * ln(8192))`,

with `|Q| = 2`, `R^2 = (59/56)^2`, `V2(Q) = 1.1130441254945858...`, and
`f_Q = 2t`. Whenever `Bpair(Q) <= c_B*h^4/L`, the combined AA+CC route-A meter
certifies `h` at the stated failure probability in `O(L)` per read and `O(nL)`
total.

## 4. Certified subclass and sharp obstruction

**Proposition BAL-COMBINED-CERT.** [proved algebra + finite arithmetic]

Let `S_{w,t}` be as above, `h = 2w`, `L >= 2`, `m = p*floor((L-1)/p)`.

(A) *Sharp obstruction (necessary).* The combined AA+CC Lemma-CMB Bernstein
certificate can meet budget `c_B*h^4/L` only if:

1. *(Channel variance.)* `f_Q = 2t >= T_nec := sqrt(54*V2(Q)*ln(8192)/c_B)
   = 5332.33...`, i.e. `t >= 2667` (integer). This is the leading-term
   condition after dropping the two nonnegative Bernstein terms and using
   `m <= L`.
2. *(Spatial variance, Lemma-PM bound.)* `h >= H_spat := 18*ln(8192)*L/(m*c_B)`.
   For `L = 1000, m = 998` this is `H_spat = 8,532,378` (approx.). For
   `h < H_spat` the spatial term alone exceeds budget, so `T_suff` is undefined
   and the certified subclass is empty regardless of `t`.
3. *(Combinatorial, small h.)* Because `f_Q = 2t <= h - 2`, condition (1) is
   impossible whenever `h <= 5332`. In particular every AC-balanced binary
   J=1 genome with `h <= 5332` (including the BAL witness regime
   `h = 5000, L = 1000, t = 13, f_Q = 26`) is certificate-obstructed.

(B) *Certified subclass (sufficient, full Bernstein).* Assume
`h >= H_spat` with margin. Define `T_comb(h,L)` as the least integer `t`
(`1 <= t <= w-1`, `w = h/2`) such that `Bpair(Q) <= c_B*h^4/L` for
`Q = {AA,CC}` on `S_{w,t}`. Then every `S_{w,t}` with
`t >= T_comb(h,L)` is certified by the combined AA+CC route-A meter.

   At `(h,L) = (10^7, 1000)`: `T_comb = 6967` (verifier block E), so every
   `S_{w,t}` with `w = 5*10^6` and `6967 <= t <= 5*10^6 - 1` is certified.

(C) *Concrete certified witness.* For `L = 1000, h = 10^7, t = 6967`:
`Bpair({AA,CC}) <= c_B*h^4/L` with margin (verifier block F). The richer
witness `t = 13927` (an additional passing witness) also passes
the combined certificate (ratio about `0.89`).

*Proof.* (A1) drops the two nonnegative Bernstein terms and uses `m <= L`,
then solves for `f_Q`. (A2) is the spatial term `18*h^3/m*ln(8192) <= c_B*h^4/L`.
(A3) is the combinatorial bound `f_Q <= h - 2`. (B) is the definition of the
sufficient certificate, with `T_comb` computed by finite scan. (C) is direct
finite arithmetic. QED.

## 5. What this does not claim

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim that a non-Lemma-CMB statistic cannot certify the obstructed regime.
- No claim that the certified subclass exhausts BAL-like instances above the
  floor; it is one explicit sufficient family.
- No claim about route D, larger alphabets, or non-BAL families.
- No Lean proof.

## 6. Verifier and ledger

Verifier: [verify_506_bal_pairmeter_combined_certified_subclass.py](verify_506_bal_pairmeter_combined_certified_subclass.py).

Run: `python3 -I docs/research/verify_506_bal_pairmeter_combined_certified_subclass.py`
Expected: `OK: ...`
Mutation: `python3 -I docs/research/verify_506_bal_pairmeter_combined_certified_subclass.py --mutate`
Expected: `MUTATION: ... blocks caught` and exit 1.

Checks:
- [A] exact channel constants and `V2({AA,CC})`.
- [B] BAL-AC realization/count identities.
- [C] Bpair combined formula reproduction for BAL witness.
- [D] leading-term threshold and small-h obstruction.
- [E] sufficient threshold scan (H_spat boundary, h=9M, h=10M).
- [F] concrete certified witness pass with margin.
- [L] local link targets exist.

**Ledger.**

- Question: explicit combined AA+CC certified BAL subclass on the BAL-AC
  family, reconciling the certified-subclass and aa-exact-boundary notes
  (#506 M2, epsilon=1/20).
- Result: BAL-AC family `S_{w,t}` certified by combined AA+CC route-A
  certificate when `h >= H_spat` and `t >= T_comb(h,L)` (at
  `(10^7,1000)`: `T_comb = 6967`); obstructed when `t < 2667` (leading
  term) or `h < H_spat` (spatial) or `h <= 5332` (combinatorial).
- Epistemic class: proved algebraic reduction from Lemma PM/CMB + finite
  arithmetic.
- Assumptions: scope lock; imported Lemma PM/CMB; BAL-AC family.
- Evidence: this note and verifier output.
- What this does NOT claim: no M2 closure; no general lower bound; no
  arbitrary-placement certificate.
- Recommended next packet: arbitrary-placement `V_sp` bound or a
  non-pair-indicator statistic for the obstructed regime.