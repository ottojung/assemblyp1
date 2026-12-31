# BAL AA-pair meter: exact budget boundary and certified abundant-AA subclass (#506 M2, epsilon=1/20)

**Status.** Small exact note + verifier. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular
singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`,
branching permitted, n iid uniform-start oriented reads of common length L, the
estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output. Only the BAL (pair meter) residual inside
XREP-RM / BL-balanced is in scope.

## 0. Question

[bal-meter-506.md](bal-meter-506.md) certifies the BAL witness in principle by
the route-A pair `AA` but records an explicit Bernstein count far above the
`c_B h^4/L` budget. [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md)
compares AA/CC/AA+CC/AC/CA/AC+CA and gives a leading-term lower bound showing the
route-A Lemma-CMB certificate needs absent-pair mass `f_Q >= 5055` (combined,
V2>=1) while BAL has `f_Q=26`. This note makes that boundary explicit for the
AC-balanced binary J=1 class (the BAL letter-balance shape): it states the exact
AA+CC budget boundary as an inequality on the absent-pair count `t=f_{AA}=f_{CC}`,
gives the certified abundant-AA subclass (certificate-form, sufficient) and the
sharp obstruction (necessary, leading-term), and records that the whole
`h <= 5054` AC-balanced binary class is certificate-obstructed. No M2 closure
claim.

## 1. Sources

- [bal-meter-506.md](bal-meter-506.md) / [bal-meter-506-review.md](bal-meter-506-review.md)
  (Lemma PM, BAL-PM, BAL-OB; audit PASS R-BALM-1).
- [bal-meter-pair-506.md](bal-meter-pair-506.md) (pair-meter specialization).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (combined
  budget obstruction; Lemma CPU/CMB, Proposition BLB).
- [bal-pair-balance-obstruction-506.md](bal-pair-balance-obstruction-506.md)
  (simple-cycle / non-simple-cycle pair-balance obstruction).
- [bl-balanced-meters-bal-two-506.md](bl-balanced-meters-bal-two-506.md)
  (residual synthesis; BAL in R_BAL).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup: AC-balanced binary J=1 class

Fix `L>=2`, `h>L`, `p=2`, `P=AC`, alphabet `{A,C,G,T}` with channel/inverse
constants `rho=3307/3136`, `R=59/56`, `V2({AA})=rho^2`, and `m = p*floor((L-1)/p)`.
Let `S` be a primitive circular word of length `h` over `{A,C}` with

- `J=1` dominant run class `P=AC` (the BAL shape: one AC-run class, no other run class);
- letter balance `f_A=f_C=h/2` (equivalently `delta_A=delta_C=0`, the single-letter
  meter is blind);
- `S` not a pure alternation `(AC)^{h/2}`.

By circular binary balance, `f_{AC}=f_{CA}` and `f_{AA}+f_{AC}=f_A=h/2`,
`f_{CC}+f_{CA}=f_C=h/2`, hence

`f_{AA}=f_{CC}=:t`, `f_{AC}=f_{CA}=h/2-t`, `delta_{AA}=delta_{CC}=2t`,
`delta_{AC}=delta_{CA}=-2t`, with `t` an integer and `1 <= t <= h/2-1`.

(The upper bound `t <= h/2-1` is forced because `t=h/2` would mean
`f_{AC}=f_{CA}=0` and `S` would be `A^{h/2}C^{h/2}`, which is not J=1 with run
`P=AC`; the lower bound `t>=1` is `S` not pure alternation.)

The route-A absent-run pairs for run word `AC` are `AA,CC` (`n_{AA}=n_{CC}=0`).
Write `Q := {AA,CC}`, `f_Q=2t`.

## 3. Exact AA+CC Bernstein certificate

**Lemma (AA+CC route-A certificate, exact).** [proved, by Lemma PM/CMB specialization]

For `Q={AA,CC}` in the class above, `E Z_Q = f_Q/h = 2t/h`,
`Var(Z_Q|S) <= 3*V2(Q)/m + f_Q^2/(h*m)`, and the Bernstein sufficient count for
`|Z_Q^-f_Q/h| <= f_Q/(3h^2)` at failure probability `<=2^{-12}` is

`Bpair(Q) = ceil((54*V2(Q)*h^4/(m*f_Q^2) + 18*h^3/m + 2*(|Q|*R^2+1)*h^2/f_Q) * ln(8192))`,

with `|Q|=2`, `R^2=(59/56)^2`, and `V2(Q)=max_{r in {A,C,G,T}^2} E[G_Q(Y,c)^2 | S[s+c,s+c+2)=r]`.
The finite channel calculation gives `V2({AA,CC}) = 1.1130441254945858` (exact rational
evaluation in the verifier; equals the value reported in
[bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) block C).

Consequently, whenever `Bpair(Q) <= c_B*h^4/L` (`c_B=1/52500`), the combined AA+CC
route-A meter certifies `h` (hence the winding) at the stated failure probability
in `O(L)` per read and `O(nL)` total time/memory shape of Lemma PM. [proved reduction]

*Proof.* This is Lemma CMB of [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md)
specialized to `Q={AA,CC}` and `f_Q=2t`, with the Lemma PM route-A spatial bound
`V_Q <= f_Q^2/(h*m)`. The V2 value is the finite channel expectation over the 16
possible true pair values `r` (block A of the verifier). QED.

## 4. Exact budget boundary

**Proposition (AA exact budget boundary).** [proved algebra + finite arithmetic]

Let `c_B=1/52500` and `lnB := ln(8192)`. For the AC-balanced binary J=1 class:

1. *(Leading-term necessary condition, certificate-form.)* Since `m < L`,
   `Bpair(Q) >= 54*V2(Q)*lnB*h^4/(L*f_Q^2)`. Therefore a Lemma-CMB route-A AA+CC
   certificate can meet budget `c_B*h^4/L` only if
   `f_Q >= T_nec(Q) := sqrt(54*V2(Q)*lnB/c_B)`.
   For `V2({AA,CC})=1.1130441254945858...` this is `T_nec({AA,CC}) = 5332.17...`, so the
   integer necessary condition is `f_Q >= 5333` (`t >= 2667`).
   For a singleton `AA` (V2=rho^2) it is `T_nec({AA}) = 5329.90...` (`f_{AA}>=5330`).

2. *(Combinatorial obstruction for the whole small-h class.)* Because `f_Q=2t <= h-2 < h`,
   condition (1) is impossible whenever `h <= 5332` (integer). In particular, for
   every AC-balanced binary J=1 genome with `h <= 5054` (and hence for the BAL
   witness regime `h=5000, L=1000, t=13, f_Q=26`), no Lemma-CMB route-A absent-pair
   certificate (AA, CC, or AA+CC) can meet the `c_B*h^4/L` budget. This is a
   certificate-form obstruction, not a general lower bound on all statistics.

3. *(Sufficient certified subclass, with spatial obstruction.)* For fixed
   `(h,L)`, define `T_suff(h,L)` as the least integer `f_Q=2t`
   (`2 <= f_Q <= h-2`) such that `Bpair(Q) <= c_B*h^4/L` holds for
   `Q={AA,CC}`. The **AA+CC-certified abundant-AA subclass** is
   `{ S in AC-balanced binary J=1 class at (h,L) : f_{AA}=f_{CC}=f_Q/2 >= T_suff(h,L)/2 }`.
   On this subclass the AA+CC route-A meter certifies `h` at budget (Lemma above).

   However, the full Bernstein formula contains a spatial-variance term
   `18*h^3/m` (independent of `f_Q`, arising from `V_Q <= f_Q^2/(h*m)`).
   This term alone is within budget only when
   `18*ln(8192)*L/(m*c_B) <= h`, i.e. `h >= H_spat := 8,532,378` (for
   `L=1000,m=998`). Consequently:

   - For `h < H_spat` (in particular for BAL `h=5000` and every realistic
     genome size), `T_suff(h,L)` is undefined and the certified subclass is
     empty under the Lemma-PM certificate as stated. The full Bernstein
     certificate is impossible regardless of `f_Q`.
   - For `h >= H_spat`, the spatial term is within budget, and the leading-term
     condition additionally requires `h >= 5333` (already implied by
     `h >= H_spat`). The certified subclass is then non-empty (take
     `f_Q = h-2 >= 5333`).

   Thus the **sharp obstruction** is two-part:
   (O1) channel variance: `f_Q >= 5333` necessary (leading term);
   (O2) spatial variance (Lemma-PM bound): `h >= 8,532,378` necessary.
   Both are certificate-form obstructions, not general lower bounds.

4. *(Concrete boundary values, finite arithmetic.)* The verifier computes:
   - BAL witness: `h=5000,L=1000,t=13,f_Q=26`, `Bpair({AA,CC})=522,109,840,041`,
     budget `11,904,761.905`, ratio `43,857.23...` (obstructed).
   - `h=5000,L=1000`: no `f_Q <= 4998` is sufficient (max feasible f_Q is below
     T_nec); whole class obstructed.
   - `h=6000,L=1000`: spatial term `18*h^3/m*ln(8192)` is `3.51e10`, budget
     `2.47e7`; `T_suff` undefined (obstructed by O2).
   - `h=8,532,378,L=1000`: spatial term exactly at budget; `T_suff` first
     becomes defined.
   - `h=10,000,000,L=1000`: verifier prints `T_suff` (full Bernstein).
   - Singleton AA has the same leading-term threshold scale (`5330`) and a larger
     sufficient count (no V2 combination gain, f_Q=t instead of 2t).

*Proof.* (1) drops the two nonnegative Bernstein terms and uses `m <= L-1 < L`.
(2) is the combinatorial bound `f_Q <= h-2` (pure alternation excluded and
`A^{h/2}C^{h/2}` is not J=1 P=AC). (3) is the definition of the sufficient
certificate. (4) is finite arithmetic checked by the verifier. QED.

## 5. What this does not claim

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim that a non-Lemma-CMB statistic cannot certify the small-h class.
- No claim that the certified subclass is non-empty for realistic `h`; the
  Lemma-PM certificate requires `h >= 8,532,378` (spatial term). For smaller `h`
  the certificate is impossible regardless of `f_Q`.
- No claim that a non-Lemma-CMB statistic cannot certify the small-h class.
- No treatment of route-D pair certificates, larger alphabets, p>2, J>=2, or
  non-binary balanced genomes.
- No Lean proof.

## 6. Verifier and ledger

Verifier: [verify_506_bal_pairmeter_aa_exact_boundary.py](verify_506_bal_pairmeter_aa_exact_boundary.py).

Run: `python3 -I docs/research/verify_506_bal_pairmeter_aa_exact_boundary.py`
Expected: `OK: ...`
Mutation: `python3 -I docs/research/verify_506_bal_pairmeter_aa_exact_boundary.py --mutate`
Expected: `MUTATION: ... blocks caught` and exit 1.

Checks:
- [A] exact channel constants and `V2({AA,CC})` finite rational/exact-enough computation.
- [B] AC-balanced binary identities: f_AA=f_CC=t, f_AC=h/2-t, deltas, combinatorial bound.
- [C] Bpair formula reproduction for BAL AA/CC/AA+CC and budget ratio.
- [D] leading-term necessary threshold and small-h combinatorial obstruction.
- [E] sufficient-threshold scan for selected (h,L) and certified-subclass boundary.
- [L] local link targets exist.

**Ledger.**

- Question: exact BAL AA+CC pair-meter budget boundary / certified subclass in the
  AC-balanced binary J=1 residual.
- Result: explicit necessary threshold `f_Q >= 5333` (leading-term, V2(AA+CC)) and
  sufficient full-Bernstein subclass `f_Q >= T_suff(h,L)`; whole AC-balanced binary
  J=1 class is certificate-obstructed when `h <= 5332` (includes BAL h=5000).
- Epistemic class: proved algebraic reduction from Lemma PM/CMB + finite arithmetic.
- Assumptions: scope lock; imported Lemma PM/CMB; AC-balanced binary J=1 shape.
- Evidence: this note and verifier output.
- What this does NOT claim: no M2 closure; no general lower bound; no C_506 existence
  construction for the certified subclass.
- Recommended next packet: either (a) construct an explicit J=1 AC-balanced
  C_506(L) member with large f_AA to test non-emptiness of the certified subclass
  for large h, or (b) prove a general (non-certificate-form) lower bound showing
  any pair-indicator-average statistic fails on small-h balanced binary class.
