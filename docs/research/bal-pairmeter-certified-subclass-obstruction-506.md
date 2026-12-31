# BAL pair-meter certified subclass and sharp near-alternating obstruction (M2, exactly `epsilon=1/20`)

Status: small exact note+verifier; not audited; not Lean-checked. 2026-12-31, written
against `origin/optimal-noisy` in worktree `research/506-s51-bal-followup5-20261231`.
It uses [bal-meter-506.md](bal-meter-506.md) (Lemma PM / Proposition BAL-PM/BAL-OB,
audit PASS with repair R-BALM-1; see [bal-meter-506-review.md](bal-meter-506-review.md)),
[bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / Proposition BLB),
[xreprm-remaining-506.md](xreprm-remaining-506.md) (Lemma RES),
[bl-balanced-residual-map-506.md](bl-balanced-residual-map-506.md), and the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited,
and no M2 closure is claimed.

Scope lock: exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start
oriented reads of common length `L`, the estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only this M2 BAL meter question is in scope.

## 0. Question

In the XREP-RM / BL-balanced residual, BAL is the J=1, no-absent-letter, balanced-composition
subcase (`delta_b = 0` for every letter) where the single-letter route D is blind
([xreprm-remaining-506.md](xreprm-remaining-506.md), [bl-balanced-residual-map-506.md](bl-balanced-residual-map-506.md)).
The candidate/obstruction notes show the Lemma-PM pair-indicator certificate is
budget-obstructed on the BAL witness. This note gives one explicit certified BAL
subclass/family and the complementary sharp near-alternating obstruction, both for the
Lemma-PM/Lemma-CMB Bernstein certificate form. No closure claim.

## 1. BAL structural identity (J=1, p=2, P=AC, over {A,C})

[proved]

Let `S` be a circular word of even length `h >= 4` over `{A,C}` with letter balance
`f_A=f_C=h/2` (equivalently `delta_A=delta_C=0` for `P=AC`, `p=2`, `n_A=n_C=1`).
Let `k := f_AC` be the number of `A->C` boundary pairs. Then, by circular run counting
and letter balance:

- `f_AC = f_CA = k`, where `1 <= k <= h/2` is the number of `A`-runs (= number of `C`-runs);
- `f_AA = f_CC = h/2 - k`;
- `delta_AA = 2*f_AA = h-2k`, `delta_CC = 2*f_CC = h-2k`, `delta_AC = 2*f_AC-h = 2k-h`,
  `delta_CA = 2*f_CA-h = 2k-h`;
- `S` is pure alternation `(AC)^{h/2}` iff `k=h/2` iff `f_AA=f_CC=0`;
- `S` is non-pure BAL-balanced iff `1 <= k <= h/2-1`.

Thus the total absent-from-run pair mass is `f_{AA}+f_{CC}=h-2k = |delta_{AC}+delta_{CA}|`,
and the run-word pair mass is `f_{AC}+f_{CA}=2k`.

*Proof.* In a circular word over `{A,C}`, `A->C` and `C->A` boundaries alternate, so
`f_AC=f_CA=k`. Letter balance gives `f_AA+f_AC=f_A=h/2` and `f_CC+f_CA=f_C=h/2`, hence
`f_AA=f_CC=h/2-k`. The delta formulas are `delta_q = p*f_q-n_q*h` with `p=2`, `n_{AA}=n_{CC}=0`,
`n_{AC}=n_{CA}=1`. Pure alternation is exactly the case with no `AA` or `CC` pair. ∎

## 2. Certified BAL subclass (route D, AC+CA, blocky / low-run)

[proved algebra; numerical at stated scales; no closure]

Fix `P=AC`, `p=2`, `m=p*floor((L-1)/p)`, and the combined run-word pair set `Q_D={AC,CA}`.
For any non-pure BAL-balanced instance with `k` runs,
`f_{Q_D}=2k`, `delta_{Q_D}=4k-2h = -(2h-4k) != 0`.
Lemma PM(1) gives `E Z_{Q_D}=f_{Q_D}/h`; Lemma PM(6)/Lemma CMB gives the route-D
rounding: if `|z_hat-f_{Q_D}/h| <= |delta_{Q_D}|/(3h^2)` and `h>=2`, then
`h_hat := delta_{Q_D}/(p*z_hat-n_{Q_D})` recovers `h` up to `<p/2` (and exact integer
recovery by the stated margin when `p<h/2`).

The Bernstein sufficient count for failure probability `<=2^{-12}` is
`Bpair_D(Q_D) = ceil((2*Var/eps^2 + 2*B_rng/(3*eps)) * ln(8192))`,
`eps=|delta_{Q_D}|/(3h^2)`, `Var <= 3*V2(Q_D)/m + V_sp(Q_D)`,
`B_rng = |Q_D|*R^2+1 = 2*R^2+1`, `R=59/56`.

For the regular k-run family (k equal `A`-runs and k equal `C`-runs, `2k | h`), the
`AC/CA` boundaries are exactly the `2k` run boundaries and
`V_sp(Q_D) = (1/h)sum_s (cnt_{Q_D}(s,m)/m - f_{Q_D}/h)^2` is computed exactly by
window enumeration (verifier block C). It satisfies `V_sp(Q_D) <= f_{Q_D}^2/(h*m)`.

**Certified subclass (explicit).** The regular blocky family `BAL_block(h)`: `S=A^{h/2}C^{h/2}`
(`k=1`, `f_{AA}=f_{CC}=h/2-1`, `f_{AC}=f_{CA}=1`, `delta_{AC+CA}=4-2h`) has a route-D
AC+CA Lemma-CMB Bernstein certificate whose ratio to the M2 budget `c_B*h^4/L`
(`c_B=1/52500`) decreases with scale (same shape `h=5L`): ratios `7.52` at
`(1000,200)`, `0.297` at `(5000,1000)`, `0.0744` at `(10000,2000)`. At the witness
scale `(h,L)=(5000,1000)`, `delta_{AC+CA}=-9996`, `V_sp=2.408...e-7`,
`Bpair_D(AC+CA)=3,539,849` reads, budget `11,904,762`, ratio `0.297` (within budget).

This is a certified BAL subclass/family for the Lemma-PM/Lemma-CMB route-D statistic
(the condition is explicit: regular k-run BAL-balanced A/C, and the Bernstein count
`Bpair_D(Q_D) <= c_B*h^4/L`). It is certified at the witness/large scales checked, but
not at every small scale (the budget is small there). It does **not** extend to arbitrary
BAL instances; in particular near-alternating large-k instances have small `|delta_{Q_D}|`
and are not certified by this route-D certificate.

## 3. Sharp near-alternating obstruction (route A, AA+CC)

[proved lower bound; numerical for witness]

For any route-A pair set `Q` in BAL (`Q ⊆ {AA,CC}` nonempty, `n_q=0`), Lemma CMB/Proposition
BLB of [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) gives
`Bpair_A(Q) >= 54*V2(Q)*ln(8192)*h^4/(L*f_Q^2) >= 54*ln(8192)*h^4/(L*f_Q^2)`,
using the finite BAL-absent-subset lower bound `V2(Q) >= 1.03699 >= 1`.
Comparing with `c_B*h^4/L` (`c_B=1/52500`) yields the sharp mass threshold

`Bpair_A(Q) <= c_B*h^4/L` is impossible for the Lemma-CMB Bernstein certificate unless
`f_Q >= sqrt(54*ln(8192)/c_B) = 5054.3...`

For BAL-balanced A/C words, `f_{AA}+f_{CC}=h-2k <= h-2`; the obstruction holds whenever
`h-2k < 5054.3...` i.e. `k > h/2 - 2527.15...` (a near-alternating regime). At the
witness scale `h=5000` this means `h-2 <= 4998 < 5054.3`, so route-A is lower-bound
obstructed for **every** non-pure BAL-balanced A/C instance at that scale (the full mass
range is still route-A obstructed), while route D certifies the blocky end (Section 2).

**Witness.** The BAL witness has `h=5000, k=2487, f_{AA}+f_{CC}=26`: lower bound
`>= 54*ln(8192)*h^4/(L*26^2)` gives ratio `>= 37,789.9` over budget; the full
`Bpair_A(AA+CC)=522,109,840,041` gives ratio `43,857` [imported numerical,
bal-combined-pair-budget-506.md].

This is a sharp obstruction for the Lemma-PM/Lemma-CMB route-A pair-indicator certificate
on near-alternating BAL (small absent-from-run mass), not a general lower bound on all
possible statistics.

## 4. What remains

- **Middle regime.** Instances with small k (blocky) are certified by route D here;
  instances with very large k (near-alternating) are route-A obstructed. The note does not
  claim a single statistic certifies every non-pure BAL-balanced A/C instance within budget.
- **General BAL.** This note treats the J=1,p=2,P=AC,over-{A,C},letter-balanced form. It does
  not treat below-threshold nonzero-delta BAL, larger alphabets/periods, or `J>=2`.
- **Statistic scope.** The obstruction is for the Lemma-PM/Lemma-CMB Bernstein certificate
  form (pair-indicator average). It does not rule out a different statistic.
- **No closure.** No XREP-RM branch is added; no change to `C_LO`, family size, or open-set
  labels; no closure of BAL, TWO, SHADOW, SAMECTX, HIGH-P, `R_struct`, or `U(a)/U(b)`;
  no Lean proof; no M2 closure.

## 5. Verifier and evidence

[verify_506_bal_pairmeter_certified_subclass_obstruction.py](verify_506_bal_pairmeter_certified_subclass_obstruction.py)
(stdlib, `python3 -I`) checks:
- [A] `epsilon=1/20` inverse-channel identities (`M,K`, unbiasedness, `rho`, `V2` singleton);
- [B] BAL structural identity (exhaustive over small even `h` and valid `k`);
- [C] blocky certified subclass: route-D AC+CA Bernstein certificate within budget at
  checked scales, with exact regular-family `V_sp`;
- [D] near-alternating route-A lower-bound obstruction and witness ratio;
- [E] split non-emptiness: some k values route-D certified and witness k route-A obstructed;
- [F] required local links and no-closure markers in this note.
`--mutate` makes one block fail and exits 1.

Run:
```bash
python3 -I docs/research/verify_506_bal_pairmeter_certified_subclass_obstruction.py
python3 -I docs/research/verify_506_bal_pairmeter_certified_subclass_obstruction.py --mutate
python3 scripts/check-research-docs.py
```

## 6. Ledger

- Question: give one exact certified BAL subclass/family or a sharp obstruction for the
  pair-meter in XREP-RM / BL-balanced residual (#506 M2, exactly `epsilon=1/20`).
- Result: structural identity `f_{AA}=f_{CC}=h/2-k`, `f_{AC}=f_{CA}=k`,
  `delta_{AC+CA}=4k-2h` for letter-balanced J=1 p=2 P=AC A/C BAL. Certified subclass:
  regular blocky BAL (`k=1`) where route-D AC+CA Lemma-CMB Bernstein certificate is
  within `c_B*h^4/L` at witness/large scales (ratio 0.297 at `h=5000,L=1000`; ratio 7.52
  at `1000,200`, so not at every small scale). Sharp obstruction: route-A Lemma-CMB is
  lower-bound budget-infeasible when `f_{AA}+f_{CC} < 5054.3` (BAL witness mass 26,
  ratio >=37,789.9); at `h=5000` this covers every non-pure BAL-balanced A/C instance.
- Epistemic class: proved identities/bounds and finite numerical certificate checks.
- Assumptions: scope lock; `epsilon=1/20`; J=1 p=2 P=AC A/C letter-balanced BAL form.
- Evidence: this note; verifier command above; cited notes.
- Recommended next packet: a statistic/certificate covering the middle/near-alternating BAL
  regime without the route-A absent-pair mass obstruction (or a proof that every
  pair-indicator-average certificate has a matching obstruction in that regime).
- What this does NOT claim: no XREP-RM branch, no BAL closure, no M2 closure, no Lean proof.
