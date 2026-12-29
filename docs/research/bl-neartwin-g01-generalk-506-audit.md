# Independent audit: g0=1 general-k near-twin drift-certificate extension (506)

Status: independent audit note (not Lean-checked). Session 51, 2026-12-29.
Audited target: `origin/research/506-s51-bl-neartwin-g01-generalk-20261228` @ `9eb7f49a`.
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20`, `B > L >= 2`, near-twin residual regime, no
closure claim).

## Files audited

- `docs/research/bl-neartwin-g01-generalk-506.md`
- `docs/research/verify_506_bl_neartwin_g01_generalk.py`

Reference notes checked for consistency:
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)

## Checklist

1. **g0=1 general-k extension mathematically correct and consistent with
   bl-neartwin-g01-506 / bl-neartwin-residual-506?** PASS (with R-BLNTGK-1
   repair applied; no further repair found in this independent pass).
2. **Sufficient conditions/obstructions clearly labeled?** PASS.
3. **Verifier run and non-vacuous?** PASS (`python3 -I
   docs/research/verify_506_bl_neartwin_g01_generalk.py` prints `OK`;
   `--mutate` prints `MUTATION FAIL`, exit 1).
4. **No closure claim / no scope drift?** PASS.
5. **`python3 scripts/check-research-docs.py` passes?** PASS.

## Mathematical review

### Regime/constants

Constants and the `B>L` near-twin residual regime match
[bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) and
[bl-neartwin-g01-506.md](bl-neartwin-g01-506.md): `epsilon=1/20`,
`lambda=14/15`, `C=3x10^14`, `c_B=ln 2/(684*v5)`, `v5=45472/855`,
`kappa=18.08/(C*c_B) ~ 3.163e-9`, `Q_LC=4.2e-4*C=1.26e11`, `Q_B=2.1e7`.
The R2 condition is stated as `g0 < sqrt(L/5.5x10^8)` (imported from
near-twin-residual/Thm R). Scope is fixed to the near-twin residual.

### Section 3 (general-k reduction)

The normalization is consistent with Lemma GJ/K: `J subseteq {L-k+1,...,L}`,
`j_1=L-k+1`, `j_m=L`, `d_J=k-1`, `N=L-k+1`, and `J0 = J - (L-k) subseteq
{1,...,k}` with endpoints `1,k`. For a valid selected shift `r in Sel`,
`j+r <= k + (N-1) = L` for `j in J0`, so shifted patterns stay inside the
`L`-window. `sum_v N_{v,T,Sel}(s)=nu` is immediate (one pattern per shift).
`E_s N_{v,T,Sel}(s)=nu*p_T^{(J)}(v)` follows by uniform cyclic shift
invariance of the J-marginal (the same circular-start argument used in the
uniform note). The `k=1` specialization (`J0={1}, m=1, N=nu=L,
Sel={0,...,L-1}`) gives the letter-count statistic of bl-neartwin-g01-506.
Correct.

### Section 4 (Cauchy-Schwarz drift bound)

The proof is standard and correct: `Y_v(s)=N_{v,T,Sel}(s)-nu*p_T^{(J)}(v)`
has mean zero, `W-EW = sum_v f(v)Y_v(s)`, pointwise Cauchy-Schwarz gives
`(sum_v f(v)Y_v(s))^2 <= Phi_f * sum_v Y_v(s)^2`, and averaging/dividing by
`nu*Phi_f` yields `beta_T(f) <= Drift_{T,J,Sel}(L)`. The variance identity
`E_s sum_v Y_v(s)^2 = sum_v Var_s(N_{v,T,Sel}(s))` is by definition. The
remark `Drift <= nu(1-sum_v p_v^2) <= nu` is also correct.

This is the direct general-k analogue of the k=1 letter-drift bound in
[bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) §4.

### Section 5 (sufficient conditions)

The B^4 and two-point forms are obtained by substituting
`beta_{f_*} <= Dmax_J` into the Cor A / Lemma 3.3 certification forms, as in
[uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) and
[bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) §5. The B^4 form
`(1+Dmax_J)*(L/N)*(lcm/B^2)^2 <= Q_B` and two-point form
`(1+Dmax_J)*Gamma(S,g) <= Q_LC*N` are algebraically consistent with those
sources (`N=L-k+1`). The near-twin corollary uses
`Gamma = D_B*lcm^2 < kappa*L*lcm^2/B^3`, which is exactly the near-twin
hypothesis. The `L/N` note (`L/N <= 1/(1-g0/L)`) is correct and matches
Lemma K / R2.

### Section 6 (obstruction)

The obstruction is a direct imported consequence of Lemma K
([near-twin-residual-506.md](near-twin-residual-506.md), audited): for
primitive circular words with `p_S != p_g`, `1 <= k(S,g) <= g0`, hence
`g0=1` implies `k=1`. Under R2 and `L < 2.2e9`,
`g0 < sqrt(L/5.5e8) < 2`, so `g0=1`. Therefore there is no `g0=1, k>=2`
near-twin residual pair, and the g0=1 subcase is exhausted by the existing
k=1 note. This is mathematically correct and is the right "extension or
obstruction" answer for the requested g0=1/general-k packet.

### Consistency

- Matches bl-neartwin-g01-506 exactly on the k=1 specialization (same
  objects, same drift, same B^4/two-point/near-twin sufficient conditions
  after `N=L`).
- Matches bl-neartwin-residual-506 regime/target formula and cites the same
  imported facts (Lemma K/GJ/R2, Cor A, Lemma 3.3).
- Does not conflict with the residual obstruction list; it sharpens the
  g0=1 branch to k=1 only.

## Verifier

Command:
`python3 -I docs/research/verify_506_bl_neartwin_g01_generalk.py` -> `OK`.
Mutation: `--mutate` -> `MUTATION FAIL` (exit 1).
Independent re-run (2026-12-29): `OK`; `--mutate` -> `MUTATION FAIL` (exit 1);
`python3 scripts/check-research-docs.py` -> passed.

Coverage/non-vacuity (read from source):
- checks pinned constants;
- checks `g0=1 => k=1` and the R2/L<2.2e9 bound;
- checks k=1 specialization identity `Drift_{T,J,Sel}=Drift_T` on 120 random
  words;
- checks CS bound `beta_T(f) <= Drift_{T,J,Sel}(L)` on 220 random
  normalized-J cases;
- checks `Drift <= nu` on 120 random cases;
- checks B^4 algebra / L/N bounds / two-point approximation algebra;
- sanity-searches small coprime pairs and rechecks Lemma K / g0=1=>k=1 /
  B^4 certificate.

Limitations (non-blocking, already labeled by the note): finite sanity checks
only; no real near-twin residual witness; no proof of the open target; not
Lean-checked. The script contains unused helper/dead-code lines (`pJ`,
`counts_N`, an unused `pJ_window` call and an `if False` branch) but they do
not affect executed checks.

## Scope / epistemic check

No closure claim. Section 7 explicitly states: no proof of the g0=1,k=1
target, no g0>=2 proof, no witness, no residual/milestone closure, no general
lower bound, no Lean-checked statement. Regime is exactly epsilon=1/20 and
the B>L near-twin residual scope lock.

## Repair

- **R-BLNTGK-1 (small, applied):** the note fixed `s0 in {0,...,m-1}` while
  also asserting `nu=ceil(N/m)` and `Sel subset {0,...,N-1}`. This is
  inconsistent for some `s0>0` because `s0 + (nu-1)*m` can exceed `N-1` even
  though `s0=0` is always valid (`(nu-1)*m <= N-1`). Repaired by fixing
  `s0=0` (and stating the validity inequality). The proof does not depend on
  `s0`, and the verifier already uses `s0=0`.
- **No further repairs (R-BLNTGK-2..) found in this independent pass.** The
  general-k Cauchy-Schwarz drift bound, the g0=1=>k=1 obstruction, the
  sufficient-condition algebra, and the k=1 specialization were re-checked
  against bl-neartwin-g01-506 and bl-neartwin-residual-506 and found
  consistent. The verifier is non-vacuous (mutation mode fails).

## Verdict

**PASS (with R-BLNTGK-1 repair applied).** The note is mathematically correct
as a proved CS drift bound + proved g0=1=>k=1 obstruction, consistent with the
g01/residual notes, correctly labeled as non-closing, and supported by a
passing non-vacuous finite verifier.

## Ledger

**Question:** independent audit of the g0=1 general-k near-twin drift-certificate
extension (B>L residual, epsilon=1/20): is the general-k extension
mathematically correct and consistent with bl-neartwin-g01-506 /
bl-neartwin-residual-506; are sufficient conditions/obstructions labeled;
is the verifier non-vacuous; any closure/scope drift?

**Result:** PASS. The general-k Cauchy-Schwarz drift bound
`beta_T(f_*) <= Drift_{T,J,Sel}(L)` is correct; the B^4/two-point/near-twin
sufficient conditions follow by substitution; the obstruction `g0=1 => k=1`
is correct from imported Lemma K, so no g0=1,k>=2 residual pair exists. The
g0=1 subcase is exhausted by the existing k=1 note. Verifier `OK`;
`--mutate` -> `MUTATION FAIL`; `scripts/check-research-docs.py` passed.

**Epistemic class:** audit of imported/proved statements and finite verifier;
no new theorem; no closure claim.

**Assumptions:** scope lock joint-input-linear-goal-506.md; epsilon=1/20;
B>L>=2; near-twin residual regime; imported audited lemmas cited in the note.

**Evidence:** verifier `OK` (independent re-run 2026-12-29); `--mutate` exit 1;
`scripts/check-research-docs.py` passed.

**Failed approaches:** none new; the only repair remains R-BLNTGK-1
(Sel start fixed to s0=0).

**Recommended next packet:** attack the actual g0=1,k=1 target by bounding
`Drift_T(L)` / `beta_{lcm D_1}` under singleton-fibre + near-twin constraints;
for g0>=2 (only possible when L >= 2.2e9), use the general-k drift formula
here with k<=g0.

**Branch:** `research/506-s51-bl-neartwin-g01-generalk-audit-20261228`
**Commit:** (this audit commit)
