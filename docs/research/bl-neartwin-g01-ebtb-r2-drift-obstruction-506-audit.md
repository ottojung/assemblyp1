# Independent audit: B>L g0=1,k=1 EBTB R2-vs-B^4-drift obstruction boundary (506)

Status: independent audit note (not Lean-checked). Session 51, 2026-12-31.
Audited target: `blbalanced_neartwin_residual4_506` @ `39399b0748b12c12db96ac5e9db8fafb9e958bbf`
("research: EBTB R2-vs-B4-drift obstruction boundary (#506 M2)").
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre truths, unknown length, `B > L >= 2`, near-twin residual regime, no
closure claim).

## Files audited

- `docs/research/bl-neartwin-g01-ebtb-r2-drift-obstruction-506.md`
- `docs/research/verify_506_bl_neartwin_g01_ebtb_r2_drift.py`

Reference notes checked for consistency (present in this worktree):
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) (R2 threshold / Lemma GCD context)
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) (g0=1,k=1 drift definition, Lemma Cauchy-Schwarz drift bound, B^4 sufficient condition Proposition (a))
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) (Q_B/Q_LC / Cor A context)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

Merged-context imports cited by the note but not present in this worktree (not
re-audited here): `bl-balanced-neartwin-contest-residual-506.md`,
`bl-neartwin-g01-extreme-twoblock-cert-506.md`. The core imported objects used
by the claim are the g01 two-block drift and the B^4 sufficient condition,
which are present in `bl-neartwin-g01-506.md`.

## Checklist

1. **Scope/epistemic labeling.** PASS. The note states "small exact research
   note (proved algebraic obstruction/certificate boundary on an explicit named
   subclass, with explicit witnesses); not Lean-checked; no milestone 2 closure
   claim", "No leaf label is changed", and §5 disclaims near-twin construction,
   C_B/near-twin membership proof, residual/milestone-2 closure, general lower
   bound, non-EBTB/other-certificate-route claims, and Lean checking. This
   matches the actual content.

2. **Constants / R2 import.** PASS. `epsilon=1/20`, `lambda=14/15`,
   `C=3e14`, `Q_B=2.1e7`, `Q_LC=4.2e-4*C=1.26e11`,
   `T_R2=5.5e8` match the scope lock and
   [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) R2
   (`L*lcm^2/B^4 > 5.5 x 10^8`). The equivalence
   `R2 <=> B^4/lcm(h,h')^2 < L/T_R2` under `gcd(h,h')=1` is elementary algebra.

3. **Drift object / formula.** PASS. For a two-block cyclic word `A^p C^q`
   (`p,q>=L`, `h=p+q`), the g01 drift
   `Drift_T(L) = (1/L)*sum_x Var_s(n_{x,T}(s;L))` reduces to
   `(2/L)*Var_s(n_{A,T}(s;L))` because `n_A+n_C=L`. The exact formula
   `2*L*p*q/h^2 - 2*(L^2-1)/(3*h)` was independently rederived from the cyclic
   window A-count histogram (values `0^(q-L+1), 1^2, ..., (L-1)^2, L^(p-L+1)`)
   and matches direct cyclic variance for small exhaustive cases (independent
   audit check) and the proposer's verifier/mutation test.

4. **B^4 drift-certificate import.** PASS. The imported certificate
   `1 + Dmax <= Q_B * B^4 / lcm(h,h')^2` is exactly
   [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) Proposition (a) specialized
   to `g0=1,k=1`, `N=L`, `lcm=|S||g|=h*h'` (coprime lengths). The note keeps the
   g0=1,k=1 / C_B / near-twin hypotheses explicit where invoked.

5. **R2-vs-B^4-drift obstruction/certificate boundary algebra.** PASS.
   Under R2 and `gcd(h,h')=1`, `Q_B*B^4/lcm^2 < Q_B*L/T_R2 = (21/550)*L`, so a
   B^4 drift certificate would force `1+Dmax < (21/550)*L`; contrapositive gives
   obstruction when `Dmax >= (21/550)*L - 1`. Conversely strict inequality gives a
   non-empty interval `[(1+Dmax)/Q_B, L/T_R2)` for `B^4/lcm^2`; the note
   correctly qualifies integer-`B` existence by "when the interval contains one".
   The R2-compatible witness D gives an explicit integer `B` in that interval.

6. **Tight-B R2 necessity.** PASS. For `B=max(h,h')`, R2 is
   `L*min(h,h')^2/max(h,h')^2 > T_R2`, hence `L > T_R2*max^2/min^2 >= T_R2`;
   witness E (`L=10^3`, tight `B=2003`, close ratio) is a concrete failing case.

7. **h/L boundary arithmetic.** PASS with minor descriptive repair needed in the
   note text (R-EBTB-1). With `x=h/L`,
   `F_L(xL)/L = 4/(3x) - 2/x^2 + O(1/L)`, so the large-`L` R2-compatibility
   threshold solves `4/(3x)-2/x^2 = 21/550`, i.e.
   `63*x^2 - 2200*x + 3300 = 0`, giving
   `x = (2200 + sqrt(4,008,400))/126 = 33.34999...` (the relevant root; the
   other root is ~1.571, below the EBTB range `x>=2`). The note's boundary
   `h/L ~ 33.35` and the `h>=34*L` asymptotic consequence are correct. The
   values at `h=2L` (`L/6+O(1/L)`) and `h=3L` (`~2L/9`) are correct.
   R-EBTB-1 (minor, non-blocking): the note states "decays as
   `2L^2/h + O(L^3/h^2)` for large `h`"; the correct leading coefficient is
   `4/3` (`(4L^2/3)/h + O(L^3/h^2)`). This does not affect the proposition,
   the boundary, or any witness/certificate claim.

8. **Witnesses.** PASS. Independent audit recomputation confirms:
   - A: `L=10^9, h=2L+1,h'=2L+3,B=h'` tight, R2 holds, `Dmax >= (21/550)L-1`,
     B^4 drift cert fails (R2-obstructed).
   - B: `L=10^9, h=3L+1,h'=3L+2,B=h'` tight, R2 holds, obstructed, cert fails.
   - C: `L=10^9, h=60L+1,h'=60L+7,B=h'` tight, R2 holds, R2-compatible
     (`Dmax < (21/550)L-1`), cert fails at tight B.
   - D: same `(L,h,h')` as C with explicit feasible
     `B=60,470,624,986` (least integer with `B^4 >= (1+Dmax)*lcm^2/Q_B`;
     also `< (L*lcm^2/T_R2)^(1/4)`), R2 holds and B^4 drift cert holds.
   - E: `L=10^3, h=2001,h'=2003,B=2003` tight, R2 fails (`L <= T_R2`).
   The note's table omits D's explicit B value (minor transparency only; the
   verifier constructs it).

9. **Cost / verifier hygiene.** PASS with note. The proposer's verifier is
   stdlib-only and deterministic but includes a linear scan
   `for h in range(2*L, 100*L+1)` at `L=10^6` (98M Python-level Fraction
   iterations), which makes it slow (~minutes) though it completed here.
   The mutation path exits 1 as expected. The audit verifier below avoids the
   linear scan by using the exact algebraic boundary and a direct boundary
   integer check.

## Commands run

- `python3 -I docs/research/verify_506_bl_neartwin_g01_ebtb_r2_drift.py`
  (in audited worktree) -> `OK: bl-neartwin-g01 EBTB R2-drift obstruction checks passed`
- `python3 -I docs/research/verify_506_bl_neartwin_g01_ebtb_r2_drift.py --mutate`
  (in audited worktree) -> `MUTATION FAIL`, exit 1
- `python3 scripts/check-research-docs.py` (in audited worktree) ->
  `research documentation integrity checks passed`
- Independent symbolic/numeric rederivation of the two-block drift formula and
  the 33.35079... boundary (this audit; recorded in the audit verifier).
- `python3 docs/research/verify_506_bl_neartwin_g01_ebtb_r2_drift_audit.py` -> `PASS`
- `python3 docs/research/verify_506_bl_neartwin_g01_ebtb_r2_drift_audit.py --mutate` -> `MUTATION FAIL`, exit 1
- `python3 scripts/check-research-docs.py` (this worktree, after adding audit files) -> pass

## Verdict

**PASS (defensible small exact obstruction/certificate boundary).** The R2-vs-
B^4-drift algebra, the imported g01 drift/certificate specialization, the
33.35 h/L boundary, and the explicit witnesses are mathematically correct and
independently reproduced. The note's scope/epistemic limits are explicit (no
near-twin construction, no C_B membership proof, no residual/milestone-2
closure, no general lower bound, no Lean). Minor non-blocking issues:
R-EBTB-1 wrong large-h asymptotic coefficient (`2L^2/h` should be `4L^2/(3h)`);
witness D's concrete B is verifier-only; the proposer's verifier is correct but
slow because of a 98M-iteration linear scan.

No milestone-2 closure claim. No general lower bound.
