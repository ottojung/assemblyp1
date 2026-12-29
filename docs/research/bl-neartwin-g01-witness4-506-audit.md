# Independent audit: `B > L` near-twin g0=1 witness search 4 (506)

Status: independent audit note (not Lean-checked). Session 51, 2026-12-29.
Audited target: `research/506-s51-bl-neartwin-g01-witness4-20261229` @ `e2015646`
("Add B>L near-twin g0=1 witness4 note and verifier (506)").
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre truths, unknown length, `B > L >= 2`, near-twin residual regime, no
closure claim).

## Files audited

- `docs/research/bl-neartwin-g01-witness4-506.md`
- `docs/research/verify_506_bl_neartwin_g01_witness4.py`

Reference notes checked for consistency:
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) (audited)
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-g01-witness-506.md](bl-neartwin-g01-witness-506.md)
- [bl-neartwin-g01-witness2-506-audit.md](bl-neartwin-g01-witness2-506-audit.md)
- [bl-neartwin-g01-generalk-506.md](bl-neartwin-g01-generalk-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md) (Lemma MH/K/DV)

## Checklist

1. **Spread-out difference claim mathematically correct?** PASS.
   For `g0=1`, `f_* = h' c_S - h c_g` and `gcd(h,h')=1`, so `D(x)=0` implies
   `h | c_S(x)`; with `sum_x c_S(x)=h` and positivity this forces `c_S(x)=h`
   (only distinct L-window), contradicting Lemma MH
   (`P_S(L) >= min(L+1,h) >= 2`, `S` primitive, `h>=L>=2`). Same for `g`.
   Consistent with Lemma DV (the `g0=1` case gives at most 1 `a=h`-aligned
   window, hence none with `D(x)=0`).
2. **Parametric two-block candidate: proved vs numerical/conditional clear?** PASS
   with repair R-W4-1/R-W4-2/R-W4-3. Structural identities are proved: B even,
   `h=B-1,h'=B-3` odd coprime, `g0=1,k=1`, `f_*=(-1,1,0,0)`, `Phi=2`,
   `gcd(p-L+1,q-L+1)=1` (differ by 1), and `p,q,p',q' >= L`. The two-block
   Eulerian-circuit uniqueness argument is correct (two forced mixed paths plus
   loops at `A^{L-1},C^{L-1}`, non-loop edges multiplicity 1). R2 is an exact
   integer inequality. The R3 beta lower bound is a proved inequality
   (`Var(n_A) >= (p-L+1)L^2/h - (L p/h)^2`, giving beta >> 2.1e7 for the chosen
   parameters); the verifier checks it by exact integer arithmetic. R1 and
   near-twin-ness are explicitly NOT claimed. No full residual membership is
   claimed.
3. **g0>=2 analysis correct and consistent?** PASS. R2 gives
   `g0 < sqrt(L/5.5e8)`, hence `g0>=2 => L>2.2e9`. The general-k drift bound
   `beta_T(f_*) <= nu = ceil(N/m) <= N/m+1-1/m` and the B^4-form failure
   `(1+beta)(L/N) > Q_B (B^2/lcm)^2 >= Q_B g0^2` are imported/correct; with
   `L/N < 1+2e-9` this yields `L/m > Q_B g0^2 - 2 - o(1)`, so the stated weaker
   consequence `L > m*(Q_B*g0^2-4)` is valid. This is weaker than R2 for small
   `g0` and gives no collapse, as stated. The generalized B-bound
   `B > G0*g0^2/(kappa*L)` follows by the same R1 + near-twin + `lcm<=B^2/g0`
   chain as witness2 (correct, noted as context).
4. **Consistency with merged near-twin notes?** PASS. Constants and regime match
   residual/witness/witness2/generalk notes. Uses Lemma MH/K/DV as cited.
   Does not contradict witness2 obstruction `B > G0/(kappa*L)` (candidate is in
   the remaining regime with B astronomically larger). Correctly keeps g0=1,k=1
   as the only L<2.2e9 case.
5. **No false closure claim / epsilon=1/20 scope lock?** PASS. Explicit "no
   proof of the two-point target...", "No full residual-member claim...", "No
   closure of the `B>L` residual, no closure of milestone 2, no general lower
   bound, no Lean-checked statement". Scope fixed to epsilon=1/20.
6. **Verifier and docs check?** PASS.
   `python3 -I docs/research/verify_506_bl_neartwin_g01_witness4.py` -> `OK`.
   `python3 -I docs/research/verify_506_bl_neartwin_g01_witness4.py --mutate`
   -> `MUTATION FAIL` (exit 1). `python3 scripts/check-research-docs.py` passes.

## Repairs applied

- **R-W4-1 (ledger typo):** ledger Result said `B=2^{1e8}` but the body and
  verifier use `B=2^{20000}`. Corrected ledger to `B=2^{20000}`.
- **R-W4-2 (dangling name / clarity):** replaced undefined "Lemma UNIT" label
  with an explicit count-gcd/primitivity statement and kept the Eulerian
  uniqueness argument as the C_506(L) singleton-fibre justification; also
  changed "at most" to "exactly" (given `p,q>=L`) and fixed loop vertex labels
  to `A^{L-1},C^{L-1}`.
- **R-W4-3 (verifier exactness/coverage):** made R2 and beta-lower checks exact
  integer arithmetic (avoids float rounding on 20000-bit integers), added regime
  sanity checks (`B` even, `B>L`, lengths, `p,q,p',q' >= L`), checked both S
  and g beta lower bounds, and checked g-side count gcd. Mutation guard remains
  (`G0` perturbation caught).
- **R-W4-4 (R2 text inequality):** the note wrote
  `L ((B-1)(B-3)/B^2)^2 > L > 5.5e8`, but the middle factor is < 1 so the
  product is slightly less than L (though still >> 5.5e8). Rewrote as
  `= L (1 - 4/B + 3/B^2)^2 > 5.5e8` with the B-huge justification.

## Verdict

**PASS with repairs** (R-W4-1..R-W4-4 applied). The mathematical claims that are
proved (spread-out-difference automatic for g0=1,k=1; candidate structural
identities; R2 arithmetic; general-k drift algebra consequence) are correct.
The candidate is properly labeled as parametric/partial: R1 and near-twin-ness
are not claimed, and no residual-membership or milestone-2 closure is claimed.
Scope lock (epsilon=1/20 only) is respected.

## Ledger

- **Question:** Is the witness4 note (`bl-neartwin-g01-witness4-506.md`,
  `verify_506_bl_neartwin_g01_witness4.py`, commit e2015646) mathematically
  correct, non-overclaiming, and consistent with the merged near-twin notes?
- **Result:** PASS with repairs R-W4-1..R-W4-4. Spread-out-difference argument
  proved; candidate structural/R2/R3-beta checks correct; g0>=2 drift algebra
  consequence correct but weaker than R2; no closure/near-twin/R1 claim.
- **Epistemic class:** audit (proved-check + numerical/exact-arithmetic check
  review). No new theorem; no closure.
- **Assumptions:** scope lock in `joint-input-linear-goal-506.md` (epsilon=1/20,
  B>L>=2, singleton own-length L-spectrum fibre, unknown h, near-twin regime).
- **Evidence:** verifier `OK`; `--mutate` -> `MUTATION FAIL` (exit 1);
  `python3 scripts/check-research-docs.py` passes; manual algebra review.
- **Failed approaches:** none (audit packet).
- **Recommended next packet:** for the two-block candidate, attempt to compute
  or bound `D_B(q_S,q_g)` (or prove near-twin-ness fails) under the exact
  clean L-window laws at the chosen B,L; keep R1/near-twin status explicit.
- **Branch / commit:** `research/506-s51-bl-neartwin-g01-witness4-audit-20261229`
  @ (this commit), based on `e2015646`.
