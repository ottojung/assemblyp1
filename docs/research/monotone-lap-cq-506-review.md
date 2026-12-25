# Independent audit: monotone-lap-cq-506.md (explicit C_Q for row 29 / R-V2-5)

**Date:** 2026-12-25
**Audit target:** `origin/research/506-s51-row29cq-20261225` at
`b46b42e574f9e41abdd9111e01bb52c6fd012ecb` (note
`docs/research/monotone-lap-cq-506.md`, verifier
`docs/research/verify_506_monotone_lap_cq.py`, and the R-MLC-1 amendment in
`docs/research/monotone-lap-certificate-506.md`). Read against
`origin/optimal-noisy` (which already contains the merged map-v2 review
recording R-V2-5) and the source monotone-lap note.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2 only; exactly `epsilon = 1/20`; length-blind; no general lower
bounds / no milestone-completion claim). This audit does not re-audit the
monotone-lap theorem itself except where C_Q enters its proof.

## Item 1 — Trace every place C_Q enters (algebra/constants/cases)

**Verdict: PASS with repair R-MLCQ-1 (sloppy intermediate implication; conclusion holds).**

Traced C_Q uses in the source proof
(`monotone-lap-certificate-506.md`, as amended by R-MLC-1):

- Sec. 1 / budget (1): `n >= C_Q h^4 t/L`. Definition only.
- Sec. 2: `U` is the largest integer with `C U^4 t <= nL`; therefore (1)
  implies `U >= h` by maximality. Correct.
- Sec. 2 / 3.1: `n >= C*h^4*t/L >= C*L^3*t >= 24*C >= 48` (uses `h>=L>=2`,
  `t>=3`), so `n>=4` and `n1=floor(n/2) >= n/3` (`(n-1)/2 >= n/3` for
  `n>=3`). Correct. `t <= nL/(C*h^4) <= n` because `h^4/L >= L^3 >= 8` and
  `C>=1`. Correct. `U>=h>=L` rules out the `U<L` fallback. Correct.
- Sec. 2 / 3.2: `D <= h^4/L` by (D), and (1)+`t>=3` gives
  `n >= 3*C*D >= 6*D`, so `D <= n/6 <= n/4`. Needs only `C>=2`; C_Q is much
  larger. Correct.
- Sec. 2 / 3.3 Bernstein guard: source needs
  `n1 >= 16384 * U^2 * V^L * a`, `a=t+2L+8`. Using `n1>=n/3` and
  `n >= C*U^4*t/L` (by U definition) gives `n1 >= C*U^4*t/(3L)`. The required
  condition is `C >= 49152 * L * V^L * a/(U^2*t)`. By (D) and `U>=h`,
  `V^L <= h^2/L^2 <= U^2/L^2`, hence `L*V^L/U^2 <= 1/L`. Also
  `a/t = 1 + (2L+8)/t <= (2L+11)/3` for `t>=3`. Therefore the bound is at most
  `49152*(2L+11)/(3L) = 16384*(2+11/L) <= 122880` (max at `L=2`), and the
  note's looser `a<=3Lt` chain gives `147456`. C_Q(Q) >= 1,600,000*K_Q >=
  16,000,000, so this is comfortably satisfied. Algebra checked independently
  (Fractions / exhaustive small-L scan). Correct.
- Sec. 5 / 3.4-3.5 short-pattern Chebyshev: `g=t+4 <= 7t/3` for `t>=3`.
  `n2=ceil(n/2)>=n/2`. With `n2>=2g`, `m=floor(n2/g) >= n2/(2g) >= n/(4g) >=
  3n/(28t)`. Combined with `n >= C*U^4*t/L` this gives
  `m >= 3*C*U^4/(28L)`. Variance bound
  `Var(Z) <= r^2*R^2/q + d^2/q^2 <= K_Q*d^2/L` with `r<=2Q`, `R=2^(2Q)`,
  `q=L-b>=L/2`, `d>=1`, `L>=2` is correctly derived (overlap count `r^2`,
  `r^2*R^2/q <= 8*Q^2*16^Q/L = (K_Q-2)/L <= (K_Q-2)*d^2/L`, and
  `d^2/q^2 <= 4*d^2/L^2 <= 2*d^2/L`). Chebyshev at error `d/(16U^2)` gives
  failure `<= 256*U^4*Var(Z)/(m*d^2) <= 256*K_Q*U^4/(L*m) <= 1/64` when
  `m >= 2^14*K_Q*U^4/L`. This needs `3*C/28 >= 16384*K_Q`, i.e.
  `C >= 458752*K_Q/3 = 152917.33...*K_Q`; `C_Q(Q)=160000*K_Q` suffices.
  Correct.
- Sec. 6 / 3.6 large-gap: `P(|mean-1/h|>=Delta/(4U^2)) <= 16*U^4*Var(F_{w0})/(m*Delta^2)
  <= 16*U^4*V^L/(m*Delta^2) <= 16*U^4/(m*L)` using (E) `Delta^2 >= L*V^L`;
  `<=1/64` when `m >= 1024*U^4/L`, which needs `C >= 28672/3`, weaker than
  3.5. Correct.
- Case (A): no fine stage; only 3.1-3.3. Correct.
- Case (B): common-multiple pattern has degree `r=2` (effective Q=1) and the
  fixed `C_Q(Q)` is monotone/sufficient. Correct.
- Case (C): `J<=Q`, `r<=2J<=2Q`, span `b<=L/2`, so K_Q applies. Correct.
- Case (E): uses the large-gap branch, covered by 3.6. Correct.

**R-MLCQ-1 (minor, proof hygiene, fixed in this audit branch).** In 3.4 the
note wrote "`n >= 24*C` implies `n >= 4g = 4(t+4)`, hence `n2 >= 2g`".
This is not a valid implication as stated (`n>=24*C` alone does not bound `t`;
`t` can be as large as `nL/(C*h^4)`). The conclusion is nevertheless true:
from (1), `n >= C*h^4*t/L >= C*L^3*t >= 8*C*t`, and for `C>=2`, `t>=3`,
`8*C*t >= 4t+16 = 4g` (equivalently `t(2C-1) >= 4`). The repair is to
derive `n>=4g` from (1) and `C>=2` directly.

## Item 2 — Honesty about what is proved vs numerical/representative checking

**Verdict: PASS.**

The note states "proved bound / audit repair note" and "explicit sufficient
bound, not a claimed optimum" (§2/§4/§7). The derivation is analytic
(inequalities over reals/integers with the stated hypotheses). The verifier
is described as checking inequalities and representative admissible instances;
it is not presented as the proof of the unbounded claim. The note explicitly
keeps the monotone-lap theorem's own scope limits ("No claim that the
monotone-lap subclass is widened. No milestone 2 completion claim. No Lean
formalization claim.") and leaves the mathematical subclass/open-regime status
to the source note. No numerical check is promoted to a proof.

## Item 3 — Rerun verifier; mutation; adequacy

**Verdict: PASS.**

Commands rerun on the audit branch (which contains the target commit's files):

- `python3 -I docs/research/verify_506_monotone_lap_cq.py` → `OK` (exit 0).
- `python3 -I docs/research/verify_506_monotone_lap_cq.py --mutate` → fails
  with `AssertionError` in `check_chebyshev_guard` (`CQ >= needed`), exit 1.

Runtime is well under a second.

Adequacy: the script checks the Bernstein floor (`C>=122880` / loose
`147456`), the Chebyshev bound `3*C/28 >= 16384*K_Q` and the weaker Sec. 6
bound, small guards (`D<=n/4` via `n>=4g`, `n2>=2g`, `n>=4`, `t<=n`), the
`a<=3Lt` inequality, `V` sanity, the event-count inequality, Q-monotonicity,
and representative admissible instances (exact `U` maximality, `V^L` rational
Bernstein/Chebyshev guards, `D<=n/4`) for `Q in {1,2,4,8}` and several
`(L,h,t)`. The mutation drops the `K_Q` factor (`C_Q_mutated=160000`) and is
caught by the Chebyshev check (for Q=1, need ~19,879,253 but mutation gives
160,000); the Bernstein floor alone would not catch this mutation, which is
acceptable because the Chebyshev check does. Independent spot-check
(Fractions, direct reconstruction of U and all guards over small admissible
cases) also passed (`independent spot check OK`).

Non-blocking note (not a repair): the script's `check_bernstein_guard` name
suggests a direct guard check but it only checks the C floor formula; the
representative-instance block does check the actual Bernstein inequality.

## Item 4 — Scope/labels

**Verdict: PASS.**

The CQ note is labelled "proved bound / audit repair note (R-MLC-1)" and
contains explicit non-claims (not optimal, no subclass widening, no milestone
2 completion, no Lean formalization). The source note retains its original
status ("independently audited analytical result...", two independent audits,
PASS within stated scope) and adds only an R-MLC-1 repair note; no milestone 2
claim or overclaim is introduced. The diff to the source note is limited to
the C_Q quantification. The result is consistent with R-V2-5's narrow
request (quantify row 29's read constant).

## Fixes applied in this audit branch

- **R-MLCQ-1** (applied): fixed the 3.4 implication in
  `docs/research/monotone-lap-cq-506.md` to derive `n>=4g` from
  `n >= C*h^4*t/L >= 8*C*t` and `C>=2,t>=3`, rather than from `n>=24*C`.

No other statement was changed.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-MLCQ-1 applied; R-V2-5 narrowed by an explicit sufficient C_Q formula, verifier/mutation/independent spot-check pass, scope preserved).**
