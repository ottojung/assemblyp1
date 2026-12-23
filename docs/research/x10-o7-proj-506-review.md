# Independent audit: x10-o7-proj-506 (O7 T(g)-projection obstruction)

Status: **independent audit note.** Session 50, 2026-12-23.
Branch: `research/506-s50-o7projaudit-20261223` (based on
`origin/research/506-s50-o7proj-20261223` at `9a0d2d8d651533ec65edb3d59312e34378bccfd2`,
with `origin/optimal-noisy` merged in first; merge kept both sides of the
gap-map entry).

Target (read from scratch; I did not write it):
- [x10-o7-proj-506.md](x10-o7-proj-506.md)
- [verify_506_x10_o7_proj.py](verify_506_x10_o7_proj.py)

Scope lock (read): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon=1/20`, primitive circular
singleton own-length-`L`-spectrum fibre truths, unknown `h,B`, common `L`,
`n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`,
worst-case word-RAM `O(nL)` for `n>=1`).

References read (repaired/audited forms on `origin/optimal-noisy`/merged
branch): O7/E27 gap-map entry [m2-gap-map-506.md](m2-gap-map-506.md)
(lines 477-505, 6612-6735 context); [x10-o7-sep-506.md](x10-o7-sep-506.md)
and [x10-o7-sep-506-review.md](x10-o7-sep-506-review.md)
(R-O7SEP-1..4); [x10-o7-widthl-506.md](x10-o7-widthl-506.md) and
[x10-o7-widthl-506-review.md](x10-o7-widthl-506-review.md);
[b-gt-l-width9-506.md](b-gt-l-width9-506.md) (context);
[composition3-promise-506.md](composition3-promise-506.md) and
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(Definition P/V / composition interface context). The BTAG note is not
imported (as the target states); only SEP/ZC facts restated/audited in
`x10-o7-sep` are used.

Independent audit verifier (new, stdlib only, no shared code with the
target verifier): [verify_506_x10_o7_proj_audit.py](verify_506_x10_o7_proj_audit.py).
It independently recomputes ZC threshold conditions (1)-(3), the exact
`L=19362` margins, the least-feasible-`L` scan for `C_0=1`, the
`n*m*(19/20)^L <= 1/4` zero-event bound, the deterministic/randomized
T(g)-projection tradeoff algebra by exhaustive 4-rule enumeration plus
minmax check, small exact Lemma-Z1 sanity instances (`q_x(w) <= (19/20)^L`,
`rho_g <= |T(g)|(19/20)^L <= m*(19/20)^L`) by direct finite computation,
BTAG zero-event band arithmetic, and projection-semantics identity cases.
Run: `OK (x10-o7-proj-506 audit, 756 checks)` (default, <1 s).

Target verifier rerun:
- `python3 docs/research/verify_506_x10_o7_proj.py` -> `OK (x10-o7-proj-506, 29 checks)`
- `python3 docs/research/verify_506_x10_o7_proj.py --mutate` -> `OK (x10-o7-proj-506, 37 checks, mutations included)`

## Verdicts

1. **Main claim (T(g)-projection obstruction on ZC family / class consequence): PASS.**
   Definition 1 (T(g)-projection verifier, dependence only on
   `(pi_{T(g)}(Y), n)` plus fixed candidate/certificate data) is clear and
   matches the stated class (support-count/Bernstein/KL/likelihood tests on
   `T(g)`, BTAG; excludes off-`T(g)`/full-space rules not reducible to
   `T(g)` counts). Lemma 1 is correct: iid Bernoulli(`mu_P`) indicators give
   `Pr[E0]=(1-mu_P)^n >= 1-n*mu_P` for `mu_P in [0,1]`. Theorem 1 is
   correct: on `E0(g)` the count vector is identically zero, so the
   acceptance probability is a constant `a0 in [0,1]`; this yields
   `A_S >= a0*Pr_S[E0]` and `R_g >= (1-a0)*Pr_g[E0]`; the deterministic
   case gives `max >= min(Pr_S[E0],Pr_g[E0])`; the randomized minmax gives
   `pS*pG/(pS+pG)` at `a0=pG/(pS+pG)` (with the stated `0` convention). The
   numeric consequence at `pS,pG >= 3/4` is `>=3/4` deterministic and
   `>=3/8` randomized, which rules out simultaneous error `<=1/4`.
   Corollary 2 correctly applies imported audited (Z1)
   (`mu_S,rho_g <= m*(19/20)^L`) and (ZC) condition (2)
   (`n*m*(19/20)^L <= 1/4`, `L=19362`, `C_0<=10^12`) and cites (ZC) for
   scope/budget membership (`n = C_0*4*m^4*(m+3) >= C_0*N*(B,L,1/8)`).
   Corollary 3 is the immediate contrapositive. Remark 1 correctly
   identifies BTAG as a T(g)-projection rule and recovers Theorem ZC as the
   `a0=1` branch. No claim is made for all projection-free certificates.

2. **ZC-family use / no retry of BTAG, SEP, fixed-order, sub-L/8: PASS.**
   The ZC family parameters and threshold are exactly the audited SEP/ZC
   ones (`S_L=A^{L+5}C`, `g_L=A^{L+12}C A^{L-2}C`, `m=2L+12`, `B=m`,
   `n=C_0*4*m^4*(m+3)`, `u=3`, `L=19362`, `C_0<=10^12`; existence of a
   sufficient `L` for every fixed `C_0` is carried from ZC, not
   overclaimed as `L=19362` for all `C_0`). The note imports only audited
   Z1/ZC/(PV) facts and does not rerun BTAG/SEP/fixed-order/sub-L/8 as new
   routes; it gives a strictly stronger class obstruction over the same
   audited ZC family.

3. **"Projection-free" / "off-support / full-space aggregate statistic" recommendation honest; no solution claimed: PASS.**
   Section 4 and the ledger explicitly state that no projection-free
   certificate is constructed, off-`T(g)` information is necessary for this
   obstruction class but not shown sufficient, `(O3)` efficient off-`T(g)`
   evaluation is not resolved, and the next step is to prove either a
   separation lemma or a certified obstruction for a concrete non-`T(g)`-
   projection candidate. No working certificate is claimed.

4. **O7/E27 remain OPEN; no leaf/milestone upgrade; exactly `epsilon=1/20`; no new axiom/sorry/admit: PASS.**
   The note labels O7/E27 open throughout (Result 4, Section 4, Ledger),
   claims no closure/upgrade/milestone completion, states exactly
   `epsilon=1/20` in scope, and contains no Lean/axiom/sorry/admit. The
   gap-map E27 label remains OPEN.

5. **Verifier / independent audit verifier: PASS (minor note, no repair required).**
   Target verifier reruns as stated (`29` default, `37` with `--mutate`).
   Checks are pinned/non-vacuous for the finite claims: ZC condition (1)
   exact integer margins at `19361/19362`, conditions (2)-(3) log-form at
   `C_0=1,10^6,10^12`, least-feasible-`L` scan, zero-event bound identity,
   deterministic/randomized tradeoff exhaustive over the 4 zero/nonzero
   rules, BTAG zero-event band condition in log form, and
   same-`T(g)`-count/different-off-`T(g)` projection identity, plus 8
   mutation checks. The arithmetic margins are large (log margin far below
   `log(1/4)`), so float log comparison is safe here. Minor note (not a
   repair): `check_btag_is_tg_projection` contains an unused
   `Fraction(...).limit_denominator()` line and then uses float/log
   comparisons; it does not affect any pass/fail decision. The independent
   audit verifier above reproduces the finite claims with independent code
   and 756 exact/rational/log-bound checks.

## Repairs made in this audit

- **R-O7PR-1 (this review/gap-map only):** added this audit review and the
  independent verifier `verify_506_x10_o7_proj_audit.py`. No mathematical
  claim in the target note was changed. A further-delimitation / AUDIT-STATUS
  line is added to the O7/E27 gap-map entry below only as an audit record;
  O7/E27 remain OPEN.

## Gap-map / docs checks

- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK (gap map labels consistent, 125 checks)`.
- `python3 scripts/check-research-docs.py` -> `OK`.

## Scope / epistemic boundary

No theorem is promoted beyond its stated class. The result is a
boundary/obstruction for T(g)-projection certificates on the audited ZC
family at the scope-lock benchmark; it does not close O7/E27, does not give
a projection-free certificate, does not resolve `(O3)`, Lemma W in general,
`(H-cov)`, `(6.1)` for `L>=601`, the pair form, or milestone 2.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-O7PR-1: audit artifacts/gap-map audit status only; no target-math change). O7/E27 remain OPEN.**
