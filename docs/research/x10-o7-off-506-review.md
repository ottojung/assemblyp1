# Independent audit: x10-o7-off-506 (O7/E27 `W_r(g)`-neighborhood projection obstruction)

Status: **independent audit note.** Session 50, 2026-12-23.
Branch: `research/506-s50-o7offaudit-20261223` (based on
`origin/research/506-s50-o7off-20261223` at
`4a9df5ed175611372ff48a5e97d27c5a848a780d`, with `origin/optimal-noisy`
merged in first at `ba9e07c2`; the target commit touches only the note and
its verifier, so the merge had no gap-map conflict and both sides are
kept).

Target (read from scratch; I did not write it):
- [x10-o7-off-506.md](x10-o7-off-506.md)
- [verify_506_x10_o7_off.py](verify_506_x10_o7_off.py)

Scope lock (read): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon=1/20`, primitive circular
singleton own-length-`L`-spectrum fibre truths, unknown `h,B`, common `L`,
`n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`,
worst-case word-RAM `O(nL)` for `n>=1`).

References read (repaired/audited forms on `origin/optimal-noisy`/merged
branch): the O7/E27 gap-map entry [m2-gap-map-506.md](m2-gap-map-506.md)
(E27 block and O7 entry; lines 6619ff.);
[x10-o7-proj-506.md](x10-o7-proj-506.md) and
[x10-o7-proj-506-review.md](x10-o7-proj-506-review.md) (R-O7PR-1);
[x10-o7-sep-506.md](x10-o7-sep-506.md) and
[x10-o7-sep-506-review.md](x10-o7-sep-506-review.md) (R-O7SEP-1..4, Lemma
Z-1, Theorem ZC); [x10-o7-widthl-506.md](x10-o7-widthl-506.md) and
[x10-o7-widthl-506-review.md](x10-o7-widthl-506-review.md);
[composition3-promise-506.md](composition3-promise-506.md) (Definition P/V)
and [shared-verify-composition-506.md](shared-verify-composition-506.md).

Independent audit verifier (new, stdlib only, no shared code with the
target verifier): [verify_506_x10_o7_off_audit.py](verify_506_x10_o7_off_audit.py).
It uses exact integers and `Fraction`s only (no floating point anywhere),
and independently recomputes: the ZC parameter pins; the Hamming-ball
volume against brute force for `L<=4` and alphabet sizes 2,3,4; the exact
small-mass boundary `r=131` at `C_0=1` and `r=126` at `C_0=10^12`, plus
the equivalence of the integer form with the `(19/20)^L` fraction form;
Lemma 1 on exact grids; Lemma Z-1 by full enumeration of `q_x` from `K`
and `p_x` at `L=1,2,3` (`q_x(w) <= (19/20)^L`, `sum_w q_x(w) = 1`, the
`rho_g` bound); `W_0(g)=T(g)`, `T(g) < W_1(g) <= W_k(g) = universe`, the
union-of-balls identity and a `T(g)`-count vs `W_1`-count projection
witness; and Theorem 1's mechanism on a toy sample space by enumerating
every `W`-projection rule with acceptance levels `{0,1/2,1}`, checking the
deterministic/randomized lower bounds and `a0*=pG/(pS+pG)` tightness
exactly. Run: `OK (x10-o7-off-506 audit, 168 checks)`, about 0.07 s, a few
MB.

Target verifier rerun (before repairs):
- `python3 docs/research/verify_506_x10_o7_off.py` -> `OK (x10-o7-off-506, 41 checks)`
- `python3 docs/research/verify_506_x10_o7_off.py --mutate` -> `OK (x10-o7-off-506, 49 checks, mutations included)`

After the repairs below:
- `python3 docs/research/verify_506_x10_o7_off.py` -> `OK (x10-o7-off-506, 61 checks)`
- `python3 docs/research/verify_506_x10_o7_off.py --mutate` -> `OK (x10-o7-off-506, 70 checks, mutations included)`

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Main claim: `W_r(g)`-neighborhood/off-support obstruction on the ZC family, correctly stated and scoped; not a retry of BTAG/SEP/fixed-order/sub-`L`/8/`T(g)`-projection-only | **PASS** |
| 2 | Uses ZC/proj/sep facts within audited scope; no full O7 closure claimed | **PASS** |
| 3 | Recommendation (non-`W_r(g)`-projection / large-mass off-neighborhood statistic) is honest | **PASS** |
| 4 | O7/E27 remains OPEN; exactly `epsilon=1/20`; no new axiom/sorry/admit | **PASS** |
| 5 | Verifier: pinned/non-vacuous; independent audit verifier provided | **PASS with repairs** (R-O7OF-1--R-O7OF-3) |

AUDIT-STATUS: <<Independent audit `o7offaudit-20261223` ([x10-o7-off-506-review.md](x10-o7-off-506-review.md) §0): overall **PASS with repairs** (R-O7OF-1--R-O7OF-4 verifier/bookkeeping only; no target-math change; O7 remains **OPEN**, E27 keeps its label). Target verifier rerun `OK (x10-o7-off-506, 61 checks)` and `--mutate` `OK (x10-o7-off-506, 70 checks, mutations included)` after the repairs; independent verifier [verify_506_x10_o7_off_audit.py](verify_506_x10_o7_off_audit.py) `OK (x10-o7-off-506 audit, 168 checks)` (stdlib only, no shared code). Theorem 1, Lemma 2 and Corollary 1 are correct and stay within the audited ZC/Z1/(PV) scope; the `W_r(g)` class is a genuine superset of the audited `T(g)`-projection class, and no projection-free certificate is claimed.>>

## 1. Item 1: the main claim

**PASS.** I re-derived the chain from scratch.

- Definition 1 is the standard Hamming `r`-neighborhood
  `W_r(g) = {w : exists v in T(g), d_H(w,v) <= r}` and
  `W_r(g)`-projection means acceptance depends on the sample only through
  `(N_w(Y))_{w in W_r(g)}` and `n` plus fixed candidate data. `W_0(g) =
  T(g)`, so it contains the audited `T(g)`-projection class; for `r>=1` it
  strictly contains it (my verifier checks `T(g) < W_1(g)` and the
  union-of-balls identity on tiny instances, and exhibits two samples with
  equal `T(g)` counts and different `W_1` counts, so it is genuinely
  non-`T(g)`-projection).
- Lemma 1: the indicators `1[Y_i in W]` are iid Bernoulli(`mu_P(W)`), so
  `P[E0] = (1-mu)^n >= 1-n*mu` by Bernoulli's inequality. Correct (exact
  grid checks in my verifier).
- Theorem 1: on `E0(W_r(g))` the projected count vector is identically
  zero, so any `W_r(g)`-projection rule has a constant acceptance `a0` on
  that event; `A_S >= a0 pS`, `R_g >= (1-a0) pG`; the deterministic case
  gives `max >= max(pS,pG) >= min(pS,pG)` and the randomized case
  `min_{a0} max(a0 pS, (1-a0) pG) = pS pG/(pS+pG)` at
  `a0 = pG/(pS+pG)` (with the `0` convention when `pS+pG = 0`). I checked
  this exactly on a toy sample space by enumerating all `W`-projection
  rules with acceptance levels `{0,1/2,1}`: every rule satisfies the
  bound, the deterministic minimum is exactly `min(pS,pG)`, and the
  candidate `a0*` attains the formula. At `pS,pG >= 3/4` the bounds
  `3/4` / `3/8` both exceed `1/4`, so simultaneous error `<= 1/4` is
  impossible.
- Lemma 2: `W_r(g)` is a union of `|T(g)|` balls of `V_L(r)` words each,
  and `q_x(w) <= (19/20)^L` is (Z1); `|T(g)| <= |g|`. Correct. The bound
  is deliberately loose (for the ZC `g` it is far above the true
  `mu_x`), but it is what the threshold needs.
- Corollary 1: applies Lemma 2 to both `x in {S,g}` and the ZC condition
  `n*m*(19/20)^L <= 1/4` (which is `n*m*V_L(r)*(19/20)^L <= 1/4` at
  `r=0`); the scope/budget membership `n = C_0 4 m^4 (m+3) >= C_0 N*(B,L,1/8)`
  is (ZC) via Lemma Upoly. Correct.

I recomputed the exact threshold inequalities as integers
(`4 n m V_L(r) 19^L <= 20^L`): at `C_0=1` the last passing `r` is
`131` (relative margin about `10^-0.61`) and `r=132` fails (about
`10^2.03`); at `C_0=10^12` the last passing `r` is `126` (about
`10^-1.86`) and `127` fails (about `10^0.80`). So the note's `r<=131`
at `C_0=1` is sharp, and its `r<=10` at `C_0<=10^12` is true but very
conservative (the exact boundary is `126`; recorded as R-O7OF-2). `n` is
linear in `C_0`, so `C_0=10^12` is the worst case.

Not a retry: `W_r` is not a `T(g)`-projection, not an order-`r`/FO-R profile,
not a `sub-L/8` family, not `BTAG` or `SEP`; it is the natural Hamming
neighborhood superset of the merged o7-proj class. The mechanism (zero
event) is the same as o7-proj's, which the note says explicitly; the new
content is the class enlargement and the ball-volume bound.

## 2. Item 2: use of ZC/proj/sep facts, no O7 closure

**PASS.** The ZC family is used exactly as audited in x10-o7-sep
(`L=19362`, `m=2L+12`, `B=m`, `n=C_0 4 m^4 (m+3)`, `u=3`,
`S=A^{L+5}C`, `g=A^{L+12}C A^{L-2}C`, `h=L+6 <= B`, `S,g in C_506(L)`,
`g` not a rotation of `S`); I rechecked `h <= B`, `m >= L` and the `n`
formula. (Z1) is Lemma Z-1 of x10-o7-sep (audited R-O7SEP-1..4), (PROJ)
is the audited o7-proj Theorem 1, and the pairwise reading of
`(P-complete)`/`(P-sound)` is the (PV) interface used identically in the
audited o7-proj note. No new claim is made about `(O3)`, Lemma W,
`(H-cov)`, `(6.1)`, the pair form, or O7 as a whole: Section 5 and the
ledger say so explicitly.

## 3. Item 3: recommendation

**PASS.** The boundary lemma is a correct necessary condition (the
contrapositive of Corollary 1): a certificate that works on the ZC
benchmark cannot be `W_r(g)`-projection in the small-mass regime, so it
must use information outside `W_r(g)` or a statistic that is not a
fixed-neighborhood projection. The note explicitly says this is not
shown sufficient, that no certificate is constructed, and that O7/E27
stay open. The phrase "large-mass set" is heuristic but correct in
direction (the zero-event argument needs `n*mu` to be small; if the set
has large mass the obstruction does not apply).

## 4. Item 4: O7/E27, epsilon, axioms

**PASS.** O7/E27 are stated OPEN in the Result, Section 4, Section 5 and
the ledger; exactly `epsilon=1/20` is stated in the scope paragraph;
the note contains no Lean, and no `axiom`, `sorry` or `admit` (the target
commit touches only the note and the verifier).

## 5. Item 5: verifiers

**PASS with repairs.** The target verifier reruns as stated (41 / 49
before repairs) and its log-form decisions are numerically safe (the
smallest margin away from the boundary is `~10^-0.61` in relative terms;
at the boundary the decision is pinned exactly by my integer recomputation).
But several checks were vacuous or did not test what their names say:

1. The "Lemma Z-1 sanity" checks compared hardcoded constants
   (`Fraction(19,20) <= Fraction(19,20)`, `(1/60)^2 <= (19/20)^2`, ...) and
   never computed `q_x` from `K` and `p_x`. The one non-trivial pair
   `(19/20)^2 <= (19/20)^2` is an equality.
2. The minmax algebra was only checked at `pS = pG = 3/4`, where the
   minimum and the maximum of `a0*pS` and `(1-a0)*pG` coincide; a verifier
   that swapped `min` and `max` would still pass.
3. `ok("W_0 is T(g) case", 0 == 0)` is vacuous, and no check exhibited the
   `W_1`-vs-`T(g)` projection distinction.
4. The `C_0=1` threshold was only bracketed to `[125,140]`, not pinned to
   the claimed `131`.
5. "Mutation" checks 5 and 6 (`3/4 > 1/4`, `3/8 > 1/4`) are arithmetic
   facts, not mutations; the mutations never varied the ball-volume
   exponent or the `m` factor.

The independent audit verifier above closes all five points with
independent exact code (168 checks).

## 6. Repairs

- **R-O7OF-1 (verifier).** Replaced the hardcoded Z-1 comparisons by
  exact computations of `q_x(w)` from the channel matrix `K` and the
  circular window spectrum `p_x` (`L=1,2`, including a non-degenerate
  spectrum), added asymmetric (`pS != pG`) minmax pins, replaced the
  vacuous `W_0` check by a real `W_0(g)=T(g)` / `W_1` semantics check
  with a `T(g)`-count vs `W_1`-count projection witness.
- **R-O7OF-2 (verifier + note §3).** Added exact integer pins of the
  thresholds (`131` at `C_0=1`, `126` at `C_0=10^12`, `r=0` equals ZC
  condition (2)); the note's threshold paragraph now says that the exact
  `C_0=10^12` boundary is `126`, so its `r<=10` is conservative.
- **R-O7OF-3 (verifier).** Replaced the two non-mutations by
  factor-sensitivity mutations (ball-volume exponent `3` vs `4`, the `m`
  factor) and an exact-vs-log agreement pin at `r=131,132`.
- **R-O7OF-4 (note bookkeeping).** Updated the verifier counts in the
  note (41 -> 61, 49 -> 70, 8 -> 9 mutation checks), the status line and
  the ledger, which now point to this review. No mathematical statement
  of the note was changed.

## 7. Gap-map / docs checks

- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK: 1653 gap-map checks passed`.
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## 8. Scope / epistemic boundary

The audited result is a boundary/obstruction for Hamming-neighborhood
projection certificates on the audited ZC family at the scope-lock
benchmark, at exactly `epsilon=1/20`. It is not a certificate, not a lower
bound for O7, and does not close O7/E27 or milestone 2; it says nothing
about noise rates other than `1/20`.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-O7OF-1--R-O7OF-4: verifier/bookkeeping only; no target-math change). O7/E27 remain OPEN.**
