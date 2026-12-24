# Independent audit: x10-o7-selfnormfix-506 (repair of the O7 self-normalized B=L constant)

Status: **independent audit note.** Session 51, 2026-12-24. Branch
`research/506-s51-o7selfnormfixaudit-20261224`, based on
`origin/research/506-s50-o7selfnormfix-20261223` at
`ac4c2494acbe9a1d3fe82d115dca1c3f28c373e7`; `origin/optimal-noisy` at
`edd4133865c32b133bfb11dc89b8812da30e6f2f` was merged first (already up to
date). The audit reads the target note/verifier from scratch; no target claim
was assumed.

Target:

- [x10-o7-selfnormfix-506.md](x10-o7-selfnormfix-506.md)
- [verify_506_x10_o7_selfnormfix.py](verify_506_x10_o7_selfnormfix.py)

Scope lock (read): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon = 1/20`, primitive circular
singleton own-length-`L`-spectrum fibre truths, unknown `h,B`, common `L`,
`n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`).

References read (repaired/audited forms, on `origin/optimal-noisy`): the O7/E27
entry of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-variance-506.md](x10-o7-variance-506.md) /
[x10-o7-variance-506-review.md](x10-o7-variance-506-review.md) (R-O7VA-1..7);
[x10-o7-klbound-506.md](x10-o7-klbound-506.md) /
[x10-o7-klbound-506-review.md](x10-o7-klbound-506-review.md) (R-O7KL-1..4);
[x10-o7-combined-506.md](x10-o7-combined-506.md) /
[x10-o7-combined-506-review.md](x10-o7-combined-506-review.md) (R-O7CO-1..4);
[x10-o7-interior-506.md](x10-o7-interior-506.md) /
[x10-o7-interior-506-review.md](x10-o7-interior-506-review.md);
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(Definition V, `C_BL = 3 x 10^14`, `c_ = 10^-8`);
[composition3-promise-506.md](composition3-promise-506.md) §3.2. The unmerged
selfnorm audit is read from
`origin/research/506-s50-o7selfnormaudit-20261223` (branch only, not merged):
`x10-o7-selfnorm-506-review.md` (on that audit branch) and
`x10-o7-selfnorm-506.md` (on that audit branch) (R-O7SN-1..3 context only; no
unmerged claim relied on without re-derivation).

Independent audit verifier (new, stdlib only, no shared code with the target):
[verify_506_x10_o7_selfnormfix_audit.py](verify_506_x10_o7_selfnormfix_audit.py).
Exact `Fraction`/integer arithmetic only (no floats in any decision). It
recomputes `a,c_0,kappa,lambda,R0,G2,G3`, the exact pins `b,v*` by equality,
the triple variances `s_{AAA},s_{AAC},s_{ACG},s_{CGA},s_{GAA}` and `S4`, the
cyclic Doob martingale local identities (`E[d_j|F_{j-1}]=0`, `|d_j|<=b`,
`v_j in [0,v*]`, `E V = 2aL+c_0`) for `L=4..24` and every rotation, the
`sum d_j=z-a` identity by full read enumeration for `L=4..6`, the sigma match
`sum Var(v_j(Y_{j-1})) = sum_{triples} s_T` for `L=4..8`, the Holder/psi
identities, the KL pins and the fixed-alpha Popoviciu audit grid, and ZC mean
blindness at `L=3,4,5`. Run: `OK (x10-o7-selfnormfix-506 audit, 163972 checks,
10 mutations)` (about 0.5 s, peak RSS ~498 MB under a 1.5 GB cap).

Target verifier rerun:
`python3 docs/research/verify_506_x10_o7_selfnormfix.py` ->
`OK (x10-o7-selfnormfix-506, 33015 checks)` (2m22s);
`--mutate` -> `OK (x10-o7-selfnormfix-506, 33024 checks, 9 mutations included)`
(2m23s). The note's header/ledger state `9637/9647`; the actual printed counts
are `33015/33024` (R-O7SNF-1, bookkeeping only).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Repaired psi/Bernstein exponent; range of s; liminf L KL >= a/2 without invalid substitution | **PASS** |
| 2 | Holder family theta=s/alpha, alpha=1-eps_L, eps_L->0, eps_L*L^2->infinity; uniformity/interchange; liminf L KL >= a | **PASS** |
| 3 | Exact linear variance proxy replacing Popoviciu; correctness/applicability/improvement | **PASS** |
| 4 | Pins 2400/2770/2800 at 10^4/10^5/10^6; old 2200 at 10^4 / 2780 at 10^5; non-vacuous | **PASS** |
| 5 | Scope/honesty: antipodal unchanged; O7/E27 OPEN; no closure; epsilon=1/20; no axiom/sorry/admit; imports audited; unmerged audit cited by branch only | **PASS with repairs** (R-O7SNF-1,R-O7SNF-2 bookkeeping) |
| 6 | Verifier rerun and independent audit verifier with semantic mutations | **PASS** (R-O7SNF-1 count mismatch recorded) |

## 1. Item 1: psi/Bernstein exponent

**PASS.** Lemma 4.1 uses Bernstein's exponential mgf for a martingale
increment with `|d_j| <= b` and conditional variance `v_j`:
`E[e^{theta d_j}|F_{j-1}] <= exp(kappa_theta v_j)`,
`kappa_theta = theta^2/(2(1-|theta|b/3))`, valid for `|theta|b < 3`. This is
the standard Bernstein/Freedman form and is correctly applied (the
supermartingale is `exp(theta S_j - kappa_theta V_j)`). At the parameter
actually used in the Cauchy-Schwarz step, `t=2s`, the exponent is
`2 psi(s) = kappa_{2s} = (2s)^2/(2(1-2bs/3))`, i.e.
`psi(s)=s^2/(1-2bs/3)`. The old invalid substitution `psi=kappa_s` is not used;
the note and target verifier both pin `kappa_{2s}=2psi` and `kappa_s!=psi`.

For fixed `alpha=1/2` (Corollary 5.1), `theta=2s`, `s=c/L`, the range condition
is `2b c/L < 3` and `2 psi(s) v* < 3`, which hold for large `L` (and for the
pinned values). Substituting into Theorem 4.2 gives
`L*KL >= 2ac - 2ac^2 + o(1)` and `sup_c (2ac-2ac^2)=a/2=1413.8286159...` at
`c=1/2`. This matches R-O7SN-1's repaired constant and is independently
recomputed (the fixed-alpha Popoviciu grid gives ~1225.45, 1394.51, 1411.89 at
`L=10^4,10^5,10^6`, reproducing the audit).

## 2. Item 2: Holder family

**PASS.** The generalized Holder step is algebraically correct: with
`0<alpha<1`, `theta=s/alpha`, `beta=alpha*kappa_theta/(1-alpha)`,
`e^{sS}=(e^{theta S-kappa_theta V})^alpha (e^{beta V})^{1-alpha}` because
`alpha*theta=s` and `-alpha*kappa_theta+(1-alpha)*beta=0`. The two hypotheses
are `|theta|b<3` and `beta*v*<3`.

For fixed `c>0`, `s=c/L`, `alpha=1-eps_L`, `eps_L->0`, `eps_L*L^2->infinity`:
`theta = c/((1-eps_L)L) ~ c/L`, so `|theta|b<3` for large `L`. Also
`kappa_theta = c^2/(2(1-eps_L)^2 L^2 (1-bc/(3(1-eps_L)L))) = O(1/L^2)`, hence
`beta = alpha*kappa_theta/(1-alpha) = O(1/(eps_L L^2)) -> 0` and `beta*v*<3`
for large `L`. The three terms in Theorem 4.2 scale as
`L*alpha*kappa_theta*(2aL+c_0) = a*c^2*(1+O(eps_L)+O(1/L))`,
`L*alpha*kappa_theta*v* = O(1/L)`, and
`L*alpha^2*kappa_theta^2*sigma'^2/(2(1-alpha)(1-beta*v*/3)) = O(1/(eps_L*L^2))`.
All error terms are explicit and vanish under the stated condition
`eps_L->0`, `eps_L*L^2->infinity`; no hidden interchange is used. An explicit
admissible sequence is `eps_L=L^{-1/2}` (also used by the note). Therefore
`liminf_L L*KL(q_x||q_g) >= 2ac-a*c^2` for every fixed `c>0`, and taking the
fixed-parameter supremum gives `a=2827.6572319688107...` at `c=1`.

Uniformity in `i`: `E V = 2aL+c_0` is uniform in the rotation (imported audited
o7variance Lemma 2.2 / o7klbound mean identity context; rechecked locally by
the audit verifier for `L=4..24`, every rotation). The sigma bound
`sigma'^2 <= (L-4)s_{AAA}+S_4` is uniform because it sums over all cyclic
triples of the rotated window (dropping two nonnegative triple variances), so
it does not depend on which two are cut. The mgf/Laplace/Bennett/Holder steps
are pointwise in the distribution and use only these uniform bounds.

No factor-2 slip: the coefficient is `2a*c - a*c^2` (not `2a*c - 2a*c^2`); the
maximum is `a` (not `a/2`). This is the intended repair of R-O7SN-1.

## 3. Item 3: exact linear variance proxy

**PASS.** `W' = sum_{j=1}^{L-2}(v_j(Y_{j-1})-E v_j)` is a sum of independent
centered variables (distinct `Y_{j-1}`), each in an interval of length `<=v*`
(and `|w_last|<=v*`, `v_0` constant). Bennett's mgf bound applies with the
exact variance `sigma'^2 = sum_{j=1}^{L-2} Var(v_j(Y_{j-1}))`.

The exact computation uses the local triple variance `s_T = Var(v_j(Y_{j-1}))`
for cyclic triple `T=(U_{j-1},U_j,U_{j+1})`; this depends only on `T`. The
cyclic triple multiset of `x=A^{L-2}CG` is `AAA` (`L-4` times), `AAC,ACG,CGA,GAA`
once each. The `L-2` middle positions cover all cyclic triples except the two
adjacent to the cut, hence `sigma'^2 <= (L-4)s_{AAA}+S_4` (an upper bound;
equality would require knowing the cut). The values are pinned exactly:
`s_{AAA}=2797791541765341184/3125131875`, `s_{AAC}=117652131820506185728/140630934375`,
`s_{ACG}=6670119337860566701309952/1803591733359375`,
`s_{CGA}=207271033971343603007488/24047889778125`,
`s_{GAA}=95740392677926764544/106879510125`, matching the note.

The improvement over Popoviciu `(L-2)v*^2/4` is large: `v*^2/4 = 61228934890.7...`
per term versus `s_{AAA}=895255513.58...` (about 68.4x at leading term). The
audit verifier checks the formula match at `L=4..8` and the Popoviciu
comparison.

## 4. Item 4: pins

**PASS.** Independently recomputed from Theorem 4.2 with
`sigma'^2=(L-4)s_{AAA}+S_4`:
`L=10^4, c=804/1000, eps=16/1000` gives `L*KL >= 2414.31... >= 2400`;
`L=10^5, c=976/1000, eps=2/1000` gives `>= 2778.91... >= 2770`;
`L=10^6, c=997/1000, eps=1/2000` gives `>= 2822.17... >= 2800`.

Old pins under the fixed-alpha (`alpha=1/2`) Popoviciu-sigma `c=k/200` grid:
max is ~1225.45 at `10^4` and ~1394.51 at `10^5` (and ~1411.89 at `10^6`),
reproducing the selfnorm audit. Therefore `2200` at `10^4` and `2780` at
`10^5` fail for that method. With the repaired Holder-family/exact-sigma bound,
`2200` at `10^4` is recovered (2414.31), but `2780` at `10^5` is not (grid max
value 2778.92 < 2780); the note states this correctly and pins `2770` instead.
All pinned claims are non-vacuous (strict rational inequalities hold).

## 5. Item 5: scope and honesty

**PASS with repairs (bookkeeping only).** The note keeps the antipodal theorem
unchanged (explicitly not restated) and keeps O7/E27 OPEN; no milestone/leaf
closure is claimed. Exactly `epsilon = 1/20` is fixed throughout; no other rate.
No new `axiom`/`sorry`/`admit` and no Lean change. Imported sources are named
and used at audited scope (o7variance/klbound/combined/interior reviews,
shared-verify Definition V, composition3 Definition P/V). The unmerged
selfnorm/selfnorm-audit branches are cited by branch only; this note
re-derives the martingale/KL argument and does not depend on an unmerged claim
without re-derivation.

R-O7SNF-1 (bookkeeping): the note states `9637` default / `9647` with mutations
and `9` mutations in §9/ledger, but the target verifier prints
`33015`/`33024` (9 mutations). The computed result is the same (all checks
pass); the count text is stale/inconsistent.
R-O7SNF-2 (bookkeeping): header states "based on `origin/optimal-noisy`
(`6e29c8ce`)"; the actual optimal-noisy tip merged/used by this line is
`edd41338` (6e29c8ce is an ancestor). Harmless but stale.

## 6. Item 6: verifier

**PASS.** Target verifier reran successfully: `33015` checks default and
`33024` with `--mutate` (9 mutations), ~2m23s each, well under 20 minutes and
1.5 GB. The checks are pinned/non-vacuous (exact equalities for `b,v*,s_T`,
exact pin inequalities, explicit failures of old pins / wrong-psi / alpha=1 /
wrong G3 sign / 2780 claim). Independent audit verifier
`docs/research/verify_506_x10_o7_selfnormfix_audit.py` (stdlib only, no code
reuse) recomputes constants/pins/b/v*/s_T/S4, martingale tables locally for
`L=4..24`, sigma match for `L=4..8`, sum identity for `L=4..6`, KL pins and
fixed-alpha grid, ZC blindness, and 10 semantic mutations that change decisions.

## Gap-map / docs checks

Added a compact NOTE after the o7variance AUDIT-STATUS in
`docs/research/m2-gap-map-506.md` recording this audit (O7/E27 remain OPEN; no
label change). After this edit:
- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK: 1748 gap-map checks passed`
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`

## Scope / epistemic boundary

This audit confirms the repaired `B=L` self-normalized KL bound for the
reversal pair `A^{L-2}CG/rev` at exactly `epsilon=1/20`: fixed-alpha gives
`liminf L*KL >= a/2`, the Holder family gives `liminf L*KL >= a=2827.657...`,
with valid exact pins `2400/2770/2800` at `10^4/10^5/10^6`. It does not prove
the exact limit, optimality of `a`, any shared `(P-sound)` certificate, any
uniform `B`-scaled separation, any general lower bound on `N*`, or any
milestone-2 closure. O7/E27 remain OPEN.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-O7SNF-1,R-O7SNF-2 bookkeeping only: target-verifier count text is stale/inconsistent with actual 33015/33024, and the note's base-tip hash is stale; the mathematical repair is correct - psi=kappa_{2s}/2, Holder family gives liminf L*KL >= a, exact pins 2400/2770/2800 valid, old 2200/2780 behavior correctly characterized. O7/E27 remain OPEN.)**
