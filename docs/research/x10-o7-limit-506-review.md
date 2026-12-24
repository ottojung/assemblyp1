# Independent audit: x10-o7-limit-506 (O7 B=L reversal-pair KL limit upper bound)

Status: **independent audit note.** Session 51, 2026-12-24. Branch
`research/506-s51-o7limitaudit-20261224`, based on
`origin/research/506-s51-o7limit-20261224` at
`96b271d34c2a0ac165f72f233fc9d23acd42550f`; `origin/optimal-noisy` was merged
first (already up to date). The audit reads the target note/verifier from
scratch; no target claim was assumed.

Target:

- [x10-o7-limit-506.md](x10-o7-limit-506.md)
- [verify_506_x10_o7_limit.py](verify_506_x10_o7_limit.py)

Scope lock (read): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon = 1/20`, primitive circular
singleton own-length-`L`-spectrum fibre truths, unknown `h,B`, common `L`,
`n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`).

References read (repaired/audited forms, on `origin/optimal-noisy`): the O7/E27
entry of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-selfnormfix-506.md](x10-o7-selfnormfix-506.md) /
[x10-o7-selfnormfix-506-review.md](x10-o7-selfnormfix-506-review.md)
(R-O7SNF-1/2 PASS with repairs, imported lower bound
`liminf_{L->infty} L*KL >= a`);
[x10-o7-variance-506.md](x10-o7-variance-506.md) /
[x10-o7-variance-506-review.md](x10-o7-variance-506-review.md) (R-O7VA-1..7);
[x10-o7-klbound-506.md](x10-o7-klbound-506.md) /
[x10-o7-klbound-506-review.md](x10-o7-klbound-506-review.md) (R-O7KL-1..4);
[x10-o7-combined-506.md](x10-o7-combined-506.md) /
[x10-o7-combined-506-review.md](x10-o7-combined-506-review.md) (R-O7CO-1..4);
[x10-o7-interior-506.md](x10-o7-interior-506.md) /
[x10-o7-interior-506-review.md](x10-o7-interior-506-review.md) (R-O7IN-1..5);
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(Definition V). No ruled-out class is retried.

Independent audit verifier (new, stdlib only, no shared code with the target):
[verify_506_x10_o7_limit_audit.py](verify_506_x10_o7_limit_audit.py).
Exact `Fraction`/integer arithmetic for all decisions; no floats in decisions.
It independently recomputes constants, the local covariance decomposition
`gamma = G(A,A,A,A) = -a`, the L>=5 five-tuple Delta, the actual L=4 wrapped
tuple set, per-rotation exact moments for `L=3,4,5` (including
`E_i[z]=a`, `E_i[T^{rev}]=L+mu_{Trev}`, `Cov_i(z,T^{rev})=-aL+Delta`,
`Var_i[z]=2aL+c_0` for `L>=4`, uniformity over rotations), KL pins, the
`q_x/q_g = T/T^{rev}` ratio identity on all reads for `L=3,4,5`, asymptotic
main-term algebra, and the `(S+a)^4 <= 8(S^4+a^4)` moment bound. Run:
`OK (x10-o7-limit-506 audit, 1424 checks)` and
`--mutate -> mutations caught: 9/9, OK (x10-o7-limit-506 audit, 1433 checks)`
(<1 s).

Target verifier rerun:
`python3 docs/research/verify_506_x10_o7_limit.py` ->
`OK (x10-o7-limit-506, 697 checks)`;
`--mutate` -> `mutations caught: 8/8, OK (x10-o7-limit-506, 705 checks)`.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Main upper-bound/limit claim is mathematically correct (constants, limits, uniformity, error terms); hardest analytic step checked | **PASS with repairs** (R-O7LIM-1, R-O7LIM-2) |
| 2 | Pair/model is exactly the same B=L reversal pair at epsilon=1/20 | **PASS** |
| 3 | Finite computation/verifier claim correct and pinned/non-vacuous | **PASS** |
| 4 | Scope/honesty: O7/E27 remain OPEN; no milestone/leaf closure; exactly epsilon=1/20 only; no new axiom/sorry/admit | **PASS** |
| 5 | Verifier rerun confirmed; independent audit verifier provided | **PASS** |

## 1. Item 1: main upper-bound/limit claim

**PASS with repairs.**

*Covariance identity (hardest analytic step).* The local decomposition is
correct for `L>=4`: `z=sum_j xi_j`, `T^{rev}=sum_k eta_k`,
`xi_j=f(Y_j,Y_{j+1})`, `eta_k=t(Y_k,Y_{k-1})`, and under `P_i` the `Y_j` are
independent, so `Cov(xi_j,eta_k)=0` unless `{j,j+1}∩{k-1,k}` is nonempty, i.e.
`k in {j,j+1,j+2}`. The three local terms depend only on
`(U_{j-1},U_j,U_{j+1},U_{j+2})`, giving `G(a,b,c,d)`. The all-`A` background
gives `cov0=784/15`, `cov1=-37605344/12825`, `cov2=784/15`,
`gamma=-36264704/12825=-a` (recomputed independently). For `L>=5` the cyclic
4-tuple is `(A,A,A,A)` except the five positions whose window meets `{C,G}`,
which are exactly `(A,A,A,C),(A,A,C,G),(A,C,G,A),(C,G,A,A),(G,A,A,A)` in cyclic
order; hence `Cov_i = (L-5)gamma + sum_{j in D} G(tuple_j) = -aL+Delta` with
`Delta=-2890747171364864/9375395625` (independently recomputed).

The per-rotation exact computation (audit verifier) confirms
`Cov_i(z,T^{rev}) = -aL+Delta` for every rotation `i` at `L=3,4,5`, and also
confirms `E_i[z]=a`, `E_i[T^{rev}]=L+mu_{Trev}`, `E_i[T]=L+mu_T`,
`Var_i[z]=2aL+c_0` (`L=4,5`) uniformly over rotations. This is the strongest
finite check of the decomposition and the uniformity claim.

*R-O7LIM-1 (repaired, exposition).* The note stated "The same identity holds
for `L=4` (the window wraps but the same five tuple contributions occur)". This
was wrong as prose: for `L=4` the four positions are all defective and the
actual cyclic tuples are `(G,A,A,C),(A,A,C,G),(A,C,G,A),(C,G,A,A)`; the `L>=5`
end tuples `(A,A,A,C),(G,A,A,A)` merge into `(G,A,A,C)` because the window wraps.
The affine identity `Cov=-4a+Delta` is nevertheless true (exact computation), and
the note already pinned it at `L=4`. Repaired to state the actual `L=4` tuples
and the exact identity.

*Upper bound.* The pointwise inequality `log(1+u) <= u-u^2/2+u^3/3` for `u>-1`
is correct (derivative identity `d/du (u-u^2/2+u^3/3-log(1+u)) = u^3/(1+u)`,
zero at 0, nonnegative on both sides). The ratio identity
`q_x/q_g = T/T^{rev}` is imported audited (o7combined, R-O7CO-1..4 PASS) and was
independently rechecked on all reads for `L=3,4,5`. The decomposition
`E[u]=a/m - Cov(z,T^{rev})/m^2 + E[zW^2/(m^2 T^{rev})]` is algebraically
correct (`1/T^{rev}=1/m-W/m^2+W^2/(m^2 T^{rev})`, `E[zW]=Cov(z,T^{rev})`).
With `Cov=-aL+Delta` this gives `2a/L - (3a*mu_{Trev}+Delta)/L^2 + O(1/L^3)`.
The remainder `E[zW^2/(m^2T^{rev})]` is `O(L^{-3/2})` by `T^{rev}>=L/3249`,
`E[W^4]^{1/2}<=8K_{SG}L`, and `E[z^2]=2aL+c_0+a^2`.

*R-O7LIM-2 (repaired, bound bookkeeping).* The second-moment remainder wrote
`E_x[z^4]^{1/2}E_x[W^2]^{1/2}/(m^2L) <= 3249*8*K_{SG}*L*sqrt(V1*L)/(m^2L)`,
which silently used the `S^4` bound for `z^4` and cited only the `L=3,4,5`
verifier check for `V1<=3*57^4`. Repaired to use the general 1-dependence range
bound `Var_x(T^{rev}) <= 3L*R_0^2/4 <= 3L*57^4/4` (and same for `T`) plus
`E[z^4] <= 8(a^4+E[S^4]) <= 8(a^4+64K_{SG}^2 L^2)`. The resulting rates remain
`O(L^{-3/2})` and `O(L^{-2})`; the main asymptotic conclusion is unchanged.

The third-moment bound is consistent (`E[|z|^3] <= (E[z^4])^{3/4}`, `T^{rev}>=L/3249`,
giving `O(L^{-3/2})`). The collected main terms give `2a/L - (2a/L)/2 = a/L`,
so `KL(q_x||q_g) <= a/L + O(L^{-3/2})` and `limsup L*KL <= a`.

*Limit.* Combined with the imported audited lower bound
`liminf_{L->infty} L*KL(q_x||q_g) >= a` (selfnormfix Corollary 5.2, PASS
R-O7SNF-1/R-O7SNF-2), this gives `lim_{L->infty} L*KL(q_x||q_g)=a`. The import
is named and at the audited scope; it is not reproved here.

## 2. Item 2: pair/model

**PASS.** The pair is exactly `x_L = A^{L-2}CG`, `g_L = rev(x_L)=GCA^{L-2}`,
`B=L=h=m`, `epsilon=1/20`, `K(a,a)=19/20`, `K(a,b)=1/60` (`a!=b`), `p_x(w)=D_w(x)/|x|`,
`q_x = K^{tensor L}p_x`, uniform-start circular reads. No silent change.

## 3. Item 3: finite computation/verifier

**PASS.** Target verifier passes as claimed (`697` checks; `--mutate` catches
`8/8` mutations, `705` checks). The finite pins are non-vacuous and
independently reproduced: `KL = 6.130995..., 6.010866..., 6.000537...` and
`L*KL = 18.392985..., 24.043463..., 30.002683...` at `L=3,4,5`; the covariance
identity holds at `L=3,4,5`; the ratio identity holds on all reads at
`L=3,4,5`; the asymptotic algebra is checked at `L=100,1000,10000,100000`.

## 4. Item 4: scope/honesty

**PASS.** The note keeps O7/E27 OPEN, claims no milestone/leaf closure, uses
exactly `epsilon=1/20` only, makes no new `axiom`/`sorry`/`admit`, and makes no
Lean/manuscript change. The result is explicitly pair-specific and
`B=L`-specific (ratio identity does not transfer to antipodal/ZC), with no
shared `(P-sound)` certificate, no uniform `B`-scaled separation, no general
`N*` lower bound, and no transfer to `h>L`.

## 5. Item 5: verifier

**PASS.** Target verifier rerun confirmed. Independent audit verifier
`docs/research/verify_506_x10_o7_limit_audit.py` added (stdlib only, no code
reuse, exact arithmetic, semantic mutations). It passes (`1424` checks, `9/9`
mutations). Runtime is well under 20 minutes and memory well under 1.5 GB.

## Repairs made

- **R-O7LIM-1** (exposition, repaired in note): corrected the `L=4` covariance
  explanation to give the actual wrapped 4-tuples and to state that the affine
  identity is exact at `L=4` by computation (the `L>=5` five-tuple list does not
  occur unchanged at `L=4`).
- **R-O7LIM-2** (bound bookkeeping, repaired in note): corrected the
  second-moment remainder to use `E[z^4] <= 8(a^4+64K_{SG}^2 L^2)` and the
  general 1-dependence range bound for `Var(T^{rev})`, instead of a silent
  `z/S` substitution and an `L=3..5`-only verifier citation. Rate unchanged.

## Remaining caveat (non-blocking)

The theorem gives an explicit `O(L^{-3/2})` rate but not a fully simplified
closed-form numerical constant for that remainder; the note's qualitative
`O(L^{-3/2})` claim is supported by the displayed bounds. This is acceptable
for the stated pair-specific limit claim and does not affect O7/E27 status.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-O7LIM-1,R-O7LIM-2; the covariance identity, upper bound `KL <= a/L + O(L^{-3/2})`, and the imported-audited limit `lim_{L->infty} L*KL = a` for the B=L reversal pair at epsilon=1/20 are correct; O7/E27 remain OPEN, no milestone/leaf closure).**
