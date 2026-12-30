# Audit: `bl-neartwin-g02-product-506.md` / `verify_506_bl_neartwin_g02_product.py` (#506)

Status: **independent audit note (PASS with repairs).** Session 51, 2026-12-29/30.
Audited target: commit `4f03ed0cf9a8e855aac46d48759fc89439612331` on
`research/506-s51-bl-neartwin-g02-product-20261229` (adds the product/conditional
lower-bound obstruction note and verifier). Audit branch:
`research/506-s51-bl-neartwin-g02-product-audit-20261229` based on the target
branch. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2, exactly `epsilon=1/20`).

## 1. Scope / claim discipline

- [x] Scope lock respected: exactly `epsilon=1/20`, `lambda=14/15`,
  `B>L>=2`, the stated g0=2 two-block near-twin family, unknown length
  `h>=L`, n iid uniform-start oriented reads, estimator gets neither `h` nor
  `B`. No other noise rates.
- [x] No closure / near-twin certificate claim. The note states "no uniform
  constant-factor D_B lower bound; no closure claim" (header), "no proof or
  refutation of the near-twin inequality..." / "No closure of the `B>L`
  residual, no closure of milestone 2, no general lower bound" (Section 6),
  and "No closure/near-twin certificate claim" (ledger). The grep for
  `closure/certificate` only finds these negated statements.
- [x] No general lower-bound claim; no Lean claim.

## 2. Verifier execution

- [x] `python3 -I docs/research/verify_506_bl_neartwin_g02_product.py` => `OK`.
- [x] `python3 -I docs/research/verify_506_bl_neartwin_g02_product.py --mutate`
  => `MUTATION FAIL` (exit 1), as documented. Mutation asserts the false claim
  that the worst-product bound is within a constant factor of clean D_B
  (`worst/8=4.035126e-05`, `clean=4.847923e-04`, ratio `0.083234`, bad=False).
- [x] `python3 scripts/check-research-docs.py` => `research documentation
  integrity checks passed`.

## 3. Arithmetic / bound checks (manual)

- [x] Constants: `lambda = 1-4*eps/3 = 14/15`; `eta = K[A,A]+K[A,C] =
  57/60+1/60 = 29/30`; visible BSC crossover
  `delta = (1/60)/eta = 1/58`; `mu = 1-2delta = 28/29`.
- [x] Family: `p=B/2+1,q=B/2-3,h=B-2`; `p'=B/2-1,q'=B/2-5,h'=B-6`; `g0=2`;
  `prod=h*h'=2*lcm`. Constraint `B/2-5>=L` gives `p',q' >= L`.
- [x] Clean difference D formula: A^L coefficient
  `((B/2-L+2)(B-6)-(B/2-L)(B-2))/prod = (4L-12)/prod`; C^L coefficient
  `((B/2-L-2)(B-6)-(B/2-L-4)(B-2))/prod = (4L+4)/prod`; boundary
  `1/h-1/h'=-4/prod`. Sum `(4L-12)+(4L+4)+2*(L-1)*(-4)=0`. TV
  `((4L-12)+(4L+4)+8(L-1))/(2*prod)=(8L-8)/prod` (valid for `L>=3`).
- [x] Erasure/BSC decomposition: P(visible|A)=P(visible|C)=29/30 and erased
  outputs G/T are source-independent given erasure (`P(G|A,erased)=P(T|A,erased)=1/2`),
  so `(J,Z_J)` is sufficient and J is source-independent. This matches the
  cited SDPI note decomposition.
- [x] Walsh/L2 identities: with `hat D(b)=sum_x D(x)(-1)^{<b,phi(x)>}`,
  Parseval `sum_x D(x)^2 = 2^{-m} sum_b hat D(b)^2`; BSC^{⊗m} diagonalizes
  with eigenvalues `mu^{|b|}`; hence `||BSC^{⊗m}D_J||_2^2 = 2^{-m}sum_b
  mu^{2|b|}|hat D_J(b)|^2 >= mu^{2m}||D_J||_2^2`.
- [x] Divergence chain: `D_B=-ln(1-H^2/2) >= H^2/2`; `TV <= sqrt(H^2(1-H^2/4))
  <= sqrt(H^2)` => `H^2 >= TV^2`; `TV=(1/2)||.||_1 >= (1/2)||.||_2`. Therefore
  `D_B >= H^2/2 >= TV^2/2 >= ||.||_2^2/8`.
- [x] H^2 mixture identity is linear in the source-independent erasure pattern
  J (`BC` averages over J, hence `H^2=2-2BC` averages). Consistent with
  verifier's `e_h2`/full-H2 numbers.
- [x] BC coordinatewise conditional chain rule identity is standard and
  verifier-checked.
- [x] Exponential worst-mode base: `eta*mu^2 + (1-eta) =
  29/30*(28/29)^2 + 1/30 = 23577/25230 = 0.9344827586206897...` The note's
  `0.934482758621...` and the `L=100/1000/3000` orders of magnitude are
  correct (`L*log10(base)` gives ~`-2.945`, `-29.45`, `-88.35`).
- [x] Small-L table values match verifier output exactly (rows L,B =
  (3,24),(4,24),(4,32),(5,40)).
- [x] The obstruction is stated as a limitation of this product/conditional
  worst-mode route (no uniform constant-factor bound from this route), not as
  a proof that no signal-specific bound exists. This matches the evidence.

## 4. Verifier coverage notes (non-blocking)

- The averaged-chain assertion is executed for L=3,4 (and B=24,32); the L=5,40
  row is printed/checked in the small table but not inside `check_averaged_bound`.
  This is non-blocking (small-L exact sanity check, and the note's proof is the
  algebraic chain).
- H2/DB/TV comparisons in averaged/small-table checks use float/Decimal
  arithmetic with tolerances; structural family/D identities and Walsh
  coefficients are exact Fraction computations. Acceptable for this small-L
  verifier.
- The BC chain-rule check is exercised on full and a sub-block; sufficient as a
  sanity check for the stated identity.

## 5. Repairs

- R-001 (no content change required): on first read I flagged a possible
  missing `BSC_delta^{⊗J}` on the second argument in Section 3; recheck showed
  the note already has the correct `BSC_delta^{⊗J} p_{g|J}` form. No repair
  applied.

## Verdict

**PASS.** The note's proved claims (erasure/BSC conditional decomposition as
cited, product Walsh diagonalization, worst-mode L2 lower bound, H2/TV/L2/D_B
chain, BC chain-rule identity, exponential worst-mode base, small-L table) are
supported by the verifier and manual arithmetic checks. The note is
appropriately scoped (exactly `epsilon=1/20`), makes no closure/near-twin
certificate claim, and honestly reports the exponential obstruction of the
product worst-mode route.

## Ledger

- Question: Independent audit of
  `research/506-s51-bl-neartwin-g02-product-20261229` at
  `4f03ed0cf9a8e855aac46d48759fc89439612331`.
- Result: PASS. Verifier and `--mutate` behave as documented; constants, family
  identities, D/TV formulas, erasure/BSC decomposition, Walsh/product spectral
  bound, D_B/H2/TV/L2 chain, BC chain-rule identity, exponential base, and
  small-L table values all check out. No closure/near-twin certificate claim;
  scope lock `epsilon=1/20` respected.
- Epistemic class: audit (independent recheck of a small exact research note +
  exact finite verifier). No new theorem, no closure claim.
- Assumptions: scope lock in `docs/research/joint-input-linear-goal-506.md`;
  `epsilon=1/20`; target note's g0=2 two-block family assumptions.
- Evidence: `python3 -I docs/research/verify_506_bl_neartwin_g02_product.py`
  (`OK`); `python3 -I docs/research/verify_506_bl_neartwin_g02_product.py --mutate`
  (`MUTATION FAIL`, exit 1); `python3 scripts/check-research-docs.py` pass;
  manual arithmetic checks recorded above.
- Failed approaches: none needed; no code/content repair required.
- Recommended next packet: per target note, a signal-specific lower bound on
  `H^2(BSC_delta^{⊗J} p_{S|J}, BSC_delta^{⊗J} p_{g|J})` or on `D_B(q_S,q_g)`
  using the explicit two-block support/profile of `D` (not worst-mode), or a
  matching upper bound showing channel contraction can beat `kappa/4` on this
  family.
- Branch: `research/506-s51-bl-neartwin-g02-product-audit-20261229`
- Commit: (this commit)
