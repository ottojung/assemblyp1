# Audit: T2C singleton-contrast certificate/witness for B>L near-twin residual (#506, exactly `epsilon = 1/20`)

**Audit verdict: PASS (defensible as a named-subclass certificate/obstruction witness; no M2 closure / no general lower bound).**

Target (read-only): `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_neartwin_residual5_506` commit `d3da4b9290b755e0ecdb94ebf5532559e2bcc38d` (`research: T2C singleton-contrast certificate/witness for B>L near-twin residual (#506 M2)`).
Audited files (by content): `docs/research/bl-neartwin-t2c-certificate-506.md`, `docs/research/verify_506_bl_neartwin_t2c_certificate.py` (in that commit/worktree).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only, exactly `epsilon = 1/20`; no other noise rates). This audit does not claim milestone 2 closure, contest closure, or any general lower bound.

## 1. Regime / scope

The note is scoped to the imported B>L near-twin residual regime (`epsilon=1/20`, `lambda=14/15`, promise `n >= C N*`, `C=3e14`, `c_B=ln 2/(684*v5)`, `v5=45472/855`, `kappa=18.08/(C*c_B)`, `Q_LC=4.2e-4*C`, `g0=1`, `k=1`, `N=L`, `f_*=lcm*D_1`) as in [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) / [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md). Constants match the cited notes (`C*c_B ~ 5.71627e9`, `Q_LC=1.26e11`). The note explicitly states "not Lean-checked; no milestone 2 closure claim" and "No general lower bound". Scope is within #506 M2.

## 2. Claims checked

**T2C definition.** T2C assumes g0=gcd(|S|,|g|)=1, k(S,g)=1, and D1=p_S^(1)-p_g^(1) supported on exactly two letters {x,y}. Since D1 is zero-sum nonzero on two letters, D1(y)=-D1(x)=q/lcm for integer q = lcm*D1(y)=|g|c_S^(1)(y)-|S|c_g^(1)(y) != 0. This is correct. The "up to sign swap of x,y, take q>=1" normalization is fine; formulas using q^2 are sign-invariant.

Minor wording issue (non-blocking): the displayed `R = 2qL` should read `2|q|L` for signed q; under the stated q>=1 normalization it is correct.

**Algebraic specialization (Lemma 3.3, m=1 singleton).** Independently re-derived:
- Phi = sum_v f_*(v)^2 = q^2 + (-q)^2 = 2q^2.
- <f_*,D_1> = q*D_1(y) + (-q)*D_1(x) = q^2/lcm + q^2/lcm = 2q^2/lcm.
- Delta = nu*lambda^m*<f_*,D_1> = L*lambda*2q^2/lcm. Correct.
- R = nu*(max f_* - min f_*) = L*2|q| = 2qL for q>=1. Correct under normalization.
- W_{f_*}(X)=sum_{s=0}^{L-1} f_*(X_{J+s}) = q*n_y(X) - q*n_x(X).
- E_T[f_*(Y)^2] = q^2*(q_T^(1)(x)+q_T^(1)(y)) <= q^2. Correct.
- sigma_T^2 = lambda^2*Var_{p_T}(W) + c*m*nu*E_T[f(Y_J)^2] = lambda^2*q^2*Var_T(n_y-n_x) + L*E_T[f_*(Y)^2]. Correct (c=1,m=1,nu=N=L).
- beta_T = Var_T(W)/(L*Phi) = Var_T(n_y-n_x)/(2L). Correct.

Exponent formula:
Delta^2/(8*sigma_T^2 + (4/3)*R*Delta)
= (4*q^4*L^2*lambda^2/lcm^2) / (8*lambda^2*q^2*Var_T(n_y-n_x) + 8*L*E_T[f_*^2] + (16/3)*q^3*L^2*lambda/lcm)
= (L*lambda^2*q^2/lcm^2) / (2*lambda^2*Var_T(n_y-n_x)/L + 2*E_T[f_*^2]/q^2 + (4/3)*q*L*lambda/lcm).
This matches the note exactly.

**S4 equivalence.** For g0=1,k=1,N=L, Cor A (uniform-near-twin-contest) gives sufficient condition (1+beta)*Gamma/N <= Q_LC, i.e. (1+beta)*Gamma <= Q_LC*L. This is exactly the stated S4 form. Correct.

**Bounded-spread corollary.** If Var_T(n_y-n_x) <= V_0*L then beta <= V_0/2 and the displayed e lower bound follows by substituting Var_T(n_y-n_x)/L <= V_0 and E_T[f_*^2]/q^2 <= 1. Correct. The corollary is explicitly conditional (no universal closure claimed).

**One-C discharge.** For S=A^{h-1}C, g=A^{h'-1}C, q=h'-h, (x,y)=(A,C): D1(A)=(h-1)/h-(h'-1)/h'=-q/lcm, D1(C)=q/lcm. Correct. n_C is indicator of covering the single C in a uniform L-window (prob L/h_T), n_C-n_A=2*n_C-L, so Var(n_C-n_A)=4(L/h_T)(1-L/h_T) <= 1. Correct. This matches the imported Prop F / Cor F' discharge.

**Obstruction witness.** The two-block word T=y^M x^M gives a window count n_y-n_x with range of order L_w and variance Omega(L_w^2) when L_w is not aligned to M (explicitly checked by verifier/audit verifier). This is a word-statistic obstruction to the range-only proof route only; it is not a residual near-twin construction and not a lower bound on M2. The note states this correctly.

## 3. Verifier / mutation audit

Original verifier (source worktree):
- `python3 -I docs/research/verify_506_bl_neartwin_t2c_certificate.py` -> `OK`
- `python3 -I docs/research/verify_506_bl_neartwin_t2c_certificate.py --mutate` -> `MUTATION FAIL` (exit 1), detects dropped-variance formula falsely certifying a high-spread case.

Independent audit verifier (this worktree):
- `python3 -I docs/research/verify_506_bl_neartwin_t2c_certificate_audit.py` -> `OK`
- `python3 -I docs/research/verify_506_bl_neartwin_t2c_certificate_audit.py --mutate` -> `MUTATION FAIL` (exit 1).

The audit verifier independently re-derives the algebraic identities, checks the one-C specialization, confirms the S4-form equivalence for g0=1/k=1, checks a concrete high-spread two-block obstruction witness, and confirms a bounded-spread case is certified while the dropped-variance mutant would falsely certify a high-spread case.

## 4. Cost / defensibility

Cost is small: one note + one stdlib verifier, no Lean build impact. The mathematical content is a narrow algebraic specialization of the audited Lemma 3.3 / Cor A, plus explicit witnesses. All claims are local and conditional; no closure/lower-bound claim. Defensible as PASS.

## 5. Residual risks / non-claims

- Not Lean-checked.
- No claim that any T2C residual near-twin has bounded spread.
- No claim T2C exhausts g0=1,k=1 residuals.
- No M2 closure, no general lower bound.
- The obstruction is a word-statistic witness, not a constructed near-twin residual pair.

## Ledger

- Audit target: `d3da4b929` (T2C singleton-contrast certificate/witness for B>L near-twin residual, #506 M2).
- Verdict: PASS (defensible named-subclass certificate + obstruction witness).
- Commands: original verifier `OK`; original `--mutate` -> `MUTATION FAIL` exit 1; audit verifier `OK`; audit `--mutate` -> `MUTATION FAIL` exit 1; `python3 scripts/check-research-docs.py` pass.
