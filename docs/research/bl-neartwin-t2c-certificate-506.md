# `g0=1, k=1` two-letter singleton contrast (T2C): fast spread certificate / obstruction witness (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (named-subclass certificate + obstruction witness); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-31, branch `research/506-s51-neartwin-residual5-20261231`, based on `origin/optimal-noisy`. It gives one fast contest/certificate on an explicit named subclass of the remaining `B > L` near-twin residual, plus an explicit high-spread obstruction witness showing why spread is the real obstruction. No general lower bound and no closure. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and imported regime

As in [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) and [gcd1-neartwin-marginal-obstruction-506.md](gcd1-neartwin-marginal-obstruction-506.md): `B > L >= 2`, `S,g in C_B` primitive circular DNA words, unknown true lengths `L <= |S|,|g| <= B`, symmetric substitution `epsilon=1/20`, `lambda=14/15`, `0 < delta <= 1/8`, `t=log2(1/delta)>=3`, promise `n >= C N*(B,L,delta)`, `C=3*10^14`, `c_B=ln 2/(684*v5)`, `v5=45472/855`, `C*c_B ~ 5.71627e9`, `kappa=18.08/(C*c_B)`, `Q_LC = 4.2e-4*C = 1.26e11`.

Residual-candidate regime (imported, Theorem R / bl-neartwin-residual): a B>L near-twin contest residual pair needs (R2) `g0 := gcd(|S|,|g|) < sqrt(L/5.5e8)` and `L*lcm^2/B^4 > 5.5e8`; in particular `g0=1` whenever $5.5e8 < L < 2.2e9$ (and R2 is impossible when $L <= 5.5e8$). For g0=1, `k(S,g)=1` (different letter compositions, Lemma K). The remaining open target (bl-neartwin-residual §5) is the Phi-kept spread certificate

$$
(1 + \beta(f_*)) * \Gamma(S,g) <= Q_{LC} * L, \qquad (g0=1,k=1, N=L, f_*=lcm * D_1).
$$

## 2. Named subclass T2C (two-letter singleton contrast)

**Definition (T2C).** A pair $(S,g)$ is in **T2C** if
- it is in the g0=1,k=1 residual-candidate regime: $S,g\in C_B$, $B>L>=2$, $|g|!=|S|$, $g0=gcd(|S|,|g|)=1$, $lcm=|S||g|$, $k(S,g)=1$;
- $D_1 = p_S^{(1)} - p_g^{(1)}$ is supported on exactly two letters $\{x,y\}\subset\{A,C,G,T\}$, $x!=y$; equivalently
  $$
  v := lcm * D_1 = q (e_y - e_x), \qquad q\in \mathbb Z\setminus\{0\},
  $$
  where $q = lcm*D_1(y) = |g|c_S^{(1)}(y) - |S|c_g^{(1)}(y) \in \mathbb Z$ and $-q = lcm*D_1(x)$.

(Up to sign swap of $x,y$, take $q>=1$.) This is the minimal-support integer zero-sum D1 class (support size 2). The one-C family $A^{h-1}C, A^{h'-1}C$ is the $q=h'-h$, $(x,y)=(A,C)$ instance (Cor F' of near-twin-residual / Proposition F of uniform-near-twin-contest).

**T2C objects (exact).** For $f_* = v = q(e_y-e_x)$, $m=1$, $J$ a singleton letter position, $N=L$, $nu=L$, $Sel$ all $L$ shifts, $c=1$:
$$
\Phi_{f_*}=2q^2, \qquad \Delta = \nu\lambda^m <f_*,D_1> = L\lambda * 2q^2/lcm,
$$
$$
R = \nu(\max f_* - \min f_*) = 2qL, \qquad W_{f_*}(X)=q\,(n_y(X)-n_x(X)),
$$
where $n_y(X)$ is the number of letter-$y$ positions in the L-window. For truth $T\in\{S,g\}$,
$$
Var_T(W_{f_*}) = q^2 Var_T(n_y-n_x), \qquad E_T[f_*(Y)^2]=q^2(q_T(x)+q_T(y)) \le q^2,
$$
$$
\sigma_T^2 = \lambda^2 Var_T(W_{f_*}) + L E_T[f_*(Y)^2], \qquad
\beta_T := \frac{Var_T(W_{f_*})}{L\Phi_{f_*}} = \frac{Var_T(n_y-n_x)}{2L}.
$$

## 3. Fast T2C spread certificate (exact)

**Proposition (T2C certificate, conditional on spread).** [proved by imported Lemma 3.3 + algebra]
Let $(S,g)$ be T2C. The singleton aggregated contest of Lemma 3.3 on $f_*=q(e_y-e_x)$ has two-sided exponent
$$
 e(f_*) \ge \frac{\Delta^2}{8\sigma_T^2 + (4/3)R\Delta}
 = \frac{L\lambda^2 q^2}{lcm^2\!\left(2\lambda^2\, Var_T(n_y-n_x)/L + 2E_T[f_*(Y)^2]/q^2 + (4/3)\,qL\lambda/lcm\right)}
$$
for the relevant truth $T$ (the minimizer). Consequently it discharges $(S,g)$ from $R_{B>L}$ under the promise $n>=C N*(B,L,\delta)$ whenever the **T2C-SPREAD** check passes:
$$
 n_2 * e(f_*) >= \ln(4k/\delta), \qquad n_2 >= (C c_B B^4 t/L - 1)/2.
$$
An equivalent sufficient S4 form is $(1+\beta(f_*))\Gamma(S,g) <= Q_{LC}L$ (Cor A / bl-neartwin-residual §5).  The check is fast: $O(|S|+|g|)$ arithmetic to compute $p_T^{(1)}$, $q_T^{(1)}$, $Var_T(n_y-n_x)$ by one cyclic-window pass.

*Proof.* Specialize Lemma 3.3 (uniform-near-twin-contest-506) to $m=1,nu=L,c=1,N=L$ and the T2C objects above; the displayed formula is algebraic simplification (verifier [B]). The promise implication is imported from Lemma 3.3 / Corollary A.

**Corollary (T2C bounded-spread sufficient condition).** [proved]
If $(S,g)$ is T2C and $Var_T(n_y-n_x) <= V_0 * L$ for $T\in\{S,g\}$ ($V_0>=0$), then
$$
 e(f_*) \ge \frac{L\lambda^2 q^2}{lcm^2\!\left(2\lambda^2 V_0 + 2 + (4/3)qL\lambda/lcm\right)},\qquad \beta(f_*) <= V_0/2.
$$
In particular this is a **fast closed-form sufficient check**: compute $V_0$ (or an upper bound) from one cyclic-window pass and evaluate the displayed lower bound on $e(f_*)$; if $n_2 * e(f_*) >= \ln(4k/\delta)$ the pair is discharged. (No universal closure is claimed for all T2C residual candidates.)

## 4. Discharged named instance: one-C family

**Corollary (one-C, imported/discharged).** [proved/imported] For the one-C pair $S=A^{h-1}C, g=A^{h'-1}C$, $g0=1$, $L+1<=h<h'$, the T2C data are $q=h'-h$, $(x,y)=(A,C)$, $Var_T(n_C-n_A)=4(L/h_T)(1-L/h_T) <= 1$, $E_T[f(Y)^2] <= 1$, hence $\beta <= 1/(2L)$ and the T2C certificate passes under the promise (Proposition F of uniform-near-twin-contest-506; finite sanity in verifier [E]). This recovers the one-C discharge as a T2C instance.

## 5. Obstruction witness (spread is real)

**Obstruction witness (not a lower bound on M2).** [finite witness] The range-only / maximal-spread regime is real for two-letter contrasts: a two-block cyclic word $T=y^M x^M$ (length $2M$) with a window length $L_w$ not aligned to $M$ produces $Var_T(n_y-n_x)=\Omega(L_w^2)$, hence $\beta=\Omega(L_w)$ (verifier [C2-C3]). Therefore the T2C certificate cannot be discharged by range-only variance control alone; a bounded-spread hypothesis (or an actual Var computation) is required. This is an obstruction to the *range-only proof route*, not a general lower bound and not a construction of a residual near-twin.

## 6. Evidence / verifier

Verifier: [verify_506_bl_neartwin_t2c_certificate.py](verify_506_bl_neartwin_t2c_certificate.py) (stdlib only, deterministic).

- [A] fixed constants: $\lambda, c_B, C*c_B, \kappa, G0, Q_{LC}, Q_B, \lambda^2/2$.
- [B] T2C algebra: $\Phi,\Delta,R,\sigma^2,e,\beta$ identities on 200 random rational points and the one-C exact instance.
- [C] obstruction witness: range-only $\beta$ is linear; explicit two-block high-spread word gives $\Omega(L)$ beta; bounded-spread instance passes the margin.
- [D] linear-spread formula checks (sampled) and a certified explicit instance.
- [E] one-C family finite sanity (gcd=1 sampled): $Var<=1$, $\beta<=1/(2L)$, promise margin passes.
- [F] mutation guard: dropping the variance term falsely certifies a constructed high-spread T2C case.

Run: `python3 -I docs/research/verify_506_bl_neartwin_t2c_certificate.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_t2c_certificate.py --mutate` (prints `MUTATION FAIL`, exit 1).

## 7. What this does not claim

- No closure of the B>L near-twin residual, no closure of milestone 2.
- No general lower bound.
- No claim that every T2C pair has bounded spread (high spread is possible as a word statistic; the residual near-twin question is open).
- No claim that T2C exhausts the g0=1,k=1 residual (it is the two-letter-support subclass of D1 contrasts).
- Not Lean-checked.

## References

- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [gcd1-neartwin-marginal-obstruction-506.md](gcd1-neartwin-marginal-obstruction-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)
- [contest-residual-certificate-506.md](contest-residual-certificate-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Give one fast contest/certificate on an explicit named subclass of the remaining B>L near-twin residual (g0=1,k=1), or an exact obstruction/witness.

**Result:** Named subclass T2C (g0=1,k=1, two-letter-support D1 contrast $lcm*D_1=q(e_y-e_x)$). Gave exact T2C certificate specialization of Lemma 3.3 (closed-form exponent in terms of $Var_T(n_y-n_x)$) and the bounded-spread sufficient corollary; recovered one-C as a discharged T2C instance. Added an explicit high-spread two-block witness showing the range-only route is obstructed (spread is real), while bounded-spread T2C is certified.

**Epistemic class:** algebraic specialization of imported audited Lemma 3.3/Cor A + finite witness/verifier checks. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); $\epsilon=1/20$; g0=1,k=1 residual-candidate regime; imported audited lemmas cited.

**Evidence:** [verify_506_bl_neartwin_t2c_certificate.py](verify_506_bl_neartwin_t2c_certificate.py) (`OK`); `--mutate` fails.

**Failed approaches:** range-only (Popoviciu) variance bound is insufficient as a uniform certificate route because $Var_T(n_y-n_x)$ can be $\Omega(L^2)$ on two-block words (witnessed).

**Recommended next packet:** for T2C residual candidates that are actual near-twins (satisfying R1-R3), bound $Var_T(n_y-n_x)$ using the near-twin/letter-composition constraints (gcd1 obstruction) rather than range alone; or construct an explicit T2C near-twin with certified large spread.

**Branch:** `research/506-s51-neartwin-residual5-20261231`
**Commit:** (this commit)
