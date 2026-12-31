# TWO multi-run meter boundary case: balanced-invariant D_v=0 (O-TWO-BAL witness) (#506 M2, epsilon=1/20)

**Status.** One small exact boundary-case note + finite verifier. No closure
claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of
common length `L`, the estimator receives neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
This note gives only one concrete TWO-style multi-run WM-meter boundary case.

## 0. Question

Handover priority 4 (M2, epsilon=1/20): give one concrete TWO high-period or
multi-run meter boundary case not yet on optimal-noisy, with an explicit
certified subclass or fail-closed obstruction. The case is a multi-run (J=2)
TWO-style no-absent-letter decomposition where the O-TWO-BAL obstruction is
realized concretely.

## 1. Sources and notation

Imported notation ([two-meter-506.md](two-meter-506.md),
[two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md),
[two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md),
[xreprm-remaining-506.md](xreprm-remaining-506.md)):
`S` has run classes `P_j` with periods `p_j`, letter counts `n_{j,b}`, windings
`w_j`, residual/graph totals `C`, `F_b^{all}`, genome totals `f_b`, length `h`.
Weight `v=(v_0,v_A,v_C,v_G,v_T)` has `A_{v,j}=v_0 p_j + sum_b v_b n_{j,b}` and
`D_v=v_0 C + sum_b v_b F_b^{all}=v_0 h + sum_b v_b f_b - sum_j A_{v,j} w_j`.
WM(1): `A_{v,j}=0` for all j implies `D_v` is winding-invariant. O-TWO-BAL
([two-meter-506.md](two-meter-506.md) §4): if every winding-invariant weight has
`D_v=0`, the WM statistic carries no length/winding information.

## 2. Concrete boundary case (explicit)

Parameters (`L=1000`, `h=6000`):
- class 1: `P_1="ACG"`, `p_1=3`, `n_1=(n_A,n_C,n_G,n_T)=(1,1,1,0)`, `w_1=1200`;
- class 2: `P_2="T"`,   `p_2=1`, `n_2=(0,0,0,1)`, `w_2=1800`;
- residuals: `|R1|=|R2|=300`, `R1`/`R2` are fixed-seed shuffles of
  `50*A,50*C,50*G,150*T` (seeds 50620261/50620262);
- genome: `S = (ACG)^1200 + R1 + T^1800 + R2`, primitive, length 6000.

Decomposition totals: `C=600`, `F^{all}=(100,100,100,300)`,
`f=(f_A,f_C,f_G,f_T)=(1300,1300,1300,2100)`, `h=3*1300+2100=6000`.
The case is TWO-style/multi-run: `J=2`, no absent letter, and no letter is
absent from all run words (`A,C,G` occur in `P_1`, `T` in `P_2`). The
common-multiple window is admissible (`lcm(p_1,p_2)=3`, `L'=999 <= L`).

## 3. Certified subclass / fail-closed obstruction

**Row-space condition (algebraic, proved).** Let
`M` be the `J x 5` class-coefficient matrix with rows `(p_j,n_{j,A},n_{j,C},n_{j,G},n_{j,T})`.
For a winding-invariant weight `v` (`M v^T = 0`), `D_v = (h,f_A,f_C,f_G,f_T) . v`.
Therefore `D_v==0` for every winding-invariant `v` iff `(h,f_A,f_C,f_G,f_T)` lies
in the row space of `M`.

*Proof.* `D_v = v_0 h + sum_b v_b f_b` on invariant weights by WM(1). This is
zero on the whole null space of `M` exactly when the row vector lies in
`row(M)`. ∎

**Concrete boundary case (finite check).** For the case above,
`M = [[3,1,1,1,0],[1,0,0,0,1]]`, null-space basis
`v^(1)=(1,0,0,-3,-1)`, `v^(2)=(0,1,0,-1,0)`, `v^(3)=(0,0,1,-1,0)`.
We have `(h,f)=1300*(3,1,1,1,0)+2100*(1,0,0,0,1)`, hence `A_{v,j}=0` and
`D_v=0` for every invariant `v` (checked on the basis and 200 random integer
invariant combinations).

**Fail-closed obstruction (WM).** For any invariant `v` on this case,
`E Z_v = q0*sum_b v_b + (K-q0)*(D_v - v_0 h)/h = q0*sum_b v_b - (K-q0)*v_0`,
which is independent of `h` and of the windings (`q0=1/60`, `K-q0=14/15`).
Consequently the WM reciprocal estimator `h^(v)=D_v/(((Z_v^-q0*sum_b v_b)/(K-q0))+v_0)`
is undefined/degenerate (`D_v=0`): the WM meter is fail-closed on this boundary.

**Certified subclass (complement, not achieved here).** The WM meter is
non-degenerate on a winding-invariant weight only on the complementary subclass
where some invariant `v` has `D_v != 0` (equivalently `(h,f) notin row(M)`),
and that subclass still requires the separate WM(5)/Nbad/certification
obligations recorded in the WM/TWO notes. This note does not certify that
subclass for this or any other case.

## 4. What remains

- This is one concrete boundary witness, not a classification of all J>=2
  balanced-invariant cases and not a C_506 singleton-fibre existence claim.
- It does not rule out a non-WM statistic for this decomposition/genome.
- It does not decide R4/common-clause membership in Theorem RM for the concrete
  string; the obstruction is at the WM meter level (D_v degeneracy), which is
  independent of that decision.
- No XREP-RM branch, no family-size/count change, no M2 closure claim.

## 5. Verifier

[verify_506_two_multirun_highp2.py](verify_506_two_multirun_highp2.py)
(standard library, `python3 -I`).
Checks: [A] concrete decomposition/totals/primitivity, [B] invariant basis,
`D_v=0` (basis + 200 random integer invariant combinations) and row-space
certificate, [C] fail-closed mean independent of `h`/windings (and contrast
non-invariant weight), [D] TWO-style signature (J=2, no absent letter, no letter
absent from all run words, admissible lcm `L'=999`), [L] local links.
`--mutate` makes one block fail and exits 1.

## 6. Ledger

- Question: HANDOVER priority 4 (M2, epsilon=1/20) — one concrete TWO
  high-period/multi-run meter boundary case not yet on optimal-noisy.
- Result: explicit J=2 no-absent-letter ACG/T boundary case with
  `(h,f)=1300*(3,1,1,1,0)+2100*(1,0,0,0,1) in row(M)`; every winding-invariant
  weight has `D_v=0` and WM mean `q0*sum_b v_b-(K-q0)*v_0` independent of
  `h`/windings (fail-closed). Complementary non-degenerate subclass stated but
  not certified.
- Epistemic class: proved algebraic row-space condition + exact finite witness.
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
  imported WM/O-TWO-BAL sources cited above.
- Evidence: this note; `python3 -I docs/research/verify_506_two_multirun_highp2.py`.
- Failed approaches: no closure attempted; WM meter is fail-closed on this
  boundary case.
- Recommended next packet: a `G_S`-computable test separating `D_v!=0` from the
  row-space/balanced-invariant boundary for TWO-style multi-run decompositions
  (or a proof that no such test suffices for WM certification), below M2 closure.
