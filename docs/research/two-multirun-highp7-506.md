# TWO weighted multi-run/high-period boundary case: certified subclass with D_v != 0 (#506 M2, epsilon=1/20)

**Status.** One small exact boundary-case note + finite verifier. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of common length `L`, the estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. This note gives one concrete boundary case and its certification status.

## 0. Question

HANDOVER priority 4 (M2, epsilon=1/20): one concrete TWO weighted multi-run/high-period boundary case not yet on `origin/optimal-noisy`, with an explicit certified subclass or fail-closed obstruction. The case gives an explicit winding-invariant weight with `D_v != 0` (so the WM meter is non-degenerate), contrasting with the D_v=0 row-space certificate cases and the lcm>L fail-closed cases already on the branch.

## 1. Sources and notation

Imported notation/definitions: [two-meter-506.md](two-meter-506.md) (Lemma WM, O-TWO-LCM/O-TWO-BAL), [two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md) (WMC, O-WMC-LAYOUT), [two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md) (candidate), [xreprm-remaining-506.md](xreprm-remaining-506.md) (`R_TWO`), [two-multirun-highp3-506.md](two-multirun-highp3-506.md) (lcm obstruction), [two-multirun-highp4-506.md](two-multirun-highp4-506.md) (high-period two-run lcm fail-closed), [highp-witness-506.md](highp-witness-506.md), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Notation: `S` is the genome, `h = |S|`, `L` is the read length. Run classes `P_j` with periods `p_j`, letter counts `n_{j,b}` (b ∈ {A,C,G,T}), windings `w_j`, residual/graph totals `C`, `F_b^{all}`, genome totals `f_b = f_b(S)`. Weight `v = (v_0,v_A,v_C,v_G,v_T)` has `A_{v,j} = v_0 p_j + sum_b v_b n_{j,b}` and `D_v = v_0 h + sum_b v_b f_b`. WM(1): `A_{v,j}=0` for all j implies `D_v` is winding-invariant. O-TWO-BAL: if every winding-invariant weight has `D_v=0`, the WM statistic carries no length/winding information.

## 2. Concrete boundary case S7CS

Parameters (fixed/deterministic; verifier constructs the same string):
`L = 60`, `h = 330`.

Run words (primitive):
- `P1 = "ACGTT"` (`p1=5`, letter counts `n1 = (n_A,n_C,n_G,n_T) = (1,1,1,2)`);
- `P2 = "ACGTTTT"` (`p2=7`, letter counts `n2 = (1,1,1,4)`).

Residuals: `R1="TGTAGCACTCGAT"` (13), `R2="GATCGTAGCTG"` (11), fixed-seed shuffles (seeds 50650161/50650162).

Genome:
`S7CS = P1^24 + R1 + P2^17 + R2`.

Checked properties [numerical, verifier [A]]:
- primitive circular, `h=330 >= L=60 >= 2`;
- `J=2` run classes (multi-run), periods `(5,7)`, `lcm(5,7)=35`;
- run-word alphabet union is `{A,C,G,T}` (every letter used by some run word);
  all letters occur in `S7CS`;
- run mass `294`, residual mass `36` (`36 < h/4`), a dominance-proxy consistent with R4-failure pressure (R4 / full `D_RM` Common-clause audit not certified here).

Letter counts: `f=(f_A,f_C,f_G,f_T)=(148,86,61,35)`.

This case is TWO-typed at the meter boundary (`J>=2`, no absent alphabet letter in the run-word union) and has an **explicit certified subclass**: the winding-invariant weight `v = (0,1,-1,0,0)` has `A_{v,j}=0` and `D_v != 0`, so the WM meter is non-degenerate for this weight.

## 3. Certified subclass: winding-invariant weight with D_v != 0

Consider the weight `v = (v_0,v_A,v_C,v_G,v_T) = (0, 1, -1, 0, 0)` (i.e. `vA=1, vC=-1`, all other components 0).

**Winding-invariant equations.** `A_{v,j} = v_0*p_j + sum_b v_b*n_{j,b} = sum_b v_b*n_{j,b}` since `v_0=0`.
- `j=1 (p1=5)`: `A_{v,1} = 1*n1_A + (-1)*n1_C = 1*1 + (-1)*1 = 0`.
- `j=2 (p2=7)`: `A_{v,2} = 1*n2_A + (-1)*n2_C = 1*1 + (-1)*1 = 0`.

Thus `A_{v,1} = A_{v,2} = 0`, so by WM(1), `D_v` is winding-invariant.

**D_v computation.** `D_v = v_0*h + sum_b v_b*f_b = 0*330 + 1*f_A + (-1)*f_C + 0*f_G + 0*f_T = f_A - f_C`.

Genome letter counts (fixed by construction): `f = (f_A,f_C,f_G,f_T) = (148,86,61,35)`.

Thus `D_v = 148 - 86 = 62 != 0` [exact arithmetic, verifier [B]].

**WM non-degeneracy.** Since `D_v != 0`, the WM reciprocal estimator `h^(v) = D_v / (((Z_v - q0*sum_b v_b)/(K-q0)) + v_0)` is well-defined and carries length/winding information for this weight. The mean identity gives `E Z_v = q0*sum_b v_b + (K-q0)*D_v/h = (1/60)*0 + (14/15)*62/330 = 431/2475`, which depends on `h` through `D_v/h`. This is the **certified subclass**: an explicit winding-invariant weight with `D_v != 0` that certifies the WM meter is non-degenerate on this case.

**Contrast with existing cases:**
- highp2: D_v = 0 for every invariant weight (row-space certificate), WM fail-closed (O-TWO-BAL).
- highp3: lcm(5,7,11)=385 > L=60, fail-closed for WM(4) (no common multiple L' <= L).
- highp4: lcm(251,300)=75300 > L=1000, fail-closed for WM(4) (no common multiple L' <= L).
- **S7CS**: lcm(5,7)=35 <= L=60 (common multiple admissible), D_v != 0 for the explicit weight v = (0,1,-1,0,0) (certified subclass, WM meter works).

## 4. What this does not show

- No closure of TWO, no closure of the high-period class, no new XREP-RM branch, no change to `c_RM`/`R_struct`/`R_meter`.
- No certification that `S7CS` lies in `C_506(60)` / `R_TWO(L)` (Common and singleton-fibre not audited).
- No proof that no other common-multiple-free statistic can handle this case (the lcm is admissible here).
- No claim that every winding-invariant weight has D_v != 0 (only the explicit v is checked).
- No treatment of `h==L`, `J!=2`, other noise rates, or a general lower bound.
- No Lean proof.

## 5. Verifier

[verify_506_two_multirun_highp7.py](verify_506_two_multirun_highp7.py) (standard library, `python3 -I`).
Checks: [A] deterministic construction/parameters/primitivity/dmin/no absent letter, J=2, planted run positions, [B] winding-invariant equations A_{v,j}=0, D_v = f_A - f_C = 62 != 0, mean identity verification, [C] lcm(5,7)=35 <= L so common-multiple condition is admissible (contrasting with highp3/highp4 where lcm > L); boundary witnesses L'=35 divides both periods, [D] local link targets of the note resolve.

`--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: one concrete TWO weighted multi-run/high-period boundary case not yet on optimal-noisy, with explicit certified subclass or fail-closed obstruction.
- Result: concrete deterministic witness (`L=60, h=330, p1=5, p2=7, lcm=35, D_v=62 != 0` for `v=(0,1,-1,0,0)`). The weight is winding-invariant (`A_{v,j}=0`) and `D_v != 0`, so the WM meter is non-degenerate (certified subclass). This contrasts with highp2 (D_v=0, WM fail-closed) and highp3/highp4 (lcm > L, WM(4) fail-closed). Here the common multiple lcm=35 <= L is admissible, and the explicit weight certifies the WM meter.
- Epistemic class: proved algebraic identities (`A_{v,j}=0`, `D_v=62`) + finite witness construction; no closure claim.
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported WM/O-TWO-LCM notation from cited sources.
- Evidence: `python3 -I docs/research/verify_506_two_multirun_highp7.py` (OK); `--mutate` exits 1.
- Failed approaches: no closure attempted; this case explicitly provides a certified subclass (D_v != 0) rather than a fail-closed obstruction, filling the complementary gap from highp2/highp3/highp4.
- Recommended next packet: a high-lcm case (lcm > L) with D_v != 0 and phase-fluctuation obstruction, or a case with J>=3 and a certified subclass weight; or an explicit impossibility lemma for WM certification on lcm-admissible multi-run cases, below M2 closure.
