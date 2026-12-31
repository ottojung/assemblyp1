# XREP-RM / run-split followup: BAL pair-meter budget obstruction (#506, M2)

**Status.** Exact small obstruction note (finite witness constants). No closure
claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 residual question stated below is in scope.

## 0. Question

[xreprm-remaining-506.md](xreprm-remaining-506.md) (audited, PASS) leaves the
BAL meter/dominance residual `R_BAL(L)`: `J==1`, no absent letter, every letter
balanced (`delta_b==0`) or below the route-D threshold, and (R4) failing.
[bal-meter-506.md](bal-meter-506.md) (audit PASS, R-BALM-1) gives Lemma PM and
certifies the BAL witness in principle via the run-word-absent pair `AA`
(route A), but the explicit Bernstein sufficient read count is
`Bpair(AA)=2,025,514,118,961` (about `2.03 x 10^12`) for the stated precision.
The recommended next packet asks for a budget-feasible BAL pair/combined-pair
statistic with explicit certifiability, or a proof that the rare-pair route
cannot meet the `c_B h^4/L` budget.

This note gives the explicit PM/Bernstein constants for that comparison on the
BAL witness (single pairs and the natural combined absent pair), and records a
fail-closed obstruction: the read-count scale is within the LM `m_D` / `H^4/L`
range on this witness, so the read count is not the obstruction; certifiability
and XREP-RM branch integration are.

## 1. Sources

- [bal-meter-506.md](bal-meter-506.md) and
  [bal-meter-506-review.md](bal-meter-506-review.md) (Lemma PM, Proposition
  BAL-PM, BAL-OB; audit PASS with repair R-BALM-1).
- [xreprm-remaining-506.md](xreprm-remaining-506.md) and
  [xreprm-remaining-506-review.md](xreprm-remaining-506-review.md) (R_BAL
  residual).
- [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) and
  [medium-and-dominant-runs-506-review.md](medium-and-dominant-runs-506-review.md)
  (Lemma LM/SC conventions, c_B h^4/L budget scale).

## 2. BAL witness and PM/Bernstein count shape

Fix the BAL witness (as in bal-meter / medium-and-dominant-runs): `L=1000`,
`p=2` (`P=AC`), `h=5000`, `m = p*floor((L-1)/p)=998`,
`J=1`, `delta_A=delta_C=0`, no absent letter, `Omega=4914/86 > 23`.
The cyclic pair counts are
`f_{AA}=f_{CC}=13`, `f_{AC}=f_{CA}=2487`,
`n_{AA}=n_{CC}=0`, `n_{AC}=n_{CA}=1`,
`delta_{AA}=delta_{CC}=26`, `delta_{AC}=delta_{CA}=-26`.

For a contiguous pair `q`, Lemma PM(2) gives
`Var(Z_q | S) <= 3*rho^2/m + V_q`, `rho=3307/3136`, `Rbound=59/56`,
and Lemma PM(5)/(6) give route-A/D precision targets
`eps_A(q)=f_q/(3h^2)` (route A, when `n_q==0` and `f_q>=1`) and
`eps_D(q)=|delta_q|/(3h^2)` (route D, when `J==1` and `delta_q!=0`).
The centered range is `|G_q-E G_q| <= Rbound^2+1` (each `M`-factor is in
`[-1/56,59/56]`, so the product is in `[-59/3136,3481/3136]` and the centered
range is at most `Rbound^2 - (-Rbound/56) = Rbound^2 + Rbound/56 = 1.1288...`;
the looser `Rbound^2+1` is used in bal-meter and is safe). The verifier uses
the exact product range.

For route A (`n_q==0`) PM(5) gives the mass bound `V_q <= f_q^2/(h*m)`.
For route D (`J==1`) PM(4) gives `delta_q = p*sum_s d_{q,s}` but no small
universal bound on `V_q=(1/h)sum_s d_{q,s}^2` beyond the witness-exact value;
the verifier computes `V_q` exactly from the BAL string.

**Lemma BAL-BUDGET (explicit PM/Bernstein counts on BAL).** [proved by
finite arithmetic from PM formulas; verifier blocks A-C]
For the BAL witness above, let `eps_A(q)=f_q/(3h^2)` and
`eps_D(q)=|delta_q|/(3h^2)` be the route-A/D precisions, and let
`V_q` be the witness-exact spatial variance
`V_q = (1/h) sum_{s=0}^{h-1} (cnt_q(s,m)/m - f_q/h)^2`.
The Bernstein sufficient count (confidence `ln(8192)`, exact centered range
computed over clean adjacent-letter contexts) is

`B(q,eps,V) := ceil((2*(3*rho^2/m + V)/eps^2 + (2/3)*range(q)* / eps) * ln(8192))`.

Verifier-computed values (exact witness V_q; mass-bound V_q gives the same
leading term):

1. **Single pair, route A / route D.**
   - `B_A(AA, f_AA=13) = 2,021,315,664,613` (the bal-meter R-BALM-1 value used
     the looser mass/range bound and got `2,025,514,118,961`; same scale).
   - `B_D(AA, |delta_AA|=26) = 505,338,533,681`.
   - `B_D(AC, |delta_AC|=26) = 505,294,569,761`.
   - `B_D(CC)=505,284,211,139`, `B_D(CA)=505,297,340,091`.
   Route D is valid whenever `J==1` and `delta_q!=0` (PM(6)); route A is valid
   when `n_q==0` (PM(5)). On BAL, AA/CC admit both (and route D has the larger
   signal because `delta_q = p*f_q = 26 = 2*f_q`), while AC/CA admit route D
   but not route A (`n_{AC}=1`).

2. **Combined absent-pair statistic.** Define
   `Z_+(Y) := Z_{AA}(Y) + Z_{CC}(Y)`, `f_+ := f_{AA}+f_{CC}=26`,
   `delta_+ := p*f_+ - (n_{AA}+n_{CC})*h = 52`.
   The mean is `E Z_+ = f_+/h = delta_+/(p*h)` (J=1, n_+=0). The combined
   spatial variance is
   `V_+ = (1/h) sum_s (cnt_+(s,m)/m - f_+/h)^2 = 0.000106557... <= f_+^2/(h*m)`
   by the same mass bound (disjoint pair types: `cnt_+ <= f_+`,
   `sum_s cnt_+ = m*f_+`). The per-position second moment is
   `<= rho_+^2 = 1.113044...` (exact maximum over clean adjacent-letter
   contexts), and the centered range is `<= 1.110332...`; PM(2)'s distance-2
   covariance argument gives `Var(Z_+|S) <= 3*rho_+^2/m + V_+`.
   The Bernstein sufficient counts are
   `B_+(f-signal=26) = 517,737,363,085` and
   `B_+(delta-signal=52) = 129,439,150,917`.

3. **Exhaustive comparison (this family).** Among the four single-pair routes
   and the combined AA+CC statistic, the smallest PM/Bernstein sufficient count
   is `B_+(delta_+=52) = 129,439,150,917`.

*Proof.* (1)-(2) are finite arithmetic from the PM formulas: the verifier
computes `f_q,n_q,delta_q,V_q` from the BAL string, computes `rho_+^2` and
ranges by exact maximization over clean contexts, and applies the Bernstein
formula. The mass bound for V_+ uses disjointness of AA/CC at a position.
(3) is exhaustive over the family. ∎

**Corollary (scale comparison, not an RM-budget obstruction).** [arithmetic]
For this witness `h^4/L = 6.25 x 10^11` and the LM meter formula
`m_D = ceil((36*rho*H^4/L + 2*(Rbound+1)*H^2) * 0.6932 * bitlen(8192))`
at `H=h` is `213,818,089,520,154` (about `2.14 x 10^14`).
Thus `B_+(delta)/m_D ~ 0.000605`, `B_D(AA)/m_D ~ 0.002363`,
`B_A(AA)/m_D ~ 0.009454`. On this witness the PM/Bernstein pair-meter counts
are within the `H^4/L` scale and are far below the generic LM `m_D` formula.
The read-count scale is therefore not the obstruction for this route on BAL; the
remaining gap is integration/certification (an explicit G_S-driven choice of q,
and an RM-style unknown-h packaging/variance certificate) rather than
insufficient sample budget.

## 3. Interpretation (fail-closed)

The PM/Bernstein read-count scale is **not** the blocking quantity on this
witness: `B_+` and `B_A(AA)` are below the generic LM `m_D` formula
(Corollary). The remaining gap for this route is integration/certification, not
raw read count:

- For an absent run-word pair (`n_q==0`), PM(3),(5) give `f_q=F_q` (winding-free)
  and `V_q <= f_q^2/(h*m)`, so the signal and mass variance bound are determined
  by graph data plus `h`. A route-A branch would still need the RM-style unknown-
  `h` packaging (H-scaling / rounding) and an explicit G_S procedure that finds
  such a pair and certifies the PM(5) margin conditions.
- For a route-D pair, `delta_q=p*F_q-n_q*C` is winding-free (PM(3)), but the
  spatial variance `V_q` is a string/layout quantity (`PM(4)`), not directly
  certified from G_S alone; on BAL the common pairs have large `V_{AC}`.
- Combining AA+CC quarters the leading Bernstein term but inherits the same
  packaging/certification gap.
- No XREP-RM branch is produced; BAL remains in R_BAL.

This is not a general lower bound and not a closure claim.

## 4. Evidence / verifier

The finite verifier `verify_506_xreprun_split_followup.py` checks:
- BAL witness pair/letter counts and deltas;
- B_A(AA), B_D(AC) with witness-exact V_q;
- combined statistic mean/variance/range ingredients and B_+;
- m_D comparison and the scale corollary;
- mutation checks.

Commands:
- `python3 -I docs/research/verify_506_xreprun_split_followup.py`
- `python3 -I docs/research/verify_506_xreprun_split_followup.py --mutate`

## 5. Ledger

- Question: on the BAL witness, is the natural contiguous-pair PM/Bernstein
  route blocked by read-count budget or by a different gap?
- Result: explicit constants show read count is not the blocking scale on this
  witness. Best verified PM/Bernstein sufficient counts:
  `B_A(AA,f=13)=2,021,315,664,613`,
  `B_D(AA,delta=26)=505,338,533,681`,
  `B_D(AC,delta=26)=505,294,569,761`,
  `B_+(delta_+=52)=129,439,150,917`, versus
  `m_D=213,818,089,520,154` (`H=h, L=1000`), so
  `B_+(delta)/m_D ~ 0.000605`. The remaining gap is RM
  integration/certification (G_S-driven pair choice and unknown-h/variance
  packaging), not insufficient PM/Bernstein sample budget on this witness.
- Epistemic class: proved finite arithmetic from cited PM/Bernstein/LM formulas;
  no closure claim.
- Assumptions: scope lock of #506 M2; bal-meter/xreprm-remaining/medium-and-
  dominant-runs statements as cited.
- Evidence: this note, verifier output, `--mutate`.
- Failed approaches: not a failed closure attempt; records explicit constants
  and identifies read-count scale as non-blocking for this witness family.
- Recommended next packet: attempt an explicit RM-style packaged pair-delta
  branch for J=1 balanced-composition cases (certify `delta_q!=0` from G_S and
  supply an unknown-h variance/margin argument), or give a fail-closed
  certification obstruction; either is below M2 closure.
