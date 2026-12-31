# Audit: xreprun-split-followup-506.md (BAL PM/Bernstein scale note, #506 M2)

Audit target (read-only): `research/506-s51-xreprun-split-followup-20261231`
at `317073bdd749afd34765600c5bd1043f75653b14` (note
`docs/research/xreprun-split-followup-506.md`, verifier
`docs/research/verify_506_xreprun_split_followup.py`). Compared against
`origin/optimal-noisy` base context at `9bbe20d90d` (this audit branch base)
and the cited notes on that base. Audited from scratch; the target was not
written by this agent.

## Scope

Independent audit only: scope lock, explicit constants/witnesses, verifier
rerun + `--mutate`, arithmetic/witness claims, and no closure/overclaim.
Scope lock (per [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
#506 M2): exactly `epsilon = 1/20`, primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted,
`n` iid uniform-start oriented reads of common length `L`, estimator receives
neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. No closure or milestone-2 claim is audited as proved.

## Verifier rerun (this audit)

From a clean temp copy of the audited commit's files plus the cited base notes
(`python3 -I`):

- `python3 -I verify_506_xreprun_split_followup.py` ->
  `OK: 53 checks passed (blocks A-D,L)`.
- `python3 -I verify_506_xreprun_split_followup.py --mutate` ->
  `MUTATE: 5/5 mutation checks caught` (exit 1, expected).

Reproduced key outputs:
`B_A(AA,f-signal)=2021315664613`,
`B_D(AA,delta-signal)=505338533681`,
`B_D(AC,delta-signal)=505294569761`,
`B_+(f-signal)=517737363085`,
`B_+(delta-signal)=129439150917`,
`m_D=213818089520154`,
`h^4/L=625000000000.0`,
`B_D(AA)/m_D=0.002363`,
`B_+(delta)/m_D=0.000605`.

## Scope-lock / no-overclaim check

- The note states the #506 M2 scope lock verbatim in effect (epsilon 1/20,
  primitive circular singleton own-length L-spectrum fibre, unknown `h>=L>=2`,
  branching, iid uniform-start oriented reads of common length `L`, estimator
  gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in
  `B>=L`, `0<delta<=1/8`, worst-case word-RAM `O(nL)` for `n>=1`).
- It states "No closure claim for milestone 2" (header) and "This is not a
  general lower bound and not a closure claim" (body), and the ledger records
  "Epistemic class: proved finite arithmetic from cited PM/Bernstein/LM
  formulas; no closure claim."
- It does not claim R_BAL closed, does not produce an XREP-RM branch, and does
  not claim a general lower bound. The recommendation is a next packet below M2
  closure. No scope/overclaim issue.

## Constants / witness audit

Independently recomputed (see
`verify_506_xreprun_split_followup_audit.py` in this audit):

- BAL witness (same construction as bal-meter): `S=(AC)^2475 + shuffle_50656(25*A+25*C)`,
  `h=5000`, `L=1000`, `p=2`, `m=998`, letter counts `A=C=2500`, `G=T=0`,
  `delta_A=delta_C=0`, `Omega=4914/86 > 23` (consistent with cited BAL note).
- Pair counts/deltas: `f_AA=f_CC=13`, `f_AC=f_CA=2487`, `n_AA=n_CC=0`,
  `n_AC=n_CA=1`, `delta_AA=delta_CC=26`, `delta_AC=delta_CA=-26` (sum 5000).
  Matches bal-meter / cited note values.
- Route signals: `eps_A(AA)=f_AA/(3h^2)=13/75,000,000`;
  `eps_D(q)=|delta_q|/(3h^2)=26/75,000,000` for all four pairs. Correct.
- PM/Bernstein formula: `ceil((2*(3*rho^2/m + V)/eps^2 + (2/3)*range* / eps) * ln(8192))`
  with `rho=3307/3136`, `Rbound=59/56`, `conf=ln(8192)`. This matches the
  Bernstein form used in bal-meter / LM-cost (variance + centered-range term,
  confidence ln(8192)). Correct.
- Exact centered ranges (max over clean adjacent-letter contexts of
  `|G_q(y)-E[G_q|x]|`): `range(AA)=range(AC)=range(CA)=range(CC)=1.110012755...`,
  which is <= `Rbound^2+1 = 2.11033...` as claimed. The note's use of exact
  range (tighter than bal-meter's loose `Rbound^2+1`) is explicit and safe.
- Exact spatial variances (window m=998): `V_AA=2.69262101e-05`,
  `V_AC=2.66330386e-05`, `V_CA=2.66515124e-05`, `V_CC=2.65639626e-05`,
  all <= mass bound `f_q^2/(h*m)` and small. The verifier uses these exact
  V_q values; the note states this.
- Single-pair counts:
  `B_A(AA)=2,021,315,664,613`,
  `B_D(AA)=505,338,533,681`,
  `B_D(AC)=505,294,569,761`,
  `B_D(CA)=505,297,340,091`,
  `B_D(CC)=505,284,211,139`.
  All match independent recomputation. The note's explanation that bal-meter
  R-BALM-1 used looser mass/range bound and got `2,025,514,118,961` is
  reproduced exactly (mass bound + `Rbound^2+1` range gives 2,025,514,118,961;
  mass bound + exact range gives 2,025,479,461,602; exact V + exact range gives
  2,021,315,664,613).
- Combined AA+CC statistic `Z_+ = Z_AA+Z_CC`: `f_+=26`, `delta_+=52` (J=1,
  n_+=0), `V_+=0.000106557054 <= f_+^2/(h*m)`. The mass bound is valid because
  `cnt_+(s,m)=cnt_AA+cnt_CC` is a count of disjoint pair occurrences in a window
  and is <= total cyclic count `f_+` (and >=0), with `sum_s cnt_+ = m*f_+`.
- Combined second-moment/range: `rho_+^2 = max_{x1,x2} E[(G_AA+G_CC)^2 | x1,x2] = 1.11304413`,
  centered range `1.11033163`. Both match independent recomputation.
- Combined counts: `B_+(f-signal=26)=517,737,363,085`,
  `B_+(delta-signal=52)=129,439,150,917`. Quartering ratio
  `B_+(f)/B_+(delta)=4.0` (same variance/range, doubled signal) is numerically
  ~4.0 as expected.
- LM comparison: `m_D = ceil((36*rho*H^4/L + 2*(Rbound+1)*H^2) * 0.6932 * 13) = 213,818,089,520,154`
  at `H=h`, matching the formula written in the note and the cited LM-cost
  form. `h^4/L=625,000,000,000`.
- Scale ratios: `B_+(delta)/m_D=0.000605...`, `B_D(AA)/m_D=0.002363...`,
  `B_A(AA)/m_D=0.009454...`; all < 1. The corollary's arithmetic is correct.

## Mathematical/content checks

- The extension of the PM(2) distance-2 covariance argument to the combined
  statistic is sound: for `G_+=G_AA+G_CC`, disjoint read columns give zero
  covariance when `|c-d|>=2`, adjacent positions share one column but
  Cauchy-Schwarz gives `|Cov| <= rho_+^2`; therefore `Var(Z_+|S,s) <= 3*rho_+^2/m`
  and `Var(Z_+|S) <= 3*rho_+^2/m + V_+`. The note states this as using the same
  argument (appropriate).
- Route validity is stated correctly: route A requires `n_q==0` (PM(5)); route D
  requires `J==1` and `delta_q!=0` (PM(6)); AC/CA are route-D-only on BAL.
- The "delta signal" for the combined absent-pair statistic is valid under the
  same J=1/n_+=0 conditions (`delta_+ = p*f_+ - n_+*h = 52`).
- The note correctly identifies the remaining gap as RM integration/certification
  (G_S-driven pair choice and unknown-h/variance packaging), not raw read count.
  This is consistent with the scope and with bal-meter's obstruction framing.

## Non-blocking notes

- R-XSF-1 (minor, notation inherited): the `m_D` formula is written as
  `... * 0.6932 * bitlen(8192)`, where `0.6932` is a rounded `ln(2)` and
  `bitlen(8192)` is used to mean `log2(8192)=13` (not Python's
  `bit_length()=14`). The same notation appears in the cited LM-cost source.
  The numeric value used (`0.6932*13=9.0116`) is slightly conservative relative
  to `ln(8192)=9.010913`, so the comparison is safe. No change required.
- R-XSF-2 (minor, coverage): the audited verifier checks `B_A(AA)`, `B_D(AA)`,
  `B_D(AC)`, and the combined statistic, but does not individually assert
  `B_D(CC)`/`B_D(CA)` though the note states them. Independent recomputation
  confirms both values; the audit verifier covers them.
- R-XSF-3 (minor): the audited verifier's `--mutate` mode asserts a few
  inequalities rather than flipping a checked constant inside each main block.
  It catches the intended mutation class but is weaker than the block-mutation
  pattern used by some other 506 verifiers. No correctness issue.

## Verdict

**PASS (no blocking issues).** The note is within #506 M2 scope, makes no
closure/overclaim, and its explicit constants/witnesses are arithmetically
correct on independent recomputation. The audited verifier passes (53 checks)
and its mutation check triggers. Minor notation/coverage notes only (R-XSF-1..3).
