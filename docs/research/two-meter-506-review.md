# Audit: `two-meter-506.md` / `verify_506_two_meter.py` (#506, M2)

**Target (unaudited as reviewed):** `origin/research/506-s51-twometer-20261225` at
`7ed93ed58f5bd05c18f1b0ad7b4523171a400ff7` ("research: weighted multi-run meter
lemma/obstruction for TWO (#506)").
**Base / merge target:** `origin/optimal-noisy` (`5b9f9580b`) is an ancestor of
the target; `git merge-tree $(git merge-base origin/optimal-noisy 7ed9...) origin/optimal-noisy 7ed9...`
reports no conflict markers (`len=33120`).
**Scope lock:** #506 M2 only, epsilon=1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h>=L>=2`, branching allowed, n iid uniform-start oriented reads of common
length L, estimator gets neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B>=L`, `0<delta<=1/8`, worst-case
word-RAM `O(nL)`. No closure/milestone completion claimed.

## Verifier rerun (independent)

Environment: Python 3.11.2, `python3 -I` (standard library only). The verifier
was run from a temp directory containing the target note, target verifier, and
the two link targets copied from `origin/optimal-noisy`
(`medium-and-dominant-runs-506.md`, `periodic-run-counts-506.md`) so the `[L]`
link check resolves as it does in `docs/research/`.

- `python3 -I verify_506_two_meter.py` -> `OK: 1571 checks passed (blocks A-F,L)`.
- `python3 -I verify_506_two_meter.py --mutate` -> `MUTATION: 6/6 caught`
  (WM(1) wrong identity, WM(2) wrong K-q0, WM(4) wrong cancellation,
  WM-COST exponent threshold, TWO D_C-G wrong, LCM wrong), exit 1 as coded.

Blocks present: [A] WM(1) winding identity, [B] WM(2) mean identity,
[C] WM(4) common-period cancellation, [D] WM-COST shape arithmetic,
[E] TWO witness, [F] LCM obstruction, [L] local link targets.

## Itemized audit

### (1) Lemma/obstruction statement correct and scoped to TWO/XREP-RM

- **Scoped / no closure.** The note is explicitly "Exact small algebraic note
  (lemma plus obstruction). No closure claim for milestone 2" and §5 states "No
  closure of the TWO witness, no new row in the completeness map, and no change
  to `c_RM` or to Theorem RM"; also no h=L, no other noise rate, no general
  lower bound. The body names the TWO/XREP-RM obstruction and does not package
  the meter into XREP-RM. PASS on scope/non-closure.
- **WM(1) winding identity.** Algebraically correct: substituting
  `f_b = F_b^{all} + sum_j n_{j,b} w_j`, `h = C + sum_j p_j w_j` gives
  `v_0 h + sum_b v_b f_b = D_v + sum_j A_{v,j} w_j` with
  `D_v = v_0 C + sum_b v_b F_b^{all}`, `A_{v,j}=v_0 p_j + sum_b v_b n_{j,b}`.
  Verifier [A] checks 200 random small instances (1213 cumulative checks at that
  point). PASS.
- **WM(2) mean formula shape.** The affine mean decomposition is algebraically
  right given the note's definition `E[M(b,Y[c]) | S[s+c]=x] = q0 + (K-q0)1_{x==b}`.
  Verifier [B] confirms the formula on 100 random strings/weights. PASS for the
  stated formula.
- **WM(3) variance.** The decomposition `Var(Z_v)=E Var(Z_v|s)+Var(E[Z_v|s])`
  and the spatial term `(K-q0)^2 Vsp` are right. The per-column bound
  `Var(sum_b v_b M(b,Y[c])|s) <= Vsig(v)` is valid for a one-hot/raw indicator
  (`(sum_b v_b M(b,Y[c]))^2 = sum_b v_b^2 M(b,Y[c]) <= Vsig(v)`), which matches
  the proof's "M is an indicator vector" sentence but not the inverse-channel
  Lemma S statistic (see R-2M-1). PASS conditionally on the indicator model.
- **WM(4) common-period cancellation.** Correct: inside a window fully contained
  in a length-`>=L'` match of class j and `L'=m p_j`, periodicity gives exactly
  `m n_{j,b}` letters b, so `S_{v,s}=sum_b v_b n_{j,b}/p_j=-v_0` by `A_{v,j}=0`;
  hence `S_{v,s}-sum_b v_b f_b/h = -D_v/h`. The bad-window crude bound is
  stated as sufficient-condition form (the note gives the direct analogue of
  Lemma LM(4)); verifier [C] checks the periodic cancellation on constructed
  cases. PASS.
- **WM(5) margin.** Reciprocal-margin algebra is correct:
  `u = h (z^-z)/((K-q0)D_v)`, `|u| <= 1/(3h) <= 1/6` (h>=2) gives the weak
  `|h^-h|<=2/5`; under `|v_0|p_max < h/4` it gives `|u| < 1/12` and
  `|h^-h| <= 4|v_0|p_max/11`. The note's `< p/2 <= p_max/2` is a minor notation
  slip (`p` should be `p_max`) but the numeric bound is right. PASS with minor
  notation repair (R-2M-2).
- **O-TWO-LCM / O-TWO-BAL.** Correctly stated as obstructions to this meter
  shape (not absolute impossibility claims). lcm(101,103)=10403 is right.
  O-TWO-BAL is the right J>=2 analogue of BAL's all-delta_b=0. PASS.

### (2) Verifier + --mutate

Reproduced as above: `OK: 1571 checks passed (blocks A-F,L)` and
`MUTATION: 6/6 caught` (exit 1). The verifier is standard-library only,
deterministic/fixed-seed, no floats in assertions. It checks WM(1)/(2)/(4)
algebra, WM-COST arithmetic sanity, the TWO construction/counts/D_v/Nbad/Vsp/WM(5)
inequality, the LCM witness, and link targets. The `--mutate` mode exits 1 by
design (`# fail as requested: mutate mode detects mutations`). PASS.

### (3) Arithmetic/witness claims checked

Independently recomputed in Python (separate from the verifier code path):

- TWO construction `A^4500 + R1 + (CGT)^400 + R2`, `Random(50657)`,
  `|R1|=|R2|=150`, `h=6000`: counts `(f_A,f_C,f_G,f_T)=(4561,471,491,477)`.
- `D_{C-G}=f_C-f_G=-20`, `D_{C-T}=f_C-f_T=-6`, `D_A=h-f_A-3*f_T=8`. All nonzero.
- `L'=999` (multiple of 1 and 3): good windows 3704, bad 2296 (cyclic, only
  windows fully inside [0,4500) or [4650,5850) counted good).
- `Vsp(C-G)=3.217174465e-05`, `L'*Vsp=0.032139573 <= 1600 = D_{C-G}^2*Vsig`
  (`Vsig=(1+1)^2=4`).
- `Vsp(A)=1.458259510e-05`, `L'*Vsp=0.014567999 <= 1024 = D_A^2*Vsig`
  (`D_A^2=64`, `Vsig=(1+1+0+0+3)^2=16`).

All match the note and verifier output. PASS.

Source-context spot checks (read-only): `medium-and-dominant-runs-506.md` states
TWO as "A^4500 + 150 letters + 1200 letters of `(CGT)^inf` + 150 letters
(`Random(50657)`, `h = 6000`, `Omega = 47.9`)" and "Branch `m` has no route,
and branch `s` misses at worst-case estimates" (§7, line 272), consistent with
the note. The note's `L=1000` is consistent with the surrounding XREP-RM regime
and the use of `L'=999 <= L`.

### (4) No closure/milestone-2 claim

Confirmed (status line, §5, and body all disclaim closure / new row / c_RM
change / M2 completion). PASS.

## Repairs

- **R-2M-1 (moderate, model/coefficients).** The note's channel coefficients and
  Lemma S citation are inconsistent with the project model. It defines
  `q0=(1-K)/3=19/144, K-q0=17/36` and cites "Lemma S (same coefficients as
  Lemma LM: `q0=7/48`, `K-q0=29/48`)". The two coefficient sets disagree, and
  neither matches the project's Lemma S (almost-constant-proposer-506.md:
  inverse-channel unbiased statistic, `E[M(b,Y)|X=x]=delta_{x,b}`,
  `E[M^2|X=b]=rho=3307/3136`, `E[M^2|X!=b]=59/3136`; used by medium-and-dominant-runs
  Lemma LM to obtain `E Z_b=f_b/h`). They also do not match the 5% symmetric
  substitution raw indicator (`P(Y=b|X=b)=19/20`, `P(Y=b|X!=b)=1/60`). The
  verifier hardcodes the same 19/144 / 17/36 values, so it is self-consistent
  but does not verify the scoped #506 5% model. Repair: make the statistic model
  explicit. Either (a) state WM for a generic statistic with
  `E[M(b,Y)|X=x]=q0+(K-q0)1_{x==b}`, bounded as needed for WM(3), and give the
  correct #506 5% instantiation for the chosen M (inverse-channel unbiased M, or
  raw indicator) with matching variance/range constants; or (b) use the project
  Lemma S inverse-channel M (`q0=0, K-q0=1`) and adjust WM(3)/(5)/WM-COST.
  Update verifier to match and add a mutation/check that would catch wrong-model
  coefficients.
- **R-2M-2 (minor, notation).** WM(5) ends with `< p/2 <= p_max/2`; `p` is
  undefined (should be `p_max`). Also the "same coefficients as Lemma LM:
  `q0=7/48`, `K-q0=29/48`" parenthetical is false and should be removed/replaced
  as part of R-2M-1.

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-2M-1 moderate,
R-2M-2 minor).
