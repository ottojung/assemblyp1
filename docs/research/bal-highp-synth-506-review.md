# Audit: BAL/TWO/HIGH-P synthesis note (#506, M2)

**Date.** 2026-12-25
**Audit target.** branch `origin/research/506-s51-balhighpsynth-20261225` at
`02383a0c8c68f5ffc2388e3a0bdb7e784dd6f0ce` - `docs/research/bal-highp-synth-506.md`
and `docs/research/verify_506_bal_highp_synth.py`. Audited from scratch on packet
branch `research/506-s51-balhighpsynthonaudit-20261225`, based on the target with
`origin/optimal-noisy` merged for merge cleanliness (target already based on
`origin/optimal-noisy` at `c4f34e39`). Read first: `/mnt/slow-drive/.../HANDOVER.md`,
`docs/research/joint-input-linear-goal-506.md`, and the cited notes
`medium-and-dominant-runs-506.md`, `bal-meter-506.md`, `two-meter-506.md`,
`periodic-run-counts-506.md`, `highp-witness-506.md`, `xreprm-remaining-506.md`,
`list-completeness-map-v2-506.md`.

## 0. Verdict

**PASS with repairs R-BHS-1 and R-BHS-2 (applied).** The synthesis statement is in scope, the
verifier passes (347 checks) and its `--mutate` check catches all 5 blocks, the
arithmetic (BAL `Omega`, `Bpair`, TWO `D_v`/`Nbad`/lcm, HIGH-P parameters) is
correct, and no closure/milestone-2 claim is made. One residual-membership
overstatement was repaired: `MED` is listed by XREP-RM branches `s`/`m` and is
therefore not in `R_struct` for XREP-RM.

## 1. Synthesis statement correct and consistent with cited notes - PASS with repair R-BHS-1

Scope. The note is explicitly scoped to #506 / exactly `epsilon = 1/20`, uses the
imported audited definitions, does not consider other noise rates, and makes no
lower-bound or milestone-completion claim. In scope.

Residual decomposition. Lemma RES and its Boolean decomposition match
`xreprm-remaining-506.md` (Lemma RES) and `medium-and-dominant-runs-506.md`
§3.1 clause decomposition. The verifier block [A] independently checks all
`2^4` truth tables and the `J>=1`/`J>=2` `(L*)` split; all pass.

BAL block. Matches `bal-meter-506.md` (Lemma PM, Proposition BAL-PM,
Proposition BAL-OB) and `bal-meter-506-review.md` (R-BALM-1): `h=5000`,
`f_A=f_C=2500`, `delta_A=delta_C=0`, pair counts `AA=CC=13`,
`AC=CA=2487`, `delta_AA=delta_CC=26`, `Omega=57.1395... > 23`,
`Bpair(AA)=2,025,514,118,961`. Note: the bal-meter note has an internal inconsistency that is outside
this packet's repair scope: its section 3 and verifier use the repaired
`2,025,514,118,961`, while Proposition BAL-PM and its ledger still print
`688,763,581,569`. Independent recomputation of the Lemma PM(3) formula gives
`2,025,514,118,961`, so the synthesis note's value is correct; the
bal-meter note's Proposition should be repaired separately.

TWO block. Matches `two-meter-506.md`: solution space
`{(a,-a,b,c,-3a-b-c)}`, `D_{C-G}=-20`, `D_{C-T}=-6`, `D_A=8`,
`L'=999`, `good=3704`, `Nbad=2296`, `lcm(101,103)=10403`,
WM(5) sufficient condition holds for `v^(C-G)` and `v^(A)`. Verifier block [C]
checks all of these.

HIGH-P block. Matches `highp-witness-506.md` and `periodic-run-counts-506.md`
§8: `L=1000`, `h=5100`, `|P|=300`, `P` primitive, `p_R=249`, `p_high=499`,
period in `(249,499]`, `k_S=38`, `dmin=149` at shift 300,
`tau_LW=223`, `tier=289`, `2L/5-1=399`, low threshold `J=0`, `r1=False`,
high threshold member of `H_RR+`, `r7=True`, `J=1`, one class of period 300.
Verifier block [H] checks all of these.

**Repair R-BHS-1.** The note's `R_struct` named-witness list included `MED`
("medium stretch next to a long run of the same class; GAP fails"). But
`medium-and-dominant-runs-506.md` §6 table lists `MED` as covered by XREP-RM
branches `s` and `m` (route A) (it is outside `H_RR`, not outside `H_RM`).
Listing it in `R_struct` for XREP-RM was therefore an overstatement. Removed the
`MED` bullet from §6 and added a parenthetical clarifying that `MED` is listed
by XREP-RM branches `s`/`m` and is not in `R_struct`; updated the ledger
accordingly. `SHADOW`, `SAMECTX`, and `HIGH-P` (low threshold) remain the named
`R_struct` witnesses, together with the open side conditions `(R5)`/(R6+).

**Repair R-BHS-2.** Section 6 referred to the high-threshold instance as
"Proposition HI'/HI". The cited periodic-run-counts note calls it Proposition HI
(`XREP-R+`, `k=45` if added), and `highp-witness-506.md` records the same
instance. The citation was normalized to "Proposition HI (`XREP-R+`)".

## 2. Verifier rerun + `--mutate` - PASS

Commands run (foreground, from `docs/research/`):

- `python3 -I verify_506_bal_highp_synth.py` -> `OK: 347 checks passed (blocks A B C H L)`.
- `python3 -I verify_506_bal_highp_synth.py --mutate` -> `MUTATION: 5/5 mutations caught`
  (script exits 1 by design).

Blocks: [A] Boolean residual decomposition (16 cases + `J`/absent split);
[B] BAL witness arithmetic (`h`, letter counts, `delta_b`, `k_S`, `G`, `D'`,
`Omega`, pair counts, `delta_AA`); [C] TWO witness arithmetic (`h`, letter
counts, winding equations, `D_v`, lcm, good/Nbad, WM(5) condition, lcm
obstruction); [H] HIGH-P parameters/construction/thresholds; [L] local link
targets. `python3 scripts/check-research-docs.py` reports
`research documentation integrity checks passed`.

## 3. Arithmetic checked - PASS

Independently recomputed (in addition to the verifier):
- BAL `Omega = (G*p)/(p*D') = 4914*2/(2*86) = 57.13953488372093` (verifier
  checks `>23` and the numeric).
- BAL `Bpair(AA) = ceil((54*rho^2*h^4/(m*f_AA^2) + 18*h^3/m +
  2*(R^2+1)*h^2/f_AA) * ln(8192)) = 2,025,514,118,961`.
- TWO `D_{C-G}=f_C-f_G = 471-491 = -20`, `D_{C-T}=471-477 = -6`,
  `D_A = 6000 - 4561 - 3*477 = 8`; `good=3704`, `Nbad=2296`;
  `lcm(1,3)=3 | 999`; `lcm(101,103)=10403`.
- HIGH-P `p_R(1000)=249`, `p_high(1000)=499`, `300` in `(249,499]`,
  `dmin=149 < 223, 289, 399`.

## 4. No closure / milestone-2 claim - PASS

The note repeatedly states "No closure claim for milestone 2" and does not add a
proposer, change `c_RM`, claim `H_RM` is complete, or claim Lean verification.
The residual is stated as an exact set-theoretic decomposition (Lemma RES), not
as a completeness proof. No out-of-scope noise rate or general lower bound is
claimed.

## Ledger

**Question.** Independent audit of `bal-highp-synth-506.md` + verifier (#506, M2):
synthesis statement correctness/consistency, verifier rerun + `--mutate`,
arithmetic, no closure/milestone-2 claim.

**Result.** PASS with repairs R-BHS-1 applied. The synthesis statement is correct
and consistent with the cited (audited) notes after removing the `MED`
overstatement from `R_struct`. Verifier: `OK: 347 checks`, `--mutate: 5/5 caught`.
Arithmetic verified (BAL `Omega`/`Bpair`, TWO `D_v`/`Nbad`/lcm, HIGH-P
parameters). No closure or milestone-2 claim.

**Epistemic class.** [proved]: Lemma RES Boolean decomposition (verifier [A]);
Lemma PM/BAL-OB, Lemma WM/O-TWO-LCM/O-TWO-BAL algebra and Proposition HI
classification imported from audited notes. [numerical]: BAL/TWO/HIGH-P witness
arithmetic and finite checks. [judgement]: budget interpretation, non-coverage
remarks. No closure claim.

**Assumptions.** Scope lock `joint-input-linear-goal-506.md`; imported audited
results of `medium-and-dominant-runs-506.md`, `bal-meter-506.md`,
`two-meter-506.md`, `highp-witness-506.md`, `periodic-run-counts-506.md`,
`xreprm-remaining-506.md`, `list-completeness-map-v2-506.md`.

**Evidence.** `verify_506_bal_highp_synth.py` (`OK: 347`, `--mutate` 5/5);
`scripts/check-research-docs.py` (passed); independent arithmetic recomputation;
target note after R-BHS-1.

**Failed approaches.** None new; the repair removed an over-broad residual
membership claim rather than adding a construction.

**Recommended next packet.** (a) Budget-feasible BAL pair/combined-pair
statistic with explicit certifiability (or a proof that the rare-pair route
cannot meet `c_B h^4/L`); (b) certifiable-`D_v` / Nbad-from-`G_S` criterion for
the TWO weighted meter under explicit hypotheses; (c) a repair for the SHADOW
ISO failure (third block or start-side two-block test). Each remains below M2
closure. Do not combine with unrelated fronts.

**Branch and commit.** `research/506-s51-balhighpsynthonaudit-20261225`, based on
`origin/research/506-s51-balhighpsynth-20261225` with `origin/optimal-noisy`
merged.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-BHS-1, R-BHS-2 applied)**