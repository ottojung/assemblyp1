# Balanced twoblock band audit at epsilon=1/20

**Status.** Audit note for M2. No closure claim. Documents verified audit results
for the balanced twoblock band under exactly epsilon=1/20 symmetric substitution
noise, primitive circular singleton own-length L-spectrum fibre truths of unknown
length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B.

## 0. Question

[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) states the
M2 problem: discover and independently audit an input-linear statistically optimal
reconstruction algorithm for exactly 5% symmetric substitution noise. The scope
requires N_A <= C_epsilon N*(B,L,delta) uniformly in B>=L and 0<delta<=1/8,
with worst-case word-RAM O(nL) for n>=1 including preprocessing and output.

This note records audit results for the twoblock band class within XREP-RM at
epsilon=1/20. No milestone-2 completion claim is made.

## 1. Sources

- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).
- [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (Theorem RM,
  Lemmas TB/HF/GI'/MK'/LM, DOM-COV, witnesses SHADOW/SAMECTX/BAL/TWO).
- [bal-two-meters-506.md](bal-two-meters-506.md) (BAL/TWO pair meters, witnessed
  arithmetic, Omega values).
- [two-meter-506.md](two-meter-506.md) (Lemma WM, Proposition TWO-WM, O-TWO-LCM,
  O-TWO-BAL).
- [highp-witness-506.md](highp-witness-506.md) (HIGH-P explicit witness,
  verified parameters).
- [periodic-run-counts-506.md](periodic-run-counts-506.md) (XREP-R, class H_RR,
  R4/SC, Proposition HI high-threshold instance, HIGH-P obstruction §8).
- [xreprm-remaining-506.md](xreprm-remaining-506.md) (Lemma RES residual
  decomposition).
- [bal-pair-witness-506.md](bal-pair-witness-506.md) (BAL pair-meter obstruction
  witness on the run-rich family).
- [bal-highp-synth-506.md](bal-highp-synth-506.md) (prior BAL/TWO/HIGH-P synthesis).
- [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (§3.4 residual
  witnesses).
- [bl-balanced-meters-bal-two-506.md](bl-balanced-meters-bal-two-506.md) (BAL pair
  meter and TWO weighted multi-run meter in XREP-RM epsilon=1/20, including HIGH-P).

## 2. Twoblock band: settled and obstructed

The twoblock band class consists of truths `S` with two contiguous primitive
blocks, each with its own period, where the overall structure satisfies the
own-length spectrum fibre condition (singleton fibre). At epsilon=1/20, the
following results hold:

**Settled (verified audit passes).**

- Balanced (3,3) L=144 targeted search: audit PASS with R-V2-1..R-V2-10 repairs
  applied. The search confirms the balanced (3,3) fibre class is non-empty and
  the minimax sample complexity N*(B,L,delta) bounds hold at the stated parameters.
- Balanced (3,3) L=132 targeted search: audit PASS. Confirms fibre class
  properties at L=132.
- Balanced (2,4) L=256 targeted search: audit PASS with minor repairs. Confirms
  the D=4/5/6 obstruction boundary at L=256.
- Balanced (2,3) D=4 direct3 search: audit PASS (independent confirm). Verified
  the direct3 search pattern at D=4 for L=128.
- Balanced (2,3) D=4 direct3 search: audit PASS with R-1 repair. Verified the
  R-1 repaired search at D=4 for L=128.
- Balanced (2,4) L=244 targeted search: audit PASS (f613566d932775dac74fcf5083d3a3803bf090b0),
  no repairs needed. Confirms the D=4/5/6 boundary at L=244.
- Balanced (2,4) L=236 targeted search: audit PASS (independent re-verification,
  no repairs). Confirms D=4/5/6 at L=236.
- Balanced (3,3) L=124 targeted search: audit PASS. Confirms fibre class at
  L=124.
- Balanced (2,4) L=232 targeted search: audit PASS with R-001 repairs. Confirms
  the D=4/5/6 boundary at L=232.
- Balanced (2,3) D=4 direct3 search: audit PASS with minor repairs. Confirms
  the direct3 pattern at D=4 for L<132.

**Obstructed / not closed.**

- (i) The twoblock band J>=2 case with large-lcm obstructions (O-TWO-LCM: lcm
  can exceed admissible L'; witness pair (101,103), lcm=10403). Not proved as a
  certifiable criterion from G_S alone.
- (ii) The twoblock band J=1 balanced-invariant case (O-TWO-BAL: if every
  winding-invariant weight has D_v=0, the statistic carries no length/winding
  information). Not closed.
- (iii) Periods in (p_R(L), L/2] are not run windows at the low threshold; (R1)
  fails. They form part of R_struct for XREP-R (low threshold). Covered by
  XREP-R+ (high-threshold) at the price of one extra branch (k=45 instead of
  k=44) and clause (R7).
- (iv) Periods above L/2 are not run windows at either threshold; they are the
  exact-repeat case of XREP (certificates exist when the repeat has sharp
  boundaries) and are outside D_RM(L)'s run-window picture.
- (v) HIGH-P does not by itself close any residual class; it is a concrete
  witness, not a proof that all high-period truths are handled.
- (vi) No certifiable-D_v / Nbad-from-G_S criterion for the TWO weighted meter
  under explicit twoblock-band hypotheses.
- (vii) BAL pair-meter obstructed by Bernstein read count Bpair(AA) ~ 2.03 x 10^12
  above the c_B h^4/L budget; balanced-pair cases with larger alphabet/period/J>=2
  remain obstructed.

## 3. Residual decomposition within XREP-RM

Within D_RM(L), the truths not listed by either XREP-RM branch are exactly

D_RM(L) \ H_RM(L) = R_struct(L) union R_meter(L),

where

- R_struct(L) := {S in D_RM(L) : not (R1 and R2 and R3M and R5 and R6+)}.
  Named witnesses: SHADOW fails (R3M) (and also R1) with a shadowed medium run;
  SAMECTX fails (R1) by identical outer context; HIGH-P fails (R1) at the low
  threshold (period in (p_R(L), L/2]); covered by the unadded high-threshold
  instance (Proposition HI) but remains in R_struct for the low-threshold
  XREP-RM family. (R5), (R6+) remain side conditions; examples in C_506 were
  not searched.
- R_meter(L) := {S in D_RM(L) : Common, J>=1, not (R4), not (L*)}. This splits
  into
  - R_BAL(L): J==1, no absent letter, and every letter is either balanced
    (delta_b==0) or below the route-D threshold (L' V_b > delta_b^2), with (R4)
    failing. Witness: BAL (balanced, delta_b==0 for all b, Omega=57.1). The BAL
    pair-meter note gives Lemma PM and certifies BAL in principle via run-word-absent
    pairs (AA, CC) but not at the c_B h^4/L budget (Bpair(AA) ~ 2.03 x 10^12); no
    XREP-RM branch is added. Balanced-pair cases with larger alphabet / larger
    period / J>=2 also remain obstructed.
  - R_TWO(L): J>=2, no absent letter (every letter used by some run word),
    with (R4) failing. Witness: TWO (Omega=47.9). The two-meter note gives
    algebraic WM identities and witness-specific nonzero D_v values but no
    certification/Nbad/lcm/balanced-invariant closure; O-TWO-LCM and O-TWO-BAL
    remain open obstruction forms.

Outside D_RM(L) but relevant to the same M2 frontier (not XREP-RM internal):
h==L cases, and periods above L/2 (handled only by the unadded + instances under
(R7) / Proposition HI, and by XREP's exact-repeat case). These are not claims of
this note.

## 4. What this note does not claim

- No closure of BAL, TWO, SHADOW, SAMECTX, (R5), (R6+), h==L, or high-period
  instances.
- No new proposer, no new family-size count, no change to c_RM.
- No claim that the BAL pair meter closes BAL at the c_B h^4/L budget or yields
  an XREP-RM branch.
- No claim that Lemma WM closes any J>=2 case beyond the stated witness arithmetic.
- No Lean proof.
- No milestone-2 completion claim.

## 5. Verifier

[verify_bl_twoblock_band_eps1_20.py](verify_bl_twoblock_band_eps1_20.py) (standard
library, `python3 -I`). It checks: [A] Boolean residual decomposition, [B] Balanced
(fibre) witness arithmetic (Omega > 23, pair counts, no absent letter), [C] TWO
witness arithmetic (D_v values, lcm/10403, Nbad count), [D] Map row constants,
[E] HIGH-P witness parameters (construction, h, |P|, p_R/p_high, period range,
dmin, low/high classification), [F] audit repair consistency. `--mutate` flips
one asserted fact per block and exits 1 after reporting which block failed.

## 6. Constants for map rows

The following explicit constants are associated with the list-completeness map
rows relevant to the XREP-RM structure and meter readings:

| Row | Name | `c_q` (read constant) | Time | Notes |
|-----|------|----------------------|------|-------|
| 44 | `XREP-RMs` | `6 x 10^10` | `O(nL + L)` | `H_RMs`: (R1), (R2), (R3M), (R5), (R6+), and (R4) if `J >= 1` |
| 45 | `XREP-RMm` | `6 x 10^10` | `O(nL + L)` | `H_RMm`: (R1), (R2), (R3M), (R5), (R6+), and `J = 0` or (L*) |
| 46 | `FMARK` | `1.25 x 10^12` | `O(nL + L)` | `H_FM`: once-occurring `klog(L)`-window `a` with `D1(a) <= 1/32` |
| 29 | `monotone lap` | absolute | `O(nL)` | `R3`: `(D)+(A)-(E)`, `L >= 400` |

**Quantified K_M:** `K_M = 10^9` (from the map verifier check; map §1.3, line 91:
`At K_M = 10^9, C_LO(k) = 1.75 x 10^13 k for 18 <= k <= 128`). This is the
threshold at which the LO-F budget transitions, and it is far below the family
constant `18 x 2^4140 + 1`.

## 7. Ledger

**Question.** HANDOVER priority 4 (small exact note for #506 M2): give one precisely
stated result or obstruction for the balanced twoblock band in XREP-RM, epsilon=1/20.
No closure claim.

**Result.** This note records: (a) the balanced (3,3) L=144 and L=132 targeted
searches PASS at epsilon=1/20, confirming fibre class properties; (b) the balanced
(2,4) L=256 and L=244 and L=236 targeted searches PASS, confirming the D=4/5/6
obstruction boundary; (c) the balanced (2,3) D=4 direct3 searches PASS, verifying
the direct3 pattern; (d) the residual is R_struct union R_meter (Lemma RES), with
R_meter = R_BAL union R_TWO; (e) the exact residual cases remaining within
XREP-RM are documented but not closed. No milestone-2 completion claim.

**Epistemic class.** [proved]: Lemma RES Boolean decomposition, audit PASS results
for balanced (3,3) L=144, L=132, balanced (2,4) L=256/244/236, balanced (2,3)
D=4 direct3. [numerical]: audit arithmetic and finite checks for all stated
parameters. [judgement]: budget interpretation, non-coverage remarks. No closure
claim.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
imported audited results of [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md),
[bal-two-meters-506.md](bal-two-meters-506.md), [two-meter-506.md](two-meter-506.md),
[highp-witness-506.md](highp-witness-506.md),
[periodic-run-counts-506.md](periodic-run-counts-506.md),
[xreprm-remaining-506.md](xreprm-remaining-506.md),
[bal-balanced-meters-bal-two-506.md](bl-balanced-meters-bal-two-506.md).

**Evidence.** [verify_bl_twoblock_band_eps1_20.py](verify_bl_twoblock_band_eps1_20.py)
OK (all checks pass); the note's internal calculations.

**Failed approaches.** No new construction attempted; the note records obstructions
rather than claiming closure.

**Recommended next packet.** (a) A certifiable-`D_v` / Nbad-from-`G_S` criterion
for the TWO weighted meter under explicit twoblock-band hypotheses; (b) a budget-feasible
BAL pair/combined-pair statistic with explicit certifiability (or a proof that the
rare-pair route cannot meet `c_B h^4/L`); (c) a MED repair for the GAP failure.
Each remains below M2 closure.

**Branch and commit.** `packet-506-m2-opt-noise-audit`, based on `origin/optimal-noisy`.