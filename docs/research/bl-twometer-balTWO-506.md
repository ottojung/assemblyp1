# BAL pair meter and TWO weighted multi-run meter in XREP-RM with HIGH-P instances (#506, M2, epsilon=1/20)

**Status.** Exact synthesis note (meter constructions + HIGH-P instances). No closure claim for milestone 2. Independently audited: [bl-twometer-balTWO-506-audit.md](bl-twometer-balTWO-506-audit.md) (PASS with repairs R-BTWA-1..R-BTWA-8).

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular
singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`,
branching permitted, n iid uniform-start oriented reads of common length L, the
estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output. Only the M2 residual question stated below
is in scope. Every claim carries one of the labels [proved], [numerical] or
[judgement].

## 0. Question

[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (Theorem RM,
obstruction "Two or more classes, one dominant, every letter used") leaves the
BAL and TWO obstructions unresolved at the current budget. HANDOVER priority 4
asks for meters for BAL (pair meter) and TWO (weighted multi-run meter) in
XREP-RM, and for the high-period instances (HIGH-P). This note states one
precisely stated result/obstruction for each of the BAL pair meter and the TWO
weighted multi-run meter in XREP-RM, adds the HIGH-P high-period case to the
residual picture, and states the exact residual cases remaining inside XREP-RM.
No closure claim.

## 1. Sources

- [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (Theorem RM,
  Lemmas TB/HF/GI'/MK'/LM, DOM-COV, witnesses SHADOW/SAMECTX/BAL/TWO).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM pair meter, Proposition
  BAL-PM, Proposition BAL-OB; audit PASS with repair R-BALM-1) and
  [bal-meter-506-review.md](bal-meter-506-review.md).
- [two-meter-506.md](two-meter-506.md) (Lemma WM, Proposition WM-COST,
  Proposition TWO-WM, O-TWO-LCM, O-TWO-BAL) and
  [two-meter-506-review.md](two-meter-506-review.md).
- [highp-witness-506.md](highp-witness-506.md) (HIGH-P explicit witness,
  verified parameters).
- [periodic-run-counts-506.md](periodic-run-counts-506.md) (XREP-R, class H_RR,
  R4/SC, Proposition HI high-threshold instance).
- [xreprm-remaining-506.md](xreprm-remaining-506.md) (Lemma RES residual
  decomposition).
- [bal-pair-witness-506.md](bal-pair-witness-506.md) (BAL pair-meter obstruction
  witness on the run-rich family).
- [bal-highp-506.md](bal-highp-506.md) (BAL pair meter on HIGH-P instances;
  audited verifier verify_506_bal_highp.py).
- [bal-two-meters-506.md](bal-two-meters-506.md) (synthesis of BAL and TWO
  meters with HIGH-P).
- [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (merged
  fast-family size `k = 46` at `9b85b6e`, §1.3).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. BAL pair meter: HIGH-P case

The BAL pair meter uses contiguous dinucleotide pairs as its statistic. For a
run word `P` of period `p` in a primitive circular genome `S` of length `h`,
Lemma PM gives the winding identity `delta_q = p f_q - n_q h` for each pair `q`,
where `f_q` is the cyclic count in `S` and `n_q` is the count in one period of
`P`; Lemma PM(3) also determines `delta_q` from `G_S` without the windings
[proved, [bal-meter-506.md](bal-meter-506.md)]. Route D applies when `J=1`,
`p <= h/4`, `delta_q != 0`, and the spatial-variance condition
`m V_q <= delta_q^2` holds [proved from Lemma PM(6)].

**HIGH-P witness** (fixed parameters, verified in [highp-witness-506.md](highp-witness-506.md)
and [verify_506_bal_highp.py](verify_506_bal_highp.py)): `L = 1000`, `h = 5100`,
`rng = random.Random(50642)`, 4000 base letters, `P` the first primitive word
of length 300, `S = base[:2000] + P^inf[0,1100) + base[2000]`. At the high
threshold `floor((L-1)/2) = 499` this witness is a member of `H_RR+` with `J = 1`
and one run class of period `p = 300` [numerical; verify_506_highp_witness.py,
verify_506_periodic_run_counts.py, verifier [C]].

All 16 contiguous pairs occur in `P` (`n_q >= 12` for every `q`), so Lemma PM
route A (pair absent from every run word) never applies. However, every pair has
a nonzero winding-free signal `delta_q != 0`, and Lemma PM route D applies to
every pair subject to `p <= h/4` (300 <= 1275, holds) and the spatial-variance
condition [numerical; verifier [A]].

The concrete pair `CC` has `f_CC = 347`, `n_CC = 29`, `delta_CC = -43800`, and
the spatial-variance condition `m V_q <= delta_q^2` holds for all 16 pairs
(`m = 900`) [numerical; verifier [A]]. The Bernstein read count at failure
probability `2^{-12}` for `CC` is `B_D(CC) = 244896`, which is below the budget
scale `c_B h^4/L` with `c_B >= 1/52500`: `c_B h^4/L = 12886097.14`
[numerical; verifier [A]]. Hence the BAL pair meter certifies the length of
this `HIGH-P` instance at the current budget, in the high-threshold picture, by
route D on the `CC` pair (or any pair with large `|delta_q|` computable from
`G_S`) [judgement].

**Consequence.** [judgement] In the high-threshold picture, `HIGH-P` is not an
obstruction for the BAL pair meter: its length is recoverable with `O(nL)`
reads at the current budget, by route D on a pair with large `|delta_q|`. The
residual obstruction is the balanced case (all `delta_q = 0`), which
Proposition BAL-OB rules out only for `p=2` two-letter genomes; for `p=300`
over four letters it remains open, and no example is constructed here.

## 3. TWO weighted multi-run meter: HIGH-P case

The TWO weighted multi-run meter uses integer weights `v = (v_0, v_A, v_C, v_G, v_T) in Z^5`.
For a read `Y` of length `L'` and weight `v`, define `Z_v(Y) := (1/L') sum_{c=0}^{L'-1} sum_{b in {A,C,G,T}} v_b M(b, Y[c])`
where `M(b,Y[c]) = 1_{Y[c]==b}` is the observed-letter indicator. For a start
`s`, define the deterministic window sum
`S_{v,s} := (1/L') sum_{c=0}^{L'-1} sum_b v_b 1_{S[s+c]=b}`. Write `f_b` for
the cyclic count of letter `b` in `S`; `C`, `F_b^{all}` and `w_j` are the
winding/graph integers of [two-meter-506.md](two-meter-506.md) §1. Under
epsilon=1/20 symmetric substitution, `K = 19/20`, `q0 = 1/60`,
`K-q0 = 14/15`.

**Lemma WM (weighted multi-run meter).** [proved algebra; imported from
[two-meter-506.md](two-meter-506.md) §2] Assume `h > L >= 2`, `1 <= L' <= L`,
and `S` has run classes `P_1,...,P_J` at threshold `tau = p_R(L)`, periods
`p_j = |P_j|`, and `n_{j,b}` copies of letter `b` in `P_j`.

1. *(Winding invariance.)* `v_0 h + sum_b v_b f_b = D_v + sum_{j=1}^{J} A_{v,j} w_j`
   where `D_v := v_0 C + sum_b v_b F_b^{all}` and `A_{v,j} := v_0 p_j + sum_b v_b n_{j,b}`.
   In particular this equals `D_v` for every winding iff `A_{v,j}=0` for every `j`.

2. *(Mean.)* `E Z_v = q0*sum_b v_b + (K-q0)*sum_b v_b f_b/h`. If `A_{v,j}=0`
   for all j, then `E Z_v = q0*sum_b v_b + (K-q0)*(D_v - v_0 h)/h`.

3. *(Variance.)* `Var Z_v <= Vsig(v)/L' + (K-q0)^2 Vsp(v,S,L')` where
   `Vsig(v) := (sum_b |v_b|)^2` and `Vsp(v,S,L') := (1/h) sum_{s=0}^{h-1} (S_{v,s} - sum_b v_b f_b/h)^2`.

4. *(Common-period spatial cancellation.)* Suppose `A_{v,j}=0` for all j and
   `L'` is a positive multiple of `p_j` for every class j. If a window
   `S[s, s+L')` lies entirely inside a maximal match of class j of length at
   least `L'`, then `S_{v,s} = sum_b v_b n_{j,b}/p_j = -v_0`. Consequently
   `S_{v,s} - sum_b v_b f_b/h = -D_v/h` on such windows.

5. *(Margin.)* Assume `A_{v,j}=0` for all j, `D_v != 0`, `L'` is a common
   multiple of all `p_j`, and `L' * Vsp(v,S,L') <= D_v^2 * Vsig(v)`. If
   `|Z_v^ - E Z_v| <= |K-q0|*|D_v|/(3 h^2)`, then
   `h^ := D_v / ((Z_v^ - q0*sum_b v_b)/(K-q0) + v_0)`
   satisfies `|h^ - h| <= (1/3)/(1 - 1/(3h)) <= 2/5 < 1/2` for `h >= 2`.

**TWO witness in XREP-RM** (from [two-meter-506.md](two-meter-506.md) §3):
`L=1000`, `S = A^4500 + R1 + (CGT)^400 + R2`, `|R1|=|R2|=150`, `R1,R2`
drawn by `random.Random(50657)`, `h=6000`, `J=2`, `p_1=1` (A), `p_2=3` (CGT),
`Omega=47.9`, no absent letter, (R4) fails [numerical; verifier [B],
verify_506_two_meter.py [E]].

The winding-invariant weight equations `A_{v,1}=A_{v,2}=0` for TWO's two
classes are `v_0 + v_A = 0`, `3 v_0 + v_C + v_G + v_T = 0`. They have integer
solution space `{(a, -a, b, c, -3a-b-c) : a,b,c in Z}` (dimension 3).

Concrete integer weights and their `D_v` values:
- `v^(C-G) = (0, 0, 1, -1, 0)` with `D_{C-G} = F_C - F_G = f_C - f_G` (nonzero)
- `v^(C-T) = (0, 0, 1, 0, -1)` with `D_{C-T} = F_C - F_T = f_C - f_T` (nonzero)
- `v^(A) = (1, -1, 0, 0, -3)` with `D_A = h - f_A - 3 f_T = C - F_A - 3F_T` (nonzero)

For the TWO witness, `L' = 999` (a common multiple of 1 and 3), 3704 of 6000
starts have windows fully inside a single run class (`Nbad = 2296`) [numerical;
verifier [B]]. The actual spatial variances satisfy the WM(5) sufficient
condition for `v^(C-G)` and `v^(A)` (`L'*Vsp <= D_v^2*Vsig` verified in
[verify_506_bl_twometer_balTWO.py](verify_506_bl_twometer_balTWO.py) [B] and
[verify_506_two_meter.py](verify_506_two_meter.py) [E]).

**HIGH-P extension.** [judgement / open] The HIGH-P witness (`L=1000`,
`h=5100`, period-300 stretch in a random base) has `J=1` at the high threshold,
so the TWO meter with `J>=2` does not directly apply to that witness. However,
the winding-invariant identity structure of Lemma WM is algebraic: if a HIGH-P
instance had two or more run classes (periods `p_j`, letter counts `n_{j,b}`),
the same form of weight equations `A_{v,j}=0` and `D_v` calculus would apply.
In particular `D_v` is winding-invariant (determined by `G_S` and the weight
vector `v`, not by the unknown windings), so in principle an algorithm could
select `v` from data available before knowing the windings. No nonzero `D_v`
existence for a general HIGH-P `J>=2` instance is proved here; the concrete
nonzero `D_v` values above are exhibited for the TWO witness only.
Certification of `D_v != 0` and the spatial-variance/Nbad/lcm conditions from
`G_S` alone remains open for the HIGH-P case with `J>=2`, and no milestone-2
closure is claimed.

**Consequence.** [judgement] The winding-invariant TWO-meter algebra is
available in principle for any `J>=2` instance, including a hypothetical HIGH-P
instance with `J>=2` run classes; for the TWO witness the explicit nonzero
`D_v` values and WM(5) inequalities are verified. For HIGH-P with `J>=2`,
existence/certification of nonzero `D_v` and the lcm/Nbad conditions from `G_S`
alone are not proved here. The explicit witness arithmetic (solution space,
`D_v` values, lcm, Nbad, WM(5) inequalities) is verified in
[verify_506_bl_twometer_balTWO.py](verify_506_bl_twometer_balTWO.py) [B] and
[verify_506_two_meter.py](verify_506_two_meter.py) [E]. No milestone-2 closure
is claimed.

## 4. HIGH-P high-period case: settled and obstructed

[highp-witness-506.md](highp-witness-506.md), [periodic-run-counts-506.md](periodic-run-counts-506.md) §8,
Proposition HI.

**Settled (verified witness facts).**

- HIGH-P construction: `L=1000`, `h=5100`, `rng=random.Random(50642)`, 4000 base
  letters, P first primitive word of length 300,
  `S = base[:2000] + P^inf[0,1100) + base[2000]`. Verified: `P` primitive,
  `S in C_506(1000)`, `p_R(1000)=249`, `p_high(1000)=floor((L-1)/2)=499`,
  period `300` with `249 < 300 <= 499`, `dmin=149` (at shift 300),
  `tau_LW(1000,5100)=223`, `tier(1000)=289`, `2L/5-1=399`, so
  `149 < 223, 289, 399` (outside H_LW, H_gamma3, W_band), low-threshold
  `J=0`, low-threshold (R1) fails, high-threshold member of `H_RR+` with
  `r7=True`, `J=1`, one class of period 300.
- At the low threshold `p_R(L)=249`, the planted period-300 stretch is not a run
  window and (R1) fails at its first window.
- At the high threshold `floor((L-1)/2)=499`, the same witness lies in
  `H_RR+(1000)` and is returned by the high-threshold XREP-R instance
  (Proposition HI; in the two-branch XREP-RM form, both `XREP-RMs+` and
  `XREP-RMm+` satisfy Proposition HI′).

**Obstructed / not closed (within XREP-RM).**

- Periods in `(p_R(L), L/2]` are not run windows at the low threshold and (R1)
  fails; they form part of `R_struct` for XREP-RM (low threshold). They are
  covered at the high threshold by the unadded `XREP-RMs+` and `XREP-RMm+`
  instances (Proposition HI′(R7); cf. XREP-R+ in Proposition HI). Relative to
  the merged fast family of `k = 46` branches at `9b85b6e`, adding both is two
  extra branches (`k = 48` if both are added; optional additions to the reduced
  `k = 39` family give `k = 41`) [imported: list-completeness-map-v2 §1.2–1.3,
  §2.3; periodic-run-counts §8].
- HIGH-P does not by itself close any residual class; it is a concrete witness,
  not a proof that all high-period truths are handled.

## 5. Exact residual cases remaining inside XREP-RM

Within `D_RM(L)`, the truths not listed by either XREP-RM branch are exactly
(Lemma RES):

`D_RM(L) \ H_RM(L) = R_struct(L) union R_meter(L)`,

where

- `R_struct(L) := {S in D_RM(L) : not (R1 and R2 and R3M and R5 and R6+)}`.
  Named witnesses in this class: `SHADOW` fails (R3M) (and also R1) with a
  shadowed medium run; `SAMECTX` fails (R1) by identical outer context;
  `HIGH-P` fails (R1) at the low threshold (period in `(p_R(L), L/2]`); covered
  by the unadded high-threshold instances `XREP-RMs+`/`XREP-RMm+` (Proposition
  HI′) but remains in `R_struct` for the low-threshold XREP-RM family.
- `R_meter(L) := {S in D_RM(L) : Common, J>=1, not (R4), not (L*)}`. This
  splits into
  - `R_BAL(L)`: `J==1`, no absent letter, and every letter is either balanced
    (`delta_b==0`) or below the route-D threshold
    (`L' V_b > delta_b^2`), with (R4) failing. The BAL pair-meter note gives
    Lemma PM and certifies BAL in principle via run-word-absent pairs (`AA`,
    `CC`) but not at the `c_B h^4/L` budget (`Bpair(AA) ~ 2.03 x 10^12`);
    balanced-pair cases with larger alphabet / larger period / J>=2 also
    remain obstructed.
  - `R_TWO(L)`: `J>=2`, no absent letter (every letter used by some run word),
    with (R4) failing. The two-meter note gives algebraic WM identities and
    witness-specific nonzero `D_v` values but no certification/Nbad/lcm/balanced-invariant
    closure; O-TWO-LCM and O-TWO-BAL remain open obstruction forms.

Outside `D_RM(L)` but relevant to the same M2 frontier (not XREP-RM internal):
`h==L` cases, and periods above `L/2` (handled only by the unadded `+`
instances under (R7) / Propositions HI and HI′, and by XREP's exact-repeat
case). These are not claims of this note.

## 6. What this note does not claim

- No closure of BAL, TWO, SHADOW, SAMECTX, (R5), (R6+), `h==L`, or high-period
  instances.
- No new proposer, no new family-size count, no change to `c_RM`.
- No claim that the BAL pair meter closes BAL at the `c_B h^4/L` budget or
  yields an XREP-RM branch.
- No claim that Lemma WM closes any `J>=2` case beyond the stated witness
  arithmetic.
- No Lean proof.
- No milestone-2 completion claim.

## 7. Verifier

[verify_506_bl_twometer_balTWO.py](verify_506_bl_twometer_balTWO.py) (standard
library, `python3 -I`). Run:

```bash
python3 -I docs/research/verify_506_bl_twometer_balTWO.py
```

- **[A]** BAL HIGH-P witness parameters and pair counts/deltas: h=5100,
  |P|=300, primitive `P`, `m=900`, `p <= h/4`, route-D margin
  `4p/11 < p/2`, low/high threshold classification, all 16 `n_q >= 12` and
  `delta_q != 0`, explicit `f_CC=347`, `n_CC=29`, `delta_CC=-43800`, exact
  Fraction spatial-variance inequalities `m V_q <= delta_q^2` for all 16 pairs,
  cheapest pair `CC`, `B_D(CC)=244896`, and exact budget comparison
  `B_D(CC) <= c_B h^4/L = 12886097.14` at `c_B=1/52500`.
- **[B]** Reconstructs the TWO witness from `random.Random(50657)`, checks
  h=6000 and letter counts `(4561,471,491,477)`, the winding-invariant
  equations and solution family `{(a,-a,b,c,-3a-b-c)}`, the three concrete
  weights and `D_v` values `(-20,-6,8)`, `lcm(1,3)=3`, `L'=999`, good=3704 and
  `Nbad=2296` windows, and exact Fraction spatial variances satisfying WM(5)
  for `v^(C-G)` and `v^(A)`.
- **[C]** Deterministically reconstructs the HIGH-P witness from
  `random.Random(50642)` (base, first primitive `P`, `S`), computes
  `dmin=149` at shift 300 by cyclic-window Hamming distance, checks
  `tau_LW=223`, tier `289`, `2L/5-1=399`, and the low/high threshold
  classification.
- **[D]** Link targets resolve in docs/research/.

It prints `OK: 66 checks passed (4 blocks: A B C D)` and exits 0.
`--mutate` flips one substantive check per block and prints
`MUTATION: 4/4 blocks caught` (exit 1).

## 8. Ledger

**Question.** HANDOVER priority 4 revisit (#506, M2): state one precise result
or obstruction for the BAL pair meter and the TWO weighted multi-run meter in
XREP-RM, and add the high-period instances (HIGH-P), with no closure claim.

**Result.** This note records: (a) the BAL pair meter certifies the HIGH-P
witness at the current budget via route D on the `CC` pair (`B_D(CC)=244896`
reads below `c_B h^4/L = 12886097.14`); all 16 pairs have `delta_q != 0` and
satisfy `m V_q <= delta_q^2`, so route D applies. The residual obstruction
is the balanced case (all `delta_q=0`), which Proposition BAL-OB rules out
only for `p=2` two-letter genomes; for `p=300` over four letters it remains
open. (b) the TWO weighted meter settles Lemma WM algebra and witness-specific
nonzero `D_v` values for the TWO witness (`D_{C-G}=-20`, `D_{C-T}=-6`,
`D_A=8`), with solution space `{(a,-a,b,c,-3a-b-c)}`; the HIGH-P extension
shows the algebraic structure carries over to `J>=2` cases but certification
from `G_S` alone is not proved. (c) HIGH-P is a verified witness that is `J=0`
with (R1) failing at the low threshold and a member of `H_RR+` at the high
threshold, covered by the two unadded high-threshold instances
`XREP-RMs+`/`XREP-RMm+` (Proposition HI′) at the price of two extra branches
beyond the merged `k=46` family.
The exact residual is `D_RM \ H_RM = R_struct union R_meter` (Lemma RES), with
`R_struct` containing HIGH-P (low threshold) and open side conditions
(R5)/(R6+), and `R_meter = R_BAL union R_TWO`. No milestone-2 completion
claim.

**Epistemic class.** [proved]: Lemma RES Boolean decomposition, Lemma PM/BAL-OB,
Lemma WM algebra, Proposition HI classification of HIGH-P. [numerical]:
BAL/TWO/HIGH-P witness arithmetic and finite checks. [judgement]: budget
interpretation, non-coverage remarks. No closure claim.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported
audited results of [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md),
[bal-meter-506.md](bal-meter-506.md), [two-meter-506.md](two-meter-506.md),
[highp-witness-506.md](highp-witness-506.md),
[periodic-run-counts-506.md](periodic-run-counts-506.md),
[bal-highp-506.md](bal-highp-506.md), [bal-two-meters-506.md](bal-two-meters-506.md).

**Evidence.** [verify_506_bl_twometer_balTWO.py](verify_506_bl_twometer_balTWO.py)
(`OK: 66 checks passed (4 blocks: A B C D)`, exits 0; `--mutate`:
`MUTATION: 4/4 blocks caught`, exit 1); `python3 scripts/check-research-docs.py`
passes; independent audit arithmetic in
[bl-twometer-balTWO-506-audit.md](bl-twometer-balTWO-506-audit.md).

**Failed approaches.** No new construction attempted; the note records
obstructions rather than claiming closure.

**Recommended next packet.** (a) A budget-feasible BAL pair/combined-pair
statistic with explicit certifiability (or a proof that the rare-pair route
cannot meet `c_B h^4/L`); (b) a certifiable-`D_v` / Nbad-from-`G_S` criterion
for the TWO weighted meter under explicit hypotheses, including the HIGH-P
extension; (c) prove or construct a balanced high-period truth (all `delta_q=0`)
or prove it impossible, settling the residual obstruction of §2. Each remains
below M2 closure.

**Branch and commit.** `research/506-s51-btwometer-balTWO-audit-20261229`,
audit repairs on target `packet-m2-balTWO-506` commit `bf0b2ebb` (base
`d49a4613`).