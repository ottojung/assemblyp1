# BAL/TWO/HIGH-P synthesis: what the meter and high-period notes settled/obstructed, and the exact residual cases inside XREP-RM (#506, M2)

**Status.** Exact synthesis note (residual decomposition). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 residual question stated below is in scope.

## 0. Question

[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (audited, PASS with repairs R-MD-1..R-MD-5) proves Theorem RM for XREP-RM on `H_RMs(L)` / `H_RMm(L)`. The handover (priority 4) asks for meters for BAL (pair meter) and TWO (weighted multi-run meter) in XREP-RM, and for the high-period instances (HIGH-P). Three notes now exist:

- [bal-meter-506.md](bal-meter-506.md) (audited, PASS with repair R-BALM-1): Lemma PM pair meter, Proposition BAL-PM, Proposition BAL-OB.
- [two-meter-506.md](two-meter-506.md): Lemma WM, Proposition WM-COST, Proposition TWO-WM, O-TWO-LCM, O-TWO-BAL.
- [highp-witness-506.md](highp-witness-506.md): explicit HIGH-P witness facts.

[xreprm-remaining-506.md](xreprm-remaining-506.md) already states the residual decomposition `D_RM \ H_RM = R_struct union R_meter` after the BAL/TWO meter notes. This note complements it by (a) stating precisely what each of the three notes settled and obstructed, (b) adding the HIGH-P high-period case to the residual picture, and (c) restating the exact residual cases remaining inside XREP-RM with explicit conditions, with no closure claim.

## 1. Sources

Read on `origin/optimal-noisy`:

- [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (Theorem RM, Lemmas TB/HF/GI'/MK'/LM, DOM-COV, witnesses SHADOW/SAMECTX/BAL/TWO).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM pair meter, Proposition BAL-PM, Proposition BAL-OB; audit PASS with repair R-BALM-1).
- [two-meter-506.md](two-meter-506.md) (Lemma WM, Proposition WM-COST, Proposition TWO-WM, O-TWO-LCM, O-TWO-BAL).
- [highp-witness-506.md](highp-witness-506.md) (HIGH-P explicit witness, verified parameters).
- [periodic-run-counts-506.md](periodic-run-counts-506.md) (XREP-R, class H_RR, R4/SC, Proposition HI high-threshold instance, HIGH-P obstruction §8).
- [xreprm-remaining-506.md](xreprm-remaining-506.md) (Lemma RES residual decomposition).
- [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (§3.4 residual witnesses).

## 2. XREP-RM domain and clause decomposition (imported)

Fix `L >= 400`, `tau = p_R(L)`, `k_S = k_S(h)`. Let `D_RM(L) := {S in C_506(L) : h > L}` with run windows at threshold `tau`. Clauses (as in [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §3.1): (R1) non-run windows have short certifying patterns and are not over-used as run windows; (R2) every non-run lambda-window occurs at most `M=4` times; (R3M) ISO_{P_j}(k_S) for every run class; (R4) dominance `Omega + P/(2D') <= 23` when `J>=1`; (R5) gcd 1 of non-cycle arrow counts when `J>=1`; (R6+) distinct run classes do not overlap by a long/medium-length >= k_S match; (L*) absent letter, or `J==1` and some letter b has `delta_b != 0` and `L' V_b <= delta_b^2`.

Common := (R1) and (R2) and (R3M) and (R5) and (R6+). Theorem RM gives

`H_RMs(L) = {S in D_RM(L) : Common and ((J==0) or (R4))}`,
`H_RMm(L) = {S in D_RM(L) : Common and ((J==0) or (L*))}`.

**Lemma RES (XREP-RM complement, exact).** [proved by Boolean algebra from the definitions; verifier [A]] For `S in D_RM(L)`, `S notin H_RM(L) := H_RMs(L) union H_RMm(L)` iff

`(not Common) or (J>=1 and not (R4) and not (L*))`.

The first disjunct is the structural/common residual `R_struct`; the second is the meter/dominance residual `R_meter`.

## 3. BAL pair meter: settled and obstructed

[bal-meter-506.md](bal-meter-506.md) (audit PASS with repair R-BALM-1).

**Settled (proved/numerical).**

- Lemma PM: contiguous-pair meter `Z_q` (r=2): mean `E Z_q = f_q/h`; variance `Var(Z_q | S) <= 3 rho^2/m + V_q`; graph identity `f_q = F_q + sum_j n_{j,q} w_j`; J=1 spatial/delta identity `delta_q = p f_q - n_q h = p F_q - n_q C = p sum_s d_{q,s}`; route A for pairs (pair absent from every run word: `f_q` determined by non-cycle arrows alone, rounding margin); route D for pairs (J=1, `delta_q != 0`, margin `|h^ - h| <= 4p/11` or `<= 2p/5`).
- Proposition BAL-PM: BAL is pair-certified in principle. BAL = `(AC)^2475` + 25 A + 25 C shuffled (Random(50656)), `L=1000`, `h=5000`, `J=1`, `P_1=AC`, `Omega=57.1 > 23`. Single-letter meters fail (`f_A=f_C=2500`, `delta_A=delta_C=0`); but `f_AA=f_CC=13`, `f_AC=f_CA=2487`, `n_AA=n_CC=0`, `delta_AA=delta_CC=26 != 0`, so route A for pairs applies to `AA`/`CC`.
- Proposition BAL-OB: pair-balance obstruction. For J=1, p=2 over {a,b}, pair-balance (`delta_q=0` for all pairs) forces `S=(ab)^{h/2}` (pure alternation); BAL is not pair-balanced (`f_AA=13 != 0`).

**Obstructed / not closed.**

- The explicit Bernstein read count for `AA` at the stated precision is `Bpair(AA)=2,025,514,118,961` (about `2.03 x 10^12`), far above the current `c_B h^4/L` budget (rare-pair relative precision). The pair meter certifies BAL in principle but not at the current budget.
- No XREP-RM branch is added; BAL's map status is unchanged.
- Balanced-pair cases with larger alphabet than {a,b}, or p>2, or J>=2 remain possible; no example constructed, but the meter is obstructed there. The BAL pair meter does not repair a balanced-pair dominant-run genome in those cases.
- Route D below-threshold subcase (`some delta_b != 0` but `L' V_b > delta_b^2`) is not closed.

## 4. TWO weighted meter: settled and obstructed

[two-meter-506.md](two-meter-506.md).

**Settled (proved algebraically, finite verifier).**

- Lemma WM: winding-invariant decomposition `v_0 h + sum_b v_b f_b = D_v + sum_j A_{v,j} w_j`; mean `E Z_v = q0 sum_b v_b + (K-q0) sum_b v_b f_b/h`; variance `Var Z_v <= Vsig(v)/L' + (K-q0)^2 Vsp(v,S,L')`; common-period spatial cancellation when `L'` is a common multiple of all `p_j` (good windows give `S_{v,s} = -v_0`, bad-window bound); reciprocal margin for `h^` (`|h^ - h| <= 4 |v_0| p_max/11` when `|v_0| p_max < h/4`).
- Proposition WM-COST: conditional Bernstein read-cost shape `O(Vsig(v) H^4 / L)` under WM(5) hypotheses.
- Proposition TWO-WM: for the TWO witness (`A^4500 + R1 + (CGT)^400 + R2`, `|R1|=|R2|=150`, Random(50657), `h=6000`, `J=2`, `p_1=1`, `p_2=3`), winding-invariant equations `v_0+v_A=0`, `3v_0+v_C+v_G+v_T=0` with solution space `{(a,-a,b,c,-3a-b-c)}`; concrete weights `v^(C-G)`, `v^(C-T)`, `v^(A)` with `D_{C-G}=-20`, `D_{C-T}=-6`, `D_A=8` (all nonzero); `L'=999`, `Nbad=2296` of 6000 starts; WM(5) sufficient condition passes for `v^(C-G)` and `v^(A)` [numerical/arithmetic].
- Obstructions: O-TWO-LCM (common-multiple obstruction: lcm can exceed admissible `L'`, witness pair `(101,103)`, `lcm=10403`); O-TWO-BAL (balanced invariant: if every winding-invariant weight has `D_v=0`, the statistic carries no length/winding information).

**Obstructed / not closed.**

- (i) The algorithm must choose `v` from data available before knowing windings (possible in principle because `D_v` is winding-invariant, not proved as an algorithmic certification step).
- (ii) It must certify `D_v != 0` and the spatial-variance / `Nbad` condition from `G_S` alone (not proved).
- (iii) It must handle every winding-invariant `D_v == 0` case and large-lcm cases (not proved).
- TWO remains in `R_meter` (no closure).

## 5. HIGH-P high-period case: settled and obstructed

[highp-witness-506.md](highp-witness-506.md), [periodic-run-counts-506.md](periodic-run-counts-506.md) §8, Proposition HI.

**Settled (verified witness facts).**

- HIGH-P construction: `L=1000`, `h=5100`, `rng=random.Random(50642)`, 4000 base letters, P first primitive word of length 300, `S = base[:2000] + P^inf[0,1100) + base[2000:]`. Verified: `P` primitive, `S in C_506(1000)`, `p_R(1000)=249`, `p_high(1000)=floor((L-1)/2)=499`, period `300` with `249 < 300 <= 499`, `dmin=149` (at shift 300), `tau_LW(1000,5100)=223`, `tier(1000)=289`, `2L/5-1=399`, so `149 < 223, 289, 399` (outside H_LW, H_gamma3, W_band), low-threshold `J=0`, low-threshold (R1) fails, high-threshold member of `H_RR+` with `r7=True`, `J=1`, one class of period 300.
- At the low threshold `p_R(L)=249`, the planted period-300 stretch is not a run window and (R1) fails at its first window (no certificate: every short pattern inside occurs at least `floor((r-j)/p) >= 2` times, the window once).
- At the high threshold `floor((L-1)/2)=499`, the same witness lies in `H_RR+(1000)` and is returned by the high-threshold XREP-R instance (Proposition HI), which is raw-complete on `H_RR+(L)` with the same constant `c_RR = 6 x 10^10` and one extra clause (R7): every phase floor(L/2)-mer of every run class occurs more often than the least count c* of a non-run window.

**Obstructed / not closed (within XREP-RM low-threshold picture).**

- Periods in `(p_R(L), L/2]` are not run windows at the low threshold and (R1) fails; they form part of `R_struct` for XREP-R (low threshold). They are covered by XREP-R+ (high-threshold) at the price of one extra branch (`k=45` instead of `k=44`) and clause (R7).
- Periods above `L/2` are not run windows at either threshold; they are the exact-repeat case of XREP (certificates exist when the repeat has sharp boundaries) and are outside `D_RM(L)`'s run-window picture.
- HIGH-P does not by itself close any residual class; it is a concrete witness, not a proof that all high-period truths are handled.

## 6. Exact residual cases remaining inside XREP-RM

Within `D_RM(L)`, the truths not listed by either XREP-RM branch are exactly (Lemma RES)

`D_RM(L) \ H_RM(L) = R_struct(L) union R_meter(L)`,

where

- `R_struct(L) := {S in D_RM(L) : not (R1 and R2 and R3M and R5 and R6+)}`. Named witnesses:
  - SHADOW fails (R3M) (and also R1) with a shadowed medium run.
  - SAMECTX fails (R1) by identical outer context.
  - HIGH-P fails (R1) at the low threshold (period in `(p_R(L), L/2]`); covered by the unadded high-threshold instance (Proposition HI, `XREP-R+`) but remains in `R_struct` for the low-threshold XREP-RM family.
  - (MED is outside `H_RR` but is listed by XREP-RM branches `s`/`m` (route A) per medium-and-dominant-runs-506.md §6, Table; it is therefore not in `R_struct` for XREP-RM.)
  - (R5), (R6+) remain side conditions; examples in C_506 were not searched.
- `R_meter(L) := {S in D_RM(L) : Common, J>=1, not (R4), not (L*)}`. This splits into
  - `R_BAL(L)`: `J==1`, no absent letter, and every letter is either balanced (`delta_b==0`) or below the route-D threshold (`L' V_b > delta_b^2`), with (R4) failing. Witness: BAL (balanced, `delta_b==0` for all b, `Omega=57.1`). The BAL pair-meter note gives Lemma PM and certifies BAL in principle via run-word-absent pairs (`AA`, `CC`) but not at the `c_B h^4/L` budget (`Bpair(AA) ~ 2.03 x 10^12`); no XREP-RM branch is added. Balanced-pair cases with larger alphabet / larger period / J>=2 also remain obstructed.
  - `R_TWO(L)`: `J>=2`, no absent letter (every letter used by some run word), with (R4) failing. Witness: TWO (`Omega=47.9`). The two-meter note gives algebraic WM identities and witness-specific nonzero `D_v` values but no certification/Nbad/lcm/balanced-invariant closure; O-TWO-LCM and O-TWO-BAL remain open obstruction forms.

Outside `D_RM(L)` but relevant to the same M2 frontier (not XREP-RM internal): `h==L` cases, and periods above `L/2` (handled only by the unadded `+` instances under (R7) / Proposition HI, and by XREP's exact-repeat case). These are not claims of this note.

## 7. Complement to xreprm-remaining-506.md

[xreprm-remaining-506.md](xreprm-remaining-506.md) states the same Lemma RES decomposition and the BAL/TWO meter status. This note complements it by:

- Adding the HIGH-P high-period case (§5) to the residual picture, both as a low-threshold `R_struct` witness and as a high-threshold `H_RR+` member.
- Collecting the settled/obstructed status of all three meter/high-period notes in one place (§3, §4, §5).
- Cross-referencing the near-twin residual ([near-twin-residual-506.md](near-twin-residual-506.md)) only as contest-phase context; it is not an XREP-RM internal residual.

No change to `c_RM`, no new proposer, no new family-size count, no Lean proof, no milestone-2 completion claim.

## 8. Verifier

[verify_506_bal_highp_synth.py](verify_506_bal_highp_synth.py) (standard library, `python3 -I`). It checks: [A] Boolean residual decomposition, [B] BAL witness arithmetic (`delta_b==0`, no absent letter, Omega>23), [C] TWO witness arithmetic (D_v values, lcm/999, Nbad, WM(5) condition), [H] HIGH-P witness parameters (construction, h, |P|, p_R/p_high, period range, dmin, low/high classification), [L] local link targets exist. `--mutate` makes one block fail and exits 1.

## Ledger

**Question.** HANDOVER priority 4 (small exact note for #506 M2): synthesize what the BAL pair meter, TWO weighted meter, and HIGH-P high-period notes settled/obstructed, and state the exact residual cases remaining inside XREP-RM (explicit conditions), complementing xreprm-remaining-506.md. No closure claim.

**Result.** This note records: (a) BAL pair meter settles Lemma PM and certifies BAL in principle via run-word-absent pairs `AA`/`CC`, obstructed by the Bernstein read count `Bpair(AA) ~ 2.03 x 10^12` above budget and by balanced-pair cases with larger alphabet/period/J>=2; (b) TWO weighted meter settles Lemma WM algebra and witness-specific nonzero `D_v`, obstructed by certification of `D_v != 0`/Nbad from `G_S`, large-lcm and balanced-invariant cases (O-TWO-LCM, O-TWO-BAL); (c) HIGH-P is a verified witness that is `J=0` with (R1) failing at the low threshold and a member of `H_RR+` at the high threshold, covered by XREP-R+ at the price of an extra branch. The exact residual is `D_RM \ H_RM = R_struct union R_meter` (Lemma RES), with `R_struct` containing SHADOW, SAMECTX, HIGH-P (low threshold) and open side conditions (R5)/(R6+), and `R_meter = R_BAL union R_TWO`. (MED is listed by XREP-RM branches `s`/`m`, so it is not in `R_struct`.) No milestone-2 completion claim.

**Epistemic class.** [proved]: Lemma RES Boolean decomposition, Lemma PM/BAL-OB, Lemma WM/O-TWO-LCM/O-TWO-BAL algebra, Proposition HI classification of HIGH-P. [numerical]: BAL/TWO/HIGH-P witness arithmetic and finite checks. [judgement]: budget interpretation, non-coverage remarks, typicality remarks. No closure claim.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited results of [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), [bal-meter-506.md](bal-meter-506.md), [two-meter-506.md](two-meter-506.md), [highp-witness-506.md](highp-witness-506.md), [periodic-run-counts-506.md](periodic-run-counts-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md).

**Evidence.** [verify_506_bal_highp_synth.py](verify_506_bal_highp_synth.py) (OK, --mutate fails); the note's internal calculations.

**Failed approaches.** No new construction attempted; the note records obstructions rather than claiming closure.

**Recommended next packet.** (a) A budget-feasible BAL pair/combined-pair statistic with explicit certifiability (or a proof that the rare-pair route cannot meet `c_B h^4/L`); (b) a certifiable-`D_v` / Nbad-from-`G_S` criterion for the TWO weighted meter under explicit hypotheses; (c) a medium-stretch (MED) repair for the GAP failure. Each remains below M2 closure.

**Branch and commit.** `research/506-s51-balhighpsynth-20261225`, based on `origin/optimal-noisy`.
