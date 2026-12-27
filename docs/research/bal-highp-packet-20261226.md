# Packet note: Meters for BAL (pair meter) and TWO (weighted multi-run meter) in XREP-RM; high-period instances (HIGH-P) (#506, M2, priority 4)

**Status.** Packet-level synthesis and publication note. No new theorem or closure claim; no milestone-2 completion claim. Based on `origin/optimal-noisy` at the packet base. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Question

Restate, for this packet, the result of the prior BAL pair-meter and TWO weighted multi-run-meter work in XREP-RM, including the high-period `HIGH-P` case, and publish it on `research/506-s51-balhighp-20261226`. No new construction, no new branch, no change to `c_RM`, no Lean proof.

## 1. Sources (all present on `origin/optimal-noisy`)

- [bal-highp-506.md](bal-highp-506.md) (BAL pair meter on HIGH-P; audit PASS, no repairs) and [bal-highp-506-review.md](bal-highp-506-review.md).
- [bal-two-meters-506.md](bal-two-meters-506.md) (BAL pair meter + TWO weighted multi-run meter in XREP-RM; audit PASS with repairs R-BT-1/R-BT-2) and [bal-two-meters-506-review.md](bal-two-meters-506-review.md).
- [bal-highp-synth-506.md](bal-highp-synth-506.md) (BAL/TWO/HIGH-P synthesis) and [bal-highp-synth-506-review.md](bal-highp-synth-506-review.md).
- [bal-meter-506.md](bal-meter-506.md), [two-meter-506.md](two-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), [highp-witness-506.md](highp-witness-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md).

## 2. Result (imported, as audited)

### 2.1 BAL pair meter

Lemma PM (contiguous-pair meter `Z_q`, `r=2`) gives mean `f_q/h`, variance `<= 3 rho^2/m + V_q`, graph identity `f_q = F_q + sum_j n_{j,q} w_j`, and the `J=1` spatial/delta identity `delta_q = p f_q - n_q h = p sum_s d_{q,s}`. Route A applies when a pair is absent from every run word; route D applies when `J=1`, `delta_q != 0`, `p <= h/4` (or `p < h/2`), and `m V_q <= delta_q^2`, with margin `|h^ - h| <= 4p/11` (or `2p/5`).

- `BAL` witness (`(AC)^2475` + 25 A + 25 C shuffled, `L=1000`, `h=5000`, `J=1`, `P_1=AC`, `Omega=57.1`): single-letter meters fail (`delta_A=delta_C=0`), but `AA`/`CC` are absent from the run word (`n_AA=n_CC=0`, `delta_AA=delta_CC=26`), so route A applies in principle. Explicit Bernstein count `Bpair(AA)=2,025,514,118,961 ~ 2.03 x 10^12`, above the `c_B h^4/L` budget. No XREP-RM branch added; BAL remains in `R_meter` (`R_BAL`).
- Balanced-pair obstruction (Proposition BAL-OB): for `J=1`, `p=2` over `{a,b}`, pair-balance forces `S=(ab)^{h/2}`. Larger alphabet/period/`J>=2` balanced-pair cases remain possible.

### 2.2 TWO weighted multi-run meter

Lemma WM (winding-invariant decomposition `v_0 h + sum_b v_b f_b = D_v + sum_j A_{v,j} w_j`) gives mean/variance decomposition, common-period spatial cancellation when `L'` is a common multiple of the periods, and reciprocal margin `|h^ - h| <= 4 |v_0| p_max/11` when `|v_0| p_max < h/4`. Proposition WM-COST gives conditional Bernstein cost `O(Vsig(v) H^4/L)`. On the TWO witness (`A^4500 + R1 + (CGT)^400 + R2`, `|R1|=|R2|=150`, `Random(50657)`, `h=6000`, `J=2`, `p_1=1`, `p_2=3`): winding-invariant equations `v_0+v_A=0`, `3v_0+v_C+v_G+v_T=0` with solution space `{(a,-a,b,c,-3a-b-c)}`; concrete weights with `D_{C-G}=-20`, `D_{C-T}=-6`, `D_A=8` (all nonzero); `L'=999`, `Nbad=2296` of 6000 starts; WM(5) passes for `v^(C-G)` and `v^(A)`. Obstructions O-TWO-LCM (`lcm(101,103)=10403`) and O-TWO-BAL (all `D_v=0`) remain open; certification of `D_v != 0`/Nbad from `G_S` is not proved. TWO remains in `R_meter` (`R_TWO`).

### 2.3 High-period instances (HIGH-P)

`HIGH-P`: `L=1000`, `h=5100`, `rng=random.Random(50642)`, 4000 base letters, `P` first primitive word of length 300, `S = base[:2000] + P^inf[0,1100) + base[2000:]`. Verified: `P` primitive, `S in C_506(1000)`, `p_R(1000)=249 < 300 <= 499 = floor((L-1)/2)`, `dmin=149`, low threshold `J=0` with (R1) failing, high threshold member of `H_RR+` with `J=1`, one class of period 300.

Under the BAL pair meter, `P` contains every contiguous pair (`n_q >= 12` for all 16), so route A never applies; but every pair has `delta_q != 0` and satisfies `m V_q <= delta_q^2` (with `m=900`), so route D applies to all 16 pairs. The cheapest pair `CC` (`|delta_CC|=43800`) needs `B_D(CC)=244896` reads, below the budget scale `c_B h^4/L = 12886097.14` (with `c_B >= 1/52500`). Hence `HIGH-P` is pair-certified by route D at the current budget in the high-threshold picture. The residual obstruction is the balanced case (all `delta_q=0`), ruled out by Proposition BAL-OB only for `p=2` two-letter genomes; for `p=300` over four letters it remains open.

### 2.4 Exact residual (Lemma RES)

Within `D_RM(L)`:

`D_RM(L) \ H_RM(L) = R_struct(L) ∪ R_meter(L)`,

- `R_struct(L)`: not `(R1∧R2∧R3M∧R5∧R6+)`. Witnesses: `SHADOW` (R3M/R1), `SAMECTX` (R1), `HIGH-P` at low threshold (R1, period in `(p_R(L), L/2]`).
- `R_meter(L)`: Common, `J>=1`, not (R4), not (L*). Splits into `R_BAL` (J=1, no absent letter, every letter balanced or below route-D threshold, (R4) failing; witness BAL) and `R_TWO` (J>=2, no absent letter, (R4) failing; witness TWO).

(MED is listed by XREP-RM branches `s`/`m`, so not in `R_struct`.) `h=L` and periods above `L/2` remain outside `D_RM(L)`.

## 3. What this packet does not claim

- No closure of BAL, TWO, SHADOW, SAMECTX, (R5), (R6+), `h=L`, or high-period instances.
- No new proposer, no new family-size count, no change to `c_RM`.
- No claim that the BAL pair meter closes BAL at the `c_B h^4/L` budget as an XREP-RM branch (BAL remains in `R_meter`).
- No claim that Lemma WM closes any `J>=2` case beyond the stated witness arithmetic.
- No Lean proof. No milestone-2 completion claim.

## 4. Finite verifier

[verify_506_bal_highp_packet.py](verify_506_bal_highp_packet.py) (standard library, `python3 -I`) checks: [A] the referenced note/verifier files exist; [B] the BAL HIGH-P route-D arithmetic identity `B_D(CC)=244896 <= 12886097.14`; [C] local link targets of this note resolve. Run: `python3 -I docs/research/verify_506_bal_highp_packet.py`. Mutation: `python3 -I docs/research/verify_506_bal_highp_packet.py --mutate`.

The full finite checks for the underlying claims remain in [verify_506_bal_highp.py](verify_506_bal_highp.py), [verify_506_bal_two_meters.py](verify_506_bal_two_meters.py), and [verify_506_bal_highp_synth.py](verify_506_bal_highp_synth.py), all of which pass on this base.

## Ledger

**Question.** State precisely what the BAL pair meter and the TWO weighted multi-run meter compute, how they integrate with XREP-RM's contest phase, and add the high-period instances (HIGH-P), with no closure claim.

**Result.** As imported from the audited notes: BAL pair meter (Lemma PM) certifies BAL in principle via run-word-absent pairs `AA`/`CC` (cost `~2.03 x 10^12`, above budget) and certifies the `HIGH-P` witness via route D on `CC` at `244896` reads (below budget); balanced-pair cases remain obstructed. TWO weighted meter (Lemma WM) gives algebraic winding-invariant identities and witness-specific nonzero `D_v` for the TWO witness, with O-TWO-LCM/O-TWO-BAL open. HIGH-P is `J=0`/(R1)-failing at the low threshold and a member of `H_RR+` at the high threshold, pair-certified by route D. Exact residual remains `D_RM \ H_RM = R_struct ∪ R_meter` (Lemma RES). No XREP-RM branch added, no milestone claimed.

**Epistemic class.** [proved]: Lemma RES Boolean decomposition, Lemma PM/BAL-OB, Lemma WM/O-TWO-LCM/O-TWO-BAL algebra, Proposition HI classification of HIGH-P. [numerical]: BAL/TWO/HIGH-P witness arithmetic and finite checks. [judgement]: budget interpretation, non-coverage remarks. No closure claim.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited results of [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), [bal-meter-506.md](bal-meter-506.md), [two-meter-506.md](two-meter-506.md), [bal-highp-506.md](bal-highp-506.md), [bal-two-meters-506.md](bal-two-meters-506.md), [highp-witness-506.md](highp-witness-506.md), [periodic-run-counts-506.md](periodic-run-counts-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md).

**Evidence.** [verify_506_bal_highp_packet.py](verify_506_bal_highp_packet.py) (OK, `--mutate` fails); underlying verifiers [verify_506_bal_highp.py](verify_506_bal_highp.py), [verify_506_bal_two_meters.py](verify_506_bal_two_meters.py), [verify_506_bal_highp_synth.py](verify_506_bal_highp_synth.py) (all OK); `python3 scripts/check-research-docs.py` (passed).

**Failed approaches.** No new construction attempted; this packet records obstructions rather than claiming closure.

**Recommended next packet.** (a) A budget-feasible BAL pair/combined-pair statistic with explicit certifiability (or proof that the rare-pair route cannot meet `c_B h^4/L`); (b) a certifiable-`D_v`/Nbad-from-`G_S` criterion for the TWO weighted meter under explicit hypotheses; (c) prove or construct a balanced high-period truth (all `delta_q=0`) or prove it impossible. Each remains below M2 closure.

**Branch and commit.** `research/506-s51-balhighp-20261226`, based on `origin/optimal-noisy`.
