# BL-balanced HIGH-P instances: meter/certificate candidate and residual (#506, M2)

**Status.** Small exact checked note (not audited, not Lean-checked). 2026-12-30, written on `research/506-s51-bl-balanced-highp-meter-20261230` based on `origin/optimal-noisy`. Builds on [highp-witness-506.md](highp-witness-506.md), [m2-highp-followup-506.md](m2-highp-followup-506.md), [balanced-highp-period-506.md](balanced-highp-period-506.md), [bal-highp-506.md](bal-highp-506.md), [bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md), [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md), [bl-balanced-mapv3-status-506.md](bl-balanced-mapv3-status-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (M2 only, exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`, worst-case word-RAM `O(nL)`). No new theorem, no new branch, no change to `c_RM`/`R_struct`/`R_meter`, no Lean proof, no milestone-2 completion claim.

## 0. Question

HANDOVER priority 4 (small exact step): identify/handle HIGH-P (high-period) instances with an explicit family, a meter/certificate candidate, its cost, and what remains. This note does not claim closure.

## 1. Explicit family / instance

**HIGH-P class (high-period run class).** For a truth `S in C_506(L)` with a run class of primitive period `p`, the high-period range is
`p_R(L) < p <= p_high(L)`, where `p_R(L) = floor((L-1-floor(L/2))/2)` and `p_high(L) = floor((L-1)/2)` [imported: [periodic-run-counts-506.md](periodic-run-counts-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)]. At the low threshold `tau = p_R(L)` such a class has `J = 0` (it is not a run window) and therefore fails XREP-RM structural clause (R1); at the high threshold `tau_+ = p_high(L)` it may become a run class.

**Explicit instance HIGH-P** [imported: [highp-witness-506.md](highp-witness-506.md), deterministic seed 50642]. `L=1000`, `h=5100`, `|P|=300`, `P` primitive, `S = base[:2000] + P^inf[0,1100) + base[2000:]` in `C_506(1000)`. Here `p_R(1000)=249 < 300 <= 499 = p_high(1000)`, so `p=300` is in the high-period range. Verified: `dmin(S)=149` (shift 300, start 1971), outside `H_LW`/`H_gamma3`/`W_band`; low threshold gives `J=0` and `(R1)` fails while `(R2),(R3M),(R5),(R6+)` hold; high threshold gives member of `H_RR+` with `J=1`, `r1..r7`, `gap`, `dom` (`Omega=1063/4037`), `gcd_nc=1` all true.

## 2. Meter/certificate candidate

For a high-period instance with a usable run class (`J>=1`, as at the high threshold, or any equivalent run-class certificate), the XREP-RM single-letter (L*) meter and the contiguous-pair route-D meter are certificate candidates [imported: [bal-meter-506.md](bal-meter-506.md) Lemma PM, [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) Lemma LM].

- **Single-letter (L*) route D certificate.** For a letter `b` with run-word count `n_b`, genome count `f_b`, `delta_b = p f_b - n_b h != 0`, and `L' = p floor(L/p)`, the variance condition `L' V_b <= delta_b^2` gives a rounding certificate for `h`/`w` at the Bernstein cost of Lemma LM route D.
- **Pair route D certificate.** For a contiguous pair `q` with `n_q`, `f_q`, `delta_q = p f_q - n_q h != 0`, and `m = p floor((L-1)/p)`, the condition `m V_q <= delta_q^2` gives a rounding certificate with Bernstein cost
  `B_D(q) = ceil((54 rho^2 h^4/(m delta_q^2) + 18 V_q h^4/delta_q^2 + 2(R^2+1) h^2/|delta_q|) * ln(8192))`, `rho=3307/3136`, `R=59/56`.

**HIGH-P witness check (finite, exact).** For the explicit HIGH-P instance (`L'=m=900`):
- No absent letter in `P`; every letter has `delta_b != 0` and `L' V_b <= delta_b^2` (`A: delta=13200`, `C: -32700`, `G: -30900`, `T: 50400`).
- All 16 contiguous pairs occur in `P`, every pair has `delta_q != 0` and `m V_q <= delta_q^2`.
- Cheapest pair is `CC` with `|delta_CC|=43800` and `B_D(CC)=244896 <= 12886097.14` (the current budget reference used by the HIGH-P followup).

Thus the meter/certificate candidate is non-obstructive on this explicit HIGH-P instance: if the structural run-class/common clauses are supplied, route D certifies `h` (and hence the winding) at cost 244896 reads.

## 3. What remains

- **Structural low-threshold obstruction (open in XREP-RM low-threshold form).** HIGH-P has `J=0` at `tau=p_R(L)`, so (R1) fails; HIGH-P is in `R_struct(L)`, not `R_meter(L)`. The meter does not fix this.
- **High-threshold handling (already covered, separate branch).** At `tau_+=p_high(L)` HIGH-P is in `H_RR+` and is listed by the high-threshold XREP-R instance [imported: periodic-run-counts-506.md Proposition HI / HIGH-P block]. This is not a new branch and does not change `c_RM`.
- **Balanced high-period subcase (open).** The route-D certificate requires some `delta_q != 0` (or a letter analogue). A balanced high-period truth would have `delta_q=0` for all pairs (`f_q = (h/p) n_q`); pair-count realizability is necessary but not sufficient and no balanced HIGH-P-parameter `C_506(1000)` instance is constructed, nor is impossibility proved [imported: [balanced-highp-period-506.md](balanced-highp-period-506.md)]. This balanced subcase remains open.
- **No general HIGH-P theorem.** The check is for the explicit witness (and the same finite certificate form). No proof is given that every high-period truth in `C_506` has a nonzero-delta letter/pair satisfying the variance condition, nor that every such truth is structurally listable at low threshold.
- **No closure.** No XREP-RM branch is added, no family-size/count change, no `c_RM` change, no milestone-2 completion claim.

## 4. Evidence / verifier

[verify_506_bl_balanced_highp_meter.py](verify_506_bl_balanced_highp_meter.py) (standard library, `python3 -I`) checks:
- **[A]** HIGH-P instance parameters, high-period range, low-threshold structural failure only at (R1), high-threshold membership/clauses.
- **[B]** Single-letter (L*) route-D certificate for all four letters (`delta_b!=0`, `L' V_b <= delta_b^2`).
- **[C]** Pair route-D certificate for all 16 pairs (`delta_q!=0`, `m V_q <= delta_q^2`), cheapest pair `CC`, `|delta_CC|=43800`, `B_D(CC)=244896 <= 12886097.14`.
- **[D]** Negative/control: witness is not pair-balanced (has nonzero deltas), so this note's meter applies; balanced subcase remains explicitly open (no construction/impossibility claim).
- **[E]** Local link targets resolve.

Run: `python3 -I docs/research/verify_506_bl_balanced_highp_meter.py`.
Mutation: `python3 -I docs/research/verify_506_bl_balanced_highp_meter.py --mutate`.

## Ledger

**Question.** HANDOVER priority 4: add a HIGH-P (high-period) instances/meter note identifying an explicit family, a meter/certificate candidate, cost, and what remains.

**Result.** Explicit HIGH-P family/instance recorded (`L=1000,h=5100,p=300`, high-period range `(p_R(L),p_high(L)]`). Meter/certificate candidate: single-letter (L*) and contiguous-pair route D (nonzero delta + variance condition). For the explicit witness all 4 letters and all 16 pairs satisfy the certificate condition; cheapest pair is `CC` with `B_D(CC)=244896 <= 12886097.14`. Low-threshold obstruction is structural (R1 only), not metrical; high-threshold instance is already covered by XREP-R+. Balanced high-period (`all delta_q=0`) and any general high-period theorem remain open. No branch/c_RM/family-size change, no M2 closure claim.

**Epistemic class.** [proved]: finite certificate/identity checks in verifier blocks [A]-[C] and imported clause definitions. [numerical]: witness parameters, deltas, costs, thresholds. [judgement]: interpretation as meter-non-obstruction with structural/balanced residual. No closure claim.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited/checked results cited above.

**Evidence.** [verify_506_bl_balanced_highp_meter.py](verify_506_bl_balanced_highp_meter.py) (`--mutate` fails every block); [verify_506_m2_highp_followup.py](verify_506_m2_highp_followup.py), [verify_506_highp_witness.py](verify_506_highp_witness.py), [verify_506_balanced_highp_period.py](verify_506_balanced_highp_period.py).

**Failed approaches.** None (finite handling/identification note).

**Recommended next packet.** Either (a) construct a primitive balanced HIGH-P-parameter C_506 instance and test its run-class/meter status, or (b) prove an obstruction for balanced high-period instances from gcd/dominance/gap/variance conditions; both below M2 closure.

**Branch and commit.** `research/506-s51-bl-balanced-highp-meter-20261230`, based on `origin/optimal-noisy`.

Overall for merge into optimal-noisy: **unaudited research**.
