# HIGH-P route-D certified subclass (explicit parameters/cost) (#506, M2)

**Status.** Small exact checked note (research note, not audited, not Lean-checked). 2026-12-31, written on `research/506-s51-bl-balanced-highp-followup-20261231` based on `origin/optimal-noisy`. No M2 closure claim.

**Scope lock.** Exactly `epsilon = 1/20` symmetric substitution, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. This note gives one concrete certified HIGH-P subclass with explicit parameters/cost and records the complementary balanced obstruction; it does not close M2.

**Sources.** [bal-meter-506.md](bal-meter-506.md) (Lemma PM, audited PASS with repair R-BALM-1), [bal-highp-506.md](bal-highp-506.md) (HIGH-P witness route-D certification), [highp-witness-506.md](highp-witness-506.md), [periodic-run-counts-506.md](periodic-run-counts-506.md) (high-threshold classification), [m2-highp-followup-506.md](m2-highp-followup-506.md), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved] = direct consequence of cited audited result / finite algebra; [numerical] = finite computation; [judgement] = interpretation. Links are relative to `docs/research/`.

## 0. Fixed HIGH-P shape

Fix the explicit high-period parameters

`L = 1000,  h = 5100,  p = 300,  m = p*floor((L-1)/p) = 900,  tau+ = floor((L-1)/2) = 499`.

These satisfy `p_R(L)=249 < p <= tau+` and `p <= h/4` (`300 <= 1275`) [proved arithmetic]. The common budget scale used below is `c_B*h^4/L = 12,886,097.14` reads at `c_B = 1/52500` (as in [bal-highp-506.md](bal-highp-506.md)) [numerical].

## 1. Certified subclass `HP_D(Delta,Vmax)`

**Definition.** [definition] For `Delta > 0`, `Vmax >= 0`, let `HP_D(Delta,Vmax)` be the set of genomes `S in C_506(L)` with `|S|=h` such that

1. at the high threshold `tau+`, `S` has exactly one run class and that class has period `p = 300` (high-threshold `J=1`), and
2. there exists a contiguous pair `q in {A,C,G,T}^2` with
   `|delta_q(S)| >= Delta`, `V_q(S) <= Vmax`, and `m*V_q(S) <= delta_q(S)^2`,

where `delta_q(S) = p*f_q(S) - n_q(P_S)*h` and `V_q(S)` are the Lemma-PM quantities for the unique run word `P_S` of that class.

This is a concrete subclass of the high-period (`p > p_R(L)`) HIGH-P regime: condition (1) places `S` in the high-threshold `J=1` period-300 shape, and condition (2) is an explicit non-balanced pair certificate.

## 2. Route-D certification (explicit cost)

**Proposition (HIGH-P route-D subclass certificate).** [proved from Lemma PM(6); numerical for the budget comparison] Let `S in HP_D(Delta,Vmax)` and let `q` witness condition (2). Then Lemma PM(6) route D applies to `q`:

- `J=1`, `p=300 <= h/4`, `delta_q(S) != 0`, and `m*V_q(S) <= delta_q(S)^2`;
- the rounding margin gives `|h^ - h| <= 4p/11 = 1200/11 < p/2 = 150`, so the winding number `w = round((h^ - C)/p)` is recovered exactly and the output length is `h`;
- the Bernstein read count at failure probability `2^{-12}` is
  `B_D(q,S) = ceil((54*rho^2*h^4/(m*delta_q(S)^2) + 18*V_q(S)*h^4/delta_q(S)^2 + 2*(R^2+1)*h^2/|delta_q(S)|) * ln(8192))`,
  `rho=3307/3136`, `R=59/56`, and therefore
  `B_D(q,S) <= Bbound(Delta,Vmax) := ceil((54*rho^2*h^4/(m*Delta^2) + 18*Vmax*h^4/Delta^2 + 2*(R^2+1)*h^2/Delta) * ln(8192))`.

*Proof.* Condition (2) supplies the Lemma-PM(6) hypotheses; the margin is the `p <= h/4` branch of Lemma PM(6). The displayed `B_D` is the Bernstein calculation of Lemma PM(6) (variance `Var(Z_q|S) <= 3*rho^2/m + V_q`, precision `|delta_q|/(3h^2)`). Replacing `|delta_q|` by `Delta` and `V_q` by `Vmax` gives the upper bound. ∎

## 3. Explicit parameters and cost table

For `(L,h,p,m)=(1000,5100,300,900)`, `Bbound(Delta,Vmax)` is [numerical]:

| `Delta` | `Vmax` | `Bbound(Delta,Vmax)` | `<= c_B*h^4/L`? |
| ---: | ---: | ---: | :---: |
| 43800 | 0.00018003670952767423 | 244896 | yes |
| 43800 | 0.001 | 291795 | yes |
| 43800 | 0.01 | 806569 | yes |
| 20000 | 0.001 | 1340627 | yes |
| 20000 | 0.01 | 3809533 | yes |
| 10000 | 0.001 | 5263600 | yes |
| 10000 | 0.0002 | 4385767 | yes |
| 5000 | 0.0002 | 17345253 | no |

The budget threshold in the last column is `c_B*h^4/L = 12,886,097.14`.

## 4. Concrete member and sharp obstruction boundary

**Concrete member (HIGH-P witness).** [numerical, finite] The HIGH-P witness of [highp-witness-506.md](highp-witness-506.md) (`L=1000,h=5100,p=300`, deterministic construction `random.Random(50642)`) lies in `HP_D(43800, 0.00018003670952767423)` via `q = CC`: `f_CC=347`, `n_CC=29`, `delta_CC=-43800`, `V_CC=0.00018003670952767423`, `m*V_CC <= delta_CC^2`, and `B_D(CC)=244896 <= 12,886,097.14`.

**Sharp obstruction complement (balanced high-period).** [proved obstruction / open existence] For the same HIGH-P shape, define the balanced complement `HP_bal` as those `S` satisfying condition (1) but with `delta_q(S)=0` for every contiguous pair `q`. On `HP_bal`, Lemma PM route D is obstructed for every pair (no nonzero signal), and Lemma PM route A is obstructed for every pair present in the run word; if in addition every pair is present, no pair route applies at all. This is the exact pair-meter obstruction boundary already isolated in [bal-highp-506.md](bal-highp-506.md) §3. No example of a member of `HP_bal ∩ C_506(L)` is constructed here, and non-existence is not proved.

## 5. What this does not show

- No closure of the high-period class, no closure of M2, and no new XREP-RM branch / no change to `c_RM`.
- The subclass condition is sufficient, not necessary; it does not cover balanced or near-balanced high-period truths (`delta_q` all zero/small) or cases where route D's variance condition fails.
- Only the fixed shape `(L,h,p,m)=(1000,5100,300,900)` is instantiated; the same formula gives analogous subclasses for other admissible high-period parameters but this note does not enumerate them.
- Membership of a genome in `C_506(L)` is assumed/checked only for the named witness; the definition of `HP_D` includes it as a condition.
- No Lean proof, no family-size estimate, no claim about periods above `L/2`.

## 6. Verifier and references

Verifier: [verify_506_highp_routeD_certified_subclass.py](verify_506_highp_routeD_certified_subclass.py) (standard library, `python3 -I`). It checks: [A] fixed parameters and margin arithmetic; [B] `Bbound` formula/table values and budget comparisons; [C] HIGH-P witness membership in `HP_D(43800, V_CC)` and exact `B_D(CC)`; [D] balanced-complement obstruction on a synthetic purely-periodic period-300 word (`delta_q==0` for all q, every pair present); [E] local link targets exist. `--mutate` makes one block fail and exits 1.

Run: `python3 -I docs/research/verify_506_highp_routeD_certified_subclass.py`.

## Ledger

**Question.** HANDOVER priority 4 (small exact note for #506 M2): give one concrete HIGH-P certified subclass with explicit parameters/cost, or a sharp obstruction.

**Result.** For fixed high-period shape `(L,h,p,m)=(1000,5100,300,900)`, the class `HP_D(Delta,Vmax)` (high-threshold `J=1` period-300, some pair with `|delta_q|>=Delta`, `V_q<=Vmax`, `m*V_q<=delta_q^2`) is route-D certified by Lemma PM(6) with explicit cost `B_D <= Bbound(Delta,Vmax)`; the table gives concrete budget-feasible parameter points (e.g. `Delta=20000,Vmax=0.01 => 3,809,533 <= 12,886,097`). The HIGH-P witness is a concrete member (`CC`, `Delta=43800`, `Vmax=0.000180...`, cost `244,896`). The complementary balanced subclass `HP_bal` (all `delta_q==0`) is a sharp pair-meter obstruction boundary; no `HP_bal ∩ C_506(L)` member is constructed.

**Epistemic class.** [proved]: route-D applicability/margin/cost-form implication from Lemma PM(6). [numerical]: table values, witness membership/cost, synthetic balanced obstruction check. [judgement]: budget-feasibility reading.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited Lemma PM [bal-meter-506.md](bal-meter-506.md); HIGH-P witness construction [highp-witness-506.md](highp-witness-506.md).

**Evidence.** [verify_506_highp_routeD_certified_subclass.py](verify_506_highp_routeD_certified_subclass.py) (`--mutate` fails every block).

**Failed approaches.** A naive bound using only `m*V_q <= delta_q^2` (eta=1) is too loose (dominated by `18*h^4/m`) and does not show budget feasibility; the subclass therefore records the explicit `(Delta,Vmax)` cost bound instead.

**Recommended next packet.** Either prove/construct a balanced high-period truth (`HP_bal ∩ C_506`) or prove impossibility; or extend the certified subclass to a parameterized family over varying `(h,p)` with explicit cost scaling. Each remains below M2 closure.

**Branch and commit.** `research/506-s51-bl-balanced-highp-followup-20261231`, based on `origin/optimal-noisy`.
