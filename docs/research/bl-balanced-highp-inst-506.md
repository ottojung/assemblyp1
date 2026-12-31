# BL-balanced HIGH-P certified instances (route-D pair meter) and the balanced obstruction (#506, M2)

**Status.** Small exact checked step (research note, not audited, not Lean-checked). 2026-12-31, written on `research/506-s51-bl-balanced-highp-inst-20261230` based on `origin/optimal-noisy`. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No new theorem, no milestone-2 closure claim, no Lean claim, no change to `c_RM`/`R_struct`/`R_meter`/`H_RM`.

## 0. Question

HANDOVER priority 4 (HIGH-P, high-period instances): give an explicit HIGH-P certified instance/family, or a sharp obstruction, with explicit parameters/cost/what remains. This note packages a small finite certified family under the existing BAL pair-meter route D, and records the sharp balanced obstruction boundary. It does not add an XREP-RM branch.

Sources: [bal-highp-506.md](bal-highp-506.md), [highp-witness-506.md](highp-witness-506.md), [balanced-highp-witness-506.md](balanced-highp-witness-506.md), [balanced-highp-period-506.md](balanced-highp-period-506.md), [bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md).

## 1. HIGH-P regime (imported)

Fix `L=1000` (so `p_R(L)=249`, `p_high(L)=floor((L-1)/2)=499`). A HIGH-P instance here is a primitive circular genome `S` in the long range `h >= 2L` with one planted primitive periodic run word `P` of period `p` satisfying `p_R(L) < p <= p_high(L)`, such that the low-threshold periodic-run analysis (`tau=p_R(L)`) gives `J=0` and `(R1)` fails, while the high-threshold analysis (`tau+=p_high(L)`) makes it a member of `H_RR+` with `J=1` and `r7=True` (the classification of [periodic-run-counts-506.md](periodic-run-counts-506.md) / [highp-witness-506.md](highp-witness-506.md)).

The BAL pair meter (Lemma PM, [bal-meter-506.md](bal-meter-506.md)) has route D available for a `J=1` run class of period `p` when, for some contiguous pair `q`, `delta_q := p f_q - n_q h != 0`, `p <= h/4`, and `m V_q <= delta_q^2` (`m = p*floor((L-1)/p)`), with rounding margin `|h^-h| <= 4p/11 < p/2` and Bernstein cost

`B_D(q) = ceil((54 rho^2 h^4/(m delta_q^2) + 18 V_q h^4/delta_q^2 + 2(R^2+1) h^2/|delta_q|) * ln(8192))`,

`rho=3307/3136`, `R=59/56`. Route A (an absent pair in the run word) is unavailable when every `n_q>0`.

## 2. Explicit certified finite family

The following three explicit deterministic instances are constructed by the same template as HIGH-P (`rng = random.Random(seed)`, 4000 base letters, first primitive word of length `p`, `S = base[:split] + P^inf[0,run_len) + base[split:]`). All are checked by [verify_506_bl_balanced_highp_inst.py](verify_506_bl_balanced_highp_inst.py).

| name | seed | `h` | `p` | low thr. (`J`, R1) | high thr. (`H_RR+`, `J`, r7) | all `n_q>0` | all `delta_q!=0` | route D all 16 | cheapest `q` | `delta_q` | `B_D(q)` | budget `c_B*h^4/L` (`c_B=1/52500`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| HIGH-P | 50642 | 5100 | 300 | (0, false) | (true, 1, true) | yes | yes | yes | CC | -43800 | 244896 | 12886097.14 |
| HIGH-P-v2-seed50643 | 50643 | 5100 | 300 | (0, false) | (true, 1, true) | yes | yes | yes | GG | -50700 | 184941 | 12886097.14 |
| HIGH-P-v3-seed50644 | 50644 | 5100 | 300 | (0, false) | (true, 1, true) | yes | yes | yes | AC | -40800 | 279556 | 12886097.14 |

For every row: `p_R(1000)=249 < p <= 499=p_high(1000)`, `S in C_506(1000)`, the run word is primitive, `m = p*floor((L-1)/p) = 900` (for `p=300`), `p <= h/4`, and the route-D spatial-variance condition `m V_q <= delta_q^2` holds for all 16 contiguous pairs. The displayed `B_D(q)` is the cheapest pair's Bernstein read count; it is below the `c_B*h^4/L` budget scale. The rounding margin is `4p/11 = 1200/11 < 150 = p/2`, so the winding number is recovered exactly.

This is an explicit finite certified family (three instances), not a theorem over all HIGH-P instances.

## 3. Sharp obstruction (balanced boundary)

The route-D condition fails for a pair exactly when `delta_q = 0`, equivalently `f_q = (h/p) * n_q` (Lemma BHP-1, [balanced-highp-witness-506.md](balanced-highp-witness-506.md)). The balanced boundary is therefore:

- **Sharp obstruction.** If a HIGH-P-regime truth has `delta_q = 0` for every contiguous pair `q` (all pair counts proportional to the run word), then route D is unavailable for every pair and route A is also unavailable whenever every `n_q>0`. The BAL pair meter gives no certification on such a truth.
- Pure repetition `S=P^(h/p)` is algebraically balanced but non-primitive for `h/p>=2`, hence outside `C_506` (Lemma BHP-2).
- A primitive non-pure-periodic balanced pair-composition witness exists at small parameters (`S=AAACAC`, `P=AAC`, all `delta_q=0`; Witness BHP-W), so the balanced obstruction is not vacuous as a pair-count phenomenon.
- For HIGH-P parameters (`p=300`, `h=5100`), the balanced target `f_q = 17*n_q` is Eulerian/realizable at the pair-count level, but no primitive balanced `C_506(1000)` HIGH-P-parameter instance with a period-300 run and all `H_RR+` clauses is constructed, and no impossibility proof is known ([balanced-highp-period-506.md](balanced-highp-period-506.md)). This remains open.

## 4. What remains

- **Family/generalization.** This note certifies three explicit instances only. A general certificate for the HIGH-P class would need either a proof that every HIGH-P-regime `C_506` truth has some pair with route-D-valid nonzero `delta_q` at budget, or an explicit balanced HIGH-P-parameter counterexample/witness.
- **Balanced HIGH-P construction/obstruction.** Construct a primitive balanced HIGH-P-parameter `C_506(1000)` truth (all `delta_q=0`, period-300 run, `H_RR+` clauses) or prove an obstruction from gcd/dominance/gap/primitivity. Either outcome is below M2 closure.
- **Beyond pairs.** The obstruction concerns the contiguous-pair meter only; a longer-`r` or combined meter is out of scope here.
- No XREP-RM branch is added, no `c_RM` change, no closure of BAL/TWO/SHADOW/SAMECTX/(R5)/(R6+)/`h=L`/HIGH-P.

## 5. Verifier

[verify_506_bl_balanced_highp_inst.py](verify_506_bl_balanced_highp_inst.py) (stdlib only, `python3 -I`) checks:

- **[A]** family reconstruction (3 instances), distinct names, original HIGH-P equality, parameter ranges (`p` in `(p_R(L),L/2]`, `h>=2L`), primitivity.
- **[B]** HIGH-P regime classification for every instance: `C_506`, low-threshold `J=0` and `r1=False`, high-threshold `H_RR+` member with `J=1` and `r7=True`, and a high-threshold class of period `p`.
- **[C]** pair-meter certification for every instance: all 16 `n_q>0`, all 16 `delta_q!=0`, route-D condition holds for all 16 pairs, pinned cheapest pair/delta/Bernstein cost, and `B_D <= c_B*h^4/L`.
- **[D]** sharp obstruction algebra: `delta_q = p f_q - n_q h` identity, balanced-iff condition, pure repetition non-primitive, primitive balanced BHP-W witness.
- **[E]** local link targets exist.

Run: `python3 -I docs/research/verify_506_bl_balanced_highp_inst.py`. Mutation: `python3 -I docs/research/verify_506_bl_balanced_highp_inst.py --mutate`.

## Ledger

- **Question.** Give one explicit HIGH-P certified instance/family or a sharp obstruction, with explicit parameters/cost/what remains (#506 M2, HIGH-P / balanced boundary).
- **Result.** Three explicit deterministic HIGH-P-regime instances (`L=1000`, `h=5100`, `p=300`) are certified by BAL pair-meter route D: in each, low threshold gives `J=0`/(R1) fail, high threshold gives `H_RR+` with `J=1`, all 16 run-word pairs occur, all 16 deltas are nonzero, route D applies to all 16 pairs, and the cheapest Bernstein costs are `244896`, `184941`, `279556` (all `<= c_B*h^4/L = 12,886,097.14`). The sharp obstruction is the balanced boundary `delta_q=0` for all `q` (`f_q=(h/p)n_q`): route D and route A then fail; pure repetition is non-primitive but a primitive balanced pair-composition witness exists, while a balanced HIGH-P-parameter `C_506(1000)` instance remains open.
- **Epistemic class.** [proved]: algebraic identities (delta/balanced equivalence, pure-repetition non-primitivity), route-D applicability logic as imported from Lemma PM. [numerical]: the three instance classifications, pair counts/deltas/variances, and Bernstein costs. [judgement]: budget-scale comparison uses the project `c_B>=1/52500` convention; "family" means this finite explicit set only. No closure claim.
- **Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited results of [bal-meter-506.md](bal-meter-506.md), [bal-highp-506.md](bal-highp-506.md), [highp-witness-506.md](highp-witness-506.md), [balanced-highp-witness-506.md](balanced-highp-witness-506.md), [periodic-run-counts-506.md](periodic-run-counts-506.md).
- **Evidence.** [verify_506_bl_balanced_highp_inst.py](verify_506_bl_balanced_highp_inst.py) (`OK`, `--mutate` fails every block); [verify_506_bal_highp.py](verify_506_bal_highp.py), [verify_506_highp_witness.py](verify_506_highp_witness.py), [verify_506_periodic_run_counts.py](verify_506_periodic_run_counts.py).
- **Failed approaches.** No new construction beyond the deterministic HIGH-P template; balanced HIGH-P-parameter `C_506` construction/obstruction not attempted here.
- **Recommended next packet.** Either (a) prove a general non-balance/route-D condition for HIGH-P-regime truths under explicit hypotheses, or (b) construct/rule out a primitive balanced HIGH-P-parameter `C_506(1000)` instance satisfying `H_RR+` clauses. Both below M2 closure.

**Overall for merge into optimal-noisy: unaudited research.**
