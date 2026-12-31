# Independent audit: BL-balanced HIGH-P certified family note/verifier (#506 M2)

**Status.** Independent audit note (research-only, not Lean-checked). 2026-12-31, on `research/506-s51-bl-balanced-highp-inst-audit-20261231` (based on `origin/optimal-noisy`). Audit target: commit `587cac4e3` (`docs/research/bl-balanced-highp-inst-506.md`, `docs/research/verify_506_bl_balanced_highp_inst.py`). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), exactly `epsilon=1/20`. No milestone-2 closure claim.

## Verdict

**PASS (defensible as a small finite certified-family research note).** No theorem/scope/cost defect found that breaks the stated claims. The note is explicitly scoped as a finite family of three instances (not a HIGH-P class theorem), makes no M2 closure / no XREP-RM / no `c_RM` change claim, and its pinned parameters/costs reproduce independently.

## What was checked

- **Original verifier reproduced.** `python3 -I docs/research/verify_506_bl_balanced_highp_inst.py` -> `OK: 110 checks passed (5 blocks: A B C D E)` (exit 0). `--mutate` -> 5/5 block mutations caught (exit 1: `MUT: family size`, `MUT: low J`, `MUT: B`, `MUT: pure repetition primitive`, `MUT: missing link`).
- **Family reconstruction / classification (independent).** The three deterministic instances reconstruct exactly (`HIGH-P` = `VHP.make_highp()`, v2/v3 = seed 50643/50644, base 4000, period 300, run_len 1100, split 2000). For each: `L=1000`, `h=5100`, `p=300`, `p_R(1000)=249 < p <= 499=p_high(1000)`, `h>=2L`, `S,P` primitive, `S in C_506(1000)`, low threshold (`tau=p_R(L)`) gives `J=0` and `r1=False`, high threshold (`tau+=p_high(L)`) gives `H_RR+` member with `J=1` and `r7=True` and a class of period 300.
- **Pair-meter costs (independent exact/rational V_q).** For each instance (`m = p*floor((L-1)/p)=900`, `p<=h/4`): all 16 contiguous-pair `n_q>0` (route A unavailable), all 16 `delta_q = p*f_q - n_q*h != 0`, and the route-D spatial-variance condition `m*V_q <= delta_q^2` holds for all 16 pairs (checked with exact rational `V_q`, not only float). Best route-D pairs/costs reproduce exactly:
  - HIGH-P: `CC`, `delta=-43800`, `B_D=244896`.
  - v2 seed 50643: `GG`, `delta=-50700`, `B_D=184941`.
  - v3 seed 50644: `AC`, `delta=-40800`, `B_D=279556`.
- **Formula / constants / budget.** `B_D(q)` matches the Lemma-PM route-D Bernstein derivation: `t=|delta_q|/(3h^2)`, `Var(Z_q|S) <= 3*rho^2/m + V_q`, range `R^2+1`, giving `ceil((54*rho^2*h^4/(m*delta_q^2) + 18*V_q*h^4/delta_q^2 + 2*(R^2+1)*h^2/|delta_q|) * ln(8192))` with `rho=3307/3136`, `R=59/56`. Manual recomputation gives HIGH-P CC `B_D=244896`. Budget `c_B*h^4/L = (1/52500)*5100^4/1000 = 90202680/7 = 12,886,097.142857...`, so all three costs are well below budget. Rounding margin `4p/11 = 1200/11 < 150 = p/2`.
- **Balanced obstruction algebra.** `delta_q == p*f_q - n_q*h` identity and `delta_q==0 iff f_q == (h/p)*n_q` hold on the checked instances. Pure repetition `P^4` (`P=AAC`) is non-primitive (outside `C_506`). The BHP-W witness (`S=AAACAC`, `P=AAC`) is primitive and has all 16 `delta_q==0` (pair-composition obstruction is not vacuous); BHP-W is a small-parameter witness only, not a `C_506(1000)` HIGH-P-parameter instance.
- **Scope / docs hygiene.** Note states "research note, not audited, not Lean-checked", "No new theorem", "no milestone-2 closure claim", "does not add an XREP-RM branch", "no `c_RM` change", finite family only, balanced HIGH-P-parameter construction/obstruction remains open. All local link targets named by the note/verifier exist. `python3 scripts/check-research-docs.py` passes.

## Residual risks / non-defects

- The original verifier hardcodes `L=1000` inside `pair_stats` (`m = p * ((1000 - 1) // p)`); this matches the note's fixed-`L` scope and is not a defect for the stated claim.
- `V_q` is computed in float in the original verifier; the audited route-D condition has ample margin and was independently confirmed with exact rational arithmetic.
- The balanced-HIGH-P "Eulerian/realizable at the pair-count level" remark is an imported/scoped claim (cited to balanced-highp-period note) and is not used as a closure argument here.
- This audit does **not** promote the result to M2 closure, does **not** generalize beyond the three explicit instances, and does **not** address balanced HIGH-P construction/obstruction.

## Evidence

- Original: `python3 -I docs/research/verify_506_bl_balanced_highp_inst.py` (PASS), `--mutate` (exit 1, 5/5).
- Audit: `python3 -I docs/research/verify_506_bl_balanced_highp_inst_audit.py` (PASS), `--mutate` (exit 1).
- Docs: `python3 scripts/check-research-docs.py` (PASS).
