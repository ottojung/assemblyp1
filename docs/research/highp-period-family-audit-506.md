# Audit: HIGH-P period-family certificate/obstruction note (epsilon=1/20, #506 M2)

**Status.** Independent audit note (not Lean-checked). 2026-12-30.
**Verdict: PASS (defensible finite certificate/obstruction record; no M2 closure).**

Audited commit: `8e23be8207503f7eea707a63651d66498e13339d`
(`research/506-s51-bl-balanced-highp-family-20261230`, source worktree
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_highp_family_506`).

Audited artifacts:
- [highp-period-family-506.md](highp-period-family-506.md)
- [verify_506_highp_period_family.py](verify_506_highp_period_family.py)

Audit verifier:
- [verify_506_highp_period_family_audit.py](verify_506_highp_period_family_audit.py)

## Scope check

The audited note stays inside the #506 M2 scope lock
([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)):
exactly `epsilon=1/20`, finite explicit family only, no new XREP-RM branch,
no `c_RM`/`R_struct`/`R_meter`/family-count change, no Lean proof, no M2
closure claim. It labels claims as proved/imported/numerical-finite/judgement
and states "not audited, not Lean-checked" in the original header.

## What was independently rechecked

Independent recomputation (stdlib, deterministic `Random(50642)` recipe,
`verify_506_periodic_run_counts` imported as the existing checked base) confirms:

1. **Parameters/budget.** `L=1000`, `h=5100`, `seed=50642`, `base_len=4000`,
   `run_len=1100`, `start=2000`, `Pset={260,300,340,380,420,460,499}`.
   `p_R(1000)=249`, `p_high(1000)=499`, all `p in (p_R(L), p_high(L)]`.
   Budget `c_B*h^4/L = (1/52500)*5100^4/1000 = 12886097.142857142`.

2. **Construction/low threshold (all 7 members).** `P` primitive, `S` primitive,
   `S in C_506(1000)`. At low threshold `tau=p_R(1000)=249`: `J=0`, `R1` fails,
   `R2,R3M/gap,R5,R6+` hold (structural obstruction).

3. **High threshold (all 7 members).** At `tau_+=p_high(1000)=499`: `J=1`,
   unique detected run class of period `p`, `member=True`, and common clauses
   `r1,r2,gap,r5,r6,dom,c506` hold.

4. **R7 split (finite).** `R7` is true for `p=260,300` and false for
   `p=340,380,420,460,499` (matches the note's table exactly). This confirms
   the note's "H_RR+ (R7-including high-threshold instance)" obstruction for
   larger checked periods.

5. **Route-D pair certificate candidate (all 7 members).** For every checked
   `p`, `m=p*floor((L-1)/p)` matches, all 16 contiguous pairs have `n_q>0`,
   all `delta_q = p*f_q - n_q*h != 0`, and `m*V_q <= delta_q^2` holds for all
   16 pairs. Cheapest-pair costs match exactly:

   | p | m | best | |delta_q| | B_D | <= budget |
   |---:|---:|:---:|---:|---:|:---:|
   | 260 | 780 | CC | 41340 | 313044 | yes |
   | 300 | 900 | CC | 43800 | 244896 | yes |
   | 340 | 680 | CC | 54400 | 208960 | yes |
   | 380 | 760 | CC | 56840 | 173371 | yes |
   | 420 | 840 | CC | 59100 | 146996 | yes |
   | 460 | 920 | CC | 53160 | 164292 | yes |
   | 499 | 998 | GA | 53023 | 153135 | yes |

## Findings

- **No mathematical/cost defect found.** The recomputed construction, threshold
  facts, R7 split, pair counts, deltas, route-D condition, and Bernstein costs
  match the note/verifier.
- **Minor naming clarity (non-blocking).** The note uses "common H_RR
  membership" / `member=True` alongside the explicit clause list while also
  noting that H_RR+ is the R7-including instance. This is defensible because the
  note separates R7, lists the checked clauses, and explicitly states the R7
  obstruction; `rr_analysis` does return `member=True` with `r7=False` for
  `p>=340`. No repair needed.
- **Reference naming (non-blocking).** "Lemma PM route D" is informal route
  naming; the note gives the explicit condition (`delta_q!=0`, `mV_q<=delta_q^2`)
  and cites `bal-meter-506.md` / Lemma PM. Defensible.
- **Scope hygiene.** No M2 closure claim, no new XREP-RM branch, no constant
  changes; balanced-delta high-period case remains open.

## Evidence

```bash
python3 -I docs/research/verify_506_highp_period_family.py
python3 -I docs/research/verify_506_highp_period_family.py --mutate   # exits 1
python3 -I docs/research/verify_506_highp_period_family_audit.py
python3 -I docs/research/verify_506_highp_period_family_audit.py --mutate  # exits 1
python3 scripts/check-research-docs.py
```

## Audit verdict

**PASS.** The audited note is a defensible finite certificate/obstruction
record for the stated explicit family at `epsilon=1/20`. It does not close M2.
