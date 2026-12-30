# Independent audit: bl-balanced-highp-meter-506 (#506 M2)

**Date:** 2026-12-30
**Audit target:** commit `e46d5be1916619a4eae4dfed22e5fa9e9a7260c8` in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_highp_meter_506`
(`docs/research/bl-balanced-highp-meter-506.md` and
`docs/research/verify_506_bl_balanced_highp_meter.py`).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator receives neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
No closure claim, no new branch, no theorem, no Lean proof.

## 0. Verdict

**PASS (defensible, minor caveats).** The note's finite/mathematical claims
check out: the HIGH-P instance parameters and threshold classification match the
imported highp-witness/periodic-run-counts definitions, the single-letter (L*)
and pair route-D certificate conditions hold for the explicit witness, the
Bernstein cost formula is algebraically correct as a route-D instantiation of
Lemma PM(2),(6), and the computed cheapest-pair cost is `B_D(CC)=244896`.
Scope discipline is explicit (not audited, not Lean-checked, no closure,
no branch/c_RM/family-size change). No M2 closure claim is made or implied.

Caveats (not blocking): (1) the note states `dmin(S)=149` as imported/verified;
the audited verifier checks the cited witness pair distance
`(x=1971,d=300)=149` but does not recompute the global minimum — the global
minimum is established by the imported `verify_506_highp_witness.py` (which
computes `dmin` over all shifts). (2) The budget reference
`12886097.14` is not defined inside this note; it is traceable to the existing
HIGH-P followup / BAL-HIGH-P notes (`m2-highp-followup-506.md`,
`bal-highp-506.md`) where the same comparison appears, but the local note could
cite that source more explicitly. (3) The source verifier's mutation model is
the repo-standard one-sentinel-per-block pattern (weak but consistent with
local convention). (4) The content substantially overlaps existing
`bal-highp-506.md` / `m2-highp-followup-506.md`; this is a presentation/scope
overlap, not a correctness defect.

## 1. Checks performed

- Confirmed source commit `e46d5be19` (author/committer Otto Jung, signed
  commit present in source repo) and read the note/verifier.
- Ran the source verifier and its mutation mode in the source worktree:
  `python3 -I docs/research/verify_506_bl_balanced_highp_meter.py` -> `OK: 49 checks passed (5 blocks: A B C D E)`;
  `python3 -I docs/research/verify_506_bl_balanced_highp_meter.py --mutate`
  -> `MUTATION: 5/5 blocks caught`, exit 1.
- Independently recomputed the HIGH-P witness (`random.Random(50642)`,
  4000-letter base, first primitive length-300 word, `S = base[:2000] + P^inf[0,1100) + base[2000:]`): `L=1000, h=5100, |P|=300`, `P` primitive,
  `p_R(1000)=249`, `p_high(1000)=499`, `p in (249,499]`.
- Independently recomputed threshold classification via
  `verify_506_periodic_run_counts.rr_analysis`: low threshold `J=0`, `(R1)` fails,
  `(R2),(R3M),(R5),(R6+)` hold; high threshold `J=1`, member of `H_RR+`,
  `r1,r2,gap,r5,r6,r7` hold, `dom` holds, `Omega=1063/4037`, `gcd_nc=1`.
- Independently checked the witness distance at `(x=1971,d=300)` is 149
  (matching the cited dmin witness; global dmin delegated to highp-witness
  verifier as imported).
- Independently recomputed single-letter stats (`f_b,n_b,delta_b,L' V_b`) for
  `A,C,G,T`: all deltas match note (`13200,-32700,-30900,50400`), all nonzero,
  and `L' V_b <= delta_b^2` holds (`L'=900`).
- Independently recomputed pair stats for all 16 contiguous pairs: all occur in
  `P`, all `delta_q != 0`, all `m V_q <= delta_q^2` (`m=900`), cheapest is
  `CC` with `|delta_CC|=43800`.
- Independently verified Bernstein route-D cost formula algebraically:
  for `t=|delta_q|/(3h^2)`, `sigma^2 <= 3*rho^2/m + V_q`, range bound
  `M=R^2+1`, Bernstein gives
  `n >= (54*rho^2*h^4/(m*delta_q^2) + 18*V_q*h^4/delta_q^2 + 2*(R^2+1)*h^2/|delta_q|) * ln(8192)`,
  matching the note/verifier. Numeric evaluation gives `B_D(CC)=244896`.
- Confirmed budget reference `12886097.14` appears in existing
  `docs/research/m2-highp-followup-506.md` and `docs/research/bal-highp-506.md`
  with the same comparison (provenance traceable).
- Checked balanced-analog control: `ACAACAAACAAC` / `AAC` is primitive and all
  pair deltas are zero, but it is not a HIGH-P-parameter instance.
- Ran `python3 scripts/check-research-docs.py` (PASS).

## 2. Claim audit (summary)

| Claim | Result | Notes |
| --- | --- | --- |
| Scope/epistemic labels | PASS | Explicitly "not audited, not Lean-checked", no new theorem/branch/c_RM/family-size change, no M2 closure. |
| HIGH-P instance parameters | PASS | `L=1000,h=5100,p=300`, primitive, deterministic seed 50642, matches highp-witness construction. |
| Period range / thresholds | PASS | `p_R(1000)=249`, `p_high(1000)=499`, `249 < 300 <= 499`. |
| Low-threshold classification | PASS | `J=0`, (R1) fails; (R2),(R3M),(R5),(R6+) hold by `rr_analysis`. |
| High-threshold classification | PASS | `J=1`, member of `H_RR+`, r1,r2,gap,r5,r6,r7,dom,gcd_nc true, Omega=1063/4037. |
| dmin witness | PASS (caveat) | Witness pair distance 149 at (1971,300) checked; global dmin imported from highp-witness verifier. |
| Single-letter (L*) condition | PASS | All 4 letters present; deltas `13200,-32700,-30900,50400`; `L'V_b <= delta_b^2` for all. |
| Pair route-D condition | PASS | All 16 pairs occur; all deltas nonzero; `m V_q <= delta_q^2` for all. |
| B_D(CC) formula/value | PASS | Bernstein algebra checks out; `|delta_CC|=43800`, `B_D(CC)=244896`. |
| Budget comparison | PASS (caveat) | `244896 <= 12886097.14` is numerically true; number is traceable to existing HIGH-P followup/bal-highp notes but not defined locally. |
| Balanced-subcase residual | PASS | Correctly left open; control example is only a shape sanity check. |
| Original verifier / mutate | PASS | 49 checks pass; `--mutate` exits 1 with 5/5 blocks caught. |

## 3. Evidence

- Source verifier: `python3 -I docs/research/verify_506_bl_balanced_highp_meter.py` -> `OK: 49 checks passed (5 blocks: A B C D E)`.
- Source mutation: `python3 -I docs/research/verify_506_bl_balanced_highp_meter.py --mutate` -> `MUTATION: 5/5 blocks caught`, exit 1.
- Audit verifier: `python3 -I docs/research/verify_506_bl_balanced_highp_meter_audit.py` -> PASS.
- Audit mutation: `python3 -I docs/research/verify_506_bl_balanced_highp_meter_audit.py --mutate` -> exit 1 (all blocks caught).
- `python3 scripts/check-research-docs.py` -> PASS.

## 4. Failed approaches / residual risks

- Did not promote the certificate into a general high-period theorem (out of
  scope; note correctly does not claim this).
- Did not construct or rule out a balanced HIGH-P-parameter C_506 instance.
- Did not re-prove global `dmin(S)=149`; relied on the imported highp-witness
  verifier for the global-minimum claim.

## 5. Recommended next packet

Either (a) construct a primitive balanced HIGH-P-parameter C_506 instance and
test its run-class/meter status, or (b) prove an obstruction for balanced
high-period instances from gcd/dominance/gap/variance conditions; both below M2
closure.

## 6. Ledger

**Question.** Is commit `e46d5be19` (BL-balanced HIGH-P meter/certificate note
and verifier) defensible as a small exact checked M2 note?

**Result.** PASS (defensible, minor caveats). Core finite claims, route-D
algebra, cost computation, and scope discipline check out; caveats are
provenance/local-definition and mutation-strength issues, not mathematical
errors.

**Epistemic class.** audit record (independent recomputation + source-verifier
execution). No new theorem, no closure claim, no branch change.

**Assumptions.** Scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
imported audited/checked modules `verify_506_periodic_run_counts.py` and
`verify_506_highp_witness.py` on `origin/optimal-noisy`.

**Evidence.** This audit note;
[bl-balanced-highp-meter-506.md](bl-balanced-highp-meter-506.md);
[verify_506_bl_balanced_highp_meter.py](verify_506_bl_balanced_highp_meter.py);
[verify_506_bl_balanced_highp_meter_audit.py](verify_506_bl_balanced_highp_meter_audit.py);
commands in §3.

**Failed approaches.** None (audit only).

**Recommended next packet.** Balanced high-period construction/obstruction, below M2 closure.
