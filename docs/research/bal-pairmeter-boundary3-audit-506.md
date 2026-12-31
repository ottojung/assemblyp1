# Independent audit: bal-pairmeter-boundary3-506 (#506 M2)

**Date:** 2026-12-31
**Audit target:** commit `bd65c58f187c24ee1f84b9d98f48a11c952a1d25` in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/repo`
(`docs/research/bal-pairmeter-boundary3-506.md` and
`docs/research/verify_506_bal_pairmeter_boundary3.py`), branch
`research/506-s51-bal-pairmeter-boundary3-20261231` (not on `origin/optimal-noisy`).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator receives neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
No closure claim, no new theorem beyond the note's Lemma B3, no Lean proof.

## 0. Verdict

**PASS (defensible, minor caveats).** The note's finite/mathematical claims
check out: the witness parameters (`S=AAAAACAACAAC`, `P=AAAC`, `h=12`, `p=4`,
`L=8,9`) match the imported `rr_analysis` classification (`C_506/H_RR+`, `J=1`,
`r1,r2,gap,dom,r5,r6,r7,c506` true, `gcd_nc=1`), the witness is primitive and
non-pure with max contiguous `P`-run 6, all 16 pair deltas and all 64 triple
deltas are zero, and the `r=4=p` 4-gram deltas/route conditions match the
stated table (`AAAA/CAAC` route-A shape with `V_q <= f_q^2/(h*m_4)`;
`AAAC/CAAA` route-D shape with `m_4*V_q <= delta_q^2`; `AACA/ACAA` balanced).
The Lemma B3 profile identity is algebraically correct; the `r>=p` purity
implication is correct (a small Fine-Wilf/periodicity step is compressed in the
prose but the conclusion holds). Scope discipline is explicit (not audited, not
Lean-checked, no closure, no M2 claim). No M2 closure claim is made or implied.

Caveats (not blocking): (1) Lemma B3(2) compresses the uniqueness-of-successor
argument for the case `r==p`: it needs that no two distinct rotations of a
primitive period-`p` word share the same `(r-1)= (p-1)` prefix/suffix overlap.
This follows by the periodicity lemma/Fine-Wilf (a common prefix of length
`p-1` under shift `d` gives period `gcd(d,p)=p` by primitivity), so the
conclusion is correct; the finite exhaustive families in the verifier cover the
relevant small cases including `p=4,h=8,r=4`. (2) The note labels `r=4`
nonzero cases as route A/route D and "algebraically certified" but checks only
the delta/shape and variance-margin inequalities, not the full Lemma-PM
rounding preconditions or sample concentration. In particular Lemma PM route D
assumes `p < h/2` (weak form) or `p <= h/4` (strong form); this witness has
`p=4,h=12`, so `p<h/2` holds but `p<=h/4` does not. The note already qualifies
this as "delta-level certification condition only, not budget-feasible" / "not
sample-concentration/budget certificates". (3) The source verifier's mutation
model is the repo-standard one-sentinel-per-block pattern (weak but consistent
with local convention). (4) The note references `bal-pairmeter-boundary2-506`
in text but discloses it is not on `origin/optimal-noisy`; there is no broken
markdown link.

## 1. Checks performed

- Confirmed target commit `bd65c58f1` (`research: BAL pair-meter boundary3 (#506 M2)`,
  author/committer Otto Jung, co-authored by Iceman Free (OpenCode)) and read the
  note/verifier.
- Ran the source verifier in the audit worktree after copying the two target files
  from `bd65c58f1` onto `origin/optimal-noisy`:
  `python3 -I docs/research/verify_506_bal_pairmeter_boundary3.py`
  -> `OK: 440 checks passed (5 blocks: A B C D E)`.
- Ran source mutation:
  `python3 -I docs/research/verify_506_bal_pairmeter_boundary3.py --mutate`
  -> `MUTATION: 5 failures induced (expected >=1)`, exit 1.
- Independently recomputed witness parameters and `rr_analysis(S,L,p_high(L),kS(h,L),need_c506=True)`
  for `L=8,9`: `member/gap/dom/r1/r2/r5/r6/r7/c506` true, `J=1`, `gcd_nc=1`.
- Independently recomputed primitivity/non-purity and max contiguous `P`-run (6).
- Independently recomputed all 16 pair and 64 triple cyclic-count deltas
  (`delta_q = p*f_q - n_q*h`): all zero.
- Independently recomputed all `r=4` 4-gram deltas and the route-A/route-D
  variance-margin inequalities at `L=8,9` (`m_4=4`): matched the note exactly.
- Independently checked Lemma B3 finite/profile identity on the witness and the
  small exhaustive `p=4,h=8,P=AAAC,r=4` family (65536 words): exactly 4
  rotations share the pure 4-gram profile; every profile-equal word is a
  rotation of `P^2`.
- Independently re-ran the exhaustive channel/start/read mean-identity check for
  the selected `r=2,3,4` cases (`L=8`) and `L=7` spot cases in the audit
  verifier.
- Checked scope/overclaim markers and local link targets.
- Ran `python3 scripts/check-research-docs.py` (PASS).

## 2. Claim audit (summary)

| Claim | Result | Notes |
| --- | --- | --- |
| Scope/epistemic labels | PASS | Explicitly not audited/not Lean-checked, no new theorem beyond Lemma B3, no closure/milestone/Lean claim. |
| Witness parameters/classification | PASS | `S=AAAAACAACAAC, P=AAAC, h=12,p=4,L=8,9`, primitive/non-pure, J=1, C_506/H_RR+, max P-run 6. |
| Lemma B3(1) profile identity | PASS | Algebraically immediate (`delta_q=0 iff f_q=(h/p)n_q`; `n_q` is pure-profile count). |
| Lemma B3(2) purity implication | PASS (caveat) | Correct conclusion; proof compresses Fine-Wilf/periodicity uniqueness step for successor edge. |
| r=2 all 16 pair deltas zero | PASS | Independent recomputation matches. |
| r=3 all 64 triple deltas zero | PASS | Independent recomputation matches. |
| r=4 nonzero/balanced pattern | PASS | Exactly `AAAA,AAAC,CAAA,CAAC` nonzero; `AACA,ACAA` zero; values match. |
| r=4 route-A/route-D margin conditions | PASS (caveat) | Variance/margin inequalities hold for `L=8,9`; note correctly does not claim sample/budget certificate. |
| Mean identity exhaustive checks | PASS | Selected cases reproduced independently (finite exhaustive check, not a proof). |
| Local links / provenance disclosure | PASS | All markdown link targets resolve on `origin/optimal-noisy`; boundary2 absence disclosed. |
| No closure/overclaim | PASS | Explicit non-claims present; no M2 closure implied. |
| Source verifier / mutate | PASS | 440 checks pass; `--mutate` exits 1 (5 blocks induced). |

## 3. Evidence

- Source verifier: `python3 -I docs/research/verify_506_bal_pairmeter_boundary3.py` -> `OK: 440 checks passed (5 blocks: A B C D E)`.
- Source mutation: `python3 -I docs/research/verify_506_bal_pairmeter_boundary3.py --mutate` -> `MUTATION: 5 failures induced (expected >=1)`, exit 1.
- Audit verifier: `python3 -I docs/research/verify_506_bal_pairmeter_boundary3_audit.py` -> `OK: 185 checks passed (5 blocks: A B C D E)`.
- Audit mutation: `python3 -I docs/research/verify_506_bal_pairmeter_boundary3_audit.py --mutate` -> exit 1 (5 failures induced).
- `python3 scripts/check-research-docs.py` -> PASS.

## 4. Failed approaches / residual risks

- Did not promote the `r=p` delta-level condition into a budget-feasible route-A/route-D
  sample certificate (out of scope; note correctly disclaims this).
- Did not prove a general balanced C_506 theorem; this is one explicit witness plus a small
  structural lemma.
- Did not audit the imported `verify_506_periodic_run_counts.py` / Lemma-PM implementation
  beyond using it as an existing dependency; it is already on `origin/optimal-noisy`.
- Did not resolve the larger BAL/budget question.

## 5. Recommended next packet

A budget-feasible `r=p` (or combined) meter for an explicit balanced small-`p`
mixed regime with explicit `c_B h^4/L` comparison, or an explicit obstruction
showing the `r>=p` delta certificate cannot be made budget-feasible in that
regime. Both remain below M2 closure.

## 6. Ledger

**Question.** Is commit `bd65c58f1` (BAL pair-meter boundary3: triple-blind
`C_506` witness and `r>=p` purity boundary) defensible as a small exact checked
M2 note?

**Result.** PASS (defensible, minor caveats). The witness, delta tables,
route-margin inequalities, profile-identity/purity-boundary lemma, scope
discipline, and verifier behavior check out. Caveats are a compressed
Fine-Wilf uniqueness step in Lemma B3(2)'s prose, route-labeling without full
rounding/budget preconditions (already disclaimed), and weak one-sentinel
mutation checks.

**Epistemic class.** audit record (independent recomputation + source-verifier
execution + audit verifier). No new theorem, no closure claim, no branch change.

**Assumptions.** Scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
imported `verify_506_periodic_run_counts.py` on `origin/optimal-noisy`;
epsilon=1/20 exact channel as stated.

**Evidence.** This audit note;
[bal-pairmeter-boundary3-506.md](bal-pairmeter-boundary3-506.md);
[verify_506_bal_pairmeter_boundary3.py](verify_506_bal_pairmeter_boundary3.py);
[verify_506_bal_pairmeter_boundary3_audit.py](verify_506_bal_pairmeter_boundary3_audit.py);
commands in §1 and §3.

**Failed approaches.** None (audit only).

**Recommended next packet.** Budget-feasible `r=p` meter or explicit budget obstruction for the balanced small-`p` mixed regime, below M2 closure.

**Branch and commit.** `audit/506-s51-bal-pairmeter-boundary3-20261231` (this audit), based on `origin/optimal-noisy`.
