# Audit: two-block certificates / XREP-2 saved result (#506 M2)

**Date:** 2027-01-01 (Antonina session 51, packet `two_block_certificates_audit_506`).
**Audit target (saved branch):** `origin/research/two-block-certificates-506` at `78dcc0197b36ba3602d00d6a5b5cf7fc4dd81eed` ("Research handover (#506): two-block certificates and XREP-2, unaudited, unmerged"). Files at target: `docs/research/two-block-certificates-506.md` and `docs/research/verify_506_two_block_certificates.py` only.
**Local worktree result audited:** `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/two_block_certificates_506` at `7f082d9d7` ("research: restore full two-block certificates verifier (#506 M2)"), based on `origin/optimal-noisy` (`12713e71c`). Its `two-block-certificates-506.md` contains the R-TBC-1..R-TBC-5 repairs and band-obstruction §10; its `verify_506_two_block_certificates.py` is byte-identical to the repaired verifier on `origin/optimal-noisy`.
**Base checked:** `origin/optimal-noisy` (`12713e71c`). Audit branch: `audit/506-s51-two-block-certificates-20270101` (this worktree), based on `origin/optimal-noisy`.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (#506 milestone 2 only: exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre, unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing/output). No other noise rates, no general lower bound, no milestone completion claimed.

## Verdict

**PASS with repairs R-TBC-1..R-TBC-5 (repairs already present in the audited local/optimal-noisy version; no new repair needed).**

The saved branch `78dcc019` is an unaudited handover with real moderate/low defects (R-TBC-1..R-TBC-5) already recorded by the existing review [two-block-certificates-506-review.md](two-block-certificates-506-review.md) on `origin/optimal-noisy`. The local worktree / optimal-noisy repaired version fixes those defects. Independent re-check of the diff, constants, witnesses, scope, and verifiers supports the repaired claims at the note's stated epistemic labels. This is not a milestone-2 closure claim.

## What was checked

1. **Scope lock / no overclaim.** The note is confined to the #506 M2 5% common-`L` primitive circular singleton-fibre setting and the `O(nL)` worst-case word-RAM target. It does not claim other noise rates, no fixed-`L` extension, heterogeneous read lengths, practical benchmarks, exact leading constants, a general lower bound, or milestone completion. The repaired status says "audited (PASS with repairs...); not Lean-checked" and keeps Theorem X2 / witness / obstruction claims local.
2. **Saved-branch defect confirmation (R-TBC-1..R-TBC-5).** Compared `origin/research/two-block-certificates-506@78dcc019` against the repaired note on `origin/optimal-noisy`/local worktree:
   - R-TBC-1 (moderate): saved branch used the wrong family-size/work-count/constant story (`c_X2 = 1.1e11`, `m_2 = B(k,e_2,8192HL)`, full-regime relay `20VL`). Repaired version fixes natural placement, gives `(G_2) <= hL^2`, `m_2 = B(k,e_2,8192HL^2)`, per-read relay `2L^2+31VL+3L+4V`, and recomputed constants `c_X2 = 1.5e11`, exact max `1.16819e11` at `(512,2)`, added max `8.17146e10` at `(524,2)`, majorant `A=8.1910e10`, `G` max `8.29085e10` at `k=42`, bound `1.4066e11 < c_X2`, tail `2.583e-16`. This is a real arithmetic/family-size repair; asymptotic `O(nL)` shape is unchanged.
   - R-TBC-2 (low): Proposition MB needs `F` non-run (O3 window 0 is non-run).
   - R-TBC-3 (low): ANCH least-count 3-mer is "attained first at offset 0" (ties at 0,2,6); no uniqueness implication.
   - R-TBC-4 (low): Lemma HD absent-term caveats stated (as Lemma INH).
   - R-TBC-5 (low): COST(2) exponent formula qualified to uncapped `k=klog(H)` regime; class cap checked before building class table.
3. **Witness/constants spot-check (repaired version).** The note's headline constants match the verifier's reported values (see runs below): exact max `1.16819e11` at `(512,2,34,True)`, RM max `5.7750e10`, added max `8.17146e10` at `(524,2,True)`, `A=8.1911e10`, tail `2.583e-16`. Witness table rows are reproduced by the verifier: SAMECTX/SHADOW/SHADOW'/O2 have the stated `h,k_S,H_0,cert/refutation` structure and oracle runs return `canon(S)`; XREP-RM block fails on those cases. O3 is exhaustive over the full two-block family (no count-1 two-block pattern) while a 3-block pattern certifies it.
4. **Epistemic labels.** Claims are labeled `[proved]`, `[proved, imported, audited]`, `[numerical]`, `[judgement]`; imported dependencies are named (XREP/XREP-R/XREP-RM/LMARK/S/X5/Bernstein and the cited audits). No Lean proof is claimed.
5. **Verifiers run (independent audit execution).**
   - Local worktree target verifier: `python3 -I docs/research/verify_506_two_block_certificates.py --quick` -> `OK: 42 checks passed (10 blocks: A B C D E F G H I L)` (exit 0).
   - Local worktree target verifier: `python3 -I docs/research/verify_506_two_block_certificates.py --mutate` -> `MUTATION: 10/10 blocks caught` (exit 1, expected).
   - Existing fast audit verifier (stdlib, independent implementation): `python3 -I docs/research/verify_506_two_block_certificates_audit.py --quick` -> `OK: 47 checks passed (8 blocks: T1 T2 T3 T4 T5 T6 T7 T8)` (exit 0).
   - Research-doc integrity: `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## Non-claims / residual risk

- No milestone-2 closure claim. `XREP-2` covers only its stated class `H_X2`; `BAL`, `TWO`, HIGH-P, `h=L`, band SHADOW-type obstructions, O3/MB-style spread near-copies, and unrefutable false heads remain open as stated.
- The target note is not Lean-checked; imported lemmas remain imported/audited as cited, not re-proved here.
- I did not run the full (non-quick) main verifier to completion beyond quick+mutate; quick+mutate and the independent audit verifier passed and the reported constants match the note. A full run is still advisable before any integration that relies on the long exhaustive sweeps.
- The saved branch `78dcc019` itself should not be integrated without the R-TBC repairs; the repaired local/optimal-noisy version is the auditable one.

## Evidence

- Saved target: `origin/research/two-block-certificates-506@78dcc019`.
- Local target: `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/two_block_certificates_506@7f082d9d7`.
- Repaired note/verifier on `origin/optimal-noisy`: `docs/research/two-block-certificates-506.md`, `docs/research/verify_506_two_block_certificates.py`.
- Prior review: [two-block-certificates-506-review.md](two-block-certificates-506-review.md).
- Audit verifier: [verify_506_two_block_certificates_audit.py](verify_506_two_block_certificates_audit.py).
