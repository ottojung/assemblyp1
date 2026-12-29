# Audit: bl-twoblock-bandL-506 (two-block band `L < h < 2L` repair)

**Status:** independent audit note (research record). Not Lean-checked. Does not close issue #506 milestone 2 and makes no lower-bound or completion claim.

**Scope lock (re-stated).** Issue #506 milestone 2 only, exactly `epsilon = 1/20` symmetric substitution: primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (this packet: `L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. No other noise rate, no general lower bound, no closure of the band or class, no milestone-2 completion claim.

**Target under audit.** Branch `research/506-s51-bl-twoblock-bandL-repair-20261229`, commit `bdbb08292e47473b5db38e787c55d7d2ccfa852b` ("Repair bandL two-block note and finite verifier (#506, epsilon=1/20)"). Audited files: [bl-twoblock-bandL-506.md](bl-twoblock-bandL-506.md), [verify_506_bl_twoblock_bandL.py](verify_506_bl_twoblock_bandL.py).

**Base / context read.** `origin/optimal-noisy` at `4ea98bf83fd6c0de645d479bffc3e9f4f5c5fba7` (local detached worktree). Related accepted notes consulted for context: [two-block-certificates-506.md](two-block-certificates-506.md), [band-two-block-506.md](band-two-block-506.md), [two-block-band-506.md](two-block-band-506.md), [band-end-anchor-506.md](band-end-anchor-506.md), [band-end-anchor-next-506.md](band-end-anchor-next-506.md), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Checklist

| Check | Result | Evidence |
| --- | --- | --- |
| Target commit present | PASS | `git fetch origin research/506-s51-bl-twoblock-bandL-repair-20261229` fetched `bdbb0829...`; `git rev-parse FETCH_HEAD` = `bdbb08292e47473b5db38e787c55d7d2ccfa852b`. |
| Verifier default run | PASS | `python3 -I docs/research/verify_506_bl_twoblock_bandL.py` -> `OK: verify_506_bl_twoblock_bandL.py passed (A,B,C,L)` (exit 0). |
| Verifier mutation run | PASS | `python3 -I docs/research/verify_506_bl_twoblock_bandL.py --mutate` caught 4/4 blocks (A: `klog(4000)` off-by-one 36; B: end-pattern falsely certified; C: impossible cost share 2.0; L: broken link) and exited 1. |
| Research-doc integrity | PASS | `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`. |
| Corrected band regime | PASS | Note states `H_0(h)=2L`, `k_S=klog(h)` (not `floor(L/2)` in general), `Full(2L)` false for `L>=400`, `D_S=D_end={lambda}` at truth scale, and that `Full(H)` may become true at higher scales (`H=8000`, `j=3`, `k=40` first full for `L=1000`); end-regime-only claim is limited to scales where `Full(H)` is false. This matches Lemma B1 and the exact arithmetic. |
| `k_S = klog(h)` for `L=1000,h=1600` | PASS | Independent recomputation: `klog(1600)=33`; `min(klog(1600), floor(1000/2))=33`; note gives `k_S=33`, `b1=17,b2=16`. |
| B2 obstruction counts | PASS | Independent recomputation on `S=A^{1098} C A^{500} C`, `F=S[100,1099)=A^{998}C`: `c(F)=1` (anchor 100 only); contiguous `k_S=33`-mer minimum 2 (`A^{33}` count 1534, `A^{32}C` count 2); end pattern `k=33` count 2 at anchors `[100,601]`; algorithm-scale `k=34` end pattern count 2 at `[100,601]`. Verifier exhaustively checks end-anchored certificates `s in [481,497]` and all 466095 non-end-anchored pairs (every one matches anchors 0,1,2 => count >= 3). |
| `EA_k` cost arithmetic | PASS | Independent recomputation: `k(2000)=34`, `|Q_EA| <= 3V(L-k)=6HL=12,000,000 <= 6HL`; union bound `12HL/(8192 H L^2)=3/(2048L)=1.46484375e-06 < 2^-12`; `m_2=3.709662788906192e10` (in stated range); `36HL=72,000,000`; total `2.670957208012458e18`; budget `c_X2*c_B*h^4*u = 1.5e11*(1/52500)*1600^4*3 = 5.617371428571428e19`; share `0.047548168...` (in `(0.04,0.06)`). |
| Witness table corrections | PASS | Table states SAMECTX `h=7724`, SHADOW/SHADOW' `h=6603`, O2 `h=7000`, all `> 2L=2000`, all in full regime at `H_0=8000`; note explicitly says "none is a band witness". This corrects the earlier misplacement. Values are labeled imported facts. |
| Links | PASS | Block L checks every relative markdown link in the note resolves from `docs/research/`; the broken-link mutation is caught. `check-research-docs.py` also passes. |
| Scope lock `epsilon=1/20` | PASS | Appears in status, scope-lock paragraph, result/limits/ledger, and non-claims; references [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rate is introduced. |
| No closure / no milestone completion claim | PASS | Explicit "no closure claim; not a milestone-2 completion claim" in status; section 8 disclaims closure of band/`H_X2(L)`/class and milestone-2 completion; ledger and result repeat no-closure/no-completion; BEA-OBS is marked as an imported obstruction to `EA_k` completeness. |
| Epistemic labeling | PASS | Claims are separated as `[proved]`, `[finite check]`, `[imported]`, `[numerical]`, `[open]` as appropriate; imported theorem proofs / BEA-OBS / witness-table facts are not re-proved; no Lean claim. |

## Independent spot checks (this audit)

Commands run in the audit worktree (`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/bltwoblock_bandL_repair_audit`, branch `research/506-s51-bl-twoblock-bandL-repair-audit-20261229`):

- `python3 -I docs/research/verify_506_bl_twoblock_bandL.py` (exit 0).
- `python3 -I docs/research/verify_506_bl_twoblock_bandL.py --mutate` (exit 1, caught 4/4).
- `python3 scripts/check-research-docs.py` (pass).
- Independent Python recomputation (inline) of `klog(1600/2000/4000/8000)`, `Full(2000/4000/8000)` ratios, B2 `c(F)`, end-pattern anchors/counts for `k=33` and `k=34`, contiguous `k=33`-mer minimum/counts, `m_2`, total work, budget, and share. All matched the note.

## Repairs

None required. No R-* repair IDs issued.

## Verdict

**PASS.**

The repaired note correctly fixes the earlier draft's band-regime errors (`k_S=klog(h)=33`, not `floor(L/2)`; `Full(2L)` false at the truth scale but higher scales may become full; first full for `L=1000` is `H=8000`, `k=40`), states the B2 end-regime obstruction with exact counts, places B2 certificates in the end-anchored offsets `481..497` / spans `502..518`, gives the affordable `EA_k` candidate-head cost arithmetic with an explicit completeness non-claim, corrects the witness table to non-band witnesses, preserves scope lock `epsilon=1/20`, and makes no closure/milestone-2/lower-bound claim. The finite verifier covers the arithmetic/count/link claims it advertises and catches the intended mutations.

## Residual risks / not audited

- Imported theorem proofs (Lemma C2/REG/COST, Lemma B1 proof text beyond finite arithmetic, EA-cost/EA-select proofs, TBB1/TBB3 as cited) were not re-derived here; the audit checked the finite/arithmetic consequences and consistency.
- BEA-OBS from [band-end-anchor-next-506.md](band-end-anchor-next-506.md) was not re-run (note labels it imported/not re-run).
- No claim about `C_506(1000)` membership for B2, and no band-closure mechanism, was evaluated beyond confirming the note does not claim them.
- Lean formalization is out of scope for this packet.

## Ledger

- **Question.** Is the repaired `bl-twoblock-bandL-506` note/math/verifier internally consistent, scope-locked, and honest about obstruction/non-closure at exactly `epsilon=1/20` for issue #506 milestone 2?
- **Result.** PASS. The verifier passes (4/4 mutation catches) and independent spot checks confirm the corrected band regime, `k_S=klog(1600)=33`, B2 obstruction/certificate counts, `EA_k` cost arithmetic, witness-table corrections, link resolution, and absence of closure/milestone-completion claims.
- **Epistemic class.** `[finite check]` for arithmetic/count/verifier behavior; `[imported]` for cited theorem proofs and BEA-OBS/witness-table source facts not re-derived here.
- **Assumptions.** Scope lock #506 milestone 2, exactly `epsilon=1/20`; target commit `bdbb0829` is the audited artifact; audit runs on the local Linux worktree with system `python3`.
- **Evidence.** `python3 -I docs/research/verify_506_bl_twoblock_bandL.py` (OK, exit 0); `--mutate` (caught 4/4, exit 1); `python3 scripts/check-research-docs.py` (pass); independent inline Python recomputation matching the note's key values.
- **Failed approaches.** None needed; no repair was required.
- **Recommended next packet.** A small proof/refutation packet for an affordable band candidate-head mechanism that handles BEA-OBS-style multi-shadow heads (or a finite obstruction note), with an explicit finite verifier and no closure claim.
- **Branch/commit.** Audit branch `research/506-s51-bl-twoblock-bandL-repair-audit-20261229`; commit recorded in git history on that branch (this audit).
