# Audit: primary-regime-next-506 (O2/dominant single-right-shadow EA narrowing)

Status: independent audit note (PASS with repairs). 2026-12-26.
Auditor packet: `research/506-s51-primaryregimenextaudit-20261226` (this branch), based on `origin/optimal-noisy`.

## Target

- Branch: `origin/research/506-s51-primaryregimenext-20261226`
- Commit: `55795575e75b9212dfe2520922e16d1af4173a0f` ("Add primary-regime O2/dominant EA single-shadow narrowing (#506)")
- Base: `c134a5a5d01899056007fed7bb45468158de602` (merge-base with `origin/optimal-noisy`)
- Current `origin/optimal-noisy`: `dd541aa7` (4 merges ahead of base); target branch is behind `origin/optimal-noisy` but content-clean (adds only two new files, no conflicts with dd541aa7).

## Files audited

- `docs/research/primary-regime-next-506.md`
- `docs/research/verify_506_primary_regime_next.py`

Packet-listed related notes reviewed for context: `docs/research/periodicrunh-506.md`, `docs/research/medium-and-dominant-runs-506.md` (present). `docs/research/primary-regime-packet-506.md` and `docs/research/o2-dominant-next-506.md` were named in the packet but are not present on `origin/optimal-noisy` or the target branch; the target note's actual references resolve.

## Scope-lock check

PASS. The note is scoped to #506 milestone 2, exactly `epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N^*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`, worst-case word-RAM `O(nL)`. The note states "No closure claim..." / "milestone 2 is not claimed", no other noise rates, no general lower bound, and no completion claim. `epsilon=1/20` appears explicitly in title/body/scope text.

## Claim/step audit

1. **PR1(1) Sandwich** [proved]: correct use of Lemma C2(1) (imported, audited, two-block-certificates-506.md). `R(U)=U|_{[lambda-b_2,lambda)}` is a contiguous sub-pattern of `P_s(U)` and `P_s(U)` is a sub-pattern of `U`; monotonicity gives `c(R(U)) >= c(P_s(U)) >= c(U)`. Precise.
2. **PR1(2) Cover** [proved]: `b_1+b_2=k` gives `lambda-k+b_1=lambda-b_2`, so the union of `[s,s+b_1)` over `s=0..lambda-k` is `[0,lambda-b_2)`; union with `[lambda-b_2,lambda)` is `[0,lambda)`. Boundary arithmetic is exact.
3. **PR1(3) No single shadow covers all EA offsets** [proved]: hypothesis gives equality at every index covered by (2), hence full-window equality `S|_{y+[0,lambda)}=U`. Correct.
4. **PR1(4) Single-right-shadow certification** [proved]: `c(R(U))==1` case immediate from (1). `c(R(U))==2` case: only possible non-true occurrence of any `P_s(U)` is the unique other R-occurrence `y1` (by sandwich and `c(R(U))==2`); if every `P_s(U)` had count >=2 then `y1` would match every left block and `R(U)`, hence by (3) would be a full U-occurrence, contradicting `c(U)==1`. Contrapositive stated. Precise.
5. **Remark PR1a** [proved]: reflection symmetry argument is stated; no hidden claim.
6. **Corollary PR2** [proved]: for `U=A^{lambda-1}b`, `R(U)=A^{b_2-1}b` (valid since `b_2 <= k/2 <= L/4 < lambda`). Any occurrence of `R(U)` requires the `b` at relative position `b_2-1` to land on a separator position of value `b`; in `A^m sep1 A^p sep2` there are at most two such positions, hence `c(R(U))<=2` (necessary-condition upper bound). PR1(4) then yields an EA certificate. Correctly scoped to one-break A-run exits in a two-separator band word.
7. **Corollary PR3** [numerical]: matches band-end-anchor-506.md Proposition B2-EA (`c(U)=1, c(R)=2, EA certs s=481..497` count 17, SA none). Verifier confirms.
8. **Narrowing consequence** [proved + judgement]: dead-end/remaining-regime summary follows from PR1/PR2; explicitly states "No such witness is exhibited here" and lists non-claims. No closure claim.

No proof-step error found. No overclaim.

## Verifier audit

Command run (branch files extracted to temp dir with repo docs/research links for the `[L]` relative-link check):

- `python3 -I /tmp/opencode/prnext/verify_506_primary_regime_next.py` -> `OK` (exit 0). Reported: `[C] checked 7686 two-separator one-break heads`, `[D] synthetic multi-shadow anchor: cU=4 cR=4 (r=4 separators)`.
- `python3 -I /tmp/opencode/prnext/verify_506_primary_regime_next.py --mutate` -> `MUTATE/FAIL [A] cover failed lam=199 k=30 uncovered=[]` (exit 1).

Block review:
- [A] representative cover identity check (finite sanity for PR1(2)).
- [B] exact B2 witness (`L=1000,h=1600,k=33`): checks `c(U)==1`, contiguous right-anchor count `c(R)==2`, EA certificate offsets exactly `481..497`, SA count 0. Consistent with B2-EA.
- [C] exhaustive small-family check for Corollary PR2 (`L in {20,24,28}`, band `h`, all two-separator words, all one-break A-run-exit heads with `c(U)==1`): confirms `c(R)<=2` and some EA certificate exists (7686 heads). Finite support only, matching claim label.
- [D] synthetic multi-shadow sanity (`c(R)>=3`) confirming PR1(4) hypothesis is non-vacuous; no obstruction claim.
- [L] relative-link existence check (depends on files being co-located with linked notes).

Minor verifier notes (non-blocking, no repair required):
- `--mutate` exits on the first mutated check (exercises [A] only); mutation detection is present but not per-block.
- [C]/[D] print progress lines on normal runs.
- `[L]` requires the note to be alongside referenced docs (true in-repo; temp execution needed symlinks).

## Merge-cleanliness

Content-clean relative to `origin/optimal-noisy` (dd541aa7): branch adds only `docs/research/primary-regime-next-506.md` and `docs/research/verify_506_primary_regime_next.py` atop `c134a5a5`. No overlapping edits observed. Branch is stale (based on c134a5a5, 4 merges behind dd541aa7) so a rebase/merge onto current `origin/optimal-noisy` would be mechanical.

## Required checks

- `python3 -I /tmp/opencode/prnext/verify_506_primary_regime_next.py`: PASS (`OK`).
- `python3 -I /tmp/opencode/prnext/verify_506_primary_regime_next.py --mutate`: expected FAIL (`MUTATE/FAIL [A]`).
- `python3 scripts/check-research-docs.py`: PASS (`research documentation integrity checks passed`).

## Verdict

PASS (with minor non-blocking verifier notes; no mathematical repairs required).

## Ledger

- Question: Independent audit of `origin/research/506-s51-primaryregimenext-20261226` (55795575), primary-regime O2/dominant EA single-shadow narrowing.
- Result: PASS with repairs/minor notes only at verifier hygiene level (mutate covers first block only; progress prints; link check depends on co-location). Mathematical claims/steps are precise, scope lock intact, no closure/milestone completion claim.
- Epistemic class: audit judgement [proved by inspection + finite verifier replay]; target note remains [proved]/[numerical]/[judgement] as labeled.
- Assumptions: #506 M2 scope lock (`epsilon=1/20`, primitive circular singleton own-length spectrum fibre, unknown `h>=L>=2`, band `L<h<2L`, common `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, `N_A <= C N^*(B,L,delta)`, worst-case `O(nL)`); imported audited definitions from band-end-anchor/two-block-certificates/medium-and-dominant-runs notes.
- Evidence: target note+verifier inspected; verifier `OK` and `--mutate` fail; `python3 scripts/check-research-docs.py` PASS; merge-base/content check against `origin/optimal-noisy`.
- Failed approaches: none (audit packet).
- Recommended next packet: follow the note's own next step (construct a band candidate head with `c(U)=1,c(R(U))>=3` and a multi-shadow EA cover, or prove no such cover for XREP-2 candidate heads in the band), after rebasing target branch onto current `origin/optimal-noisy`.
