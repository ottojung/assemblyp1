# Audit: band-end-anchor-c506-506 (BEA-OBS C_506 membership, full two-block obstruction, three-block certificate) (#506 M2)

Status: independent audit note. 2026-12-27. Auditor: OpenCode (AI agent).

Target: `origin/research/506-s51-two-block-cert3-20261226` at `16af675c10d3e3c5513a5f2ddc5107a175ee38d3`
("research: band multi-shadow witness C_506 membership, full two-block obstruction and three-block certificate (#506 M2)").
Audited artifacts:
- `docs/research/band-end-anchor-c506-506.md`
- `docs/research/verify_506_band_end_anchor_c506.py`
- `PACKET-506-s51-two-block-cert3-20261226-ledger.md` (present on branch; not a proof artifact)

Base/context read: `docs/research/joint-input-linear-goal-506.md` (scope lock), target note/verifier/ledger, and context notes on `origin/optimal-noisy` (`band-end-anchor-next-506.md`, `band-end-anchor-506.md`, `band-two-block-506.md`, `two-block-certificates-506.md`, `composition3-promise-506.md`, `three-block-next-506.md`, `primary-regime-next-506.md`). No `HANDOVER.md` exists on the target branch or current `origin/optimal-noisy` worktree.

## Verdict

**PASS (no mathematical repairs required).**

Non-blocking notes are recorded below; none changes the proved/numerical claims.

## Checks performed

| Check | Result |
|---|---|
| Scope lock (#506 M2, epsilon=1/20 only, primitive circular singleton own-length L-spectrum fibre truths, band L<h<2L, common L, unknown h/B to estimator, N_A <= C N*(B,L,delta), O(nL) target, no other rates/completion claim) | PASS |
| Claims/epistemic labels precise (proved / numerical / judgement separated; no closure/proposer/lower-bound/milestone-2 completion claim) | PASS |
| `python3 -I docs/research/verify_506_band_end_anchor_c506.py` (run from docs/research with target note present) | PASS (`OK`, blocks A-E/L) |
| `python3 -I docs/research/verify_506_band_end_anchor_c506.py --mutate` | PASS (`MUTATE: FAIL (expected)`, all blocks A,B,C,D,L fail) |
| Existing verifiers named by ledger (spot-checked on origin/optimal-noisy): `verify_506_band_end_anchor_next.py`, `verify_506_band_end_anchor_witness.py`, `verify_506_band_two_block.py`, `verify_506_two_block_band.py`, `verify_506_band_end_anchor.py` | PASS (`OK`) |
| `verify_506_two_block_certificates.py` (named by ledger) | NOT COMPLETED in audit (timeout at 120s; pre-existing, unmodified by target branch) |
| `python3 scripts/check-research-docs.py` (current origin/optimal-noisy worktree) | PASS |
| Merge-clean vs `origin/optimal-noisy` | PASS (content-clean; see note) |

## Mathematical audit

### BEA-C506 (S in C_506(1000)) — PASS
- `S = A^{1000} C A^{300} C A^{200} C`, `h=1503`, band `1000 < 1503 < 2000`: correct.
- Primitivity: `h=1503=9*167`; a nontrivial divisor preserving the 3-element C set {1000,1301,1502} would require order 3 translation `d=501`, but {1000,1301,1502}+501 mod 1503 = {1501,299,500} != {1000,1301,1502}. Correct. The verifier checks primitivity directly by divisor scan.
- Spectrum singleton: verifier confirms 1503 distinct cyclic L-windows and 1502 distinct (L-1)-windows, unique degree-2 vertex `v=A^{999}` with out-edges `A^{1000}` (loop) and `A^{999}C`, all other vertices in/out degree 1. The forced-Euler-tour argument is sound for this degree structure: rotating a cyclic Euler tour to start at the unique occurrence of `e_0` leaves `e_1` as the only unused out-edge at `v`, and every subsequent vertex has out-degree 1, so the continuation is uniquely forced; verifier confirms the forced tour uses all 1503 edges, returns to `v`, and is rotation-equivalent when started from `e_1`. This implies the de Bruijn multigraph has a unique cyclic Euler circuit up to rotation, hence a singleton own-length L-spectrum fibre. Correct for the stated C_506 definition.

### BEA-EA2 (full two-block obstruction) — PASS
- `U=A^{998}C`, `c(U)=1`, `c(A^{999}C)=1`: verified by exhaustive cyclic scan.
- Existence pattern `B_{0,C}` on `[0,k) union [lambda-k,lambda) union {lambda}` has count 3 at k=34 and k_S=32: verified.
- Right anchor `R=A^{16}C` (k=34) / `A^{15}C` (k_S=32) has anchors {2,303,504}: correct (these are exactly positions with `S[y+998]=C` and matching A suffix of the run).
- EA histograms {3:915,2:51} over 966 offsets (k=34) and {3:920,2:48} over 968 offsets (k_S=32): verified by exhaustive scan; no count 1 or 0.
- Full two-block-family case split is sound. For a pattern omitting column 998, all selected columns are <=997 and all letters are A; since `S[0..999]=A^{1000}`, anchors y=0,1,2 match, so count >=3. For a pattern containing column 998: 998 cannot be in the left block because that would force `s=999-b1` and `d <= b1 < k`, contradicting `d in (k,lambda]`; therefore 998 is the last right-block column, giving `s+d=lambda` and an EA_k member. Contiguous boundary `d==k` k-mers are separately checked (`A^{33}C`/`A^{31}C` count 3; `A^k` counts 1401/1407). Hence no two-block XREP-2-shape pattern (and no contiguous k-mer) certifies U. Correct.

### BEA-P3 (explicit three-block certificate) — PASS
- `P* = U|_{[487,500) union [688,701) union [991,999)}` has 13+13+8=34 distinct columns and includes 998 (C) and excludes no required structural position. Values are A except column 998 = C.
- Anchor condition from column 998 gives candidates {2,303,504} only. y=2 matches because U occurs at 2. y=303 fails at column 697 (`S[1000]=C`, `U[697]=A`). y=504 fails at column 496 (`S[1000]=C`, `U[496]=A`). Therefore `c(P*)=1`, unique anchor 2. Verified.

## Scope / non-claim audit — PASS

The note explicitly does not claim H_X2 membership, (R1-2)/(R3X)/(R4)/(R5)/(R6+), a general three-block selection rule/proposer row, band closure, EA_k unusability in general, any lower bound, milestone-2 completion, or any other noise rate/regime. The affordability remark is labeled [judgement] and hedged by "if selected" / "no general data-chosen rule". This matches the scope lock.

## Merge / provenance notes (non-blocking)

- The target branch is content-merge-clean against `origin/optimal-noisy` (`git merge-tree` shows no conflict; diff is additive: the note, verifier, and two packet ledger files). It is not a fast-forward of current `origin/optimal-noisy` (target is based on `f402b8a5`/`0ce10c34` era; current optimal-noisy is at `4aa09e1d`).
- The branch diff includes `PACKET-506-s51-twoblockscores-20261226-ledger.md` in addition to the target note/verifier/ledger; this is additive and not used by the audited claims.
- Minor wording precision: the bold summary "No two-block pattern of U has count 1" is slightly broader than the formal statement (which quantifies over span `d in (k,lambda]`); contiguous k-mers are immediately handled in text and by the verifier. No mathematical gap.

## Recommended next packet

As in the target ledger: either give a small explicit data-chosen/affordable three-block (or other k-point) selection rule that certifies multi-shadow band candidate heads in C_506, or prove no such rule of a specified shape exists; separately record whether BEA-OBS fails (R1-2)/(R3X) and how class obligations interact with the end-regime restriction. No closure claim.
