# Audit: O1 shone count-one repetition obstruction / witness boundary (x10-o1-shone-506)

**Date:** 2026-12-23
**Auditor:** OpenCode (iceman-free) (independent audit; author did not write the target note)
**Target:** `origin/research/506-s50-o1shone-20261223` at `c9eed0a7d0ac18bf179997b060412d8fe2475d72` (note `docs/research/x10-o1-shone-506.md`, verifier `docs/research/verify_506_x10_o1_shone.py`)
**Audit branch:** `research/506-s50-o1shoneaudit-20261223` (based on target; `origin/optimal-noisy` merged in first, keeping both sides of gap-map entries)
**Scope lock:** #506 milestone 2, exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rates; no general lower bound / milestone completion claimed.

## Inputs checked (origin/optimal-noisy / target)

Scope lock `docs/research/joint-input-linear-goal-506.md`; O1/E10 entry of `docs/research/m2-gap-map-506.md` (including sharelen audit status R-O1SLN-1); target note and verifier; `x10-o1-sharelen-506.md` + review (R-O1SLN-1); `x10-o1-share-506.md` + review (R-S1..8); `x10-o1-lens-506.md` + review (R-O1L-1..7, esp. Lemma 3.3 / Cor 3.4 / R-O1L-3); `x10-o1-rig-506.md` + review (R-O1R-1..6); `x10-o1-rig2-506.md` + review (R-O1R2-1..3); `x10-o1-fibre-506.md` + review (R-F1..2); `x10-o1-r04-506.md` + review (R-O1R4-1..4); `x10-o1-l5-506.md` + review (R-L5-1..4); `x7-o1-r0-506.md` + review (R-r0-1..6); `x7-o1-tb-506.md` + review (R-TB1..7). Repaired/audited forms only.

## Verifier rerun

Target verifier: `python3 docs/research/verify_506_x10_o1_shone.py` initially failed with `pinned total mismatch: got 589, expected 590` (the final self-check uses Python argument evaluation, so the pre-increment count 589 was compared against an expected 590; the actual check count is 590 including the final self-check). After repair R-O1SHO-3 it passes: `OK (590 checks, peak RSS 11092 kB)`. The verifier is non-vacuous for its declared scope (complete B(2,4) L=5 enumeration 179 cycles / 353 degree-2 pairs / 12 equal-(2,3) pairs / 0 shared-one; lens degree-2-only shared-one example with degree-3 failure witness; count-one/divisibility arithmetic; semantic mutations in block [D]). It does not and does not claim to check the analytical imports or larger cited searches.

Independent audit verifier (new, stdlib only, no code reuse): `python3 docs/research/verify_506_x10_o1_shone_audit.py` -> `OK (581 checks, peak RSS 10828 kB)`. It independently re-implements canonical/primitive/simple-cycle enumeration, cyclic windows, pattern counts, normalized marginal equality, shared-vertex/edge-disjointness; checks the complete B(2,4) boundary, the lens degree-2-only shared-one example, Lemma 2.1 count-one transfer arithmetic (non-divisible and divisible cases), a same-length equal-(2,3) pair boundary showing count-1 is admitted when p'=q'=1, the d=1 => constant-word simple-cycle obstruction, and semantic mutations.

## Item verdicts

1. **Target object identification. PASS with repair R-O1SHO-1.** The intended target matches sharelen Thm. 2.3 / R-O1SLN-1: edge-disjoint singleton-fibre two-petal TB/PB1 subpart characterized as a shared-one equal-(2,3) simple pair with `p,q>=L`, `min(m,m2)=1`, edge-disjoint, singleton fibre. Row 1 originally said "exactly..." without restating the R-O1SLN-1 benchmark-membership caveat; repaired to match R-O1SLN-1 (the named subpart characterization is exact in sharelen's repaired sense; full `C_506/PB1/R3` benchmark-membership conditions remain separate). No scope drift.

2. **Count-one transfer obstruction / Lemma 2.2/Cor 2.2. PASS.** Lemma 2.1 is a correct restatement of imported lens Lemma 3.3 (R-O1L-3): `T_A(Y)=(q/p)T_A(C)=(q'/p')T_A(C)`, `gcd(p',q')=1` gives `p'|T_A(C)(phi)` and `q'|T_A(Y)(phi)`, hence count 1 forces `p'=1` (`p|q`) or `q'=1` (`q|p`). Corollary 2.2 is a valid specialization to the shared-vertex degree-3 pattern `phi_v(A)`: (1) the shared-vertex position witnesses count >=1 on both sides; (2)/(3) non-divisibility gives `p'>=2` or `q'>=2`, so a positive count divisible by `p'`/`q'` is >=2; (4) follows. Hypotheses (T1)-(T3), simple cycle, degree 3 are explicit. No hidden assumption.

3. **Divisible unequal-length case Lemma 2.3. PASS with repair R-O1SHO-2 (prose clarification only).** The case split is correct: for `q=k*p`, `k>=2`, one has `q'=k>=2` and Lemma 2.1 forces every positive Y count to be a multiple of `k>=2` (so `T_A(Y)(phi_v(A))>=2`), while `p'=1` leaves C-side count 1 unconstrained by Lemma 2.1. Symmetric for `p=k*q`. Combined with Corollary 2.2(4) for the non-divisible case, the summary "every unequal-length case gives repetition on at least one side; non-divisible gives both" is correct. The original prose contained a confusing self-question ("rules out `q|p`-side count-1 patterns on `Y`? No..."); repaired to a direct statement with no mathematical change. Sec. 2.1 `d>1` remark was also clarified: for simple cycles, equal degree-1 marginals with `gcd(p,q)=1` would force a constant word, impossible for a simple cycle of length >=2.

4. **Boundary/census claims. PASS.** The table is correctly scoped to cited complete/recorded ranges: `L=3,4` all simple pairs (l5 Thm 2.1, imported audited) 0; complete `B(2,4), L=5` 12 equal-(2,3) pairs, 0 shared-one (rig Prop 2.6, reproduced by both verifiers); complete `B(2,5), L=6` 29384/0 shared-one (share review Sec. 4); primitive binary necklaces `L=5` lengths <=16 4032/0 (lens Sec. 3.5); `B(2,6), L=7`, lengths <=38 1,535,363/0 shared-one, 0 mixed-length groups (rig2 Sec. 2.5/3.4). The note does not overclaim these as all `p,q>=L`; it says "no witness exists in any audited complete/recorded range" and "complete only where stated".

5. **Consequence/ledger. PASS.** O1 remains OPEN. No exclusion proof and no in-class witness. No label/milestone/Lean/manuscript upgrade. The "recommended next decisive step" is honest and does not claim a route.

6. **Scope/hygiene. PASS.** Exactly `epsilon = 1/20` is stated throughout. No `r0 <= L-1` used as a general theorem (R-O1P-1 respected). No new axiom/sorry/admit. No other noise rates. No milestone-2 completion claim.

7. **Verifier. PASS with repair R-O1SHO-3.** Target verifier reruns green after pinned-total/comment fix (590 checks). The pinned total was off by one because the expected value was 590 while the pre-final-check count is 589 (590 including the final self-check); fixed. The D6-D8 mutation block was also made non-silent/meaningful (fixture simplicity asserted; actual shared-vertex count 2 for `00001/00011` checked; mutation `!=1` retained). Independent audit verifier passes (581 checks, <20 s, ~11 MB RSS). Both stdlib-only, deterministic, under 1.5 GB.

## Repairs made

- **R-O1SHO-1 (2026-12-23, applied in `docs/research/x10-o1-shone-506.md`):** narrowed row 1 / target-object wording to match the R-O1SLN-1 benchmark-membership caveat (characterization of the named subpart; full `C_506/PB1/R3` membership remains separate).
- **R-O1SHO-2 (2026-12-23, applied in `docs/research/x10-o1-shone-506.md`):** clarified the Sec. 2.1 `d=gcd(p,q)>1` remark and the Lemma 2.3 divisible-case prose; no mathematical conclusion changed.
- **R-O1SHO-3 (2026-12-23, applied in `docs/research/verify_506_x10_o1_shone.py`):** corrected the pinned total/comment (590 checks including the final self-check) and made the D6-D8 block non-silent and semantically meaningful.
- Added this audit review and `docs/research/verify_506_x10_o1_shone_audit.py`.

## Gap-map / checks

- Added a NOTE and AUDIT-STATUS line for the shone packet/audit to the O1/E10 section of `docs/research/m2-gap-map-506.md` (no label upgrade; O1 remains OPEN).
- `python3 docs/research/verify_506_m2_gap_map.py` prints `OK`.
- `python3 scripts/check-research-docs.py` passes.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O1SHO-1..3 (wording/clarity and verifier-pin fixes only; no mathematical claim strengthened; O1 remains OPEN).**
