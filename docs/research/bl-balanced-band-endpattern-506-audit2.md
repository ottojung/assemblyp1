# Audit: band `L < h < 2L` end-pattern RU/B2/G2 note (#506, M2)

**Status:** independent audit note; not Lean-checked. 2026-12-30.

**Verdict:** PASS with repairs R-1..R-4. Scope: #506 M2 audit only; no milestone-2 completion, no general lower bound, and no closure claim.

**Scope lock.** Issue #506 milestone 2 only, exactly `epsilon = 1/20` symmetric
substitution, primitive circular singleton own-length `L`-spectrum fibre truths
of unknown length `h >= L >= 2` (band `L < h < 2L`, `L >= 400`), branching
allowed, `n` iid uniform-start oriented reads of common length `L`, estimator
receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`.
No other noise rate, no general lower bound, no closure of the band or class,
no milestone-2 completion claim.

**Target (audited).**
- Original packet: commit `40572a932` on branch
  `research/506-s51-bl-balanced-band-endpattern-20261230`
  (`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_band_endpattern_506`).
- Prior audit attempt inspected: commit `71f3c9c9b` on branch
  `research/506-s51-bl-balanced-band-endpattern-audit-20261230`
  (`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_band_endpattern_audit_506`);
  that audit added an audit note and repaired the original verifier/note but did
  not add an independent audit verifier.
- Note: [bl-balanced-band-endpattern-506.md](bl-balanced-band-endpattern-506.md)
- Original verifier: [verify_506_bl_balanced_band_endpattern.py](verify_506_bl_balanced_band_endpattern.py)
- Independent audit verifier: [verify_506_bl_balanced_band_endpattern_audit.py](verify_506_bl_balanced_band_endpattern_audit.py)

**Cited sources checked.** [bl-twoblock-bandL-506.md](bl-twoblock-bandL-506.md)
(Lemma B1 end-regime, Witness B2), [twoblockcertsband-506.md](twoblockcertsband-506.md)
(end-pattern definition, EA-rightblock/Corollary B3 context),
[band-end-anchor-506.md](band-end-anchor-506.md) (EA-cost/EA-select),
[band-end-anchor-next-506.md](band-end-anchor-next-506.md) (BEA-OBS, imported
obstruction only, not rechecked), [two-block-certificates-506.md](two-block-certificates-506.md)
(Lemma C2, RF, XREP-2 cost conventions), and
[list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (band row
context).

## Verdict

**PASS with repairs R-1..R-4.** The audited mathematical claims are scoped
correctly and the finite checks pass. No milestone-2 completion, no general
lower bound, and no closure claim is supported.

## Checks

| Claim / block | Verdict | Notes |
|---|---|---|
| Lemma RU (`c(R_k(F))=c(F) => c(E_k(F))=c(F)`) | PASS | Containment is correct: `R_k(F) ⊆ E_k(F) ⊆ F` as position constraints, hence cyclic-anchor counts satisfy `c(F) <= c(E_k(F)) <= c(R_k(F))` (Lemma C2(1), imported). Equality at ends forces `c(E_k(F))=c(F)`. Independent verifier also sampled windows and checked the implication `c(R)==c(F) => c(E)==c(F)`. |
| RU-proposer scope/soundness | PASS after R-4 | Original wording said "accept `E_k(F)` as a certificate iff its observed count matches `c(F)`", which is not an implementable/data-visible test and blurs the certificate property with the EA-select mechanism. Repaired to: singleton family `{E_k(F)}` is a true certificate by RU, and on the uniform event EA-select's count-separation argument applies. The note still correctly does not claim RU membership is decidable from data and does not claim full-band completeness. |
| B2 obstruction class | PASS (finite check) | For `S=A^{1098} C A^{500} C` (`h=1600`) and `F=A^{998}C` at offset `s0=a-(L-2)=100`: only C boundaries are at 1098 and 1599, so `c(F)=1` (window end at 1098 only), right block `A^{16}C` occurs at 100 and 601 (`c(R)=2`), and the left end block also matches at 601, giving `c(E)=2`. Independently rechecked the explicit witness and the stated `a,b` grid (`a=1030..1120 step 10`, `b=350..550 step 25`, band-valid cases). |
| G2 positive control | PASS (finite check) | `G2(L,a,b)=A^a C A^b G` has unique C at `a`, so the same window gives `c(F)=c(R)=c(E)=1`; Lemma RU applies. The independent verifier asserts `c(F)==c(R)==c(E)==1` on every verified grid point (not merely the implication). |
| Cost arithmetic | PASS after R-1 | `3V=12000`, `3L+3=3003`, `ops/read=36,036,000`. With imported `m_2=37,096,628,000`, total is `1,336,814,086,608,000,000 = 1.33681e18`. Budget `c_X2*c_B*h^4*u = 5.617371428571428e19`; share `0.023798`. Original note had `1.33549e18 / 0.02377` (arithmetic slip). EA envelope `3V(3L+3(L-k))=70,776,000` per read is larger. |
| Original verifier | PASS after R-2,R-3 | Original verifier passed before repair (`OK`, `--mutate` caught 4/4 but exited 0 in the source packet). Repaired: G2 grid now asserts the note's stated condition directly; dead/confused D-block comments removed and explicit arithmetic assertions added; `--mutate` exits 1 when all injected mutations are caught (exit 2 on escape), matching repo convention and the audit verifier. |
| Scope / non-claims | PASS | No milestone-2 completion, no general lower bound, no closure of band/`C_506`, no claim that B2/G2 members lie in `C_506(L)`, no claim that RU covers all band heads, BEA-OBS remains imported. |

## Repairs applied

- **R-1 (note arithmetic).** Corrected end-pattern total/share from
  `1.33549 x 10^{18}` / `0.02377` to `1.33681 x 10^{18}` / `0.02380`.
- **R-2 (verifier hygiene/assertions).** Cleaned dead/confused comments and
  redundant duplicate computation in `check_D`; added explicit arithmetic
  assertions for ops/total/budget/share and EA-envelope comparison. Made the G2
  grid assert the note's stated positive condition (`c(F)=c(R)=c(E)=1`) on every
  verified grid point instead of silently skipping non-RU cases.
- **R-3 (mutate convention).** Normalized `--mutate` to exit 1 when all injected
  mutations are caught and exit 2 if any mutation escapes (exit 0 reserved for
  the normal passing check run); updated note text. The original and audit
  verifiers use the same convention.
- **R-4 (proposer wording).** Replaced the non-implementable "accept iff its
  observed count matches `c(F)`" phrasing with a singleton-family certificate
  statement consistent with EA-select's count-separation mechanism.

## Evidence

Commands run in this audit worktree:
- `python3 -I docs/research/verify_506_bl_balanced_band_endpattern.py` -> `OK` (exit 0)
- `python3 -I docs/research/verify_506_bl_balanced_band_endpattern.py --mutate` -> caught 4/4 blocks, exit 1
- `python3 -I docs/research/verify_506_bl_balanced_band_endpattern_audit.py` -> `OK` (exit 0)
- `python3 -I docs/research/verify_506_bl_balanced_band_endpattern_audit.py --mutate` -> caught 4/4 injected mutations, exit 1
- `python3 scripts/check-research-docs.py` -> `OK` (run after files written)

## Residual risk / not checked

- Lemma C2, EA-cost, EA-select, BEA-OBS, RF, and XREP-2 parameter validity are
  imported as cited; not re-proved here.
- The B2/G2 families are finite grid checks only (not a proof for all band
  `a,b`), as the note states.
- No claim that `B2` or `G2` members lie in `C_506(L)` (singleton `L`-spectrum
  fibre) is made or checked.
- The cost uses the imported `m_2` value; this audit checks only the arithmetic
  from that value, not the Bernstein derivation of `m_2`.
- No Lean formalization.

## Ledger

- **Question.** Independently audit the band `L<h<2L` end-pattern
  certificate/obstruction note and verifier.
- **Result.** PASS with repairs R-1..R-4. Lemma RU and the scoped RU-proposer
  certificate statement are mathematically sound as repaired; B2/G2 finite
  checks and cost arithmetic are correct; original verifier and an independent
  audit verifier both pass.
- **Epistemic class.** Independent audit + finite recheck. No new theorem.
- **Assumptions.** Scope lock #506 M2, exactly `epsilon=1/20`; imported cited
  lemmas/parameters.
- **Evidence.** Commands above; direct manual count/containment check.
- **Failed approaches.** None (audit/repair packet).
- **Recommended next packet.** Either prove a checkable sufficient condition
  enlarging `RU_k` (data-chosen end-anchored/right-unique certificate) with an
  `O(nL)` accounting proof, or give a stronger structural obstruction for all
  fixed affordable end-pattern families inside the band residual.
- **Branch/commit.** `research/506-s51-bl-balanced-band-endpattern-audit2-20261230` / (see git log on this branch).
