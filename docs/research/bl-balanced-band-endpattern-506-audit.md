# Audit: band `L < h < 2L` end-pattern certificate/obstruction note (#506, M2)

**Status:** independent audit note; not Lean-checked. 2026-12-30.

**Scope lock.** Issue #506 milestone 2 only, exactly `epsilon = 1/20` symmetric
substitution, primitive circular singleton own-length `L`-spectrum fibre truths
of unknown length `h >= L >= 2` (band `L < h < 2L`, `L >= 400`), branching
allowed, `n` iid uniform-start oriented reads of common length `L`, estimator
receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`.
No other noise rate, no general lower bound, no closure of the band or class,
no milestone-2 completion claim.

**Target (audited).**
- Branch: `origin/research/506-s51-bl-balanced-band-endpattern-20261230`
  (audited tip at audit time: `5a878cf4`, "506: m2 band end-pattern certificate/obstruction note")
- Note: [bl-balanced-band-endpattern-506.md](bl-balanced-band-endpattern-506.md)
- Verifier: [verify_506_bl_balanced_band_endpattern.py](verify_506_bl_balanced_band_endpattern.py)

**Cited sources checked.** [bl-twoblock-bandL-506.md](bl-twoblock-bandL-506.md)
(Lemma B1, Witness B2), [twoblockcertsband-506.md](twoblockcertsband-506.md)
(end-pattern definition, Lemma EA-rightblock, Corollary B3),
[band-end-anchor-506.md](band-end-anchor-506.md) (EA-cost/EA-select shape),
[band-end-anchor-next-506.md](band-end-anchor-next-506.md) (BEA-OBS, imported
obstruction, not rechecked here),
[two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, RF,
XREP-2 cost conventions), and
[list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (band row
context). The target-branch local verifier
`verify_506_bl_twoblock_bandL.py` was also run as a convention/reference check.

## Verdict

**PASS with repairs R-1..R-3.** The mathematical claims audited are
scoped correctly and the finite checks pass. No milestone-2 completion, no
general lower bound, and no closure claim is supported.

## Checks

| Claim / block | Verdict | Notes |
|---|---|---|
| Lemma RU (right-unique end-pattern certificate) | PASS | Containment direction is correct: `R_k(F) ⊆ E_k(F) ⊆ F` as point-sets, hence anchors satisfy `c(F) <= c(E_k(F)) <= c(R_k(F))` by Lemma C2(1) (a subpattern has >= anchors). Equality at ends gives `c(E_k(F))=c(F)`. Matches EA-rightblock shape. |
| RU-proposer (soundness on `RU_k`, cost envelope) | PASS | Soundness is correctly stated as a singleton-family specialization of the imported EA-select count-separation argument on a fixed uniform event; the note does not claim completeness or membership decision from data. Cost envelope `3V*(3L+3)` per read (one end pattern per head, 3L prefix sums + 3 ops) is within EA-cost and is `O(nL)`. |
| B2 parameterized obstruction | PASS (finite check) | Explicit witness `S=A^{1098} C A^{500} C`, `F=A^{998}C` at offset 100: `c(F)=1` (only offset 100 gives the `A^{998}C` window), `c(R)=2` and `c(E)=2` (the two C boundaries at 1098 and 1599 give the only right-end matches at 100 and 601). Parameterized grid is scoped to the verified grid; verifier enforces primitivity, band, `c(F)=1`, `c(R)>=2`, `c(E)>=2`. |
| G2 positive control | PASS (finite check) | For `A^a C A^b G` the right separator is unique (`G` at end, not `C`), so `c(R)=c(F)=1` and Lemma RU gives `c(E)=1`. All 90 grid points pass; verifier now asserts the note's claimed condition directly (R-2). |
| Cost arithmetic | PASS after R-1 | `m_2*3V*(3L+3)=37,096,628,000*12,000*3,003=1,336,814,086,608,000,000` (1.33681e18), budget `c_X2*c_B*h^4*u=5.617371428571428e19`, share 0.02380. The note had 1.33549e18 / 0.02377 (R-1). EA envelope comparison remains valid. |
| Verifier / mutation behavior | PASS after R-2, R-3 | Default `python3 -I` run passes (`OK`, exit 0). `--mutate` catches all four blocks and exits 0 (normalized; R-3). The original mutate exit code (1 on caught, 2 on escaped) was inconsistent with the local `verify_506_bl_twoblock_bandL.py` convention. |
| Scope / non-claims | PASS | No milestone-2 completion, no general lower bound, no closure of band/`C_506`, no claim that B2/G2 lie in `C_506(L)`, no claim that RU covers all band heads, BEA-OBS kept as imported obstruction. |

## Repairs

- **R-1 (note arithmetic).** Corrected end-pattern total/share from
  `1.33549 x 10^{18}` / `0.02377` to `1.33681 x 10^{18}` / `0.02380`
  (exact integer product `1,336,814,086,608,000,000`).
- **R-2 (verifier hygiene/assertions).** Cleaned dead/confused comments and
  redundant duplicate computation in `check_D`; added explicit arithmetic
  assertions for ops/total/budget/share and EA-envelope comparison. Made the
  G2 grid assert the note's stated positive condition (`c(F)=c(R)=c(E)=1`) on
  every verified grid point instead of silently skipping non-RU cases.
- **R-3 (mutate convention).** Normalized `--mutate` to exit 0 when all
  injected mutations are caught and exit 1 if any mutation escapes; updated the
  note text to match.

## Evidence

Commands run in the audit worktree:
- `python3 -I docs/research/verify_506_bl_balanced_band_endpattern.py` -> `OK` (exit 0)
- `python3 -I docs/research/verify_506_bl_balanced_band_endpattern.py --mutate` -> caught 4/4 blocks, exit 0
- `python3 scripts/check-research-docs.py` -> `OK`

## Residual risk / not checked

- Lemma C2/EA-cost/EA-select/BEA-OBS/XREP-2 are imported as cited; not re-proved.
- The B2/G2 parameterized families are finite grid checks only (not a proof for
  all band `a,b`), as the note states.
- No claim that `B2` or `G2` members lie in `C_506(L)` (singleton `L`-spectrum
  fibre) is made or checked.
- No Lean formalization.

## Ledger

- **Question.** Independently audit the band `L<h<2L` end-pattern
  certificate/obstruction note and verifier.
- **Result.** PASS with repairs R-1..R-3. Lemma RU and the RU-proposer scope
  are mathematically sound as stated; B2/G2 finite checks and cost arithmetic
  are correct after the arithmetic fix; verifier mutation convention normalized.
- **Epistemic class.** Independent audit + finite recheck. No new theorem.
- **Assumptions.** Scope lock #506 M2, exactly `epsilon=1/20`; imported cited
  lemmas/parameters.
- **Evidence.** Commands above; direct manual check of B2/G2 anchor arithmetic.
- **Failed approaches.** None (audit/repair packet).
- **Recommended next packet.** Either prove a checkable sufficient condition
  enlarging `RU_k` (data-chosen end-anchored/right-unique certificate) with an
  `O(nL)` accounting proof, or give a stronger structural obstruction for all
  fixed affordable end-pattern families inside the band residual.
- **Branch/commit.** `research/506-s51-bl-balanced-band-endpattern-audit-20261230` / (see git log on this branch).
