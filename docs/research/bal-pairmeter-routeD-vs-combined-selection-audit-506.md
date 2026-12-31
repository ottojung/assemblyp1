# Selection audit: BAL pair-meter route-D-vs-combined certified-subclass variants (#506 M2)

**Status.** Independent audit/selection note only. No merge performed. No closure
claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common
length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter frontier is in scope.

## 0. Question

Two unmerged followup13 variants add the same two paths with different commit
hashes (same content):

- `05ca356009fb7f3fa1da9e656c0c33f783b649c8` (`research: BAL pair-meter route-D vs combined certified subclass note+verifier (#506 M2)`, parent `8915e1e12`)
- `f9706ff54f1e7e6586c09a18cc53fe2a31f805a1` (same message/parent)

Files: `docs/research/bal-pairmeter-routeD-vs-combined-certified-subclass-506.md`,
`docs/research/verify_506_bal_pairmeter_routeD_vs_combined_certified_subclass.py`.

This audit compares the two variants against each other and against the merged
BAL pair-meter notes on `origin/optimal-noisy`, and decides merge readiness.

## 1. Sources compared

Merged on `origin/optimal-noisy` (base `6950bc2d8` at audit start):

- [bal-meter-506.md](bal-meter-506.md) — Lemma PM (route A / route D), BAL-PM/BAL-OB.
- [bal-meter-pair-506.md](bal-meter-pair-506.md) — explicit pair-meter note.
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) — combined-pair
  budget obstruction (the merged "combined exact-boundary/budget" note for this
  frontier; gives AA/CC/AA+CC route-A and AC/CA/AC+CA route-D budget comparison).
- [bal-meter-506-review.md](bal-meter-506-review.md),
  [bal-meter-pair-506-audit.md](bal-meter-pair-506-audit.md).

The variant prose also refers to a "route-D exact-boundary note" and a
"combined AA+CC note" as if they were separate merged sources; no note with
"routeD exact-boundary" in filename or title exists on `origin/optimal-noisy`,
and neither referenced name is linked. The closest merged route-D/budget notes
are the ones listed above.

## 2. Variant-vs-variant comparison

[finite-checked] The two commits have identical tree objects
(`723a47eb8576d73b8ecc510ab1dafa004bbc843c`) and identical patch ids
(`f42ad9bc8417c7529021aad38cd4b18e84487a35`). The two note files and the two
verifiers are byte-identical. There is no content difference to select between.

## 3. Verifier execution

[finite-checked] Running the variant verifier (with the note's linked merged
notes present) gives:

- `python3 -I verify_506_bal_pairmeter_routeD_vs_combined_certified_subclass.py` -> PASS
  (`H_D=2133094.47  H_SPAT=8532377.87  route-D t*_D(1e7)=3008  combined T_comb(1e7)=6967  band h=5e6: t*_D=3523  combined=None`).
- `--mutate` -> `OK: mutation checks caught (A,B,C,D,L)` (exit 1).

The verifier is internally consistent with the variant's own formulas, but it
does not check the conceptual/source issues below.

## 4. Audit findings (why neither variant is merge-ready)

### R-SEL-1 (blocking): phantom/misidentified merged source.

The note's §0/§1 claims to reconcile "The route-D exact-boundary note..." with
"The combined AA+CC note..." but cites neither as a file. No route-D
exact-boundary note exists on `origin/optimal-noisy`. The merged combined note
is [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md), but that
note's actual result is a fixed-BAL-witness budget obstruction table/lower bound,
not the `H_spat`/`T_comb` BAL-AC-family threshold function the variant attributes
to it. The variant is therefore not an audit/reconciliation of existing merged
notes; it is new (unaudited) research content with missing source linkage.

### R-SEL-2 (blocking): route-A/route-D misclassification and wrong margin.

For the BAL-AC family `S_{w,t}=A^{t+1}C^{t+1}(AC)^{w-t-1}`, run word `P=AC`,
`p=2`, the pair `AA` has `n_AA=0`, `f_AA=t>=1`, `delta_AA=2t` (verifier block B
agrees). By Lemma PM in [bal-meter-506.md](bal-meter-506.md) this is **route A**
(absent from every run word), not route D. The variant labels it "Route-D single
`AA`" and cites Lemma PM(6) (route D).

The variant then applies the PM(6) margin `|z_hat-f_q/h| <= |delta_q|/(3h^2) =
p*f_q/(3h^2)` (factor `p=2` looser than the correct route-A PM(5) margin
`f_q/(3h^2)`) while also using the route-A spatial bound `V_q <= f_q^2/(h*m)`.
This is an inconsistent hybrid: it is neither the PM(5) route-A certificate nor
a justified PM(6) route-D certificate for an `n_q=0` pair. The looser margin
shrinks the Bernstein count by factor `p^2=4` on the leading terms.

Concrete consequence at `(h,L)=(10^7,1000)`, `t` meaning `f_AA`:

- correct route-A PM(5)/Lemma-CMB threshold for single `AA`: `t >= 13927`
  (Bernstein sufficient count at `t=3008` is `761,750,245,425,850,351,616`,
  far above budget `190,476,190,476,190,476,190.48`).
- variant "route-D" formula: `t*_D = 3008` (uses PM(6) margin, wrong here).

Thus the variant's claimed route-D domination / lower threshold is an artifact of
the wrong margin, not a valid certificate improvement.

### R-SEL-3 (blocking): "certified subclass" claim is not justified by the cited lemma.

Even if PM(6) algebra were invoked as a degenerate `n_q=0` case, PM(6) yields
`|h_hat-h| <= 4p/11` and recovers `w = round((h_hat-C)/p)` (needs the
winding-invariant `C`). For `p=2` this gives `|h_hat-h| <= 8/11 < 1` but not
`< 1/2`; the note does not state the `C`/`w`-recovery contract and instead
phrases the result as a generic certified subclass/threshold. The merged PM(5)
route-A contract gives direct `|h_hat-h| < 1/2`. The note must make this
contract explicit and correct.

### R-SEL-4 (non-blocking but required before merge): verifier coverage gaps.

The verifier hardcodes `V2_COMBINED = 1.1130441254945858` without recomputing the
finite channel maximum (the merged combined verifier computes it). Block D's
mutation is weaker than the mathematical claim (it checks a few points, not the
formula/threshold derivation). The "route-D" block name/comments encode the same
misclassification as the note.

## 5. Comparison against merged notes

- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md): correct on
  its fixed-witness scope; uses route A for AA/CC/AA+CC and route D for AC/CA
  (n_AC=n_CA=1) with exact spatial V_q and the correct PM(5)/PM(6) margins.
  It does not claim a BAL-AC family threshold or route-D-vs-combined domination.
- [bal-meter-506.md](bal-meter-506.md) / [bal-meter-pair-506.md](bal-meter-pair-506.md):
  establish the PM route A / route D terminology that the variant contradicts.

The variant does not supersede or safely extend these notes; it conflicts with
their route classification and uses an invalid margin.

## 6. Decision

**Neither variant is merge-ready.** Preferred commit: **none** (both are
byte-identical and both fail audit for R-SEL-1..R-SEL-3).

Required before any merge of this direction:
1. Cite/link the actual merged notes being reconciled, or remove the phantom
   "route-D exact-boundary note" claim.
2. Fix the route classification: AA with `n_AA=0` is route A; do not call it
   route D. Use PM(5)/Lemma-CMB margin for route-A certificates.
3. If a PM(6)-style `w`-recovery certificate is intended, state it as a separate
   named contract (including known `C`, rounding of `w`, and why it applies),
   and compare like-for-like against the matching PM(5) route-A certificate.
4. Recompute/verify `V2_COMBINED` in the verifier and strengthen mutations to
   cover the threshold formulas.
5. Keep the result explicitly as a small certified-subclass note with no M2
   closure claim.

## 7. Verifier

[verify_506_bal_pairmeter_routeD_vs_combined_selection_audit.py](verify_506_bal_pairmeter_routeD_vs_combined_selection_audit.py)
(stdlib only). It checks the byte-identity of the two variants, the absence of a
merged "routeD exact-boundary" note name, the key merged-note anchors, and the
PM5-vs-PM6 margin arithmetic used in R-SEL-2. `--mutate` makes one block fail.

## Ledger

- Question: which of the two unmerged BAL pair-meter route-D-vs-combined
  certified-subclass variants (05ca356009fb, f9706ff54f1e) is merge-ready for
  #506 M2?
- Result: neither. The two variants are byte-identical; both misclassify AA
  (n_AA=0) as route D and use the PM(6) margin where PM(5) route-A applies,
  producing an invalidly loose threshold (3008 vs correct route-A 13927 at
  h=10^7,L=1000); both reference a non-existent "route-D exact-boundary note".
- Epistemic class: audit finding supported by finite arithmetic and source
  comparison.
- Assumptions: scope lock of #506 M2; merged Lemma PM/CMB notes as cited.
- Evidence: this note; variant verifier run (`PASS` / `--mutate` caught A-E,L);
  [verify_506_bal_pairmeter_routeD_vs_combined_selection_audit.py](verify_506_bal_pairmeter_routeD_vs_combined_selection_audit.py).
- Failed approaches: N/A (selection audit; no new construction attempted).
- Recommended next packet: if this frontier is continued, produce a corrected
  BAL-AC-family route-A certificate note (PM5/CMB only, with C/w-contract stated
  explicitly if PM6 is also considered) that cites actual merged sources and
  compares against [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md).
