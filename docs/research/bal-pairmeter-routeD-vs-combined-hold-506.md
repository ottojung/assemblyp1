# Hold note: BAL pair-meter route-D-vs-combined certified-subclass variants (#506 M2)

**Status.** Hold (do not merge). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common
length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter frontier is in scope.

## Decision

The selection audit for this frontier
(`bal-pairmeter-routeD-vs-combined-selection-audit-506.md`, audit commit
`dc09113c192aed3ee705bd47779bde2be6f2a98c`, merged record `12413fd63fcaa220604f8b75d83f5f2b9347d351`
as provided in task context) gives **no PASS-mergeable recommendation**.
Its decision is: "Neither variant is merge-ready. Preferred commit: none."
Therefore this packet takes the hold path (no merge-prep).

## Variants considered

- `05ca356009fb7f3fa1da9e656c0c33f783b649c8`
- `f9706ff54f1e7e6586c09a18cc53fe2a31f805a1`

Both carry identical content (byte-identical note/verifier, identical tree/patch
ids per the selection audit). Neither commit is an ancestor of
`origin/optimal-noisy` (checked locally: `git merge-base --is-ancestor <commit> origin/optimal-noisy` is false for both).

## Why hold

Per the selection audit (blocking findings R-SEL-1..R-SEL-3):

1. **R-SEL-1 (blocking):** phantom/misidentified merged source. The variant
   claims to reconcile a "route-D exact-boundary note" that does not exist on
   `origin/optimal-noisy` and misattributes `H_spat`/`T_comb` BAL-AC-family
   threshold content to the merged combined budget note.
2. **R-SEL-2 (blocking):** route-A/route-D misclassification and wrong margin.
   For BAL-AC `AA` (`n_AA=0`, `f_AA=t>=1`, `delta_AA=2t`) Lemma PM classifies
   this as route A, not route D; the variant applies the looser PM(6) margin
   while using a route-A spatial bound (inconsistent hybrid). This yields an
   invalidly loose threshold (`t*_D=3008` vs correct route-A PM(5)/Lemma-CMB
   `t >= 13927` at `h=10^7, L=1000`).
3. **R-SEL-3 (blocking):** "certified subclass" / `w`-recovery contract not
   justified as stated (PM(6) gives `|h_hat-h| <= 4p/11`, needs known `C` and
   explicit `w`-rounding contract; not the same as PM(5) direct `<1/2`).

Non-blocking but required before any merge: verifier hardcodes `V2_COMBINED`
without recomputation and mutation coverage is weaker than the mathematical
claim (R-SEL-4).

## Consequence

No merge-prep checklist is produced. No content from either variant is merged.
The frontier remains open; any continuation must fix R-SEL-1..R-SEL-4 per the
selection audit's recommended next packet.

## Evidence

- Selection audit source (read from commit `dc09113c192`): `docs/research/bal-pairmeter-routeD-vs-combined-selection-audit-506.md`.
- Selection-audit verifier: `docs/research/verify_506_bal_pairmeter_routeD_vs_combined_selection_audit.py` (present in the same audit commit; not rerun in this hold packet).
- Local ancestry check: neither variant commit is on `origin/optimal-noisy`.
