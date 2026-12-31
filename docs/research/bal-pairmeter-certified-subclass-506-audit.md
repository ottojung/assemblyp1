# Audit: BAL certified rich-same-pair subclass note (epsilon=1/20, #506 M2)

**Verdict. PASS (defensible). No M2 closure claim.**

## Audited target

- Commit: `8efb68e73` (`research: BAL-AC rich-same-pair certified subclass for #506 M2`)
- Worktree: `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_bal_followup3_506`
- Note: `docs/research/bal-pairmeter-certified-subclass-506.md`
- Verifier: `docs/research/verify_506_bal_pairmeter_certified_subclass.py`

## Scope check

The note states the #506 M2 scope lock exactly (epsilon=1/20 symmetric
substitution, primitive circular singleton own-length L-spectrum fibre truths
of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start
oriented reads of common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
It limits itself to the BAL pair-meter budget question and contains explicit
no-closure/no-extension claims (no BAL closure, no new XREP-RM branch, no
`c_RM` change, no route-D/larger-alphabet/non-BAL claim, no Lean proof).

## Claim checks (independent)

1. **BAL-AC construction/counts (Lemma BAL-AC).** For
   `S_{w,t}=A^{t+1}C^{t+1}(AC)^{w-t-1}`, `w>=2`, `1<=t<=w-1`: length is
   `2w`; letter counts are `N_A=N_C=w` so `delta_A=delta_C=0`; cyclic pair
   counts are `f_AA=f_CC=t`, `f_AC=f_CA=w-t` (boundary/wrap count verified,
   including the `t=w-1` edge case `A^w C^w`); primitivity holds (unique
   maximal A-run for `t<w-1`, unique A-block for `t=w-1`, `w>=2`). The
   verifier's block B confirms reference cases including `(w,t)=(2500,13)`.
2. **Constants/floor.** With `rho=3307/3136`, `R=59/56`, `c_B=1/52500`,
   `ln8192=log(8192)`, `L=1000,p=2,m=998`: `H_floor = 18*ln8192*L/(m*c_B) =
   8,532,377.8689...` and `2*H_floor = 17,064,755.7378...` (smallest even h is
   17,064,756). Matches note.
3. **Obstruction side (A).** VFO gives floor obstruction for `h < H_floor`.
   The leading signal-term necessary condition against full budget is
   `t >= sqrt(54*rho^2*L*ln8192/(m*c_B)) = 5335.24...` (integer >=5336), as
   stated. (The sufficient half-split threshold in (B) is larger: 10671.)
4. **Certification side (B).** For `h >= 2*H_floor`,
   `D = c_B*h^4/(L*ln8192)-18*h^3/m >= c_B*h^4/(2*L*ln8192)`. The split
   conditions `54*rho^2*h^4/(m*t^2) <= D/2` and `2*(R^2+1)*h^2/t <= D/2` give
   `t >= ceil(sqrt(216*rho^2*L*ln8192/(m*c_B))) = 10671` and
   `t >= 8*(R^2+1)*L*ln8192/(c_B*h^2) = 2.74e-5` at `h=2*H_floor` (<1). Thus
   every `S_{w,t}` with `h=2w>=17,064,756` and `10671<=t<=w-1` is certified by
   the stated sufficient split. Algebra independently re-derived.
5. **Concrete witness (C).** For `(L,h,t)=(1000,10^7,13927)`, `w=5*10^6`,
   `Bpair({AA}) = (54*rho^2*h^4/(m*t^2)+18*h^3/m+2*(R^2+1)*h^2/t)*ln8192 =
   1.90474788449e20 <= 1.90476190476e20 = c_B*h^4/L` (relative margin
   7.36e-6). Inequality is correct.
6. **Imports.** Proposition VFO/Corollary CT exist in
   `bal-pairmeter-floor-obstruction-506.md` (commit 25294c679, present on
   branch `research/506-s51-bl-balanced-bal-followup2-mergeprep-20261231`).
   Lemma CPU/CMB and Proposition BLB exist in
   `docs/research/bal-combined-pair-budget-506.md`. Lemma PM exists in
   `docs/research/bal-meter-506.md`.

## Minor findings (non-blocking)

- **R1 (provenance wording).** The note says "merged packet, read from commit
  25294c679" for the floor-obstruction source. Commit 25294c679 is real but is
  on a non-merged branch (not an ancestor of 8efb68e73 and not on
  origin/optimal-noisy at audit time); "merged packet" is slightly ambiguous.
  The explicit hash makes the source auditable.
- **R2 (verifier L semantics).** Block L warns but does not fail when a
  referenced `.md` file is missing locally; it only fails when the reference
  text is absent from the note. This weakens local-link enforcement for
  out-of-worktree imports.
- **R3 ("sharp split" wording).** The abstract/ledger use "sharp
  obstruction/certification split", but there is an uncovered gap between the
  necessary full-budget signal condition (`t>=5336`) and the sufficient
  half-split certification condition (`t>=10671`), and between `H_floor` and
  `2*H_floor` for the stated sufficient condition. The proposition-level (A)/(B)
  statements are precise and do not claim a complete dichotomy.
- **R4 (display precision).** The concrete witness Bpair value is shown as a
  rounded decimal integer; the underlying real/ceil value is within float
  display of the stated number and the budget inequality is correct.

None of R1-R4 affect the certified-subclass claim or the no-closure scope.

## Verifier/mutate evidence

Commands run (target worktree):

- `python3 -I docs/research/verify_506_bal_pairmeter_certified_subclass.py` -> PASS
  (`A,B,C,D ok; L warns that bal-pairmeter-floor-obstruction-506.md is not in
  worktree, but exits 0`).
- `python3 -I docs/research/verify_506_bal_pairmeter_certified_subclass.py --mutate`
  -> exit 1 (`OK: mutation checks caught (A,B,C,D,L)`).

Also run in audit worktree:

- `python3 scripts/check-research-docs.py` -> PASS.

## Verdict

PASS. The BAL-AC family/identities, obstruction/certification algebra, and
concrete witness are mathematically defensible at the stated scope. No M2
closure claim.
