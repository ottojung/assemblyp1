# Audit: DA end-extremes extension for O3-type windows (#506 M2)

Status: independent audit note. 2026-12-31.

Target (audited commit, not modified by this audit):
`blbalanced_o3_family4_506` @
`2803f744adaff546a10b760c8fe0967bade52547`
("research: DA end-extremes dichotomy for O3 3-blocks (#506 M2)").

Audited files:
- `docs/research/o3-da-end-extremes-extension-506.md`
- `docs/research/verify_506_o3_da_end_extremes_extension.py`

Scope lock (checked, unchanged): exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. No other noise rates. No milestone closure claim.
The note is labeled "small exact note; not independently audited;
not Lean-checked" and does not claim M2 closure.

## Verdict

**PASS.**

The DA end-extremes dichotomy is mathematically defensible at the stated
scope. Lemma D(a) is a correct imported citation of the end-avoiding DA
obstruction (three-block-next-506 Lemma 5 / obstruction note Lemma B(3)).
Lemma D(b) correctly shows that a both-end-captured O3-type window has its
two extreme variant columns in the fixed end blocks and its middle variant
column in some admissible middle block, so the resulting DA member contains
all three variant columns and is a certificate iff no other `lambda`-window
anchor matches `F` at those three columns (Lemma 2(1) of
three-block-o3-506). Lemma D(c) correctly shows that one-end-captured O3-type
windows leave at least one of the two non-fixed-end extreme columns uncovered
by every DA member, hence every DA member has count `>= 2 > c(F)`. The
constructed witnesses support the stated numerical claims. No M2 closure is
claimed.

## Checklist

### 1. Scope / non-overclaim

- **PASS.** Note states no M2 closure, no affordable complete family for all
  O3-type windows, no treatment of the Lemma 2(1) no-other-window condition
  beyond citation, no `L < h < 2L` special handling, no non-O3-type `C_506`
  claim. It only sharpens the DA boundary by end-extremes capture.
- **PASS.** No merged note is edited by the commit. Links are relative to
  `docs/research/`.
- **PASS.** Labels are used (`[proved]`, `[numerical]`, `[judgement]`,
  `[imported]`, `[definition]`).

### 2. Imported dependencies

- **PASS.** `three-block-o3-506.md` Lemma 2(1) states exactly the used
  criterion: a sub-pattern containing the three variant-column points has
  `c(P)=c(F)=1` iff no other `lambda`-window anchor agrees with `F` at
  `a_1,a_2,a_3`.
- **PASS.** `three-block-next-506.md` Lemma 5 gives the end-avoiding DA
  obstruction for O3-type/extreme-variant-column cases: fixed end blocks miss
  extreme variant columns and the middle block (length `<= beta`) covers at
  most one variant column, so count `>=2`.
- **PASS.** `o3-three-block-affordable-obstruction-506.md` Lemma B(3) /
  Corollary C give the same fixed-two-anchor obstruction used as context.

### 3. Lemma D(a) end-avoiding obstruction

- **PASS (imported).** Correctly restates Lemma 5 / Lemma B(3): when
  `a_1 >= b1` and `a_3 < lambda-b3`, both fixed end blocks miss both extremes
  and the middle block covers at most one of the three variant columns, so
  every `P_d(F)` has `c(P_d(F)) >= 2 > c(F)`.

### 4. Lemma D(b) both-end-captured certificate form

- **PASS.** Left/right coverage is definitional: `a_1 < b1` places `a_1` in
  `[0,b1)`, `a_3 >= lambda-b3` places `a_3` in `[lambda-b3,lambda)`.
- **PASS.** Middle-column admissibility: from right capture and spacing,
  `a_2 <= a_3-beta <= lambda-1-beta <= lambda-b3-1` (uses `a_3 <= lambda-1`
  and `beta >= k >= b3`); and `a_2 >= lambda-b3` would force
  `a_3 >= a_2+beta >= lambda-b3+beta > lambda-1`, contradiction. From left
  capture and spacing, `a_2 >= a_1+beta >= beta >= k >= b1+b2`. Hence
  `a_2 in [b1+b2, lambda-b3-1]`.
- **PASS.** Explicit admissible middle position: `d := min(lambda-b3, a2+b2)`
  has `d <= lambda-b3` and `d >= min(a2+1,b1+b2+1) >= b1+b2`. Also
  `a_2 < d` because `lambda-b3 >= a2+1` and `a2+b2 >= a2+1`; and
  `a_2 >= d-b2` because `d-b2 = min(lambda-b3-b2, a2) <= a2`. Therefore
  `a_2 in [d-b2,d)`. (The note's `d=a2+1` special case is also admissible.)
- **PASS.** Certificate equivalence is exactly Lemma 2(1): `P_d(F)` contains
  `(a_i,F[a_i])` for `i=1,2,3`, near-copies `F^(1),F^(2),F^(3)` do not match
  it, and `c(P_d(F))=c(F)=1` iff no other anchor matches `F` at those three
  columns.

### 5. Lemma D(c) one-end-captured obstruction

- **PASS.** Left-captured/right-avoiding case (`a_1 < b1`, `a_3 < lambda-b3`):
  left end covers `a_1`; right end does not cover `a_3` and by ordering
  `a_2 < a_3 < lambda-b3` covers neither `a_2` nor `a_3`; left end does not
  cover `a_2` because `a_2 >= a_1+beta >= beta >= k >= b1`. Thus fixed end
  blocks cover exactly `{a_1}` and miss `{a_2,a_3}`. The middle block has
  length `b2 <= beta <= a_3-a_2`, so it covers at most one of `a_2,a_3`;
  the uncovered one gives a matching near-copy and `c(P_d(F)) >= 2`.
- **PASS.** The symmetric right-captured/left-avoiding case follows by the
  same argument with left/right and `a_1/a_3` exchanged (an order-reversal of
  the window). The audit verifier also checks a right-captured/left-avoiding
  combinatorial instance.

### 6. Numerical witnesses

- **PASS.** Original verifier `verify_506_o3_da_end_extremes_extension.py`
  passes (`OK`). `--mutate` fails (exits 1).
- **PASS.** Both-end-captured constructed witness `(5,450,990)` on the
  `Random(50661)`/length-7000 O3 construction has `h=7000`, `L=1000`,
  `lambda=999`, `k_S=39`, `S` primitive, `c(F)=1`, and exact one-column
  near-copy differences at `5,450,990`.
- **PASS.** For split `(13,13,13)`, `(5,450,990)` is both-end-captured
  (`5 < 13`, `990 >= 986`) and a DA member whose middle block covers `450`
  has count 1.
- **PASS.** One-end-captured variant `(5,450,800)` is left-captured/right-
  avoiding (`5 < 13`, `800 < 986`); every DA member has count `>=2` for
  `(13,13,13)`. Independently confirmed by the audit verifier to be O3-type
  (`c(F)=1`, exact one-column differences at `5,450,800`).
- **PASS.** Original O3 `(100,450,800)` is end-avoiding for the checked
  standard splits and has no DA count-1 member for `(13,13,13)`, while the
  centered 3-block certificate has count 1.

## Residual risks / notes

- The original verifier does not explicitly re-check that the one-end-captured
  constructed variant `(5,450,800)` is O3-type (`c(F)=1`, exact one-column
  near-copies), though it is constructed by the same O3 mechanism and the
  audit verifier confirms those properties.
- The original verifier's combinatorial sweep includes left-captured/right-
  avoiding cases but no explicit right-captured/left-avoiding named column
  configuration; the proof handles this by symmetry and the audit verifier
  adds a symmetric combinatorial check.
- Lemma D(b) gives a certificate only under the Lemma 2(1)
  no-other-window-matches-three-columns condition; the note states this
  correctly and does not claim the condition for all both-end-captured
  O3-type windows.

## Audit artifacts

- `docs/research/o3-da-end-extremes-extension-506-audit.md` (this note)
- `docs/research/verify_506_o3_da_end_extremes_extension_audit.py`

## Reproduction

- `python3 -I docs/research/verify_506_o3_da_end_extremes_extension.py`
- `python3 -I docs/research/verify_506_o3_da_end_extremes_extension.py --mutate` (expected exit 1)
- `python3 -I docs/research/verify_506_o3_da_end_extremes_extension_audit.py`
- `python3 -I docs/research/verify_506_o3_da_end_extremes_extension_audit.py --mutate` (expected exit 1)
- `python3 scripts/check-research-docs.py`
