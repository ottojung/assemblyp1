# Audit: `bl-balanced-23next-506.md` / `verify_506_bl_balanced_23next.py`

Audit target: `research/506-s51-bl-balanced-23next-20261229` at commit
`a51f6eaf55b46ecdae35c2337397326163d002da` (note
`docs/research/bl-balanced-23next-506.md`, verifier
`docs/research/verify_506_bl_balanced_23next.py`).
Audit branch: `research/506-s51-bl-balanced-23next-audit-20261229` (based
on the target commit). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2 only: exactly `epsilon = 1/20`, primitive circular singleton
own-length `L`-spectrum fibre, unknown length `h >= L >= 2`, branching
allowed, `n` iid uniform-start oriented reads of common length `L`,
estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B>=L`, `0<delta<=1/8`, worst-case
word-RAM `O(nL)`). No other noise rates, no general lower bound, no
milestone-2 closure claim.

## Checklist

- [x] Target commit verified: `a51f6eaf55b46ecdae35c2337397326163d002da`
      (`Add balanced (2,3)/(3,3) D-window note and checks (#506)`).
- [x] Verifier run: `python3 -I docs/research/verify_506_bl_balanced_23next.py`
      exits 0 with `OK (39748 checks)` (matches note).
- [x] Mutation run: `python3 -I docs/research/verify_506_bl_balanced_23next.py --mutate`
      exits 1 with `MUTATION FAIL (691 failures)` (matches note).
- [x] `python3 scripts/check-research-docs.py` passes (before and after the
      small R-001/R-002 wording/comment repairs below).
- [x] Scope lock respected: `epsilon=1/20` stated in header, assumptions,
      and ledger; no other noise rates; no fixed-L/known-length/
      heterogeneous-length extension; no general lower bound; no milestone-2
      closure claim. `B=L` balanced equal-composition primitive pairs with
      `4|L`, `n_a=L/4`, `sum e_rho=3L^2/4` are in scope.
- [x] Labels/epistemic hygiene: status is "small exact research note ...
      not Lean-checked; no milestone 2 closure claim". Claims are separated
      as `[proved]` (D-window/obstruction, algebraic Phi bound form),
      `[numerical arithmetic check]` (Phi crossings), `[numerical/evidence]`
      (exhaustive/sampled checks), and `[judgement]` (failed approaches /
      next packet). No Lean claim, no source/proof conflation.
- [x] D-window/obstruction argument is mathematically sound. For balanced
      primitive `g` and nonzero shift `delta` (the shift between the two
      closest alignments), the imported balanced floor gives
      `D_g(delta) notin {1,2,3}` hence `D_g(delta) >= 4`
      (bl-balanced-d2next-506.md Lemma 1). Rotation isometry and the Hamming
      triangle inequality give
      `D_g(delta)=mm(rot_{rho1}g,rot_{rho2}g) <= mm(rot_{rho1}g,S)+mm(S,rot_{rho2}g)=e1+e2`.
      Therefore `(2,3)` gives `4 <= D_g(delta) <= 5` and `(3,3)` gives
      `4 <= D_g(delta) <= 6`. The obstruction to the `(2,2)` pinning trick is
      real: `(2,2)` has `4<=D<=4` (pinned), while these windows are loose by
      1 and 2 and the finite checks realize every value in the window.
- [x] Phi-crossing numbers checked independently (Decimal `f=(sqrt(57)+1)/30`,
      same formula as verifier/note): `Phi(56,2,3)=0.3821430038912525 <= 0.40`,
      `Phi(60,2,3)=0.40529077936600205 > 0.40`; `Phi(68,3,3)=0.3935122643907526 <= 0.40`,
      `Phi(72,3,3)=0.416660044231332 > 0.40`. Reference
      `Phi(16,2,2)=0.32493095830855545 <= 0.40`,
      `Phi(20,2,2)=0.40611280647512643 > 0.40` also matches.
- [x] Exhaustive/sampled claims match the verifier output:
      `L=8` (312 primitive balanced canonical classes, C(8;2,2,2,2)=2520
      balanced words): `(2,3)` found 96, `D` counts `{4:46,5:50}`, max beta
      `0.1054506118`; `(3,3)` found 384, `D` counts `{4:74,5:52,6:258}`,
      max beta `0.0533285222`. `L=12` (30798 classes, C(12;3,3,3,3)=369600):
      `(2,3)` pairs 72, `D` `{4:18,5:54}`, `n1=n2={1:72}`, max beta
      `0.1050665856`; `(3,3)` pairs 288, `D` `{4:12,5:57,6:219}`,
      `n1=n2={2:288}`, max beta `0.0469950389`. All reported pairs satisfy
      `D>=4`, `D<=e1+e2`, balanced/primitive/non-rotation, and
      `sum e_rho = 3L^2/4`.
- [x] L=12 D/shift construction is justified for these cases: the
      balanced floor + triangle window restricts the relevant shift distance
      to `D in {4,...,e1+e2}` (`{4,5}` for `(2,3)`, `{4,5,6}` for `(3,3)`),
      and the construction enumerates canonical base, rotation, shift with
      `D` in that window, and e1-position modifications realizing `e2`,
      then keeps canonical pairs with exact sorted prefix `(e1,e2)`. This is
      an exhaustive construction for the stated `(e1,e2)` window (not a
      heuristic sample).
- [x] No witness claim is supported: no non-`SEP*` `(2,3)` or `(3,3)` pair is
      exhibited. The sampled search is small/narrow and is explicitly not
      evidence of nonexistence.
- [x] O1/L_cp caveat present: note imports the `(2,2)` context "while O1
      (`L > L_cp(C,k)`) remains open" and states "No BAL-BL-SEP / O1 closure
      and no milestone 2 closure claim"; next-packet recommendation keeps
      `L > L_cp(C,k)` caveat explicit.
- [x] No closure claim: stated in status, body, "What this does not claim",
      result, and ledger.

## Repairs

- **R-001 (sampled-search wording, small).** Section 3c said "found no
  non-`SEP*` (2,3) or (3,3) pair and recorded no (2,3)/(3,3) candidate above
  `0.40`". The verifier output shows `best (2,3) beta=0.0000000000 None` and
  `best (3,3) beta=0.0000000000 None`, i.e. this narrow perturbation search
  encountered no candidate whose sorted profile started `(2,3)` or `(3,3)` at
  all (so the "no candidate above 0.40" statement was vacuously true but
  potentially misleading). Reworded to make the vacuity explicit. No math or
  result changed.
- **R-002 (verifier header comment, small).** The verifier file header said
  `(3,3) only from L>=80`; the actual Phi crossing is `L=72` (and the code,
  checks, and note already used `72`). Corrected the comment to `L>=72`.
  No logic changed.

## Verdict

**PASS with repairs (R-001, R-002).**

The proved D-window claim is correct (`D_g(delta) in {4,5}` for `(2,3)`,
`D_g(delta) in {4,5,6}` for `(3,3)`) and the obstruction to the `(2,2)`
pinning trick is accurately stated and supported by the finite windows. Phi
crossing arithmetic matches the note and independent recomputation. Exhaustive
L=8/L=12 D/shift-construction checks and the sampled search are reported as
claimed; R-001 clarifies that the sampled search saw no target-profile
candidate at all. Scope lock (`epsilon=1/20`, B=L balanced primitive
singleton-fibre, unknown length, common L, O(nL) target context) is respected,
O1/L_cp caveat is present, and no closure/general-lower-bound claim is made.

## Ledger

- Question: Independent audit of `a51f6eaf` (`bl-balanced-23next-506` note +
  verifier): are the D-window/obstruction argument, Phi-crossing numbers,
  exhaustive/sampled claims, no-witness claim, O1/L_cp caveat, no-closure
  claim, and scope lock (`epsilon=1/20`) correct?
- Result: PASS with repairs (R-001 wording clarification for sampled-search
  vacuity; R-002 verifier comment `L>=80` -> `L>=72`). Core proved and
  numerical claims check out.
- Epistemic class: audit judgement [judgement] supported by re-running the
  verifier (`OK (39748 checks)`), mutation (`MUTATION FAIL (691 failures)`),
  `check-research-docs.py` pass, independent Phi recomputation, and manual
  proof inspection of the D-window/triangle/floor argument.
- Assumptions: audit read against scope lock in
  `docs/research/joint-input-linear-goal-506.md` (issue #506, milestone 2,
  exactly `epsilon=1/20`); imported balanced floor / profile-sum / Phi
  facts from cited #506 notes taken as upstream dependencies (not re-proved
  here except the local D-window consequence).
- Evidence: `python3 -I docs/research/verify_506_bl_balanced_23next.py` ->
  `OK (39748 checks)`; `--mutate` -> `MUTATION FAIL (691 failures)`, exit 1;
  `python3 scripts/check-research-docs.py` -> pass; independent Decimal
  Phi crossings as listed above.
- Failed approaches: none needed; no code-logic repair required.
- Recommended next packet: (judgement) per note: either prove a structural
  constraint on which `D in {4,5}` / `{4,5,6}` values are compatible with
  balanced equal-composition and the `(e1,e2)` profile beyond floor+triangle,
  or run a larger targeted search for a `(2,3)` non-`SEP*` witness at
  `L>=60` (first Phi-uncertified length), keeping O1's `L > L_cp(C,k)` caveat
  explicit.
- Branch: `research/506-s51-bl-balanced-23next-audit-20261229`
- Commit: (this commit)
