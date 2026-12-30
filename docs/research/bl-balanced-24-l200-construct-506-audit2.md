# Audit: `B = L` balanced `(2,4)` direct `D`-constraint realization at `L >= 196` (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS).** Session 51, 2026-12-29,
branch `research/506-s51-bl-balanced-24-l200-construct-audit2-20261229`, based on target
commit `5620006cca1ac825515b2913ad66ce18350df423` on
`research/506-s51-bl-balanced-24-l200-construct-20261229` (based on
`origin/optimal-noisy`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2,
exactly `epsilon=1/20`).

## 0. Target and setup

Audited target (fetched and verified):

- `5620006cca1ac825515b2913ad66ce18350df423`
  `Add balanced (2,4) D-constraint realization note for #506`
- files: `docs/research/bl-balanced-24-l200-construct-506.md`,
  `docs/research/verify_506_bl_balanced_24_l200_construct.py`

Setup performed: `git fetch origin research/506-s51-bl-balanced-24-l200-construct-20261229`;
verified FETCH_HEAD = `5620006cca1ac825515b2913ad66ce18350df423`; created audit
branch `research/506-s51-bl-balanced-24-l200-construct-audit2-20261229` on that commit.
No other branches edited; no GitHub posts.

## 1. Checks run

| Check | Command | Result |
|---|---|---:|
| Verifier | `python3 -I docs/research/verify_506_bl_balanced_24_l200_construct.py` | `OK (146 checks)` |
| Mutation | `python3 -I docs/research/verify_506_bl_balanced_24_l200_construct.py --mutate` | `MUTATION FAIL (Phi threshold at L=196 detected)`, exit 1 |
| Research-doc integrity | `python3 scripts/check-research-docs.py` | passed |

Independent spot-check (stdlib, separate from verifier): for `m=49`, `L=196`,
`g_m="TGTACGCA"+("TGCA")^47`, `S_m="CGTACGTA"+("TGCA")^47` (swap at positions
0,6), both are balanced (`n_a=49` for each `a`), primitive, non-rotation,
`D_g(4)=mm(g,rot_4 g)=4`, profile is
`{2:1, 4:2, 6:46, 190:47, 194:2, 196:98}` with `(e1,e2)=(2,4)`, sum
`28812 = 3*L^2/4`, and
`beta = 0.11906354108577644 < 0.40`. The Phi-maximal profile stated in the note
(`e_1=2, e_2=...=e_50=4, e_51=194, e_52=...=e_196=196`) has sum `28812` and
`beta = f^2 + 49*f^4 + f^194 + 145*f^196 = 0.404474345485982 = U_{2,4}(196)`.
Matches the note.

## 2. Checklist

- **Construction/claims: PASS.** The explicit family is correct as checked:
  `g_m`/`S_m` definitions match the note and the d2next base string
  (`"TGTACGCA"+("TGCA")^(m-2)`); the swap is exactly at positions 0,6;
  balanced/primitive/non-rotation hold for checked `m=5,10,20,30,40,49,60`;
  `D_g(4)=4` holds for those `m`; the reported profile shape
  `{2:1,4:2,6:m-3,L-6:m-2,L-2:2,L:2m}` is verified for checked `m`
  (and the note explicitly qualifies this as a finite-family observation,
  not proved for all `m>=5`); the sum identity `3L^2/4` holds; `beta=0.11906...<0.40`.
- **`Phi` threshold / first uncertified: PASS.** `U_{2,4}(L)=f^2+f^4+Phi(L,2,4)`
  is certified `<=0.40` for all checked `4|L <= 192` and uncertified at
  `L=196` (`0.4044743455...`) and `L=200` (`0.4110713351...`) by the verifier.
  The note's "first Phi-uncertified `(2,4)` length" claim is supported.
  (The title says "range `L>=196`"; the verifier checks 196 and 200 explicitly
  and all `4|L<=192` as certified; the monotone growth is arithmetically
  evident but not asserted as a separate proved lemma in the verifier.)
- **No closure claim: PASS.** The note states "no milestone 2 closure claim"
  in status/section 5/ledger, "No proof that no balanced non-`SEP*` `(2,4)`
  pair exists", "No closure of BAL-BL-SEP, O1/O2/O3, or milestone 2",
  and "No general lower bound, no Lean-checked statement".
- **O1/L_cp caveat: PASS (not applicable / no overclaim).** The note does not
  claim to refute O1 or to reach `L_cp`; it is a `(2,4)` realization/search
  note, not a `(2,2)` O1 witness. Section 5 explicitly disclaims closure of
  O1/O2/O3 and the ledger recommends keeping O1/`L_cp` and non-closure explicit
  in follow-up work. No O1/L_cp overclaim is present.
- **Scope lock epsilon=1/20: PASS.** Title/body state exactly `epsilon=1/20`;
  `f=(sqrt(57)+1)/30` is the `epsilon=1/20` parameter; scope lock is cited;
  no other noise rates are considered.
- **Bounded search honesty: PASS.** The code matches the stated search:
  exhaustive over all `D`-admissible swaps (`D in {4,5,6}`, any delta with
  the distance-4 realization) for `L=40,80`; for `L=196` (`m=49`) it enumerates
  all `D=4,delta=4` admissible swaps (188 candidates) and checks every one
  (94 give `(2,4)`, all with the same profile shape / `beta=0.11906...`);
  small random near-periodic search at `L=40` (20 perturbations + 66 structured
  swaps, `delta<=20`, `D in {4,5,6}`). The note's "sampled" wording for the
  `L=196` D=4,delta=4 case is slightly understated (the code actually checks
  all 188 candidates in that class) but is not an overclaim; absence is
  explicitly bounded to the searched classes.
- **Mutation adequacy: PASS (limited but live).** `--mutate` flips the
  `L=196` Phi-certification sense (asserts `ub <= THRESH`) and exits 1 on the
  real bound. This confirms the key threshold gate is live; it does not mutate
  family/profile/search logic. Adequate for this finite construction/search
  note; not a completeness proof of the verifier.

## 3. Additional audit observations

- **D-constraint logic:** for a balanced `(2,4)` pair with closest alignments at
  `rho1=0, rho2=delta`, the triangle inequality gives
  `D_g(delta)=mm(rot_{rho1}g,rot_{rho2}g) <= e_{rho1}+e_{rho2}=a=6`, and the
  balanced primitive floor gives `D_g(delta)>=4` (imported from d2next). The
  construction uses `D=4, delta=4, a=6`, which satisfies `D<=a`.
- **Imported-fact consistency:** the `D>=4` floor matches
  `bl-balanced-d2next-506.md`; the `Phi` sandwich/formula matches
  `bl-balanced-fullprofile-polar-506.md` (the older note's `(2,4) at L>=200`
  example is coarser than this note's exact `L=196` boundary; no contradiction).
- **Notation reuse:** `S_m` is defined locally in this note as the swap of
  `g_m` (different from the `S_m` in d2next). This is explicit in the note and
  not ambiguous.
- **No semantic repair needed.** No claim was changed.

## 4. Repairs

None.

## 5. Verdict

**PASS.**

The explicit balanced `(2,4)` `D=4,delta=4` realization at `L=196` (and the
checked `m=5,10,20,30,40,49,60` family) is independently confirmed; the Phi
first-uncertified boundary at `L=196` is verified; bounded D-admissible swap
searches found no non-`SEP*` `(2,4)` witness in the stated ranges/classes. The
note makes no closure/O1/L_cp/general-lower-bound claim and keeps the
`epsilon=1/20` scope lock explicit.

## 6. Ledger

- **Question:** Is the target balanced `(2,4)` `L>=196` direct `D`-constraint
  realization note/verifier an honest finite construction/search record at
  exactly `epsilon=1/20`?
- **Result:** Yes. The explicit `m=49` (`L=196`) witness has the reported
  profile `{2:1,4:2,6:46,190:47,194:2,196:98}`, `(e1,e2)=(2,4)`,
  `beta=0.1190635411...<0.40`, `D_g(4)=4`, balanced/primitive/non-rotation.
  `U_{2,4}(196)=0.4044743455...>0.40` is the first Phi-uncertified `(2,4)`
  length (all `4|L<=192` certified by the verifier). Bounded D-admissible swap
  searches (exhaustive `L=40,80` over `D in {4,5,6}`; all 188 `D=4,delta=4`
  candidates at `L=196`; small random near-periodic `L=40`) found no non-`SEP*`
  `(2,4)` witness.
- **Epistemic class:** independent audit of an explicit finite-checked
  construction/realization + bounded search evidence + proved-arithmetic
  threshold. Not Lean-checked.
- **Assumptions:** scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
  `epsilon=1/20`; balanced equal-composition `B=L` primitive pairs (`4|L`,
  `n_a=L/4`); imported `Phi`/orbit/floor facts as cited by the target note.
- **Evidence:** target verifier `OK (146 checks)`; `--mutate` exit 1; independent
  stdlib spot-check of the `L=196` witness/profile/beta/Phi-maximal value;
  `python3 scripts/check-research-docs.py` pass.
- **Failed approaches:** none (audit packet; no repair needed).
- **Recommended next packet:** [judgement] either (a) prove the family profile
  shape for all `m>=5` and/or prove a structural upper bound showing `D=4`
  near-periodic `(2,4)` swaps cannot produce `>=50` alignments at distance `<=4`,
  or (b) search for a non-`SEP*` `(2,4)` witness using a different
  `D`-realization (`D=5/6` or non-swap `S`) under orbit/deficit constraints;
  keep O1/`L_cp` and non-closure explicit.
- **Branch:** `research/506-s51-bl-balanced-24-l200-construct-audit2-20261229`
- **Commit:** (this commit)
