# Audit: `bl-balanced-23construct-506.md` / `verify_506_bl_balanced_23construct.py`

Audit target: `research/506-s51-bl-balanced-23construct-20261229` at commit
`861c7985f29734154067a16b09ca9935b90186c9` (note
`docs/research/bl-balanced-23construct-506.md`, verifier
`docs/research/verify_506_bl_balanced_23construct.py`).
Audit branch: `research/506-s51-bl-balanced-23construct-audit-20261229`
(based on the target commit). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2 only: exactly `epsilon = 1/20`, primitive circular singleton
own-length `L`-spectrum fibre, unknown length `h >= L >= 2`, branching
allowed, `n` iid uniform-start oriented reads of common length `L`,
estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B>=L`, `0<delta<=1/8`, worst-case
word-RAM `O(nL)`). No other noise rates, no general lower bound, no
milestone-2 closure claim.

## Checklist

- [x] Target commit verified: `861c7985f29734154067a16b09ca9935b90186c9`
      (`Add B=L balanced (2,3) construction attempt note for 506`).
- [x] Verifier run: `python3 -I docs/research/verify_506_bl_balanced_23construct.py`
      exits 0 with `OK (260 checks); found_23=0 best_beta_23=0.000000`
      (matches note).
- [x] Mutation run: `python3 -I docs/research/verify_506_bl_balanced_23construct.py --mutate`
      exits 1 with `MUTATION FAIL` (2 failures: `(2,3) D window {4,5}` and
      `(2,3) window width 1`), matching the note's stated mutation.
- [x] `python3 scripts/check-research-docs.py` passes.
- [x] Scope lock respected: `epsilon=1/20` stated throughout (title, body,
      evidence, references); no other noise rates; no fixed-L/known-length/
      heterogeneous-length extension; no runtime/algorithm claim; no general
      lower bound; no milestone-2 closure claim.
- [x] Labels/epistemic status present and used: status line says "small exact
      research note (proved `D`-window restatement, proved hypothetical
      rho=4k beta-lower-bound thresholds, small algebraic/exhaustive
      obstruction for the natural `(2,2)`-family extension, and a narrow
      targeted no-witness search; no non-`SEP*` witness found; not
      Lean-checked; no milestone 2 closure claim)"; body uses `[proved]`,
      `[proved arithmetic; existence not established]`,
      `[proved by case split]`, `[numerical]`, `[numerical/evidence]`.
- [x] No witness / no closure claim: section 4 reports "found **no** `(2,3)`
      pair..." and "not evidence of nonexistence"; section 5 states "No
      non-`SEP*` witness was found. Therefore no `O1`/`L_cp` or
      residual-menu evaluation was triggered"; section 6 states "No
      non-`SEP*` witness is exhibited..." and "No ... closure claim for
      milestone 2."
- [x] O1 / `L_cp` caveat explicit: section 5 names `O1`/`L_cp`,
      `U_BL(n,delta)`, menu / tau_* guards, cites
      [bl-balanced-residual-506.md](bl-balanced-residual-506.md), and says
      "Non-`SEP*` alone is **not** contest-residual membership and is
      **not** closure."
- [x] D-window claim checked: for balanced equal-composition primitive
      non-rotation pair, balanced floor gives `D_g(delta) >= 4` (imported)
      and triangle gives `D_g(delta) <= e1+e2`; therefore `(2,3) -> {4,5}`,
      `(3,3) -> {4,5,6}`. This matches
      [bl-balanced-23next-506.md](bl-balanced-23next-506.md) (proved).
- [x] Hypothetical rho=4k beta lower bounds checked (arithmetic, conditional
      on existence): `f=(sqrt(57)+1)/30`, `f^2~0.081219375`,
      `f^3~0.023146957`, `f^4~0.006596658`. `(2,3)` analog
      `beta >= f^2+f^3+(m-2)*f^4`: `m=46` gives `0.394643... < 0.40`,
      `m=47` gives `0.401239... > 0.40` (`L=188`). `(3,3)` analog
      `beta >= 2*f^3+(m-2)*f^4`: `m=55` gives `0.395937... < 0.40`,
      `m=56` gives `0.402533... > 0.40` (`L=220/224`). The note correctly
      labels these as algebraic consequences conditional on existence.
- [x] Phi-crossing context consistent with imported 23next note:
      `(2,3)` first uncertified at `L=60` (56 certified) and `(3,3)` at
      `L=72` (68 certified); verifier checks these boundaries and the
      monotone certified ranges used.
- [x] Search ranges / no false exhaustiveness: section 3b states exhaustive
      2-swap of `g_m` for `m=3..12` and sampled for `m=15,20` (2500 swaps,
      seed 506231); section 4 states deterministic sampled search (seed
      506232) over `L in {60,72,80,100,120,160,200}` using periodic
      `("TGCA")^m` plus 6 random balanced primitive bases per length, 120
      random 2-swaps per base, identity-alignment/2-swap candidates only,
      "narrow ... not evidence of nonexistence". This matches the verifier.
- [x] Verifier coverage is adequate for stated claims: [A] f constant /
      `ln(1/f)>=1.255` / `f^2` identity; [B] D-window arithmetic for
      (2,2),(2,3),(3,3); [C] Phi crossing/bounds; [D] hypothetical
      lower-bound formulas and threshold monotonicity for (2,3)/(3,3) plus
      (2,2) sanity; [E] exhaustive/sampled 2-swap no-(2,3)-partner check on
      `g_m`; [F] targeted sampled no-witness search; [G] mutation.
- [x] No source/proof/conjecture conflation: hypothetical rho=4k patterns
      are explicitly not claimed realizable; non-`SEP*` is not treated as
      residual membership; no closure/lower-bound claim.

## Repairs

- **R-001 (applied, proof-clarity correction in section 3a).** The 3a
  case split overstated the condition for preserving `e_0'=2` as
  `S_m[j]=='T'` and omitted the `S_m[j]=='C'` case (which also preserves
  `e_0'=2` when `j!=4`, since position 0 remains a mismatch and position j
  remains a match). It also stated "position 0 always becomes a new
  difference..." which is true only in the `T` case; in the `C` case
  position 0 stays a match. The conclusion `e_4' in {2,4}` remains
  correct: `S_m[j]=='T'` gives net `+1/-1 = 2` or `+1/+1 = 4` as before;
  `S_m[j]=='C'` gives net `0+0 = 2` in both subcases
  (`j==4*(m-1)+2`, an original e_4 difference, or `j==4*p+2`, `p=1..m-2`).
  Repaired section 3a to state the correct `e_0'=2` condition
  (`S_m[j] in {'C','T'}`, `j!=4`), cover both `T` and `C` cases, and keep
  the conclusion unchanged. The verifier already exhaustively covers the
  relevant 2-swap space for `m=3..12` and sampled for `m=15,20`.

## Verdict

**PASS with repairs (R-001 applied).**

The D-window restatement, hypothetical rho=4k threshold arithmetic, search
ranges, non-witness/no-closure language, O1/`L_cp` caveat, and scope lock are
correct. The only issue found was an incomplete case split in section 3a
(missing the `S_m[j]=='C'` branch of the `e_0'=2` condition); its conclusion
was unchanged and is supported by the corrected case split and by the
existing exhaustive/sampled verifier checks.

## Ledger

- Question: Independent audit of `861c7985`
  (`bl-balanced-23construct-506` note + verifier): are the (2,3)
  construction attempt claims, D-window statements, hypothetical rho=4k
  threshold arithmetic, search ranges/non-exhaustiveness, no-witness/no-closure
  language, O1/`L_cp` caveat, and `epsilon=1/20` scope lock correct?
- Result: PASS with repairs (R-001 applied). D-window and hypothetical
  threshold arithmetic are correct; search is narrow/sampled as stated; no
  witness/closure/O1-resolution is claimed. R-001 corrected an incomplete
  3a case split (missing `S_m[j]=='C'` branch) without changing the
  conclusion.
- Epistemic class: audit judgement [judgement] supported by re-running the
  verifier (`OK (260 checks); found_23=0 best_beta_23=0.000000`), mutation
  (`MUTATION FAIL`, 2 failures), `check-research-docs.py` pass, manual
  arithmetic checks of the D-window and rho=4k thresholds, and manual
  inspection of the 3a case split.
- Assumptions: audit read against scope lock in
  `docs/research/joint-input-linear-goal-506.md` (issue #506, milestone 2,
  `epsilon=1/20` only); imported balanced-floor/triangle/Phi facts as cited
  from existing 506 notes.
- Evidence: commands above; manual checks: `f^2+f^3+44*f^4=0.394643...<0.40`,
  `+45*f^4=0.401239...>0.40` (`m=46/47`); `2*f^3+53*f^4=0.395937...<0.40`,
  `+54*f^4=0.402533...>0.40` (`m=55/56`); 3a `e_0'=2` condition and T/C
  case split checked against small concrete family instances.
- Failed approaches: none needed; no script bug found.
- Recommended next packet: (judgement) keep this as a narrow no-witness
  attempt; if continued, target a structural realizability/obstruction
  argument for the hypothetical `(2,3)` rho=4k pattern (or another
  explicit construction family) at the first Phi-uncertified lengths
  (`L>=60`), while keeping O1/`L_cp` residual-menu obligations explicit and
  not treating non-`SEP*` alone as residual membership or milestone-2
  closure.
- Branch: `research/506-s51-bl-balanced-23construct-audit-20261229`
- Commit: (this audit commit)
