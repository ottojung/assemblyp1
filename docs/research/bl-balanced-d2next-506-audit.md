# Audit: `bl-balanced-d2next-506.md` / `verify_506_bl_balanced_d2next.py`

Audit target: `research/506-s51-bl-balanced-d2next-20261229` at commit
`56d173283de16683734fdef3218ba93719656b6e` (note
`docs/research/bl-balanced-d2next-506.md`, verifier
`docs/research/verify_506_bl_balanced_d2next.py`).
Audit branch: `research/506-s51-bl-balanced-d2next-audit-20261229` (based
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

- [x] Target commit verified: `56d173283de16683734fdef3218ba93719656b6e`
      (`Add B=L balanced (2,2) D=4 proof and explicit non-SEP* witness (#506)`).
- [x] Verifier run: `python3 -I docs/research/verify_506_bl_balanced_d2next.py`
      exits 0 with `OK (38525 checks)` (matches note).
- [x] Mutation run: `python3 -I docs/research/verify_506_bl_balanced_d2next.py --mutate`
      exits 1 with `MUTATION FAIL (571 failures)` (matches note).
- [x] `python3 scripts/check-research-docs.py` passes.
- [x] Scope lock respected: `epsilon=1/20` stated throughout; no other noise
      rates; no fixed-L/known-length/heterogeneous-length extension; no
      general lower bound; no milestone-2 closure claim.
- [x] Labels present and used: `[proved]`, `[numerical]`, `[judgement]`,
      plus explicit "proved witness + numerical family" section label; status
      states "not Lean-checked; no milestone 2 closure claim".
- [x] O1 / `L_cp` caveat explicit: the witness is stated NOT to refute O1 of
      `bl-balanced-residual-506.md` because O1 requires `L > L_cp(C,k)`; also
      not claimed as a resolved `B=L` contest-residual member (needs remaining
      `U_BL` guards / menu items).
- [x] `(2,2) D=4` argument is mathematically sound given the lemma:
      `delta=rho2-rho1 != 0`, rotation isometry gives
      `D_g(delta)=mm(rot_{rho1}g,rot_{rho2}g)`, triangle inequality gives
      `<=2+2=4`, lemma gives `>=4`, hence `D_g(delta)=4`.
- [x] Balanced floor lemma core argument is sound: `d=gcd(L,h)`, `m=L/d`,
      `d` cycles of length `m`; nonconstant cycle contributes >=2 cyclic
      changes so `D=1` impossible; `D=2` means one nonconstant 2-run cycle
      with run lengths `r,m-r`, `0<r<m`; `D=3` means one nonconstant 3-run
      cycle with three distinct run letters and run lengths `r1,r2,r3`,
      `r1+r2+r3=m`, `0<r_i<m`; an outside letter forces `c_W=d/4` integer,
      and a run letter inside the nonconstant cycle forces
      `r_i = m*(d/4-c_X)`, a multiple of `m`, contradiction. Primitive
      excludes `D=0`. This is a real proof.
- [x] Witness construction is correct: `S_m="CGTA"+("TGCA")^(m-1)`,
      `g_m` swaps positions 0 and 4 (C<->T), preserving balanced
      equal composition (`m` of each letter). Deviation-from-`("TGCA")^m`
      claim checked: `S_m` deviates at positions 0,2; `g_m` deviates at
      positions 2,4.
- [x] `m=39` (`L=156`) witness arithmetic checked: profile counts
      `{2:2,4:37,152:38,156:79}` sum to 156 and weighted sum
      `4+148+5776+12324=18252 = 3*156^2/4`; beta
      `2 f^2 + 37 f^4 + 38 f^152 + 79 f^156 = 0.40653232439424564 > 0.40`
      (Decimal/high-precision check in verifier; margin > 0.006).
- [x] Family lower bound is correctly labeled: "proved algebraically from
      the displayed `rho=4k` term values and nonnegativity of the remaining
      terms" [proved conditional on the term pattern]; the `rho=4k` term
      pattern itself is labeled `[numerical, checked for m=2..45]`, not
      proved for all `m`.
- [x] Finite checks are within stated scope:
      `[B]` exhaustive balanced words `L=4,8` (24+2520);
      `[C]` exhaustive `L=8` balanced primitive canonical pairs, 312 classes,
      30 `(2,2)` pairs, all `D=4`, `n2==2`, `beta<0.40`, max
      `0.1692582995772014`;
      `[D]` exhaustive `L=12` balanced primitive canonical pairs via the
      justified `D=4`/shift construction, 30798 classes, 540 `(2,2)` pairs,
      all `D=4`, `n2==2`, `beta<0.40`, max `0.1691297484806965`;
      `[E]` family `m=2..45` checks + pinned `m=39` witness.
      The `L=12` construction is exhaustive for `(2,2)` by the same
      triangle+lemma argument (`D_a(h)<=4` and floor `>=4` => `D_a(h)=4`,
      and the two 2-mismatch sets partition the 4-mismatch set).
- [x] No source/proof/conjecture conflation: finite exhaustive ranges are
      called evidence within range; `m=39` is an explicit existence result;
      all-`m` term pattern is not claimed proved.

## Repairs

- **R-001 (proof-sketch pointer, small).** Section 1, `D=3` case: the text
  says "apply the same argument to the letter outside `{X,Y,Z}`. The
  contradiction is unchanged." The contradiction is actually obtained by
  applying the same run-letter count argument to a letter *inside* the
  nonconstant cycle (one of `X,Y,Z`): its run length `r_i` satisfies
  `r_i + m*c = d*m/4`, hence `r_i` is a multiple of `m`, contradicting
  `0 < r_i < m`. The outside-letter count gives integrality of `d/4` but is
  not itself the contradiction. The mathematical claim is correct and the
  intended argument is immediate; this is a wording repair, not a gap in the
  result. Suggested fix: "For `D=3`, apply the same count argument to any
  run letter of the nonconstant cycle: `r_i + m*c = d*m/4`, so `r_i` is a
  multiple of `m`, contradicting `0 < r_i < m`."

## Verdict

**PASS with repairs (R-001).**

The proved claims (`D_w(h) notin {1,2,3}` balanced floor; `D_g(delta)=4` for
balanced equal-composition primitive `(2,2)` pairs) are mathematically
correct; R-001 is a small proof-sketch pointer error in the `D=3` sentence.
The explicit `m=39` non-`SEP*` witness is correctly computed and pinned; the
family term pattern is honestly labeled numerical/checked for `m=2..45`.
Scope lock is respected (`epsilon=1/20` only), O1/`L_cp` caveat is explicit,
and no milestone-2 closure or general lower-bound claim is made. The
verifier and mutation harness pass as claimed.

## Ledger

- Question: Independent audit of `56d17328` (`bl-balanced-d2next-506` note
  + verifier): is the `(2,2)` `D=4` proof, the explicit non-`SEP*`
  witness/family, finite-check claims, labels, and scope caveats correct?
- Result: PASS with repairs. Core proved/numerical claims check out; R-001
  fixes a D=3 proof-sketch pointer (inside run letter, not outside letter).
- Epistemic class: audit judgement [judgement] supported by re-running the
  verifier (`OK (38525 checks)`), mutation (`MUTATION FAIL (571 failures)`),
  `check-research-docs.py` pass, and manual proof/arithmetic inspection.
- Assumptions: audit read against scope lock in
  `docs/research/joint-input-linear-goal-506.md` (issue #506, milestone 2,
  `epsilon=1/20` only); no re-derivation beyond the note's stated scope.
- Evidence: commands above; manual checks of D=2/D=3 cycle-count argument,
  triangle/isometry step, witness composition/profile/beta arithmetic,
  `L=8/12` exhaustive-count meaning, and O1/`L_cp`/non-closure language.
- Failed approaches: none needed; no code/math repair applied to source note,
  only recorded as R-001.
- Recommended next packet: apply R-001 wording fix in the source note (or
  confirm in integration) and then continue with the note's own next-packet
  recommendation: prove the `rho=4k` term pattern for all `m>=2` as a
  separate packet, while keeping O1/`L_cp` and residual-menu obligations
  explicit.
- Branch: `research/506-s51-bl-balanced-d2next-audit-20261229`
- Commit: (this audit commit)
