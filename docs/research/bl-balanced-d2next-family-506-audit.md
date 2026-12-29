# Audit: `bl-balanced-d2next-family-506.md` / `verify_506_bl_balanced_d2next_family.py`

Audit target: `research/506-s51-bl-balanced-d2next-family-20261229` at commit
`da5a28063d6c967a1322cff77733df43d6985636` (note
`docs/research/bl-balanced-d2next-family-506.md`, verifier
`docs/research/verify_506_bl_balanced_d2next_family.py`).
Audit branch: `research/506-s51-bl-balanced-d2next-family-audit-20261229`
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

- [x] Target commit verified: `da5a28063d6c967a1322cff77733df43d6985636`
      (`Add B=L balanced (2,2) rho=4k term-pattern proof for 506`).
- [x] Verifier run: `python3 -I docs/research/verify_506_bl_balanced_d2next_family.py`
      exits 0 with `OK (83007 checks)` (matches note).
- [x] Mutation run: `python3 -I docs/research/verify_506_bl_balanced_d2next_family.py --mutate`
      exits 1 with `MUTATION FAIL (199 failures)` (matches note; mutation
      flips the expected `k=0` term to 4 and is detected for every
      `m=2..200`).
- [x] `python3 scripts/check-research-docs.py` passes.
- [x] Scope lock respected: `epsilon=1/20` stated throughout (title, ledger,
      assumptions); no other noise rates; no fixed-L/known-length/
      heterogeneous-length extension; no runtime/algorithm claim; no general
      lower bound; no milestone-2 closure claim.
- [x] Labels/epistemic status present and used: status line says "small exact
      research note (proved term pattern and proved beta-lower-bound
      threshold for the explicit family; primitivity/non-rotation remain
      numerically checked; not Lean-checked; no milestone 2 closure claim)";
      body uses `[proved]` and `[numerical]`; ledger separates proved and
      numerical classes.
- [x] O1 / `L_cp` caveat explicit: section 0 imports O1 and states it
      requires `L > L_cp(C,k)` among other things; section 4 says "No O1
      resolution: O1 requires a pair with `L > L_cp(C,k)` and the remaining
      `U_BL(n,delta)` / menu / tau_* guards; the family here is
      moderate-length explicit evidence, not an O1 witness."
- [x] No residual-membership/closure claim: section 4 says "No claim that
      any `S_m,g_m` is a resolved `B=L` contest-residual member. Non-`SEP*`
      alone is not residual membership."; recommended next packet says
      "rather than treating the proved non-`SEP*` lower bound as residual
      membership or milestone-2 progress."
- [x] `rho=4k` term-pattern proof checked for all `m>=2` (manual):
      construction is explicit for `m>=2`, `L=4m`;
      `P_m=("TGCA")^m`, `S_m="CGTA"+("TGCA")^(m-1)`,
      `g_m=swap(S_m,0,4)="TGTA"+"CGCA"+("TGCA")^(m-2)` are correct.
      Deviation sets from `P_m` are exactly `{0,2}` for `S_m` and `{2,4}`
      for `g_m` (checked by position values:
      `P_m[0]=T,S_m[0]=C,g_m[0]=T`; `P_m[2]=C,S_m[2]=T,g_m[2]=T`;
      `P_m[4]=T,S_m[4]=T,g_m[4]=C`; all other positions follow the same
      periodic `TGCA` block). Since `P_m` is 4-periodic, `rot_{4k}(P_m)=P_m`
      and the mismatch count is the symmetric difference of the shifted
      deviation set `A_k={ (p-4k) mod L : p in {2,4} }` and `B={0,2}`, with
      an intersection contributing a mismatch only when the two deviated
      letters at that position differ. Block form
      `A_k={4*((-k) mod m)+2, 4*((1-k) mod m)}` is correct (mod-`4m`
      arithmetic). Case `k=0`: `A_0={2,4}`, intersection `{2}`, deviated
      letters both `T` => `e_0=2`. Case `k=1`: `A_1={0,4*(m-1)+2}`,
      intersection `{0}`, deviated letters both `C` => `e_4=2`. Case
      `k>=2` (`m>=3`): the residue-0 element is 0 only for `k==1 mod m`, the
      residue-2 element is 2 only for `k==0 mod m`, impossible for
      `k in {2,...,m-1}`; hence intersection empty and `e_{4k}=4`. This
      covers every `k=0,...,m-1` for every `m>=2` (for `m=2` only `k=0,1`).
      The proof is sound.
- [x] Beta lower-bound / threshold claim checked:
      `beta(g_m,S_m)=sum_rho f^{e_rho} >= f^{e_0}+f^{e_4}+sum_{k=2}^{m-1} f^{e_{4k}}
      = 2*f^2+(m-2)*f^4` by Proposition 2 and nonnegativity of remaining
      terms (`f>0`). Monotonicity follows from `f^4>0`. Decimal threshold
      check (80-digit): `2*f^2+36*f^4 = 0.39993533477821728... < 0.40` and
      `2*f^2+37*f^4 = 0.40653232439424545... > 0.40`; therefore every integer
      `m>=39` has lower bound >= the `m=39` lower bound > 0.40. This is a
      correct algebraic consequence of the proved term pattern plus a
      concrete decimal inequality certified by the verifier.
- [x] Primitivity/non-rotation status is numerical, not proved: section 1,
      section 4, and the ledger explicitly state "not proved here" and mark
      the checks as `[numerical]`. The verifier checks primitivity and
      non-rotation for `m=2..45` (and pins `m=38,39`); it does not check
      primitivity/non-rotation for `m=46..200`. (See R-001.)
- [x] Pinned witness arithmetic sanity: `m=39`, `L=156`; profile counts
      `{2:2,4:37,152:38,156:79}` sum to 156 and weighted sum
      `4+148+5776+12324=18252 = 3*156^2/4`; actual beta
      `0.40653232439424545... > 0.40`; `m=38` beta `0.39993533477821728... <
      0.40`. The remaining 3m profile terms are negligible at this precision
      (`f^148`/`f^152`/`f^156` scale), so the displayed beta equals the
      lower bound to the shown decimals; this is consistent.
- [x] Verifier coverage is adequate for the stated claims: [A] f constant /
      `ln(1/f)>=1.255` / exact `f^2` algebraic identity; [B] balance,
      explicit formulas, and exact deviation sets for `m=2..200`; [C]
      direct numerical term-pattern sanity for `m=2..200`; [D]
      modular-arithmetic proof-case sanity (`A_k` block form, intersection,
      intersection-letter equality) for `m=2..200`; [E] threshold
      monotonicity and `m=38/39` inequalities; [F] pinned `m=38/39`
      profiles/betas and `m=2..45` primitivity/non-rotation/beta sanity.
- [x] No source/proof/conjecture conflation: full profile is not claimed
      proved; primitivity/non-rotation not claimed proved; O1/residual
      membership not claimed; finite verifier ranges are labeled sanity.

## Repairs

- **R-001 (applied, small factual range correction).** The note overstated
  primitivity/non-rotation numerical coverage as `m=2..200` in section 1,
  section 4, and the ledger, but the verifier checks primitivity and
  non-rotation only for `m=2..45` (plus pinned `m=38,39` inside that range).
  The `m=2..200` range applies to balance/deviation/term-pattern/modular
  sanity checks, not primitivity/non-rotation. Repaired the three note
  locations to state `m=2..45` for primitivity/non-rotation and to mention
  that term-pattern sanity runs to `m=200`. No mathematical claim was
  weakened or strengthened; this restores consistency with the verifier.

## Verdict

**PASS with repairs (R-001 applied).**

The proved claims are mathematically correct: the `rho=4k` term pattern is a
valid proof for all `m>=2`, and the beta lower-bound/threshold consequence
`2*f^2+(m-2)*f^4 > 0.40` for every integer `m>=39` follows. Primitivity and
non-rotation remain explicitly numerical/not proved. O1/`L_cp` caveat and
the no-residual-membership / no-milestone-2-closure boundaries are explicit.
The only issue found was a range overstatement for primitivity/non-rotation
coverage (R-001), which was corrected in the note.

## Ledger

- Question: Independent audit of `da5a2806` (`bl-balanced-d2next-family-506`
  note + verifier): is the all-`m>=2` `rho=4k` term-pattern proof sound, is
  the beta lower-bound/threshold claim correct, are primitivity/non-rotation
  kept numerical, and are O1/`L_cp` / no-residual-membership / no-closure /
  `epsilon=1/20` scope boundaries respected?
- Result: PASS with repairs (R-001 applied). The term-pattern proof and
  beta-threshold algebra are correct; primitivity/non-rotation remain
  numerical; scope caveats are explicit. R-001 corrected an overstated
  primitivity/non-rotation check range (`m=2..200` -> `m=2..45`, matching
  the verifier).
- Epistemic class: audit judgement [judgement] supported by re-running the
  verifier (`OK (83007 checks)`), mutation (`MUTATION FAIL (199 failures)`),
  `check-research-docs.py` pass, manual proof inspection of the
  `rho=4k` case split, and independent 80-digit Decimal recomputation of the
  `m=38/39` lower-bound/actual-beta values.
- Assumptions: audit read against scope lock in
  `docs/research/joint-input-linear-goal-506.md` (issue #506, milestone 2,
  `epsilon=1/20` only); no new mathematical claim beyond the note's stated
  scope.
- Evidence: commands above; manual checks of deviation sets, 4-periodic
  rotation identity, `A_k` block-form modular arithmetic, `k=0/1/>=2`
  intersection/equality cases, lower-bound monotonicity and threshold, and
  `m=38/39` profile/beta arithmetic.
- Failed approaches: none needed; no code bug found. R-001 was a small note
  consistency repair (not a proof error).
- Recommended next packet: (judgement) keep this as proved algebraic
  moderate-length family evidence; if the family is used further, test the
  remaining `B=L` residual obligations (tau_*-separation / `U_BL` guards /
  near-period-resolution menus) under the explicit O1/`L_cp` caveat, and do
  not treat non-`SEP*` or the proved lower bound as residual membership or
  milestone-2 progress.
- Branch: `research/506-s51-bl-balanced-d2next-family-audit-20261229`
- Commit: (this audit commit)
