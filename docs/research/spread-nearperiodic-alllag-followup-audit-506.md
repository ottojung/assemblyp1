# Audit: h=L spread near-periodic all-lag follow-up boundary note (#506 M2)

Status: independent audit note; not Lean-checked. 2026-12-31.
Audited packet: `research/506-s51-spread-nearperiodic-alllag-followup-20261231`
(commit `7cf630c27e09a39fb6d2c766d52ef482bb4ad138`, "research: spread
near-periodic alllag followup (#506 M2)"), audited in read-only form from its
commit object. Audit branch/worktree base: `origin/optimal-noisy` at
`6950bc2d8330e6d2e8afdcc24540fa6d97369f6a` (detached worktree
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/spread_nearperiodic_alllag_audit_506`).

Scope: audit only. No merge. No M2 closure claim.

## Files audited

- `docs/research/spread-nearperiodic-alllag-followup-506.md`
- `docs/research/verify_506_spread_nearperiodic_alllag_followup.py`

## Scope-lock check

The packet states the #506 M2 scope lock explicitly: `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre truths
of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output; no
other noise rates; no closure claim. This matches
`docs/research/joint-input-linear-goal-506.md`.

## Checks run

- Packet verifier (extracted from audited commit, run with `python3 -I`):
  `python3 -I /tmp/opencode/spread-verify.py` -> `verify_506_spread_nearperiodic_alllag_followup: OK`.
- Mutation check: `python3 -I /tmp/opencode/spread-verify.py --mutate` ->
  assertion failure, exit 1 (mutation caught).
- Independent audit verifier:
  `python3 -I docs/research/verify_506_spread_nearperiodic_alllag_followup_audit.py`
  -> PASS; `--mutate` -> exit 1 (caught).
- `python3 scripts/check-research-docs.py` -> `ok: 320 research docs checked`.
- Referenced accepted notes inspected on `origin/optimal-noisy`:
  `spread-nearperiodic-correlation-506.md`,
  `bl-balanced-spread-nearperiodic-alllag-506.md`,
  `spread-near-constant-proposer-506.md`,
  `spread-alllag-hL-506.md`, `spread-nearperiodic-hL-506.md`.

## Claim-by-claim audit

1. **Constants / setup (A).** `p_bg=1/20`, `p_def=59/60`, chi scaling,
   `E[chi|bg]=0`, `E[chi|def]=1`, `s0=171/3136`, `s1=3195/3136`,
   `2/s0^2=19668992/29241` (≈672.65). Recomputed exactly; matches packet and
   imported sources. PASS.

2. **Imported identity `E[X_d(Y)|R]=c_P(d)`.** Packet states it as proved/imported.
   The packet verifier exhaustively checks L=11 (null and all unique-lag
   two-defect words). The independent audit verifier rechecks the same identity.
   The source correlation note gives the short proof. PASS (as imported claim
   with local finite confirmation).

3. **W1 fixed-subset miss.** The unique-lag profile `c_{P_{L,d0}}(d)=1` iff
   `d in {d0,L-d0}` else 0 is exact for odd `L>=5` (checked exhaustively for
   `L=5,7,11,17,31,101` and algebraically immediate). The L=11 exhaustive
   2-lag-subset miss count (every 2-lag set misses exactly 3 of 5 candidates;
   no 2-lag set covers all 5) is exact. The consequence is scoped to fixed
   direct lag-subset evaluators and is stated at the mean/profile level; it does
   not claim a universal word-RAM lower bound. PASS.

4. **W2 locate-vs-certify gap.** Finite witness is arithmetically correct:
   `S_{11,3}` gives probe values 0,0,1 on d=1,2,3; unchecked d=4,5 are 0 here
   but uninspected; `S_{11,5}` gives 0,0,0 on the same prefix. The note
   correctly labels this a boundary witness and distinguishes locate from
   certificate. PASS.

5. **W3 noise-pair density / sparse-enumeration obstruction.** The lower bound
   `E[Z(Z-1)] >= L(L-1)/400` for all `f>=0`, equality at `f=0`, is correct
   (verified exactly for `L<=59`, all `f`, and by the formula). The asymptotic
   `Theta(L^2)` conclusion is correct. However, the note states the equality as
   `E[Z(Z-1)] = L(L-1)/400 >= L^2/400-L/400; expected marked-pair enumeration is
   Theta(L^2) per read for all f>=0` (and in W3: "Expected ordered marked pairs
   are E[Z(Z-1)] = L(L-1)/400"). Read literally, this asserts equality for all
   `f>=0`, which is false for `f>0` (e.g. `L=11,f=2` gives `E[Z(Z-1)]=6991/1800 = 3.884... > 11/40 = 0.275`). The source correlation note states the correct form: ">= L^2/400 -
   L/400, with equality at f=0". The packet's verifier checks the correct
   statement. **Exactness issue (minor but real).**

6. **W4 direct all-lag evaluation count.** ` (L-1)*L` position-lag evaluations
   is exact counting for the direct formula. PASS.

7. **Imported route obstruction / FFT boundary.** The note's summary of the
   bl-balanced obstruction is consistent with the source: schedule-optimal
   direct per-lag chi-quadratic all-lag certification needs `Omega(L)`
   lag-evaluations/read, hence `Omega(L^2)` work/read, under `n <= C L(u+ln L)`;
   it is a route/class obstruction, not a word-RAM lower bound. The FFT route is
   described as `O(L log L)` per read and as an imported standard algorithmic
   assumption / not an `O(L)` construction, matching the spread-near-constant
   source. PASS.

8. **No-closure / non-overclaim check.** The note explicitly says "not audited;
   not Lean-checked", "No closure claim", "not a universal lower bound",
   "route/class obstruction, not a word-RAM lower bound", and lists the real open
   gaps. It does not claim M2 completion, a general lower bound, or an `O(nL)`
   proposer. PASS.

## Verdict

**FAIL (minor exactness wording).**

The packet is scope-locked, non-closing, and its finite witnesses/verifier are
mathematically correct. However, it overstates the noise-pair identity as an
equality `E[Z(Z-1)] = L(L-1)/400` in prose where the general-f statement should
be a lower bound with equality only at `f=0` (as in the imported correlation
note). The verifier already checks the correct statement.

Required fix for PASS: change the two prose occurrences to the lower-bound form
(e.g. "for `f=0`, `E[Z(Z-1)] = L(L-1)/400`; for all `f>=0`,
`E[Z(Z-1)] >= L(L-1)/400 = L^2/400-L/400`"), keeping the Theta(L^2) conclusion.

## Evidence

- `python3 -I /tmp/opencode/spread-verify.py` (packet verifier): OK
- `python3 -I /tmp/opencode/spread-verify.py --mutate`: exit 1
- `python3 -I docs/research/verify_506_spread_nearperiodic_alllag_followup_audit.py`: PASS
- `python3 -I docs/research/verify_506_spread_nearperiodic_alllag_followup_audit.py --mutate`: exit 1
- `python3 scripts/check-research-docs.py`: ok

## Ledger

- Question: Is the spread-nearperiodic all-lag follow-up packet (#506 M2)
  exact, scope-locked, and non-overclaiming?
- Result: FAIL (minor exactness wording). All checked computations/witnesses are
  correct; the note misstates `E[Z(Z-1)]` as equality for all `f>=0` instead of
  equality at `f=0` / lower bound for all `f>=0`.
- Epistemic class: audit (finite exact checks + source comparison).
- Assumptions: #506 M2 scope lock; audited commit content as listed above.
- Evidence: commands above; independent audit verifier in this commit.
- Failed approaches: none (audit only).
- Recommended next packet: fix the two E[Z(Z-1)] prose lines in the source note
  to match the correlation note / verifier, then re-audit.
- Branch: `audit/506-s51-spread-nearperiodic-alllag-followup-20261231`
- Commit: see git log on this branch.
