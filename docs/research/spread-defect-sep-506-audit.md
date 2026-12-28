# Audit: spread-defect-sep-506 obstruction note (#506 milestone 2)

**Status:** audit note; not Lean-checked. 2026-12-28, written against
`origin/optimal-noisy` at `690b7eaa3967a06ddd9dc281eb2cefc5363ea3e3`.
Target audited: `origin/research/506-s51-m2spreaddefectsep-20261228` at
`bfc92be1f78485fa0e383b755e08ad08924c5309` (tree `5612b1a7...`; parent
`6c881acc...` on top of `48b91e38...`, so the two target commits are not
ancestors of current optimal-noisy but merge cleanly by `git merge-tree`:
`169a3f83...`, no conflict). Audit branch:
`research/506-s51-m2spreaddefectsepaudit-20261228` (this branch), based on
`origin/optimal-noisy` at `690b7eaa`.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20`, primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`, `n` iid
uniform-start oriented reads of common length `L`, estimator gets neither `h`
nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`,
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`). No other noise
rate, no milestone closure, no general lower bound, no Lean claim.

Target files:
- [spread-defect-sep-506.md](spread-defect-sep-506.md)
- [verify_506_spread_defect_sep.py](verify_506_spread_defect_sep.py)

## 1. Mathematical claims

Verdict: **PASS with repairs** (R-SDSA-1, R-SDSA-2).

### Checked (independent recomputation)

Independent exact recomputation (`python3`, Fraction, local script, 2026-12-28):

- `p_bg = P(Y!=a | S==a) = 3*(1/60) = 1/20` (correct).
- True defect mark probability is `P(Y!=a | S=b!=a) = 1 - 1/60 = 59/60`, not
  `19/20` (19/20 is `P(Y==b|S==b)`, the stay probability). Target note/verifier
  used `19/20` as `p_def` in prose and in binary-mark blocks; chi-moment block
  in verifier was internally correct (used 59/60). Repaired (R-SDSA-1).
- Chi moments: background `E[chi]=0`, `E[chi^2]=s0=171/3136`; defect
  `E[chi]=1`, `E[chi^2]=s1=3195/3136`. Confirmed.
- Unbiasedness `E[X_d]=c_P(d)` for `d!=0`: exhaustive all 32 defect sets at
  `L=5`, all `d!=0`, exact equality (independent check). Also matches Lemma
  U(N1) in [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md).
- Null variance: `Var(X_d)=L*s0^2` when `2d!=0 mod L`, else `2L*s0^2`.
  Confirmed by verifier [B] and by SLV formula in
  [spread-nearl-506.md](spread-nearl-506.md).
- Noise density / marked pairs: for `f=0`, `E[Z]=L/20`,
  `Var(Z)=L*p_bg*(1-p_bg)=19L/400`, so
  `E[Z(Z-1)]=Var+E[Z]^2-E[Z]=L^2/400-L/400`. Confirmed. For `f>=0` with true
  `p_def=59/60`, exact lower bound `E[Z(Z-1)]>=L^2/400-L/400` checked for all
  `L` in `2..200`, `f` in `0..L/8` (independent) and equality at `f=0` for
  `L=400,1000,262147`. Target verifier's [E] used wrong constant-variance
  assumption (`p_def*(1-p_def)=19/400` false for 59/60); repaired (R-SDSA-1).
- Total chi-quadratic SNR identity: `2/(L*s0^2)=19668992/29241/L = 672.651.../L`.
  Confirmed (matches Proposition QS / spread notes).
- Coverage arithmetic (Proposition CO form): with `r=u+ln L`, `u=3`,
  `r/(2*L*s0^2) < 2*ln L` for `L=400,401,262147` (values 3.780 < 11.983,
  3.772 < 11.988, 0.00993 < 24.953). Confirmed.

### Issues found

- **R-SDSA-1 (math/model constant, repaired):** `p_def` was stated as `19/20`
  (stay prob) but used as mark probability on a defect letter; correct value is
  `59/60`. This also made E[Z] formula `L/20+9f/10` wrong (should be
  `L/20+14f/15` for true mark model) and made verifier [C]/[E] use the wrong
  binary mark constant/variance. Chi-moment block was already correct.
  Repaired in note and verifier; the lower bound remains valid (stronger for
  `f>0`).
- **R-SDSA-2 (SNR/coverage argument overclaim, repaired):** target note claimed
  "over `m = Theta(L(u+ln L))` reads the combined SNR is `m/(2L s0^2)=Theta((u+ln L)/L)`,
  which is o(1)". This is algebraically wrong by factor `L` (it conflates total
  reads `m` with per-lag observed reads `r`). Correct: an all-lag correlation
  gives `r=m` and combined SNR `Theta(u+ln L)` (sufficient), but costs
  `O(L log L)/O(L^2)` per read; under `O(L)` work per read Proposition CO gives
  `r=O(u+ln L)` and SNR `O((u+ln L)/L)`. The note also overclaimed "No such
  unbiased estimator exists" (X_d is unbiased; the obstruction is
  work/coverage). Repaired to state obstruction precisely.
- **Caveat (not repaired here, imported):** the cited
  [spreadnearperiodic4-sparsepair-506.md](spreadnearperiodic4-sparsepair-506.md)
  carries the same `p_def=19/20` mark-probability / constant-variance formula
  issue (and "density about 1/5" prose inconsistent with L/20). Its qualitative
  Theta(L^2) conclusion remains sound for the same reason (f=0 bound unchanged;
  f>0 bound stronger). This is outside the target packet; flagged for follow-up.

### Scope/claim discipline

- epsilon=1/20 stated repeatedly: PASS.
- No milestone closure: PASS (says "obstruction", "not a lower bound", "does not
  rule out a non-quadratic O(L) algorithm").
- No general lower bound: PASS after R-SDSA-2.
- No Lean claim: PASS.
- Quantifiers: obstruction is stated for the chi-quadratic/marked-pair route and
  O(L)-work coverage; not claimed for every possible estimator. PASS after
  R-SDSA-2.

## 2. Verifier

Verdict: **PASS with repairs**.

- `python3 -I docs/research/verify_506_spread_defect_sep.py`: PASS (`OK: all
  spread-defect-sep checks passed`, exit 0) on repaired verifier.
- `--mutate`: PASS (exit 1, reports all six block failures
  `[A]..[F]` after one global mutation flag forces every block false).
- Pinned counts/coverage: L in {5,6,7} plus exhaustive L=5 for [A]; L in
  {5,6,7,8,11} for [B]; L in {5,6,7} for [C]; L in {400,401,262147} and
  shortfall L=400 for [D]; L in 2..200, f in 0..L/8 plus f=0 at 400/1000/262147
  for [E]; moments/positivity for [F]. Deterministic, exact Fraction arithmetic.
- R-SDSA-1 fixed the model constant inconsistency. No `--mutate`-per-block
  infrastructure was added (existing design), but mutation still fails loudly.

## 3. Independent recomputation

Verdict: **PASS**.

Independent recomputation (separate ad-hoc script, Fraction/math, 2026-12-28)
confirmed: p_bg=1/20, p_def(true mark)=59/60, chi moments (0,171/3136) and
(1,3195/3136), exhaustive A/L=5 unbiasedness, E lower bound over L=2..200
f<=L/8, f=0 equalities, D arithmetic for L=400/401/262147, total SNR 672.651.
Results match repaired note/verifier.

## 4. Docs / scope / merge cleanliness

Verdict: **PASS**.

- `python3 scripts/check-research-docs.py`: PASS (`research documentation
  integrity checks passed`).
- Relative links in note resolve (scope lock, sparsepair note, verifier).
- No unrelated files in target diff (only the two target files). Audit adds
  only this audit note and the repaired target note/verifier.
- Scope lock explicit, `epsilon=1/20` explicit, no milestone closure, no new
  axiom/sorry/admit, no label upgrade.
- Merge cleanliness: `git merge-base --is-ancestor 690b7eaa bfc92be1` is false
  (target is not ancestor/descendant of current optimal-noisy in that direction),
  but `git merge-tree --write-tree 690b7eaa bfc92be1` produces clean tree
  `169a3f83...` (no conflict). No unrelated file conflicts.
- Commit signatures/trailers: both target commits have Otto Jung author/committer,
  valid PGP signature (`git log --format=raw`), `Co-authored-by` trailer, and
  `verify-otto-commit` / `verify_signed_commits.py` PASS.

## Repairs applied

- **R-SDSA-1 (2026-12-28):** corrected `p_def` from `19/20` to `59/60` (true
  mark probability on a non-background letter) in
  [spread-defect-sep-506.md](spread-defect-sep-506.md) and
  [verify_506_spread_defect_sep.py](verify_506_spread_defect_sep.py); fixed
  E[Z(Z-1)] formula to use true per-position variances; updated D comment.
  Verifier passes.
- **R-SDSA-2 (2026-12-28):** corrected SNR/coverage algebra and removed
  "No such unbiased estimator exists" overclaim in
  [spread-defect-sep-506.md](spread-defect-sep-506.md); distinguished
  all-lag-feasible/statistically-sufficient case from O(L)-work coverage
  obstruction.

## Evidence

- Target: `bfc92be1f78485fa0e383b755e08ad08924c5309` (`origin/research/506-s51-m2spreaddefectsep-20261228`).
- Base: `690b7eaa3967a06ddd9dc281eb2cefc5363ea3e3` (`origin/optimal-noisy`).
- `python3 -I docs/research/verify_506_spread_defect_sep.py` => PASS.
- `python3 -I docs/research/verify_506_spread_defect_sep.py --mutate` => exit 1 (expected).
- `python3 scripts/check-research-docs.py` => PASS.
- `git merge-tree --write-tree 690b7eaa bfc92be1` => `169a3f83...` (clean).
- `verify-otto-commit` PASS for both target commits; `verify_signed_commits.py --base 48b91e38 --head bfc92be1` PASS.

Overall for merge into optimal-noisy: **PASS with repairs (R-SDSA-1, R-SDSA-2 applied on this audit branch; imported sparsepair p_def/density caveat recorded)**
