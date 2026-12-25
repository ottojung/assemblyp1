# Independent audit: nearper-contest-residual-506.md (near-periodic contest residual beyond fixed sizes, #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-25
**Audit target:** `docs/research/nearper-contest-residual-506.md` and
`docs/research/verify_506_nearper_contest_residual.py` at
`origin/research/506-s51-nearpercontest-20261225` commit
`289788b4655e760da8dc6a0d580162b115420258`.
**Auditor branch:** `research/506-s51-nearpercontestaudit-20261225` (based on the
target, with `origin/optimal-noisy` merged as base).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
exactly `epsilon = 1/20`; truths in `C_506(L)` of unknown length `h >= L >= 2`;
branching permitted; `n` iid uniform-start oriented reads of common length `L`;
estimator receives neither `h` nor `B`; target `N_A <= C N*(B, L, delta)`
uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`.

## Method

Read the target note and verifier from scratch against the cited audited notes:
[nearpercontest-506.md](nearpercontest-506.md) (Lemma L, Proposition LT,
Corollary LT-TC, Lemma CP, Proposition CP, Proposition BL; repairs
R-NPC-1..R-NPC-4), [near-twin-narrow-506.md](near-twin-narrow-506.md) (Lemma S),
[tournament-bl-logsep-506.md](tournament-bl-logsep-506.md) (Lemma S, Theorem
SEP*-TOUR), [tournament-bl-sep-506.md](tournament-bl-sep-506.md),
[tournament-bgl-506.md](tournament-bgl-506.md) (Lemma R, TOUR2_B),
[x10-fastlr-506.md](x10-fastlr-506.md) (profile stage, FFT),
and the scope lock. Re-derived the truncation bound, the coset-profile
identity/cost, the cheap-phase threshold and crossover, the SEP* classification
wording, and the `157874` sufficient constant. Ran the target verifier in
default and `--mutate` modes, `scripts/check-research-docs.py`, and checked
merge-tree cleanliness into `origin/optimal-noisy`.

## Item-by-item verdicts

### 1. Statement / proof / obstruction correct and scoped — PASS with repairs

The note is an honest obstruction statement: it does not claim `U_NP` is empty,
does not claim milestone 2, and does not claim an `O(nL)` worst-case contest
for all near-periodic / large-`gcd` cases. The composition structure (a)-(e)
is a correct contrapositive of the imported audited statements.

- §2.1 (Lemma L, Proposition LT, Corollary LT-TC): correct. Truncation level
  `K = ceil(log_57(16 m L^2))`, error `<= 1/(8 m L)` per read, integer
  `N_K <= 912 m L^3` in `O(1)` words, and the two-sided TC form
  `Pr_g[phi=0]+Pr_{g'}[phi=1] <= 2e sum_y min(P_g^m,P_{g'}^m)` with
  `C'=2e` on the `m=n_2` reads. The coefficient-scaled fixed-point accounting
  of Proposition LT (repair R-NPC-2 of the source note) is used correctly.
- §2.2 (Lemma CP, Proposition CP): correct. The coset-difference identity and
  the `O(L (g0 + D))` per-read cost, with `O(L)` workspace, are right; the
  non-`SEP*` specialization `D = O(ln L)` is justified by Lemma S of
  tournament-bl-logsep.
- §2.3 (Proposition BL): correct. The `m' = floor(n_2/L)` budget
  `>= 1.5*10^6 (t+ln L) - 1`, the `4.14 t` threshold, and the exact
  `t = 3` crossover `L <= 709` are right (checked by the verifier).
- §2.4 (FFT profile): correct as an `O(n L log L)` route; no `O(nL)` claim
  is made for it.
- §3(a)-(b): (a) is §2.3; (b) is Theorem SEP*-TOUR. The analytic outer bound
  used for non-`SEP*` is `beta > 0.40` (Lemma S), which is correct as a
  necessary condition. The parenthetical in (b) originally said
  `beta <= 0.40`; `SEP*` is actually decided by `beta^ <= 0.405` (hence
  `beta <= 0.41`). Repaired (R-NPC-5).
- §3(c): the conjunction is the correct contrapositive, including the
  `D_B` threshold and the coset-cost condition.
- §3(d): the cost separation is correct: the rounded test and log extraction
  are cheap after the profile; the obstruction is profile evaluation. The
  three known methods and the bit-sliced sketch disclaimer are accurate.
- §3(e): the minimal subcase is a legitimate narrowing, but it should make
  explicit that it is the constant-defect (`D = O(1)`) slice; repaired
  (R-NPC-7). The large-gcd obstruction itself is correctly identified.
- §4 quantified boundary: all listed constants match the imported notes and
  the verifier grid, except the sufficient constant `157874` (see R-NPC-6).

### 2. Verifier rerun — PASS

- `python3 -I docs/research/verify_506_nearper_contest_residual.py`:
  `OK: 552 checks`, exit 0.
- `python3 -I docs/research/verify_506_nearper_contest_residual.py --mutate`:
  `MUTATION FAIL`, exit 1.
- `python3 scripts/check-research-docs.py`: `research documentation integrity
  checks passed`.

The verifier covers the truncation arithmetic, the exact `t = 3` crossover
`L = 709` vs `710`, `tau_*(L)` and `d_log(L)` formulas, the coset-walk
profile identity on random and near-periodic words, and the Lemma S lower bound
on small exact read laws. It does not test the FFT profile implementation
(correctly left to x10-fastlr's scope) and does not test the `157874`
constant.

### 3. Arithmetic checked — PASS with one repair

- `K = ceil(log_57(16 m L^2))`, `57^K >= 16 m L^2`, minimal, truncation
  inequality `16 m L^2 <= 57^(K+1)`, and `N_K <= 912 m L^3` all hold on the
  grid (verifier [A]).
- Crossover: `0.435555/709^2 = 8.66464e-7 >= 8.65760e-7` and
  `0.435555/710^2 = 8.64025e-7 < 8.65632e-7`, so `L <= 709` at `t = 3`
  is exact (verifier [B]).
- `tau_*(10^6) = 25`, `tau_*(64) = 10`, `d_log(10^6) < 12` (verifier [C]).
- Coset identity holds on 200 random small words and on near-periodic words
  for `L in {8,12,16,24,40,60}` (verifier [D]).
- Lemma S bound `D_B >= 0.435555/L^2` holds on the small exact laws
  (verifier [E]).
- **R-NPC-6:** the simplified sufficient condition
  `L^2 <= 157874 (1 + ln L / t)` uses a constant that is about 64 too
  large: the exact derived constant is `157809.98` (using
  `98/225 * 1.5*10^6 / 4.14`). Repaired to `157809`. The exact crossover
  `L <= 709` at `t = 3` is unaffected and is the value used elsewhere.

### 4. No closure / milestone-2 claim — PASS

The note's status line and §5 explicitly disclaim milestone 2 completion,
emptiness of `U_NP`, an `O(nL)` worst-case contest for all cases, and exact
sign comparison. The `O(nL)` residual (large-`gcd` / non-constant-defect
near-periodic pairs below the `D_B` threshold) is correctly left open.

## Repairs applied

- **R-NPC-5:** corrected the `SEP*` classification parenthetical in §3(b)
  from `beta <= 0.40` to the actual decision rule `beta^ <= 0.405`
  (`beta <= 0.41`), while retaining `beta > 0.40` as the analytic
  non-`SEP*` outer bound in §3(c).
- **R-NPC-6:** corrected the simplified sufficient constant in §2.3 from
  `157874` to `157809`.
- **R-NPC-7:** made the minimal subcase in §3(e) explicit about the
  constant-defect (`D = O(1)`) slice, so the large-gcd obstruction is not
  conflated with the `D = Theta(ln L)` case.

## Merge-tree check

`git merge-tree` between `origin/optimal-noisy` and this audit branch is clean
(no conflicts); the only changes are the target note repairs, this review, and
no verifier changes.

## Ledger

**Question:** Is `nearper-contest-residual-506.md` mathematically correct,
correctly scoped, and honest about the remaining `B = L` near-periodic contest
obstruction?

**Result:** PASS with repairs R-NPC-5..R-NPC-7 applied in place. The log-truncated
TC-compatible reduction, coset-profile identity/cost, cheap-phase threshold and
exact `t = 3` crossover `L <= 709`, and the cost-separation obstruction are
correct. The `O(nL)` worst-case `B = L` near-periodic / large-`gcd` contest
remains OPEN.

**Epistemic class:** audited elementary identities, cost bounds, and
budget/threshold calculations (imported from audited notes) plus exact finite
checks; open remainder. Not Lean-checked.

**Assumptions:** scope lock; exactly `epsilon = 1/20`; `B = L = h`; noisy
full-rotation reads; word-RAM with `Theta(log(nL + 2))`-bit words; `X5(4)`
(PROVED-AUDITED, E07); Lemma S of near-twin-narrow (PASS R-NT-1..9);
non-`SEP*` structure of tournament-bl-logsep (PASS R-LS-1..8); Lemma R /
Theorem T shape (PASS R-BG-1..10, R-TC-1..8, R-NT-4); nearpercontest repairs
R-NPC-1..R-NPC-4.

**Evidence:** repaired [nearper-contest-residual-506.md](nearper-contest-residual-506.md);
[verify_506_nearper_contest_residual.py](verify_506_nearper_contest_residual.py)
(`OK: 552 checks`); `--mutate` (`MUTATION FAIL`); `scripts/check-research-docs.py`
(pass); merge-tree clean into `origin/optimal-noisy`.

**Failed approaches / not claimed:** no `O(nL)` worst-case profile for all
near-square / large-`gcd` near-periodic candidates; no exact-sign `O(nL)`
comparison; no claim that non-`SEP*` pairs have large `D_B`; no claim that
the `m'`-read cheap phase covers all large `L`; the bit-sliced
`O(L log log L)` variant remains an unformalized sketch.

**Recommended next packet:** (a) formalize the log-truncated profile-to-contest
reduction as a small audited lemma (coefficient-scaled fixed-point evaluation,
independent of near-periodic structure); (b) attack the large-`gcd`
near-periodic profile (an `O(L)` word-RAM method for `D = O(ln L)`
shifted-indicator sums, or a lower-bound/obstruction); (c) upper/lower bound
`D_B` for explicit close near-periodic same-length pairs to test whether the
`m'`-read budget gap is real.

Overall for merge into `optimal-noisy`: **PASS with repairs R-NPC-5..R-NPC-7 (applied in place); O(nL) B=L near-periodic contest remains OPEN.**
