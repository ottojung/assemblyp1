# Independent audit (2): B=L log-close E2 uniform same-pair contest plus same-composition obstruction (#506, exactly `epsilon = 1/20`)

Status: **independent audit note (PASS). Not Lean-checked. No milestone 2 closure claim.** Session 51, 2027-01-01, branch `research/506-s51-bgl-logclose-contest2-audit2-20261231`, based on `origin/optimal-noisy` tip `12713e71c5fe07e62cb20b5fab48b5835ed18065`. Audited packet: `research/506-s51-bgl-logclose-contest2-20261231` tip `ad9b6a5c4aa15386cbb9d034ba76da3f4332df62` (one commit above the same base). This is a second independent audit of the same packet; it does not supersede or merge the first audit. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2, exactly `epsilon=1/20`).

## 1. Audited artifacts

- `docs/research/bgl-logclose-contest2-506.md`
- `docs/research/verify_506_bgl_logclose_contest2.py`

Audited against base references present on `origin/optimal-noisy`: [bl-contest-residual-506.md](bl-contest-residual-506.md), [bl-balanced-logclose-contest-residual-506.md](bl-balanced-logclose-contest-residual-506.md), [bl-e2-onemutation-contest-certificate-506.md](bl-e2-onemutation-contest-certificate-506.md), [blogclose-contest-residual-followup-506.md](blogclose-contest-residual-followup-506.md), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). The packet's reference to the followup note resolves on `origin/optimal-noisy` (verified below); its other cited notes are all present on the base.

## 2. Scope-lock / overclaim check

- Channel/setting: exactly `epsilon=1/20` symmetric substitution, oriented cyclic `L`-windows, uniform start, `B=L`, `L>=2`, primitive circular singleton own-length L-spectrum fibre truths of unknown length, branching allowed, estimator receives neither `G` nor `B`. Matches the #506 M2 scope lock.
- No other noise rates, no fixed-L-only claim, no heterogeneous lengths, no practical-engineering claim.
- The note states "not Lean-checked; no milestone 2 closure claim" and "Does not close `E_2(L)`, does not close `U_BL`, does not prove any general lower bound, and does not claim milestone 2 completion." No closure/overclaim found.
- The result is a pairwise certified contest for the named subclass `E_2^{sp}(L)` (uniform same-pair mismatches, `t=e_(1)>=2`) plus an explicit fail-closed obstruction `W_sc` for the composition-difference route on same-composition pairs. It is not a universal selector/runtime claim and does not cover all of `E_2(L) \ E_2^1(L)`.

## 3. Verifier execution

Commands run (independent audit):

- `python3 -I docs/research/verify_506_bgl_logclose_contest2.py` -> `OK` (exit 0).
- `python3 -I docs/research/verify_506_bgl_logclose_contest2.py --mutate` -> `MUTATION FAIL` (exit 1), as expected (mutated profile last element).

The original verifier is stdlib-only (`math`, `random`, `sys`, `collections`). It checks constants/formulas [A], `W_sp` [B], `W_sc` [C], Hoeffding exponent [D], and Monte Carlo sanity on `W_sp` [E] (sanity only, labeled).

Independent audit verifier: `python3 -I docs/research/verify_506_bgl_logclose_contest2_audit2.py` -> `OK` (exit 0); `--mutate` -> `MUTATION FAIL` (exit 1).

## 4. Mathematical checks (independent)

- **Model/alphabet.** Symmetric substitution `epsilon=1/20`: keep with probability `19/20`, each wrong letter with probability `1/60`. Correct: `19/20 + 3/60 = 1`.
- **Single-position contribution.** For source letter `a`, `E[1[Y==x]-1[Y==y] | a]` is `19/20-1/60 = 14/15` if `a==x`, `1/60-19/20 = -14/15` if `a==y`, else `0`. Correct.
- **Proposition (a) mean identity (uniform same-pair).** With `t` mismatch positions all `S_i=x, g_i=y` and agreement elsewhere, under `S` the mismatch positions contribute `+14/15` each and agreement positions contribute according to their common letter; under `g` the mismatch positions contribute `-14/15` each. Gap per mismatch position `28/15`, total `(28/15)t`, independent of `L`, rotation, and off-mismatch positions. Verified on 200+ generated pairs by direct per-position averaging vs. formula, including the midpoint identity `m0 = (14/15)(n_x(S)-n_y(S)-t)`.
- **Midpoint.** `m0 = (14/15)(n_x(S)-n_y(S)-t)` is the midpoint of `E[D|S]` and `E[D|g]`. Verified.
- **Proposition (b) Hoeffding.** Conditioned on source/rotation, `Z_j in [-1,1]`, `L` variables, margin `(14/15)t`. Tail `exp(-2*((14/15)t)^2/(4L)) = exp(-98 t^2/(225 L))`. Correct.
- **Proposition (c) multi-read.** `m` reads give `m*L` independent `[-1,1]` variables; error `<= delta/(4k)` when `m >= ceil(225 L ln(4k/delta)/(98 t^2))`. Correct. With `t>=2` this is at most one quarter of the one-mutation (`t=1`) bound `ceil(225 L ln(4k/delta)/98)`.
- **Witness `W_sp`.** `S="AATCTCCC"`, `g="CCTCTCCC"`, `L=8`, primitive, non-rotations. Identity alignment is best (profile second value `3 > 2`), mismatches at positions 0 and 1, both `A -> C`, so `t=2`, `x=A`, `y=C`. Profile `[2,3,4,5,5,5,6,6]`: `e_(1)=2 < d_log(8)=2.387...`, `e_(2)=3 < d2_log(8)=3.273...`, so `W_sp in E_2^{sp}(8)`. Counts `n_A(S)=2`, `n_C(S)=4`; `E[D|S]=-28/15`, `E[D|g]=-84/15`, gap `56/15`, `m0=-56/15`. Threshold `m_sp(8,2,1/8,16)=29`. Verified.
- **Witness `W_sc`.** `S="AAAAAACC"`, `g="CAAAAACA"`, `L=8`, primitive, non-rotations, same composition (`A:6, C:2`). Profile `[2,2,2,2,4,4,4,4]`: `e_(1)=2 < d_log(8)`, `e_(2)=2 < d2_log(8)`, so `W_sc in E_2(8)` with `e_(1)>=2`. All composition-difference gaps are `0` for every ordered letter pair. Verified.

## 5. Minor issues (non-blocking)

- `k` is used but not defined locally (contest candidate-count budget from surrounding #506 notes); the explicit formula is unambiguous. Same convention as the one-mutation note.
- The text rounds `d_log(8)=2.387`, `d2_log(8)=3.274`; exact formula is authoritative (verifier uses exact).
- The Monte Carlo sanity check [E] in the original verifier is labeled sanity only (seed fixed); not a proof. Fine.
- The `E_2^{sp}` definition requires a "best alignment" but does not explicitly require uniqueness; `W_sp` has a unique best alignment (profile second value is 3). Non-blocking.
- The packet's `E_2^{sp}` definition and certificate assume the mismatch positions all share one ordered letter pair `(x,y)`; mixed multi-letter mismatch sets remain uncovered, as the note itself states. This is a scope boundary, not an error.

None affect the stated result.

## 6. Verdict

**PASS (audit).** The note's proposition (a)-(d) is mathematically correct as stated, the witnesses/constants are explicit and checked, the original verifier passes and its mutation fails, the independent audit verifier passes and its mutation fails, imports match the cited base notes, scope is locked to #506 M2 (`epsilon=1/20`), and there is no milestone-2 closure or general-lower-bound overclaim.

## Ledger

- **Question:** Independently audit (second pass) `research/506-s51-bgl-logclose-contest2-20261231` (tip `ad9b6a5c4`) for #506 M2.
- **Result:** PASS. Uniform same-pair subclass `E_2^{sp}(L)` has alignment-free composition-difference contest with mean gap `(28/15)t`, Hoeffding bound `exp(-98 t^2 m/(225 L))` (multi-read), threshold `ceil(225 L ln(4k/delta)/(98 t^2))`, explicit witness `W_sp` (`AATCTCCC` vs `CCTCTCCC`, `L=8`, `t=2`, threshold 29 at `k=16,delta=1/8`). Same-composition obstruction witness `W_sc` (`AAAAAACC` vs `CAAAAACA`, `L=8`) shows all composition-difference gaps vanish. Does not close `E_2(L)` or `U_BL`.
- **Epistemic class:** independent audit of a proved elementary note plus finite/computational verifier checks; not Lean-checked.
- **Assumptions:** #506 M2 scope lock (`epsilon=1/20`, `B=L`, primitive circular non-rotation pairs, unknown length, estimator receives neither `G` nor `B`); imported E2/W2 facts from cited base notes.
- **Evidence:** original verifier `python3 -I docs/research/verify_506_bgl_logclose_contest2.py` -> `OK`; mutation -> `MUTATION FAIL` (exit 1); independent audit verifier `python3 -I docs/research/verify_506_bgl_logclose_contest2_audit2.py` -> `OK`; mutation -> `MUTATION FAIL` (exit 1); manual algebra/Hoeffding/witness checks recorded above.
- **Failed approaches:** none (audit only; no closure attempt).
- **Recommended next packet:** handle remaining `E_2(L) \ E_2^1(L)` outside `E_2^{sp}` (mixed-letter-pair mismatch sets) by a multi-letter linear statistic with an explicit gap bound, or an obstruction witness showing such a mixed set can make every fixed composition-difference gap vanish.
- **Branch:** `research/506-s51-bgl-logclose-contest2-audit2-20261231`
- **Commit:** (this commit)