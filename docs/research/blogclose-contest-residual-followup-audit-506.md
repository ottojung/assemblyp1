# Independent audit: B=L log-close E2 one-mutation contest residual followup (#506, exactly `epsilon = 1/20`)

Status: **independent audit note (PASS). Not Lean-checked. No milestone 2 closure claim.** Session 51, 2026-12-31, branch `audit/506-s51-blogclose-contest-residual-followup-20261231`, based on `origin/optimal-noisy` tip `6950bc2d8`. Audited packet: `research/506-s51-blogclose-contest-residual-followup-20261231` tip `b49f4b1091822d29d918154d4355a901ab315c63` (one commit above the same base). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2, exactly `epsilon=1/20`).

## 1. Audited artifacts

- `docs/research/blogclose-contest-residual-followup-506.md`
- `docs/research/verify_506_blogclose_contest_residual_followup.py`

Audited against base references present on `origin/optimal-noisy`: [bl-contest-residual-506.md](bl-contest-residual-506.md), [bl-balanced-logclose-contest-residual-506.md](bl-balanced-logclose-contest-residual-506.md), [bl-e2-onemutation-contest-certificate-506.md](bl-e2-onemutation-contest-certificate-506.md), [tournament-bl-sep-506.md](tournament-bl-sep-506.md), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 2. Scope-lock / overclaim check

- Channel/setting: exactly `epsilon=1/20` symmetric substitution, oriented cyclic `L`-windows, uniform start, `B=L`, `L>=2`, primitive circular singleton own-length L-spectrum fibre truths of unknown length, branching allowed, estimator receives neither `G` nor `B`. Matches the #506 M2 scope lock.
- No other noise rates, no fixed-L-only claim, no heterogeneous lengths, no practical-engineering claim.
- The note states "not Lean-checked; no milestone 2 closure claim", "not claimed to be within the `C*N*(B,L,delta)` budget and is not a universal M2 sample-complexity claim", "Does not close `U_BL`, does not prove any general lower bound, and does not claim milestone 2 completion". No closure/overclaim found.
- The result is a pairwise certificate for the named subclass `E_2^1(L)` (a contest between two known candidates), not a universal selector/runtime claim.

## 3. Verifier execution

Commands run (independent audit):

- `python3 -I docs/research/verify_506_blogclose_contest_residual_followup.py` -> `OK` (exit 0).
- `python3 -I docs/research/verify_506_blogclose_contest_residual_followup.py --mutate` -> `MUTATION FAIL` (exit 1), as expected (mutation asserts gap is `14/15` instead of `28/15`).

The verifier is stdlib-only (`math`, `random`, `sys`). It checks constants/formulas [A], exhaustive/sampled one-mutation algebraic mean-gap identity by formula and direct per-position expectation [B], W1/W2 witness values and thresholds [C], Hoeffding exponent arithmetic/bound form [D], and Monte Carlo contest sanity on W1/W2 [E] (sanity only, labeled).

## 4. Mathematical checks (independent)

- **Model/alphabet.** Symmetric substitution `epsilon=1/20`: keep with probability `19/20`, each wrong letter with probability `1/60`. Correct: `19/20 + 3*1/60 = 1`.
- **Single-position contribution.** For a source letter `a`, `E[1[Y==x]-1[Y==y] | a]` is `19/20-1/60 = 14/15` if `a==x`, `1/60-19/20 = -14/15` if `a==y`, else `0`. Correct.
- **Proposition 2(a) mean identity.** Best alignment `rho0` gives unique mutation position `p` with `S_p=x != y=g'_{p}` and agreement elsewhere. For a read from truth `S` at rotation `phi`, the read index mapping to `p` is `q=(p-phi) mod L`; its contribution is `14/15`. Among the other `L-1` positions, exactly `n_x(S)-1` are `x` and `n_y(S)` are `y` (since `S_p=x` is removed and `S_p != y`), others neutral. Thus `E[D|S,phi]=(14/15)(1 + (n_x(S)-1) - n_y(S))=(14/15)(n_x(S)-n_y(S))`, independent of `phi`. For truth `g`, only the `p` contribution flips to `-14/15`, giving `(14/15)(-1 + (n_x(S)-1) - n_y(S))=(14/15)(n_x(S)-n_y(S)-2)`. Gap `28/15`. Correct.
- **Rotation invariance.** The count identity uses only the multiset of `S` away from `p`, which is rotation-invariant. Correct.
- **Proposition 2(b) Hoeffding.** Conditioned on source/rotation, `Z_j in [-1,1]` are independent (independent substitutions at distinct read positions), range length 2, `L` variables. Margin `14/15`. Hoeffding lower/upper tail: `exp(-2*(14/15)^2/(L*4)) = exp(-392/(900*L)) = exp(-98/(225*L))`. Correct. The S error event is `D <= m0` (includes tie; tie is assigned to `S` by the vote but counted in the bound, which is conservative/safe) and the g error event is `D >= m0` (includes tie, which is wrong for g); both are covered by the stated bound.
- **Proposition 2(c) multi-read.** `m*L` independent `[-1,1]` variables, mean gap `m*28/15`, midpoint `m*m0`, margin `m*14/15`: `exp(-2*(m*14/15)^2/(4*m*L)) = exp(-98*m/(225*L)) <= delta/(4k)` when `m >= 225*L*ln(4*k/delta)/98`. Correct. The `4k` factor is an explicit union-budget parameter (not defined locally, but explicit in the formula and consistent with the contest-residual convention); this is a minor clarity point, not a mathematical error.
- **Proposition 2(d) witnesses.** W2: `S="CCTCCCCC"`, `g="CCACCCCC"`, `L=8`, unique best alignment at rotation 0 with distance 1, mutation at index 2 (`T` vs `A`), `n_T(S)=1`, `n_A(S)=0`, `m0=0`, threshold `ceil(225*8/98*ln(4k/delta)) = ceil(18.367...*ln(4k/delta))`. W1: `S="GGATGCATGCAT"`, `g="GAATGCATGCAT"`, `L=12`, mutation at index 1 (`G` vs `A`), `n_G(S)=4`, `n_A(S)=3`, `m0=0`, threshold `ceil(27.551...*ln(4k/delta))`. Both are primitive, non-rotations, and in `E_2^1` (`e_(1)=1 < d_log(L)`, `e_(2)=2 < d2_log(L)`: `d_log(8)=2.387`, `d2_log(8)=3.273`, `d_log(12)=2.710`, `d2_log(12)=3.634`). Correct.
- **Imported obstruction claim.** The note's statement that V2-beta and D1 S-side alignment-ID certificates fail on W2 matches [bl-e2-onemutation-contest-certificate-506.md](bl-e2-onemutation-contest-certificate-506.md) Proposition 2(d),3(c) (`W2: S="CCTCCCCC", g="CCACCCCC"`, `beta=0.85355>1/2`, D1 S-side bound `0.601886>1/2`). Confirmed present in the cited note.

## 5. Minor issues (non-blocking)

- "ties are counted as errors in the bound below" is slightly ambiguous; the bound does include ties (safe), while the vote assigns ties to `S` (correct for S, wrong for g). Mathematical effect is conservative only.
- `k` is used but not defined locally (it is the contest candidate-count budget from the surrounding #506 contest notes). The explicit formula is unambiguous.
- The display rounding `18.37`/`27.55` in text is looser than the exact formula; the exact formula and verifier are authoritative.
- The algebraic identity proved is actually valid for any one-mutation best-alignment primitive non-rotation pair, not only `E_2^1(L)`; the note's restriction to `E_2^1(L)` is safe (narrower than proved) and matches the residual target.

None affect the stated result.

## 6. Verdict

**PASS (audit).** The note's Proposition 2(a)-(d) is mathematically correct as stated, the witnesses/constants are explicit and checked, the verifier passes and its mutation fails, imports match the cited base notes, scope is locked to #506 M2 (`epsilon=1/20`), and there is no milestone-2 closure or general-lower-bound overclaim.

## Ledger

- **Question:** Independently audit `research/506-s51-blogclose-contest-residual-followup-20261231` (tip `b49f4b109`) for #506 M2.
- **Result:** PASS. The alignment-free composition-difference certificate for `E_2^1(L)` is correct: mean gap `28/15` (rotation-invariant), Hoeffding bound `exp(-98*m/(225*L))`, explicit W1/W2 witnesses, mutation-sensitive verifier.
- **Epistemic class:** independent audit of a proved elementary note plus finite/computational verifier checks; not Lean-checked.
- **Assumptions:** #506 M2 scope lock (`epsilon=1/20`, `B=L`, primitive circular non-rotation pairs, unknown length, estimator receives neither `G` nor `B`); imported E2/W2 obstruction facts from cited base notes.
- **Evidence:** original verifier `python3 -I docs/research/verify_506_blogclose_contest_residual_followup.py` -> `OK`; mutation -> `MUTATION FAIL` (exit 1); independent audit verifier `python3 -I docs/research/verify_506_blogclose_contest_residual_followup_audit.py` -> `OK`; mutation -> `MUTATION FAIL` (exit 1); manual algebra/Hoeffding/witness checks recorded above.
- **Failed approaches:** none (audit only; no closure attempt).
- **Recommended next packet:** handle `E_2(L) \ E_2^1(L)` (`e_(1) >= 2`) by a multi-mismatch composition/likelihood statistic with an explicit gap bound, or an obstruction witness showing the composition-difference gap can vanish/collapse in that case.
