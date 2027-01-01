# Independent audit of the spread near-constant `h = L` all-lag follow-up 3 packet (#506, milestone 2): PASS with repairs R-SNA-1..R-SNA-3

Status: **independent audit, research note, no Lean, no milestone
completion.** Session 51, 2027-01-01, branch
`audit/506-s51-spread-nearconstant-alllag3-20261231`, based on
`origin/optimal-noisy` at `12713e71c`. Audited object:
[spread-nearconstant-alllag3-506.md](spread-nearconstant-alllag3-506.md) with
[verify_506_spread_nearconstant_alllag3.py](verify_506_spread_nearconstant_alllag3.py),
at exactly `epsilon = 1/20` under the scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Target commit
audited: `research/spread-nearconstant-alllag3-506` at `c610804be`.

Companion verifier (written independently, no shared code with the audited
script): [verify_506_spread_nearconstant_alllag3_audit.py](verify_506_spread_nearconstant_alllag3_audit.py)
(standard library only; `Fraction` and integer arithmetic; exact checks for
constants, W7-W11, palindromic profiles; runs under a second). The auditor
wrote none of the audited note.

**Overall verdict: PASS with repairs.** The investigation is precise and
correctly distinguishes proved / numerical / judgement / open. No new
theorem or closure claim is made, milestone 2 is not claimed, and the scope
lock is intact. The constants, parity identity, null/single-defect
indistinguishability, mirror count `682`, concrete non-UD examples, and FFT
over-budget factor are independently re-verified. The only substantive
defects are a count wording in W7 and an over-stated prime-`L` UD claim in
W10; both are repaired on this branch. No merged note is edited and no
leaf label is changed.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Scope lock intact (`epsilon = 1/20`, `h = L`, etc.) | **PASS** |
| 2 | Constants `p_bg, p_def, chi, s0, s1` and QS identity | **PASS** |
| 3 | W7 two-defect parity identity `c_P(d0)=1+[2d0≡0]` | **PASS** |
| 4 | W8 null and single-defect pair-indistinguishability | **PASS** |
| 5 | W9 mirror homometry and count `682 / 957` at `L = 11` | **PASS** |
| 6 | W10 concrete non-UD examples and `L = 11, f = 5` count `22` | **PASS** |
| 7 | W10 claim that every prime-`L` set with `f <= L/8` has UD | **PASS with repair R-SNA-2** (recorded as [judgement], not [proved]) |
| 8 | W11 FFT over-budget factor `~19` at `L = 262147` | **PASS** |
| 9 | No milestone completion / no general lower bound claimed | **PASS** |
| 10 | W7 count wording ("5 two-defect sets") | **PASS with repair R-SNA-1** |
| 11 | Verifier comments and independent re-verification | **PASS with repair R-SNA-3** |
| 12 | Merge-clean against `origin/optimal-noisy` | **PASS** (only the two packet files plus two audit files) |

## 1. Repairs

### 1.1 R-SNA-1: W7 count wording

The audited note says "All 5 two-defect sets at `L = 11` have UD." There are
`C(11,2) = 55` two-defect subsets at `L = 11`; the number `5` refers to
gap types (orbits under rotation). **Repair R-SNA-1** rewrites the line as
"all 5 gap types, i.e. all 55 two-defect subsets, at `L = 11` have UD."
The verifier already checks every representative `d0 in [1, L-1]`, so the
mathematical content is unchanged.

### 1.2 R-SNA-2: W10 prime-`L` UD claim

The audited note labels as [proved] the claim that every subset in the
`H_N` size range (`f <= L/8`) at prime `L` has UD, citing Lemma 1.1 of the
spread note. Lemma 1.1 gives sufficient conditions (two defects with
`2d != 0`, an open half-circle, or a Sidon set), but those conditions do
not by themselves cover every subset of size up to `L/8`. Finite checks here
cover all subsets for prime `L <= 43` and random sampling at larger prime
`L`, but they are not a proof. **Repair R-SNA-2** relabels the universal
prime-`L` statement as [judgement] in both the W10 heading and the boundary
list, while keeping the concrete non-UD examples and the `L = 11, f = 5`
count as [proved]. The `H_N` class remains nonempty (for example every
two-defect set at odd `L` with `2d != 0` has UD), so no scope or class
definition changes.

### 1.3 R-SNA-3: verifier comments

The audited verifier contains a dead random-seed loop in `check_w9` and a
comment in `check_w10` describing `f = 2, 3, 4` at `L = 11` as the
"`H_N` regime," which is inaccurate because `f <= L/8` gives `f <= 1` at
`L = 11`. **Repair R-SNA-3** updates those comments. The audit verifier
reimplements all checks independently and passes; mutate mode exits `1`.

## 2. What is correct and needs no repair

* **Constants.** `p_bg = 1/20`, `p_def = 59/60`,
  `chi = 57/56` if marked and `-3/56` if not, with
  `E[chi | bg] = 0`, `E[chi | def] = 1`,
  `s0 = 171/3136`, `s1 = 3195/3136`, and
  `2/(L*s0^2) = 19668992/(29241 L)`. All re-verified exactly.
* **W7.** For `P = {0, d0}`, `c_P(d0) = 1 + [2d0 ≡ 0 (mod L)]`; UD fails
  exactly on the half-turn `d0 = L/2` for even `L`. At odd `L`, every
  two-defect set has UD.
* **W8.** Null and single-defect words have `c_P(d) = 0` for every nonzero
  `d`, so pair counts alone cannot distinguish or locate them.
* **W9.** Mirror profiles are always equal (palindromic). At `L = 11`,
  `3 <= |P| <= 5`, exactly `682` of `957` subsets are not rotationally
  equivalent to their mirror. At `L = 7, f = 3`, the count is `14`.
* **W10 (examples).** Concrete non-UD sets: `{0,1,2,3}` at `L = 6`,
  quadratic residues mod `11`, and half-turn two-defect sets at even `L`.
  At `L = 11, f = 5` there are exactly `22` non-UD sets out of `462`;
  for `f = 2, 3, 4` all sets have UD.
* **W11.** At `L = 262147`, `bit_length(L) = 19`, so the FFT route is
  `O(L log L)` with factor about `19`, while the direct route has factor
  `L - 1 = 262146`. The marked-pair density is `Theta(L^2)`.
* **Scope lock.** Exactly `epsilon = 1/20` symmetric substitution; primitive
  circular singleton own-length `L`-spectrum fibre truths of unknown length
  `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
  common length `L`; estimator blind to `h` and `B`; target
  `N_A <= C N*(B, L, delta)` uniformly in `B >= L` and
  `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`. No other
  noise rate is considered.
* **No closure claim.** The note states that the exact gap remains open and
  does not claim a universal lower bound or milestone completion.

## 3. Verifier status

* Audited script
  [verify_506_spread_nearconstant_alllag3.py](verify_506_spread_nearconstant_alllag3.py):
  passes (`verify_506_spread_nearconstant_alllag3: OK`) after repair R-SNA-3;
  mutate mode exits `1`.
* Auditor's independent script
  [verify_506_spread_nearconstant_alllag3_audit.py](verify_506_spread_nearconstant_alllag3_audit.py):
  passes (`verify_506_spread_nearconstant_alllag3_audit: OK`); mutate mode
  exits `1`.
* `scripts/check-research-docs.py`: passes.

## 4. Epistemic class (unchanged by audit)

Proved here: exact expectation/identity arithmetic and finite enumerations
(W7-W9, W10 examples). Numerical: W11. Judgement: the prime-`L` UD regime
claim after R-SNA-2. Imported: W1-W6 and the route obstruction. Open: a
uniform `O(nL)` proposer and an `O(L)` all-lag evaluator. No Lean, no
milestone completion, no general lower bound claimed.

## 5. Ledger

**Question.** Is the spread near-constant `h = L` all-lag follow-up 3 packet
precise, with proved/numerical/judgement/open clearly distinguished, no new
theorem or closure claim, scope lock intact, verifier passing, and
merge-clean against `origin/optimal-noisy`?

**Result.** PASS with repairs R-SNA-1..R-SNA-3. The constants, parity
identity, null/single-defect indistinguishability, mirror count, concrete
non-UD examples, and FFT over-budget factor are sound. The repairs are
wording and epistemic-label corrections only; no proved result changes.

**Epistemic class.** Audit note; no new mathematical claim; no Lean. Repairs
are statement-level (wording and documentation), not changes to any proved
result.

**Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`; the audited
note's own assumptions.

**Evidence.** Independent exact re-verification (all blocks of the auditor's
script); the audited script (post-repair); `scripts/check-research-docs.py`;
the spread note's Lemma 1.1 and imported constants.

**Failed approaches.** None new; the audited note's own failed routes remain
recorded there.

**Recommended next packet.** Either (a) find an `O(L)` cyclic all-lag
evaluator for the sparse-plus-noise vectors that occur, or (b) prove that
any method below convolution cost needs `omega(N*)` reads, or (c)
construct a placement-free proposer for the long-run few-run part of
`H_COP` where single-read placement is possible without all-lag counts.

**Branch and commit.** `audit/506-s51-spread-nearconstant-alllag3-20261231`,
based on `origin/optimal-noisy` at `12713e71c`.
