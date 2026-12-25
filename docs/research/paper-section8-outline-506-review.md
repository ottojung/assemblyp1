# Independent audit of `paper-section8-outline-506.md` (#506, M4)

Status: audit note. Auditor: this packet (`research/506-s51-papersec8audit-20261225`).
Target: branch `origin/research/506-s51-papersec8-20261225` at
`7707f9c6032dabf495f181e05e50386b04f6d6e2`. Base of this audit branch:
same commit, with `origin/optimal-noisy` merged in (merge-tree clean).

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20` symmetric substitution; unknown length; singleton
own-length spectrum fibre; branching; length-blind; `O(nL)`). No other noise
rate considered. Source facts, conjectures, finite computations and proofs are
kept distinct below; every claim below is checked against the merged notes
[ list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) and
[length-ordered-tournament-506.md](length-ordered-tournament-506.md), not
against the target's own prose.

## What was checked

1. **Outline accurate and scoped.** Every factual claim in the target note
   (family sizes, constants, open sets, Lean endpoint names, residual
   witnesses, citation paths) was compared against the merged notes and the
   Lean modules on disk.
2. **`python3 scripts/check-research-docs.py` passes** on the branch, before
   and after repairs.
3. **No closure / milestone-2/3/4 claim.** Searched the target note for
   "complete", "closed", "finished", "done" in milestone context.

## Findings

### Item 1 — outline accurate and scoped: PASS with repairs

Checked items (all confirmed against the merged notes and Lean modules):

- Reduced family `F_min` has `k = 39` (rows 1-15, 19-25, 27, 29-40, 42,
  44-46); merged family `k = 46` at `9b85b6e`. Matches
  [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §1.3,
  §2.3. OK.
- `C >= 18 x 2^4140 + 1` (dominated by `SHORT`); `C_LO(39) = 6.825 x 10^14`.
  Matches map §1.3. OK.
- `SPREAD2` is a proved member of `U(a)` at `h = L`; `SHADOW`, `SAMECTX`,
  `BAL`, `TWO`, `O2`, `HIGH-P` are numerical members at `2L <= h < K`.
  Matches map §3.2, §3.4. OK.
- Conditional Theorem M2-C statement (quantifiers, `S notin U(a) cup U(b)(n,delta)`,
  `O(nL)` work, length-blind inputs) matches map §5. OK.
- Lean endpoint table: `MainResults` and `Headlines` carry
  `noisy_maximum_likelihood_optimal` / `..._randomized` (verified on disk);
  `LengthOrderedRule` carries `shortest_unbeaten_eq_truth`,
  `equiv_of_unbeaten_minimal`; `LengthOrderedErrorBound` carries
  `good_imp_truth`, `error_le_sum`; `LikelihoodRatioMarkov` is merged
  (commit `644b3b90`); `leantc` and `leanunit` are genuinely not merged
  (no files on disk). All confirmed.
- Clean baseline endpoints in `CleanRAMResults` / `CleanRAMMinimax` match the
  declarations on disk. OK.
- Length-blindness attributed to Lemma 2(c) of the length-ordered note
  (`N*(|S|) <= N*(B)`), not to `B_hat` / `X5(5)`. Matches
  [length-ordered-tournament-506.md](length-ordered-tournament-506.md) verdict
  table row (iii) and Corollary LO-P. OK.
- Fast contests described as admissible Type C / Type M items with the ELL
  item in shifted Type M form (step 3b). Matches LO note §4.1, §4.2. OK.
- All local markdown links resolve (verified by `check-research-docs.py`).

Repairs applied (R-PS8-1, R-PS8-2):

- **R-PS8-1 (path).** Section 8 item 4 cited `scripts/verify-proof-links.py` /
  `test-proof-links.py`; those scripts live under `paper/`, not `scripts/`.
  Corrected to `paper/verify-proof-links.py` / `paper/test-proof-links.py`.
- **R-PS8-2 (wording).** Section 6 described the v2 map repairs as "applied on
  the repair branch". They are in fact applied and merged into
  `origin/optimal-noisy` at `8222bdab` (with further repairs R-MV2R-1 and
  R-MV2-1 also applied). Wording corrected to state the merge commit.

No other factual inaccuracy found. The outline does not overstate the family,
the constants, or the open sets.

### Item 2 — `python3 scripts/check-research-docs.py`: PASS

Passed before repairs and after repairs (R-PS8-1, R-PS8-2). No broken local
links, no conflict markers, no missing required files.

### Item 3 — no closure / milestone-2/3/4 claim: PASS

The note states explicitly that it is "outline only, not the full Section 8,
and not a closure claim"; that "Milestones 2, 3 and 4 ... are not claimed
complete by this note"; and Section 7 lists what the full Section 8 must not
say (no claim that milestone 2 is closed, no claim that milestone 3 is
complete, no general lower bounds, no equality of constants, no promotion of
finite computations). The epistemic ledger labels the structure as
[judgement] and the theorem content as [imported], with [proved] only for the
already-merged combinatorial core and noisy ML optimality statements. No
closure language was introduced by the repairs.

## Verdict

All three items pass after the two repairs above. The outline is accurate and
scoped, the documentation check passes, and no milestone is claimed complete.

Overall for merge into `optimal-noisy`: **PASS with repairs R-PS8-1, R-PS8-2**.

## Ledger

**Question.** Is `docs/research/paper-section8-outline-506.md` (branch
`research/506-s51-papersec8-20261225` at `7707f9c6`) accurate and scoped,
does `scripts/check-research-docs.py` pass, and does it avoid any
closure/milestone-2/3/4 claim?

**Result.** PASS with repairs R-PS8-1 (script path `scripts/` -> `paper/`)
and R-PS8-2 (v2-map repair wording: applied and merged at `8222bdab`). After
repairs all three items pass. No closure or milestone-completion claim is
made.

**Epistemic class.** [imported] for all theorem statements, constants, open
sets and Lean endpoints, taken from the cited merged notes and Lean modules;
[proved] only for the combinatorial core (`LengthOrderedRule`,
`LengthOrderedErrorBound`) and the noisy ML optimality statements already in
Lean; [judgement] for the proposed section structure and ordering. Not a new
result; not Lean-checked as such.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (epsilon =
1/20 only, unknown length, singleton fibre, branching, length-blind, `O(nL)`).
M2 remains in conditional form (Theorem M2-C). M3 covers only the
combinatorial core and noisy ML optimality.

**Evidence.** Target note; merged notes
[list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) and
[length-ordered-tournament-506.md](length-ordered-tournament-506.md); Lean
modules `MainResults`, `Headlines`, `LengthOrderedRule`,
`LengthOrderedErrorBound`, `LikelihoodRatioMarkov`, `CleanRAMResults`,
`CleanRAMMinimax` on disk; `scripts/check-research-docs.py` (passes);
`paper/verify-proof-links.py`, `paper/test-proof-links.py` (exist under
`paper/`).

**Failed approaches.** None applicable; two small wording/path repairs
applied in place.

**Recommended next packet.** Draft the full Section 8 text from this outline
once M2 is stated as one theorem, finish and merge the pending Lean pieces
(leantc, leanunit), and reconcile residual statements to the `B := |S|`,
`delta/(8k)` targets of R-LO-5 before quoting thresholds.

**Branch and commit.** `research/506-s51-papersec8audit-20261225` (based on
`origin/research/506-s51-papersec8-20261225` at `7707f9c6`, with
`origin/optimal-noisy` merged; merge-tree clean into `optimal-noisy`);
commit and push recorded after verification.