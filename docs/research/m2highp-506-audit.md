# Independent audit: balanced-pair-composition witness for HIGH-P obstruction (#506 M2)

**Verdict: PASS / PASS (no repairs).**

Audit target (read-only): `origin/research/506-s51-m2highp-20261226` at
`b4c1155358829f210aec8997ae47c96ddf627cda` ("Add balanced-pair-composition witness
for HIGH-P obstruction (#506 M2)"). Audited files:
`docs/research/balanced-highp-witness-506.md` and
`docs/research/verify_506_balanced_highp_witness.py` (fetched from the target
commit; this audit does not modify the target branch).

Audit branch: `research/506-s51-m2highpaudit-20261226`, based on
`origin/optimal-noisy` at `bea80ec2` (current tip at audit start).

Scope lock (controlling): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching
permitted; `n` iid uniform-start oriented reads of common length `L`; estimator
receives neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output. No other noise rates, no fixed-L extension,
no general lower bound, no milestone completion claim.

## 0. Verdict table

| # | Check | Verdict |
|---|---|---|
| 1 | Witness/claims precise and match cited sources | **PASS** |
| 2 | Proved/numerical/judgement/open clearly distinguished | **PASS** |
| 3 | No new theorem/closure claim; scope lock intact | **PASS** |
| 4 | Verifier passes (`python3 -I ...` and `--mutate`) | **PASS** |
| 5 | `python3 scripts/check-research-docs.py` passes | **PASS** |
| 6 | Merge-clean vs `origin/optimal-noisy` | **PASS with note** |

No fatal error found. No repair required.

## 1. Claims checked

**BHP-1 (balanced condition, proved by algebra).** `delta_q := p*f_q - n_q*h`, so
`delta_q == 0` iff `f_q == (h/p)*n_q`. Sum identity is consistent:
`sum_q f_q = h` and `sum_q (h/p)*n_q = (h/p)*p = h`. Correct.

**BHP-2 (pure repetition non-primitive, proved).** For `S := P^k`, `k >= 2`,
`S` has period `|P| < |S|`, hence is not primitive; the project primitivity test
`(S+S).find(S,1) == len(S)` fails for proper powers. HIGH-P parameters
`|P|=300, h=5100, k=17` are the cited case. Correct; verifier block [B] confirms
generic cases and the HIGH-P pure repetition.

**Consequence (judgement, scope-limited).** Pure periodic `S=P^(h/p)` is
algebraically balanced but lies outside `C_506` when `h/p >= 2`. This correctly
narrows the bal-highp-506.md §3 balanced-obstruction wording ("purely periodic
genome..." / "base tuned..." remains open in general) without changing its
meaning: pure repetition is not a `C_506` witness.

**Witness BHP-W (finite).** `P=AAC` (`p=3`, primitive), `S=AAACAC` (`h=6`,
primitive). Cyclic pair counts: `f_AA=f_AC=f_CA=2`, others 0; `n_AA=n_AC=n_CA=1`,
others 0; so `f_q == 2*n_q` and `delta_q = 3*f_q - 6*n_q == 0` for all 16 pairs.
`S` is not a rotation of `P^2 = AACAAC` (rotations are `AACAAC, ACAACA, CAACAA`).
Verified by block [A]. The note does not claim `S in C_506(L)` for any `L`; it
claims only a primitive non-pure-periodic balanced pair-composition phenomenon.
That is precise.

**HIGH-P consequence.** For HIGH-P (`L=1000, h=5100, p=300`), balanced condition
is `f_q == 17*n_q`. The actual HIGH-P witness has `delta_q != 0` for all 16 pairs
(source: [bal-highp-506.md](bal-highp-506.md) §1/table; [highp-witness-506.md](highp-witness-506.md)).
Verifier block [C] confirms all 16 nonzero and all 16 mismatch `f_q == 17*n_q`.
The note correctly states this does not construct or rule out a balanced
primitive `C_506(1000)` instance with the HIGH-P parameters `(p=300,h=5100)`.

## 2. Epistemic / scope check

- Epistemic labels are explicit: "proved by algebra" (BHP-1/BHP-2), "finite" /
  "Verified by..." (BHP-W), "judgement, scope-limited" (consequence), "open"
  (HIGH-P-parameter balanced `C_506` instance). The ledger states "proved
  algebraic lemmas; finite witness checks; no M2 closure claim." Clear.
- No theorem/closure claim. Section 5 explicitly denies balanced HIGH-P-parameter
  `C_506(L)` construction/ruling, any change to `H_RM/R_struct/R_meter/c_RM`,
  any XREP-RM branch addition, any claim that route D fails for HIGH-P in
  general, any Lean proof, and any milestone-2 completion claim.
- Scope lock is reproduced verbatim in intent and matches
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other
  noise rate, no fixed-L extension, no general lower bound.

## 3. Verifier

Run from `docs/research/` with the target note+verifier placed alongside existing
dependencies (as they would appear after merge):

- `python3 -I docs/research/verify_506_balanced_highp_witness.py`
  -> `OK: 71 checks passed (4 blocks: A B C D)` (exit 0).
- `python3 -I docs/research/verify_506_balanced_highp_witness.py --mutate`
  -> `MUTATION: 4/4 blocks caught` (exit 1).

Block coverage matches the note: [A] small primitive balanced witness and
delta/f identities; [B] pure-repetition non-primitivity including HIGH-P
parameters; [C] HIGH-P non-balance and `f_q == 17*n_q` reformulation; [D] local
link targets. The verifier uses stdlib only and imports only sibling audited
verifiers (`verify_506_periodic_run_counts`, `verify_506_highp_witness`).

## 4. Research-docs check

- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`
  (exit 0), run with the target files present.

## 5. Merge-clean vs `origin/optimal-noisy`

- Target commit `b4c11553` is based on `b92adf71`, which is an ancestor of
  current `origin/optimal-noisy` (`bea80ec2`). The target branch is therefore
  behind current optimal-noisy but content-merge-clean: `git merge-tree` shows no
  conflict markers, and the diff against `origin/optimal-noisy` is only the two
  new files (`docs/research/balanced-highp-witness-506.md`,
  `docs/research/verify_506_balanced_highp_witness.py`).
- No existing file on `origin/optimal-noisy` is modified.

## 6. Evidence

- Target note: `docs/research/balanced-highp-witness-506.md` at `b4c11553`.
- Target verifier: `docs/research/verify_506_balanced_highp_witness.py` at `b4c11553`.
- Cited merged sources (on `origin/optimal-noisy`): `bal-highp-506.md`,
  `bal-highp-506-review.md` (PASS), `bal-meter-506.md`, `bal-meter-506-review.md`
  (PASS), `xreprm-remaining-506.md`, `highp-witness-506.md`,
  `list-completeness-map-v2-506.md`, `joint-input-linear-goal-506.md`.

## 7. Ledger

- Question: is `origin/research/506-s51-m2highp-20261226` at `b4c11553` a
  precise, scope-locked, verifier-backed witness note with no closure claim,
  and is it merge-clean vs `origin/optimal-noisy`?
- Result: PASS / PASS (no repairs). Claims are precise; BHP-1/BHP-2/BHP-W and
  the HIGH-P non-balance consequence check out; epistemic labels and scope lock
  are intact; no closure/milestone-2 claim. Verifier passes (71 checks) and
  `--mutate` catches all 4 blocks; `check-research-docs.py` passes. Content is
  merge-clean (two new files, no conflicts) though the target branch is based on
  old optimal-noisy (`b92adf71`) rather than current tip (`bea80ec2`).
- Epistemic class: independent audit of a finite/witness note (proved algebraic
  lemmas + finite checks in target; no new theorem).
- Assumptions: scope lock of #506 M2; target branch read as-is; cited merged
  notes on `origin/optimal-noisy` treated as the source context.
- Evidence: verifier run + `--mutate`; `check-research-docs.py`; direct
  inspection of note claims against cited sources; `git merge-tree` /
  merge-base/diff for merge-cleanliness.
- Failed approaches: none (no repair needed).
- Recommended next packet: if this line continues, the real gap remains the one
  named by the target note itself — construct or rule out a primitive
  `C_506(1000)` truth with a period-300 run class and all pair deltas zero (or
  prove a structural obstruction), below M2 closure; alternatively rebase the
  target branch onto current `origin/optimal-noisy` before integration (hygiene
  only, no content change).
- Branch and commit: `research/506-s51-m2highpaudit-20261226`, commit recorded by
  this audit branch (signed).
