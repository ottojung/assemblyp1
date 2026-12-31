# Audit: BAL pair-meter HIGH-P reduction note (#506 M2, epsilon=1/20)

**Verdict: FAIL.** The target's two substantive claims, `M_highP(L) <= C*L` and
`P_res = O(L)`, do not survive independent recomputation: they rest on undefined
quantities and on a cited note that is absent from `origin/optimal-noisy`. The
target also contradicts the merged definition of `HIGH-P`, and its verifier is
only a substring/structural check whose `--mutate` is a hardcoded failure.

**Audit branch:** `research/506-s51-bal-followup17-audit-20261231`, based on
`origin/optimal-noisy` at `8915e1e12a2dd5078d3d6ade153885ae18f19a9e`.
**Audit date:** 2026-12-31.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
exactly `epsilon = 1/20` symmetric substitution, primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching
allowed, `n` iid uniform-start oriented reads of common length `L`, estimator
gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. No milestone-2 closure is claimed or supported.

**Audit target (untracked, uncommitted, outside this repository):**

- `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_bal_followup17_506/docs/research/bal-pairmeter-highp-reduction-506.md`
  (2449 bytes, sha256 `d219ff46b76a14516921b789f1c8c7029c584f91637a3ddda930f8c846c0ddda`)
- `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_bal_followup17_506/docs/research/verify_506_bal_pairmeter_highp_reduction.py`
  (2506 bytes, sha256 `a28d7d840433851163f7ee2d3012873089cecece862db855b77ff142d42500f8`)

`git status --short` in that directory lists both files as `??` (untracked).
They are not on `origin/optimal-noisy`.

## 1. Claim-by-claim status

Line numbers refer to the target note.

| # | Target claim | Status | Reason |
| --- | --- | --- | --- |
| 1 | "No M2 closure claimed" (lines 4, 8, 12) | **proved** (declarative) | Both literal markers occur in the note; this is text-level only and does not validate any mathematical statement. |
| 2 | "No sorry/admit/new axiom. Axioms only: [propext, Classical.choice, Quot.sound]" (line 5) | **judgement** | No Lean declaration or checked artifact accompanies the note. The string is a textual assertion, not a kernel-checked axiom report. |
| 3 | `HIGH-P (pure-periodic) exclusion` removes words whose marked positions are periodic with period dividing `k >= 2` (lines 12, 20-21) | **false** | This silently redefines `HIGH-P` against the merged notes. In [highp-witness-506.md](highp-witness-506.md) and [bal-highp-506.md](bal-highp-506.md), `HIGH-P` is a *planted high-period stretch* (`L=1000`, `h=5100`, planted period `300`, `p_R(1000) < 300 <= p_high(1000)`) in a random base; the witness is primitive, not pure-periodic. Pure repetition `P^17` is non-primitive and outside `C_506` by Lemma BHP-2 of [balanced-highp-witness-506.md](balanced-highp-witness-506.md), also stated in [balanced-highp-period-506.md](balanced-highp-period-506.md) §3. No merged note defines a "HIGH-P pure-periodic exclusion". |
| 4 | Remaining words have a "non-periodic residue" whose defect count per read is at most `epsilon * L` minus the HIGH-P contribution (lines 22-23) | **unstated-assumption** | "marked positions", "non-periodic residue", "defect count per read" and "HIGH-P contribution" are nowhere defined; no derivation or cited result. |
| 5 | `P_highP(L)` is the probability that a random `epsilon=1/20` word of length `L` has a pure-periodic marker pattern (lines 27-28) | **unstated-assumption** | The probability space, the source word distribution and the "marker pattern" are undefined. A channel noise rate on reads does not by itself define a distribution on words of length `L`. |
| 6 | `P_highP(L) <= exp(-Theta(L))` "by the highp bound" (lines 23-25, 29) | **unstated-assumption** | The only cited source is `highp-pure-periodic-exclusion-506.md` (and its verifier `verify_506_highp_pure_periodic_exclusion.py`), both absent from `docs/research` on `origin/optimal-noisy`. No merged note proves this decay for marked positions or for the actual HIGH-P regime. |
| 7 | `P_BAL(L) <= C1 * L * epsilon^2` (lines 29-30) | **unstated-assumption** | `P_BAL` and the "BAL baseline" are undefined and unproved. The merged pair-meter notes ([bal-meter-506.md](bal-meter-506.md), [bal-meter-pair-506.md](bal-meter-pair-506.md)) prove mean/variance identities and `O(L)` per-read *computation cost*, not a residual probability bound of this form. A probability bound `C1*L*epsilon^2` also needs truncation/clamping for unbounded `L`. |
| 8 | `P_res(L) <= P_BAL(L) + P_highP(L) <= C1*L*epsilon^2 + exp(-Theta(L)) = O(L)` uniformly in `L` (lines 30-32) | **unstated-assumption** | The displayed algebra is correct *if* both input bounds were established, but `P_res`/`P_BAL` are undefined and both inputs are unproved. Moreover, if `P_res` is a probability in `[0,1]`, an `O(L)` upper bound is vacuous rather than a decay estimate; if it is a family/measure mass, the measure and normalization are never defined. |
| 9 | `M_highP(L) <= C * L` for some constant `C`, worst-case over all `epsilon=1/20` words of length `L` (lines 12-15) | **unstated-assumption** | The headline bound has no defined left-hand side (`M_highP`, "residual measure", "total mass", worst-case sample space), no proof, and depends on the missing note. It cannot be recomputed from any merged result. |
| 10 | This gives `O(nL)` worst-case running time for the length-ordered tournament over the resulting family of proposers (lines 15-16) | **unstated-assumption** | No tournament, proposer family, reduction or algorithm is defined or analysed. Merged [bal-meter-pair-506.md](bal-meter-pair-506.md) §3 proves `O(L)` time per read and `O(nL)` total time for evaluating one pair meter; it explicitly says this does not itself give a branch or closure claim. It is not a tournament over a family. |
| 11 | Sharpening the HIGH-P bound to `O(1)` breaks the verifier's mutate test, exiting 1 with `FAIL: [B] mutated bound` (lines 36-37) | **false** | The target verifier has no block B and contains no string `mutated bound` or `[B]`. Its `--mutate` path executes `check(False, ...)` and exits 1 before printing, so stdout and stderr are both empty. |
| 12 | The BAL baseline cannot be improved beyond `O(L)` without changing the `epsilon=1/20` scope lock (lines 38-39) | **judgement** | No lower-bound argument or merged result supports this. It is a bare assertion. |
| 13 | Target verifier behaviour: normal run prints OK; `--mutate` exits 1 (lines 50-51) | **proved** (observed, but vacuous) | Normal run exits 0 with the expected OK text; `--mutate` exits 1 with empty output because it is hardcoded to fail. Exit 1 is not evidence of a non-vacuous mutation test. |

### Independent numerical checks (finite arithmetic)

These checks independently reproduce the merged pair-meter arithmetic and the
HIGH-P witness parameters; they do **not** support the target's residual claims.

- Noise channel: `K(a|a)=19/20`, `K(b|a)=1/60` (`b != a`); total substitution
  `3*(1/60) = 1/20`. Inverse channel `M(match)=59/56`, `M(mismatch)=-1/56`
  satisfies `sum_y K(y|x) M(w,y) = 1[x=w]` for all `x,w`; second moment
  `rho = (19/20)*(59/56)^2 + 3*(1/60)*(1/56)^2 = 3307/3136`. Checked with exact
  rational arithmetic.
- HIGH-P parameters: `L=1000`, `h=5100`, `p=300`; pair-meter window
  `m = p*floor((L-1)/p) = 300*3 = 900 <= L-1 = 999`;
  `p_R(1000) = floor((999 - 500)/2) = 249`, `p_high(1000) = floor(999/2) = 499`,
  so `249 < 300 <= 499`; `h/p = 17`. All match the merged witness notes.
- Cost consequence of the merged pair-meter: each position uses `O(1)` work and
  there are `m <= L-1` positions, hence `O(L)` per read and `O(nL)` over `n`
  reads **for evaluating that meter**. This is not a bound on residual mass and
  not a tournament runtime over a family of proposers.

## 2. Cross-check against merged notes on `origin/optimal-noisy`

Available and consulted:

- [bal-meter-506.md](bal-meter-506.md): Lemma PM; pair meter mean `f_q/h`,
  variance `Var(Z_q | S) <= 3*rho^2/m + V_q`; route A/D; no residual mass bound.
- [bal-meter-pair-506.md](bal-meter-pair-506.md): contiguous-pair meter
  `Z_q`, mean identity, balanced/unbalanced `delta_q`, and §3 `O(L)` per-read /
  `O(nL)` total cost for *meter evaluation*; explicitly no closure claim.
- [bal-highp-506.md](bal-highp-506.md), [highp-witness-506.md](highp-witness-506.md):
  explicit `HIGH-P` witness (`L=1000`, `h=5100`, planted periodic stretch of
  length 1100 with period 300); the witness is primitive and in `C_506`.
- [balanced-highp-witness-506.md](balanced-highp-witness-506.md),
  [balanced-highp-period-506.md](balanced-highp-period-506.md),
  [balanced-highp-period2-506.md](balanced-highp-period2-506.md): pure
  repetition `P^17` is non-primitive and outside `C_506`; the balanced
  HIGH-P-parameter case remains an open residue.
- [highp-contest-residual-506.md](highp-contest-residual-506.md),
  [m2-highp-followup-506.md](m2-highp-followup-506.md): HIGH-P regime
  definition and finite witness/XREP-RM checks.
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): scope lock.

Absent from `docs/research` on `origin/optimal-noisy` (names cited by the target
or listed in the audit packet):

- `highp-pure-periodic-exclusion-506.md`
- `verify_506_highp_pure_periodic_exclusion.py`
- `bal-pairmeter-certified-subclass-obstruction-506.md`
- `verify_506_bal_pairmeter_certified_subclass_obstruction.py`
- `highp-period-family-506.md`, `highp-routeD-certified-subclass-506.md`,
  `highp-routed-certified-subclass-506.md`,
  `highp-route-d-certified-subclass-506.md`, `bl-balanced-highp-inst-506.md`
- no filename containing `pairmeter` exists in `docs/research`

A scan of all `docs/research/*.md` on `origin/optimal-noisy` finds zero
occurrences of `M_highP`, `P_res`, or `P_BAL`. Thus the residual-bound
ingredients have no merged source to check against. In addition, the target
note's opening status line includes the undefined phrase "`h = L` markers,
spread near-periodic/near-constant defect words" and its first `## Claim`
section is literally `... (shortened for brevity)`, confirming it is an
incomplete draft rather than a checkable note.

## 3. Independent recomputation of the cost and residual claims

**Cost.** The merged pair-meter evaluation cost is reproducible as above
(`m = 900 <= 999`, `O(m) = O(L)` per read, `O(nL)` over `n` reads). The target
note's claimed cost, however, is for a "length-ordered tournament over the
resulting family of proposers", not for a single meter evaluation. Neither the
family nor the tournament is defined, and no proof connects `M_highP(L) <= C*L`
to `O(nL)` tournament work.

**Residual.** Independent recomputation is not possible from the target's
definitions because none are given:

- `M_highP`, `P_res`, `P_BAL`, "residual measure", "pure-periodic marker
  pattern", "defect count per read", and the length-ordered tournament family
  are all undefined.
- The cited exponential-decay bound is unavailable: the only cited note exists
  nowhere on `origin/optimal-noisy`.
- The only available algebra is conditional: *assuming* `P_highP(L) <=
  exp(-Theta(L))` and `P_BAL(L) <= C1*L*epsilon^2` for fixed `epsilon`, one gets
  `P_res(L) <= C1*L*epsilon^2 + exp(-Theta(L)) = O(L)`. This does not establish
  either premise, and the conclusion is either vacuous (if probability) or
  undefined (if a measure/mass).
- Merged notes explicitly keep the HIGH-P balanced case and the relevant
  family/residual questions open; none provides an `O(L)` residual mass bound.

## 4. Target verifier: exact runs and code audit

Commands run from the target directory; exact results:

```text
$ python3 docs/research/verify_506_bal_pairmeter_highp_reduction.py
OK: BAL pair-meter HIGH-P reduction verifier passed
  checks: V1_structural_consistency V2_no_closure_marker V3_scope_lock V4_no_new_axiom
exit code: 0
(stderr empty)
```

```text
$ python3 docs/research/verify_506_bal_pairmeter_highp_reduction.py --mutate
exit code: 1
(stdout empty; stderr empty)
```

Code inspection:

- `[V1]` checks only that the substring `O(L)` appears in the note; `[V2]`
  checks literal `No M2 closure` / `No M2 closure claimed`; `[V3]` checks
  literal `epsilon = 1/20`; `[V4]` checks literal `no sorry/admit/new axiom`
  (case-insensitive). None checks a mathematical identity, a constant, a bound,
  a proof obligation, or whether the cited files exist.
- The `--mutate` branch runs `check(False, "...")` and immediately
  `sys.exit(1 if errors else 0)` before the error-printing block. Therefore it
  exits 1 unconditionally with no output and performs no mutation. It cannot
  catch any mathematical defect.
- The verifier hardcodes an absolute path into the external
  `blbalanced_bal_followup17_506` worktree, contains an unused `Fraction`
  import, and never reads the cited notes. Its exit code 0 is therefore only
  structural hygiene, not validation of the claims.
- The note's "Known dead ends" claim that `--mutate` exits 1 with
  `FAIL: [B] mutated bound` is false: that text does not exist in the verifier
  and the actual output is empty.

## 5. Verdict and rationale

**FAIL.** `M_highP(L) <= C*L` and `P_res = O(L)` are unstated-assumption claims
resting on undefined definitions and a missing cited note; the target's
`HIGH-P` description contradicts the merged HIGH-P definition and the merged
primitivity result for pure repetitions; the tournament `O(nL)` runtime claim
is unsupported; and the verifier's pass/`--mutate` behaviour is structural and
hardcoded. The only surviving factual items are the scope-lock marker, the
explicit no-M2-closure text, and the observed exit codes. Per the packet rule
for FAIL, this commit adds only this audit note and the independent verifier;
no repaired/self-contained packet is included.

## 6. Independent verifier

`python3 -I docs/research/verify_506_bal_pairmeter_highp_reduction_audit506.py`
(stdlib only, deterministic) exits 0 after running four blocks: `[A]` target and
cited-file presence/absence; `[B]` cross-checks of merged HIGH-P definitions and
absence of the residual vocabulary; `[C]` independent exact arithmetic for the
channel, HIGH-P parameters and meter cost; `[D]` target-verifier run behaviour
and audit-note structure/links. `--mutate` flips one check in every block and
exits 1. Run it together with `python3 scripts/check-research-docs.py`.

## Ledger

- **Question.** Independent audit of the uncommitted note
  `bal-pairmeter-highp-reduction-506.md` and its verifier (#506 M2, exactly
  `epsilon = 1/20`): do its claims `M_highP(L) <= C*L` and `P_res = O(L)`
  survive independent recomputation, and what are the exact verifier results?
- **Result.** **FAIL.** The two headline bounds are unstated-assumption
  judgements with undefined quantities; both cited source notes are absent
  from `origin/optimal-noisy`; "HIGH-P (pure-periodic) exclusion" contradicts
  the merged HIGH-P witness and Lemma BHP-2 (pure repetition `P^17` is
  non-primitive and outside `C_506`); the tournament `O(nL)` claim is
  unsupported. Target verifier normal run exits 0 (structural V1-V4 only);
  `--mutate` exits 1 with empty output due to a hardcoded `check(False, ...)`,
  not a mutation. Only the meter-evaluation cost `O(L)` per read / `O(nL)` is
  reproduced from merged audited results; it is not a residual or tournament
  bound.
- **Epistemic class.** [proved] literal no-M2-closure marker and observed
  verifier exit codes; [numerical] exact channel/parameter/cost arithmetic
  (`epsilon=1/20`, `rho=3307/3136`, `m=900`, `p_R=249`, `p_high=499`,
  `h/p=17`); [false] HIGH-P pure-periodic-exclusion description and the
  `FAIL: [B] mutated bound` output claim; [judgement] unproved BAL baseline
  and scope statements; [unstated-assumption] `M_highP`, `P_res`, `P_BAL`,
  exponential decay, residual measure and tournament runtime.
- **Assumptions.** Scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
  `origin/optimal-noisy` at `8915e1e12`; audit target read in place from the
  external `blbalanced_bal_followup17_506` worktree; no target file committed.
- **Evidence.** This audit note; independent verifier
  `verify_506_bal_pairmeter_highp_reduction_audit506.py` (OK and `--mutate`
  exit 1); target verifier runs recorded above; merged notes
  [bal-meter-506.md](bal-meter-506.md),
  [bal-meter-pair-506.md](bal-meter-pair-506.md),
  [highp-witness-506.md](highp-witness-506.md),
  [bal-highp-506.md](bal-highp-506.md),
  [balanced-highp-witness-506.md](balanced-highp-witness-506.md),
  [balanced-highp-period-506.md](balanced-highp-period-506.md),
  [balanced-highp-period2-506.md](balanced-highp-period2-506.md),
  [highp-contest-residual-506.md](highp-contest-residual-506.md),
  [m2-highp-followup-506.md](m2-highp-followup-506.md),
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); absence of
  the four cited files and of `M_highP`/`P_res`/`P_BAL` across
  `docs/research/*.md`; `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** Attempting to derive the residual bound from merged
  notes (no merged note defines the residual measure or its ingredients);
  treating HIGH-P as pure-periodic exclusion (contradicted by the primitive
  HIGH-P witness and non-primitivity of `P^17`); accepting the target
  verifier's exit-0/`--mutate` pair as mathematical evidence (both are
  substring/hardcoded checks).
- **Recommended next packet.** Locate or reconstruct the referenced
  `highp-pure-periodic-exclusion-506.md` and `bal-pairmeter-*` notes (or
  withdraw the references), define the residual measure/probability space and
  the `M_highP`/`P_BAL` quantities, and prove (or refute) the exponential
  pure-periodic decay for the actual HIGH-P regime; separately define the
  length-ordered tournament/proposer family and prove the claimed `O(nL)`
  worst-case runtime. Until then M2 remains open and no repair should be
  merged.
- **Branch and commit.** `research/506-s51-bal-followup17-audit-20261231`,
  based on `origin/optimal-noisy` at
  `8915e1e12a2dd5078d3d6ade153885ae18f19a9e`; local audit commit is the commit
  adding this audit note and verifier on this branch (also recorded in the
  session ledger).
