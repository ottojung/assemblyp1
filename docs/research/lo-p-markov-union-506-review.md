# Independent audit: lo-p-markov-union-506.md (LO-P over finite read spaces; Markov + union bound; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-25
**Audit target:** `docs/research/lo-p-markov-union-506.md` and
`docs/research/verify_506_lo_p_markov_union.py` at
`origin/research/506-s51-markovunion-20261225` commit
`3b39f7ecc7b7c4d9c9d910ccf1b449c01201fb67`.
**Auditor branch:** `research/506-s51-markovunionaudit-20261225` (based on the target,
which is based on `origin/optimal-noisy`; `origin/optimal-noisy` merged as base).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
exactly `epsilon = 1/20`; truths in `C_506(L)` of unknown length `h >= L >= 2`;
branching permitted; `n` iid uniform-start oriented reads of common length `L`;
estimator receives neither `h` nor `B`; target `N_A <= C N*(B, L, delta)`
uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`.

## Verdict

**PASS with repairs R-MU-1..R-MU-4 (all applied in place).** The note correctly
restates Theorem LO-P in finite read-space vocabulary and combines the two
kernel-checked shells (`AssemblyP1.LikelihoodRatioMarkov.lr_markov` and
`AssemblyP1.LengthOrderedErrorBound.error_le_sum`) with the Chernoff
completeness side (Lemma 2(b),(c) of
[length-ordered-tournament-506.md](length-ordered-tournament-506.md)). The
per-rival bounds (M),(C), the union bound (U),(UB), the constants
`Q = 2^(ceil(t)+10)`, soundness `<= delta/1024`, completeness target
`delta/(8k)`, second-half budget `< delta/4`, and sample size (N) are all
correct. The note does not claim milestone 2 or milestone 3 completion and
introduces no `axiom`/`sorry`/`admit`. Four small repairs were needed and
applied: an off-by-one wording in the candidate count (R-MU-1), a sub-pmf
citation mismatch (R-MU-2), ineffective mutation coverage in verifier block
`[A]` (R-MU-3), and a dead `or True` check (R-MU-4).

## Method

I re-derived every step from the cited merged statements (Lemma 1, Lemma 2(a)-(c),
Lemma TS, Theorem LO-P of
[length-ordered-tournament-506.md](length-ordered-tournament-506.md); the
`lr_markov`/`lr_markov_pi` and `error_le_sum` endpoints of
[lean-506-lr-markov-506.md](lean-506-lr-markov-506.md) and
[lean-506-lo-error-bound-506.md](lean-506-lo-error-bound-506.md)), not from the
note's prose. I reran the target verifier in normal and `--mutate` modes, checked
all arithmetic blocks `[A]`-`[G]` independently, and verified
`python3 scripts/check-research-docs.py`. I applied repairs in place and reran
both checks (normal: `OK: 1673 checks passed`; mutate: fails in all seven blocks).

## Item verdicts

### 1. Statement/proof correct and scoped — PASS with repairs R-MU-1, R-MU-2

* **Soundness (M).** Correct: for a rival `g'` with `|g'| >= |S|`, not a
  rotation of `S`, `Pr_{p^m}[g' -> S] <= 1/Q`. The proof uses only
  `sum q_{g'} <= 1`; the finite Markov inequality on the product space
  `Omega^m` applies because `q_{g'}^m` has mass `(sum q_{g'})^m <= 1`.
  Holds for non-members and multiples (ratio identically 0 or 1) and needs no
  class membership.
* **Completeness (C).** Correct: `Pr[not (S -> g)] <= sqrt(Q) BC^m` via
  Lemma 2(b) with `a = ln Q`, for `|g| <= |S|`, `g` not a rotation of `S`.
* **Union bound (U),(UB).** Correct: bad samples are covered by per-pair
  soundness events (longer-or-equal rivals) plus per-pair completeness events
  (shorter-or-equal non-equivalent rivals); `error_le_sum` supplies the
  finite `Finset` subset-sum inequality with nonnegative weights. At most
  `k - 1` rivals on each side, so the bound is `(k-1)/Q + sum_short sqrt(Q) BC^m`.
* **Theorem LO-P (finite).** Correct: first-half raw completeness at `B := h`
  with probability `>= 1 - delta/2`; second-half mass `< delta/4` via (M),(C)
  and (Hc); Lemma 1 gives output a rotation of `S`; total failure
  `< 3 delta/4 < delta`. Sample size (N)
  `n >= max(18 c N*(B,L,delta)+1, 72 N*(B,L,delta))` matches the cited
  first-half/second-half read budgets.
* **(Hc) and constants.** (Hc') follows by taking logs; the exact-phase
  constant `4*A/(t-2) <= 72` has supremum `68.0` as `t -> 3+` (`s = 4`,
  `k = 16`) and value `66.0` at `t = 3`, so `72` suffices. Verified.
* **R-MU-1 (wording).** Section 1 said "at most `k <= 16` candidates other
  than `S`'s class", implying up to `k + 1` candidates total, while the
  budget uses `k - 1` rivals and `k <= 16` total candidates (as in
  [length-ordered-tournament-506.md](length-ordered-tournament-506.md) §1).
  Repaired to "at most `k` candidates in total (`k <= 16`), including `S`'s
  class, hence at most `k - 1` other than `S`'s class".
* **R-MU-2 (citation).** The (M) proof cited `lr_markov_pi`, whose Lean
  statement requires `sum q = 1`, but read laws here may have mass `<= 1`.
  The bound only needs `sum q <= 1`, so it is `lr_markov` (single-read,
  sub-pmf) lifted to `Omega^m`. Repaired the proof text to say so and to
  record that the instantiation packet must bridge the sub-pmf case. The
  recommended next packet already targets this instantiation.
* **Scope.** The note stays inside milestone-3 support: no milestone 2/3
  completion claim, no `O(nL)` claim beyond the cited polynomial-time
  Theorem LO-P, no new noise rate. Section 5 lists the non-claims correctly.

### 2. Rerun verifier + `--mutate` — PASS after repair R-MU-3

* Normal mode: `OK: 1673 checks passed` (exit 0), matching the note.
* `--mutate` mode: originally failed in only 6 of 7 blocks (`[A]` never
  triggered with seed `20261225`, because the random trials rarely produced a
  mass above `1/(2Q)`). Repaired by adding one deterministic adversarial case
  to block `[A]` (mass `1/2` at `Q = 2`, mutated bound `1/4`), so `--mutate`
  now fails in all seven blocks `[A]`-`[G]` (281 failures total). Normal count
  unchanged at 1673.
* R-MU-4 (cosmetic): removed a dead `check(... or True, ...)` line in block
  `[E]` and kept the real supremum check; net check count unchanged.

### 3. Arithmetic checked — PASS

* `[C]`: `1/Q = 2^{-(ceil(t)+10)} <= 2^{-(t+10)} = delta/1024` for
  `t >= 3` (ceil(t) >= t). Verified for `t in [3, 60)`.
* `[D]`: `(k-1)(1/1024 + 1/(8k)) < 1/4` for `k = 2..16`; worst
  `k = 16` gives `0.1318...`. Verified.
* `[E]`: `4*((ceil(t)+10)/2 + log2(8k) + t)/(t-2) <= 72`; supremum
  `68.0` as `t -> 3+` (`s = 4`, `k = 16`); value `66.0` at `t = 3`.
  Verified.
* `[F]`: `(ceil(t)+10)/2 + log2(8k) + t <= 18 (t-2)` for `t in [3, 60)`,
  `k in {2, 16}`. Verified.
* `[G]`: second-half failure `(k-1)/Q + (k-1) delta/(8k) < delta/4` for
  `t = 3..10`, `k = 16`. Verified.
* `[A]`: single-read and 2-read product Markov inequality verified on random
  finite `Omega` with `sum q <= 1`.
* `[B]`: finite union bound verified on random weights/events.

### 4. No closure / milestone-2/3 claim — PASS

The note's Section 5 and Ledger explicitly state it is not a Lean proof, does
not modify any Lean module, does not claim milestone 2 or 3 completion, does not
claim the fast `O(nL)` version, and introduces no `axiom`/`sorry`/`admit`.
Epistemic classes are labelled correctly (`[proved]` at note level from cited
audited lemmas; `[numerical]` for constant checks; the finite instantiation as a
kernel-checked Lean theorem remains future work). No overclaim found.

## Repairs applied

* **R-MU-1** (`docs/research/lo-p-markov-union-506.md` §1): candidate-count
  wording off by one (`k <= 16` total, not `k` other than `S`'s class).
* **R-MU-2** (`docs/research/lo-p-markov-union-506.md` §2 (M) proof):
  citation corrected from `lr_markov_pi` (requires `sum q = 1`) to `lr_markov`
  lifted to `Omega^m` (needs only `sum q <= 1`), with a note that the
  instantiation packet must bridge the sub-pmf case.
* **R-MU-3** (`docs/research/verify_506_lo_p_markov_union.py` block `[A]`):
  added a deterministic adversarial case so `--mutate` fails in block `[A]`.
* **R-MU-4** (`docs/research/verify_506_lo_p_markov_union.py` block `[E]`):
  removed a dead `or True` check; real supremum check retained.

## Ledger

* **Question:** Independently audit the LO-P over finite read spaces note (Markov
  + union bound) for #506 milestone-3 support: statement/proof correctness and
  scope, verifier rerun (normal + `--mutate`), arithmetic, and absence of
  milestone-closure claims.
* **Result:** PASS with repairs R-MU-1..R-MU-4 applied. Note and verifier are
  correct and in scope; verifier prints `OK: 1673 checks passed` and `--mutate`
  now fails in all seven blocks.
* **Epistemic class:** `[proved]` at note level from the cited audited lemmas
  (Lemma 1, Lemma 2(a)-(c), Theorem LO-P of
  [length-ordered-tournament-506.md](length-ordered-tournament-506.md));
  `[numerical]` for the constant checks in the verifier; the finite
  instantiation as a kernel-checked Lean theorem remains future work.
* **Assumptions:** finite sample space; read laws nonnegative with mass `<= 1`
  (true law mass `1`); `delta in (0, 1/8]`; `k <= 16`; first-half
  raw-completeness as in Theorem LO-P; (Hc) for each short rival.
* **Evidence:** verifier `OK: 1673 checks passed`; `--mutate` fails in all
  blocks (281 failures); `python3 scripts/check-research-docs.py` passes;
  re-derivation against cited notes.
* **Failed approaches:** None new; the packet only restates and audits. (The
  one ineffective mutation in block `[A]` was a verifier weakness, repaired.)
* **Recommended next packet:** Instantiate `lr_markov` (sub-pmf case) and
  `error_le_sum` with the project read-law types (`tupleLikelihood`/`IsPmf`
  and the noisy read law) to obtain a kernel-checked LO-P finite theorem;
  then Lemma PC (periodic window counts).
* **Branch/commit:** `research/506-s51-markovunionaudit-20261225` (commit
  recorded by git).

Overall for merge into `optimal-noisy`: **PASS with repairs R-MU-1..R-MU-4 applied**
