# Independent audit of `x10-o4-ho-506.md`: the `10`-mer higher-order tag and the pe16 branch in the selector (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **independent audit; PASS with repairs R-O4H-1--R-O4H-9**
(applied on this audit branch; the repaired note is unaudited). O4 stays
**OPEN**, E22 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf is
upgraded and milestone 2 is not complete. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered.

Session 50, 2026-12-20, branch `research/506-s50-o4hoaudit-20261220`, based
on `origin/research/506-s50-o4ho-20261220` at `df6c659b` (signed target
commit) with `origin/optimal-noisy` (`91d81ce6`) merged first (it is an
ancestor of the target). I did not write the audited note and I did not reuse
its verifier code: my verifier is

[verify_506_x10_o4_ho_audit.py](verify_506_x10_o4_ho_audit.py)

(standard library only, exact integers and `Fraction`s, written from the
definitions; `--long` adds the quaternary `p = 12` census and the `p = 10`
one-defect grouping; `--mutations` adds statement-level note mutations and
semantic mutations).

Audit target: [x10-o4-ho-506.md](x10-o4-ho-506.md) at
`origin/research/506-s50-o4ho-20261220` (`df6c659b`), companion verifier
[verify_506_x10_o4_ho.py](verify_506_x10_o4_ho.py), and the O4/E22 entries of
[m2-gap-map-506.md](m2-gap-map-506.md).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506;
milestone 2; exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length
`L`; the estimator gets neither `h` nor `B`; `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Every claim of the Result section | **PASS with repairs R-O4H-1, R-O4H-4, R-O4H-5, R-O4H-6, R-O4H-8**. Every bullet is checked against its proof and imports below. The substantive failure is Theorem 2.3: it is **false as stated** (an exact counterexample at `p = 10`, `M = 21`) and is narrowed to the part the proof gives (R-O4H-1). Theorem 2.4's proof reason for distinctness is wrong at `delta = p/2` (the conclusion is true; R-O4H-2). Theorem 2.7's negative clause overstates what follows for a predicate that reads `[g]` (R-O4H-4). `check_24` lacked `n >= L` and the front-end gate in its caps (R-O4H-5). The census table's `classes` column is a group count (R-O4H-6). Proposition 3.5's "all multiplicities at least 201" is narrowed (R-O4H-8). The remaining claims pass. |
| 2 | Theorems 2.4, 2.5: `10`-mer rigidity as a closure is refuted | **PASS with repairs R-O4H-2, R-O4H-3**. My own construction code reproduces every claim at `(p, delta, y) = (30,10,20)`, `(40,10,20)`, `(40,12,26)`, at the `delta = p/2` instances `(40,20,30)` and `(60,30,40)`, and at the Theorem 2.5 instances (`p = 60`, `Lambda = {15,100,133,777}`, and `p = 60`, `delta = 30`, `Lambda = {7,23,49,101}`): equal `D_9`, `D_10`, counts and all labelled pair counts at the prescribed lags, `D_p = 2`, one-defect profiles with minimal majority, distinct classes. The refutation of `RIG10` for `p >= 30` is real. The `delta = p/2` case shows the stated reason `2 delta = 20 != 0 mod p` is false, though `[S] != [g]` still holds. Theorem 2.5's proof did not ensure `L > max(Lambda)` (R-O4H-3). |
| 3 | The `p = 17` pair as a `RIG10` refutation | **PASS**. The pair `V = 00000010001000001`, `C = 00000010000010001` is an anagram pair, primitive, in distinct classes, with equal `10`-window multisets. The child check at `L = 17 * 289` gives **different** `10`-window multisets (children still anagrams, `D_p = 2`), so the pair does not lift; the note records this and does not use it as a `RIG10` refutation. The defect windows of `y = 0` cover all of `Z_17`, so every marker is seen by a defect window. |
| 4 | The `9`-window multiplicity argument | **PASS**. The audited `p = 16` collision of [x10-o4-np1-506.md](x10-o4-np1-506.md) Section 6.2 is exact: `C = 0000001000001001`, `V = 0000001001000001` are primitive, in distinct classes, with equal counts and equal cyclic `9`-window multisets (their `10`-window multisets differ). The target uses it only as a limitation of the rigidity route, never as a premise for a closure. |
| 5 | Pair-only separation | **PASS**. I reproduce the [x10-o4-slice-506.md](x10-o4-slice-506.md) Theorem 5.1 collision at `L = 2000` (`C` at `P = {0,100,400,600}`, `G` at `P+50`; `P' = {0,200,500,600}`): equal `D_9`, `D_10`, counts and **every** labelled pair count at **every** lag `1 <= d < L`, primitive, distinct classes; the pair formulas of the proof (with R-O4SL-1 in force) hold literally; the words are not `R1mult` (`A^8` has non-loop out-multiplicity `8`), have no unique `9`-mer, no multiplicity `1,2,3`, are not pair-equivalent to their reversals, are not `H_ACAG^bal`, and are not `NP1-home` at any divisor `q <= sqrt(L/ln L)`, hence lie in `RES \ H_R1` at `L = 2000`. At `L = 1000` the statistics equality also reproduces. The target uses it only as a refutation. |
| 6 | Profile tag `23` | **PASS**. The note cites `RIG(L)` in its repaired form: "(I-RIG) profile rigidity `RIG(L)` is the exact tag-23 interface clause and is **REFUTED** at `L = 2000`", with the review at R-O4NP-1--9. That is the repaired statement of [x10-o4-np1-506-review.md](x10-o4-np1-506-review.md) (R-O4NP-1 narrowed `(P-sound)` to the selector interface clause). I re-check the pinned `RIG` child pair at `L = 2000`: equal `9`-mer spectra, equal counts, `D_16 = 2` on both, one-defect profiles with majority `C16`/`V16` of minimal period `16`, distinct classes, different `10`-mer multisets. Tag `23` stays unaudited (R-O4NP-9) and is not reused as certified. |
| 7 | Theorem 2.7: the composite branch as a tag-level certificate | **PASS with repair R-O4H-4**. The positive clause is the audited tag-22 slice clause (`E(T_S) <= 1`). The negative clause is true for predicates of the listed statistics, but the proof's sentence "any deterministic acceptance predicate gives them the same verdict" is false for `check_24` itself, whose step 5 reads `[g]`; the theorem is narrowed and the uniqueness argument for `check_24` added. The conclusion "not certified at the selector interface" stands. The selector composition of Part II uses the branch-output clauses of Definition P, not a tag-level certificate. |
| 8 | Scope | **PASS**. O4 and E22 stay **OPEN** (tree line and E22 entry unchanged), `(Info-Upper)` stays a **conjecture**, no leaf is upgraded, milestone 2 is not claimed complete, no merged statement is contradicted (the note agrees with `R-O4NP`/`R-O4SL`/`R-O4D` repaired forms), exactly `eps = 1/20` appears, there is no `axiom`, `sorry` or `admit`, and no claim removed by an earlier audit is reintroduced (the general `10`-mer clause, the `M = O(1)` claim, the `Psi_U` route and the `(MI)`/`(D1)` constants are absent). The `Hence N_A <= ...` sentence is the same convention as the audited (I-CUR)/Theorem 8.1: it is the constant on the proved-correct set, not a bound on the supremum over all truths, and the note does not claim the target `T`. |
| 9 | The verifier | **PASS with repair R-O4H-7**. Rerun: `25497` (default, `71` s here), `25470` (`--mutations`), `25498` (`--long`, `160` s), `25471` (both), about `350` MB peak; all four pinned counts reproduce and are asserted. Every block failure is fatal. Defects: `[I]` is a list of substring pins, not exact parsing; `--mutations` silently skips block `[A]`; the "eleven real semantic mutations" are a mix of semantic and constant-level checks and no base case is asserted; several checks are vacuous (`eq(1, 1, ...)`, `eq(8, 8, ...)`, `check(48001 >= 1, ...)`); the pinned-count assertion runs after `OK` is printed. Twelve statement-level note mutations survive its pins and are caught by my exact parser. |
| 10 | The gap-map update | **PASS with repair R-O4H-9**. The author's O4 paragraph is labelled **unaudited**, cites the note, keeps O4 and E22 **OPEN** and upgrades no label. It is corrected where its summary was wrong (Theorem 2.3, mutation description, `(P-sound)` for `B > L`), and this audit appends its own paragraph and `AUDIT-STATUS` below it. |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4H-1-R-O4H-9 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

## 1. What I read, what I imported, what I re-derived

I read the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), the O4 and
E22 entries of [m2-gap-map-506.md](m2-gap-map-506.md), the target note and its
verifier, and the merged sources it cites:
[x10-o4-np1-506.md](x10-o4-np1-506.md) with its
[review](x10-o4-np1-506-review.md) (R-O4NP-1--9 in force),
[x10-o4-slice-506.md](x10-o4-slice-506.md) with its
[review](x10-o4-slice-506-review.md) (R-O4SL-1--7 in force),
[x10-o4-dec-506.md](x10-o4-dec-506.md) with its
[review](x10-o4-dec-506-review.md) (R-O4D-1--7 in force),
[x10-decoder-506.md](x10-decoder-506.md) Sections 6.2 and 7,
[composition3-promise-506.md](composition3-promise-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md),
[x10-anchor-506.md](x10-anchor-506.md) with its
[audit](x10-anchor-audit-506.md),
[x10-pe16-506.md](x10-pe16-506.md) with its
[audit](x10-pe16-audit-506.md) and
[reaudit](x10-pe16-reaudit-506.md), and
[x10-np1-506.md](x10-np1-506.md) for `NP1-home` and the `RIG` refutation.
I re-derived every new statement of the target from the read law and the
quoted imports; no unaudited statement is used as a premise in my checking.
My verifier is a fresh implementation (string-coded words, `Counter`
multisets, FKM necklace generation for the censuses, my own `atanh` rational
`ln` brackets, a delimiter-based exact statement parser); it shares no code
with the target's.

## 2. The Result section, claim by claim

Labels: **P** proved in the note from audited imports (checked here against
its proof), **IA** imported audited (checked at its scope), **CE** computed
exact (reproduced), **R** refuted/narrowed.

| Result bullet | Verdict | Detail |
|---|---|---|
| The classification (Section 2.1) | **IA** | `C(T)` is the Euler-circuit class set of `G10(T)` and `|C(T)| <= t_w prod (d_v-1)! <= E! 2^E` is slice Lemma 4.1, audited (R-O4SL in force); `E <= 1` gives one class (Theorem 3.4 there, R-O4SL-4). |
| The multiplicity decomposition (Lemma 2.1) | **P** | Checked literally on my own grid of `4944` one-defect cases (different `p, M, k` from the target's) and the inference on an explicit colliding pair with `M > 2k`. |
| Rigidity below the window length (Theorem 2.2) | **P** | Checked exhaustively with FKM necklaces for binary `k = 3,4,5` and ternary `k = 3,4` at `p <= k`; the marker swap at `p = 2k+2` shows the range is sharp. The proof is correct. |
| One-defect rigidity at `p <= 10` (Theorem 2.3) | **R** (R-O4H-1) | **False as stated.** At `p = 10`, `M = 21`, `U = A^9 C`, `S = U^21` with position `0` changed to `C` and `g = U^21` with position `8` changed to `C`: both are primitive one-defect words with majority `U` of minimal period `10`, equal counts and equal `10`-window multisets, but `[S] != [g]` (the defect residues are `0` and `8`). The proof's count identity pins the letters, not the residues. Narrowed to the partial statement; no group with two classes at `M = 21` was found for `p <= 9` in binary (and none for ternary at `p <= 5`), which is evidence only. |
| First obstruction (Theorem 2.4) | **P** with R-O4H-2 | All structural claims reproduce at four parameter sets, including `delta = p/2`. The proof's distinctness reason is false at `delta = p/2` (backgrounds are one class there, e.g. `p = 40`, `delta = 20`), but the children are distinct by the unique-`T` argument. |
| Second obstruction (Theorem 2.5) | **P** with R-O4H-3 | Two exact instances reproduce, including `delta = p/2`; the choice inequalities for `delta` and `y` hold. The proof's `p > 8|Lambda| + 50` does not give `L > max(Lambda)`; choosing `p > max(8|Lambda| + 50, max(Lambda))` repairs it (verified at `p = 101`, `Lambda = {10^6}`). |
| The tag (Theorems 2.6, 2.7) | **P** with R-O4H-4, R-O4H-5 | Theorem 2.6's `O(nL)` needs the added `n >= L` cap and front-end gate; Theorem 2.7 is narrowed as in Section 4.3. |
| The composite branch (Definition 3.1) | **P** | The three stages and the certificate type are exactly the pe16 branch plus `Psi_long`; the filter is the branch's ABSTAIN filter (R-A4/R-B2 in force), not a change of `VERIFY_u`. |
| Promise-certified for every `B >= L` (Theorems 3.2, 3.3) | **P** | The constants check: `2^210/5 >= 1.575 x 10^12 >= 2^200`, `10^18 >= 5 * 3.15 x 10^11`, `10^18 >= 3 * 2^29 * 10^8`, and the error sums `2^-(u+1) <= 2^-u`, `3 * 2^-(u+2) <= 2^-u`. Lemma 3.1's `B`-transfer is correct (`H_q subset {|S|=L}`, `N*` monotone in `B`). |
| Selector composition (Theorem 3.4) | **P** | `k = 8`, `2^4 >= 9`, `9 * 2^-(ti+4) <= 2^-ti <= delta`, `125 * 2^210 <= 2^4148`, `125 * 10^18 <= 2^4148`, and the gate domination are exact. The `N_A` sentence is the (I-CUR) convention (item 8 above). |

## 3. The Ledger, row by row

| Ledger row | Verdict | Detail |
|---|---|---|
| Question | PASS | It is the O4/E22 question at exactly `eps = 1/20`, with the scope lock, the slice `B = L`, and the two routes. |
| Result | PASS with R-O4H-1 | It summarizes the actual content after the narrowing; "one-defect rigidity for `p <= 10`" is now "a partial one-defect rigidity ... (its unconditional form is refuted)". |
| Epistemic class | PASS | "Analytical research note with exact finite verification ... not Lean-checked; unaudited" is accurate; this audit does not change it (the repaired note is still unaudited). |
| Assumptions | PASS | Exactly `eps = 1/20`; the #506 scope lock; the slice; `L >= 2000` for the `NP1-home` piece; `u >= 3`; Definition P/V; the imports at their audited scopes with the reviews' repairs in force. |
| Evidence | PASS with R-O4H-6, R-O4H-7 | Sections 2-3 are the proofs; the census table is exact after the `groups` relabelling; the verifier's computed blocks are exact, its text pins are substring pins. |
| Failed approaches | PASS | The six recorded refutations are real; none is used as a closure. |
| Recommended next packet | PASS | It names the next steps (higher-order statistics for `RES \\ H_R1`, exact read-side classification, `B > L`). |
| Branch and commit | PASS | The branch is correct and based on `origin/optimal-noisy` (`91d81ce6`, which is the target's parent). |

## 4. The mathematical audit

### 4.1 Theorem 2.3 is false (R-O4H-1)

`p = 10`, `M = 21`, `L = 210`, `U = A^9 C`. `S` is `U^21` with position `0`
changed `A -> C`; `g` is `U^21` with position `8` changed `A -> C`. Exactly:

* `S` and `g` are primitive (`min period 210`), with `D_10` equal and letter
  counts equal;
* the folded majority of both is `U`, of minimal period `10`;
* both have exactly one defect, so `D_p = 2`;
* the defect residues are `0` and `8`, so `[S] != [g]`.

The proof's last step reads `e_{d'} - e_{c'} = e_{a'} - e_{V_{c_0'}}` and
concludes `c' = c_0'`; but `c'` and `c_0'` are the *background letters* at
the defects, not the residues, and `A` occurs nine times in `U`. The statement
is narrowed as in the dated repair note; the part up to `[C] = [V]` and the
letter identities is kept.

### 4.2 Theorems 2.4 and 2.5 (items 2, 3, 4)

The isolated-marker construction is checked exactly (backgrounds primitive
and anagrams, equal `W_9`/`W_10`, children one-defect with `D_p = 2`, equal
`D_9`/`D_10`, equal counts, distinct classes, `p <= H_max` by rational `ln`
brackets). At `delta = p/2` the backgrounds are one rotation class, which
refutes the sentence `2 delta = 20 != 0 mod p` but not the theorem. The
`p = 17` pair is a real background collision and its child lift genuinely
fails; the note does not use it as a `RIG10` refutation. The `p = 16`
collision is the audited one and is used only as a limitation.

### 4.3 Theorem 2.7 (item 7, R-O4H-4)

The collision of Theorem 2.5 at `p = 60` (with `Lambda = {15,100,133,777}`)
has `S in NP1-home` (`L = 216000 >= 2000`, `p | L`, `2p <= L`,
`p <= H_max`), `g` not a rotation of `S`, and identical `D_9`, `D_10`,
counts and `N_lambda`. Both `[S]` and `[g]` are Euler circuits of `G10(T_S)`
and both match the same pair-count vector `Q`. Hence:

* a predicate that is a function of those statistics alone cannot be both
  sound and complete at `S`;
* `check_24` itself cannot be complete at `S` either: its step 5 asks for a
  *unique* matching class, and there are at least two.

The original proof's "any deterministic acceptance predicate" sentence is
false for the second case (the check reads `[g]`); the theorem is narrowed and
the uniqueness argument added.

### 4.4 The verifier (item 9, R-O4H-7)

The four modes reproduce exactly (`25497/25470/25498/25471`), peak about
`350` MB, and the counts are pinned and asserted. `check` raises, so every
block failure is fatal. Defects, all recorded rather than hidden:

* `[I]` is `pin in text` on the normalized note (substring), not exact
  parsing; my exact parser catches `12` statement-level mutations that
  survive its ten pins (Theorem 2.2 and 2.4-3.4 statements, `n` constants,
  `s`, `M > 2k`, the scope line, the noise sentence, the `p = 17` pair).
* `--mutations` runs neither `block_A` nor `block_I`; the pinned count
  `25470` reflects that. The note does not say so.
* The `11` "semantic" mutations are `7` semantic mutations of a base
  computation or pair and `4` arithmetic/pin checks; the docstring and Section 6 [J]
  say "eleven real semantic mutations ... base cases asserted not to be",
  but there is no base-case assertion.
* `eq(1, 1, ...)`, `eq(8, 8, ...)`, `eq(2*10, 20, ...)` and
  `check(48001 >= 1, ...)` are true by construction.
* `main` prints `OK` before asserting the pinned count; the exit code is
  still nonzero on a mismatch.

None of these makes a false mathematical claim by itself, but the exact
parsing and statement-level mutation coverage required by the packet are
supplied by my verifier, not by the author's.

### 4.5 The gap map (item 10, R-O4H-9)

The O4 tree line keeps `X10'` decoder remainder `[OPEN] (E22)`, and `ENTRY
E22` keeps `LABEL: OPEN` with its audited status quote. The author's new
paragraph is labelled **unaudited**, keeps O4 and E22 **OPEN** and upgrades
nothing. Its `25497/25470/25498/25471` counts and `350` MB reproduce here
(default runtime `71` s on this machine, not `100`); the "11 of 11 semantic"
phrase is corrected. This audit appends its own paragraph and `AUDIT-STATUS`;
the labels are unchanged.

## 5. Repairs applied

* **R-O4H-1.** Theorem 2.3 is false as stated; narrowed to the partial
  rigidity (equal `10`-window multisets, one background class, equal defect
  letters and background letters at the defects; `[g] = [S]` only when that
  letter is unique). The Result bullet, Section 2.5, Section 4, Honesty and
  the Ledger are updated; a dated repair note is in the note. Counterexample:
  `p = 10`, `M = 21`, defect residues `0` vs `8`.
* **R-O4H-2.** Theorem 2.4's proof: the distinctness sentence
  `2 delta = 20 != 0 mod p` is replaced by the unique-`T` argument (it is
  false at `delta = p/2`, where the backgrounds are one class).
* **R-O4H-3.** Theorem 2.5's proof: choose
  `p > max(8|Lambda| + 50, max(Lambda))` so that `L = p^3 > max(Lambda)`.
* **R-O4H-4.** Theorem 2.7: the negative clause is narrowed to predicates of
  the listed statistics, and the uniqueness argument for `check_24` is added;
  the citation of Theorem 2.4 there is dropped.
* **R-O4H-5.** `check_24` (Definition 2.5): add `n >= L` to the caps and the
  `(I-FE)` gate at exponent `u+1`, as in `check_23`, so that the `O(nL)` proof
  is valid.
* **R-O4H-6.** Section 2.7: the table column `classes` is really the number
  of distinct `10`-window multisets (`groups`); the number of primitive
  classes is `groups + collisions` (`7710` at `p = 17`).
* **R-O4H-7.** The author verifier's `[I]` substring pins, the mutation-mode
  block skipping, the overstated mutation description and the vacuous pins
  are recorded; exact parsing and statement-level mutations are in
  [verify_506_x10_o4_ho_audit.py](verify_506_x10_o4_ho_audit.py).
* **R-O4H-8.** Proposition 3.5: "all multiplicities at least `201`" is
  narrowed to "the nonzero multiplicities are `3799` and `201`" (two letters
  have multiplicity `0`).
* **R-O4H-9.** The gap-map O4 paragraph: "one-defect `10`-mer rigidity" ->
  "a partial ... (its unconditional form is refuted, R-O4H-1)", "`11` of
  `11` semantic mutations" -> "`11` mutation checks (a mix of semantic and
  constant-level)", and "the full `(P-sound)` for `B > L` is O5's" -> "the
  slice half of the full `(P-sound)` for `B > L` (E22 item 4) is O5's".

## 6. Limits of this audit

I did not Lean-check anything (the note is not Lean-checked). The
probabilistic statements are checked as proofs plus exact finite instances;
the general statements rest on the audited imports at their scopes. The
`RIG10` refutation is proved for every `p >= 30` by the construction, and the
finite instances are exact. The `p <= 9` part of Theorem 2.3 is checked at
`M = 21` only (evidence, not a proof). The slice collision's `RES \ H_R1`
membership is checked at `L = 2000` from the recorded definitions, not for
every `L`. The selector's `X10'` remainder stays open, and no lower bound or
milestone completion is claimed. My verifier's figures: `186624` checks
default (about `16` s, about `25` MB), `248996` with `--long` (about `23` s),
`183778` with `--mutations` (about `15` s), `246150` with both (about `20` s), all
under `1.5` GB.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4H-1-R-O4H-9 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.
