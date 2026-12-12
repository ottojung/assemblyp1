# Independent re-audit of the repaired `B = L` anchor-alignment note (#506, milestone 2, `X10'` at `L >= 400`)

Status: **independent re-audit**, not the author's note. Session 49,
2026-12-12, branch `research/506-s49-anchreaudit-20261212`, based on
`origin/optimal-noisy` at `0073cf0d` (the newest tip at the time of this
re-audit). Re-audited packet: `docs/research/full-read-bl-anchor-506.md` and
`docs/research/verify_506_full_read_bl_anchor.py` at `d294d13` of
`origin/research/506-s49-anchfix-20261212`, read out of the object store.
First audit re-read: `docs/research/full-read-bl-anchor-audit-506.md` at
`2ad6943d` of `origin/research/506-s49-anchaudit-20261212`, together with its
companion verifier. The audited branches were not edited. Exactly
`epsilon = 1/20` symmetric substitution; no other noise rate is considered.
No Lean, no manuscript or slide change, no merge, no GitHub post. This
re-audit does not complete milestone 2, does not discharge `X10'`, and
claims no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Context read on `origin/optimal-noisy` at `0073cf0d` at their accepted
statements: the `B = L` decoder, pair-list, repair and `(H-List)` gaps notes
with their audits, [composition3-promise-506.md](composition3-promise-506.md)
with its audit, and
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
its audit (definitions of `C_506`, `H_10`, `H_V`, `H_ACAG^bal`,
`NP1-home`, Definition P and Definition V). The repaired note itself is at
`d294d13`, not merged into `optimal-noisy`.

Companion finite check:
[`verify_506_full_read_bl_anchor_reaudit.py`](verify_506_full_read_bl_anchor_reaudit.py)
(standard library only; exact `Fraction`/integer arithmetic; no Monte Carlo;
no floating point in any decision; it does not import the audited verifier).

Labels: **proved** (argument written here or in the source as noted),
**imported** (proved in an audited note named), **verified finite** (exact
bounded computation, evidence only), **open**, **conjecture** (labelled,
unproved).

## 0. Verdicts

| # | Claim | Verdict |
|---|---|---|
| 1a | Existence-based admission, anchor found without the truth, discovery `O(L^2)` absorbed in `O(nL)` | **PASS** |
| 1b | Density `>= 0.7` at `L = 400` including the primitivity loss | **PASS** |
| 1c | Margin exponent `gap^2/8`, integer `u = ceil(t)+45`, rational threshold `14000 L(u+14)`, `C0 = 3 x 10^13` | **PASS** |
| 2a | Corollary V.1: slice `(P-sound)` of the tag-11 branch at `C_0 = 3 x 10^13` | **PASS** |
| 2b | Full `(P-sound)` for `B > L` stated open; verifier acceptance not called soundness | **PASS** |
| 3a | `OPEN_{O(nL)} = H_10 \ COVER_{O(nL)}` is well named as the `O(nL)`-covered complement | **PASS with a naming caveat** (the `(P-sound)` dimension is still open on `COVER`) |
| 3b | `OPEN_{O(nL)} = A_dag u SUPERLIN u RES` | **FAIL as stated**; a cover holds, the equality does not (concrete witness below) |
| 3c | Every row placed in the right part | **FAIL for `A_dag`** (it overlaps `COVER`); no disjointness is proved for `SUPERLIN` either |
| 4a | Nothing open is called proved | **PASS** |
| 4b | Audited verifier runs and is exact | **PASS** (coverage gap: it does not test the decomposition equality) |
| 4c | Merge safety into the newest `optimal-noisy`; no merge commits in the range | **PASS** |

Summary: the four repairs of the first audit are correct, and Corollary V.1
is a valid slice `(P-sound)` statement about the branch (not about the
verifier). The one substantive remaining error is the asserted set equality
in §5.2: `OPEN_{O(nL)}` is contained in, but not equal to,
`A_dag u SUPERLIN u RES`, because `A_dag` intersects `H_V` (and hence
`COVER_{O(nL)}`). The audited verifier is exact but does not exercise that
identity.

## 1. The repairs of the first audit

### 1.1 Existence-based admission and discovery -- PASS

`A_dag(L)` is now defined by *existence* of a unique cyclic 9-mer `a` with
`W(a) <= 1/20`; the decoder picks the lexicographically least admitted
witness. This removes the invalid least-unique monotonicity step of the
first version: `W` is not monotone in lexicographic order, and the first
audit's `L = 400` witness has `W(W_0) ~ 4.79 x 10^-6` while the least unique
9-mer has `W ~ 0.4839 > 1/20` but some unique 9-mer has `W ~ 2.33 x 10^-7`.
The witness is primitive and is rechecked exactly in my companion script.
The class definition is order-free; the ordering is only the decoder's
choice of witness, so Propositions F, U, N, R, E and Theorem A are unaffected
by the change (any admitted unique anchor supports the per-read analysis).

Discovery without the truth: the exact cyclic 9-mer counts are known on the
spectrum-good event, `W(a)` is a sum over the multiset of cyclic windows and
therefore depends only on those counts, at most `L` 9-mers have count one,
and each `W` costs `O(L)`. Total `O(L^2)`. At the threshold
`n >= 14000 L(u+14)` with `u >= 3`, `L >= 400`, one has
`n >= 14000*17 L = 238000 L`, hence `nL >= 238000 L^2`: the selection is
absorbed. **PASS.**

### 1.2 Density at `L = 400` with the primitivity loss -- PASS

Let `W_0` be the window at position 0 of a uniform length-400 word.

1. `P[W_0 not unique] <= L/4^9`: union over the other `L-1` windows, each
   equal to `W_0` with probability `4^-9`.
2. "Close" means Hamming distance `<= 2`. For `j != 0` the comparison graph
   `{(i, i+j mod L) : i = 0..8}` is a forest (checked for every `j` at
   `L = 400`), so the nine agreement indicators are independent
   `Bernoulli(1/4)`, and
   `P[close] = P[Bin(9,1/4) >= 7] = 11/8192` exactly (rechecked here by
   exhaustive enumeration over all `4^9` partners, not by the binomial
   formula alone).
3. If `W_0` is unique and at most one other window is close, then
   `W(W_0) <= 1/60 + (L-2)/60^3 = 0.01851... <= 1/20` at `L = 400`.
   Hence on the uniqueness event, failure implies at least two close
   windows, and Markov gives
   `P[fail and W_0 unique] <= E[#close]/2 = (L-1) q3/2`.
4. A non-primitive length-400 word has a proper period `d | 400`,
   `d <= 200`, so `P[not primitive] <= sum_{d|400, d<400} 4^d/4^400 <
   4^-190` (the sum is below `4^-199`; `4^-190` is a safe overestimate).

Therefore, by the union bound,
`P[primitive and in A_dag(400)] >= 1 - L/4^9 - L q3/2 - 4^-190 =
0.729919... - 4^-190 >= 0.7`. On the good event `W_0` itself is an admitted
unique anchor, so existence-based admission is exactly what the Markov
argument proves. **PASS** (proved, not merely verified finite).

### 1.3 Margins, integer exponent, threshold, `C0` -- PASS

- **Margins.** For `m_j = C_j - max_ell W_{j,ell}` the verifier asks
  `m_j >= n gap/2`. For each wrong letter the mean of `C_j - W_{j,ell}` is at
  least `gap`; Hoeffding for `{-1,0,1}` increments (range 2) with deviation
  `gap/2` gives `exp(-2n(gap/2)^2/4) = exp(-n gap^2/8)`. Union over at most
  three wrong letters and `L` positions:
  `P[some margin fails] <= 3L exp(-n gap^2/8)`. At the threshold the slope is
  `14000*400*gap^2/8 = 162514.4... >= 160000`, and
  `3L <= 3*4^9 < e^14`, so the union is at most `2^{-(u+2)}` for `u >= 3`
  (exact check). The vote union uses `gap^2/2` with slope
  `650057.4... >= 650000` and is also at most `2^{-(u+2)}`.
- **Integer exponent.** `u = ceil(t)+45` is an integer, `t >= 3`, and
  `u+14 <= t+60`. Also `17(t+ln L) >= t+60` because
  `16t + 17 ln L - 60 >= 73` for `t >= 3`, `ln L > 5`.
- **Threshold.** `14000 L(u+14)` is rational and avoids comparing with
  `ln L`. It dominates the spectrum front end at exponent `u+1` because
  `ln L <= 13` for `L <= 4^9` (`u+14 >= u+1+ln L`).
- **`C0`.** `3 x 10^13 N* >= 3 x 10^5 L(t+ln L)` (yardstick lower bound) and
  `3 x 10^5 >= 14000*17 = 238000`, so the threshold is reached; and
  `2^-u <= delta/2^45 <= delta/(3 x 10^13)` because `2^45 >= 3 x 10^13`.
  `C0 = 3 x 10^13` is valid and conservative (as the first audit noted,
  `10^13` already suffices at `L >= 400`); conservatism is not an error.

**PASS.**

## 2. Corollary V.1 and the tag-11 status

Corollary V.1 states: on the slice `B = L`, for every integer `u >= 3`, every
primitive `S` of length `L`, and every `n >= 3 x 10^13 N*(L,L,2^-u)`,
`Pr[out returns a verified (g,C) with g not a rotation of S] <= 2^-u`.

- At `B = L` and `S in C_506` one has `h >= L` and `h <= B = L`, hence
  `h = L`; the singleton own-length fibre is automatic for primitive `S`
  (imported yardstick), so the slice is exactly `|S| = L`.
- A verified wrong output is a wrong **non-default** output: `A^L` is not
  certified at `L >= 400` (`A^9` occurs `L-8` times, not once), and the
  `L`-cap rejects every certificate outside `400 <= L <= 4^9`.
- Theorem A's slice-soundness (with exponent `u`) bounds that probability by
  `2^-u` once `n >= 14000 L(u+14)`.
- `3 x 10^13 N* >= 3 x 10^5 L(u+ln L) >= 14000 L(u+14)` because `ln L > 5`
  (the difference is `286000u + 1304000 > 0`).

**PASS.** This is a property of the anchor branch, not a soundness property
of `VERIFY_u`: Theorem V and §4 say explicitly that verifier acceptance is
not soundness (Definition V assumes none), and full `(P-sound)` for truths
`|S| > L` is stated as **open**. The note does not claim otherwise.

## 3. The open-class decomposition -- FAIL as stated

### 3.1 The set algebra

Write `H = H_10`,
`C = COVER_{O(nL)} = (H_V u H_ACAG^bal) u NP1-home`,
`U = SUPERLIN = SING u C2odd u C3neq u REFL`, `A = A_dag`. Then

```
OPEN = H \ C,        RES = H \ (C u U u A).
```

For `A, U subseteq H` the exact identity is

```
OPEN = RES u (A \ C) u (U \ C),
```

and the valid one-way statement is `OPEN subseteq A u U u RES`. The note
asserts the equality `OPEN = A u U u RES`. That equality holds only if
`(A u U) cap C = emptyset`, which is neither proved nor true. "Not claimed
disjoint" does not help: a non-disjoint union can be larger than the left
side, and here it is.

The finite companion enumerates all assignments on a 4-element universe
(with `A, U subseteq H`, as in the application): the claimed equality fails
for some assignment, the cover `OPEN subseteq A u U u RES` holds for all,
and the repaired identity `OPEN = RES u (A\C) u (U\C)` holds for all `16^4`
assignments.

### 3.2 A concrete `L = 400` witness

The audited verifier's own search space already contains the phenomenon. My
companion script checks, exactly and independently, the following length-400
word

```
TGCCGCCTGACAAGTCAATGCGATCCGTAGGGGCAGCGCAGTATGCCAAGACTATAGGCACTGTCGCATCACAAACG
ATTAACTGATAAATGAGCCCTTTATGACACGGGCATATGACTGGTTTACGATAGTATGTCCAACGGCGAGCTTTAC
ATTTGCTGTGAGAGGTACAGGGATTAGTGAGAAGCCGTGCGTATCAATTCGTACCTTGGGGGTCGTTACCACTCTG
TTCCCACGAGCGGCATTTCTGGATGGCCAGCTTTTGACATTTAATTTCACCCATAAACCAGCGTAAAGCTGCAAGT
GGCTCCATGAACTTAGCTGCTAGTGTCAGACTCGCCTCGGATCCTTACTACACTAACTTGAACGCCTAGTGGTCAA
AGAGTACTGGTAATCGTCG
```

(wrapped here only for display). It is primitive, every 9-mer is unique and
admitted (`W <= 1/20`), it is `R1`, and it satisfies `(H)`; hence it lies in
`H_V = (H) cap R1 cap {L >= 100}` at `L = 400`, so it lies in `COVER`, and it
lies in `A_dag`. Since it is primitive of length `L`, it lies in `C_506` at
`h = L` and therefore in `H_10`. Thus it is in the right-hand union
`A_dag u SUPERLIN u RES` but **not** in `OPEN = H_10 \ COVER`. This is a
direct counterexample to the asserted equality.

### 3.3 Row placement

- `A_dag`: it is an `O(nL)` row with a slice certificate, and it can also
  lie in `H_V` (witness above). It is therefore not a summand of
  `H_10 \ COVER`. Its correct role is `A_dag \ COVER` in the exact
  decomposition, or `A_dag` in a cover only.
- `SUPERLIN`: the rows are indeed superlinear (`SING`, `C2odd`, `C3neq` at
  `O(nL log L)`; `REFL` at `O(nL log L + L^9)`), but no disjointness from
  `COVER` is proved, so they cannot be asserted as summands of `OPEN`
  without subtracting `COVER`.
- `RES`: correctly defined as the old formula (O), i.e. the
  uncovered-by-any-proved-decoder residual. It is disjoint from `C`, `U`
  and `A` by construction; the note correctly no longer calls it the exact
  remaining open class of `X10'`.
- `H_V`, `H_ACAG^bal`, `NP1-home`: reasonable `O(nL)` `(P-complete)` rows
  (slice, slice, partial soundness respectively). Putting them in `COVER`
  is right only for that dimension; full `(P-sound)` is still open on them,
  as the note's closing paragraph says. So `OPEN` itself is also not the
  exact `X10'`-open class in the soundness dimension, only its
  `(P-complete)`-uncovered part.

**Verdict: FAIL as stated.** The statement is repairable exactly as in §3.1
(or by defining `OPEN` after also subtracting `SUPERLIN` and `A_dag`, which
would return to the old residual and reintroduce the first audit's naming
problem).

## 4. Open items, verifier, merge safety

### 4.1 Nothing open called proved -- PASS

The open items remain labelled open or conditional: full `(P-sound)` at
`|S| > L`, `O(nL)` on `RES`, `O(nL)` all-lag correlation, near-periodic
total `>= 2`, the marginal band and `R2`, and `(H-List)` as a labelled
conjecture. `NP1-home` is marked partial. I found no open item relabelled
proved. The error of §3 is a false asserted identity, not an open class
called proved.

### 4.2 Verifier -- PASS, with a coverage gap

`python3 verify_506_full_read_bl_anchor.py` at `d294d13` runs in about
`0.1 s` and prints `OK: all full-read B=L anchor checks passed`. Every
decision is exact `Fraction`/integer; floating point appears only in printed
decimals. It checks both Hoeffding slopes, the integer-`u` arithmetic, the
rational `ln L` bounds, the density bound with the primitivity loss, the
existence-admission witness, the family, the `U2` member, the reflection
mate, the envelope and `k_a`. It does **not** check the decomposition
equality of §5.2, which is why that error survives it. My companion
re-audit verifier re-checks these finite items independently (including
exhaustive `4^9` enumeration for `q3`) and adds the set-algebra check and the
concrete decomposition witness.

### 4.3 Merge safety -- PASS

`origin/research/506-s49-anchfix-20261212` at `d294d13` has merge-base
`bb8baed` with `origin/optimal-noisy` at `0073cf0d`, and
`git log --merges origin/optimal-noisy..d294d13` is empty (the range has six
commits, all the anchor work). No `main` commit is in the range.
`git merge-tree --write-tree origin/optimal-noisy d294d13` exits `0` with
tree `9a7203cd`. The note's status line still says "based on
`origin/optimal-noisy` at `bb8baed`", which is stale relative to
`0073cf0d` but harmless for the merge.

## Ledger

- **Question.** Does the repaired `B = L` anchor-alignment note at
  `d294d13` correctly repair the first audit's findings (existence-based
  admission and its `O(L^2)` discovery, the `L = 400` density bound with
  primitivity loss, the `gap^2/8` margin exponent, integer
  `u = ceil(t)+45`, threshold `14000 L(u+14)`, `C0 = 3 x 10^13`), does
  Corollary V.1 prove the slice `(P-sound)` of tag 11 while leaving
  `B > L` open and without calling verifier acceptance soundness, is the
  new `OPEN_{O(nL)} = A_dag u SUPERLIN u RES` decomposition correct and
  complete, and is the branch merge-safe?
- **Result.** The four repairs are correct and the density argument is now a
  genuine proof; Corollary V.1 is a valid slice `(P-sound)` statement for
  the branch; full `(P-sound)` at `|S| > L` stays open and is not conflated
  with verifier soundness. The decomposition is **not** correct as an
  equality: `OPEN subseteq A_dag u SUPERLIN u RES`, with a concrete
  `L = 400` word in `A_dag cap H_V` (hence in `COVER`) showing the reverse
  inclusion fails; the exact identity is
  `OPEN = RES u (A_dag \ COVER) u (SUPERLIN \ COVER)`. The verifier is exact
  but does not test that identity. Merge into `0073cf0d` is clean and the
  range has no merge commits.
- **Epistemic class.** Independent research re-audit with exact finite
  verification. Proved here: the re-derivation of the density bound, the
  margin exponent, the `C0`/`u` arithmetic, the Corollary V.1 chain, the
  set-algebra counterexample and repair. Imported audited: spectrum front
  end, `N*` sandwich, `U2` formula/census, pair-list rows, shared verifier.
  Verified finite: the companion script (including the decomposition
  witness and exhaustive `q3`). Open: full `(P-sound)` at `|S| > L`,
  `O(nL)` on `RES`, `(H-List)`, near-periodic total `>= 2`, marginal band,
  `R2`. No Lean, no milestone completion.
- **Assumptions.** Exactly `eps = 1/20`; the `B = L` slice with the slice
  promise; primitive circular singleton-fibre truths (`h = L`); `n` iid
  uniform-start oriented reads; imported audited fronts at their statements;
  the audited branches read from the object store without editing them.
- **Evidence.** §§1-4; the audited verifier run; the independent companion
  verifier output; the explicit `A_dag cap H_V` witness; the
  `git merge-tree` and merge-commit checks.
- **Failed approaches.** Treating a non-disjoint union as an equality
  (`OPEN = A u U u RES`) without proving `(A u U) cap C = empty`; this fails
  already for `A_dag` against `H_V`. Treating `OPEN = H \ COVER` as the exact
  `X10'`-open class when full `(P-sound)` is open on `COVER` rows. Reading
  verifier acceptance as soundness (Definition V assumes none). Treating the
  Markov bound on `W_0` as a bound on the least unique 9-mer (repaired by
  existence admission). Using the vote exponent for a half-gap margin
  (repaired by `gap^2/8`).
- **Recommended next packet.** (i) Correct §5.2 to the cover or to the exact
  identity `OPEN = RES u (A_dag \ COVER) u (SUPERLIN \ COVER)`, and re-audit
  it. (ii) Continue with `(P-sound)` at `|S| > L` and `O(nL)` on `RES`.
  (iii) Longer anchors (`k ~ c log L`) with an `O(nL)` discovery front end
  to cover `L > 4^9`. (iv) `O(L log L)` separator search for the pair-list
  rows. (v) Attack `(H-List)` gaps.
- **Branch and commit.** `research/506-s49-anchreaudit-20261212`, based on
  `origin/optimal-noisy` at `0073cf0d`; this note and its verifier are
  committed on it (signed) and pushed to origin. Not merged. The audited
  branches at `d294d13` and `2ad6943d` were not modified.
