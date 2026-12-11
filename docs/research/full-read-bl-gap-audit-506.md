# Independent audit of the `B = L` guard-gap note: the repaired reduction, the uniform fixed-span barrier and the exact-match barrier stand; one form-(ii) step needs a repair (#506)

Status: **independent audit, session 49, 2026-12-11, branch
`research/506-s49-blgaudit-20261211`, based on `origin/optimal-noisy` at
`3eadd9f3` (newest tip, fetched first).** Audited: the note
`full-read-bl-gap-506.md` and its companion
`verify_506_full_read_bl_gap.py` on `research/506-s49-blgap-20261211` at
commit `cc8ef3d4` (I did not edit that branch). This audit writes its own
note and its own verifier,
[`verify_506_full_read_bl_gap_audit.py`](verify_506_full_read_bl_gap_audit.py)
(117 exact checks, no Monte Carlo). No Lean, no manuscript change, no
merge into `main`, no GitHub post. Exactly `epsilon = 1/20`; no other
noise rate. Verdict overall: **PASS with repairs**.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).

Context read on `origin/optimal-noisy` at the audited statements (links
point at the copies on this branch):
[full-read-pairwise-guard-506.md](full-read-pairwise-guard-506.md) with
its [audit](full-read-pairwise-guard-audit-506.md);
[full-read-coupled-guard-506.md](full-read-coupled-guard-506.md) with its
[audit](full-read-coupled-guard-audit-506.md);
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) with
its [audit](full-read-blocks-abstain-audit-506.md);
[composition3-promise-506.md](composition3-promise-506.md) with its
[audit](composition3-audit-506.md);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with its
[audit](full-read-length-guard-audit-506.md);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) with its
audit; [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md);
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) with its
audit. The audited note is not on this branch; it is cited by name and
commit.

Labels: **proved here** (argument in this audit), **imported (audited)**
(proved in an audited note named), **verified finite** (exact bounded
computation, evidence only), **open**.

## 0. Summary of verdicts

| Item | Verdict |
|---|---|
| 1. Theorem A (repaired Lemma 4.1, constants, guards, weak per-`u` form) | **PASS** |
| 2. Theorem B (uniform fixed-span barrier, sharpness, diagonal) | **PASS with repairs** |
| 3. Theorem C (exact-match barrier and exact tail) | **PASS** |
| 4. Route-(c) reduction and honesty of the conclusions | **PASS** (minor `(COUNT-GAP)` clarity repair) |
| 5. Companion verifier (runs, 60 checks, exact, MC labelled) | **PASS with minor repairs** |
| 6. Merge safety into the current `origin/optimal-noisy` tip | **PASS** |

No audited claim is false. The one substantive repair is the form-(ii)
step of Theorem B (§2.3): the reindexing is right, but a wrapping shift
lifts `O` to an offset set of span possibly larger than `b`, so the
per-summand appeal to Lemma 4.2 is not literally justified. The
conclusion is nevertheless true, and I give the exact repair.

## 1. Theorem A: the repaired reduction

**Verdict: PASS.**

I re-derived the test and the constant chain.

- *Test.* Blocks `nb = u+1`, `m' = floor(n/(u+1))` fresh reads and `m'`
  simulated reads from `q_g` per block, block acceptance
  `Dbar <= Ehat + 2t`, strict majority, `t = sqrt(2/m')`. The work is
  `O((u+1)m'L) <= O(nL)`; the `O(L^2)` preprocessing is `O(nL)` only
  because the `n < L` guard abstains first. The `m' < 1` guard makes
  `floor(n/(u+1)) >= 1`, which is exactly the hypothesis of
  `floor(x) >= x/2`.
- *Per-block error.* With `t = sqrt(2/m')`, one-sided Hoeffding gives
  `e^{-2m't^2} = e^{-4}` per mean, hence `2e^{-4} < 1/20`. The exact
  rational bracket is `e > 1957/720 > 27/10` (positive exponential
  series) and `2(10/27)^4 = 20000/531441 < 1/20`. Verified exact
  (block A1).
- *Soundness.* From the weak `(BL-GAP)`,
  `gamma^2 m' >= (c_* u/N*)(n/(2(u+1))) >= c_* C0 u/(2(u+1))`. With
  `C0 = 128/c_*` and `u/(u+1) >= 3/4` this is `>= 48 >= 32 = 16*2`, i.e.
  `gamma^2 >= 32/m' = 16 t^2`, i.e. `gamma >= 4t`. The `B`-dependence is
  only `N*(B) >= N*(h)` by `X5(1)` (audited). Correct.
- *Majority.* At per-block error `p <= 1/20`,
  `(4p(1-p))^{nb/2} <= (76/100)^{nb/2} <= 2^{-nb} = 2^{-(u+1)} <= 2^{-u}`.
  Correct for even and odd `nb`.
- *Completeness.* Under a rotation of `g` both means share one
  expectation, so rejection forces a one-sided deviation `> t`; same
  bound and majority lift. The `n < L` guard is inactive at
  `n >= C_G L(u+ln L)` because `u >= 3`; `m' >= 1` follows from
  `L(u+ln L) >= u+1`, which holds for every `L >= 2`, `u >= 3` via
  `ln L >= ln 2 > 2/3` (the `atanh` series); the verifier checks spots
  (block A6).
- *Quantifiers.* The weak per-`u` form is what the test uses (one
  `phi_{g,u}` at the given `u`); the strong form immediately implies it.
  The note states this correctly, and it matches the pairwise-guard
  audit's repair (§3.1-3.2 there).

The constant repair over the audited pairwise note
(`t = sqrt(8(u+3)/m')` would need `C0 >= 256(u+3)(u+1)/(c_* u)`,
unbounded in `u`) is re-derived correctly in the audited note's
Remark (i). No repair needed.

## 2. Theorem B: the uniform fixed-span barrier

**Verdict: PASS with repairs.**

### 2.1 The family is in the benchmark class, and is non-`WinSep`

For `b >= 8`, `L > 2b+2`, `a = 2L-2-b`:
`T = A^{L-1}C` (length `L`), `S_{L,b} = A^a C A^b C` (length `2L`).

- *Membership.* `T` and `S` are primitive with singleton own-length
  `L`-spectrum fibre: imported from length-guard Lemma 4.1, which its
  audit passes (§3.1 there). I rechecked lengths and primitivity at
  `(19,8), (21,8), (23,9), (25,10), (30,8)` (block B1-B2) and the
  loop-deleted de Bruijn graph structure of both words at `(19,8)` and
  `(30,8)` (block B9): after deleting loops at `A^{L-1}` the graph has
  one edge out of every vertex, as many edges as vertices, and the
  unique cycle from `A^{L-1}` uses every edge once. This is a finite
  instance of the imported proof, not a replacement for it.
- *`T` is not `WinSep(2/5 - 1/L)`.* Imported (coupled-guard §3, audit
  PASS): minimum window distance `2 < 2L/5 - 1` for `L >= 8`. I
  recomputed the minimum distance `2` and the inequality at `L = 19, 30`
  (block B12). This is the candidate of the family, so route (a)'s
  non-`WinSep` restriction is respected.
- *Window `C`-counts.* `n_0 = n_2 = L-b-1`, `n_1 = 2b+2`: checked at all
  five instances (block B3); the `T` windows all have one `C` (B4).

### 2.2 Form (i), and the marginal equality

Imported Lemma 4.2 (length-guard, audit §3.2 PASS): for every pattern on
offsets `O` with `span(O) <= b`, the normalized clean pattern frequencies
in `S` and `T` agree; the channel acts coordinate-wise and identically,
so the noisy read marginals agree. For a single fixed shape `O`, form
(i) is `F(Y|_O)`, so `E_S[F] = E_T[F]` for every `F`. Exactly zero gap.
I rechecked the clean laws for every shape of size `<= 4` and span
`<= b` at all five instances (block B5) and the noisy laws on a sample
of shapes (B6). Correct.

### 2.3 Form (ii): the reindexing needs a repair

The definition is
`phi(y) = (1/L) sum_{j=0}^{L-1} F((y_{j+o})_{o in O})` with indices
**mod `L`**. The audited proof says: for each `j`, the clean law of the
shape at read position `j` is the uniform-start average over starts
`r+j`, the same shape law, so §3.3 applies to each summand.

The reindexing `r -> r+j` is correct (a uniform start shifted by `j` is
uniform). The appeal to §3.3 is not literally available for wrapping
`j`: with `y_i = S_{r+i}` and indices mod `L`, the lifted offsets are
`O'_j = ((j+O) mod L) - j`, whose span can exceed `b`. Explicit witness
at `(L,b) = (19,8)`, `O = (0,8)`, `j = 11`: `O'_{11} = (-11,0)`,
span `11 > 8`. Lemma 4.2 as stated requires span `<= b`, so the
per-summand step is unjustified as written (block B8w).

**Repair (proved here).** The conclusion still holds, for a slightly
more general reason. For any `j` and any two lifted offsets `x,y in O'_j`,
the difference is `d` or `L-d` for some `1 <= d <= b` (differences inside
one wrap class are the original differences; across the wrap they are
`L` minus an original difference, up to sign). Since `L > 2b+2`:

- `d <= b`, so `d` is neither `b+1` nor `a+1 = 2L-1-b`;
- `L-d >= L-b > b+1`, so `L-d` is neither `b+1` nor `a+1` (the latter is
  `> L`).

Hence no pairwise difference of `O'_j` is congruent mod `2L` to a `C`-`C`
spacing `±(b+1)` or `±(a+1)`. Re-running the four cases of Lemma 4.2 with
this condition in place of `span <= b`:

- specified `G`/`T`: count `0` in both;
- at least two specified `C`'s: they would need a `C`-`C` distance equal
  to a specified difference, impossible, so count `0` in both;
- exactly one specified `C`: the start is forced by the `C`; every other
  specified offset lands on a non-`C`, i.e. an `A` in both words (both
  use only `A,C`), so count `c` and normalized `c/h = 1/L` in both;
- no specified `C`: the bad-start sets of distinct offsets are disjoint,
  again because their difference is not a `C`-`C` spacing; the good count
  is `h - c r`, normalized `1 - r/L` in both.

So the normalized clean law of every lifted `O'_j` agrees, and the
channel step is unchanged. I checked this exactly for all `j` at
`(19,8)` and `(30,8)` over a sample of shapes (block B7), including
differences that avoid `b+1` and `a+1` (B8). The theorem is true; only
the proof's per-summand citation needs this added case. (For `|O| <= 2`
the lifted shape is just a pair at lag `d` or `L-d`, which the pair part
of Lemma 4.2 already covers.)

### 2.4 Sharpness at `b+1`, and the diagonal

- *Sharpness.* At lag `b+1` the `(C,C)` clean frequency is `1/(2L)` in
  `S` (only the short `C`-`C` arc is in range) and `0` in `T`; the noisy
  pair marginals differ because `K` is invertible
  (`19/20 - 1/60 = 14/15 != 0`). Some span-`(b+1)` indicator therefore
  separates in mean. Verified at `(19,8)` and `(30,8)` (block B10-B11).
  Correct.
- *Diagonal.* For `s(L)` with `8 <= s(L) < (L-2)/2`, apply Theorem B with
  `b = s(L)`: `gamma = 0` at every large `L`, so no such statistic
  satisfies `(BL-GAP)`. Correct. Minor completeness remark: if
  `s(L) < 8` at some large `L`, the statistic is also in `F_8` and the
  same family applies once `L > 18`; the note's assumption `8 <= s(L)`
  can be dropped without changing the conclusion. The conclusion is
  necessary, not sufficient: span `>= (L-2)/2` is not claimed to be
  enough.

## 3. Theorem C: the exact-match barrier

**Verdict: PASS.**

For `phi_hit(y) = 1{y in W_g}`, under any truth law
`q(w) <= (19/20)^L` for every window (`K <= 19/20` coordinate-wise), so
`E[phi_hit] = sum_{w in W_g} q(w) <= |W_g| (19/20)^L <= L(19/20)^L` under
both `g` and any truth. Hence `|gamma| <= L(19/20)^L` (imported
length-guard Theorem 3(a) proof, audited). At `u = 3`, with
`N*(L+1,L,1/8) <= 36L^5` (imported Theorem 2, audited in the same note):

```
gamma^2 N*/u <= L^2 (19/20)^{2L} * 36L^5/3 = 12 L^7 (19/20)^{2L} = a_L.
```

The ratio is `a_{L+1}/a_L = (1+1/L)^7 (19/20)^2 <= qbar < 1` for
`L >= 100`, and `a_2000 < 10^-50`; hence `a_L <= a_2000 qbar^{L-2000} -> 0`
(the note writes `sup <= a_2000`; the geometric decay is what gives the
limit). So `(BL-GAP)` fails at `u = 3` for every `c_*`. All exact checks
reproduce (block C). The singleton `{phi_hit}` is an admissible statistic
(membership in `W_g` costs `O(L)` after `O(L^2)` preprocessing).

## 4. Route (c) and the honesty of the conclusions

**Verdict: PASS** (with one clarity repair).

- *Reduction.* For a binary per-read event `E_g`,
  `gamma = beta_S - beta_g` with `phi = 1_{E_g}`, so the Theorem A
  Hoeffding-plus-majority argument applies verbatim whenever
  `beta_S - beta_g >= sqrt(c u/N*)`. The note's `(COUNT-GAP)` is written
  with `(beta_S - beta_g)^2`. A square alone is enough only for a
  **two-sided** count test (accept `g` iff the count is within `2t` of its
  `q_g` mean), not literally for a one-sided threshold: if
  `beta_S < beta_g`, a one-sided high-count test has no soundness. The
  repair is to add `beta_S >= beta_g` or say "two-sided". This does not
  affect any refutation in the note: every local event has gap exactly
  `0` on the doubled family by Theorem B (form (i)/(ii)), and the global
  likelihood event is left open. I checked the zero-gap instance
  (block E1).
- *What is refuted.* A precisely stated class of statistics: `F_b`
  (single-shape or translation-averaged span-`<=b` local means with
  arbitrary `u`-dependent `F`) by Theorem B, and `{phi_hit}` by
  Theorem C. Plus the pairwise note's earlier list at their scopes.
- *What is not.* The note says explicitly: no impossibility for all
  `O(nL)` algorithms, no `O(nL)` lower bound, no general `(GUARD_BL)`
  refutation, no milestone completion, and the word-RAM convolution
  obstruction for exact likelihood stays a labelled conjecture. This
  matches the scope-lock rule and the sources. The `S_a` items keep their
  audited scope.
- *Remaining routes.* The note lists them precisely: a global `phi_g`
  with span `>= (L-2)/2` at arbitrarily large `L`; all-lag pair
  statistics inside the per-read budget; likelihood routes modulo `(O3)`
  (exact `O(L)`-per-read evaluation of `q_g`, open); vector-valued or
  non-per-read-mean guards; branch-coupled tests that are not
  candidate-only means; branch-specific abstention. This is exactly the
  packet's list (a global `phi_g`, a non-per-read-mean guard, `(O3)`),
  with additional honest sub-routes. The `(O3)` citation matches
  middle-band-certified audit §6.5 (imported).

## 5. The companion verifier

**Verdict: PASS with minor repairs.**

I ran `python3 verify_506_full_read_bl_gap.py` (from the audited commit):
it prints `OK: 60 full-read-bl-gap checks passed` in about 0.2 s. I read
every check against its label:

- `[A]` A1-A7 are exact rational checks of the constants and guards
  (including 24 `A7` instances). Correct. They are finite instances of
  all-parameter inequalities whose proofs are in the note.
- `[B]` exact counting at `(30,8)`: lengths, primitivity, window
  `C`-counts, `9`-mer law equality (normalized by `h = 2L` vs `L`), all
  pair `(C,C)` lags (the asserts carry B8; the printed B8 line itself is
  vacuous), all `1924` anchored span-`<=8` size-`<=3` patterns, the run
  structure spot, and `T` not `WinSep`. Correct. The docstring's
  "fibre-distinctness spot" is stale: the code checks the run structure
  and imports the fibre, as the note's ledger says.
- `[C]` exact `a_L` ratio and `a_2000 < 10^-50`. Correct.
- `[D]` exact `(C,C)` lag-`9` frequencies. Correct.
- `[E]` is clearly labelled MONTECARLO (seeded), uses the exact `1/20`
  substitution kernel (`0.95` stay, uniform among three others), and is
  load-bearing for nothing. Correctly labelled.
- The count `60` includes the 24 `A7` repetitions and the manually
  printed `E` line (`len(PASS)+1`); it is an accurate count of printed
  `[ok]` lines, not of independent claims. No check supports a false
  claim.

## 6. Merge safety

**Verdict: PASS.** On the current `origin/optimal-noisy` tip
`3eadd9f3` (the audited branch is based on the older `914a27ed`, an
ancestor):

```
$ git merge-tree --write-tree origin/optimal-noisy origin/research/506-s49-blgap-20261211
414c0f87af7894800e7aa387b2b657a301d6da03          # exit 0, no conflict
$ git log origin/optimal-noisy..origin/research/506-s49-blgap-20261211 --oneline
cc8ef3d4 #506: BL-GAP route (b) ...
$ git log origin/optimal-noisy..origin/research/506-s49-blgap-20261211 | grep -c 'Merge pull request'
0
```

The branch adds only two new files under `docs/research/`, so the clean
merge is expected; the check is recorded, not assumed. A later fetch
showed the tip advanced to `dd03972a`; the same `merge-tree` check there
is also clean (exit 0, tree `32f52797`), and the merge-pull count stays
`0`.

## 7. Corrected statements collected

1. **Theorem B, form (ii).** Extend the per-summand marginal step to
   the lifted shapes `O'_j = ((j+O) mod L) - j`: every pairwise
   difference is `d` or `L-d` with `1 <= d <= b`, hence never
   `±(b+1)` or `±(a+1)` mod `2L` when `L > 2b+2`, and the four-case proof
   of Lemma 4.2 goes through. The reindexing `r -> r+j` is otherwise
   correct.
2. **`(COUNT-GAP)`.** `(beta_S - beta_g)^2 N*/u >= c` is sufficient for a
   two-sided count test; for the one-sided threshold add
   `beta_S >= beta_g`.
3. **Theorem B diagonal.** The hypothesis `8 <= s(L)` can be dropped:
   for `s(L) < 8` use `b = 8` and `L > 18`.
4. **Verifier.** Docstring "fibre-distinctness spot" should say
   "run-structure spot with the fibre imported"; B8's printed line is
   carried by the preceding asserts.
5. **Theorem C tail.** The `-> 0` conclusion uses
   `a_L <= a_2000 qbar^{L-2000}`; `sup <= a_2000` alone does not give it.

## 8. Limitations

- The finite checks are evidence for the instances only; the
  all-parameter statements (Lemma 4.1 membership, Lemma 4.2, `X5(1)-(4)`,
  `N* <= 36L^5 / 160L^5`, `K` invertibility, `T` not `WinSep`) are
  imported at their audited scopes and were not re-proved here.
- I audited the note at `cc8ef3d4` only; later commits on that branch
  are outside this audit.
- No Lean, no manuscript, no other noise rate, and no claim about
  milestone 2 completion or a general lower bound.

## Ledger

- **Question.** Independent audit of the `B = L` guard-gap note (#506
  milestone 2, `X10'`): Theorem A's repaired constants and guards,
  Theorem B's uniform fixed-span barrier and its family, Theorem C's
  exact-match tail, the route-(c) reduction and the honesty of the
  conclusions, the companion verifier, and merge safety into the current
  `origin/optimal-noisy` tip.
- **Result.** Overall PASS with repairs. Theorem A, Theorem C, the
  route-(c) reduction and the honesty statements are correct as written.
  Theorem B is correct, but its form-(ii) per-summand step needs the
  lifted-shape extension of Lemma 4.2 (explicit witness
  `(-11,0)` at `(19,8)`, span `11 > b`); I supplied and verified the
  repair. `(COUNT-GAP)` needs a sign or a two-sided test. The companion
  verifier runs and its 60 checks are honest, with minor labelling
  repairs. The branch merges cleanly into the current tip and has no
  merge-pull commits.
- **Epistemic class.** Independent audit by reading and re-derivation,
  plus exact finite computation (117 checks in
  `verify_506_full_read_bl_gap_audit.py`, all `Fraction`/integer, no
  Monte Carlo). No Lean, no new lower bound, no milestone claim.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; Definition
  P/V with the `N*` comparator knowing `B` not `h`; the context notes at
  their audited statements; standard Hoeffding/Chernoff inequalities.
- **Evidence.** This note's §§1-6; the audited note and verifier at
  `cc8ef3d4`; my verifier's 117 exact checks; the merge-tree run on
  `3eadd9f3`.
- **Failed approaches.** Treating the form-(ii) reindexing as sufficient
  by itself (the span hypothesis fails for wrapping `j`); treating
  `(COUNT-GAP)`'s square as a one-sided gap; treating `sup <= a_2000` as
  the limit (the ratio is needed).
- **Recommended next packet.** Either (i) construct a truly global
  admissible `phi_g` (span `>= (L-2)/2` somewhere is necessary against
  the doubled families) with an exact separation proof; or (ii) attack
  `(GUARD_BL)` with a non-per-read-mean `O(nL)` statistic and state its
  exact separation analogue; or (iii) resolve `(O3)` for branch-produced
  length-`L` candidates for the likelihood-count route.
- **Branch and commit.** `research/506-s49-blgaudit-20261211`, based on
  `origin/optimal-noisy` at `3eadd9f3`; this note and
  `verify_506_full_read_bl_gap_audit.py` are committed on it (see the
  branch history). The audited branch
  `research/506-s49-blgap-20261211` at `cc8ef3d4` was not edited.
