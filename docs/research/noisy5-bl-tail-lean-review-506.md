# Independent Lean review of the `B = L` 5%-noise per-query tail (#506 milestone 3)

Status: **independent review**. Session 49, 2026-12-12, reviewer branch
`research/506-s49-bltlrev-20261212`, based on `origin/optimal-noisy` at
`704ed1f0` (newest tip at review time). The reviewer did not write the
reviewed files. This review claims no new bound, estimator, runtime result,
or milestone completion; milestone 2 remains open.

Reviewed branches (not edited):

* `origin/research/506-s49-leanbl2-20261212` at `b8459457`:
  `AssemblyP1/Noisy5BLTail.lean`,
  `docs/research/noisy5-bl-upper-tail-506.md`,
  `docs/research/verify_506_noisy5_bl_upper_tail.py`;
* `origin/research/506-s49-leanbl3-20261212` at `ce91a341`:
  `AssemblyP1/Noisy5BLStatistic.lean` and the updated tail note/verifier
  (the branch also contains the `leanbl2` commit).

Context read first on `origin/optimal-noisy`: `AssemblyP1/Noisy5BLUpperConcentration.lean`
and [noisy5-bl-upper-bound-lean-506.md](noisy5-bl-upper-bound-lean-506.md)
with its independent review
[noisy5-bl-upper-bound-lean-review-506.md](noisy5-bl-upper-bound-lean-review-506.md),
plus the audited §4.1 statement in
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md).

Scope lock (unchanged,
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): issue #506,
exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This packet does not change the goal, considers no other noise rate, and
claims no general lower bound.

## Verdict summary

| Item | Verdict |
|---|---|
| 1. Build and axioms | **PASS.** Targeted `lake build AssemblyP1.Noisy5BLTail` (on `b8459457`) and `lake build AssemblyP1.Noisy5BLTail` / `AssemblyP1.Noisy5BLStatistic` (on `ce91a341`) complete. Both modules also elaborate from source with `lake env lean`. No `sorry`, `admit`, `axiom`, `native_decide`, `opaque` or `unsafe`. Every main endpoint reports only `propext, Classical.choice, Quot.sound`. |
| 2. Statements match the notes | **PASS.** The Bernstein statement is the standard bounded-iid form; `T_{t,c}`, `D_{t,c}`, `M`, `alpha = 59/56`, `B_1`, `V_9`, `C_B` and `epsilon = 1/20` match the paper/notes; `simultaneous_success_of_statistic` has no `hper` and no equivalent hidden hypothesis (full signature listed in §2.4). Two documentation nits, not proof gaps, are listed in §4.2. |
| 3. Registration and merge safety | **PASS.** Both modules are registered in `AssemblyP1.lean`. `leanbl2` has no merge commits. Both merges on `leanbl3` are pure automatic merges (tree equals `git merge-tree` of the parents). `ce91a34` merged `d9308494`, an ancestor but not the newest `optimal-noisy` (`704ed1f0`); the remaining `optimal-noisy` changes are documentation-only, and a real sequential merge of `leanbl2` then `leanbl3` into `704ed1f0` is clean with no lost or duplicated registration. |
| 4. What remains open | **Documented as open.** §4.3 uniqueness, §4.4 estimator assembly, and runtime are not formalized; the full `B = L` upper bound `N* <= 15000 L (t + ln L)` is not proved. One note statement is unsupported: the `leanbl3` ledger says "the verifier's 64 checks" while the verifier prints 70 (the same note's §4 says 70). |

## 1. Build and axioms

Setup: this reviewer worktree is a shared clone of the session-49 repository
(`.lake/packages` symlinked to the shared package checkout; `.lake/build`
symlinked to `/home/lubko/leanbuild-s49/build`; **no build directory was
copied** and no other branch's files were edited). Disk was nearly full
(about 1.8 GB free at the start); only the two named targets were built, and
each targeted build writes only a few MB.

On `b8459457` (`leanbl2`):

```
lake build AssemblyP1.Noisy5BLTail
...
Build completed successfully (9151 jobs).
```

On `ce91a341` (`leanbl3`):

```
lake build AssemblyP1.Noisy5BLTail       -> Build completed successfully (9151 jobs).
lake build AssemblyP1.Noisy5BLStatistic  -> Build completed successfully (9152 jobs).
```

The shared build cache replayed most jobs, so the build alone is not an
independent proof re-check. I therefore also elaborated each module **from
source** with `lake env lean` (output olean directed to `/tmp`, none written
into the repository):

* `Noisy5BLTail.lean` with the five main `#print axioms` commands appended:
  50 s, all five report
  `[propext, Classical.choice, Quot.sound]`:
  `mgf_bernstein_bound`, `bennett_aux`, `bernstein_one_sided`,
  `bernstein_two_sided`, `per_query_tail_of_bound_var`;
* `Noisy5BLStatistic.lean` (which ends with its own seven `#print axioms`):
  all seven report `[propext, Classical.choice, Quot.sound]`:
  `expect_T_noisy_self`, `abs_centered_Tstat_le`, `var_Tstat_noisy_le`,
  `per_query_tail_noisy`, `simultaneous_success_of_statistic`,
  `card_QueryIdx_le`, `simultaneous_success_of_query_index`.

Placeholder scan on both modules:

```
grep -nE '\b(sorry|admit|axiom|native_decide|opaque|unsafe)\b' \
  AssemblyP1/Noisy5BLTail.lean AssemblyP1/Noisy5BLStatistic.lean
(no matches)
```

Verdict: **PASS**.

## 2. Fidelity of the statements

### 2.1 The Bernstein inequality is the standard one

`bernstein_one_sided` states, for a pmf `p`, a centred `Y`
(`sum p*Y = 0`), `|Y| <= M`, `M > 0`, `sum p*Y^2 <= sigma2` and `eps > 0`:

```
eventProb p n (fun r => n*eps <= sum_i Y (r i))
  <= exp(-n*eps^2 / (2*sigma2 + 2*M*eps/3)).
```

`bernstein_two_sided` adds the absolute value and the factor 2. This is the
standard bounded-iid Bernstein form (the variance proxy replaces the
variance; with the centring hypothesis they coincide). The supporting mgf
bound is the usual Bennett/Bernstein one,
`E[e^{tY}] <= exp(sigma2 (e^{tM} - 1 - tM)/M^2)`, and the Bennett auxiliary
inequality is proved by derivative monotonicity. The degenerate
`sigma2 = 0` case is handled explicitly (`n = 0` gives the trivial bound 1;
for `n >= 1` the bad event is empty).

### 2.2 The statistic matches the paper

`Tstat` is
`T_{t,c}(Y) = (1/L) sum_{x : Fin L} prod_i M(c_i, Y_{x+t_i})`
and `Dcount` is `#{x : S_{x+t_i} = c_i for all i}`, exactly
`T_{t,c}` and `D_{t,c}(S)` in §4.1 of
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md).
`M5R` is `59/56` on a match and `-1/56` otherwise. The read law is
`noisy5Law S L = noisyLaw (1/20) S L`, i.e. the exact 5% symmetric
substitution channel `baseChannel (1/20)` with `readChannel (1/20)`, and
`noisy5Law_eq_avg_self` identifies it at `L = S.len` with the uniform
average over the genome's own windows (the `B = L`, hence `h = L`, setting).

Proved for `S : DNAGenome`, `L = S.len`, injective `t`, and `r <= 9`:

* `expect_T_noisy_self`:
  `sum_Y noisy5Law S S.len Y * T(Y) = D_{t,c}(S)/L`;
  the fixed-rotation mean `expect_T_clean_eq_Dcount` is the same `D/L` for
  every rotation, which supports the note's rotation-independence remark;
* `abs_Tstat_le_bernB1`: `|T| <= alpha^r <= B_1 = alpha^9` (requires
  `0 < L`);
* `abs_centered_Tstat_le`: `|T - D/L| <= 2*B_1`;
* `var_Tstat_noisy_le`:
  `sum_Y noisy5Law S S.len Y * (T(Y) - D/L)^2 <= V_9/L`
  (requires `2 <= L`, `r <= 9`, injective `t`);
* `per_query_tail_noisy`: the per-query tail at deviation `1/(2L)`,
  `<= 2 exp(-n/(C_B L))`.

The variance proof follows the audited note: covariance vanishes for
disjoint coordinate sets, is bounded by `alpha^(2r)` otherwise, and the
meeting pairs lie in at most `r^2` graphs `x' = x + (t_i - t_j)`, giving
`Var <= r^2 alpha^(2r)/L <= V_9/L`. This is the statement claimed, not a
weaker surrogate.

### 2.3 Constants are the audited ones

In the repository: `alpha5 = 59/56`, `bernB1 = alpha5^9`,
`bernV9 = 81*alpha5^18`, `bernCB = 8*bernV9 + (8/3)*bernB1`,
`Qcnt L = sum_{r=1..9} 4^r L^(r-1)`, and the noise is `epsilon = 1/20`.
These are exactly the constants of the audited note, including
`8*C_B = 13296.36... <= 14000` (checked exactly by
[verify_506_bl_upper_concentration.py](verify_506_bl_upper_concentration.py)
and by the branch verifier).

### 2.4 `simultaneous_success_of_statistic` has no `hper`

The full signature is (all binders shown):

```
theorem simultaneous_success_of_statistic {Q : Type*} [Fintype Q]
    (S : DNAGenome) (hL : 2 <= S.len) (delta : R) (hdelta0 : 0 < delta)
    (hdelta : delta <= 1/8) (query : Q -> Query S.len)
    (hcard : Fintype.card Q <= Qcnt S.len) (n : Nat)
    (hn : 14000 * S.len * (log (1/delta)/log 2 + log S.len) <= n) :
    1 - delta <= eventProb (noisy5Law S S.len) n
      (fun R => forall q, GoodEvent S n (query q) R)
```

`hper` is not a hypothesis, and no hypothesis is equivalent to it: `hL`,
`delta`, `hcard` and `hn` are exactly the assembly theorem's side conditions,
`query` just names the family, and the per-query tail is *proved* inside
from `per_query_tail_noisy`. `GoodEvent` is the strict-`<` version of the
deviation event, so its complement is exactly the `<=` event bounded by the
tail (`not_lt` is used explicitly).

`QueryIdx L hL` indexes exactly the paper's family: order `r = i+1`
(`i : Fin 9`, so `1 <= r <= 9`), a pattern in `DNA^r`, and injective offsets
with `t 0 = 0`. `card_QueryIdx_le` proves `|QueryIdx| <= Qcnt L` by
injecting the offsets into `Fin r -> Fin L` after dropping the fixed first
offset; `simultaneous_success_of_query_index` instantiates the theorem on it
with no `hper` and no query-count hypothesis.

Verdict: **PASS**, with the documentation nits in §4.2.

## 3. Registration and merge safety

### 3.1 Registration

`AssemblyP1.lean` on `leanbl2` adds `import AssemblyP1.Noisy5BLTail` and five
`#print axioms` lines; on `leanbl3` it adds `import AssemblyP1.Noisy5BLStatistic`
and seven more. The merged root has each import once and no duplicated
endpoint line (checked on the merged tree: six `Noisy5BLTail` occurrences =
one import + five prints; eight `Noisy5BLStatistic` occurrences = one import
+ seven prints).

### 3.2 History

* `leanbl2` is one commit `b8459457` on `acea661d`; `git rev-list --merges
  704ed1f0..b8459457` is empty (no merge commits).
* `12afaf41` is a merge of `e9922c3` and `b8459457`; its tree
  (`66372334`) is exactly the automatic `git merge-tree` result of its two
  parents, so it brings only `leanbl2` content and resolves nothing by hand.
* `ce91a341` is a merge of `0492b159` and `d9308494`; its tree
  (`1d8c02ad`) is exactly the automatic `git merge-tree` result of its two
  parents. `d9308494` is an ancestor of the newest `origin/optimal-noisy`
  `704ed1f0`, and the merge introduces only `optimal-noisy` documentation
  (11 files under `docs/research/`, 3612 insertions, 2 deletions).

### 3.3 Merge into the newest `optimal-noisy`

`ce91a341` merged `d9308494`, one merge behind the newest tip. This is not a
correctness problem: `git diff --name-only d9308494 704ed1f0` lists only
`docs/research/` files, so no Lean code differs. I checked the merges both
ways:

* `git merge-tree --write-tree 704ed1f0 b8459457` is clean;
* `git merge-tree --write-tree 704ed1f0 ce91a341` is clean;
* a real sequential merge in a scratch local branch (`merge leanbl2`, commit,
  `merge leanbl3`) completed with "Automatic merge went well" both times, and
  the merged tree's registration counts are the ones in §3.1.

The static part is reproducible with
[verify_506_bltlrev_review.py](verify_506_bltlrev_review.py) (18 checks,
`all 18 merge-history checks passed`). The reviewed branches were not edited.

Verdict: **PASS**.

## 4. What is still open, and note statements not supported

### 4.1 Open

* **§4.3 uniqueness**: order-`<=9` one-hot counts determine a length-`L`
  word up to rotation. Not formalized; both notes say so.
* **§4.4 estimator assembly**: define the unrestricted search estimator,
  prove `Feasible5 L L n delta` for `n >= ceil(14000 L (t + ln L))` using
  §4.3 and `simultaneous_success_of_query_index`, then
  `Nstar5 L L delta <= n` and the two-sided `Theta` corollary. Not
  formalized.
* **Runtime**: the audited search decoder is exponential; an `O(nL)`
  decoder is milestone-2 work and is not claimed by either branch. A
  selector proof alone would not establish runtime.
* Consequently the full upper bound `N* <= 15000 L (t + ln L)` at `B = L`
  is **not** proved, and milestone 2 is not complete. What is now
  kernel-checked is the concentration assembly, the per-query Bernstein
  tail, and the mean/bound/variance inputs for the concrete statistic.

### 4.2 Note statements the Lean does not support

* `leanbl3` ledger (§5): "the verifier's 64 checks". The verifier prints
  `all 70 finite checks passed` (and §4 of the same note says 70). The
  `leanbl2` verifier prints 46 checks.
* Minor omission only: §0 summaries write `|T| <= alpha^r <= B_1` and
  `Var(T) <= V_9/L` without the side conditions `0 < L` resp. `2 <= L` and
  injectivity of `t` that the Lean theorems require. All are supplied by the
  `Query` structure and `hL` in the main theorems, so this is not a gap.
* The `leanbl2` note's "what remains" list (mean identity, uniform bound,
  variance, query type) was accurate at `b8459457` and is superseded by
  `leanbl3`; it should not be read as the final state.

No other note claim was found unsupported: the definitions, constants,
tail statement, simultaneous-success statement and query count all map to a
kernel-checked declaration listed above.

## 5. Ledger

- **Question.** Do the `B = L` 5%-noise per-query Bernstein tail and the
  concrete `T_{t,c}` statistic modules build, match their notes, use only the
  audited constants, avoid extra axioms, and merge cleanly into the newest
  `optimal-noisy`; what remains open?
- **Result.** Yes on all checked points. From-source elaboration shows only
  `[propext, Classical.choice, Quot.sound]` for all five tail endpoints and
  all seven statistic endpoints; no placeholders or new axioms. The
  statistic, mean `D/L`, bound `alpha^r <= B_1`, variance `V_9/L`, per-query
  tail, and the `hper`-free simultaneous-success theorems (abstract and on
  `QueryIdx`, `|Q| <= Qcnt L`) are kernel-checked. §4.3 uniqueness, §4.4
  estimator assembly and runtime remain open; the full upper bound is not
  proved.
- **Epistemic class.** Independent Lean review: kernel-checked facts
  replayed from source, plus finite static git checks; the surrounding
  mathematical argument is the audited note's. The branch verifiers are
  supplementary finite checks, not proofs.
- **Assumptions.** The repository's existing 5% channel, `eventProb` model,
  and `IsPmf`; `B = L` (`h = L`), `L >= 2`, `0 < delta <= 1/8`,
  `t = log_2(1/delta)`, `r <= 9`, injective offsets. No new modelling
  assumption.
- **Evidence.** Targeted builds (9151/9152 jobs); from-source
  `lake env lean` runs with the axiom prints quoted in §1; the exact
  `#print axioms` output; branch verifiers 46 (`leanbl2`) and 70 (`leanbl3`)
  checks; merge trees `66372334` and `1d8c02ad` equal to clean merges;
  clean merges into `704ed1f0`; `verify_506_bltlrev_review.py` 18/18 checks.
- **Failed approaches.** (i) Relying on the shared Lake cache alone is not
  an independent check (it replays stored messages), so each module was
  re-elaborated from source. (ii) Chaining `git merge-tree` with a single
  `--merge-base` does not faithfully model the sequential merge (the second
  merge has multiple best bases), so the final merge was also done for real
  in a scratch local branch.
- **Recommended next packet.** Integrate `leanbl2` and `leanbl3` into
  `optimal-noisy` (clean), then formalize §4.3 uniqueness; §4.4 estimator
  assembly and the runtime question follow.
- **Branch and commit.** `research/506-s49-bltlrev-20261212`; the signed
  branch head containing this note and its verifier (pushed to origin; not
  merged into `main` or `optimal-noisy` by this packet). The exact head is
  recorded in the branch history and in the review handoff.
