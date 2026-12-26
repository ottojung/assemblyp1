# Independent audit: periodicrunh-506 repair (R-PH-1..R-PH-5)

Audit target: `docs/research/periodicrunh-506.md`,
`scripts/verify_506_periodicrunh.py`,
`scripts/verify_506_periodicrunh_audit.py` on
`origin/research/506-s51-periodicrunhrepair-20261226` at commit `92b019a7`
("Repair periodicrunh-506 audit findings R-PH-1..R-PH-5 (#506)").
Original audit: `docs/research/periodicrunh-506-review.md` at `be497972`
(branch `research/506-s51-periodicrunhaudit-20261226`, per that review).
Original target context: `34123e23` (`Add periodicrunh-506...`).
Scope lock: `docs/research/joint-input-linear-goal-506.md` (issue #506,
milestone 2, exactly `epsilon = 1/20`).

This audit does **not** claim milestone 2 completion. Source facts, proofs,
finite computations and judgements are kept distinct.

## Overall verdict

**PASS with minor repairs.** The five R-PH-1..R-PH-5 repairs are applied
and the mathematical/content fixes are correct for the stated scope. The
target verifiers pass and `--mutate` fails. Remaining issues are minor
stale/dangling metadata in the repaired note (ledger branch/commit name,
dangling review-file reference) and do not affect the mathematical claims.

## Itemized R-PH-1..R-PH-5 status

1. **R-PH-1 (variance formula exact ALV form) — PASS.** The original wrong
   precise bound `L^2*s0^2/q <= Var_null(G_{q,a}) <= 2*L^2*s0^2/q` is
   removed. The repaired note states the exact ALV formula:
   `D_{q,a}={d!=0 : d≡a (mod q)}`, `M=|D_{q,a}|`,
   `delta=1` iff `L` even and `L/2 in D_{q,a}` else `0`,
   `p(D)=|{{d,-d} subset D_{q,a} : d != -d mod L}|`,
   `Var_null(G_{q,a}) = L*s0^2*(M + delta + 2*p(D))`, hence
   `M*L*s0^2 <= Var_null(G_{q,a}) <= 2*M*L*s0^2`, and with
   `M = L/q + O(1)` this gives `Theta(L^2*s0^2/q)`. The proof derives the
   formula via the indicator pairing
   `E[X_d X_{d'}]=L*s0^2*([d'==d]+[d'==-d])` and the self-paired/L/2 case.
   The formula is mathematically correct (checked independently: for the
   self-paired case `L=4,D={2}` it gives `8*s0^2`, matching direct
   expansion; for `L=10,q=3,a=0` it gives `30*s0^2`). The verifier covers
   the exact formula on small `(L,q,a)` cases including the old
   lower-bound counterexample and a self-paired case.

2. **R-PH-2 (mean structure corrected) — PASS.** The original false claim
   `E[G_{q,a}|R] = [a ≡ d0 (mod q)]` / "others mean 0" is removed. The
   repaired note states `E[G_{q,a}|R] = sum_{d in D_{q,a}} c_P(d)` and
   `E_null[G_{q,a}] = 0`, explicitly notes UD gives `c_P(d0)=c_P(-d0)=1`
   but does not force other lags to be zero, gives the finite collision
   example `P={0,1,3}, L=11, q=3` with class sums `2,2,2`, and states the
   obstruction as a variance/SNR obstruction for an `O(1)` excess rather
   than a clean unique-mean fingerprint. Corollary VAR also notes mean
   collisions only make identification harder.

3. **R-PH-3 (cost proof fixed/relabeled honestly) — PASS.** The original
   confused `O(L*L/q)` naive count and incomplete question-mark sentence
   are removed. The repaired note gives an explicit strided sliding-window
   algorithm: precompute `S_{q,a}(j)=sum_{r} chi_{j+a+r*q}` for all `j` by
   partitioning `Z_L` into `q` mod-`q` residue classes, computing a cyclic
   sliding window over each class in `O(L/q)` work (`O(L)` total), then
   evaluating `G_{q,a}=sum_j chi_j*S_{q,a}(j)` in one `O(L)` pass; total
   `O(L)` per `(q,a)`, `O(qL)` per modulus. The `a ≡ 0 (mod q)` / `d=0`
   exclusion is mentioned. The lemma header is labeled `[proved,
   variance/mean; cost algorithm given]` and the cost bullet is labeled
   `[proved]`. The algorithm is coherent (a standard strided cyclic
   sliding-window decomposition); no contradiction was found.

4. **R-PH-4 (B_snr / VAR SNR obstruction formula fixed) — PASS.** The
   repaired Proposition VAR uses the correct ALV variance scale/bounds
   (`L*M*s0^2 <= Var_null <= 2*L*M*s0^2`, `M=L/q+O(1)`), defines excess
   `Delta_{q,a}` without assuming non-containing means are zero, states
   the max-of-`q` Gaussian threshold as standard/heuristic-lemma-needed
   (not silently proved), and derives
   `q/ln q >= c_2 * L/(u+ln L)` hence
   `q = Omega(L ln ln L/(u+ln L))` (not exact `q=Theta(L)`). The
   conclusion is preserved: `O(L)` work allows only `q=O(1)`, giving SNR
   `O((u+ln L)/L)=o(1)`. Corollary VAR is marked conditional on the
   standard max-Gaussian threshold.

5. **R-PH-5 (verifier catches old wrong bounds/formulas) — PASS.** The
   repaired `scripts/verify_506_periodicrunh.py` adds
   `check_alv_formula` (exact ALV formula on small cases including
   `(10,3,0),(10,2,0),(10,4,0),(6,2,0),(4,2,0),(9,3,0),(11,2,1)`),
   `check_old_bound_counterexample` (old lower bound fails at
   `(10,3,0)`, old upper bound fails at `(5,3,1)`, ALV bounds hold), and
   `check_mean_collision_counterexample` (`P={0,1,3},L=11,q=3` gives
   class sums `2,2,2`). It also states the `n_reads = L*(u+ln L)`
   middle-scale choice and keeps CRT/SNR/threshold/cost/constants checks.
   The independent `scripts/verify_506_periodicrunh_audit.py` performs
   the corresponding ALV/old-bound/mean-collision/CRT/SNR checks.
   Both support `--mutate` and fail under mutation.

## Scope/claims check

- Exactly `epsilon = 1/20` throughout; no other noise rates. PASS.
- No milestone-2 closure claim. The note states "No leaf label is changed
  and milestone 2 is not claimed", "Neither item is a lower bound..." and
  repeats "no impossibility theorem; no milestone 2 completion claim" in
  sections 4 and ledger. PASS.
- Obstruction labels honest: VAR is arithmetic/variance-SNR with the
  max-Gaussian threshold explicitly marked standard/heuristic-lemma-needed;
  Corollary VAR is conditional on that threshold; mean-collision caveat is
  explicit. PASS.
- Status remains "research note; not audited; not Lean-checked" (this audit
  is an external review note, not Lean verification). PASS.

## Merge-cleanliness

The target repair branch is **not merge-clean onto current
`origin/optimal-noisy`**. Evidence:

- `92b019a7` parent is `34123e23` (`Add periodicrunh-506...`).
- `merge-base(origin/optimal-noisy, 92b019a7) = 1fe7df28`.
- `origin/optimal-noisy` is ahead of `92b019a7` by commits including
  `472819d8 Integrate contest-residuals audit PASS (2ca53181) (merge 574)`,
  `c060bfa9 Integrate contest-residuals-beyond note (2c6b22d1) (merge 574)`,
  `2ca53181`, `1449446a`, `ffc35f01` (merge 573), `5806cc26`/`f4a5d7aa`
  (merge 572), `8b24ec1b`, `7495391a`, `a84eeb08`.
- The repair branch adds only `34123e23` and `92b019a7` atop `1fe7df28`
  and does not contain those later `origin/optimal-noisy` merges/commits.
- The target note/verifier files at `92b019a7` themselves do not show
  textual conflict markers; the issue is branch base/lineage, not an
  in-file conflict.

## Minor repairs remaining (do not block R-PH verdict)

- **Minor R1 (stale ledger branch/commit):** the repaired note ledger still
  says `Branch and commit. research/506-s51-periodicrunh4-20261225 ...`
  but the audited repair is on
  `research/506-s51-periodicrunhrepair-20261226` at `92b019a7`. Update the
  ledger to name the repair branch/commit (and keep original context as
  needed).
- **Minor R2 (dangling evidence reference):** the repaired note evidence
  cites `docs/research/periodicrunh-506-review.md (be497972)`, but that
  review file is not present in commit `92b019a7` / the repair branch.
  Either include/carry the review file in the integrated branch or rephrase
  the evidence to identify the review by branch/commit without a local path.
- **Minor R3 (verifier mention):** the note's Verifier section names only
  `scripts/verify_506_periodicrunh.py`; it could also mention
  `scripts/verify_506_periodicrunh_audit.py` since that script is part of
  the audited repair commit.

## Exact command evidence

Run in this audit worktree (target scripts extracted from `92b019a7`):

    $ python3 -I /tmp/opencode/verify_506_periodicrunh.py
    OK: constants S0 = 0.0545280612244898 S0^2 = 0.002973309460901708
    OK: ALV grouped-variance formula exact on small cases
    OK: old L^2*s0^2/q bounds counterexamples (lower 10,3,0; upper 5,3,1); ALV bounds hold
    OK: UD mean-collision counterexample P={0,1,3},L=11,q=3 gives class sums 2,2,2
    OK: L=400 primes=[2, 3, 5, 7, 11] product=2310 sum=28
    OK: L=401 primes=[2, 3, 5, 7, 11] product=2310 sum=28
    OK: L=262147 primes=[2, 3, 5, 7, 11, 13, 17] product=510510 sum=58
    OK: L=400 required q/lnq>= 0.26 gives min q=2
    OK: L=401 required q/lnq>= 0.27 gives min q=2
    OK: L=262147 required q/lnq>= 100.73 gives min q=653
    OK: thresholds 2*ln(q) for q in {2,3,5,10}
    OK: grouped cost q*L < L^2 for small q
    OK: all checks passed
    EXIT:0

    $ python3 -I /tmp/opencode/verify_506_periodicrunh.py --mutate
    FAIL: 
    EXIT:1

    $ python3 -I /tmp/opencode/verify_506_periodicrunh_audit.py
    OK: ALV grouped-variance formula exact on small cases
    OK: old L^2*s0^2/q bounds violated (lower 10,3,0; upper 5,3,1)
    OK: UD does not imply only d0/-d0 have c_P(d)=1; grouped means can collide
    OK: CRT prime-product arithmetic
    OK: VAR SNR arithmetic
    OK: all periodicrunh audit checks passed
    EXIT:0

    $ python3 -I /tmp/opencode/verify_506_periodicrunh_audit.py --mutate
    FAIL: (10, 3, 0, (3, 0, 1), (3, 0, 0))
    EXIT:1

    $ python3 scripts/check-research-docs.py
    research documentation integrity checks passed
    EXIT:0

Additional inspection evidence:

    $ git log --oneline --max-count=2 92b019a7
    92b019a7 Repair periodicrunh-506 audit findings R-PH-1..R-PH-5 (#506)
    34123e23 Add periodicrunh-506: CRT/grouped-lag partial step and variance obstruction (#506)

    $ git merge-base origin/optimal-noisy 92b019a7
    1fe7df289af01c2c2b0d46d46eebb945dc9a5028

    $ git show 92b019a7:docs/research/periodicrunh-506-review.md
    fatal: path 'docs/research/periodicrunh-506-review.md' does not exist in '92b019a7'

## Evidence / files

- Target note: `docs/research/periodicrunh-506.md` at `92b019a7`.
- Target verifiers: `scripts/verify_506_periodicrunh.py`,
  `scripts/verify_506_periodicrunh_audit.py` at `92b019a7`.
- Original audit: `docs/research/periodicrunh-506-review.md` at `be497972`.
- Original note: `docs/research/periodicrunh-506.md` at `34123e23`.
- Scope lock: `docs/research/joint-input-linear-goal-506.md`.

## Ledger

**Question.** Were the R-PH-1..R-PH-5 repairs from the independent audit of
`periodicrunh-506` applied correctly on
`origin/research/506-s51-periodicrunhrepair-20261226` (`92b019a7`), and do
the repaired note/verifiers remain within #506 scope with no milestone-2
closure claim?

**Result.** PASS with minor repairs. R-PH-1..R-PH-5 are applied correctly:
ALV variance formula/bounds are exact and proven in-note, mean structure is
corrected to class-sum with an explicit UD collision counterexample, the
grouped-cost argument is now an explicit `O(L)` strided sliding-window
algorithm, and the VAR SNR obstruction uses the corrected variance scale and
an honestly caveated max-Gaussian threshold. Both target verifiers pass and
`--mutate` fails. Minor remaining metadata issues: stale ledger
branch/commit in the note, dangling local reference to the original review
file not present on the repair branch, and verifier-section omission of the
audit verifier.

**Epistemic class.** Audit judgement supported by source inspection, exact
command execution, and finite verifier runs. No Lean check. No milestone-2
completion claim.

**Assumptions.** Scope lock per `docs/research/joint-input-linear-goal-506.md`
(exactly `epsilon=1/20`, primitive circular singleton own-length L-spectrum
fibre, unknown length `h>=L>=2`, branching allowed, `n` iid uniform-start
oriented reads of common length `L`, estimator receives neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)`, worst-case word-RAM `O(nL)`). No other
noise rates and no milestone closure claimed.

**Evidence.** Commands above; target/original/audit artifacts at `92b019a7`,
`34123e23`, `be497972`; merge-base/lineage commands showing repair branch is
behind current `origin/optimal-noisy`.

**Failed approaches.** None (audit packet).

**Recommended next packet.** Apply Minor R1-R3 on top of the repaired note
(update ledger branch/commit, fix dangling review reference by carrying the
review or rephrasing, mention audit verifier in Verifier section), then
rebase/cherry-pick the repair onto current `origin/optimal-noisy` before
integration so merge lineage is clean.

**Branch and commit.** `research/506-s51-periodicrunhrepairaudit-20261226`
(audit note commit recorded by git on this branch).
