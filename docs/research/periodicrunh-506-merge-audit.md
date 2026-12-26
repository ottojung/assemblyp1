# Independent merge-readiness audit: periodicrunh-506 repair chain

Audit target (chain named by packet):
- repair: `92b019a7` (`origin/research/506-s51-periodicrunhrepair-20261226`,
  "Repair periodicrunh-506 audit findings R-PH-1..R-PH-5 (#506)").
- repair-audit: `e83df342` (`origin/research/506-s51-periodicrunhrepairaudit-20261226`,
  `docs/research/periodicrunh-506-repair-audit.md`, verdict PASS with minor repairs R1-R3).
- metadata fix: `faa45ddc` (`origin/research/506-s51-periodicrunhrepairmeta-20261226`,
  "Repair periodicrunh-506 metadata (R1-R3) (#506)").
- metadata audit: `ff466934` (`origin/research/506-s51-periodicrunhrepairmetaaudit-20261226`,
  `docs/research/periodicrunh-506-meta-audit.md`, verdict PASS).

Scope lock: `docs/research/joint-input-linear-goal-506.md` (issue #506, milestone 2,
exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start
oriented reads of common length `L`, estimator receives neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case
word-RAM `O(nL)`). No other noise rates. No general lower bound and no milestone
completion claimed.

This audit does **not** claim milestone 2 completion. Source facts, proofs, finite
computations and judgements are kept distinct.

## Overall verdict

**PASS (merge-ready).** The metadata-audited content is merge-clean and complete for
the note + verifiers, the named verifiers pass (including `--mutate` failure), and no
mathematical regression was found. The final content is carried by `faa45ddc` on
`origin/research/506-s51-periodicrunhrepairmeta-20261226`; merge that commit/branch.

## Chain / lineage check

- `92b019a7` parent is `34123e23` (original periodicrunh note); its merge-base with
  `origin/optimal-noisy` is `1fe7df28` (stale relative to current optimal-noisy).
  `git merge-base --is-ancestor 92b019a7 origin/optimal-noisy` => false.
- `faa45ddc` parent is `96b0e97d` = current `origin/optimal-noisy` tip (fetched during
  this audit). `git merge-base --is-ancestor origin/optimal-noisy faa45ddc` => true;
  `git merge-base --is-ancestor faa45ddc origin/optimal-noisy` => false. So `faa45ddc`
  is exactly one commit ahead of current `origin/optimal-noisy` (fast-forward/clean).
- `faa45ddc` is **not** a descendant of `92b019a7` (`git merge-base --is-ancestor
  92b019a7 faa45ddc` => false). It is a content-carrying metadata-repair commit on top
  of optimal-noisy whose note+verifier content equals `92b019a7` plus the R1-R3 metadata
  fixes (see diff below). This means the repair lineage (34123e23 -> 92b019a7) is
  superseded for integration by `faa45ddc`; do not merge the stale repair branch.
- Audit commits `e83df342` and `ff466934` are separate audit-note commits (they record
  review verdicts); they are not the content to integrate into optimal-noisy.

## Completeness / merge-cleanliness

Files carried by final content commit `faa45ddc`:
- `docs/research/periodicrunh-506.md`
- `scripts/verify_506_periodicrunh.py`
- `scripts/verify_506_periodicrunh_audit.py`

The note's local markdown references resolve on `origin/optimal-noisy`:
`joint-input-linear-goal-506.md`, `spread-near-constant-proposer-506.md`,
`spread-nearl-506.md`, `spread-obstruction-506.md` all present. No dangling local
review-file path remains (R2). The Verifier section names both verifiers (R3). The
ledger names the metadata-repair branch/commit and preserves original/repair provenance
(R1).

Merge-cleanliness: parent is current `origin/optimal-noisy` tip `96b0e97d`; no rebase
needed. Merging `faa45ddc` (or its branch) into `origin/optimal-noisy` is a
fast-forward.

## No-math-regression check

`git diff --unified=5 92b019a7..faa45ddc -- docs/research/periodicrunh-506.md` shows
only the three metadata hunks (Verifier audit-verifier mention, Evidence provenance
text, Branch-and-commit ledger) — 20 lines changed, 13 insertions, 7 deletions. No
formula, proof body, constant, scope line, or claim label changed.

`git diff --name-only 92b019a7..faa45ddc -- scripts/verify_506_periodicrunh.py scripts/verify_506_periodicrunh_audit.py`
is empty: both verifier scripts are byte-identical to the repaired `92b019a7` versions.

## Verifier evidence (run on extracted `faa45ddc` scripts)

    $ python3 -I /tmp/opencode/periodicrunh-merge-audit/verify_506_periodicrunh.py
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

    $ python3 -I /tmp/opencode/periodicrunh-merge-audit/verify_506_periodicrunh.py --mutate
    FAIL: 
    EXIT:1

    $ python3 -I /tmp/opencode/periodicrunh-merge-audit/verify_506_periodicrunh_audit.py
    OK: ALV grouped-variance formula exact on small cases
    OK: old L^2*s0^2/q bounds violated (lower 10,3,0; upper 5,3,1)
    OK: UD does not imply only d0/-d0 have c_P(d)=1; grouped means can collide
    OK: CRT prime-product arithmetic
    OK: VAR SNR arithmetic
    OK: all periodicrunh audit checks passed
    EXIT:0

    $ python3 -I /tmp/opencode/periodicrunh-merge-audit/verify_506_periodicrunh_audit.py --mutate
    FAIL: (10, 3, 0, (3, 0, 1), (3, 0, 0))
    EXIT:1

## Scope/claims check

- Exactly `epsilon = 1/20` only; no other noise rates. PASS.
- No milestone-2 closure claim; note states "No leaf label is changed and milestone 2
  is not claimed" / "no impossibility theorem; no milestone 2 completion claim". PASS.
- Status remains "research note; not audited; not Lean-checked" (this is an audit note,
  not Lean verification). PASS.
- Obstruction is stated as variance/SNR with standard max-Gaussian threshold caveat,
  not as an impossibility theorem. PASS.

## Explicit merge instruction

**Merge `faa45ddc` (`origin/research/506-s51-periodicrunhrepairmeta-20261226`) into
`origin/optimal-noisy`.** This is the final content commit: it carries the complete
repaired+metadata-fixed note and both verifiers as a single fast-forward commit on top
of current `origin/optimal-noisy` (`96b0e97d`).

Do **not** merge `92b019a7` / `origin/research/506-s51-periodicrunhrepair-20261226`
directly: it is based on stale `1fe7df28` (behind current optimal-noisy) and is
content-superseded by `faa45ddc`. The audit commits `e83df342` and `ff466934` are
review records, not integration content.

Integration should follow the repository's Otto-signed, co-author-preserving workflow
per AGENTS.md (the integrator credits the actual contributor and preserves existing
co-author trailers).

## Evidence / files

- Final content: `docs/research/periodicrunh-506.md`,
  `scripts/verify_506_periodicrunh.py`, `scripts/verify_506_periodicrunh_audit.py` at
  `faa45ddc` (`origin/research/506-s51-periodicrunhrepairmeta-20261226`).
- Repair content: same files at `92b019a7` (`origin/research/506-s51-periodicrunhrepair-20261226`).
- Repair audit: `docs/research/periodicrunh-506-repair-audit.md` at `e83df342`.
- Metadata audit: `docs/research/periodicrunh-506-meta-audit.md` at `ff466934`.
- Scope lock: `docs/research/joint-input-linear-goal-506.md`.

## Ledger

**Question.** Is the periodicrunh-506 repair chain (repair 92b019a7, repair-audit
e83df342, metadata fix faa45ddc, metadata audit ff466934) merge-ready as final content
for the note + verifiers, and which branch/commit carries that final content?

**Result.** PASS (merge-ready). `faa45ddc` on
`origin/research/506-s51-periodicrunhrepairmeta-20261226` carries the complete final
content (note + both verifiers). It is one commit ahead of current
`origin/optimal-noisy` (`96b0e97d`) and fast-forward/merge-clean. The diff from the
repaired `92b019a7` content is metadata-only (R1-R3); both verifiers are byte-identical
to `92b019a7` and pass, with `--mutate` failing. No math regression and no scope/claim
violation found. Do not merge the stale repair branch `92b019a7` (based on `1fe7df28`).

**Epistemic class.** Audit judgement supported by source/lineage inspection, diff
inspection, and exact command execution of both verifiers (`--mutate` included). No
Lean check. No milestone-2 completion claim.

**Assumptions.** Scope lock per `docs/research/joint-input-linear-goal-506.md`
(exactly `epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre,
unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads
of common length `L`, estimator receives neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)`, worst-case word-RAM `O(nL)`). No other noise rates and no
milestone closure claimed.

**Evidence.** Commands above; `git show`/`git diff`/`git merge-base`/`git ls-tree`
inspection for `92b019a7`, `e83df342`, `faa45ddc`, `ff466934`,
`origin/optimal-noisy`; verifier runs on scripts extracted from `faa45ddc`.

**Failed approaches.** None (audit packet).

**Recommended next packet.** Integration-facing: cherry-pick/merge `faa45ddc`
(`origin/research/506-s51-periodicrunhrepairmeta-20261226`) into `origin/optimal-noisy`
with Otto-signed commit and preserved co-author trailers; no content changes needed.

**Branch and commit.** `research/506-s51-periodicrunhchainmergeaudit-20261226`
(audit note commit recorded by git on this branch).
