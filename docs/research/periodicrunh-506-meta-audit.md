# Independent audit: periodicrunh-506 metadata repair (R1-R3)

Audit target: `docs/research/periodicrunh-506.md`,
`scripts/verify_506_periodicrunh.py`,
`scripts/verify_506_periodicrunh_audit.py` on
`origin/research/506-s51-periodicrunhrepairmeta-20261226` at commit `faa45ddc`
("Repair periodicrunh-506 metadata (R1-R3) (#506)").
Prior repair: `92b019a7` (`research/506-s51-periodicrunhrepair-20261226`).
Prior repair audit: `e83df342` (`docs/research/periodicrunh-506-repair-audit.md`,
`research/506-s51-periodicrunhrepairaudit-20261226`, verdict PASS with minor
repairs R1-R3).
Scope lock: `docs/research/joint-input-linear-goal-506.md` (issue #506,
milestone 2, exactly `epsilon = 1/20`).

This audit does **not** claim milestone 2 completion. Source facts, proofs,
finite computations and judgements are kept distinct.

## Overall verdict

**PASS.** The three requested metadata repairs (R1-R3) are applied in
`faa45ddc`, with no mathematical/content changes and no regressions in the
target verifiers.

## Metadata-fix check (R1-R3)

Compared `92b019a7..faa45ddc` (note only; both verifier scripts identical):

- `git diff --stat 92b019a7..faa45ddc -- docs/research/periodicrunh-506.md scripts/verify_506_periodicrunh.py scripts/verify_506_periodicrunh_audit.py`
  => `docs/research/periodicrunh-506.md | 20 +++++++++++++-------` (1 file changed, 13 insertions, 7 deletions).
- `git diff --unified=5 92b019a7..faa45ddc -- scripts/verify_506_periodicrunh.py scripts/verify_506_periodicrunh_audit.py`
  => empty (no script changes).

1. **R1 (stale ledger branch/commit) — PASS.** Ledger now reads:
   ``Branch and commit. `research/506-s51-periodicrunhrepairmeta-20261226` (this metadata repair);
   original note `34123e23` on `research/506-s51-periodicrunh4-20261225`, R-PH-1..R-PH-5 repair
   `92b019a7` on `research/506-s51-periodicrunhrepair-20261226`.`` This names the metadata-repair
   branch/commit and preserves original/repaired provenance.

2. **R2 (dangling review-file reference) — PASS.** Evidence no longer cites a
   local `docs/research/periodicrunh-506-review.md` path. It now identifies the
   review by commit/branch (`be497972` on `research/506-s51-periodicrunhaudit-20261226`)
   and also identifies the repair audit (`e83df342` on
   `research/506-s51-periodicrunhrepairaudit-20261226`). No dangling local path.

3. **R3 (audit verifier mention) — PASS.** Verifier section now names
   `scripts/verify_506_periodicrunh_audit.py` (and its `--mutate` check) alongside
   `scripts/verify_506_periodicrunh.py`; Evidence also names both verifiers.

## No-math-change / regression check

- The `92b019a7..faa45ddc` note diff contains only the three metadata hunks above
  (Verifier section mention, Evidence provenance text, Branch-and-commit ledger).
  No mathematical statement, proof body, formula, constant, scope line, or claim
  label was changed.
- Both verifier scripts are byte-identical between `92b019a7` and `faa45ddc`.
- Target verifiers pass on the `faa45ddc` scripts; `--mutate` fails as expected.

## Scope/claims check

- Exactly `epsilon = 1/20` remains stated; no other noise rates introduced. PASS.
- No milestone-2 closure claim. Note still states "No leaf label is changed and
  milestone 2 is not claimed" / "Neither item is a lower bound..." / "no
  impossibility theorem; no milestone 2 completion claim". PASS.
- Status remains "research note; not audited; not Lean-checked". PASS.

## Merge-cleanliness

**Merge-clean onto current `origin/optimal-noisy`.** `faa45ddc`'s parent is
`96b0e97d` (`origin/optimal-noisy` tip at audit time):

    $ git log --oneline --max-count=4 faa45ddc
    faa45ddc Repair periodicrunh-506 metadata (R1-R3) (#506)
    96b0e97d Integrate listmapv2 repair2 fix audit PASS (756a0313) (merge 576)
    e20ebf90 Integrate listmapv2 repair2 fix (c2e4c581) (merge 576)
    149a4016 Integrate leanverify repair audit PASS (e7188428) (merge 575)

    $ git merge-base origin/optimal-noisy faa45ddc
    96b0e97d881f066c099f10fbea7a85c7a92f295c

    $ git merge-base --is-ancestor faa45ddc origin/optimal-noisy; echo $?
    1  (faa45ddc is one commit ahead of optimal-noisy tip, not an ancestor)

This is the expected single-commit metadata-repair stack on top of current
`origin/optimal-noisy` (not the stale lineage noted for `92b019a7` in the
prior repair audit).

## Exact command evidence

Run in this audit worktree (`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/periodicrunhrepairmetaaudit`),
target scripts extracted from `faa45ddc` to `/tmp/opencode/`:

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

## Evidence / files

- Target note: `docs/research/periodicrunh-506.md` at `faa45ddc`.
- Target verifiers: `scripts/verify_506_periodicrunh.py`,
  `scripts/verify_506_periodicrunh_audit.py` at `faa45ddc` (identical to `92b019a7`).
- Prior repair: `92b019a7` (`research/506-s51-periodicrunhrepair-20261226`).
- Prior repair audit: `docs/research/periodicrunh-506-repair-audit.md` at `e83df342`.
- Scope lock: `docs/research/joint-input-linear-goal-506.md`.

## Ledger

**Question.** Were the R1-R3 metadata repairs from the
`periodicrunh-506-repair-audit` applied correctly on
`origin/research/506-s51-periodicrunhrepairmeta-20261226` (`faa45ddc`), with
no math changes/regressions and clean merge lineage onto `origin/optimal-noisy`?

**Result.** PASS. R1-R3 are applied (ledger branch/commit provenance updated,
dangling local review-file reference replaced by commit/branch identifiers,
audit verifier mentioned in Verifier/Evidence). The note diff is metadata-only;
both verifier scripts are unchanged from `92b019a7`. Target verifiers pass and
`--mutate` fails; `python3 scripts/check-research-docs.py` passes. No milestone-2
closure claim.

**Epistemic class.** Audit judgement supported by source diff inspection, exact
command execution, and finite verifier runs. No Lean check. No milestone-2
completion claim.

**Assumptions.** Scope lock per `docs/research/joint-input-linear-goal-506.md`
(exactly `epsilon=1/20`, primitive circular singleton own-length L-spectrum
fibre, unknown length `h>=L>=2`, branching allowed, `n` iid uniform-start
oriented reads of common length `L`, estimator receives neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)`, worst-case word-RAM `O(nL)`). No other
noise rates and no milestone closure claimed.

**Evidence.** Commands above; `git diff --stat/--unified` for `92b019a7..faa45ddc`;
merge-base/lineage commands showing `faa45ddc` parent is `96b0e97d`
(`origin/optimal-noisy` tip); target/prior artifacts at `faa45ddc`, `92b019a7`,
`e83df342`.

**Failed approaches.** None (audit packet).

**Recommended next packet.** Integration-facing: the metadata-repaired note is
merge-clean on top of current `origin/optimal-noisy`; an integrator may
cherry-pick/review `faa45ddc` (or the repair stack as appropriate) after the
usual independent review, preserving co-author trailers and Otto-signed commit
policy.

**Branch and commit.** `research/506-s51-periodicrunhrepairmetaaudit-20261226`
(audit note commit recorded by git on this branch).
