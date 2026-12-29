# Paper build check 2: current Section 8 state (#506, M4 support)

Status: operational paper-build check, 2026-12-29, written against
`origin/optimal-noisy` at `d98b3f27`. It is not a theorem claim, not a
proof, and not a milestone-2/3/4 closure claim. Milestones 2 and 3 remain
open, so the `epsilon = 1/20` result in Section 8 stays conditional on the
open sets `U_a` and `U_b`. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20` symmetric substitution; no other noise rate). Companion to
[paper-build-506.md](paper-build-506.md).

## Scope of this packet

Small support packet only: confirm that the paper builds in the current
Section 8 state on `origin/optimal-noisy`. No new theorem claim, no Section 8
text change, no Lean change, and no D29/full Lean check was run.

## Build attempt

- Working directory: `paper/` in this worktree.
- Exact command:
  `cd /mnt/slow-drive/workspace/assemblyp1-session51-20261223/m4buildcheck2_506/paper && timeout 590 ./build.sh`
  (full form: `timeout 590 ./build.sh > /tmp/opencode/paperbuild2.log 2>&1`).
- Toolchain observed on PATH before the attempt: `latexmk` absent,
  `pdflatex` absent, `biber` absent; `guix` present at
  `/var/guix/profiles/per-user/root/current-guix/bin/guix`.
- The build script (`paper/build.sh`) ran `python3 generate-proof-links.py`,
  then created/used the local Guix profile from `paper/manifest.scm` and ran
  `latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex`.

## Outcome

**PASS** (exit code 0).

`latexmk` completed and produced `paper/main.pdf` (129 pages, 1147914 bytes).
No LaTeX error was observed in the captured output. The captured log contains
only ordinary `Underfull`/`Overfull` box notices and pre-existing undefined
cross-reference warnings (for example `sec:clean-sharp-error`,
`thm:clean-sharp-error`, `cor:conditional-bridging-error`,
`prop:clean-unit-exact-error`); these are warnings, not errors, and did not
prevent completion.

## Log excerpt (tail)

```text
Output written on main.pdf (129 pages, 1147914 bytes).
Transcript written on main.log.
Latexmk: Getting log file 'main.log'
Latexmk: Examining 'main.fls'
Latexmk: Examining 'main.log'
Latexmk: Found input bbl file 'main.bbl'
Latexmk: Log file says output to 'main.pdf'
Latexmk: Using biber to make bibliography file(s).
Latexmk: Bibliography file(s) from .bcf file:
  references.bib
Sources for biber
  references.bib
  main.bcf
Latexmk: All targets (main.pdf) are up-to-date
```

## Notes

- The build was not a "missing toolchain" case in this environment: Guix
  supplied the TeX toolchain through `paper/manifest.scm`. If Guix/substitutes
  were absent, the same command would fail before LaTeX; that would be recorded
  as a toolchain/environment failure, not as a paper-source failure.
- Generated build artifacts (`paper/.guix-profile*`, `paper/main.pdf`,
  LaTeX aux/log files) are gitignored and were not committed.
- No D29/full Lean check was run, per the scope of this packet.

## Ledger

**Question.** Does the paper build in the current Section 8 state on
`origin/optimal-noisy`?

**Result.** Yes. `paper/build.sh` completed successfully (exit 0) and produced
`main.pdf` (129 pages, 1147914 bytes).

**Epistemic class.** [operational]: local build command and captured log
excerpt. No new mathematical claim.

**Assumptions.** Base `origin/optimal-noisy` `d98b3f27`; Guix available and
`paper/manifest.scm` resolvable in this environment; no source edits.

**Evidence.** Command and tail log excerpt recorded above; `paper/main.pdf`
produced by the run.

**Failed approaches.** None. No source fix was needed.

**Recommended next packet.** Continue M2 residual work and M3/M4 obligations
per the scope lock; treat this only as a build-health check.

**Branch/commit.** `research/506-s51-m4paperbuild2-20261229` (see commit
message for the signed commit hash).
