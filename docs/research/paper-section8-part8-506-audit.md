# Audit: paper Section 8 part 8 band-end-anchor-next reference (#506, M4)

Status: independent audit note. 2026-12-27, audited against
`origin/research/506-s51-papersec8part8-20261226` at
`af678ccc7f74ca2b55532274514a1bd7afd53788` (single commit
`docs: reference merged band-end-anchor next obstruction in paper Section 8 (#506)`
over `70272eb1ce72777f17b9e6202090b07125acbc8d`, which is the current
`origin/optimal-noisy` tip). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This audit does
not change the goal, does not consider other noise rates, and does not claim
general lower bounds or milestone completion.

## Audited artifact

- `paper/sections/08-algorithmic-complexity.tex` (Section 8,
  `\subsection{Merged M2 support notes and Lean support modules}`,
  `subsec:noisy-m2-support-notes`; appended paragraph on the band-end-anchor
  next multi-shadow EA obstruction note)
- `paper/sections/b-epistemic-ledger.tex` (ledger row
  `band-end-anchor-next-o2-multi-shadow-ea`)
- `scripts/verify_506_paper_section8_part8.py`
- `docs/research/paper-section8-part8-bandendanchornext-506.md` (new
  follow-up note on the target branch)

Cited merged artifacts checked for factual/merged status on
`origin/optimal-noisy`:

- `docs/research/band-end-anchor-next-506.md` (present; PASS-audited by
  `docs/research/band-end-anchor-next-506-audit.md`)
- `docs/research/band-end-anchor-next-506-audit.md` (present; verdict PASS)
- `docs/research/verify_506_band_end_anchor_next.py` (present; prints `OK`)

## Verdict

**PASS with repairs.**

The paper/ledger reference is factual and points to merged, PASS-audited
artifacts. It makes no new theorem or closure claim, keeps the scope lock
intact, and the target branch is merge-clean (in fact a fast-forward) against
current `origin/optimal-noisy`. The finite verifier and research-doc integrity
checks pass on the merged state. One small hygiene repair is required in the
new follow-up note: it ends with stray shell heredoc/echo lines and no trailing
newline (see "Repairs").

## Checks performed

| Check | Result |
|---|---|
| Target branch / commit | `origin/research/506-s51-papersec8part8-20261226` at `af678ccc` (single commit over current `origin/optimal-noisy` tip `70272eb1`). Commit message states documentation-only follow-up, no new theorem claim, no closure claim, scope lock intact. |
| Merged/factual reference (band note) | `docs/research/band-end-anchor-next-506.md`, its PASS audit, and its verifier all exist on `origin/optimal-noisy`. The audit verdict is PASS and records Witness BEA-OBS (`S = A^{1000} C A^{300} C A^{200} C`, `L=1000`, `h=1503`), `c(U)=1`, `c(R(U))=3`, zero EA certificates over 966 offsets. Paper/ledger labels and numbers match the note and audit. |
| Merged/factual reference (paths) | All three cited paths in the paper paragraph and ledger row (`docs/research/band-end-anchor-next-506.md`, `...-audit.md`, `verify_506_band_end_anchor_next.py`) exist on `origin/optimal-noisy`. |
| Merge-clean vs `origin/optimal-noisy` | The target's parent is exactly `origin/optimal-noisy` (`70272eb1`), so integration is a fast-forward from `70272eb1` to `af678ccc` with no conflicts. A fast-forward update in this worktree (`git merge --no-edit origin/...`) updated all four files cleanly and was then reset; no conflict markers or manual resolution were needed. Files added on `origin/optimal-noisy` after any earlier branch point are retained. |
| Scope lock (`epsilon=1/20`) | Intact. The cited band-end-anchor-next note is explicitly scoped to exactly `epsilon = 1/20`. The new Section 8 paragraph is inside the existing noisy M2 support-notes block and introduces no other noise rate, no fixed-`L` extension, no known-length-only algorithm, no heterogeneous read lengths, no practical/benchmark claim, no exact-leading-constant claim, and no general lower bound. |
| No new theorem/closure claim | Intact. Section 8 says the note "eliminates no obstruction by itself", "gives no completeness theorem for `\mathrm{EA}_k` on all band candidate heads, no closure of band `L<h<2L`, no lower-bound claim, and no change to `\mathcal U_a` or `\mathcal U_b`." The ledger row is `\LedgerStatus{...}{partial}` and states "no milestone-2 closure and no lower-bound claim." No theorem or leaf label is changed. |
| Cross-reference validity | `Section~\ref{subsec:noisy-m2-support-notes}` resolves: the label is defined in `paper/sections/08-algorithmic-complexity.tex` at the subsection "Merged M2 support notes and Lean support modules", and the appended paragraph lies within that subsection. |
| New verifier (merged state) | `python3 scripts/verify_506_paper_section8_part8.py` -> `paper Section 8 part 8 band-end-anchor-next refs verification: OK`. |
| Section 8 regression verifiers (merged state) | `verify_506_paper_section8.py` OK; part 2 OK; part 3 OK; part 4 OK; part 5 OK; part 6 OK; part 7 OK; part 8 OK; row-constants OK. |
| Cited note verifier (merged state) | `python3 -I docs/research/verify_506_band_end_anchor_next.py` -> `OK` (blocks [A], [B], [C], [L]). |
| Research-doc integrity (merged state) | `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`. |

## Scope-lock confirmation

- Exactly `epsilon = 1/20` only: yes (inherited; reference adds no other rate).
- Primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h >= L >= 2`: unchanged.
- Branching allowed; `n` iid uniform-start oriented reads of common length `L`: unchanged.
- Estimator gets neither `h` nor `B`: unchanged.
- Target `N_A <= C N^*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`, sufficiently large sample sizes: unchanged.
- Worst-case word-RAM `O(nL)`: unchanged.
- No other noise rates / fixed-`L` extension / known-length-only / heterogeneous lengths / practical-benchmark / exact-leading-constant / general-lower-bound / completion claim: yes.
- No closure / no milestone completion claim: explicit.

## Repairs

1. **Stray shell lines in the new follow-up note (content hygiene).**
   `docs/research/paper-section8-part8-bandendanchornext-506.md` ends with two
   unintended lines,

   ```
   PYEOF
   echo created
   ```

   (with no trailing newline), left over from a heredoc. They are not part of the
   intended markdown and should be removed so the note ends after the
   `- Branch and commit: ...` ledger line with a normal trailing newline. This
   does not affect `scripts/verify_506_paper_section8_part8.py` or
   `scripts/check-research-docs.py`, both of which pass, but it pollutes the
   rendered note. **Repair required before merge/integration.**
2. No other repair is required. The paper paragraph, ledger row, verifier, and
   scope lock are correct as written.

## Evidence

Commands run on a temporary fast-forward of `origin/optimal-noisy` with
`origin/research/506-s51-papersec8part8-20261226` (reset afterward):

- `git merge --no-edit origin/research/506-s51-papersec8part8-20261226` ->
  fast-forward, `Updating 70272eb1..af678ccc`, working tree clean.
- `python3 scripts/verify_506_paper_section8_part8.py` ->
  `paper Section 8 part 8 band-end-anchor-next refs verification: OK`.
- `python3 scripts/verify_506_paper_section8.py` (and parts 2-7, row-constants)
  -> all OK.
- `python3 -I docs/research/verify_506_band_end_anchor_next.py` ->
  `[A] OK`, `[B] OK`, `[C] OK`, `[L] OK`, `OK`.
- `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed`.
- Inspected `paper/sections/08-algorithmic-complexity.tex`,
  `paper/sections/b-epistemic-ledger.tex`, and the cited band-end-anchor-next
  note/audit for label and number agreement.

## Ledger

**Question.** Is the `origin/research/506-s51-papersec8part8-20261226` branch
(commit `af678ccc`) a factual, merge-clean, scope-locked documentation-only
reference to the merged PASS-audited band-end-anchor-next multi-shadow EA
obstruction note, with no new theorem or milestone-2 closure claim?

**Result.** Yes, with one small hygiene repair. Verdict: PASS with repairs. The
Section 8 paragraph and ledger row
`band-end-anchor-next-o2-multi-shadow-ea` correctly cite
`docs/research/band-end-anchor-next-506.md`, its PASS audit, and its verifier,
with exact labels (Witness BEA-OBS, Proposition BEA-OBS, Corollary
(narrowing)) and numbers (`S = A^{1000} C A^{300} C A^{200} C`, `L=1000`,
`h=1503`, `U = A^{998} C`, `c(U)=1`, `c(R(U))=3`, 966 offsets, zero
certificates). The reference is explicitly documentation-only, gives no
completeness theorem, no band closure, no lower-bound claim, and no change to
`\mathcal U_a`/`\mathcal U_b`. The branch is a fast-forward over current
`origin/optimal-noisy`. The only repair needed is removal of stray `PYEOF` /
`echo created` lines (and adding a trailing newline) in the new follow-up note.

**Epistemic class.** [proved/verified by finite checks]: fast-forward merge
cleanliness, verifier execution, Section 8 regression verifiers, research-doc
integrity. [source-fact]: the cited band-end-anchor-next note, its PASS audit,
and its verifier exist on `origin/optimal-noisy` with the recorded labels and
numbers. No new theorem, computation, or proof is claimed by this audit; no
Lean checked. The audited artifact itself is [judgement/source-fact]
documentation.

**Assumptions.** Scope lock from
`docs/research/joint-input-linear-goal-506.md` applies (exactly
`epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre
truths, unknown length `h >= L >= 2`, branching, common variable read length
`L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor
`B`, target `N_A <= C N^*(B,L,delta)` uniformly, worst-case word-RAM
`O(nL)`). The audit treats the merged band-end-anchor-next note and its PASS
audit as authoritative source facts for their recorded labels, counts, and
narrowing.

**Evidence.** Fast-forward `70272eb1..af678ccc` with no conflicts;
`scripts/verify_506_paper_section8_part8.py` -> OK;
`scripts/verify_506_paper_section8*.py` (parts 1-7, row-constants) -> OK;
`docs/research/verify_506_band_end_anchor_next.py` -> `OK`;
`scripts/check-research-docs.py` -> `research documentation integrity checks
passed`. Inspected merged `band-end-anchor-next-506.md`,
`band-end-anchor-next-506-audit.md`, and the paper/ledger edits.

**Failed approaches.** None. No repair required to the paper, ledger, or
verifier. One optional hygiene repair is noted for the new follow-up note.

**Recommended next packet.** Apply the small hygiene repair to
`docs/research/paper-section8-part8-bandendanchornext-506.md` (remove the
stray `PYEOF` / `echo created` lines and add a trailing newline), then
re-run `python3 scripts/verify_506_paper_section8_part8.py` and
`python3 scripts/check-research-docs.py`. After that, the branch is ready for
the ordinary review/integration flow. Continue the M4 publication-readiness
sequence with the next Section 8 part if any.

**Branch and commit.** Branch: `research/506-s51-papersec8part8audit-20261226`
(based on `origin/optimal-noisy`). Commit: a59426a4 (this commit). Push target: `origin/research/506-s51-papersec8part8audit-20261226`
(verify via `git ls-remote`).
