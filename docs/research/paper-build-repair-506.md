# Paper Section 8 build repair: research-note ledger statuses (#506, M4)

Status: build-repair note, 2026-12-27, written against
`origin/optimal-noisy` at `0ce10c34`. It is not a theorem claim and not a
milestone-2/3/4 closure claim. Milestones 2 and 3 remain open, so the
`epsilon = 1/20` result in Section 8 stays conditional on the open sets
`U_a` and `U_b`. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20` symmetric substitution; no other noise rate).

## 1. Defect found

Running the paper build (`sh paper/build.sh`) on `origin/optimal-noisy`
`0ce10c34` failed before LaTeX at `paper/generate-proof-links.py`:

```
ValueError: Proof links disagree with status: bal-two-meters-synthesis, partial
```

The generator enforces that a ledger row with status `kernel`,
`conditional` or `partial` (respectively "Kernel-checked", "Conditional
kernel-checked", "Partially kernel-checked") contains at least one
`\LeanProof{...}{...}` link. Six merged M4 support rows had been labelled
`partial` even though their text says they are unformalized research
notes/verifiers with no Lean proof:

- `bal-two-meters-synthesis`
- `three-block-next-o3-narrowing`
- `primary-regime-next-o2-dominant-ea`
- `band-end-anchor-next-o2-multi-shadow-ea`
- `row-constants-km-hygiene`
- `gap-map-merge-pending-bookkeeping`

No Lean declarations exist for these notes, so adding proof links would
misstate their evidence level.

## 2. Repair

- Added a non-Lean ledger status kind `note` with label
  `Research note (not Lean-checked)` in `paper/generate-proof-links.py`.
  Like `paper`/`open`/`sketch`/etc., `note` requires no `\LeanProof` link;
  unlike `partial`, it does not claim any kernel-checked component.
- Changed only the status kind of the six support rows in
  `paper/sections/b-epistemic-ledger.tex` from `partial` to `note`,
  preserving their existing no-closure/no-Lean caveat text.
- Documented the `unformalized research note` status in the introduction
  of Appendix B (`paper/sections/b-epistemic-ledger.tex`).
- Updated the three verifiers that asserted the old status token
  (`scripts/verify_506_paper_section8_part7.py`,
  `scripts/verify_506_paper_section8_part8.py`,
  `scripts/verify_506_paper_section8_row_constants.py`).
- Added a regression assertion in `paper/test-proof-links.py` that `note`
  is accepted without a Lean link and rejected with one.

No theorem, closure, scope, model, Lean source, or claims in Section 8 were
changed. In particular `U_a` and `U_b` remain nonempty and
`thm:noisy-linear-optimal-conditional` remains conditional; the six
support rows remain unformalized research notes, now labelled honestly.

## 3. Verification

- Before repair: `sh paper/build.sh` -> exit 1 with the `ValueError` above.
- After repair: `sh paper/build.sh` -> exit 0, `Output written on main.pdf
  (128 pages)`; no fatal TeX errors and no undefined
  references or citations in `paper/main.log`.
- `python3 paper/test-proof-links.py` -> 12 tests OK.
- `python3 scripts/verify_tex_reference_tokens.py` -> PASS.
- `python3 scripts/verify_506_paper_section8.py` and parts 2--8 plus
  `scripts/verify_506_paper_section8_row_constants.py` -> OK.
- `python3 scripts/check-headlines.py` -> OK (100 numbered results covered;
  133 explicit Headlines statements; 52 MainResults signatures match).
- `python3 scripts/check-research-docs.py` -> pass.
- `python3 paper/verify-proof-links.py paper/lean-proof-links.tex
  paper/main.pdf` (with Poppler `pdfinfo`/`pdftotext`) -> all declaration
  links, visible commit URL, and full date verified.

## 4. Non-claims

- Milestones 2, 3 and 4 of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) are not
  claimed complete by this note.
- Section 8 still presents the `epsilon = 1/20` statement in conditional
  form (`U_a`, `U_b` remain open); no new theorem or lower bound is added.
- No additional noise rate, fixed-`L` extension, known-length-only
  algorithm, heterogeneous read-length model, engineering benchmark or
  exact-leading-constant claim is introduced.

## Ledger

**Question.** Why did the paper build fail on `origin/optimal-noisy`
`0ce10c34`, and can the M4 Section 8 build be restored without changing
claims or fabricating Lean links?

**Result.** The build failed because six unformalized research-note rows
were labelled `partial` (which the proof-link generator requires to carry
Lean links). A new non-Lean `note` status (`Research note
(not Lean-checked)`) now labels those rows; the paper builds (128 pages)
and all Section 8/ledger/link checks pass. Scope lock and conditional
status are unchanged.

**Epistemic class.** [operational]: build, verifier and log checks recorded
here. [judgement]: status-label repair. No new mathematical claim.

**Assumptions.** Base `origin/optimal-noisy` `0ce10c34`; Guix manifest and
approved toolchain; Poppler from the local Guix store for the PDF link
check.

**Evidence.** `paper/generate-proof-links.py`,
`paper/sections/b-epistemic-ledger.tex`, `paper/test-proof-links.py`,
`scripts/verify_506_paper_section8*.py`,
`scripts/verify_tex_reference_tokens.py`, `scripts/check-headlines.py`,
`scripts/check-research-docs.py`, `paper/build.sh` (`paper/main.pdf`,
`paper/main.log`), and `paper/verify-proof-links.py`.

**Failed approaches.** Adding `\LeanProof` links for the six research
notes would have required non-existent Lean declarations; dropping the
rows would have removed existing honest evidence references. Neither was
done.

**Recommended next packet.** Continue M2 residual work and M3 Lean
assembly; once M2 is stated as one theorem, update Section 8 from
conditional to unconditional form. Do not claim milestone closure.
