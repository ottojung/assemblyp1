# Paper Section 8 refresh pointer audit (#506, M4 support, epsilon=1/20 only)

Status: **audit note (PASS)**; not Lean-checked; no milestone 2 closure claim.

## Target

- Branch: `origin/m4-sec8-note-pointers-506`
- Commit: `051e31cbaf97a41c4f79e7ebfa10630ea1b4e625` ("Paper Sec 8: point to merged M2 residual boundary notes")
- Base: `origin/optimal-noisy` (`73bfc21a`, same as target parent)
- Scope file audited: `paper/sections/08-algorithmic-complexity.tex` only (one-file diff, +22 lines)
- Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2, exactly `epsilon=1/20` only)

## Checklist

### 1. Pointers factual and conservative (no closure claim, no scope drift)?

**PASS.** The added paragraph is explicitly framed as "Additional merged M2 boundary notes (all $\varepsilon=1/20$; pointers only, no closure claim)..." and stays inside the M2 epsilon=1/20 scope. No other noise rate, no general lower bound, and no milestone-2 completion/closure claim is introduced.

Per-pointer fact check against the cited notes on `origin/optimal-noisy`:

| Pointer claim (paper Sec 8.6) | Cited note evidence | Verdict |
|---|---|---|
| `bl-balanced-residual-506.md` "states what remains open in the $B=L$ balanced equal-composition case after existing notes..." | Note title/ledger: "`B=L` balanced residual: explicit boundary after existing notes (#506, exactly `epsilon=1/20`)"; §2 separates E1-E7 excluded/proved and O1-O3 open; scope is equal-composition balanced length-L pairs (`n_a(S)=n_a(g)=L/4`). | factual |
| "...separates excluded/open cases and records an explicit sufficient certificate (BAL-BL-SEP, e.g. $\beta(g,S)\le 0.40$ or $e_{(2)}\ge d2_{\log}(L)$) that would close that balanced residual, with no witness or closure claim." | §3 defines Certificate BAL-BL-SEP with equivalent forms (C-beta) $\beta(g,S)<=0.40$ and (C-e2) $e_{(2)}(g,S) >= d2_{log}(L)$; states "sufficient, explicit" / "would close the residual"; §4 states "No claim that balanced non-SEP* pairs do not exist. No closure of Family I, the B=L residual, or milestone 2." | factual/conservative |
| `contest-residual-certificate-506.md` "gives a finite checklist/certificate format that would discharge a pair from the remaining $B>L$ near-twin contest residual $R_{B>L}$..." | Note title/intro: "finite checklist/certificate note... that would discharge a pair from the remaining `B>L` near-twin contest residual `R_{B>L}`..."; §3-§4 give finite inputs and pass/fail checklist. | factual |
| "...(a certificate format only, not a uniform discharge)." | Intro: "It is a certificate format: a passing certificate discharges the certified pair; it does **not** claim that any residual pair exists, that every residual pair admits such a certificate, or that milestone 2 is closed." Also "Discharging one pair does not discharge `R_{B>L}`." | factual/conservative |
| `km-hygiene-row29-506.md` "restates the quantified $K_M$ bound and the row-29/$K_M$ dependency and makes $B$-independence and word-RAM dependence explicit (proof hygiene, no new mathematics)." | Note purpose: "This note only restates/cites the existing quantified `K_M` bound and makes the row-29 dependency, B-independence, and word-RAM dependence explicit. No new mathematical claim is introduced."; sections "Row-29 / K_M dependency (restated)", "Explicit quantified K_M (cited, no new math)", "B-independence / word-RAM dependence (explicit)". | factual/conservative |
| `spread-nearperiodic-hL-506.md` "isolates the exact $h=L$ near-periodic boundary left by the direct-correlation note, giving an explicit obstruction/witness-family boundary; it does not close the subcase." | Note intro: "isolates the exact `h = L` near-periodic boundary left by the direct-correlation note..."; §B states exact boundary left open; §C gives explicit finite witness family / obstruction; "No leaf label is changed and milestone 2 is not claimed."; conclusion "Closing the subcase would require..." (open). | factual/conservative |

Scope-drift check: all four notes are #506 M2, `epsilon=1/20`, same model/uniformity assumptions as the scope lock. The paper pointer mentions $B=L$ and $B>L$ residuals inside that scope (not a new noise/rate/model). No drift.

Minor non-blocking observation: `spread-nearperiodic-hL-506.md` is self-labelled "Status: research note; not audited; not Lean-checked." The paper pointer is conservative ("boundary note", "does not close the subcase") and does not claim audit/Lean status, so this is not a closure/scope error; it is consistent with the note's own status. No repair needed.

### 2. Cited note filenames exist on optimal-noisy?

**PASS.** All four cited files exist on `origin/optimal-noisy` (and therefore on the target branch, which is one commit ahead of optimal-noisy):

- `docs/research/bl-balanced-residual-506.md` — present
- `docs/research/contest-residual-certificate-506.md` — present
- `docs/research/km-hygiene-row29-506.md` — present
- `docs/research/spread-nearperiodic-hL-506.md` — present

### 3. `python3 scripts/check-research-docs.py` passes?

**PASS.** Ran on the audit worktree (based on `origin/optimal-noisy`): `research documentation integrity checks passed`.

### 4. Lightweight paper build check (no D29 / no full Lean)?

**NOT FEASIBLE (toolchain unavailable in this environment).** `paper/build.sh` requires a Guix TeX profile (`paper/.guix-profile/bin/latexmk`) or system `latexmk`/`pdflatex`; neither is available in this worktree/environment, and installing a TeX toolchain via Guix would not be lightweight. No D29/full Lean was run.

Basic static sanity check performed on the target-branch version of `paper/sections/08-algorithmic-complexity.tex`: braces balanced (309 open / 309 close), the four cited filenames appear exactly as written, no stray underscore-escaping issue (filenames use hyphens), and the added block contains the explicit "no closure claim" / "pointers only" markers.

## Verdict

**PASS** (checklist items 1-3 pass; item 4 lightweight build not feasible in this environment, static sanity check performed). No R-P8R-* repairs needed.

## Evidence

- Target diff inspected: `git show --unified=20 origin/m4-sec8-note-pointers-506 -- paper/sections/08-algorithmic-complexity.tex`
- Cited notes read on `origin/optimal-noisy`: `bl-balanced-residual-506.md`, `contest-residual-certificate-506.md`, `km-hygiene-row29-506.md`, `spread-nearperiodic-hL-506.md`
- File existence: `git cat-file -e origin/optimal-noisy:<path>` for all four cited notes (all OK)
- `python3 scripts/check-research-docs.py` => `research documentation integrity checks passed`
- Static tex sanity check (python, braces/strings) on target-branch file: balanced braces, all cited strings present
- Finite verifier: `python3 -I docs/research/verify_506_paper_section8_refresh_audit.py` => `OK` (notes evidence + target-ref pointer block + brace balance); `--mutate` => `MUTATION FAIL`
- Paper build: not feasible (no `latexmk`/`pdflatex`, no `paper/.guix-profile`)

## Ledger

- Question: Is the Section 8 pointer refresh on `origin/m4-sec8-note-pointers-506` factual, conservative, and in-scope (epsilon=1/20, no closure claim), with cited notes present and docs checks passing?
- Result: PASS. The four pointers accurately summarize the cited merged M2 boundary notes and preserve scope/closure caveats; all cited note files exist on optimal-noisy; research-docs check passes; paper build not feasible here but static sanity check is clean.
- Epistemic class: audit of documentary pointers against cited note contents and repository checks (not a mathematical proof audit, not Lean-checked).
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); target branch is evaluated as-is at 051e31cb.
- Evidence: commands/output summarized above; see this note's checklist table.
- Failed approaches: none (no repair needed).
- Recommended next packet: if a TeX toolchain is available, run `paper/build.sh` (or at least `latexmk -pdf` for `paper/main.tex`) to confirm the new paragraph compiles in full paper context; otherwise accept static sanity + CI paper build as confirmation.
- Branch: `research/506-s51-sec8-refresh-audit-20261228`
- Commit: (this commit)
