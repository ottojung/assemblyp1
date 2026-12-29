# Audit: paper Section 8 part 9 merged-note references (#506, M4)

Status: independent audit note. 2026-12-29, audited against
`origin/research/506-s51-papersec8part9-20261229` at `abeec98f12ad6be0679957d0ead0a27bf9ec0920`
(single commit `Add paper Section 8 part 9 merged-note references (#506, M4)` over
`a7ec73d38a82eb294a5ef6c29fd1fc3d4e847c0d`, which is the current
`origin/optimal-noisy` tip). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This audit does
not change the goal, does not consider other noise rates, and does not claim
general lower bounds or milestone completion.

## Audited artifact

- `paper/sections/08-algorithmic-complexity.tex` (Section 8,
  `\subsection{Merged M2 support notes and Lean support modules}`,
  `subsec:noisy-m2-support-notes`; appended paragraph referencing four merged
  `\varepsilon=1/20` research notes)
- `docs/research/paper-section8-part9-506.md` (new follow-up note on the target
  branch)
- `scripts/verify_506_paper_section8_part9.py` (new finite verifier on the
  target branch)

Cited merged artifacts checked for factual/merged status on
`origin/optimal-noisy`:

- `docs/research/bl-balanced-d2-orbit-506.md` (present; PASS-audited by
  `docs/research/bl-balanced-d2-orbit-506-audit.md`)
- `docs/research/bl-balanced-d2-orbit-506-audit.md` (present; verdict PASS)
- `docs/research/verify_506_bl_balanced_d2_orbit.py` (present; prints `OK (240318 checks)`)
- `docs/research/bl-neartwin-g01-generalk-506.md` (present; PASS-audited with
  repair R-BLNTGK-1 applied)
- `docs/research/bl-neartwin-g01-generalk-506-audit.md` (present; verdict PASS)
- `docs/research/verify_506_bl_neartwin_g01_generalk.py` (present; prints `OK`)
- `docs/research/logdet-crosslength-506.md` (present; PASS-audited with repairs
  R-LDCL-1, R-LDCL-2 applied)
- `docs/research/logdet-crosslength-506-audit.md` (present; verdict PASS with repairs)
- `docs/research/verify_506_logdet_crosslength.py` (present; prints
  `OK (487338 checks)`)
- `docs/research/logdet-equalL-506.md` (present; repaired and re-audited)
- `docs/research/logdet-equalL-506-reaudit.md` (present; verdict PASS)
- `docs/research/verify_506_logdet_equalL.py` (present; prints OK / `fails=0`)

## Verdict

**PASS (no repairs).**

The paper/ledger-style reference is factual and points to merged, PASS-audited
artifacts. It makes no new theorem or closure claim, keeps the scope lock
intact, and the target branch is a clean fast-forward over current
`origin/optimal-noisy`. The finite verifier and research-doc integrity checks
pass on the merged state. No R-P8P9-* repair is required.

## Checks performed

| Check | Result |
|---|---|
| Target branch / commit | `origin/research/506-s51-papersec8part9-20261229` at `abeec98f` (single commit over current `origin/optimal-noisy` tip `a7ec73d3`). Commit message states documentation-only pointer update, no new theorem claim, no closure claim, scope lock intact. |
| Merged/factual reference (bl-balanced-d2-orbit) | `docs/research/bl-balanced-d2-orbit-506.md`, its PASS audit, and its verifier all exist on `origin/optimal-noisy`. Paper labels (Lemma 1 closed form for `R_full(D,e1)`, Proposition 2 with `B_2(L,1)=4` i.e. `e2>=3` when `e1=1`, Corollary 3 "D=2 does not force certificate C-e2") match the note. |
| Merged/factual reference (bl-neartwin-g01-generalk) | `docs/research/bl-neartwin-g01-generalk-506.md`, its PASS audit, and its verifier all exist. Paper labels (general-`k` Cauchy--Schwarz drift bound `\beta_T(f_*)\le \mathrm{Drift}_{T,J,\mathrm{Sel}}(L)`, `B^4`/two-point sufficient conditions, obstruction `g_0=1\Rightarrow k(S,g)=1`) match the note. |
| Merged/factual reference (logdet-crosslength) | `docs/research/logdet-crosslength-506.md`, its PASS audit, and its verifier all exist. Paper labels (Lemma Q quantization on the `1/\mathrm{lcm}(h,h')` lattice, Proposition X KL bound, Proposition O coprime blow-up `lcm=hh'` with witness family `A^{h-1}C` vs. `A^hC`) match the note. |
| Merged/factual reference (logdet-equalL) | `docs/research/logdet-equalL-506.md`, its reaudit, and its verifier all exist. Paper labels (Lemma G equal-length geometric separation, Proposition B with `TV\ge \lambda/L`, `D_Bh\ge \lambda^2/(2L^2)=98/225/L^2`, KL forms, Corollary N no same-length `B=L` near-twin) match the note. |
| Merged/factual reference (paths) | All cited paths in the paper paragraph and in `docs/research/paper-section8-part9-506.md` exist on `origin/optimal-noisy`. |
| Merge-clean vs `origin/optimal-noisy` | The target's parent is exactly `origin/optimal-noisy` (`a7ec73d3`), so integration is a fast-forward from `a7ec73d3` to `abeec98f` with no conflicts. |
| Scope lock (`epsilon=1/20`) | Intact. All four cited notes are explicitly scoped to exactly `\varepsilon=1/20`. The new Section 8 paragraph is inside the existing noisy M2 support-notes block and introduces no other noise rate, no fixed-`L` extension, no known-length-only algorithm, no heterogeneous read lengths, no practical/benchmark claim, no exact-leading-constant claim, and no general lower bound. |
| No new theorem/closure claim | Intact. Each pointer states its corresponding boundary: no closure of the balanced `B=L` residual or Family I; no two-point target and no closure of the `B>L` residual; obstruction only, not closure; pairwise separation bound only, not extending to cross-length pairs. No leaf label is changed. No theorem or leaf label is changed. |
| Cross-reference validity | `Section~\ref{subsec:noisy-m2-support-notes}` resolves: the label is defined in `paper/sections/08-algorithmic-complexity.tex` at the subsection "Merged M2 support notes and Lean support modules", and the appended paragraph lies within that subsection (no intervening section/subsection heading). |
| New verifier (merged state) | `python3 scripts/verify_506_paper_section8_part9.py` -> `paper Section 8 part 9 merged-note refs verification: OK`. |
| Research-doc integrity (merged state) | `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`. |
| Cited note verifiers (merged state) | `python3 -I docs/research/verify_506_bl_balanced_d2_orbit.py` -> `OK (240318 checks)`; `python3 -I docs/research/verify_506_bl_neartwin_g01_generalk.py` -> `OK`; `python3 -I docs/research/verify_506_logdet_crosslength.py` -> `OK (487338 checks)`; `python3 -I docs/research/verify_506_logdet_equalL.py` -> `OK` (`fails=0`). |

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

None. No R-P8P9-* repair is required. The paper paragraph, follow-up note, verifier, cited paths, and scope lock are correct as written. (The only prior repairs recorded by the cited notes' own audits are R-BLNTGK-1, R-LDCL-1, and R-LDCL-2, all already applied in the merged note versions referenced by the target; they do not affect the paper pointer's labels or boundaries.)

## Evidence

Commands run on the target branch
`origin/research/506-s51-papersec8part9-20261229` at `abeec98f`:

- `python3 scripts/verify_506_paper_section8_part9.py` ->
  `paper Section 8 part 9 merged-note refs verification: OK`.
- `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed`.
- `python3 -I docs/research/verify_506_bl_balanced_d2_orbit.py` ->
  `OK (240318 checks)`.
- `python3 -I docs/research/verify_506_bl_neartwin_g01_generalk.py` ->
  `OK`.
- `python3 -I docs/research/verify_506_logdet_crosslength.py` ->
  `OK (487338 checks)`.
- `python3 -I docs/research/verify_506_logdet_equalL.py` ->
  `OK` (`fails=0`).
- Inspected `paper/sections/08-algorithmic-complexity.tex`,
  `docs/research/paper-section8-part9-506.md`, and the cited notes/audits for
  label and number agreement.

## Ledger

**Question.** Is the `origin/research/506-s51-papersec8part9-20261229` branch
(commit `abeec98f`) a factual, merge-clean, scope-locked documentation-only
reference to four merged PASS-audited `\varepsilon=1/20` research notes
(bl-balanced-d2-orbit, bl-neartwin-g01-generalk, logdet-crosslength,
logdet-equalL repair), with no new theorem or milestone-2/3/4 closure claim?

**Result.** Yes. Verdict: PASS (no repairs). The Section 8 paragraph correctly
cites `docs/research/bl-balanced-d2-orbit-506.md` (Lemma 1, Proposition 2 with
`B_2(L,1)=4`, Corollary 3), `docs/research/bl-neartwin-g01-generalk-506.md`
(general-`k` drift bound, `B^4`/two-point sufficient conditions, obstruction
`g_0=1\Rightarrow k=1`), `docs/research/logdet-crosslength-506.md` (Lemma Q,
Proposition X, Proposition O with witness `A^{h-1}C` vs. `A^hC`), and
`docs/research/logdet-equalL-506.md` (Lemma G, Proposition B, Corollary N),
each with its PASS audit/reaudit and verifier. Each pointer states its boundary
(no closure of balanced residual/Family I; no two-point target or `B>L`
residual closure; obstruction only; pairwise separation only, not cross-length).
No leaf label is changed. The branch is a fast-forward over current
`origin/optimal-noisy`. No R-P8P9-* repair is required.

**Epistemic class.** [proved/verified by finite checks]: fast-forward merge
cleanliness, verifier execution, research-doc integrity, cited note verifiers.
[source-fact]: the cited notes, audits, and verifiers exist on
`origin/optimal-noisy` with the recorded labels and numbers. No new theorem,
computation, or proof is claimed by this audit; no Lean checked. The audited
artifact itself is [judgement/source-fact] documentation.

**Assumptions.** Scope lock from
`docs/research/joint-input-linear-goal-506.md` applies (exactly
`\varepsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre truths, unknown length `h >= L >= 2`, branching, common variable read
length `L`, `n` iid uniform-start oriented reads, estimator gets neither `h`
nor `B`, target `N_A <= C N^*(B,L,delta)` uniformly, worst-case word-RAM
`O(nL)`). The audit treats the merged notes and their PASS audits/reaudit as
authoritative source facts for their recorded labels, counts, and narrowings.

**Evidence.** Fast-forward `a7ec73d3..abeec98f` with no conflicts;
`scripts/verify_506_paper_section8_part9.py` -> OK;
`scripts/check-research-docs.py` -> `research documentation integrity checks
passed`; `docs/research/verify_506_bl_balanced_d2_orbit.py` -> `OK (240318 checks)`;
`docs/research/verify_506_bl_neartwin_g01_generalk.py` -> `OK`;
`docs/research/verify_506_logdet_crosslength.py` -> `OK (487338 checks)`;
`docs/research/verify_506_logdet_equalL.py` -> `OK` (`fails=0`). Inspected
merged notes and audits.

**Failed approaches.** None. No repair required to the paper, follow-up note,
verifier, or cited artifacts.

**Recommended next packet.** Continue the M4 publication-readiness sequence with
the next Section 8 part if any; otherwise proceed to M2 residual work and
M3/M4 obligations per the scope lock. This audit closes the Section 8 part 9
reference health check.

**Branch and commit.** Branch: `research/506-s51-papersec8part9audit-20261229`
(based on `origin/optimal-noisy`). Commit: (this commit). Push target:
`origin/research/506-s51-papersec8part9audit-20261229` (verify via
`git ls-remote`).
