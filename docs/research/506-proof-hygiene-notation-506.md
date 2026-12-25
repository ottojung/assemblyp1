# #506 M2 proof hygiene: unified notation table for new meter/obstruction notes

Status: small hygiene note (no math changes). 2026-12-25, written against
`origin/optimal-noisy` at `4a81c40b`. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only,
exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre, unknown `h >= L >= 2`, common read length `L`, `n` iid uniform-start
oriented reads, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`). No closure claim for milestone 2.
No mathematical claim is changed by this note.

## Purpose

The notes merged for the #506 milestone-2 obstruction/meter fronts
([spread-obstruction-506.md](spread-obstruction-506.md),
[bal-meter-506.md](bal-meter-506.md),
[two-meter-506.md](two-meter-506.md),
[band-two-block-506.md](band-two-block-506.md),
[three-block-o3-506.md](three-block-o3-506.md)) and the cross-link note
[506-proof-hygiene-meters-506.md](506-proof-hygiene-meters-506.md) reuse a small
set of letters for unrelated objects. This note proposes a single unified
notation table for the colliding symbols `D_v`, `D_end`, `D_S`, `C`, `S`,
`R1`/`R2`, and the "branch `m`"/"branch `s`" names, so that future notes can
avoid the collisions without renaming anything in the already merged notes.
It is a notation proposal only; it does not edit any merged note and does not
change any proof.

## Cross-links (note -> symbol families it defines)

| Note | Defines / uses | Colliding symbols present |
| --- | --- | --- |
| [two-meter-506.md](two-meter-506.md) | weighted multi-run meter (Lemma WM), Obstructions O-TWO-LCM, O-TWO-BAL | `D_v`, `C`, `S`, `S_{v,s}`, `R1`, `R2`, "branch `m`", "branch `s`" |
| [bal-meter-506.md](bal-meter-506.md) | pair meter (Lemma PM), Propositions BAL-PM, BAL-OB | `S`, `q`, `delta_q`, `m`, `p`, `C` (only as the generic family constant in scope lock) |
| [band-two-block-506.md](band-two-block-506.md) | band end-regime obstruction (Lemma B1, Witness B2, Corollary B3) | `D_end`, `D_S`, `D_full`, `D(H)`, `H_0(h)`, `k_S`, `k(H)`, `S` |
| [spread-obstruction-506.md](spread-obstruction-506.md) | SNC reduction, noise floor (Lemma NF), Proposition O | `S`, `Z`, `N_Y(d)`, `AC`, `R` (rotation) |
| [three-block-o3-506.md](three-block-o3-506.md) | three-block certificate (O3-type) | `S`, `m`, `r`, `beta` |
| [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) | family/contest map | `D(S)`, `D(S,s)`, `C` (family/tournament constant), `R0..R4`, `R1`, `R2`, `R3`, `S` |
| [506-proof-hygiene-meters-506.md](506-proof-hygiene-meters-506.md) | cross-link and collision record | all of the above (as recorded strings) |
| [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) | XREP-RM branches `m`/`s`, Lemma LM, Theorem RM | `S`, `C`, `delta_b`, "branch `m`", "branch `s`", `R1`, `R2` (XREP-RM conditions), `(R3M)`, `(R4)`, `(R5)`, `(R6+)`, `(L*)` |

## Unified notation table

The table gives, for each colliding symbol, (i) where it currently means what,
and (ii) a proposed canonical alias for future use. The canonical alias is a
superscript/qualifier form; it is a *proposal*, not a rename of existing text.

### D-family

| Current symbol | Where | Meaning there | Proposed canonical alias (future use) |
| --- | --- | --- | --- |
| `D_v` | [two-meter-506.md](two-meter-506.md) §1-§2, Lemma WM | winding-invariant integer `v_0 C + sum_b v_b F_b^{all}`; `D_v != 0` is the usable signal | `D_v^{WM}` (or `D^{WM}(v)`) |
| `D(S)` | [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §0 | `min_{0 < s < h} Hamming(S, rot_s S)` (minimum cyclic self-distance) | `D^{map}(S)` (keep `D(S)` in map context) |
| `D(S,s)` | [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §0 | `Hamming(S, rot_s S)` for a shift `s` | `D^{map}(S,s)` |
| `D_end` | [band-two-block-506.md](band-two-block-506.md) §0-§1 | span/test family `D_end = {lambda}` (end-pattern-only family) | `D_end^{B2B}` (or `D_{end}^{band}`) |
| `D_S` | [band-two-block-506.md](band-two-block-506.md) §1 | `D(S)`-style span set at scale `H_0` (equals `D_end` in band) | `D_S^{B2B}` |
| `D_full` | [band-two-block-506.md](band-two-block-506.md) §0 | full span family `D_full(k(H))` | `D_full^{B2B}` |
| `D(H)` | [band-two-block-506.md](band-two-block-506.md) §0-§1 | span/test family at scale `H` | `D^{B2B}(H)` |
| `delta_b` | [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §0, Lemma LM | single-letter meter gap `p f_b - n_b h` (there is no `D_b` in that note; the related winding integer there is `D'`) | `delta_b^{LM}` (already distinct by subscript `b`) |
| `delta_q` | [bal-meter-506.md](bal-meter-506.md) §0-§1 | pair meter gap `p f_q - n_q h` for pair `q` | `delta_q^{PM}` (analogous to `delta_b^{LM}`) |
| `delta_{AA}` etc. | [bal-meter-506.md](bal-meter-506.md) §2 | concrete pair gaps on the BAL witness | keep as `delta_{AA}^{BAL}` in cross-note prose |

Convention: `D` with a vector subscript (`D_v`) is the two-meter winding-invariant
integer; `D` with a word/shift argument (`D(S)`, `D(S,s)`) is the map's
Hamming self-distance; `D` with a subscript `end`/`S`/`full` or an argument
`H` is the band two-block span family. Future notes should write the
qualifier on first use whenever two of these could be in scope.

### C

| Current symbol | Where | Meaning there | Proposed canonical alias (future use) |
| --- | --- | --- | --- |
| `C` | [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §1.3, §5 | family/tournament constant `C = max(18 max_q c_q + 1, C_LO(k))`, `>= 18 x 2^4140 + 1` | `C^{map}` (or `C_{fam}`) |
| `C` | [two-meter-506.md](two-meter-506.md) §1 | graph integer `C := H_{nc} + sum_{j,phi} Delta_{j,phi}` (one-class/multi-class flow total) | `C^{WM}` (or `C_{flow}`) |
| `C` | [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §0 | same flow total as above (imported by the two-meter note) | `C^{RM}` / `C^{WM}` |
| `C_j` | [two-meter-506.md](two-meter-506.md) §1 | per-class flow total `H_{nc} + sum_phi Delta_{j,phi}` | `C_j^{WM}` (already subscripted; keep) |
| `F_q`, `F_b^{all}` | [bal-meter-506.md](bal-meter-506.md), [two-meter-506.md](two-meter-506.md) | integer determined by `G_S` without windings | keep; `F` is not in the collision list but is easily confused with family `F_min`/`FMARK` |

Convention: in any note that uses both the family constant and a flow total,
write `C_{fam}` for the former and `C_{flow}` (or `C^{WM}`) for the latter on
first use, and never use bare `C` for both in the same paragraph.

### S

| Current symbol | Where | Meaning there | Proposed canonical alias (future use) |
| --- | --- | --- | --- |
| `S` | all notes | the truth genome (primitive circular word of length `h`) | canonical: keep `S` for the truth genome everywhere |
| `S_{v,s}` | [two-meter-506.md](two-meter-506.md) §2 | deterministic weighted window sum `(1/L') sum_c sum_b v_b 1_{S[s+c]=b}` | `W_{v,s}^{WM}` (window sum, not a truth) |
| `S_{v,s} - sum_b v_b f_b/h` | [two-meter-506.md](two-meter-506.md) §2 | centered window sum | keep inside `W_{v,s}^{WM}` notation |
| `S` (as a set) | [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3 | truth as an element of `C_506(L)` | same `S`; context distinguishes set membership |

Convention: `S` alone is always the truth genome. A window/sum indexed by
`(v,s)` should be written `W_{v,s}` (or `S_{v,s}^{WM}`) and never read as a
truth or a shift index. When a note needs both, introduce `W_{v,s}` on first
use and state "not a truth".

### R1 / R2

| Current symbol | Where | Meaning there | Proposed canonical alias (future use) |
| --- | --- | --- | --- |
| `R1`, `R2` (spacer strings) | [two-meter-506.md](two-meter-506.md) §3, Witness TWO | random spacer strings in `S = A^4500 + R1 + (CGT)^400 + R2`, `|R1| = |R2| = 150` | `Sp_1`, `Sp_2` (or `R1^{TWO}`, `R2^{TWO}`) |
| `R0`, `R1`, `R2`, `R3`, `R4` (regimes) | [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §0 | length regimes `R0 = {h = L}`, `R1 = {L < h < 6L/5}`, `R2 = {6L/5 <= h < K}`, `R3 = {K <= h < K4}`, `R4 = {h >= K4}` | keep `R0..R4` as regime labels (they are the established map vocabulary) |
| `R1` (condition) | [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §0 | clause (R1) of XREP-RM (every non-run window contains a short pattern occurring once) | `R1^{RM}` (condition, not a regime or spacer) |
| `R2` (condition) | [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §0 | clause (R2) (non-run windows occur once) | `R2^{RM}` |
| `(R3M)`, `(R4)`, `(R5)`, `(R6+)`, `(L*)` | [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §0 | further XREP-RM clauses | keep with `RM` superscript in cross-note prose |

Convention: bare `R1`/`R2` in a note about the TWO witness means the spacer
strings; bare `R1`/`R2` in a map or regime sentence means the regimes/clauses.
In mixed prose, write `R1^{TWO}` (spacer) vs `R1^{RM}` (clause) vs `R1`
(regime, only in map context). Do not introduce a new spacer named `R1`
without a qualifier.

### "branch `m`" / "branch `s`"

| Current name | Where | Meaning there | Proposed canonical alias (future use) |
| --- | --- | --- | --- |
| "branch `m`" | [two-meter-506.md](two-meter-506.md) §0, §3; [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §0, §7 | XREP-RM's medium-and-dominant-runs branch that reads length from a medium run / absent letter | `XREP-RMm` (map row 45) / "medium branch" |
| "branch `s`" | [two-meter-506.md](two-meter-506.md) §3; [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §7 | the "short"/secondary branch of XREP-RM | `XREP-RMs` (map row 44) / "short branch" |
| `XREP-RMs`, `XREP-RMm` | [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §1.1 rows 44-45 | the two merged family branches (short and medium) | canonical names; use these in cross-note prose |
| `H_RMs`, `H_RMm` | [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §0, §3.4 | home classes of the two branches | keep; subscript `s`/`m` matches the branch letter |

Convention: the short names "branch `m`"/"branch `s`" should always be expanded
to `XREP-RMm`/`XREP-RMs` (or "medium branch"/"short branch") on first use in
any note that also cites the map. Avoid "branch `m`" alone outside
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md).

### O3 naming scope

| Current name | Where | Meaning there | Proposed canonical alias (future use) |
| --- | --- | --- | --- |
| `O3` (witness) | [three-block-o3-506.md](three-block-o3-506.md) §2; [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3.4 | concrete three-block witness | `O3^{3B}` in cross-note prose |
| "O3-type" | [three-block-o3-506.md](three-block-o3-506.md) §1 | local class of `(r,beta)` spread-near-copy windows with `r = 2` | keep as "O3-type (three-block note)" |
| `O2` | [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3.4 | named mosaic witness | unchanged; not the same as "O3-type" |

Convention: `O3` without a qualifier refers to the concrete witness in the
three-block note; "O3-type" is that note's local definition and should be cited
as such. Do not use `O2`/`O3` as a generic count of blocks.

### BAL meter naming

| Current name | Where | Meaning there | Proposed canonical alias (future use) |
| --- | --- | --- | --- |
| BAL (witness) | [bal-meter-506.md](bal-meter-506.md) §2; map §3.4 | dominant `AC` run plus 50 shuffled letters, `h = 5000`, `L = 1000` | `BAL` (witness) |
| BAL (obstruction class) | [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §7 | `(L*)` failure: `delta_b = 0`, no absent letter | `BAL^{OB}` |
| "BAL meter" / Lemma PM | [bal-meter-506.md](bal-meter-506.md) §1 | contiguous-pair meter `Z_q` for pairs | `PM` (pair meter), not "BAL meter" |

Convention: reserve "BAL" for the witness; call the technique "pair meter
(Lemma PM)" and the obstruction "BAL obstruction (BAL-OB)".

## What this note does not do

- Does not edit [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md)
  or any other merged note (avoids conflict with its repair queue).
- Does not rename any symbol in existing notes; the aliases above are proposals
  for future notes only.
- Does not change any mathematical claim, constant, or witness.
- Does not claim milestone 2 closure, and does not claim that any obstruction is
  resolved or that any witness is listed.

## Verifier

`python3 -I docs/research/verify_506_proof_hygiene_notation.py` checks that the
cross-linked files exist and that the collision strings recorded above appear in
the cited notes. It is a string/existence check only (no mathematical claim is
verified). `--mutate` flips one recorded string and must be caught.

## Ledger

**Question.** HANDOVER priority 5 (small exact note for #506 M2): propose a
unified notation table for `D_v`, `D_end`, `D_S`, `C`, `S`, `R1`/`R2`, and
"branch `m`"/"branch `s`" across the new meter/obstruction notes, without
changing math. No closure claim.

**Result.** A single note
[506-proof-hygiene-notation-506.md](506-proof-hygiene-notation-506.md) records
the cross-link map, a unified notation table (D-family, C, S, R1/R2, branch
m/s, O3 naming, BAL meter naming) with proposed canonical aliases, and a
convention list for future notes. No merged note is edited and no mathematical
claim changes.

**Epistemic class.** [proved]: existence of the cited strings/files (checked by
the verifier). [judgement]: the alias proposals and conventions (notation
choices, not mathematical claims). No closure claim.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the merged
notes cited above at their current `origin/optimal-noisy` state.

**Evidence.** `verify_506_proof_hygiene_notation.py` (`OK`, `--mutate` fails);
`python3 scripts/check-research-docs.py` passes.

**Failed approaches.** None attempted; this is a hygiene-only packet.

**Recommended next packet.** Apply a subset of the proposed aliases in one new
note at a time (e.g. the next meter note), or proceed with HANDOVER priority 4
second half (J>=2 weighted multi-run meter for TWO) using the conventions
above.

**Branch and commit.** `research/506-s51-proofhygiene3-20261225`, based on
`origin/optimal-noisy`.