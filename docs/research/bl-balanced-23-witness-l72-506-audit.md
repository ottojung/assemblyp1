# Independent audit: `B = L` balanced `(2,3)` transposition witness at `L>=72` via `D=4/D=5` structure (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **independent audit**, session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-23-witness-l72-audit-20261229`, based on the
audited branch `research/506-s51-bl-balanced-23-witness-l72-20261229` at
`477ab6d8d7eeccd7e91f0beb6bbe4c3a18e7b93d` (target commit verified before
audit). I did not write the audited note or verifier and I did not edit the
audited branch. Exactly `epsilon = 1/20` symmetric substitution; no other
noise rate. No Lean; no manuscript change; no milestone completion is claimed
here (nor by the audited note).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2: exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Audited artifacts:
[bl-balanced-23-witness-l72-506.md](bl-balanced-23-witness-l72-506.md) and
[verify_506_bl_balanced_23_witness_l72.py](verify_506_bl_balanced_23_witness_l72.py).

Context read on `origin/optimal-noisy` / target branch:
[bl-balanced-23followup-506.md](bl-balanced-23followup-506.md),
[bl-balanced-23struct-506.md](bl-balanced-23struct-506.md),
[bl-balanced-23next-506.md](bl-balanced-23next-506.md),
[bl-balanced-residual-506.md](bl-balanced-residual-506.md),
[bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md).

## 0. Verdict

| # | Item | Verdict |
|---|---|---|
| 1 | Explicit witnesses W72-05 / W72-14 (values, structure, balance/primitivity/non-rotation, beta) | **PASS** (manually rechecked; matches verifier/profile computation) |
| 2 | Search/witness claims and reported ranges/counts (`L in {60,72,80,96}`) | **PASS** (verifier rerun matches reported counts/structures/max beta) |
| 3 | Adjustment/structure logic used by screen (`D_S(delta) in {4,5}`, no `e_delta<=2`, some `e_delta==3`) | **PASS** (consistent with 23followup/23struct; real screen enforces equivalent condition) |
| 4 | No false nonexistence / no closure claim | **PASS** (note states negative evidence only; no absence/C-e2/BAL-BL-SEP/O1/milestone-2 closure claim) |
| 5 | O1 / `L_cp` / residual-menu caveat | **PASS** (explicit: needs `L > L_cp(C,k)` and residual-menu/singleton-fibre context; non-`SEP*` alone is not residual membership) |
| 6 | Scope lock (`epsilon=1/20`, `B=L`, primitive singleton own-length `L`-spectrum fibre, unknown length, branching allowed, O(nL)) | **PASS** |
| 7 | Verifier runs + mutation + research-docs check | **PASS with repair** (all commands run; mutation exits 1 but the mutation test is tautological and does not exercise the real screen; R-001) |

Overall verdict: **PASS with repairs** (no false mathematical closure/nonexistence claim found; one verifier-evidence defect).

## 1. Commands run

- `git fetch origin research/506-s51-bl-balanced-23-witness-l72-20261229`
- `git rev-parse FETCH_HEAD` -> `477ab6d8d7eeccd7e91f0beb6bbe4c3a18e7b93d` (matches target)
- `git switch -c research/506-s51-bl-balanced-23-witness-l72-audit-20261229 FETCH_HEAD`
- `python3 -I docs/research/verify_506_bl_balanced_23_witness_l72.py`
  - output summary:
    - `A constants/structure: 6 checks`
    - `L=72 D_S(1)==4 4-run balanced primitive S: 24 unique (from tries)`
    - `L=72 D_S(1)==5 5-run balanced primitive S: 2040 unique (from tries)`
    - `L=72 D_S(2)==4 (2,2)-cycle balanced primitive S: 5 unique`
    - `L=72 total structured (2,3) hits: 432`
    - `structures: {(0, 0, 5): 417, (1, 1, 4): 15}`
    - `max beta among hits: 0.10506273228101868530262934815001743766290803267196647725247569291172525236049398`
    - `L=60: tried 128 S (structured+random primitive), 272 (2,3) hits`
    - `L=72: tried 129 S (structured+random primitive), 272 (2,3) hits`
    - `L=80: tried 107 S (structured+random primitive), 272 (2,3) hits`
    - `L=96: tried 96 S (structured+random primitive), 272 (2,3) hits`
    - `total (2,3) hits across extended range: 1088`
    - `OK (1692 checks)`
- `python3 -I docs/research/verify_506_bl_balanced_23_witness_l72.py --mutate`
  - `MUTATION FAIL (1 bad cases): wrong D_S<=6 screen admitted` (exit 1)
- `python3 scripts/check-research-docs.py`
  - `research documentation integrity checks passed`

## 2. Witness recheck (manual)

Independently recomputed in Python (same formulas, no import of audited
verifier):

- **W72-05** (`L=72`, `S=A^18 C^18 G^18 T^18`, `g` swaps positions `0,18`):
  balanced/primitive/non-rotation = True/True/True; profile prefix
  `(e1,e2)=(2,3)` at `(rho1,rho2)=(0,1)`, `delta=1`; `D_S(1)=4`,
  `D_g(1)=5`; intersection structure `(k,s,D)=(0,0,5)`;
  `beta = 0.10506273228101868530262934815001743766290803267196647725247569291172525236049398 < 0.40`.
- **W72-14** (`L=72`, `S=A C^18 A^17 G^18 T^18`, `g` swaps positions `0,18`):
  balanced/primitive/non-rotation = True/True/True; profile prefix
  `(e1,e2)=(2,3)` at `(rho1,rho2)=(0,71)`, `delta=71`; `D_S(1)=5`,
  `D_g(71)=4`; intersection structure `(k,s,D)=(1,1,4)`;
  `beta = 0.10506273228101868530262934815001743766290803267196647725247569291172525236049398 < 0.40`.

Both match the note exactly.

## 3. Claim-by-claim audit

### 3.1 Witness/search claims — PASS

The note's headline claims are supported by the rerun: explicit W72-05 and
W72-14 exist with the stated structures and beta; both feasible 23struct
patterns `(0,0,5)` and `(1,1,4)` appear; extended screened search over
`L in {60,72,80,96}` found 272/272/272/272 `(2,3)` hits (tried 128/129/107/96
structured+random primitive `S` values as reported) and no non-`SEP*` witness.
The B structured `L=72` search found 432 hits with structure counts
`(0,0,5):417, (1,1,4):15`, max beta `0.105062732281...`, consistent with the
note.

The note correctly marks this as finite screened/constructed evidence and does
not claim exhaustiveness over all balanced `S`.

### 3.2 Screen/structure logic — PASS

The 23followup adjustment identity `e_delta = D_S(delta) + d(p_i)+d(p_j)`,
`D_S(delta)>=4`, implying `e_delta==2` iff `(D_S,d1,d2)=(4,-1,-1)` and
`e_delta==3` iff `(D_S,d1,d2) in {(4,-1,0),(4,0,-1),(5,-1,-1)}` is reproduced
correctly in the note and is the intended basis of the screen. The real
`screened_23_hits_for_S` enforces the equivalent necessary condition: reject
any candidate producing `e_delta <= 2` for a `D_S(delta)<=5` shift, require
some `e_delta == 3` among `D_S(delta)<=5` shifts, then fully profile/validate
survivors. This is sound as a necessary screen (it may reject nothing
unsoundly; survivors are still fully checked).

The 23struct feasible `(2,3)` table `(0,0,5),(1,1,4)` is checked in `[A]` and
is consistent with the cited 23struct note.

### 3.3 Nonexistence / closure / scope — PASS

The note does **not** claim absence of a balanced `(2,3)` non-`SEP*` pair at
`L>=60`, does **not** claim C-e2/BAL-BL-SEP/O1/milestone-2 closure, does
**not** claim a general lower bound, and does **not** claim other noise rates.
It explicitly states negative evidence only, non-exhaustive search, not
Lean-checked. Scope lock is stated and consistent with
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

### 3.4 O1 / `L_cp` caveat — PASS

The note carries the required residual/O1 caveat in sections 0, 4, 5, and the
ledger: a non-`SEP*` pair alone is not residual membership; O1 would still need
`B=L`, balanced equal composition, primitive singleton own-length `L`-spectrum
fibre, non-rotation, `L > L_cp(C,k)`, and residual-menu context. This is the
right caution and is not weakened by the found witnesses (which are not
non-`SEP*`).

## 4. Repairs

**R-001 (verifier evidence defect, minor): `--mutate` is tautological.**
`verify_506_bl_balanced_23_witness_l72.py --mutate` does not perturb the real
`screened_23_hits_for_S` logic; it computes a hardcoded comparison and always
prints `MUTATION FAIL (1 bad cases): wrong D_S<=6 screen admitted` then exits 1.
This means the mutation mode confirms only the hardcoded assertion, not that
the actual screen rejects a wrong `D_S<=6` admission. Suggested repair: make
`--mutate` inject the mutated condition into the real screening path (or a
small extracted screen function) and show that a known constructed case is
wrongly admitted/rejected under the mutation.

**R-002 (presentation, very minor): search-cap wording is slightly compressed.**
Section 3/table row for `L=72` combines B-structured and C counts in one cell,
and section 1 says "deterministic ... 5-run" while B caps the 5-run family at
120 of 2040 (disclosed elsewhere as "capped as recorded by the verifier") and
the `(2,2)` family is RNG-sampled (deterministic seed, but not enumerative).
This does not affect the supported claims; a small wording clarification would
avoid over-reading "deterministic/exhaustive".

No mathematical claim requires retraction. The found witnesses and negative
search result are reported honestly within scope.

## 5. Ledger

**Question:** Independent audit of
`research/506-s51-bl-balanced-23-witness-l72-20261229` at
`477ab6d8d7eeccd7e91f0beb6bbe4c3a18e7b93d`.

**Result:** PASS with repairs. The explicit W72-05/W72-14 witnesses and the
reported `L in {60,72,80,96}` screened-search counts/structures/max beta were
reproduced by rerunning the verifier and by manual witness recomputation. The
note makes no nonexistence/closure claim and keeps the required O1/`L_cp`
residual-menu caveat and `epsilon=1/20` scope lock. The only concrete defect
is a tautological `--mutate` path (R-001); search-cap wording is slightly
compressed (R-002).

**Epistemic class:** independent audit of an explicit-witness + finite screened
search note (not Lean-checked; not a proof of absence; not milestone closure).

**Assumptions:** scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon=1/20`; `B=L>=4`, `4|L`; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h>=L>=2`; branching allowed.

**Evidence:** target commit `477ab6d8d7eeccd7e91f0beb6bbe4c3a18e7b93d`;
`python3 -I docs/research/verify_506_bl_balanced_23_witness_l72.py` ->
`OK (1692 checks)`; `--mutate` -> `MUTATION FAIL (1 bad cases): wrong D_S<=6 screen admitted` (exit 1, tautological per R-001);
`python3 scripts/check-research-docs.py` -> pass; manual recomputation of
W72-05/W72-14.

**Failed approaches:** none needed; audit was executable by rerun + manual
recomputation.

**Recommended next packet:** Fix R-001 by wiring mutation into the real screen
(or an extracted screen function) so mutation tests the actual admission logic;
optionally clarify R-002 wording. Mathematical next packet remains as stated in
the audited note (larger D4/D5 constructive search / multi-cycle decompositions
/ other `(e1,e2)` families), keeping O1 residual obligations explicit.

**Branch:** `research/506-s51-bl-balanced-23-witness-l72-audit-20261229`
**Commit:** (this commit)
