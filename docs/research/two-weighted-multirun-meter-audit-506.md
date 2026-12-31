# Independent audit: two-weighted-multirun-meter-506.md (#506 M2)

**Date:** 2026-12-31
**Audit target:** commit `60d52edaa` (`research/506-s51-two-weighted-multirun-meter-highp-20261231`) in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/repo`
(`docs/research/two-weighted-multirun-meter-506.md` and
`docs/research/verify_506_two_weighted_multirun_meter.py`).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator receives neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
No closure claim, no leaf-label change, no theorem, no paper/note edits.

## 0. Verdict

**PASS (no M2 closure).** The packet is defensible as a small conditional
candidate/obstruction note for the TWO weighted multi-run meter in the stated
XREP-RM/high-period-instance scope. The scope lock is stated; the imported
WM(1) identity and mean/reciprocal algebra are correct; the rounding margin on
the stated concentration event is correct (`|u| <= 1/(3h) <= 1/6`, hence
`|h^(v)-h| <= 2/5 < 1/2`, so nearest-integer rounding recovers `h`); the
low-period TWO witness numbers recompute exactly; the high-period lcm
admissibility/inadmissibility arithmetic is correct (including the exhaustive
`L=1000` distinct-pair check, 42 admissible / 31083 inadmissible); the packet's
verifier passes and `--mutate` exits 1; and no M2/XREP-RM closure is claimed.
Minor fidelity/caveat notes are recorded below; none requires a blocking repair.

## 1. Checks performed

- Confirmed audit worktree clean and based on `origin/optimal-noisy`
  (`6950bc2d8`, which includes `133e8e48e`).
- Confirmed target packet commit `60d52edaa` exists in
  `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/repo` and changes
  only the two target files.
- Ran the target verifier from an isolated temp directory containing the packet
  files plus the referenced `docs/research` targets:
  `python3 -I docs/research/verify_506_two_weighted_multirun_meter.py`
  -> PASS (`OK: 31572 checks passed (blocks A-D,L)`).
- Ran mutation mode:
  `python3 -I docs/research/verify_506_two_weighted_multirun_meter.py --mutate`
  -> exit 1 (`MUTATION: 5/5 caught`).
- Independently recomputed the TWO witness from the note's construction
  (`Random(50657)`, `S = A^4500 + R1 + (CGT)^400 + R2`, `|R1|=|R2|=150`,
  `h=6000`, `L'=999`): letter counts `(4561,471,491,477)`,
  `A_{v*,1}=A_{v*,2}=0`, `D_{v*}=f_C-f_G=-20`, `Vsig(v*)=4`,
  `Nbad_pattern=Nbad_geom=2295` (3705 good windows),
  `Vsp=963223/29940030000`, `L'*Vsp=963223/29970000 <= 1600`.
- Independently checked WM(1): substitution of `h=C+sum_j p_j*w_j`,
  `f_b=F_b^{all}+sum_j n_{j,b}*w_j` gives
  `v_0*h + sum_b v_b*f_b = D_v + sum_j A_{v,j}*w_j` (300 random decompositions).
- Independently checked the mean/reciprocal algebra:
  `E Z_v = q0*sum_b v_b + (K-q0)*(D_v-v_0*h)/h` under `A_{v,j}=0`
  (`q0=1/60`, `K-q0=14/15`), and
  `h^(v)=h/(1+u)` with `u=h*(Z_v^-E Z_v)/((K-q0)*D_v)`.
- Independently checked the rounding margin: the stated event gives
  `|u| <= 1/(3h) <= 1/6` (for `h>=2`), hence
  `|h^(v)-h| = h*|u|/|1+u| <= h*r/(1-r) = h/(3h-1) <= 2/5 < 1/2`
  (worst case at `h=2`, `u=-1/6`).
- Independently checked the high-period arithmetic: `p_R(1000)=249`,
  `p_high(1000)=499`; admissible example `(250,375)`, `gcd=125`, `lcm=750`,
  largest multiple `750`; inadmissible example `(251,499)`, `gcd=1`,
  `lcm=125249 > 1000`.
- Independently exhaustively checked all 31125 distinct pairs in `(249,499]`
  for `L=1000`: 42 admissible, 31083 inadmissible, and the admissible set is
  exactly `{(2k,3k,6k) : k=125,...,166}`. Also brute-forced the
  lcm/common-multiple equivalence on a deterministic 64-pair sample.
- Checked scope/labels/claims against
  [two-meter-506.md](two-meter-506.md),
  [two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md),
  [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md),
  [xreprm-remaining-506.md](xreprm-remaining-506.md),
  [highp-witness-506.md](highp-witness-506.md),
  [periodic-run-counts-506.md](periodic-run-counts-506.md), and
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
- Ran `python3 scripts/check-research-docs.py` (PASS).

## 2. Claim audit (summary)

| Claim | Result | Notes |
| --- | --- | --- |
| Scope lock | PASS | Matches #506 M2 scope exactly; no `B/h` input; O(nL) target stated; no other noise rate / no closure. |
| WM(1) winding identity / invariant form | PASS | Algebraically correct; finite random checks in target verifier and audit verifier. |
| Mean formula under `A_{v,j}=0` | PASS | Uniform-start + symmetric-channel indicator identity gives stated formula. |
| Reciprocal estimator / rounding margin | PASS | `h^(v)=h/(1+u)` is correct; stated event gives `|u|<=1/(3h)<=1/6`, `|h^(v)-h|<=h/(3h-1)<=2/5<1/2`. |
| Low-period TWO witness numbers | PASS | `f_b`, `A_{v*,j}`, `D_{v*}`, `Vsig`, `Nbad=2295`, `Vsp`, `L'*Vsp`, WM(5) inequality all recomputed exactly. |
| High-period lcm examples | PASS | `(250,375)` admissible (`lcm=750`); `(251,499)` inadmissible (`lcm=125249`). |
| High-period exhaustive pair check | PASS | 31125 pairs; 42 admissible / 31083 inadmissible; admissible set is exactly the 2:3 family in range. |
| Verifier pass / mutate exit 1 | PASS | 31572 checks pass; `--mutate` exits 1 (`5/5` caught). |
| Cost shape | PASS (minor caveat) | Per-read `O(L')=O(L)` and `n`-read `O(nL)` are justified for fixed known `v,L'`; Bernstein shape `O(Vsig(v)*H^4/L)` is conditional/non-constant and suppresses `D_v` dependence as the note states. The source WM-COST also assumes `|D_v|>=1` and an `Nbad` bound; omission is not a closure claim but should remain caveated. |
| M2 closure / XREP-RM branch claim | PASS (none made) | Note explicitly marks candidate/obstruction status and lists non-closure items. |

## 3. Minor fidelity / caveat notes (non-blocking)

- **A-TWMM-1 (source-number drift, non-blocking):** the packet reports
  `Nbad=2295` (3705 good windows) for the low-period TWO witness and its
  verifier recomputes 2295. This is correct. The older source note
  [two-meter-506.md](two-meter-506.md) states `3704 of 6000 starts
  (Nbad=2296)` for the same witness parameters; the off-by-one appears to be
  in that source text, not in this packet.
- **A-TWMM-2 (cost-shape looseness, disclosed):** the cost sentence cites
  "WM(5) hypotheses" and gives `O(Vsig(v)*H^4/L)` while suppressing `D_v`,
  `(K-q0)^2`, and confidence dependence. The source WM-COST also includes
  `|D_v|>=1` and an `Nbad` bound. The packet labels the shape conditional and
  non-certified, so this is not an overclaim.
- **A-TWMM-3 (4B wording, harmless):** Section 4B says a nonzero integer weight
  exists "whenever the two integer row vectors ... are not collinear in a way
  that forces only the zero solution..." In fact two homogeneous integer
  equations in five unknowns always have a nonzero integer solution (nullity
  at least 3), so the condition is weaker than necessary. This does not create
  a false closure claim.
- **A-TWMM-4 (exhaustive-check wording, harmless):** Section 4D says "the
  verifier exhaustively checks this equivalence..." The verifier exhaustively
  checks the lcm condition/equivalence formula over all 31125 pairs and
  brute-forces the existential common-multiple predicate on a deterministic
  sample. Since `exists L'<=L common multiple iff lcm<=L` is immediate, this is
  mathematically sufficient.

## 4. Fail-closed boundary

- No C_506 singleton-fibre high-period TWO witness is constructed.
- No `G_S`-computable certification of `D_v!=0` or `L'*Vsp <= D_v^2*Vsig`.
- No algorithm for choosing `v,L'` from graph/read data.
- No handling of balanced-invariant cases (`D_v==0` for all winding-invariant
  `v`, O-TWO-BAL).
- No handling of inadmissible-lcm cases (O-TWO-LCM), including coprime
  high-period pairs.
- No XREP-RM branch, no family-size/count change, no M2 closure claim.

## 5. Evidence

- Target packet: `60d52edaa` (`research/506-s51-two-weighted-multirun-meter-highp-20261231`).
- Target verifier: `python3 -I docs/research/verify_506_two_weighted_multirun_meter.py` -> PASS (31572 checks); `--mutate` -> exit 1 (5/5 caught).
- Audit verifier: `python3 -I docs/research/verify_506_two_weighted_multirun_meter_audit.py` (this branch).
- Research-doc check: `python3 scripts/check-research-docs.py` -> PASS.
