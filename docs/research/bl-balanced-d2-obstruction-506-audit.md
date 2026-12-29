# Audit: `B = L` balanced `D >= 2` obstruction refinement (exactly `epsilon = 1/20`)

Status: **independent audit note (research-doc check; verifier rerun + independent
checks of the `(2,2)` `D=4` invariant and the note's auxiliary claims). Not
Lean-checked. No milestone 2 closure claim.** Session 51, 2026-12-29, branch
`research/506-s51-audit-bl-balanced-d2-obstruction-20261229` (based on
`origin/optimal-noisy` @ `6f089bb1`). Target packet:
`origin/packet-506-bl-balanced-d2-obstruction-s51` @ `e89e8626`
(`bl-balanced-d2-obstruction-506.md`,
`verify_506_bl_balanced_d2_obstruction.py`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Verdict

**PASS (core `D=4` refinement), with required repairs R-BBD2O-1..R-BBD2O-5.**
The central checked invariant holds in the ranges the verifier actually
exercises: every balanced primitive non-rotation pair with `(e1,e2)=(2,2)`
found in the exhaustive `L=8` scan (30 pairs) and in the sampled `L=12`
(16 found) and `L=16` (2 found) scans has `D_g(delta)=4` and exactly two
alignments at distance `2`; the explicit witness
`S=ACGATCGT, g=AACGTTCG` has profile `[2,2,6,6,8,8,8,8]`,
`D=4`, `beta=0.1636894 <= 0.40`. The verifier is non-vacuous (`OK`, 149
checks) and mutation-sensitive (`--mutate` fails). The note correctly disclaims
closure of BAL-BL-SEP/O1 and milestone 2, and stays within the
`epsilon=1/20` scope. However, the note contains auxiliary claims that are
not supported by the verifier and are in part contradicted by independent
checks (the `gcd(L,delta)=gcd(L,4)` / orbit-size claim and the `L=20`
sampling claim), and one verifier check is tautological. These require repair
before the note is publication-ready, but they do not affect the `D=4`
refinement itself.

## Checklist

1. **D>=2 obstruction refinement mathematically correct and consistent with
   `bl-balanced-d2-orbit-506` / `bl-balanced-fullprofile-polar-506`?**
   **PASS (core), with repairs R-BBD2O-1, R-BBD2O-2, R-BBD2O-5.**
   - The `D=4` claim is consistent with primitivity (imported (P)):
     `D_g(delta) >= 2` for primitive `g` and `delta != 0 (mod L)`, so `D=2`
     and `D=3` are not excluded a priori; the checked pairs push the first real
     case to `D=4` for `(e1,e2)=(2,2)`. This is a refinement of, not a
     contradiction of, [bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md)
     (which gives the general `D>=2` bound and the `D=2` formula).
   - Full-profile consistency: [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
     leaves `(2,2)` as the first feasible remaining uncertified case from
     `L>=20`. The target's `L=8` witness has `beta=0.1636894 <= 0.40`, so it
     is a SEP* instance of the `(2,2)` profile, not a non-SEP* witness; this
     matches the full-profile note (which certifies nothing about whether
     `(2,2)` can be non-SEP*, only that it is profile-compatible). No conflict.
   - The "small-orbit corner" consequence (orbit deficit vacuous when `m=2`,
     i.e. `delta=L/2`) is correct for those cases: `R_ub(2,4,2)=0` and
     `0 <= L^2/4 + 4 - 2L` for `L>=8`. It is stated conditionally ("when
     `delta` gives orbit size `m=2`"), which is appropriate.
   - **Repair R-BBD2O-1 (false auxiliary claim):** the note states "delta is a
     divisor step with `gcd(L,delta)` equal to `gcd(L,4)` in the checked
     examples (so the orbit size is `L/gcd(L,delta)`, often `2` or `3`, not
     necessarily `L/2`)." Independent re-derivation of the exhaustive `L=8`
     scan gives deltas `{2,4,6}` with gcds `{2,4}` (18 pairs with gcd 4,
     12 pairs with gcd 2), i.e. orbit sizes 2 and 4, not "often 2 or 3" and
     not `gcd(L,4)` for all cases. The `D=4` claim is unaffected (all 30 pairs
     still have `D=4`), but the gcd/orbit-size sentence must be corrected or
     removed. Suggested replacement: "in the checked `(2,2)` pairs, `delta` takes
     several divisor values (e.g. 2, 4, 6 for `L=8`); `D=4` is independent of
     which divisor occurs; orbit size `m=L/gcd(L,delta)` is 2 or 4 in the
     checked `L=8` examples, and 2 in the sampled `L=12,16` examples."
   - **Repair R-BBD2O-2 (unsupported sampling claim):** the note's §1 and
     Ledger say the invariant was checked for "L=8 exhaustive; L=12,16 sampled;
     L=20 sampled." The verifier contains no `L=20` block (only `[C]` L=8,
     `[D]` L=12, `[E]` L=16), and an independent 2000-trial sample at `L=20`
     found no `(2,2)` pair. Either remove `L=20` from the checked list, or
     relabel it as "sampled, no `(2,2)` instance found" and add the search to
     the verifier. The verifier's `[E]` already handles the "none found"
     case as informational, so the current text overstates the evidence.
   - **Repair R-BBD2O-5 (verifier/proof hygiene, optional upgrade):** the
     note's claim "Whether `D=2` or `D=3` is impossible in general for `(2,2)`
     remains unproved" is honest and should be retained. The checked evidence
     supports `D=4` only; no general proof is claimed.

2. **Sufficient conditions/obstructions clearly labeled?** **PASS.**
   The status line and §3 state that `D=4` is checked not proved, that no
   balanced non-SEP* witness was found, that the finite scans are sanity
   evidence, and that there is no closure of C-e2, BAL-BL-SEP, or milestone 2.
   The four consequences in §2 are each labeled as checked/finite. The
   "No non-SEP* witness found" bullet is correctly finite. The only labeling
   gap is R-BBD2O-1 above (a checked-sounding claim that is not actually
   checked).

3. **Verifier run and non-vacuous?** **PASS (with repair R-BBD2O-3).**
   - `python3 -I docs/research/verify_506_bl_balanced_d2_obstruction.py`
     prints `OK (149 checks)`; exit 0.
   - `python3 -I docs/research/verify_506_bl_balanced_d2_obstruction.py --mutate`
     prints `MUTATION FAIL (65 failures)`; exit 1.
   - Core blocks `[B]` (explicit witness), `[C]` (exhaustive L=8, 30 pairs),
     and `[D]` (sampled L=12, 16 found) are non-vacuous and exercise real
     balanced primitive pairs. `[E]` (sampled L=16, 2 found) is non-vacuous in
     practice.
   - **Repair R-BBD2O-3 (vacuous check):** block `[F]` contains
     `ok("F", Rfull <= rhs + 1e-9 or True, ...)`, which is tautologically
     true and records no information. The subsequent loop
     `ok("F", 0.0 <= rhs, ...)` is the meaningful vacuity check (and passes
     for `L=8,12,16,20`). Remove the tautological line or replace it with an
     actual comparison (e.g. the `m=2` statement `R_ub=0 <= L^2/4 + 4 - 2L`).
   - Optional: add an `[F]`/`[G]` check that `n2 == 2` implies the two
     distance-2 alignments are unique, and (if desired) a gcd/orbit-size check
     consistent with R-BBD2O-1.

4. **No closure claim / no scope drift?** **PASS.**
   The note's §3 disclaims general proof of `D=4`, non-existence of
   non-SEP* pairs, C-e2, BAL-BL-SEP, milestone 2 closure, general lower
   bounds, and Lean-checked statements. The scope lock
   [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) is cited
   and the note uses only `epsilon=1/20`, balanced equal-composition `B=L`
   primitive pairs (`4|L`, `Q=L^2/4`). No other noise rate appears.

5. **`python3 scripts/check-research-docs.py` passes?** **PASS.**
   `research documentation integrity checks passed` (run after adding this audit
   note; all local links in the audit note and the target files resolve).

## Repairs required

- **R-BBD2O-1 (correctness, required):** remove/replace the false
  `gcd(L,delta)=gcd(L,4)` / "often 2 or 3" orbit-size claim; the checked
  `L=8` examples have deltas `{2,4,6}` with gcds `{2,4}` (orbit sizes 2 and
  4). `D=4` is unaffected.
- **R-BBD2O-2 (evidence, required):** drop or relabel the `L=20` "sampled"
  claim; the verifier has no `L=20` block and no `(2,2)` instance was found in
  a 2000-trial sample. Update the §1/Ledger checked-range wording accordingly.
- **R-BBD2O-3 (verifier hygiene, required):** delete the tautological
  `ok("F", Rfull <= rhs + 1e-9 or True, ...)` line in `[F]`; keep the
  meaningful `0.0 <= rhs` check.
- **R-BBD2O-4 (consistency, recommended):** reconcile the note's witness
  ordering with [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md), which writes
  the same pair as `g=AACGTTCG, S=ACGATCGT` (the target writes
  `S=ACGATCGT, g=AACGTTCG`). The profile and `beta` agree; only the
  (S,g) order differs. No mathematical effect, but the two notes should use
  one convention.
- **R-BBD2O-5 (scope, informational):** retain the explicit statement that
  `D=2`/`D=3` impossibility for `(2,2)` is unproved; the finite evidence
  does not support a general claim. If a future packet proves `D=4` for all
  balanced `(2,2)` pairs, upgrade this note then.

## Evidence

- `python3 -I docs/research/verify_506_bl_balanced_d2_obstruction.py`
  -> `OK (149 checks)` (exit 0).
- `python3 -I docs/research/verify_506_bl_balanced_d2_obstruction.py --mutate`
  -> `MUTATION FAIL (65 failures)` (exit 1).
- `python3 scripts/check-research-docs.py` -> `research documentation integrity
  checks passed`.
- Independent L=8 exhaustive re-derivation:
  deltas `{2:3, 4:18, 6:9}` among 30 `(2,2)` pairs; gcds `{2:12, 4:18}`;
  all 30 have `D=4`, `n2=2`.
- Independent L=12 sample: 16 `(2,2)` pairs found, all `D=4`, `n2=2`;
  deltas all `6` (gcd 6, orbit size 2) in this sample.
- Independent L=16 sample: 2 `(2,2)` pairs found, all `D=4`, `n2=2`;
  deltas all `8` (gcd 8, orbit size 2) in this sample.
- Independent L=20 sample: 0 `(2,2)` pairs in 2000 trials.
- Witness check: `S=ACGATCGT, g=AACGTTCG` balanced, primitive, non-rotation,
  profile `[2,2,6,6,8,8,8,8]`, `D=4`, `beta=0.163689429... <= 0.40`,
  `sum e_rho=48=3*8^2/4`.

## Ledger

**Question:** Is the `B = L` balanced `D >= 2` obstruction-refinement packet
(the `(2,2)` small exact piece) mathematically correct, non-vacuously
checked, and correctly scoped, and what repairs (if any) are required?

**Result:** PASS on the core `D=4` refinement: the checked balanced primitive
`(2,2)` pairs (`L=8` exhaustive 30; `L=12` sampled 16; `L=16` sampled 2) all
have `D_g(delta)=4` and exactly two alignments at distance 2; the minimal
witness is `S=ACGATCGT, g=AACGTTCG` (`profile [2,2,6,6,8,8,8,8]`,
`D=4`, `beta=0.1636894`). The verifier passes (`OK`, 149 checks) and
`--mutate` fails. The note correctly disclaims closure of C-e2,
BAL-BL-SEP, and milestone 2 and stays in the `epsilon=1/20` scope. Five
repairs are required/recommended: R-BBD2O-1 (remove the false
`gcd(L,delta)=gcd(L,4)` / "often 2 or 3" claim, since checked deltas include
gcd 2 and 4), R-BBD2O-2 (drop/relabel the unsupported `L=20` sampling
claim), R-BBD2O-3 (remove a tautological verifier check), R-BBD2O-4 (align
witness (S,g) ordering with the ce2 note), and R-BBD2O-5 (keep the
`D=2`/`D=3` impossibility for `(2,2)` labeled as unproved).

**Epistemic class:** audit (mathematical re-derivation + independent
exhaustive/sampled checks + verifier rerun). Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; balanced equal-composition `B=L` primitive pairs (`4|L`,
`Q=L^2/4`, `sum e_rho=3L^2/4`); imported orbit/profile facts
([bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md) (P),
[bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md) §2,
[bl-balanced-ce2-506.md](bl-balanced-ce2-506.md) Prop. 1) as cited in the
target note.

**Evidence:** verifier `OK (149 checks)` / `--mutate` fail (65 failures);
`check-research-docs` pass; independent L=8/L=12/L=16/L=20 checks listed
above; witness arithmetic.

**Failed approaches:** none (audit only). The target's own "small-orbit
corner" and "full-profile extremal not attained" bullets are consistent with
the checked data; no refutation of the `D=4` claim was found.

**Recommended next packet:** apply R-BBD2O-1..R-BBD2O-3 to the target note and
verifier, then either prove `D=4` for all balanced `(2,2)` pairs or move to
the next candidate `(2,3)`/`(3,3)` from the full-profile list, combining with
the orbit near-period constraints (`D>=2`, `D_g(delta) <= e1+e2`) and
primitivity.

**Branch:** `research/506-s51-audit-bl-balanced-d2-obstruction-20261229`
**Commit:** (this commit)
