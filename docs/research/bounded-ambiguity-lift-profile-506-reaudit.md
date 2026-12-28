# Re-audit: bounded-ambiguity lift to common-`g` profile (#506 M2)

Status: **independent re-audit note** (session 51, 2026-12-28, branch
`research/506-bounded-ambiguity-lift-profile-reaudit-20261228`, based on
`origin/optimal-noisy` at `051aab89`). The audited object is the repaired
packet on `origin/repair/balp-506-r1` at
`ed19bfdd3af15ee774f1cdb75df0b6147c5dd056`:
`docs/research/bounded-ambiguity-lift-profile-506.md` and
`docs/research/verify_506_bounded_ambiguity_lift_profile.py`. I did not write
the repaired note and I did not edit the repaired branch.

Prior audit (FAIL): `docs/research/bounded-ambiguity-lift-profile-506-audit.md`
on `origin/research/506-bounded-ambiguity-lift-profile-audit-20261228` at
`289d7da362736d6081d6f683552ca6b6b5b3d903`, which required R-BALP-1..R-BALP-3.

Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2: exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
No other noise rates. No milestone closure claim.

## Verdict

| # | Item | Verdict |
|---|---|---|
| 1 | R-BALP-1 (anchor frame `W=rot_{a_0}S` vs `S`) applied correctly | **PASS** |
| 2 | R-BALP-2 (source constant `5a`, `a=ceil(sqrt(A_Q L b))`) applied correctly | **PASS** |
| 3 | R-BALP-3 (queried orbit-count entries suffice on the good event) applied correctly | **PASS** |
| 4 | Profile object / equivalence condition explicit and correct; unknown-`g` limitations clear | **PASS** |
| 5 | Finite verifier run / non-vacuous | **PASS** |
| 6 | No closure claim / no scope drift | **PASS** |
| 7 | `python3 scripts/check-research-docs.py` | **PASS** |

Overall: **PASS** (repairs R-BALP-1..R-BALP-3 are applied correctly; no
remaining R-* repair required).

## 1. R-BALP-1 (PASS): anchor-frame instantiation corrected

Prior FAIL: Section 4 instantiated the profile/orbit class at `S` rather than
the source anchor-frame word, incorrectly concluding `[S]_H^prof = Orb_H(S)
subseteq Orb_{H0}(S)`.

The repaired note now states (Section 4): "Let `W := rot_{a_0} S` be the source
anchor-frame clean word (anchor start `a_0`, source §3)." It rounds/reads
`c_{H,C,p}(W)`, identifies `Pi_H(W)`, and concludes
`[W]_H^prof := {W' : Pi_H(W') = Pi_H(W)} = Orb_H(W) subseteq Orb_{Z_L}(S)`.
It explicitly disclaims the old wrong inclusion: "this is consistent with
`H0`-bounded rotation ambiguity up to the anchor frame, but it is not in
general `Orb_H(S)` or `Orb_{H0}(S)` without an extra anchor-alignment
condition."

This matches the source
[bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md):
source §3 defines `W=rot_(anchor start) S` and takes expectations as
`c_{H,C,p}/q` for that `W`; source §4 concludes "the assigned length-L word is
an `H` rotation of `W`, hence a rotation of `S`". Since `H <= H0` but the
anchor start `a_0` is not guaranteed to lie in `H0`, `Orb_H(W) =
rot_{a_0}Orb_H(S)` is not in general a subset of `Orb_{H0}(S)`. The repaired
`Orb_H(W) subseteq Orb_{Z_L}(S)` is correct.

## 2. R-BALP-2 (PASS): condition-(A) notation corrected

Prior FAIL: condition (A) used undefined/mismatched symbol `5 a_Q`.

The repaired note states: "`Hamming(S, rot_s S) >= 5a` for every
`s in Z_L \ H0`, where `a = ceil(sqrt(A_Q L b))` is the source §1 constant."
This matches source §1 (`a = ceil(sqrt(A_Q L b))`, condition (A) uses `5a`).

## 3. R-BALP-3 (PASS): queried-entry scope clarified

Prior FAIL: Section 4 read as if the full `Pi_H` table were the queried
object.

The repaired note states: "has access, on the good event, to the queried
orbit-count entries needed by the source reconstruction (a subset of profile
coordinates sufficient to identify `Orb_H(W)`)". Section 2 retains the full
`Pi_{H}(W) := (c_{H,C,p}(W))_{(C,p) in I_g}` definition as the algebraic
equivalence object, and Section 3's remark distinguishes the constructive
bounded-query witness from the algebraic equivalence. This is the requested
scope distinction.

## 4. Profile object / equivalence / unknown-`g` limitations

The profile object remains explicit (Section 2): `H=gZ_L`, column partition,
`Pos(C)`, patterns, `c_{H,C,p}(W) in {0,...,q}`, and `Pi_H(W)` over `I_g`.
Proposition 3 remains explicit and algebraically correct: for fixed `H`,
`Pi_H(W')=Pi_H(W) <=> c_{H,C_all,W|_{Z_L}}(W')=c_{H,C_all,W|_{Z_L}}(W) <=> W' in Orb_H(W)`,
with the orbit-reindexing (3)=>(1), coordinate specialization (1)=>(2), and
full-pattern witness (2)=>(3) argument.

Unknown-`g` limitations remain clearly stated (Section 5): `g`/`H` is inferred
not given; equivalence is algebraic for fixed `H`; noisy identification is only
under (A) and the source budget; different admissible `g` give different
profile objects; no uniform unknown-`g` selection/union argument is supplied.

## 5. Finite verifier run

Command (audited script extracted from `ed19bfdd`):

`python3 -I /tmp/opencode/verify_506_bounded_ambiguity_lift_profile.py`

Result: `OK` with
`source_shape: True`, `invariance: 1650`,
`equivalence_exhaustive: 252862`, `bounded_ambiguity_lift_sanity: 8350`,
`unknown_g_different_profiles: 240`.

The `equivalence_exhaustive` count differs slightly from the prior audit's
`252868` because the script seeds one sampling RNG with Python's randomized
`hash(w2)`; this changes sampled supplemental cases only, not pass/fail or the
exhaustive structural identities. The run is non-vacuous finite algebraic
evidence only (no channel/source-algorithm check).

## 6. Scope / closure

The repaired note states "not Lean-checked; no closure claim" and "This is a
repackaging of source §2--§5, not a new closure." It excludes unknown-length
selector, near-full extension beyond the cited note, general 5% theorem, and
lower bounds. It stays at exactly `epsilon = 1/20` and cites the scope lock.
No scope drift.

## 7. Checks run

- Reviewed repaired note on `origin/repair/balp-506-r1` @ `ed19bfdd` against
  R-BALP-1..R-BALP-3 and source
  [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) §1/§3/§4.
- `python3 -I /tmp/opencode/verify_506_bounded_ambiguity_lift_profile.py`
  (script from `ed19bfdd`): `OK` (non-vacuous finite algebraic evidence).
- `python3 scripts/check-research-docs.py`: pass (recorded at commit time).

## 8. Ledger

**Question.** Were R-BALP-1..R-BALP-3 from the prior FAIL audit applied
correctly in the repaired bounded-ambiguity lift profile packet?

**Result.** Yes. R-BALP-1 correctly moves the instantiation to the
anchor-frame word `W=rot_{a_0}S` and concludes `Orb_H(W) subseteq Orb_{Z_L}(S)`
(hence rotation of `S`), not `Orb_H(S)` / `Orb_{H0}(S)`. R-BALP-2 restores the
source condition-(A) constant `5a`, `a=ceil(sqrt(A_Q L b))`. R-BALP-3
distinguishes queried good-event orbit-count entries from the full algebraic
profile object. The profile object and Proposition 3 remain explicit and
algebraically correct; unknown-`g` limitations remain clear.

**Epistemic class.** Independent re-audit of an algebraic repackaging note plus
finite exhaustive/sampled algebraic verifier evidence. No Lean proof. No source
theorem strengthened. No closure claim.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon=1/20`; source theorem/notation as in
[bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) §1-§4.

**Evidence.** This re-audit note; repaired target `ed19bfdd`; prior FAIL audit
`289d7da3`; verifier run (`OK`, 252862 equivalence checks + 1650 invariance
checks); source §1/§3/§4 comparison.

**Failed approaches.** None (re-audit only).

**Recommended next packet.** Treat the repaired lift note as a correct
algebraic repackaging of the bounded-ambiguity source on the anchor frame; keep
it separate from any unknown-`g`/unknown-length selector or near-full
extension, which remain open under the scope lock.

**Branch / commit.** `research/506-bounded-ambiguity-lift-profile-reaudit-20261228` @ (this commit).
