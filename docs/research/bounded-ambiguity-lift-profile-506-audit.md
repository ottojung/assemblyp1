# Independent audit: bounded-ambiguity lift to common-`g` profile (#506 M2)

Status: **independent audit note** (session 51, 2026-12-28, branch
`research/506-bounded-ambiguity-lift-profile-audit-20261228`, based on
`origin/optimal-noisy` at `051aab89`). The audited objects are
`docs/research/bounded-ambiguity-lift-profile-506.md` and
`docs/research/verify_506_bounded_ambiguity_lift_profile.py`, fetched from
`origin/research/506-bounded-ambiguity-lift-profile-20261228` at
`c225e9da606d4f82c46312669e008017e125ac6d` (one commit on top of
`051aab89`). I did not write the audited note and I did not edit the audited
branch. Exactly `epsilon = 1/20` symmetric substitution; no other noise rate.
No Lean; no milestone completion is claimed here (the audited note claims
none either).

Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2: exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Context read on `origin/optimal-noisy` at `051aab89`:
[bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) (the
audited source, including §3 invariant queries and §4 reconstruction),
[bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md),
[list-completeness-map-506.md](list-completeness-map-506.md), and the scope
lock above.

## 0. Verdict

| # | Item | Verdict |
|---|---|---|
| 1 | Lift from bounded-rotation-ambiguity to the stated common-profile class is mathematically correct | **FAIL** (R-BALP-1): Section 4 instantiates the profile/orbit class at the original truth `S` instead of the anchor-frame word `W = rot_{a_0} S`; this makes the stated output class `[S]_H^prof = Orb_H(S) subseteq Orb_{H0}(S)` incorrect in general. The underlying algebraic equivalence is correct. |
| 2 | Profile object / equivalence condition explicit; what remains for unknown `g` clearly stated | **PASS with repairs** (R-BALP-2, R-BALP-3): the profile object and the Proposition 3 equivalence are explicit and algebraically correct; the unknown-`g` limitations are clearly stated. Two notation/scope-clarity repairs are needed. |
| 3 | Finite verifier run / non-vacuity | **PASS**: `python3 -I docs/research/verify_506_bounded_ambiguity_lift_profile.py` passes (`source_shape: True`, `invariance: 1650`, `equivalence_exhaustive: 252868`, `bounded_ambiguity_lift_sanity: 8350`, `unknown_g_different_profiles: 240`, `OK`). Non-vacuous finite algebraic evidence only. |
| 4 | No closure claim / no scope drift | **PASS**: the note states "not Lean-checked; no closure claim", "not a new closure", and excludes unknown-length selector / near-full extension / general 5% theorem / lower bounds. It stays at exactly `epsilon = 1/20` and cites the scope lock. |
| 5 | `python3 scripts/check-research-docs.py` | **PASS** (run on the audit branch after adding this audit note): `research documentation integrity checks passed`. |

Overall: **FAIL** (mathematical instantiation error in Section 4; algebraic
core correct). Repairs R-BALP-1..R-BALP-3 are required before this lift note
should be treated as a correct repackaging of the source result.

## 1. Algebraic core (correct)

The setup matches the source object's column decomposition. Source
[bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) §3
uses subgroup `H = d Z_L` of order `q = L/d`, columns `j=0,...,d-1` with
positions `j+k*d`, `k=0,...,q-1`. The note renames source `d` to `g`
(`g=L/q`, the generator step / number of columns) and keeps `q=|H|`; this is
stated explicitly and is consistent.

The profile entry
`c_{H,C,p}(W) := |{h in H : W(x+h)=p(x) for every x in Pos(C)}|` matches the
source's orbit count: "c counts the number of h in H for which W[x+h]=p_x at
every specified position" and `E X_{H,C,p} = c_{H,C,p}/q` (source §3). The
no-channel algebraic definition is appropriate.

Proposition 3 is correct:
- (3)=>(1): for `W'=rot_s W`, `s in H`, reindexing `h'=h+s in H` gives
  `c_{H,C,p}(W')=c_{H,C,p}(W)` for every `(C,p)`.
- (1)=>(2): `C_all=(0,...,g-1)` has size `g`, `Pos(C_all)=Z_L`, and
  `W|_{Z_L}` is a pattern on `Pos(C_all)`, so (2) is a coordinate of (1).
- (2)=>(3): `c_{H,C_all,W|_{Z_L}}(W) >= 1` via `h=0`; equality gives some
  `h in H` with `W'(x+h)=W(x)` for all `x in Z_L`, hence `W'=rot_{-h}W`.

The equivalence is therefore an exact algebraic identity for a fixed subgroup
`H=gZ_L`; no channel/noise argument is needed.

The verifier exhaustively confirms this identity on the finite domain
`L=2..6`, all 4-ary cyclic words, all divisors `q|L` (252868 sampled/exhaustive
coordinate checks in the equivalence block, plus 1650 invariance checks). This
is non-vacuous finite evidence for the algebraic claim only.

## 2. R-BALP-1 (FAIL): anchor-frame `W` is instantiated as `S`

Section 4 states:

> "every queried empirical orbit statistic equals its oracle value and rounds
> to the correct integer `c_{H,C,p}(S)`. Consequently the algorithm has access
> to the relevant common-`g` profile entries of `S` and ... returns a word in
> `[S]_H^prof := {W' : Pi_H(W') = Pi_H(S)} = Orb_H(S) subseteq Orb_{H0}(S)`."

This does not match the source. Source §3 defines the anchor-frame clean word
`W = rot_{a_0} S` (anchor start `a_0`) and computes
`E X_{H,C,p} = c_{H,C,p}/q` for that `W`:
"Conditional on all latent starts, the oracle-aligned additional reads are
independent noisy copies of the same anchor-frame clean word
W=rot_(anchor start) S ... where c counts the number of h in H for which
W[x+h]=p_x..." Source §4 concludes "the assigned length-L word is an H
rotation of W, hence a rotation of S."

In general `c_{H,C,p}(W) != c_{H,C,p}(S)` unless the anchor start lies in the
relevant `H`-coset/stabilizer condition; `W` is a rotation of `S` but not
necessarily an `H`-rotation of `S`. Therefore the correct instantiation is

- queried/rounded counts are `c_{H,C,p}(W)` for `W = rot_{a_0} S`;
- the algorithm returns a word in `Orb_H(W) = {W' : Pi_H(W') = Pi_H(W)}`;
- this is a rotation of `S` (`Orb_H(W) subseteq Orb_{Z_L}(S)`), but it is not
  in general `Orb_H(S)` and not in general a subset of `Orb_{H0}(S)`.

The last inclusion claimed by the note is false as written: `Orb_{H0}(W) =
rot_{a_0} Orb_{H0}(S)`, which equals `Orb_{H0}(S)` only under an extra
anchor-alignment condition not stated or guaranteed.

**Repair (R-BALP-1).** In Section 4, introduce `W := rot_{a_0} S` (the
source anchor-frame word), replace `c_{H,C,p}(S)` / `Pi_H(S)` / `Orb_H(S)`
by `c_{H,C,p}(W)` / `Pi_H(W)` / `Orb_H(W)`, and replace the final inclusion
by "`Orb_H(W) subseteq Orb_{Z_L}(S)` (equivalently: an `H`-rotation of the
anchor-frame word, hence a rotation of `S`)". If the note wants to mention
`H0`, it may say only that `H <= H0` and `W` is some rotation of `S`; it must
not claim `Orb_H(W) subseteq Orb_{H0}(S)` without the anchor condition.

## 3. R-BALP-2 (minor): condition-(A) notation mismatch

Section 4 writes condition (A) as
`Hamming(S, rot_s S) >= 5 a_Q for every s in Z_L \ H0`. The source §1 defines
`a = ceil(sqrt(A_Q L b))` and states (A) as `Hamming(S, rot_s S) >= 5a`;
`A_Q` is a different constant (inside the definition of `a`). The symbol
`a_Q` is undefined in the note and conflates `a` with `A_Q`.

**Repair (R-BALP-2).** Replace `5 a_Q` by `5a` (matching the source) or spell
out `a = ceil(sqrt(A_Q L b))` with the source's notation.

## 4. R-BALP-3 (minor): profile-index vs. source-query-size scope

Section 2 defines `I_g` as tuples `C` with `1 <= |C| <= g` (all nonempty column
subsets/tuples, up to the full column count `g=L/q`). The source
reconstruction (§4) uses adaptively chosen tuples of size `<= q` and never
queries the whole `I_g` table. The note's remark says this, but Section 4's
"has access to the relevant common-`g` profile entries..." reads as if the
profile object were the queried object.

This is not an algebraic error (Proposition 3 is stated for `Pi_H` over
`I_g`; the source's constructive recovery identifies an element of the same
orbit class by a small queried subset on the good event). But the lift should
distinguish the full algebraic profile object from the queried certificate.

**Repair (R-BALP-3).** In Section 4, say "has access, on the good event, to
the queried orbit-count entries needed by the source reconstruction (a subset
of profile coordinates sufficient to identify `Orb_H(W)`)". Keep the full
`Pi_H` definition as the algebraic equivalence object.

## 5. Non-issues / confirmations

- The note correctly states "not a new closure", "no selector for unknown
  length", "no unknown-length selector, no near-full extension beyond the
  cited separate note, and no general 5% theorem is claimed".
- Unknown-`g` limitations (§5) are explicit: `g`/`H` inferred, not given;
  equivalence is algebraic for fixed `H`; different admissible `g` give
  different profile objects; uniform unknown-`g` treatment needs an additional
  selection/union argument not supplied.
- The verifier does not test the noisy/source algorithm; it tests the
  algebraic profile/equivalence claims the note actually makes. The note
  labels this as finite evidence only.
- The note stays at exactly `epsilon = 1/20` and within the scope lock.

## 6. Checks run

- `python3 -I docs/research/verify_506_bounded_ambiguity_lift_profile.py`
  (audited script, extracted from `c225e9d`): `OK` with counts
  `source_shape: True`, `invariance: 1650`,
  `equivalence_exhaustive: 252868`, `bounded_ambiguity_lift_sanity: 8350`,
  `unknown_g_different_profiles: 240`.
- `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed`.

## 7. Ledger

**Question.** Is the bounded-ambiguity lift to the stated common-`g` profile
class mathematically correct as a repackaging of
[bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md), and is
the profile/equivalence object explicit?

**Result.** The algebraic core is correct: for fixed `H=gZ_L`, the orbit-count
profile `Pi_H` is explicit and Proposition 3
(`Pi_H(W')=Pi_H(W) iff W' in Orb_H(W)`) is proved by the orbit-reindexing /
full-pattern witness argument, with non-vacuous finite exhaustive evidence.
The lift section has a concrete instantiation error (R-BALP-1): it uses the
original truth `S` where the source uses the anchor-frame word
`W=rot_{a_0}S`, wrongly concluding `Orb_H(S) subseteq Orb_{H0}(S)` instead of
"`H`-rotation of `W`, hence a rotation of `S`". Two minor notation/clarity
repairs are also needed (R-BALP-2, R-BALP-3).

**Epistemic class.** Independent audit of an algebraic repackaging note plus
finite exhaustive algebraic verifier evidence. No Lean proof. No source
theorem strengthened. No closure claim.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon=1/20`; source theorem/notation as in
[bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) §1-§4.

**Evidence.** This audit note; audited target commit `c225e9d`; verifier run
(`OK`, 252868 equivalence checks + 1650 invariance checks); source §3/§4
comparison.

**Failed approaches.** None (audit only).

**Recommended next packet.** Apply R-BALP-1..R-BALP-3 on the target branch (a
small wording/instantiation repair), then re-audit only the patched Section 4.
Do not treat the profile lift as a selector for unknown `g`/unknown length.

**Branch / commit.** `research/506-bounded-ambiguity-lift-profile-audit-20261228` @ (this commit).
