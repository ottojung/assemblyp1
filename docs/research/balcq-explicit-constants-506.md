# Explicit constants for map row 19 (BALC, Q=2) (#506, exactly `epsilon = 1/20`)

Status: research note (proof-hygiene / constant extraction), not Lean-checked.
2026-12-26, read against `origin/optimal-noisy` at `43f383a0` on branch
`research/506-s51-m2proofhygiene6-20261226`. It makes the constants for
map-v2 row 19 (`BALC_Q`, `Q = 2`, session-45 row) fully explicit by
extracting the explicit values already present in the source note and
composing them with the explicit generator constants cited by that note.
No new theorem is proved; no milestone 2 completion is claimed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Sources (merged/audited as recorded there):
- Row 19-23 source: [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md),
  §1-§6 (session-45 independent audit; no concrete mathematical/accounting
  defect found; draft partial result, not peer-reviewed publication).
- Near-full generator used by §5: [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md),
  §0/§1 (independently reviewed/audited as recorded there).
- Full-length fallback generator used by §5: [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md),
  §0/§1 (independently reviewed/audited as recorded there).
- Map row: [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md)
  §1.1 row 19 (`BALC_Q`, `Q = 2..6`, "absolute" in map; this note makes
  `Q = 2` explicit). Related hygiene notes:
  [const-rows-44-46-506.md](const-rows-44-46-506.md),
  [monotone-lap-cq-506.md](monotone-lap-cq-506.md).

Labels: [proved] = elementary arithmetic/logic from the cited explicit source
formulas; [imported] = stated by the cited audited/reviewed source note;
[judgement] = interpretation/composition choice not stated as a single named
constant in the source.

## 1. Row 19 target

Map v2 row 19 is `BALC_2` (`BALC_Q`, `Q = 2`): bounded-ambiguity length
certificate on the near-full band, with
`D(S, s) >= 2(h - L) + 12(Q + 1) a_h` off a subgroup of order `<= Q`,
`L <= h < 6L/5` (and nonempty at `h > L` only for `h >= 9.6 x 10^5` by the
source/map note), `Q = 2` fixed. The map records `c_q` as "absolute". The
source note gives explicit threshold/guard formulas but names the end-to-end
composition as `C_1(Q), C_2(Q)` only qualitatively. This note records the
explicit Q=2 constants.

## 2. Explicit constants extracted from the source (row 19, Q=2)

| Quantity | Formula (source) | Q=2 value | Citation | Class |
|---|---:|---:|---|---|
| threshold-selection constant | `C_Q^thresh = 2^28 (Q+1)^2` | `2,415,919,104` | BALC §3 | [imported] |
| fresh reads per group | `m = C_Q^thresh * L^3` | `2,415,919,104 * L^3` | BALC §3 | [imported] |
| independent groups | `g = t + 2` | `t + 2` (`t >= 3`) | BALC §4 | [imported] |
| certification reads (one half) | `(m + 1) * g` | `(2,415,919,104 * L^3 + 1) * (t + 2)` | BALC §3-§5 | [proved arithmetic from imported formulas] |
| anchor good-event failure | `<= 4 L 2^(-32b) <= 1/64`, `b=ceil(log2 L)` | same | BALC §2 | [imported] |
| frequency-union failure | `<= 2^17 (Q+1)^2 / C_Q^thresh <= 1/64` | `2^17 * 9 / 2,415,919,104 = 1/2048 <= 1/64` | BALC §3 | [proved arithmetic] |
| per-group failure | `<= 1/32` | `<= 1/32` | BALC §4 | [imported/proved] |
| vote failure | `<= 2^g (1/16)^(g/2) = 2^-g <= delta/4` | `<= 2^-(t+2)` | BALC §4 | [proved arithmetic] |
| threshold grid | `T_j = p0 L + (8j+4)a`, `j=0..Q`, `p0=29/300`, `a=ceil(sqrt(16 L b))` | `j=0,1,2` (3 centers, 6 endpoints) | BALC §2-§3 | [imported] |
| endpoint error margin | `|z - c_j/h| <= 8e`, `e=1/(256 L^2)` | `8e = 1/(32 L^2)` | BALC §3 | [imported] |
| denominator-separation margin | distinct `c/h` differ by `> 1/(4L^2)` in `5h < 6L`, and `16e < 1/(4L^2)` | `16e = 1/(16 L^2) < 1/(4 L^2)` | BALC §4 | [proved arithmetic] |

The Q=2 threshold constant is therefore fully explicit: `C_Q^thresh(Q=2) =
2^28 * 9 = 2,415,919,104`.

## 3. Imported generator constants used by the composition (Q=2)

BALC §5 composes the certification stage with the bounded-ambiguity
generators (PR #536 lineage, cited by the source). Their Q=2 constants are
explicit in those source notes:

| Generator | Formula | Q=2 value | Citation | Class |
|---|---:|---:|---|---|
| near-full generator `C_Q` | `r_Q=floor(log2 Q)+1`, `R_Q=6*2^(r_Q)`, `C_Q = 8 Q^2 R_Q^2 (r_Q + 10 + ceil(log2(128 Q r_Q 4^(r_Q))))` | `r_2=2, R_2=24, C_2=460,800`, `C'_2=C_2+1=460,801` | partial-rotation-ambiguity §0/§1 | [imported] |
| near-full `A_Q` | `A_Q = 32 + ceil(log2(C_Q + 1))` | `A_2 = 51` | partial-rotation-ambiguity §0 | [imported] |
| full-length generator `C_Q` | `R_Q=2^(Q^2)`, `C_Q = 8 Q^2 R_Q^2 (Q + 10 + ceil(log2(128 Q^2 4^(Q^2))))` | `R_2=16, C_2=237,568`, `C'_2=237,569` | bounded-rotation-ambiguity §0/§1 | [imported] |
| full-length `A_Q` | `A_Q = 16 + ceil(log2(C_Q + 1))` | `A_2 = 34` | bounded-rotation-ambiguity §0 | [imported] |

The source's §5 composition guard uses `n2 >= 2(C_gen+1)L(t+2+2b)` for the
selected-length generator branch (with `C_gen` the fixed constant from that
generator). For Q=2 the near-full generator gives `C_gen+1 = C'_2 = 460,801`.

## 4. Explicit sufficient end-to-end certification constant (Q=2)

This is a small explicit packaging of the source's stated guards; it is not
claimed to be optimal.

- **Certification half (length estimate).** Needs `(m+1)g <= floor(n/2)`.
  Using `g=t+2 <= (5/3)t` for `t>=3` and `m+1 <= (C_Q^thresh + 1)L^3`,
  a sufficient explicit condition is
  `n >= 2*(C_Q^thresh + 1)*L^3*(t+2)`.
  For Q=2 this is `n >= 4,831,838,210 * L^3 * (t+2)`.

- **Generator half (selected length, near-full branch).** Source guard is
  `n2 >= 2(C'_Q_nearfull)*L*(t+2+2b)` and `n2 = ceil(n/2)`. Since
  `t+2+2b <= t+2+2*L <= 3*L*t` is loose but the source also states
  `C_2(Q)L^3 t` pays both certification and second-block guards for `B>L`,
  the certification term dominates for `L>=2`.

- **Conservative explicit end-to-end constant (Q=2, row 19).** Taking the
  dominating certification term and the source's `B>L` form gives a
  sufficient explicit constant
  `C_2^{end} := 10 * (C_Q^thresh(2) + 1) = 24,159,191,050`
  such that `n >= C_2^{end} * L^3 * t` pays the certification half for all
  `L>=2, t>=3` (since `2*(t+2) <= 10*t/3 <= 10*t` is crude; the tighter
  `2*(C_Q^thresh+1)*(t+2) <= (10/3)*(C_Q^thresh+1)*t` also suffices).
  The note records the tighter sufficient form as:
  `n >= 2*(2,415,919,105) * L^3 * (t+2)` (certification half, exact in the
  source formulas). The generator half is lower order in the near-full band
  under the source's stated guards.

This makes row 19's constant explicit as a number/formula pair: the
certification-stage constant is exactly `C_thresh(2)=2,415,919,104` and the
explicit sufficient end-to-end certification count is
`2*(C_thresh(2)+1)*L^3*(t+2)`; the composed branch remains subject to the
imported generator hypotheses/guards cited in §3.

## 5. Finite verifier/check

`docs/research/verify_506_balcq_explicit_constants.py` checks (finite exact
arithmetic): Q=2 formula values; the frequency-union and vote inequalities;
the denominator-separation margin; the threshold-grid spacing/disjointness;
the A_Q/C'_Q generator values for Q=1..6; and the explicit end-to-end bound
`2*(C_thresh(2)+1)*L^3*(t+2) is sufficient for (m+1)*g <= n/2 (i.e. >= 2*(m+1)*g)` for sample ranges of `L,t`.
`--mutate` breaks one claimed constant/inequality and must fail.

## 6. Evidence / non-claims

- [proved]: arithmetic identities/inequalities in this note (checked by the
  verifier).
- [imported]: all probabilistic/model statements and the certification/generator
  theorem claims are from the cited source notes; this note does not re-prove
  them.
- No closure claim for milestone 2.
- No new theorem, no new lower bound, no selector claim.
- No claim that `C_2^{end}` is optimal.
- No change to [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md)
  or the map.
- Rows 20-23 (Q=3..6) have the same formula with the Q values tabulated by the
  verifier; this note's fully-explicit focus is row 19 / Q=2 only.

## Ledger

**Question.** HANDOVER priority 5 proof hygiene: make explicit constants for
one of session-44/45/46 rows or row 29 fully explicit in a note with a finite
verifier/check, building on merged proof-hygiene notes.

**Result.** Added a focused hygiene note for map-v2 row 19 (`BALC_Q`, Q=2,
session-45 row), extracting the explicit threshold constant
`C_thresh(2)=2^28*9=2,415,919,104`, per-group/vote/separation margins, and the
imported Q=2 generator constants, with an explicit sufficient end-to-end
certification count and a finite arithmetic verifier.

**Epistemic class.** [proved] arithmetic/inequalities checked by verifier;
[imported] source theorem/model claims from the cited audited notes. No
closure claim.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); hypotheses
of [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md)
and its cited generator notes.

**Evidence.** `verify_506_balcq_explicit_constants.py` (`OK`, `--mutate` fails);
`python3 scripts/check-research-docs.py` passes.

**Failed approaches.** None attempted; hygiene-only packet.

**Recommended next packet.** Apply the same explicit-constant extraction to
row 20-23 (Q=3..6) or row 24 (GEM) if desired, or return to substantive #506 M2
frontier work per HANDOVER priorities.

**Branch and commit.** `research/506-s51-m2proofhygiene6-20261226`, based on
`origin/optimal-noisy`.
