# #506 M2 proof hygiene: explicit constants for Lemma UNIT / Lemma FR (XREP') / XREP-RM propagation rows

Status: small hygiene note (no math changes). 2026-12-31, written against
`origin/optimal-noisy`. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2
only, exactly `epsilon = 1/20`, primitive circular singleton own-length
`L`-spectrum fibre, unknown `h >= L >= 2`, common read length `L`, `n` iid
uniform-start oriented reads, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`). No closure claim for milestone 2.
No mathematical claim is changed by this note.

## Purpose

HANDOVER priority 5 (session-44/45/46 context): quantify explicit constants (or
give a fail-closed list) for one concrete unresolved row/lemma among
UNIT / XREP' / XREP-RM, with citations.

The concrete row quantified here is the **Lemma FR rounding-denominator
constant `D_M` used by Theorem XR' (`XREP'`)** (the unit-free proposer in
[long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md) §4A),
together with a fail-closed list for the adjacent UNIT / XREP-R / XREP-RM
propagation rows. The underlying mathematics is audited in
[xrep-unit-free-506-review.md](xrep-unit-free-506-review.md) (PASS, repairs
R-XU-1/R-XU-2) and
[long-exact-repeat-proposer-506-review.md](long-exact-repeat-proposer-506-review.md)
(PASS, R-XR-1..R-XR-7); this note only makes the constants explicit.

## Sources (cited)

- [long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md) §4A:
  Lemma UNIT, Lemma FR, Proposition SC-U, Theorem XR' (`XREP'`), Corollary
  XR'-M (audited; R-XU-1/R-XU-2 applied).
- [xrep-unit-free-506-review.md](xrep-unit-free-506-review.md): independent
  audit of §4A; R-XU-1 gives the tight `D_M` bound and proves the loose
  "`M^4`" explanation false.
- [lemma-unit-euler-506.md](lemma-unit-euler-506.md): Euler/quotient existence
  step for Lemma UNIT (research note / proof sketch, not Lean-checked).
- [periodic-run-counts-506.md](periodic-run-counts-506.md) (`XREP-R`, audited):
  imports `XREP'` with `eps' = 1/(50H)` (loose `D_4=50`).
- [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)
  (`XREP-RM`, audited): imports `XREP-R`/`XREP'` parameters; `c_RM = 6 x 10^10`.
- [xreprm-remaining-506.md](xreprm-remaining-506.md): residual decomposition
  (no closure claim).

## Row 1 (concrete, quantified): Lemma FR / XREP' rounding denominator `D_M`

Context [imported, audited]. Lemma FR (long-exact-repeat-proposer §4A, as
audited by R-XU-1) reconstructs arrow counts from ratio estimates. It uses a
Farey rounding on `F_M = {a/b : 1 <= a <= b <= M}` with relative/count error
parameter `delta = eps' * h = 1/D_M`.

### Explicit constants

| Quantity | Explicit value / bound | Status | Citation |
| --- | --- | --- | --- |
| `M` (copy cap, default) | `4` | fixed by `XREP'`/`XREP-R`/`XREP-RM` | long-exact-repeat-proposer §4A; periodic-run-counts §0; medium-and-dominant-runs §0 |
| `D_M` loose (stated) | `4*M*(M-1) + 2`; `D_4 = 50` | [proved: stated/used bound] | Lemma FR / Theorem XR' as written; R-XU-1 notes it is valid but loose |
| `eps'` loose (stated) | `1/(D_M*H) = 1/(50*H)` at `M=4` | [proved: stated/used bound] | Theorem XR' / Proposition SC-U |
| Farey gap | distinct `a/b != c/d` in `F_M` => `|a/b-c/d| >= 1/(b*d) >= 1/(M*(M-1))` (and `>=1/M` when `b==d`) | [proved] | standard Farey gap; R-XU-1 [T1F] |
| nearest other to reduced `a/b` | `>= 1/(b*M)` | [proved: finite check M<=12; formula cited] | R-XU-1 |
| ratio error bound | `|x_e/x_{e0} - r_e| <= delta*(c_max+c(e))/(c_max*(c_max-delta)) <= 2*delta/(b-delta)`, where `r_e=c(e)/c_max=a/b` lowest terms, `|s_e|<=delta*h` | [proved: algebra] | R-XU-1 (exact identity + bound) |
| sufficient rounding condition | `2*delta/(b-delta) < 1/(2*b*M)` iff `delta < b/(4*b*M+1)`; worst case `b=1` | [proved] | R-XU-1 |
| `D_M` tight (sufficient) | `4*M+2`; `D_4 = 18` | [proved: sufficient, audit] | R-XU-1 |
| tight necessity boundary | `delta > 1/(4*M-1)` makes the two-count-1-arrow witness cross the rounding midpoint; therefore `D <= 4*M-1` is not sufficient for this rounding rule | [proved: witness] | R-XU-1 (ratio `(1-delta)/(1+delta)`) |
| loose-to-tight sample/cost scale factor (main `D^2` terms) | `((D_loose)/(D_tight))^2 = ((4*M*(M-1)+2)/(4*M+2))^2`; `M=4: (50/18)^2 = 625/81 = 7.716...` | [proved: algebraic; asymptotically ~`M^2`] | R-XU-1; verifier |
| `c_XR'(4)` stated (loose) | `4 x 10^10` (`Need'` max `33,042,793,078.09` at `(404,1,30)`) | [proved/numerical: in note+audit] | Proposition SC-U / R-XU-1 |
| `c_XR'(4)` tight-scale implication | main sample sizes scale by `(50/18)^2`; audit reports `Need'` at `(404,1)` with `D=18` as `1.178 x 10^10` | [numerical: imported from R-XU-1, not recomputed here] | R-XU-1 (numerical) |
| Corollary XR'-M loose formula | `c_XR'(M) = 4 x 10^10 * ((4*M*(M-1)+2)/50)^2`; `M=5: 107,584,000,000`; `M=8: 817,216,000,000` | [proved: stated formula arithmetic] | Corollary XR'-M; verifier |

### Fail-closed propagation status (unresolved for propagation)

The tight constant is quantified by R-XU-1 but is **not propagated** through the
notes that currently state/use `eps' = 1/(50H)` / `D_4=50`:

| Row | Constant currently used | Tight quantified value | Status |
| --- | --- | --- | --- |
| Lemma FR / Theorem XR' (`XREP'`) | `D_4=50`, `c_XR'(4)=4 x 10^10` | `D_4=18` suffices; `Need'` at `(404,1)` reported `1.178 x 10^10` (imported numerical) | quantified but loose; no note change required by this hygiene packet |
| `XREP-R` (periodic-run-counts) | imports `eps'=1/(50H)` | would follow from `XREP'` propagation; also affects (R4) calibration per R-XU-1 | fail-closed: not propagated |
| `XREP-RM` (medium-and-dominant-runs) | imports `XREP-R`/`XREP'`, `eps'=1/(50H)` | would follow from `XREP-R`/`XREP'` propagation | fail-closed: not propagated |

R-XU-1 explicitly warns: "Note also that `XREP-R` (the periodic-run note)
calibrates its condition (R4) to `eps' h <= 1/50`, so a change of `D` must be
carried there." Therefore this note does **not** change `D` in any source note.

## Row 2 (fail-closed): Lemma UNIT

Lemma UNIT is the structural statement used by `XREP'`: for a primitive
`S in C_506(L)`, the `L`-mer counts have gcd 1 (long-exact-repeat-proposer §4A,
as audited). The quotient/Euler existence step is stated in
[lemma-unit-euler-506.md](lemma-unit-euler-506.md).

| Quantity | Explicit value / bound | Status |
| --- | --- | --- |
| numeric sample/runtime constant | none (structural lemma) | fail-closed: no numeric constant to quantify; lemma is qualitative |
| quotient length | `M = h/g`, integer, `1 <= M <= h/2` when `g >= 2` divides all `L`-mer counts | [proved: arithmetic] |
| common divisor | integer `g >= 2` dividing every `c_S(u)` and hence dividing `h = sum_u c_S(u)` | [proved: arithmetic] |
| Lean assembly status | not assembled; SpectrumPower / `C_506` connection still open per lemma-unit-euler-506.md "What remains" | fail-closed: not a constant-quantification item |

This row is fail-closed for "numeric constant quantification": there is no
missing numeric constant analogous to `K_M`; the remaining work is Lean
assembly / proof packaging.

## Row 3 (fail-closed context): XREP-RM constants already explicit

For completeness of the requested UNIT/XREP'/XREP-RM cluster: XREP-RM's main
constants are already explicit in
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)
(`c_RM = 6 x 10^10`, block failure `<= 10*2^-12`, vote `<=2^-u`, `M=4`,
`m_B`, `m_D` formulas, Proposition SC-RM). The unresolved XREP-RM items are
structural residual cases (`R_struct`, `R_meter` / BAL, TWO, SHADOW, SAMECTX,
R5, R6+, `h==L`, high periods), not missing numeric constants in Theorem RM;
see [xreprm-remaining-506.md](xreprm-remaining-506.md). Fail-closed: no
additional Theorem-RM numeric constant is quantified here.

## Evidence / verifier

Finite verifier:
`python3 -I docs/research/verify_506_proof_hygiene_unit_constants.py`
(prints `OK`). Mutation:
`python3 -I docs/research/verify_506_proof_hygiene_unit_constants.py --mutate`
(exits 1).

The verifier checks: `D_M` loose/tight formulas and values; Farey-gap lower
bounds and nearest-other lower bounds for `M<=12`; the ratio-error algebraic
bound; the sufficiency equivalence `2*delta/(b-delta) < 1/(2*b*M) <=> delta <
b/(4*b*M+1)` and worst case `b=1`; the necessity crossing witness for
`delta > 1/(4*M-1)`; the loose-to-tight scaling factor (including
`M=4 -> 625/81`); the Corollary XR'-M arithmetic values; and the fail-closed
row markers. It does not re-prove Lemma FR, Theorem XR', XREP-R, or XREP-RM.

## Non-claims

- No closure claim for milestone 2.
- No change to `D_M`, `eps'`, (R4), or any source theorem/note.
- No Lean proof.
- No claim that the tight `D_M=4M+2` has been propagated to XREP-R/XREP-RM.
- No claim that Lemma UNIT is Lean-assembled.

## Ledger

**Question.** HANDOVER priority 5 proof hygiene: make explicit constants (or a
fail-closed list) for one concrete unresolved row/lemma among
UNIT/XREP'/XREP-RM (session-44/45/46 context), with citations.

**Result.** Quantified the Lemma FR / XREP' rounding-denominator row: loose
`D_M=4*M*(M-1)+2` (`D_4=50`, `c_XR'(4)=4 x 10^10`) and tight sufficient
`D_M=4*M+2` (`D_4=18`) with the explicit sufficiency/necessity boundary and
scaling factor `(D_loose/D_tight)^2` (`625/81` at `M=4`), citing R-XU-1.
Recorded fail-closed propagation: XREP-R and XREP-RM still inherit
`eps'=1/(50H)` and R-XU-1 requires carrying any `D` change through (R4).
Recorded Lemma UNIT as structural (no numeric constant) and XREP-RM Theorem RM
constants as already explicit.

**Epistemic class.** [proved]: formula/algebra checks in verifier
(Farey-gap arithmetic, sufficiency equivalence, necessity witness, scaling).
[imported/audited]: Lemma FR/Theorem XR'/Corollary XR'-M statements and R-XU-1
audit conclusions; XREP-R/XREP-RM constants and residual decomposition.
[numerical, imported]: `Need'=1.178 x 10^10` at `D=18`, `(404,1)` from R-XU-1
(not recomputed). No closure claim.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); cited notes
and audits as listed.

**Evidence.** This note; `verify_506_proof_hygiene_unit_constants.py` (`OK`,
`--mutate` exits 1).

**Failed approaches.** None (hygiene-only packet).

**Recommended next packet.** If desired as a separate math-preserving hygiene
packet: propagate the tight `D_M=4M+2` constant consistently through
`XREP'`/`XREP-R`/`XREP-RM` only after re-auditing the XREP-R (R4) calibration
and the SC-RM constant tables; otherwise leave the loose bound in place.

**Branch and commit.** `research/506-s51-proofhygiene-unit-constants-20261231`,
based on `origin/optimal-noisy`.
