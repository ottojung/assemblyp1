# Audit: bal-two-meters-506.md (BAL pair meter + TWO weighted multi-run meter synthesis, #506, s51)

**Audit target:** `origin/research/506-s51-baltwometers-20261225` at
`d91357c8` (note `docs/research/bal-two-meters-506.md`, verifier
`docs/research/verify_506_bal_two_meters.py`), audited on a branch based on
`origin/optimal-noisy` at `1fe7df28`.  The target was not written by this
agent.  Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`, branching permitted, `n` iid
uniform-start oriented reads of common length `L`, estimator gets neither
`h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`).  No closure or
milestone-2 claim is audited as proved.

## Verifier rerun (this audit)

From `docs/research/`:

- `python3 -I verify_506_bal_two_meters.py` ->
  `OK: 347 checks passed (blocks A B C H L)`.
- `python3 -I verify_506_bal_two_meters.py --mutate` ->
  `MUTATE: 5/5 mutations caught` (exit 1).

Source verifiers rerun independently:

- `python3 -I verify_506_bal_meter.py` ->
  `OK: 1214 checks passed (5 blocks: A B C D E)`,
  `Bpair(AA,BAL)=2025514118961`; `--mutate` caught 5/5.
- `python3 -I verify_506_two_meter.py` ->
  `OK: 1571 checks passed (blocks A-F,L)`; `--mutate` caught 6/6.
- `python3 -I verify_506_highp_witness.py` -> `OK` (mutate caught).
- `python3 scripts/check-research-docs.py` -> passed.

## Itemized audit

### (1) Scope and non-closure

**PASS.** The note is explicitly scoped to the M2 residual question inside
XREP-RM (HANDOVER priority 4) and states "No milestone-2 completion claim"
and "No closure of BAL, TWO, SHADOW, SAMECTX, (R5), (R6+), h==L, or
high-period instances." It adds no proposer, no family-size count, no change
to `c_RM`, and no Lean proof. The verifier [L] confirms all local links
resolve.

### (2) BAL pair-meter claims

**PASS (with inherited repair R-BALM-1 already applied in the source note,
plus R-BT-2 below).**

- Lemma PM (mean `f_q/h`, variance `<= 3 rho^2/m + V_q`, graph identity,
  J=1 spatial/delta identity, route A and route D margins) is correctly
  summarized; it matches `bal-meter-506.md` (audited PASS, R-BALM-1).
- Proposition BAL-PM numbers verified: `BAL = (AC)^2475 + 25 A + 25 C`
  shuffled by `Random(50656)`, `L=1000`, `h=5000`, `J=1`,
  `P_1=AC`, `Omega=57.1395 > 23`; `f_A=f_C=2500`,
  `delta_A=delta_C=0`; `f_AA=f_CC=13`, `f_AC=f_CA=2487`,
  `n_AA=n_CC=0`, `delta_AA=delta_CC=26 != 0`; route A applies to
  `AA`/`CC`. Independently recomputed: `Bpair(AA)=2,025,514,118,961`
  (`~2.03 x 10^12`), far above the `c_B h^4/L` budget.
- Proposition BAL-OB (J=1, p=2, `{a,b}` pair-balance forces pure
  alternation; BAL is not pair-balanced) is correctly summarized and
  correctly scoped to the stated case.
- The note does not claim BAL is closed at budget or listed by the family.

**Repair R-BT-2 (minor, applied):** `bal-meter-506.md`'s Ledger still
carried the pre-R-BALM-1 number `688,763,581,569` (`~6.89 x 10^11`)
after the body and verifier had been corrected to `2,025,514,118,961`.
The Ledger has been updated to the repaired value. This does not change
any conclusion.

### (3) TWO weighted multi-run meter claims

**PASS conditionally (R-BT-1 below; the model-independent facts pass).**

- Lemma WM identities (winding invariance, mean/variance decomposition,
  common-period spatial cancellation, reciprocal margin) are correctly
  summarized and match `two-meter-506.md` (audited PASS with repairs
  R-2M-1, R-2M-2).
- Proposition TWO-WM numbers verified: witness
  `A^4500 + R1 + (CGT)^400 + R2`, `|R1|=|R2|=150`,
  `Random(50657)`, `h=6000`, `J=2`, `p_1=1`, `p_2=3`;
  letter counts `(4561,471,491,477)`; winding-invariant equations
  `v_0+v_A=0`, `3v_0+v_C+v_G+v_T=0`; solution space
  `{(a,-a,b,c,-3a-b-c)}`; `D_{C-G}=-20`, `D_{C-T}=-6`, `D_A=8`
  (all nonzero); `L'=999`; `Nbad=2296` of 6000 starts; WM(5) sufficient
  condition passes for `v^(C-G)` and `v^(A)` (verifier [C]).
- O-TWO-LCM (`lcm(101,103)=10403`) and O-TWO-BAL are correctly stated
  as obstructions to this meter shape, not absolute impossibility.
- The note does not claim TWO is closed or listed.

**Repair R-BT-1 (moderate, applied to the synthesis note):** Lemma WM is
stated for a generic affine statistic with coefficients `q0, K-q0`. The
#506 5% inverse-channel instantiation has `q0 = 0, K-q0 = 1` under
Lemma S, but the note's coefficients (`q0=19/144, K-q0=17/36` in
`two-meter-506.md`, with an inconsistent parenthetical `q0=7/48` in its
proof) do not match that model or the raw indicator
(`P(Y=b|X=b)=19/20`). This is the inherited repair R-2M-1 from
`two-meter-506-review.md`. The synthesis note now carries an explicit
caveat in its "does not claim" list: the winding-invariant identities,
the `D_v` values, the lcm/Nbad facts, and the WM(5) spatial condition are
model-independent and are unaffected by that repair, while the mean,
variance, and margin constants are not derived for the #506 channel here.
A small consistency repair was also applied to `two-meter-506.md` (the
proof parenthetical now matches the notation block).

### (4) HIGH-P high-period claims

**PASS.** All parameters verified by `verify_506_highp_witness.py`
(block [H] of the synthesis verifier, 347 total checks): construction
`rng=random.Random(50642)`, 4000 base letters, `P` first primitive word of
length 300, `S = base[:2000] + P^inf[0,1100) + base[2000:]`;
`L=1000`, `h=5100`, `|P|=300`, `P` primitive, `p_R(1000)=249`,
`p_high(1000)=499`, `249 < 300 <= 499`, `dmin=149` at shift 300,
`tau_LW=223`, `tier=289`, `2L/5-1=399`, `149 < 223,289,399`;
low threshold `J=0`, (R1) fails; high threshold member of `H_RR+`,
`r7=True`, `J=1`, one class of period 300. The note correctly describes
HIGH-P as a concrete witness, not a proof that all high-period truths are
handled, and as remaining in `R_struct` at the low threshold.

### (5) Exact residual decomposition

**PASS.** Verifier block [A] (347 checks total) confirms the Boolean
decomposition
`D_RM \ H_RM = R_struct union R_meter` with
`R_struct = {not (R1 and R2 and R3M and R5 and R6+)}` and
`R_meter = {Common, J>=1, not (R4), not (L*)}`, splitting into
`R_BAL` (J=1, no absent letter, balanced or below route-D threshold,
(R4) failing; witness BAL) and `R_TWO` (J>=2, no absent letter, (R4)
failing; witness TWO). Witness memberships (SHADOW/SAMECTX/HIGH-P in
`R_struct`; MED listed by XREP-RM branches `s`/`m`, hence not in
`R_struct`) are consistent with `medium-and-dominant-runs-506.md` and
`periodic-run-counts-506.md`. (R5)/(R6+) are correctly left as open side
conditions.

### (6) Links and documentation integrity

**PASS.** `verify_506_bal_two_meters.py` block [L] and
`scripts/check-research-docs.py` both pass on the repaired branch.

## Non-blocking notes

- `bal-meter-506.md`'s status line still reads "not audited" although an
  audit (`bal-meter-506-review.md`) exists and passed; cosmetic only.
- `bal-pair-witness2-506.md` (the follow-up run-rich combined-rarity
  witness) exists on its own branch and is not cited by the synthesis
  note; no change required, but a future consolidated witness note may want
  to cite it.
- The synthesis note cites `bal-highp-synth-506.md` and
  `list-completeness-map-v2-506.md`, which are present on `origin/optimal-noisy`.

## Overall

**PASS with repairs** (R-BT-1 moderate, R-BT-2 minor). The synthesis note's
finite/algebraic claims are verified by `verify_506_bal_two_meters.py`
(347 checks, mutate 5/5), and its BAL/TWO/HIGH-P facts are independently
corroborated by the source verifiers. The repairs are documentation-only:
an inherited channel-coefficient caveat for Lemma WM (R-BT-1) and a stale
Ledger number in `bal-meter-506.md` (R-BT-2). No closure or milestone-2
claim is made.

## Ledger

**Question.** Independently audit the BAL pair meter and TWO weighted
multi-run meter results (synthesis note
`bal-two-meters-506.md`), including the HIGH-P high-period case and the
exact residual decomposition inside XREP-RM, and report PASS/FAIL with
repairs. No milestone-2 completion claim.

**Result.** PASS with repairs. The synthesis note's finite/algebraic claims
verify (`OK: 347 checks`, `--mutate` 5/5), and its BAL/TWO/HIGH-P facts are
independently corroborated by `verify_506_bal_meter.py` (1214 checks),
`verify_506_two_meter.py` (1571 checks), and
`verify_506_highp_witness.py`. Repairs applied: R-BT-1 (Lemma WM channel
coefficient caveat, inherited from R-2M-1) and R-BT-2 (stale Bpair number
in `bal-meter-506.md` Ledger). No closure or milestone-2 claim.

**Epistemic class.** [proved]: Lemma RES Boolean decomposition, Lemma PM,
Lemma WM algebra, Proposition BAL-OB, Proposition HI classification of
HIGH-P, and the inherited audited results. [numerical]: BAL/TWO/HIGH-P
witness arithmetic and finite checks in the verifiers. [judgement]: budget
interpretation, non-coverage remarks, and the channel-coefficient caveat.
No closure claim.

**Assumptions.** Scope lock `joint-input-linear-goal-506.md`; imported
audited results of `medium-and-dominant-runs-506.md`,
`bal-meter-506.md`, `two-meter-506.md`, `highp-witness-506.md`,
`periodic-run-counts-506.md`, `xreprm-remaining-506.md`,
`bal-pair-witness-506.md`, `bal-highp-synth-506.md`, and
`list-completeness-map-v2-506.md`. `L >= 400` for the XREP-RM residual,
`L >= 2`, `h > L` for the witness applications.

**Evidence.** `verify_506_bal_two_meters.py` (OK, 347 checks, --mutate
fails); `verify_506_bal_meter.py` (OK, 1214 checks, --mutate fails);
`verify_506_two_meter.py` (OK, 1571 checks, --mutate fails);
`verify_506_highp_witness.py` (OK, --mutate fails);
`scripts/check-research-docs.py` (passed).

**Failed approaches.** No new construction attempted; the note records
obstructions rather than claiming closure. The channel-coefficient repair
(R-2M-1) was not fully resolved here; it is flagged as an inherited open
repair.

**Recommended next packet.** (a) Resolve R-2M-1 fully by deriving the
#506 5% inverse-channel (or raw-indicator) instantiation of Lemma WM with
matching variance/range constants; (b) a budget-feasible BAL pair or
combined-pair statistic with explicit certifiability; (c) a certifiable
`D_v != 0` / Nbad-from-`G_S` criterion for the TWO weighted meter. Each
remains below M2 closure.

**Branch and commit.** `research/506-s51-baltwometersaudit-20261225`,
based on `origin/optimal-noisy`.