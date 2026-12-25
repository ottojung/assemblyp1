# XREP-RM residual after the BAL/TWO meter notes (#506, M2)

**Status.** Exact synthesis note (residual decomposition). No closure claim for
milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 residual question stated below is in scope.

## 0. Question

[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (audited,
PASS with repairs R-MD-1..R-MD-5) proves Theorem RM: two branches
`XREP-RMs` / `XREP-RMm` are raw-complete on `H_RMs(L)` / `H_RMm(L)` with
`c_RM = 6 x 10^10`, worst-case `O(nL+L)`, block failure at most `10 * 2^-12`,
vote failure at most `2^-u`, one output word per branch. The note leaves
obstructions SHADOW, SAMECTX, BAL, TWO, and the side cases (R5), periods above
`L/2`, `h = L`.

The handover (priority 4) asks for meters for BAL (pair meter) and TWO
(weighted multi-run meter) in XREP-RM.  This note records what is settled or
obstructed by the available meter note(s), and states the exact residual case
set inside the XREP-RM domain.

## 1. Sources

Read on `origin/optimal-noisy` (merged into this branch at `57b990cb`):

- [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) and
  [medium-and-dominant-runs-506-review.md](medium-and-dominant-runs-506-review.md)
  (Theorem RM, Lemmas TB/HF/GI'/MK'/LM, DOM-COV, witnesses SHADOW/SAMECTX/BAL/TWO).
- [bal-meter-506.md](bal-meter-506.md) and
  [bal-meter-506-review.md](bal-meter-506-review.md) (Lemma PM pair meter,
  Proposition BAL-PM, Proposition BAL-OB; audit PASS with repair R-BALM-1).
- [two-meter-506.md](two-meter-506.md) and
  [two-meter-506-review.md](two-meter-506-review.md) (Lemma WM, Proposition
  WM-COST, Proposition TWO-WM, O-TWO-LCM, O-TWO-BAL).
- [periodic-run-counts-506.md](periodic-run-counts-506.md) (XREP-R, class
  H_RR, R4/SC).
- [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (§3.4
  residual witnesses).

## 2. XREP-RM domain and clause decomposition

Fix `L >= 400`, `tau = p_R(L)`, and `k_S = k_S(h)`.  Let
`D_RM(L) := {S in C_506(L) : h > L}` with run windows at threshold `tau`.

Clauses (as in [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)
§3.1): (R1) non-run windows have short certifying patterns and are not
over-used as run windows; (R2) every non-run `lambda`-window occurs at most
`M=4` times; (R3M) ISO_{P_j}(k_S) for every run class (no shadowed medium
match); (R4) dominance `Omega + P/(2D') <= 23` when `J>=1`; (R5) gcd 1 of
non-cycle arrow counts when `J>=1`; (R6+) distinct run classes do not overlap
by a long/medium-length>=k_S match; (L*) absent letter, or `J==1` and some
letter b has `delta_b != 0` and `L' V_b <= delta_b^2`.

The common clauses are `Common := (R1) and (R2) and (R3M) and (R5) and (R6+)`.
Theorem RM gives

`H_RMs(L) = {S in D_RM(L) : Common and ((J==0) or (R4))}`,
`H_RMm(L) = {S in D_RM(L) : Common and ((J==0) or (L*))}`.

**Lemma RES (XREP-RM complement, exact).** [proved by Boolean algebra from the
definitions; verifier [A]] For `S in D_RM(L)`,
`S notin H_RM(L) := H_RMs(L) union H_RMm(L)` iff

`(not Common) or (J>=1 and not (R4) and not (L*))`.

Moreover the two disjuncts are disjoint in effect only as written (the second
implies Common).  The first disjunct is the structural/common residual
`R_struct`; the second is the meter/dominance residual `R_meter`.

*Proof.* If `J==0` then Common implies both `H_RMs` and `H_RMm`.  If `J>=1`,
membership in `H_RMs` is `Common and (R4)`, in `H_RMm` is `Common and (L*)`;
negating the union gives `not Common or (not (R4) and not (L*))`.  The `J>=1`
condition is redundant under `not (R4)` as written (R4 is "if J>=1"), but kept
explicit for readability. ∎

## 3. The meter/dominance residual `R_meter`

Assume `Common` and `J>=1`.  `R_meter(L)` is

`R_meter(L) := {S in D_RM(L) : Common, J>=1, not (R4), not (L*)}`.

Negating (L*) gives two explicit subfamilies [proved from definition of (L*);
verifier [A]]:

- **BAL-type (`J==1`)**: `J==1`, no letter occurs in `S` and outside `P_1`, and
  for every letter `b`, not (`delta_b != 0` and `L' V_b <= delta_b^2`).
  The balanced-composition subcase is `delta_b == 0` for all `b` (Lemma LM(4)
  makes route D blind).  The below-threshold subcase is
  `some delta_b != 0 but every such b has h < h*_b = L' sum_s d_s^2/(p^2 (sum_s d_s)^2)`.
- **TWO-type (`J>=2`)**: `J>=2` and no letter occurs in `S` and outside all
  `P_j` (every alphabet letter is used by some run word).

`R_meter` is the union of these two subfamilies intersected with `not (R4)`.
When (R4) holds, the same (L*)-failure is harmless because branch `s` applies.

## 4. BAL pair-meter note: settled and obstructed

[imported: bal-meter-506.md (audit PASS with repair R-BALM-1);
medium-and-dominant-runs-506.md §7, Proposition DOM-COV, §8] The BAL witness is
`(AC)^2475` plus 25 `A`s and 25 `C`s shuffled by `Random(50656)` (`L=1000`,
`h=5000`, `J=1`, `P_1=AC`, `Omega=57.1 > 23`).  It has no absent letter and
`delta_b = 0` for every letter (`f_A=f_C=2500`, `p=2`, `n_A=n_C=1`, so
`delta_b = p f_b - n_b h = 0`); (L*) fails on the balanced subcase and (R4)
fails [numerical/imported].

**Settled (proved/numerical in bal-meter).** Lemma PM gives the contiguous-pair
meter `Z_q`: mean `f_q/h`, variance `<= 3 rho^2/m + V_q`, graph identity
`f_q = F_q + sum_j n_{j,q} w_j`, J=1 spatial/delta identity
`delta_q = p f_q - n_q h = p F_q - n_q C = p sum_s d_{q,s}`, route A for pairs
(absent from every run word), and route D for pairs (J=1, delta_q != 0,
margin).  Proposition BAL-PM shows BAL is pair-certified in principle:
`f_{AA}=f_{CC}=13`, `f_{AC}=f_{CA}=2487`, `delta_{AA}=delta_{CC}=26 != 0`,
`n_{AA}=n_{CC}=0`, so route A for pairs applies to `AA`/`CC`.

**Obstructed / not closed.** The explicit Bernstein read count for `AA` at the
stated precision is `Bpair(AA)=2,025,514,118,961` (about `2.03 x 10^12`), far
above the current `c_B h^4/L` budget (rare-pair relative precision).  The note
does not produce an XREP-RM branch, does not change BAL's map status, and does
not repair a balanced-pair dominant-run genome (Proposition BAL-OB: for J=1,
p=2 over `{a,b}`, pair-balance forces pure alternation, but larger-alphabet /
larger-period / J>=2 balanced-pair cases remain).  No BAL closure is claimed.

## 5. TWO meter note: settled and obstructed

[two-meter-506.md](two-meter-506.md) (present on `origin/optimal-noisy`) proves
the following for the J>=2 weighted-meter attempt.

**Settled (proved algebraically, finite verifier).**
- Lemma WM: winding-invariant decomposition
  `v_0 h + sum_b v_b f_b = D_v + sum_j A_{v,j} w_j`; mean/variance
  decomposition for `Z_v`; common-period spatial cancellation when `L'` is a
  common multiple of the relevant periods; reciprocal-margin formula for `h^`.
- Proposition WM-COST: conditional Bernstein read-cost shape
  `O(Vsig(v) * H^4 / L)` under the WM(5) hypotheses.
- Proposition TWO-WM: for the TWO witness (`A^4500 + R1 + (CGT)^400 + R2`,
  `|R1|=|R2|=150`, `Random(50657)`, `h=6000`, `J=2`, `p_1=1`, `p_2=3`) the
  winding-invariant equations are `v_0+v_A=0`, `3v_0+v_C+v_G+v_T=0` with
  integer solution space `{(a,-a,b,c,-3a-b-c)}`.  Concrete winding-invariant
  combinations are `D_{C-G}=-20`, `D_{C-T}=-6`, `D_A=8` (all nonzero),
  `L'=999`, `Nbad=2296` of 6000 starts.  The WM(5) sufficient condition passes
  for `v^(C-G)` and for `v^(A)` on this witness [numerical/arithmetic witness].

**Obstructed / not closed.**
- (i) The algorithm must choose `v` from data available before knowing windings
  (possible in principle because `D_v` is winding-invariant, not proved as an
  algorithmic certification step).
- (ii) It must certify `D_v != 0` and the spatial-variance / `Nbad` condition
  from `G_S` alone (not proved).
- (iii) It must handle every winding-invariant `D_v == 0` case and large-lcm
  cases (not proved).
- O-TWO-LCM [proved]: common-multiple cancellation can fail when `lcm(p_j)`
  exceeds admissible `L'` (witness pair `(101,103)`, `lcm=10403`).
- O-TWO-BAL [proved algebraic form]: if every winding-invariant weight has
  `D_v==0`, the WM statistic carries no length/winding information.

Therefore the TWO meter note narrows the TWO obstruction but does not move TWO
out of `R_meter`.

## 6. Exact residual statement

**Residual (XREP-RM, after BAL/TWO meter notes).** [proved decomposition;
witness memberships numerical/imported as cited] Within `D_RM(L)`, the truths
not listed by either XREP-RM branch are exactly

`D_RM(L) \ H_RM(L) = R_struct(L)  union  R_meter(L)`,

where

- `R_struct(L) := {S in D_RM(L) : not (R1 and R2 and R3M and R5 and R6+)}`.
  Named witnesses in this class: `SHADOW` fails (R3M) (and also R1) with a
  shadowed medium run; `SAMECTX` fails (R1) by identical outer context
  [imported: medium-and-dominant-runs-506.md §7, list-completeness-map-v2 §3.4].
- `R_meter(L) := {S in D_RM(L) : Common, J>=1, not (R4), not (L*)}`.
  This splits into
  - `R_BAL(L)`: `J==1`, no absent letter, and every letter is either balanced
    (`delta_b==0`) or below the route-D threshold (`L' V_b > delta_b^2`), with
    (R4) failing.  Witness: `BAL` (balanced, `delta_b==0` for all b,
    `Omega=57.1`).  The BAL pair-meter note gives Lemma PM and certifies BAL in
    principle by a pair absent from the run word (`AA`, `CC`) but not at the
    `c_B h^4/L` budget (Bpair(AA) ~ 2.03 x 10^12); no XREP-RM branch is added.
  - `R_TWO(L)`: `J>=2`, no absent letter (every letter used by some run word),
    with (R4) failing.  Witness: `TWO` (`Omega=47.9`).  The two-meter note
    gives algebraic WM identities and witness-specific nonzero D_v values but no
    certification/closure; O-TWO-LCM and O-TWO-BAL remain open obstruction
    forms.

Outside `D_RM(L)` but relevant to the same M2 frontier (not XREP-RM internal):
`h==L` cases, and periods above `L/2` (handled only by the unadded `+`
instances under (R7), Proposition HI/HI'); these are not claims of this note.

## 7. What this note does not claim

- No closure of BAL, TWO, SHADOW, SAMECTX, (R5), (R6+), `h==L`, or high-period
  instances.
- No new proposer, no new family-size count, no change to `c_RM`.
- No claim that the BAL pair meter closes BAL at the `c_B h^4/L` budget or
  yields an XREP-RM branch.
- No claim that Lemma WM closes any `J>=2` case beyond the stated witness
  arithmetic.
- No Lean proof.

## 8. Verifier

[verify_506_xreprm_remaining.py](verify_506_xreprm_remaining.py) (`python3 -I`).
It checks: [A] Boolean residual decomposition, [B] BAL witness arithmetic
(`delta_b==0`, no absent letter, Omega>23), [C] TWO witness arithmetic from the
two-meter note (`D_v` values, lcm/999, Nbad count, WM(5) condition on the
stated two weights), [D] O-TWO-LCM lcm witness `(101,103)`, [L] local link
targets exist.  `--mutate` makes one block fail and exits 1.

## 9. Ledger

- Question: after BAL/TWO meter notes, what exact residual case(s) remain inside
  XREP-RM?
- Result: `D_RM \ H_RM = R_struct union R_meter` (Lemma RES), with
  `R_meter = R_BAL union R_TWO` under Common and `J>=1, not (R4), not (L*)`.
  BAL pair-meter note (audited): Lemma PM certifies BAL in principle via
  run-word-absent pairs but the explicit Bernstein read count is far above
  budget; no XREP-RM branch/closure.  TWO weighted-meter note: WM algebra and
  witness-specific nonzero D_v, but no certification/Nbad/lcm/balanced-invariant
  closure.
- Epistemic class: proved Boolean decomposition and imported/audited witness
  facts; no M2 closure claim.
- Assumptions: scope lock of #506 M2; XREP-RM, BAL-meter and TWO-meter note
  statements as cited.
- Evidence: this note, `python3 -I docs/research/verify_506_xreprm_remaining.py`
  (`OK`), `--mutate` fails.
- Failed approaches: none (synthesis only).
- Recommended next packet: (a) a budget-feasible BAL pair/combined-pair
  statistic with explicit certifiability (or a proof that the rare-pair route
  cannot meet c_B h^4/L), or (b) a certifiable-D_v / Nbad-from-G_S criterion
  for the TWO weighted meter under explicit hypotheses; either is below M2
  closure and should not be combined with unrelated fronts.
