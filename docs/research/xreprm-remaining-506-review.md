# Audit: xreprm-remaining-506.md (XREP-RM residual after BAL/TWO meters, #506, s51)

Audit target (read-only): `origin/research/506-s51-xreprmremain-20261225` at
`05fba43d9a89b27bfa023a15ae1e9e558a6af83e` (note
`docs/research/xreprm-remaining-506.md`, verifier
`docs/research/verify_506_xreprm_remaining.py`). Compared against
`origin/optimal-noisy` at `57b990cbd` (merge base). Audited from scratch; the
target was not written by this agent.

## Scope

Independent audit only: residual-case statement correctness and consistency
with cited BAL/TWO notes; verifier rerun + `--mutate`; arithmetic/case logic;
no closure/milestone-2 claim. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre
truth of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start
oriented reads of common length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)`). No closure or milestone-2 claim is audited as
proved.

## Verifier rerun (this audit)

From the worktree root:

- `python3 -I docs/research/verify_506_xreprm_remaining.py` -> `OK: 333 checks passed (blocks A-D,L)`.
- `python3 -I docs/research/verify_506_xreprm_remaining.py --mutate` -> `MUTATE: 5/5 mutations caught` (exit 1).

## Item (1): residual-case statement, consistency with cited BAL/TWO notes

**Domain/clauses.** `D_RM(L) := {S in C_506(L) : h > L}` with run windows at
threshold `tau = p_R(L)`, and `Common := (R1) and (R2) and (R3M) and (R5) and
(R6+)` match [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)
§3.1 (merged, audited PASS with repairs R-MD-1..R-MD-5). The class identities
`H_RMs = {S in D_RM(L) : Common and ((J==0) or (R4))}` and
`H_RMm = {S in D_RM(L) : Common and ((J==0) or (L*))}` match Theorem RM's
definition.

**Lemma RES (decomposition).** Correct. For `J==0`, `Common` gives both
branches. For `J>=1`, `H_RMs = Common and (R4)`, `H_RMm = Common and (L*)`, so
negation of their union is `not Common or (not (R4) and not (L*))`. The note's
explicit `J>=1` in the second disjunct is redundant (as it states) but
harmless/readable. The verifier block [A] exhausts the 16 Boolean assignments
and also checks the J==0/Common consequence.

**L* split.** Correct and consistent with (L*) as defined in
medium-and-dominant-runs-506.md §3.1 / Lemma LM(4) / Proposition DOM-COV:
`(L*) = absent_letter OR (J==1 and exists b: delta_b!=0 and L' V_b <= delta_b^2)`.
Hence for `J==1`, `not (L*)` means no absent letter and every letter is
balanced (`delta_b==0`) or below the route-D threshold (`L' V_b > delta_b^2`,
equivalently `h < h*_b = L' sum_s d_s^2/(p^2 (sum_s d_s)^2)` when
`delta_b!=0`). For `J>=2`, `not (L*)` means no absent letter. The verifier
checks this split algebraically.

**BAL consistency.** The BAL witness data matches
[bal-meter-506.md](bal-meter-506.md) (audited PASS with repair R-BALM-1):
`(AC)^2475` plus 25 `A`s and 25 `C`s shuffled by `Random(50656)`, `L=1000`,
`h=5000`, `J=1`, `P_1=AC`, `G=4914`, `D'=86`,
`Omega = G*Psum/(p*D') = 4914/86 = 57.139... > 23`, `f_A=f_C=2500`,
`delta_A=delta_C=2*2500-1*5000=0` (and `delta_G=delta_T=0`), no absent letter.
The pair counts cited (`f_{AA}=f_{CC}=13`, `f_{AC}=f_{CA}=2487`,
`delta_{AA}=delta_{CC}=26`, `n_{AA}=n_{CC}=0`) are correct (independently
recomputed from the witness string; the verifier does not check pair counts but
does check the letter/Omega/structure arithmetic). The Bpair number
`2,025,514,118,961` (about `2.03 x 10^12`) matches the corrected bal-meter
Proposition BAL-PM(3) / R-BALM-1 (independently recomputed from the stated
Bernstein formula: `ceil((54 rho^2 h^4/(m f_AA^2) + 18 h^3/m + 2(R^2+1) h^2/f_AA) * ln(8192)) = 2,025,514,118,961`;
leading term about `2.01 x 10^12`). The note correctly attributes the
correction context via "audit PASS with repair R-BALM-1" and does not repeat
bal-meter's stale ledger number (`688,763,581,569`).

**TWO consistency.** The TWO witness data matches
[two-meter-506.md](two-meter-506.md) (and its review): `A^4500 + R1 + (CGT)^400 + R2`,
`|R1|=|R2|=150`, `Random(50657)`, `h=6000`, `J=2`, `p_1=1`, `p_2=3`,
`Omega = max(OmegaA, OmegaCGT) = 47.8605898... > 23`, letter counts
`(f_A,f_C,f_G,f_T)=(4561,471,491,477)`, winding-invariant solution space
`{(a,-a,b,c,-3a-b-c)}`, `D_{C-G}=f_C-f_G=-20`, `D_{C-T}=f_C-f_T=-6`,
`D_A=h-f_A-3f_T=8`, `L'=999` (common multiple of 1,3), `Nbad=2296` of 6000
starts (3704 inside the A-run or CGT-run), WM(5) passing for `v^(C-G)` and
`v^(A)` with the stated numeric margins. O-TWO-LCM (`lcm(101,103)=10403`) and
O-TWO-BAL are stated consistently with two-meter.

**Residual naming/split.** `R_struct` (Common fails) and
`R_meter` (`Common, J>=1, not (R4), not (L*)`) are disjoint by construction and
cover the complement exactly; the further split `R_meter = R_BAL union R_TWO`
by `J==1` vs `J>=2` (under `J>=1`) is exhaustive and disjoint. SHADOW/SAMECTX
are correctly placed in `R_struct` (ISO/R1 failures) per medium-and-dominant §7
/ map-v2 §3.4; BAL/TWO correctly placed in `R_meter`.

## Item (3): arithmetic / case logic checked

Independently recomputed (in addition to verifier):

- BAL: `h=5000`, counts `A=2500,C=2500,G=0,T=0`, `delta = 2*f_b - 1*h = 0` for
  all b; pair counts `AA=13,CC=13,AC=2487,CA=2487` (sum 5000, row/col sums
  2500); `delta_{AA}=2*13-0*5000=26`, `delta_{CC}=26`, `delta_{AC}=2*2487-1*5000=-26`,
  `delta_{CA}=-26`; `m=998`; `Bpair(AA)=2,025,514,118,961`.
- TWO: `h=6000`, counts `(4561,471,491,477)`; `D_{C-G}=-20`, `D_{C-T}=-6`,
  `D_A=8`; `lcm(1,3)=3 | 999`; `lcm(101,103)=10403`.
- Case logic: J==0/Common covered by H_RMs/H_RMm; J>=1 residual is exactly
  `not Common or (not R4 and not L*)`; L* negation split by J==1/J>=2 as above.

No arithmetic error found.

## Item (4): no closure / milestone-2 claim

The note states "No closure claim for milestone 2" (status) and §7 lists:
no closure of BAL/TWO/SHADOW/SAMECTX/(R5)/(R6+)/`h==L`/high-period instances;
no new proposer; no new family-size count; no change to `c_RM`; no claim that
the BAL pair meter closes BAL at the `c_B h^4/L` budget or yields an XREP-RM
branch; no claim that Lemma WM closes any `J>=2` case beyond the stated witness
arithmetic; no Lean proof. The ledger restates "no M2 closure claim". This is
appropriately scoped.

## Repairs applied in this audit

None. No factual, arithmetic, or scope error requiring a note/verifier change
was found.

## Non-blocking notes

- R-XRMR-note-1 (minor, evidence gap): the verifier checks BAL letter/Omega
  structure but not the BAL pair counts (`AA/CC/AC/CA`) and not the Bpair
  numeric formula; the note cites bal-meter for Bpair and the pair counts were
  independently recomputed here. A future verifier strengthening could add these
  finite checks.
- R-XRMR-note-2 (minor): `L'` is used in the R_BAL threshold (`L' V_b`) without
  a local definition; it is defined in the cited medium-and-dominant / BAL
  notes and the meaning is clear from context.
- R-XRMR-note-3 (context, not in this target): `bal-meter-506.md` ledger still
  contains the pre-R-BALM-1 stale Bpair number (`688,763,581,569`) while its
  Proposition BAL-PM(3) and verifier were corrected; the present note cites the
  corrected value.

Overall for merge into `optimal-noisy`: **PASS (no repairs needed; residual decomposition and BAL/TWO consistency/arithmetic checked; verifier rerun + --mutate passed; no closure claim).**
