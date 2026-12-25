# Audit: bal-meter-506.md (BAL pair-meter lemma/obstruction, #506, s51)

Audit target (read-only): `origin/research/506-s51-balmeter-20261225` at
`84b194a48c369a9993ea72023e38da44e21458f3` (note
`docs/research/bal-meter-506.md`, verifier
`docs/research/verify_506_bal_meter.py`).  Compared against
`origin/optimal-noisy` at `5b9f9580b`.  Audited from scratch; the target
was not written by this agent.

## Scope

Independent audit only: lemma/obstruction statement correctness and
scoping to BAL/XREP-RM; verifier rerun + `--mutate`; arithmetic/witness
claims; no closure/milestone-2 claim.  Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre truth of unknown length `h >= L >= 2`, branching allowed, `n` iid
uniform-start oriented reads of common length `L`, estimator gets neither
`h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`).  No closure or
milestone-2 claim is audited as proved.

## Verifier rerun (this audit)

From `docs/research/` on the target branch:

- `python3 -I verify_506_bal_meter.py` -> `OK: 1214 checks passed (5 blocks: A B C D E)`, `Bpair(AA,BAL)=688763581569` (before repair; see R-BALM-1).
- `python3 -I verify_506_bal_meter.py --mutate` -> `MUTATION: 5/5 blocks caught` (exit 1).

After the R-BALM-1 repair (applied on this audit branch):

- `python3 -I verify_506_bal_meter.py` -> `OK: 1214 checks passed (5 blocks: A B C D E)`, `Bpair(AA,BAL)=2025514118961`.
- `python3 -I verify_506_bal_meter.py --mutate` -> `MUTATION: 5/5 blocks caught` (exit 1).

## Item (1): lemma/obstruction statement, scoping

**Scoped and non-closure.** The note is explicitly scoped to the BAL
obstruction in `XREP-RM` (medium-and-dominant-runs-506.md §2.4 / §7,
map-v2 §3.4) and repeats "No closure claim" / "no milestone 2 claimed".
It states it does not repair `TWO`, `SHADOW`, `SAMECTX`, or a balanced-pair
dominant-run genome, and does not produce an `XREP-RM` branch.

**Lemma PM.** The pair meter is the natural `r=2` extension of Lemma LM.
Checked:

- (1) Mean: `E[M(qi,Y[c+i])|S,s] = 1[S[s+c+i]=qi]` (inverse-channel
  unbiasedness, Lemma S(a) as used in medium-and-dominant Lemma LM) and
  column independence give `E[G_q(Y,c)|S,s]=1[S[s+c,s+c+2)=q]`, hence
  `E Z_q=f_q/h`. Correct.
- (2) Variance: `E[G_q^2|S,s] <= rho^2` since each factor has squared
  inverse-channel moment `rho` on match and `59/3136` on mismatch, and the
  two columns are independent given `S,s`. For `|c-d|>=2` the four columns
  are disjoint so covariance is 0; for `|c-d|==1` Cauchy-Schwarz gives
  `|Cov| <= rho^2`. Thus `Var(sum G_q|S,s) <= m*rho^2 + 2(m-1)rho^2 =
  (3m-2)rho^2 <= 3m*rho^2`, and the law of total variance gives
  `Var(Z_q|S) <= 3*rho^2/m + V_q`. Correct. The verifier block [B]
  independently computes the exact conditional variance (including the
  adjacent-column covariance term) and confirms the `3*rho^2/m` bound.
- (3) Graph identity: every cyclic pair occurrence is the first pair of
  exactly one arrow, cycle arrows of class `j`, phase `phi` have
  multiplicity `alpha_{j,phi}=w_j+Delta_{j,phi}` (Lemma FL), and
  `n_{j,q}` phases contribute, giving `f_q = F_q + sum_j n_{j,q} w_j`.
  For `J=1`, GI′ gives `h=C+p w`, hence `delta_q = p f_q - n_q h = p F_q - n_q C`.
  Correct (matches the audited GI/FL conventions used by
  medium-and-dominant-runs-506.md / periodic-run-counts-506.md).
- (4) Spatial identity: each of the `f_q` occurrences lies in exactly `m`
  windows, so `sum_s cnt_q(s,m)=m f_q` and `delta_q = p*sum_s d_{q,s}`.
  A window fully inside a `P`-periodic match sees `m/p` full periods
  (`p|m`) and so has `d_{q,s}=0`. Correct.
- (5) Route A: absent from every run word => cycle contribution zero,
  `f_q` is the non-cycle-arrow integer; `cnt_q(s,m)<=f_q` gives
  `V_q <= f_q^2/(h m)`; rounding is exactly Lemma LM(3). Correct.
- (6) Route D: same algebra as Lemma LM(4) with pair variables; the
  `p<=h/4` and `p<h/2` margins (`4p/11`, `2p/5`) match LM(4). Correct.

**Proposition BAL-OB.** (1) is definitional. (2) is correct: on alphabet
`{a,b}`, `f_{aa}=f_{bb}=0` means no equal adjacent letters on a circular
word, which forces alternation; (3) correctly notes BAL is not
pair-balanced. The obstruction is properly scoped to the stated
`J=1, p=2, {a,b}` case and the note explicitly does not claim the
larger-alphabet / larger-period / `J>=2` cases.

## Item (3): arithmetic / witness claims

Independently recomputed:

- `BAL` (seed 50656, `(AC)^2475` + 25 `A` + 25 `C` shuffled): `h=5000`,
  `f_A=f_C=2500`, `delta_A=delta_C=2*2500-1*5000=0`.
- Pair counts: `AA=13, CC=13, AC=2487, CA=2487` (sum 5000; row/column
  sums equal `f_A=f_C=2500`). `n_{AA}=n_{CC}=0`, `n_{AC}=n_{CA}=1`.
- `delta_{AA}=2*13=26`, `delta_{CC}=26`, `delta_{AC}=2*2487-5000=-26`,
  `delta_{CA}=-26`.
- `m = 2*floor((1000-1)/2)=998`.
- Precision `f_{AA}/(3h^2)=13/75,000,000`. Correct.
- Bernstein bound (after R-BALM-1): with
  `e=f_{AA}/(3h^2)`, `Var <= 3*rho^2/m + f_{AA}^2/(h m)`,
  `b=R^2+1`, `ln(8192)=ln(2^13)`,
  `n >= (2*Var + (2/3)*b*e)/e^2 * ln(8192) = (54*rho^2*h^4/(m*f_{AA}^2) + 18*h^3/m + 2*(R^2+1)*h^2/f_{AA}) * ln(8192)`,
  giving `Bpair(AA)=2,025,514,118,961` (~`2.03 x 10^12`), leading term
  ~`2.01 x 10^12`. This is far above the `c_B*h^4/L` budget (as the note
  states).

The map-v2 reference is consistent: `docs/research/list-completeness-map-v2-506.md`
§3.4 lists `BAL` as open with `(L*)`/`(R4)` failure (imported Lemma LM(4));
this note does not change that status.

## Item (4): no closure / milestone-2 claim

No closure or milestone-2 claim is made. The note states the meter
"certifies `BAL` in principle" at an explicit finite read count but is
"far above the current `c_B h^4/L` budget unless a sharper pair statistic
or a different parameterization is found", and does not add a proposer,
does not change map status, and does not claim M2.

## Repairs applied in this audit

- **R-BALM-1 (arithmetic, moderate).** Proposition BAL-PM(3) and verifier
  block [A] used coefficient `18*rho^2*h^4/(m*f_{AA}^2)` for the
  `3*rho^2/m` variance term, missing a factor 3 (should be
  `2 * (3*rho^2/m) / e^2 = 54*rho^2*h^4/(m*f_{AA}^2)`). Fixed to `54`,
  and the stated numbers updated: leading term `2.01 x 10^12` (was
  `6.68 x 10^11`), total `2,025,514,118,961` (was `688,763,581,569`,
  ~`2.03 x 10^12` was `6.89 x 10^11`). The qualitative conclusion is
  unchanged and becomes stronger. Verifier and note are now consistent
  with Lemma PM(2).

## Non-blocking notes

- R-BALM-note (minor): PM defines `m` via a chosen period `p`, which is
  needed for route D/(4); route A does not need `p|m` (any `m<=L-1`
  works). The note's BAL application uses `p=2` consistently; a one-line
  clarification would help but is not required.
- The range bound `|G_q - E[G_q]| <= R^2+1` is loose but safe; tightening
  it would not change the qualitative budget obstruction.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-BALM-1 applied: Bernstein coefficient/number corrected to match Lemma PM(2); no closure claim).**
