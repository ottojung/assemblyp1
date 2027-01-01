# TWO high-period/multi-run boundary case: WM fail-closed by O-TWO-LCM with prime periods (#506 M2, epsilon=1/20)

**Status.** One small exact boundary-case note + finite verifier. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of common length `L`, the estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. This note gives only one concrete boundary case and its WM obstruction/certification status.

## 0. Question

HANDOVER priority 4 (M2, epsilon=1/20) asks for a concrete TWO weighted multi-run/high-period boundary case not yet on `optimal-noisy`, with an explicit certified subclass or fail-closed obstruction, building on the existing TWO/XREP-RM notes.

The case `two-multirun-highp8-506.md` uses prime periods `p1=257`, `p2=353` with `lcm > L`, providing a fresh instance of the O-TWO-LCM fail-closed obstruction distinct from the composite-period case in `two-multirun-highp4-506.md` (which uses `p1=251, p2=300, lcm=75300`).

## 1. Sources and notation

Imported notation/definitions: [two-meter-506.md](two-meter-506.md) (Lemma WM, O-TWO-LCM/O-TWO-BAL), [two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md) (WMC/O-WMC-LAYOUT), [two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md) (candidate), [xreprm-remaining-506.md](xreprm-remaining-506.md) (`R_meter`/`R_TWO`), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (XREP-RM/clauses), [periodic-run-counts-506.md](periodic-run-counts-506.md) (`p_R`, `p_high`, `H_RR+`/rr_analysis), [highp-witness-506.md](highp-witness-506.md), [bl-balanced-highp-meter-506.md](bl-balanced-highp-meter-506.md), [balanced-highp-period-506.md](balanced-highp-period-506.md), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Thresholds at `L=1000`: `p_R(L)=floor((L-1-floor(L/2))/2)=249`, `p_high(L)=floor((L-1)/2)=499`. High-period means period `p` with `p_R(L) < p <= p_high(L)`.

## 2. Concrete boundary witness

Deterministic construction (verifier `make_witness()`): `L=1000`, `h=5600`, `k_S(h,L)=38`.
- `P257` is the first primitive length-257 word from `Random(50642)` after the HIGH-P base draw.
- `P353` is the first primitive length-353 word from `Random(99991)`.
- `S = filler1[0:1400] + P257^inf[0:1100) + filler2[0:500] + P353^inf[0:1100) + filler3[0:1500]`, where `filler1,filler2,filler3` are `Random(12345/23456/34567)` words.

Checked properties [numerical, verifier [A]]:
- `S` is primitive, `|S|=5600`.
- `P257` uses letters `{A,C,G,T}` with counts `(A,C,G,T)=(57,62,79,62)`; `P353` uses `{A,C,G,T}` with counts `(81,93,102,77)`. No absent letter in either run word; union is full.
- Planted runs are exactly `[1400,2500)` for `P257` and `[3000,4100)` for `P353`, lengths 1100.
- `dmin(S,1000)=257` (witness shift 353, start 1396), so no identical cyclic `L`-windows.

## 3. Threshold boundary (high-period / multi-run)

Checked by `rr_analysis` at `k_S(5600,1000)=38` [numerical, verifier [B]]:

- Low threshold `tau=p_R(1000)=249`: `J=0`, `member=False`. Both periods 257 and 353 are above `p_R(L)`, so neither is a run class at the low threshold. This is a high-period boundary at low threshold (the run structure is invisible to the low-threshold XREP-R domain).
- High threshold `tau_+=p_high(1000)=499`: `J=2`, class periods `[257,353]`, `member=True`, `gap=True`, `dom=True`, `r1=r2=r5=r6=True`, `gcd_nc=1`, `c506=None` (not requested). Dominance numbers: `Omega = 618652/913143`, `Dp=3815`, `Ptot=555`, and `Omega + Ptot/(2*Dp) <= 23`.

Thus the witness is a **two-run high-period boundary case**: J jumps `0 -> 2` across the low/high threshold boundary, with both classes in the high-period range.

## 4. TWO/WM status (explicit certified subclass + fail-closed obstruction)

### 4a. Not in R_TWO / certified subclass at high threshold

`R_TWO(L)` (xreprm-remaining) requires `Common, J>=1, not (R4), not (L*)`. At the low threshold this witness has `J=0` (not R_TWO; it is outside the low-threshold run-class meter domain). At the high threshold it has `J=2` but `dom=True` (R4 holds) and `member=True` in the rr_analysis/XREP-R+ sense [numerical]. Therefore it is **not** an R_TWO residual witness; it is a certified subclass for the existing high-threshold XREP-R+ branch on this concrete case (no new branch, no closure claim).

The "TWO-like" shape is only structural: J>=2, no absent letter in run words (both run words cover all four letters), multi-run. The dominance clause is satisfied here.

### 4b. WM meter is fail-closed by O-TWO-LCM

Consider the TWO weighted-meter route (Lemma WM / O-TWO-LCM, [two-meter-506.md](two-meter-506.md)) on the two high-period classes `p1=257`, `p2=353`.

Winding-invariant equations `A_{v,j}=v_0*p_j + sum_b v_b n_{j,b}=0` (`j=1,2`) admit nonzero integer solutions with nonzero `D_v = v_0*h + sum_b v_b*f_b`. An explicit solution is
`v = (v_0,v_A,v_C,v_G,v_T) = (-2, 8, -2, 11, -11)`,
with `A_{v,1}=A_{v,2}=0` and `D_v = -1120 != 0` [exact arithmetic, verifier [C]]. The WM(1) winding identity is checked on random decompositions for this `v`.

However Lemma WM(4) requires `L'` to be a positive common multiple of all run periods. Here
`lcm(257,353)=90721 > 1000 = L`, and there is no common multiple of 257 and 353 in `{1,...,L}` [exact, verifier [C]] (while each period individually has an admissible multiple: `257*3=771 <= L`, `353*2=706 <= L`).

**Fail-closed obstruction (this case).** The common-period cancellation premise of Lemma WM(4) cannot be satisfied for this high-period multi-run witness at admissible `L' <= L`; therefore the WM meter route is fail-closed on this case by O-TWO-LCM. This is an obstruction to applying Lemma WM(4) directly, not a proof that no other statistic works and not an M2 closure claim.

### 4c. A small structural boundary note

For a period-`p` run, an identical cyclic `L`-window shift by `p` occurs inside the run iff the run length is at least `L+p`; hence `dmin>0` forces run length <= `L+p-1` for any run that could create such a collision. In this construction `p2=353` gives the tightest relevant high-period cap `L+p2-1=1352` for that run, and the planted length is 1100 with observed `dmin=257`. This is only a construction-shape observation, not a general C_506 theorem.

## 5. What this does not show

- No closure of TWO, no closure of the high-period class, no new XREP-RM branch, no change to `c_RM`/`R_struct`/`R_meter`.
- No claim that this witness is in `R_TWO` (it is not, at the checked high threshold).
- No C_506/singleton-fibre certification beyond the reported dmin and rr_analysis facts (c506 not requested in rr_analysis here).
- No proof that no other statistic handles this case; O-TWO-LCM blocks only the WM common-multiple route.
- No treatment of other noise rates, `h==L`, or non-admissible-L' methods.
- No Lean proof.

## 6. Verifier

[verify_506_two_multirun_highp8.py](verify_506_two_multirun_highp8.py) (standard library, `python3 -I`).
Checks: [A] deterministic construction/parameters/primitivity/dmin/no absent letter, [B] low-threshold J=0 / high-threshold J=2 rr_analysis clauses and dominance numbers, [C] WM winding-invariant identity for explicit integer weight `v` with `A_{v,1}=A_{v,2}=0` and `D_v != 0`; O-TWO-LCM fail-closed obstruction: `lcm(257,353)=90721 > L`, no common multiple <=L, each period individually has a multiple <=L, [D] local link targets.
`--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: one concrete TWO weighted multi-run/high-period boundary case not yet on optimal-noisy, with explicit certified subclass or fail-closed obstruction.
- Result: concrete deterministic witness (`L=1000,h=5600`, `p1=257`, `p2=353`, `dmin=257`) with J=0 at low threshold and J=2 at high threshold (`member=True`, dom/gap/r1-r2-r5-r6/gcd_nc pass). It is not in R_TWO at the checked high threshold (dom holds); it is a concrete high-threshold certified subclass case while the WM meter is fail-closed by O-TWO-LCM (`lcm(257,353)=90721>L`, no common multiple <=L), despite a nonzero winding-invariant `D_v`.
- Epistemic class: [proved] WM(1) identity algebra / lcm arithmetic; [numerical] witness construction, dmin, rr_analysis clause values, explicit v/D_v. No closure claim.
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported XREP-RM/TWO/WM/high-period sources cited above.
- Evidence: `python3 -I docs/research/verify_506_two_multirun_highp8.py` (OK); `--mutate` exits 1.
- Failed approaches: no closure attempted; the WM common-multiple route is fail-closed on this case (O-TWO-LCM).
- Recommended next packet: a high-period multi-run case where WM lcm is admissible but D_v/Nbad certification fails from G_S alone (or succeeds on a certified subclass), stated as a boundary case with verifier, to complement highp8 which has inadmissible lcm.

**Branch and commit.** `research/506-s51-two-multirun-highp8-20270101`, based on `origin/optimal-noisy`.
