# TWO high-period/multi-run boundary case: balanced-invariant plus high-lcm combined obstruction (#506, M2, epsilon=1/20)

**Status.** One small exact boundary-case note + finite verifier. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular
singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`,
branching permitted, `n` iid uniform-start oriented reads of common length `L`,
the estimator receives neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
This note gives only one concrete boundary case and its WM status.

## 0. Question

HANDOVER priority 4 (M2, epsilon=1/20) asks for a concrete TWO weighted
multi-run / high-period boundary case not yet on `origin/optimal-noisy`, with an
explicit certified subclass or fail-closed obstruction, building on the existing
TWO/XREP-RM notes. The complementary gap not yet isolated on
`origin/optimal-noisy` is the *combined* obstruction: a case where the WM meter
is fail-closed on two independent grounds at once -- the balanced-invariant
obstruction (O-TWO-BAL, `D_v = 0` for every winding-invariant weight) *and* the
high-lcm obstruction (O-TWO-LCM, `lcm(p_j) > L`). Prior notes isolate each
separately (highp2: balanced with admissible lcm; highp3/highp4: nonzero `D_v`
with inadmissible lcm); this note records their conjunction.

## 1. Sources and notation

Imported notation/definitions:
[two-meter-506.md](two-meter-506.md) (Lemma WM, O-TWO-LCM/O-TWO-BAL),
[two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md) (WMC/O-WMC-LAYOUT),
[two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md),
[xreprm-remaining-506.md](xreprm-remaining-506.md) (`R_meter`/`R_TWO`),
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (XREP-RM/clauses),
[periodic-run-counts-506.md](periodic-run-counts-506.md) (`p_R`, `p_high`, `H_RR+`/rr_analysis),
[highp-witness-506.md](highp-witness-506.md),
[bl-balanced-highp-meter-506.md](bl-balanced-highp-meter-506.md),
[balanced-highp-period-506.md](balanced-highp-period-506.md),
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Thresholds at `L=60`: `p_R(L)=floor((L-1-floor(L/2))/2)=14`,
`p_high(L)=floor((L-1)/2)=29`. High-period means period `p` with
`p_R(L) < p <= p_high(L)`.

## 2. Concrete boundary witness

Deterministic construction (verifier `make_witness()`): `L=60`, `h=137`.
- `P1 = "CTTCTGTAAATGACGCG"` (primitive, `p1=17`,
  counts `(A,C,G,T)=(4,4,4,5)`).
- `P2 = "ACACGATCATGTTCCAGTGATTC"` (primitive, `p2=23`,
  counts `(A,C,G,T)=(6,6,4,7)`).
- `S = P1^4 + P2^3` (run1 length 68, run2 length 69), primitive circular,
  `|S|=137`.

Checked properties [numerical, verifier [A]]:
- `S` is primitive, `|S|=137 >= L=60 >= 2`.
- `P1`, `P2` use all four letters; union of run-word alphabets is full.
- Planted runs are `[0,68)` for `P1` and `[68,137)` for `P2`.
- Maximal run blocks are `[0,68)` and `[68,137)` (no adjacent filler extends
  either run).
- `dmin(S,60)=6 > 0` (witness shift 17), so no identical cyclic `L`-windows.
- `k_S(137,60)=19`.

Threshold boundary [verifier [A]]:
- Low threshold `tau=p_R(60)=14`: `J=0`, `member=False`. Both periods 17 and 23
  are above `p_R(L)`, so neither is a run class at the low threshold.
- High threshold `tau_+=p_high(60)=29`: `J=2`, class periods `[17,23]`,
  `member=True`, `gap=True`, `dom=True`, `r1=r2=r5=r6=True`,
  `gcd_nc=1`.

Thus the witness is a two-run high-period boundary case: `J` jumps `0 -> 2`
across the low/high threshold boundary, with both classes in the high-period
range, dominance holding, and no absent letter in either run word.

## 3. Balanced-invariant obstruction (O-TWO-BAL)

The winding-invariant equations `A_{v,j}=v_0 p_j + sum_b v_b n_{j,b}=0`
(`j=1,2`) with `v_0=0` become
- `j=1 (p1=17)`: `4 v_A + 4 v_C + 4 v_G + 5 v_T = 0`;
- `j=2 (p2=23)`: `6 v_A + 6 v_C + 4 v_G + 7 v_T = 0`.

Two independent integer solutions are
`v^(1) = (-6, 2, -1, 4)` and `v^(2) = (-5, 1, -1, 4)`
(in `(v_A,v_C,v_G,v_T)` order, `v_0=0`), with `A_{v^(k),1}=A_{v^(k),2}=0`
[verifier [B]].

Because `S = P1^4 + P2^3` has no residual contribution
(`C=0`, `F_b^{all}=0`), the genome totals satisfy
`f_b = 4 n_{1,b} + 3 n_{2,b}` and `h = 4*17 + 3*23 = 137`, so
`(h, f_A, f_C, f_G, f_T)` lies in the row space of the class-coefficient
matrix `M`. Hence for every winding-invariant weight `v`,
`D_v = v_0 h + sum_b v_b f_b = 0` [row-space condition; verifier [B] checks
the two basis vectors and 50 random invariant combinations].

**WM(1) identity.** For `v^(1)` (and likewise `v^(2)`), the winding identity
`v_0 h + sum_b v_b f_b = D_v + sum_j A_{v,j} w_j` is checked on 200 random
decompositions [verifier [B]].

**Degeneracy.** For any invariant `v` on this case, `D_v=0` and `v_0=0`, so
`E Z_v = q0*sum_b v_b + (K-q0)*(D_v - v_0 h)/h = q0*sum_b v_b`
(`q0=1/60`, `K-q0=14/15`), independent of `h` and of the windings. The
reciprocal estimator
`h^(v) = D_v / (((Z_v^-...)/(K-q0)) + v_0)` has numerator `D_v=0`, so the WM
meter is fail-closed on this case by O-TWO-BAL [verifier [B]].

## 4. High-lcm obstruction (O-TWO-LCM)

Consider the TWO weighted-meter route (Lemma WM / O-TWO-LCM) on the two
high-period classes `p1=17`, `p2=23`.

Lemma WM(4) requires `L'` to be a positive common multiple of all run periods.
Here
`lcm(17,23) = 391 > 60 = L`, and there is no common multiple of 17 and 23 in
`{1,...,L}` [verifier [C]]. Each period individually has multiples <= L
(`17*3=51`, `23*2=46`), but no `L'<=L` is divisible by both. Therefore the
common-period spatial-cancellation premise of Lemma WM(4) cannot be satisfied on
this case; the WM meter is fail-closed on this case by O-TWO-LCM [verifier [C]].

## 5. Combined obstruction (what is new here)

On this single witness, WM is fail-closed on *two independent grounds*:
1. O-TWO-BAL: every winding-invariant weight has `D_v=0`, so the statistic
   carries no length/winding information (Section 3).
2. O-TWO-LCM: no admissible read-window length `L'<=L` is a common multiple of
   the run periods, so the spatial-cancellation hypothesis of Lemma WM(4) fails
   (Section 4).

Neither obstruction alone is new (highp2 records O-TWO-BAL with an admissible
lcm; highp3/highp4 record O-TWO-LCM with nonzero `D_v`); their conjunction on
one primitive high-period two-run member with `J=0 -> 2` threshold behaviour and
`dom=True` is the new boundary case recorded here. It is a fail-closed
obstruction to applying the WM meter as stated on this case. It is not a proof
that no other statistic works, not a general lower bound, and not an M2
closure claim.

The witness is also *not* an `R_TWO` residual case: at the high threshold it has
`J=2` but `dom=True` and `member=True`, so it is listed by the existing
high-threshold XREP-R+ branch on this concrete case (no new branch, no change to
`c_RM`, no family-size change).

## 6. What is not claimed

- No closure of TWO or `R_TWO`, no new XREP-RM branch, no change to
  `c_RM`/`R_struct`/`R_meter`.
- No certification that `S` lies in `C_506(60)` beyond the rr_analysis fields
  checked (Common R1--R6+ and singleton-fibre status are not fully audited here).
- No proof that no other common-multiple-free or balanced-invariant-free
  statistic can handle this case.
- No claim that every winding-invariant weight fails (the obstruction is at the
  `D_v=0` / lcm level, which is checked on the displayed basis and random
  combos).
- No treatment of `h==L`, `J!=2`, other noise rates, or a general lower bound.
- No Lean proof.

## 7. Verifier

[verify_506_two_multirun_highp6.py](verify_506_two_multirun_highp6.py)
(stdlib only). Run:

```bash
python3 -I docs/research/verify_506_two_multirun_highp6.py
python3 -I docs/research/verify_506_two_multirun_highp6.py --mutate
```

- `[A]` structure: primitive S, parameters, high-period range, dmin>0, no
  absent letter, planted runs, maximal blocks, rr_analysis low (J=0)/high
  (J=2) boundary.
- `[B]` balanced-invariant: `A_{v,j}=0`, `D_v=0` for two independent weights
  and 50 random combos; WM(1) identity on 200 random decompositions; WM mean
  degenerates; reciprocal numerator zero.
- `[C]` high-lcm: `lcm(17,23)=391>60`, no common multiple <=60, each period
  has a multiple <=60.
- `[D]` local link targets exist.

## 8. Ledger

- Question: HANDOVER priority 4 (M2, epsilon=1/20) -- one concrete TWO
  high-period/multi-run boundary case not yet on `origin/optimal-noisy`, with
  explicit certified subclass or fail-closed obstruction.
- Result: `S = P1^4 + P2^3` (`J=2`, `p=(17,23)`, `lcm=391`, `L=60`,
  `h=137`, `dmin=6`) is a primitive high-period two-run member with
  `J=0 -> 2` threshold behaviour and `dom=True`. It is fail-closed for the WM
  meter on two independent grounds: O-TWO-BAL (all invariant `D_v=0`, checked on
  basis `v^(1)=(-6,2,-1,4)`, `v^(2)=(-5,1,-1,4)` and 50 random combos) and
  O-TWO-LCM (`lcm=391>60`, no common multiple <=60). It is not an `R_TWO`
  residual (dom holds, member True).
- Epistemic class: proved algebraic identities (row-space condition, WM(1))
  + finite witness checks (construction, rr_analysis, null basis, random combos,
  lcm). No closure claim.
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
  imported XREP-RM/TWO/WM/high-period sources cited above.
- Evidence: `python3 -I docs/research/verify_506_two_multirun_highp6.py`
  (`OK`), `--mutate` exits 1.
- Failed approaches: none (small boundary-case check step).
- Recommended next packet: a common-multiple-free statistic or an
  alternative certification path for high-lcm multi-run TWO cases, and a
  `G_S`-computable criterion for the balanced-invariant condition; keep below
  M2 closure.

**Branch and commit.** `research/506-s51-two-multirun-highp6-20261231`, based on
`origin/optimal-noisy`.
