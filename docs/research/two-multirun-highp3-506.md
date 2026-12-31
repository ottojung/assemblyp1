# TWO high-period/multi-run boundary case: lcm fail-closed obstruction (#506, M2)

**Status.** Exact small checked boundary case (witness + fail-closed
obstruction). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 question stated below is in scope.

## 0. Question

Building on [two-meter-506.md](two-meter-506.md) (Lemma WM / Proposition
TWO-WM / O-TWO-LCM / O-TWO-BAL),
[two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md) (WMC,
O-WMC-LAYOUT),
[two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md)
and [xreprm-remaining-506.md](xreprm-remaining-506.md) (`R_TWO`), record one
concrete J=3 high-period/multi-run TWO boundary case not yet on
`origin/optimal-noisy`, with an explicit fail-closed WM(4) obstruction.

## 1. Sources and notation

Notation is imported from [two-meter-506.md](two-meter-506.md) §0--§2:
`h, L, L', P_j, p_j, n_{j,b}, w_j, f_b, C, F_b^{all}, D_v, A_{v,j}, Vsig(v),
Z_v, S_{v,s}, Vsp, Nbad, q0=1/60, K=19/20, K-q0=14/15`.
The WM(4) common-period spatial-cancellation condition requires `A_{v,j}=0`
for all j and `L'` a positive common multiple of all `p_j`; the phase
fluctuation obstruction is O-TWO-LCM.

## 2. Concrete boundary case S3HP

Parameters (fixed/deterministic; verifier constructs the same string):
`L=60`, `h=330`.

Run words (primitive):
- `P1 = "AACAC"` (`p1=5`, letter counts `A:3,C:2,G:0,T:0`);
- `P2 = "AAGGAAG"` (`p2=7`, letter counts `A:4,C:0,G:3,T:0`);
- `P3 = "CCTTCCTTCCT"` (`p3=11`, letter counts `A:0,C:6,G:0,T:5`).

Residuals (fixed): `R1="TGTAGCACTCGAT"` (13), `R2="GATCGTAGCTG"` (11),
`R3="TAGCTAGCTAGC"` (12).

Genome:
`S3HP = P1^24 + R1 + P2^17 + R2 + P3^5 + R3`.

Checked properties (verifier [A]):
- primitive circular, `h=330 >= L=60 >= 2`;
- `J=3` run classes (multi-run), periods `(5,7,11)`, `lcm(5,7,11)=385`;
- run-word alphabet union is `{A,C,G,T}` (every letter used by some run word);
  all letters occur in `S3HP`;
- run mass `294`, residual mass `36` (`36 < h/4`), a dominance-proxy
  consistent with R4-failure pressure (R4 / full `D_RM` Common-clause audit
  not certified here).

Letter counts: `f=(f_A,f_C,f_G,f_T)=(148,86,61,35)`.

This case is TWO-typed at the meter boundary (`J>=2`, no absent alphabet
letter in the run-word union) but is not claimed to be a certified
`R_TWO`/`C_506(L)` member: Common (R1,R2,R3M,R5,R6+) and singleton-fibre
status are not audited in this packet.

## 3. Winding-invariant weight and D_v

Consider the `v0=0` winding-invariant equations `A_{v,j}=sum_b v_b n_{j,b}=0`:
- `j=1 (p1=5)`: `3 v_A + 2 v_C = 0`;
- `j=2 (p2=7)`: `4 v_A + 3 v_G = 0`;
- `j=3 (p3=11)`: `6 v_C + 5 v_T = 0`.

An explicit nonzero integer solution is
`v* := (v0,v_A,v_C,v_G,v_T) = (0, 30, -45, -40, 54)`.

Checks (verifier [B]): `A_{v*,1}=A_{v*,2}=A_{v*,3}=0`;
`D_{v*} = 30*f_A - 45*f_C - 40*f_G + 54*f_T = 4440 - 3870 - 2440 + 1890 = 20 != 0`.
The WM mean identity holds exactly for this case:
`E Z_{v*} = q0*sum_b v_b + (K-q0)*D_{v*}/h`.
The weight is non-constant on every run word (`g_{v*,j}` takes at least two
values on each class).

This rules out the balanced-invariant obstruction O-TWO-BAL for this
`(S3HP,v*)` pair (it does not rule out O-TWO-BAL for other cases).

## 4. Fail-closed high-lcm obstruction

**Obstruction S3HP-LCM (fail-closed for WM(4) on this case).** [proved by
finite exhaustive check; verifier [C], [D]]

For `S3HP`, `lcm(p1,p2,p3)=385 > L=60`. Therefore no admissible read-window
length `L'` with `1 <= L' <= L` is a common multiple of `p1,p2,p3`.

Moreover, for the explicit winding-invariant weight `v*` above, for every
`L' in {1,...,60}` at least one run class `j` has `L' mod p_j != 0` and
nonzero phase fluctuation
`Fluc_{j,v*}(L') := max_{0 <= r < p_j} |(1/L') sum_{i=0}^{L'-1} g_{v*,j}(r+i mod p_j) - sum_b v_b n_{j,b}/p_j| > 0`,
where `g_{v*,j}(t)=sum_b v_b 1_{P_j[t]=b}`.

Boundary witnesses (all checked): `L'=55` divides `5,11` but not `7`
(`Fluc_{2,v*}(55)=0.727...`, while `Fluc_{1,v*}(55)=Fluc_{3,v*}(55)=0`);
`L'=35` divides `5,7` but not `11` (`Fluc_{3,v*}(35)=3.086...`);
`L'=56` divides `7` but not `5,11` (`Fluc_{1,v*}(56)=0.804...`,
`Fluc_{3,v*}(56)=0.964...`).

Consequently Lemma WM(4)'s common-period spatial-cancellation hypothesis
fails for every admissible `L'<=L` on this concrete multi-run high-lcm case.
This is a fail-closed obstruction to applying WM(4) as stated (it is not a
proof that no other statistic works, and not an M2 closure claim).

## 5. What is not claimed

- No closure of TWO or `R_TWO`, no new XREP-RM branch, no change to `c_RM`.
- No certification that `S3HP` lies in `C_506(60)` / `R_TWO(L)` (Common and
  singleton-fibre not audited).
- No proof that no other common-multiple-free statistic can handle this case.
- No claim that every winding-invariant weight fails (only the explicit `v*`
  and the lcm/common-period condition are checked).
- No treatment of `h==L`, `J!=3`, other noise rates, or a general lower bound.
- No Lean proof.

## 6. Verifier

[verify_506_two_multirun_highp3.py](verify_506_two_multirun_highp3.py)
(stdlib only). Run:

```bash
python3 -I docs/research/verify_506_two_multirun_highp3.py
python3 -I docs/research/verify_506_two_multirun_highp3.py --mutate
```

- `[A]` structure: primitive S3HP, parameters, J=3, periods/lcm, alphabet use,
  dominance proxy.
- `[B]` winding-invariant equations `A_{v*,j}=0`, `D_{v*}=20 != 0`, mean
  identity, non-constant `g_{v*,j}`.
- `[C]` for every `L'<=L` some non-dividing class has nonzero phase
  fluctuation for `v*`; boundary witnesses `L'=55,35,56`.
- `[D]` no common multiple `<=L`; each period individually has multiples `<=L`.
- `[L]` local link targets exist.

## 7. Ledger

- Question: give one concrete TWO high-period/multi-run boundary case not yet
  on `origin/optimal-noisy`, with explicit certified subclass or fail-closed
  obstruction.
- Result: `S3HP` (`J=3`, `p=(5,7,11)`, `lcm=385`, `L=60`, `h=330`) gives an
  explicit winding-invariant weight `v*=(0,30,-45,-40,54)` with
  `A_{v*,j}=0`, `D_{v*}=20 != 0`, but no `L'<=L` is a common multiple of all
  periods and every `L'<=L` has a non-dividing class with nonzero phase
  fluctuation for `v*` (fail-closed for WM(4) on this case). Boundary
  witnesses: `L'=35,55,56`.
- Epistemic class: proved algebraic identities + finite exhaustive witness
  checks.
- Assumptions: scope lock of #506 M2; imported WM/O-TWO-LCM notation.
- Evidence: this note; verifier `--mutate` fails.
- Failed approaches: none (small boundary-case check step).
- Recommended next packet: a common-multiple-free statistic or an alternative
  certification path for high-lcm multi-run TWO cases (or an explicit
  impossibility/obstruction lemma for that route), below M2 closure.
