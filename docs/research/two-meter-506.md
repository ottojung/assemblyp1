# A weighted multi-run meter for TWO in XREP-RM (#506, M2)

**Status.** Exact small algebraic note (lemma plus obstruction). No closure
claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 question stated below is in scope.

## 0. Question

`medium-and-dominant-runs-506.md` (Theorem RM, obstruction "Two or more classes,
one dominant, every letter used") leaves the TWO obstruction: two or more run
classes, dominance (R4) failing, every alphabet letter used by some run word, so
branch `m` has no absent-letter route and no single-class off-share route. The
ledger asks for weights `v` with `v_0 p_j + sum_b v_b n_{j,b} = 0` for all j,
a spatial-variance bound with `L'` a multiple of the dominant period, and the
class.

Can a weighted placement-average meter read a winding-invariant length
combination for `J >= 2` run classes, and where is the obstruction?

## 1. Notation

Reuse the notation of [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)
§0 and §2, and [periodic-run-counts-506.md](periodic-run-counts-506.md) §0, §2.
`S` is primitive circular of length `h > L`, with run classes `P_1,...,P_J` at
threshold `tau = p_R(L)`, periods `p_j = |P_j|`, and `n_{j,b}` copies of letter
`b` in `P_j` (`sum_b n_{j,b} = p_j`).  For class j,
`F_{j,b} = sum_{non-cycle e} c(e)[e[0]=b] + sum_{phi:P_{j,phi}=b} Delta_{j,phi}`,
`C_j = H_{nc} + sum_phi Delta_{j,phi}` in the one-class notation; in the
multi-class identity `f_b = F_b^{all} + sum_{j=1}^{J} n_{j,b} w_j` and
`h = C + sum_{j=1}^{J} p_j w_j`, where
`C := H_{nc} + sum_{j=1}^{J} sum_phi Delta_{j,phi}` and
`F_b^{all} := sum_{non-cycle e} c(e)[e[0]=b] + sum_{j=1}^{J} sum_{phi:P_{j,phi}=b} Delta_{j,phi}`
are integers determined by `G_S` without windings (Lemma GI′ gives the same
decomposition summed over all classes).  `M(b,Y) := 1_{Y==b}` is the observed-letter indicator (raw read indicator, one-hot on the observed base; not Lemma S's inverse-channel estimator).  `K := P(Y==b \\mid X==b) = 19/20`, `q0 := P(Y==b \\mid X!=b) = 1/60`, `K-q0 = 14/15` (epsilon=1/20 symmetric substitution).

A **weight** is an integer vector `v = (v_0, v_A, v_C, v_G, v_T) in Z^5`.
Define
`D_v := v_0 C + sum_b v_b F_b^{all}`,
`A_{v,j} := v_0 p_j + sum_b v_b n_{j,b}` (the winding coefficient),
`Vsig(v) := (sum_b |v_b|)^2` (a crude squared-L1 weight size).

## 2. Weighted meter

For a read `Y` of length `L'` and weight `v`, define
`Z_v(Y) := (1/L') sum_{c=0}^{L'-1} sum_{b in {A,C,G,T}} v_b M(b, Y[c])`.

The deterministic window sum is
`S_{v,s} := (1/L') sum_{c=0}^{L'-1} sum_b v_b 1_{S[s+c]=b}`.
Let `mu_v := E Z_v = q0*sum_b v_b + (K-q0)*sum_b v_b f_b/h`.

**Lemma WM (weighted multi-run meter).** [proved algebraically below; finite
checks in verifier [A]–[C]]
Assume `h > L >= 2`, `1 <= L' <= L`, and `S` has run classes as above.

1. *(Winding invariance.)*
   `v_0 h + sum_b v_b f_b = D_v + sum_{j=1}^{J} A_{v,j} w_j`.
   In particular this equals `D_v` for every winding vector iff `A_{v,j}=0` for
   every `j=1,...,J`.

2. *(Mean.)* `E Z_v = q0*sum_b v_b + (K-q0)*sum_b v_b f_b/h`.  If `A_{v,j}=0`
   for all j, then `E Z_v = q0*sum_b v_b + (K-q0)*(D_v - v_0 h)/h`.

3. *(Variance.)* `Var Z_v <= Vsig(v) / L' + (K-q0)^2 * Vsp(v,S,L')`,
   where
   `Vsp(v,S,L') := (1/h) sum_{s=0}^{h-1} (S_{v,s} - sum_b v_b f_b/h)^2`.
   (The per-column variance is also bounded by `(rho-1) Vsig(v)` up to cross
   terms; the coarser `Vsig(v)` bound is enough for the cost shape.)

4. *(Common-period spatial cancellation.)* Suppose `A_{v,j}=0` for all j and
   `L'` is a positive multiple of `p_j` for every class j.  If a window
   `S[s, s+L')` lies entirely inside a maximal match of class j of length at
   least `L'`, then
   `S_{v,s} = sum_b v_b n_{j,b}/p_j = -v_0`.
   Consequently `S_{v,s} - sum_b v_b f_b/h = -D_v/h` on such windows, and in
   general
   `Vsp(v,S,L') <= Vsig(v) * Nbad(S,L') / h`,
   where `Nbad(S,L')` is the number of start positions whose length-`L'` window
   is not contained in any single long maximal match of any run class.

5. *(Margin.)* Assume `A_{v,j}=0` for all j, `D_v != 0`, `L'` is a common
   multiple of all `p_j`, and
   `L' * Vsp(v,S,L') <= D_v^2 * Vsig(v)`.
   If `|Z_v^ - E Z_v| <= |K-q0|*|D_v|/(3 h^2)`, then
   `h^ := D_v / ((Z_v^ - q0*sum_b v_b)/(K-q0) + v_0)`
   satisfies `|h^ - h| <= 2|v_0|p_max/(5h) < 1/2` whenever `|v_0|p_max < h/4`;
   in the common case `|v_0|=1` and `p_max <= p_R(L) < h/4` this gives
   `|h^ - h| <= 4p_max/11 < p/2 <= p_max/2`.

*Proof.* (1) Substitute `f_b = F_b^{all} + sum_j n_{j,b} w_j` and
`h = C + sum_j p_j w_j`:
`v_0 h + sum_b v_b f_b = v_0 C + sum_b v_b F_b^{all}
 + sum_j w_j (v_0 p_j + sum_b v_b n_{j,b}) = D_v + sum_j A_{v,j} w_j`.

(2) Column by column, for the raw indicator `M(b,Y[c]) = 1_{Y[c]==b}` under
epsilon=1/20 symmetric substitution,
`E[M(b,Y[c]) | S[s+c]=x] = q0 + (K-q0)1_{x==b}`
(`q0=1/60`, `K-q0=14/15`, `K=19/20`).  Averaging over the
uniform start gives `E Z_v = q0*sum_b v_b + (K-q0)sum_b v_b f_b/h`.  Under
`A_{v,j}=0`, (1) gives `sum_b v_b f_b/h = (D_v - v_0 h)/h`.

(3) Conditioned on start s, the read columns are independent.  Since
`sum_b v_b M(b,Y[c]) = v_{Y[c]}` and `M` is the one-hot observed-letter
indicator,
`Var(sum_b v_b M(b,Y[c]) | X=x) <= E[(sum_b v_b M(b,Y[c]))^2] <= max_b v_b^2 <= Vsig(v)`.
Therefore `Var(Z_v | s) <= Vsig(v)/L'`.  Also
`E[Z_v | s] = q0*sum_b v_b + (K-q0) S_{v,s}`, so
`Var(E[Z_v|s]) = (K-q0)^2 Vsp(v,S,L')`.

(4) If the window is inside a long match of class j and `L' = m p_j`, periodicity
gives exactly `m n_{j,b}` letters `b` in the window, hence
`S_{v,s} = sum_b v_b n_{j,b}/p_j = -v_0` by `A_{v,j}=0`.  Therefore
`S_{v,s} - sum_b v_b f_b/h = -v_0 - (D_v - v_0 h)/h = -D_v/h` on such windows.
For a bad (non-contained) window, `|S_{v,s} - sum_b v_b f_b/h| <= 2*sum_b|v_b|`
is a crude absolute bound.  Splitting starts into good/bad gives
`Vsp(v,S,L') <= D_v^2/h^2 + 4*Vsig(v)*Nbad(S,L')/h`.
The sufficient condition used below is the displayed
`L' * Vsp <= D_v^2 * Vsig(v)`, the direct analogue of Lemma LM(4)'s
`L' V_b <= delta_b^2`.

(5) Write `z = E Z_v`, `z^ = Z_v^`.  By (2),
`(z - q0*sum_b v_b)/(K-q0) + v_0 = D_v/h`, nonzero.  Let
`u := h ((z^ - q0*sum_b v_b)/(K-q0) + v_0) / D_v - 1 = h (z^-z)/((K-q0)D_v)`.
Then `|u| <= h * |D_v|/(3h^2) / |D_v| = 1/(3h) <= 1/6` (using `h>=2`), and
`h^ = h/(1+u)`.  The reciprocal error is `|h^-h| = h|u|/|1+u| <= (1/3)/(1-1/6)=2/5`
in the worst weak case; under the stated `|v_0|p_max < h/4` we also get
`|u| <= |v_0|p_max/(3h) < 1/12` and hence `|h^-h| <= 4|v_0|p_max/11`.  The
argument is exactly Lemma LM(4)'s reciprocal-margin calculation with D_v in
place of delta_b.  ∎

**Proposition WM-COST (read cost shape, conditional).** [proved arithmetic shape; verifier [D]]
Assume Lemma WM(5)'s hypotheses, `|D_v| >= 1`, and `Nbad(S,L') <= c_bad * D_v^2`
for a known constant `c_bad`.  With `e_v := |K-q0||D_v|/(3h^2)` and
`sigma_v^2 := Vsig(v)/L' + (K-q0)^2 Vsp(v,S,L')`, Bernstein gives
`Pr(|Z_v^-E Z_v| > e_v) <= 2 exp(-m e_v^2/(2 sigma_v^2 + (2/3)(R_v+1)e_v))`,
`R_v <= 2*sum_b|v_b|`.  Using `L' >= L/2` (when p_max <= L/2) and
`L'*Vsp <= D_v^2*Vsig(v)`, this yields a sufficient sample size of the form
`m_v = O(Vsig(v) * H^4 / L)` for fixed confidence, the same `H^4/L` order as
Lemma LM / Proposition LM-cost, scaled by `Vsig(v)` and the explicit
confidence/range constants.  Verifier [D] checks the algebraic rearrangement on
concrete numeric instantiations.

*Proof shape.* As in Proposition LM-cost: substitute `e_v` and the variance
bound, absorb the range term into the `H^2` term, and use `H>=h`.  ∎

**Cost (observed/read form).** [proved cost shape] The statistic `Z_v(Y)` uses
only the observed read `Y` (and the fixed weight `v`); it does not use `h` or
`B`.  For one read of length `L' <= L`, compute
`S_Y := sum_{c=0}^{L'-1} sum_b v_b M(b,Y[c])` by one pass over positions
(equivalently add `v_{Y[c]}` in the exact-alphabet indicator implementation),
then `Z_v(Y)=S_Y/L'`; this is `O(L)` word-RAM time and `O(1)` extra words
beyond the read.  Averaging `n` iid reads and applying the constant-time
reciprocal formula for `h^` is `O(nL)` total worst-case word-RAM time for
`n>=1`, including preprocessing/output of the fixed-weight meter.  This does
not include any cost of finding/certifying a valid `v` from `G_S`.

## 3. The TWO obstruction

**Witness TWO** (concrete instance for the TWO obstruction named in
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §7/ledger;
parameters constructed and checked here):
`L=1000`, `S = A^4500 + R1 + (CGT)^400 + R2`, `|R1|=|R2|=150`,
`R1,R2` drawn by `Random(50657)`, `h=6000`, `J=2`, `p_1=1` (A), `p_2=3` (CGT),
`Omega=47.9`, no absent letter, (R4) fails, branch `m` has no route and
branch `s` misses at worst-case estimates.

**Proposition TWO-WM (weighted meter on TWO).** [proved for the algebra; witness
arithmetic in verifier [E]]
For TWO's two classes, the winding-invariant weight equations `A_{v,1}=A_{v,2}=0`
are
`v_0 + v_A = 0`, `3 v_0 + v_C + v_G + v_T = 0`.
They have integer solution space
`{(a, -a, b, c, -3a-b-c) : a,b,c in Z}` (dimension 3).

For the concrete witness (Random(50657)), with `L'=999` (a common multiple of 1
and 3), the 999-windows fully inside the A-run or the CGT-run are 3704 of 6000
starts (`Nbad=2296`).  Independent integer weights include
`v^(C-G)= (0,0,1,-1,0)` and `v^(C-T)=(0,0,1,0,-1)` (both with `a=0`) and
`v^(A)= (1,-1,0,0,-3)` (with `a=1`).
Their winding-invariant combinations are
`D_{C-G}=F_C-F_G = f_C-f_G`, `D_{C-T}=F_C-F_T = f_C-f_T`, and
`D_A = h - f_A - 3 f_T = C - F_A - 3F_T` (all independent of `w_1,w_2`).
For this witness the letter counts are
`(f_A,f_C,f_G,f_T)=(4561,471,491,477)`, so
`D_{C-G}=-20`, `D_{C-T}=-6`, `D_A=8` (all nonzero).  The actual spatial
variances satisfy the WM(5) sufficient condition for `v^(C-G)` and `v^(A)`
(`L'*Vsp = 0.03214 <= 1600 = D_{C-G}^2*Vsig` and
`L'*Vsp = 0.01457 <= 1024 = D_A^2*Vsig`; verifier [E]), while branch m has no
absent/off-share route and branch s fails at worst-case estimates (source note
§7).

Consequently the weighted meter is **algebraically available** for TWO
(nonzero D_v exists, lcm is small, and the actual spatial variance passes the
WM(5) sufficient condition for this witness), but it is **not** a closure of TWO
in XREP-RM because: (i) the algorithm must choose v using only data available
before knowing windings (D_v is winding-invariant, so this is possible in
principle); (ii) it must certify `D_v != 0` and the spatial-variance condition
from G_S alone; (iii) it must handle the case where every winding-invariant D_v
is zero or where lcm is large.  None of (ii)-(iii) is proved here.

## 4. Obstructions

**Obstruction O-TWO-LCM (common-multiple obstruction).** [proved]
Let `J>=2` and suppose every weight `v` satisfying `A_{v,j}=0` for all j also
satisfies this: for every `L' <= L`, some run class j has `L'` not a multiple
of `p_j` and the corresponding phase-fluctuation
`Fluc_{j,v}(L') := max_{0 <= r < p_j} |(1/L') sum_{i=0}^{L'-1} g_{v,j}(r+i mod p_j) - sum_b v_b n_{j,b}/p_j|`
is nonzero, where `g_{v,j}(t)=sum_b v_b 1_{P_j[t]=b}`.  Then Lemma WM(4)'s exact
cancellation fails for that class and the bad-window bound becomes
`Vsp(v,S,L') >= (m_j/h) * Fluc_{j,v}(L')^2 - O(Nbad/h)` where `m_j` is the
number of starts inside long matches of class j.  In particular, when one class
occupies a constant fraction of the genome, the spatial variance is bounded away
from zero by the phase fluctuation unless `L'` is a common multiple of the
periods.

A concrete arithmetic witness is the period pair `(p_1,p_2)=(101,103)`:
`lcm=10403 > L` for every `L <= 10402`, so no common multiple window exists at
any admissible read length `L <= 500` (and in particular no `L` in the
`L>=400, p_R(L)>=103` regime has `L>=10403`).  This is an obstruction to
applying Lemma WM(4) directly, not a proof that no other statistic works.
Verifier [F] checks the lcm and phase-fluctuation numerals.

**Obstruction O-TWO-BAL (balanced invariant obstruction).** [proved at the
algebraic level] If every integer weight v with `A_{v,j}=0` for all j has
`D_v=0` for the truth S, then every statistic of the WM form has mean
`q0*sum_b v_b - (K-q0)v_0`, independent of h and of all windings, and therefore
carries no length/winding information.  This is the J>=2 analogue of BAL's
`delta_b=0` for all b.  Verifier [E] exhibits the solution space and a nonzero
D_v for TWO; no claim is made that TWO is in this obstruction class.

## 5. What is not claimed

- No closure of the TWO witness, no new row in the completeness map, and no
  change to `c_RM` or to Theorem RM.
- No proof that a suitable `v` exists for every `J>=2` truth outside `H_RR`.
- No proof that `D_v != 0` can be certified from G_S alone in general.
- No treatment of `h=L`, no other noise rate, no general lower bound.
- No claim that the lcm obstruction is absolute; a different statistic (e.g.
  a common-multiple-free multi-scale or pair statistic) might avoid it.

## 6. Verifier

[verify_506_two_meter.py](verify_506_two_meter.py).  Run:

```bash
python3 -I docs/research/verify_506_two_meter.py
python3 -I docs/research/verify_506_two_meter.py --mutate
```

- `[A]` winding-invariance identity (Lemma WM(1)) on random small instances.
- `[B]` mean identity (Lemma WM(2)) including noise coefficients q0,K-q0.
- `[C]` common-period spatial cancellation (Lemma WM(4)) on periodic windows.
- `[D]` WM-COST arithmetic sanity (Bernstein exponent / sample-size formula).
- `[E]` TWO witness: solution space, D_v values, Nbad, lcm, obstruction status.
- `[F]` LCM obstruction witness (101,103) and phase fluctuation.
- `[L]` local link targets exist.

## 7. Ledger

- Question: give one precisely stated weighted multi-run meter lemma or
  obstruction for TWO in XREP-RM.
- Result: Lemma WM gives the winding-invariant weighted meter identity,
  mean/variance decomposition, common-period cancellation, and reciprocal
  margin; Proposition WM-COST gives the Bernstein read-cost shape.  Proposition
  TWO-WM shows TWO admits algebraic winding-invariant weights with small lcm and
  small Nbad but is not closed because nonzero/in-range certification is not
  proved.  Obstruction O-TWO-LCM gives the lcm/common-multiple failure mode;
  O-TWO-BAL gives the balanced-invariant failure mode.
- Epistemic class: proved algebra/arithmetic plus finite witness checks; no M2
  closure claim.
- Assumptions: same scope lock as XREP-RM / #506 M2; uses imported Lemma S,
  Lemma GI′ notation, and TWO witness from medium-and-dominant-runs-506.md.
- Evidence: verify_506_two_meter.py prints `OK` and `--mutate` fails.
- Failed approaches: no attempt to package the meter into XREP-RM or to certify
  D_v != 0 uniformly.
- Recommended next packet: either (a) prove a certifiable nonzero D_v / Nbad
  bound for the TWO shape under explicit hypotheses, or (b) build a
  common-multiple-free statistic for lcm-large two-class cases; both remain
  below M2 closure.
