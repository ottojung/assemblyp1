# TWO balanced-invariant J=2 (A,CGT): sharp obstruction and informative subclass (#506, M2)

**Status.** Exact small checked step (algebraic characterization + explicit
realized obstruction witness + certified informative subclass). No closure
claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 question stated below is in scope.

## 0. Question

Follow up the merged weighted multi-run meter notes
[two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md) (WMC) and
[two-meter-506.md](two-meter-506.md) (WM / O-TWO-BAL) on the TWO residual
(`J>=2`, (R4) fails, no absent letter).  For the concrete J=2 shape used by the
TWO witness (run classes A, period 1, and CGT, period 3), give one exact sharp
obstruction or certified subclass: characterize the balanced-invariant case
explicitly.

## 1. Sources and notation

Notation is imported from [two-meter-506.md](two-meter-506.md): `h, L, L',
P_j, p_j, n_{j,b}, w_j, f_b, C, F_b^{all}, D_v, A_{v,j}, Vsig(v), Z_v, Vsp,
Nbad, q0, K-q0` (epsilon=1/20, `K=19/20`, `q0=1/60`, `K-q0=14/15`).

Fix the J=2 (A,CGT) shape:
`P_1=A`, `p_1=1`, `n_1=(1,0,0,0)`; `P_2 in {CGT,GTC,TCG}`, `p_2=3`,
`n_2=(0,1,1,1)`.  The WM invariant basis (solution space of `A_{v,1}=A_{v,2}=0`)
is
`v^(C-G)=(0,0,1,-1,0)`, `v^(C-T)=(0,0,1,0,-1)`, `v^(A)=(1,-1,0,0,-3)`,
with `D_v = v0*h + sum_b v_b f_b = v0*C + sum_b v_b F_b^{all}`.

## 2. Exact J=2 balanced-invariant characterization

**Lemma J2-BAL (A,CGT balanced invariant).** [proved algebraically below;
finite/exhaustive checks in verifier [A], [E]]

For the (A,CGT) J=2 shape above:

1. *(Winding-invariant differences.)*
   `D_{C-G} = f_C-f_G = F_C^{all}-F_G^{all}`,
   `D_{C-T} = f_C-f_T = F_C^{all}-F_T^{all}`,
   `D_A = h-f_A-3f_T = C-F_A^{all}-3F_T^{all} = f_C+f_G-2f_T`.
2. *(Balanced-invariant equivalence.)* The following are equivalent:
   (a) `D_v == 0` for every integer weight `v` with `A_{v,1}=A_{v,2}=0`
       (O-TWO-BAL for this J=2 shape);
   (b) `D_{C-G}=D_{C-T}=D_A==0`;
   (c) `f_C == f_G == f_T`.
3. *(WM mean collapse.)* If (a)-(c) hold, then for every invariant weight `v`,
   `E Z_v = q0*sum_b v_b - (K-q0)*v_0`, which is independent of `h`, of the
   windings `w_1,w_2`, and of the realized genome except through the fixed
   weight; the WM form carries no length/winding information on this subclass.

*Proof.* (1) `A_{C-G,1}=0-0=0`, `A_{C-G,2}=0+1-1=0`, and
`D_{C-G}=0*h + f_C-f_G`; the graph-side equality is WM(1).  Similarly
`D_{C-T}=f_C-f_T`.  For `v^(A)`, `A_{A,1}=1-1=0`, `A_{A,2}=3-3=0`,
`D_A = h-f_A-3f_T = (f_A+f_C+f_G+f_T)-f_A-3f_T = f_C+f_G-2f_T`, and WM(1) gives
`D_A=C-F_A^{all}-3F_T^{all}`.  (2) The invariant solution space is generated
over Z by the three basis weights (two independent C/G/T differences plus the
A-weight), so (a)<=>(b).  (b) gives `f_C=f_G=f_T`; conversely `f_C=f_G=f_T`
gives `D_{C-G}=D_{C-T}=0` and `D_A=f_C+f_G-2f_T=0`, hence (b)<=>(c).  (3) WM(2)
gives `E Z_v = q0*sum_b v_b + (K-q0)*(D_v - v_0 h)/h = q0*sum_b v_b - (K-q0)*v_0`
when `D_v==0`.  ∎

## 3. Sharp obstruction witness

**Obstruction O-J2-BAL (realized A,CGT balanced-invariant witness).** [proved by
explicit witness; verifier [A], [B]]

Let
`S_bal = A^300 + (CTGA)^15 + (CGT)^60 + (GACT)^15`, `h=600`, `L'=99`.

Then `f=(f_A,f_C,f_G,f_T)=(330,90,90,90)`, so `f_C==f_G==f_T` and Lemma
J2-BAL gives `D_{C-G}=D_{C-T}=D_A==0`.  The maximal A/CGT run blocks of length
>=`L'` are `[0,300)` and `[360,540)` (lengths 300, 180), with
`Nbad_geom = Nbad_pattern = 316`.  For every invariant basis weight the WM mean
collapses to the h-independent value `q0*sum_b v_b - (K-q0)*v_0` (verifier [A]).

This is a concrete realized J=2 circular string in the (A,CGT) shape whose WM
mean carries no length/winding information: it is an explicit O-TWO-BAL witness
for J=2.  It is not a claim that `S_bal` lies in the intended singleton
own-length L-spectrum fibre for a fixed L, and not a closure claim.

## 4. Certified informative subclass (complement)

**Corollary J2-INF (WM-informative complement).** [proved algebraically; witness
checks in verifier [C], [D]]

For an (A,CGT) J=2 truth, if `(f_C,f_G,f_T)` is not constant (equivalently some
`D_v` in `{D_{C-G},D_{C-T},D_A}` is nonzero), then the corresponding WM
statistic has mean depending on `D_v/h` and is not h-independent.  If, in
addition, the WM(5) spatial condition holds for that `v,L'`
(`L' * Vsp(v,S,L') <= D_v^2 * Vsig(v)`), Lemma WM(5) gives the reciprocal-margin
certificate for `h`.

*Witnesses.* The TWO witness of [two-meter-506.md](two-meter-506.md) is in this
complement (`f=(4561,471,491,477)`, `D_{C-G}=-20`, `D_{C-T}=-6`, `D_A=8`) and
passes WM(5) for `v^(C-G), v^(A)` at `L'=999` (verifier [D], imported values).
The one-letter mutation `S_bal[300]: C -> A` gives
`f=(331,89,90,90)`, `D_{C-G}=D_{C-T}=D_A=-1`: informative (all three nonzero)
and, on this small instance, still WM(5)-passing for `v^(C-G)` at `L'=99`
(`L'*Vsp = 36533/11880000 <= 4 = D^2*Vsig`; verifier [C]).  The mutation check
is only a sanity check, not a general margin claim.

This certifies the algebraic informative subclass only; it does not certify
`D_v!=0` from `G_S` by an `O(nL)` algorithm, does not prove the spatial
condition from `G_S`, and does not close TWO.

## 5. What is not claimed

- No closure of TWO, no new branch in Theorem RM, no change to `c_RM`.
- No claim that `S_bal` is a singleton own-length L-spectrum fibre witness for a
  particular L (it is used as an explicit balanced-invariant J=2 realization).
- No `O(nL)` algorithm that computes/certifies `D_v!=0` or WM(5) from `G_S`.
- No treatment of other J=2 period pairs, `J>2`, large-lcm cases, `D_v==0` by
  cancellation outside the C/G/T-balance condition, `h==L`, or other noise
  rates.
- No Lean proof.

## 6. Verifier

[verify_506_two_balanced_invariant_j2.py](verify_506_two_balanced_invariant_j2.py)
(standard library, `python3 -I`).  Checks [A] algebraic
characterization/mean-collapse on `S_bal`, [B] maximal-block/Nbad structure of
`S_bal`, [C] informative one-letter mutation (`D_v!=0`, mean differs, WM5 value
recorded), [D] imported TWO witness nonzero D_v and WM5 pass, [E] exhaustive
small equivalence check over random graph-side decompositions, [F] local link
targets exist.  `--mutate` injects a wrong count and exits 1.

## 7. Ledger

- Question: give one exact sharp obstruction or certified subclass for the
  J=2 (A,CGT) TWO balanced-invariant case, as a weighted multi-run meter
  follow-up.
- Result: Lemma J2-BAL characterizes (A,CGT) balanced invariance exactly as
  `f_C==f_G==f_T` (equivalently `D_{C-G}=D_{C-T}=D_A==0`), and shows the WM mean
  collapses to an h-independent constant on that subclass.  Obstruction O-J2-BAL
  gives an explicit realized circular witness
  `S_bal=A^300+(CTGA)^15+(CGT)^60+(GACT)^15` with `f=(330,90,90,90)`,
  `D_v==0` on the invariant basis, and `Nbad_geom=Nbad_pattern=316` at
  `L'=99`.  Corollary J2-INF certifies the complement as WM-informative when
  some `D_v!=0` and WM(5) holds; the TWO witness lies in this complement.
- Epistemic class: proved algebraic equivalence + explicit realized witness +
  exact finite checks. No M2 closure claim.
- Assumptions: scope lock of #506 M2; imported WM/WMC/TWO notation.
- Evidence: this note, `python3 -I docs/research/verify_506_two_balanced_invariant_j2.py`
  (`OK`), `--mutate` fails.
- Failed approaches: none (small synthesis/check step).
- Recommended next packet: a `G_S`-computable test/certificate for the J2-BAL
  complement (or for `D_v!=0` plus the WM(5) spatial condition) on singleton
  fibres, kept below M2 closure.
