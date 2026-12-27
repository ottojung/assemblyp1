# TWO weighted multi-run meter: graph-determined data and a layout obstruction (#506, M2)

**Status.** Exact small checked step (statement + witness + obstruction). No
closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 question stated below is in scope.

## 0. Question

Building on [two-meter-506.md](two-meter-506.md) (Lemma WM / Proposition
TWO-WM / O-TWO-LCM / O-TWO-BAL) and
[xreprm-remaining-506.md](xreprm-remaining-506.md) (residual `R_TWO`), record
one exact checked step for the TWO weighted multi-run meter: which WM
certificate data are determined by the realized singleton-fibre graph/layout,
and why letter-count data alone does not certify WM.

## 1. Sources and notation

Notation is imported from [two-meter-506.md](two-meter-506.md) §1:
`h, L, L', P_j, p_j, n_{j,b}, w_j, f_b, C, F_b^{all}, D_v, A_{v,j}, Vsig(v),
Z_v, S_{v,s}, Vsp, Nbad, q0, K-q0`.  The TWO witness is the one in
[two-meter-506.md](two-meter-506.md) §3 / [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)
§7: `S_TWO = A^4500 + R1 + (CGT)^400 + R2`, `|R1|=|R2|=150`, `Random(50657)`,
`h=6000`, `L=1000`, `L'=999`, `J=2`, `p_1=1`, `p_2=3`.

## 2. Geometric WM certificate

For a run class j, call a contiguous cyclic interval of S a **run block** of
class j if it is a maximal match of the periodic word `P_j` of length >= `L'`.
Let `B_{j,1},...,B_{j,k_j}` be the run blocks of class j and define

`Nbad_geom(S,L') := h - sum_{j=1}^{J} sum_{r=1}^{k_j} max(0, |B_{j,r}| - L' + 1)`.

This counts starts whose length-`L'` window is not contained in any run block.

**Lemma WMC (geometric WM certificate).** [proved algebraically below; finite
checks in verifier [A]–[D]]

1. *(Containment bound.)* `Nbad(S,L') <= Nbad_geom(S,L')`.  Equality holds when
   no length-`L'` window outside the listed run blocks is a periodic match of
   any run class.
2. *(Run-block formula.)* If the run blocks are pairwise separated (no window
   is contained in two blocks, which holds here because run blocks of the same
   or different classes that overlap in a window would violate maximality /
   class disjointness at the window scale), then `Nbad_geom(S,L')` depends only
   on the multiset of run-block lengths, not on their placement.
3. *(WM sufficient condition, geometric.)* Assume Lemma WM(1),(4) hypotheses:
   `A_{v,j}=0` for all j and `L'` is a common multiple of all `p_j`.  Then
   `Vsp(v,S,L') <= D_v^2/h^2 + 4*Vsig(v)*Nbad_geom(S,L')/h`.  Consequently the
   WM(5) margin hypothesis holds whenever
   `L' * (D_v^2/h^2 + 4*Vsig(v)*Nbad_geom(S,L')/h) <= D_v^2 * Vsig(v)`.
4. *(Singleton-fibre determination.)* In a singleton own-length L-spectrum fibre
   the truth S is determined up to cyclic rotation by its L-spectrum / de Bruijn
   graph `G_S`; therefore `A_{v,j}, D_v, p_j, lcm(p_j), B_{j,r}, Nbad_geom,
   Nbad, Vsp` are rotation invariants of that realized truth.  (This is an
   information-theoretic determination statement only; it does not give an
   O(nL) certification algorithm.)

*Proof.* (1) A start counted as good in `Nbad_geom` has its window contained in
some run block, hence contained in a maximal match of that class; it is
therefore not bad for `Nbad`.  The converse fails only for accidental periodic
windows outside run blocks.  (2) Each separated block of length `B` contributes
exactly `max(0,B-L'+1)` good starts, and good sets of separated blocks are
disjoint.  (3) This is Lemma WM(4) with `Nbad` replaced by the upper bound
`Nbad_geom` from (1): bad windows satisfy `|S_{v,s}-sum_b v_b f_b/h| <=
2*sum_b|v_b|`, while good windows satisfy the exact cancellation.  (4) A cyclic
rotation preserves the L-spectrum and preserves all displayed quantities.  A
singleton fibre has a unique cyclic class, so these are properties of the
realized fibre.  ∎

## 3. TWO witness

**Proposition TWO-WMC (TWO witness).** [numerical/arithmetic witness; verifier
[B], [C]]

For `S_TWO` and `L'=999`:

- `f=(f_A,f_C,f_G,f_T)=(4561,471,491,477)`, `h=6000`.
- The two main run blocks are the A-run `[0,4500)` and the CGT-run
  `[4650,5850)` (lengths 4500, 1200); `Nbad_geom = 6000 - (4500-999+1) -
  (1200-999+1) = 2296`.
- The pattern-based bad-window count is 2295: exactly one length-999 window is
  CGT-periodic but not contained in the main CGT run block (an accidental
  periodic window outside the listed run blocks).  Thus `Nbad <= 2295` and the
  geometric bound `Nbad <= Nbad_geom` is conservative by 1 on this witness.
- For `v^(C-G)=(0,0,1,-1,0)`: `A_{v,1}=A_{v,2}=0`, `D_v=-20`, `Vsig=4`, and
  `L'*Vsp = 963223/29970000 = 0.03214... <= 1600 = D_v^2*Vsig`.
- For `v^(A)=(1,-1,0,0,-3)`: `A_{v,1}=A_{v,2}=0`, `D_v=8`, `Vsig=16`, and
  `L'*Vsp = 5457541/374625000 = 0.014568... <= 1024 = D_v^2*Vsig`.
- The layout-reordered genomes `S2 = A^4500 + R1+R2 + (CGT)^400` and
  `S3 = A^4500 + (CGT)^400 + R1+R2` have the same `(h,f_b,D_v,Vsig)` and the
  same `Nbad_geom = 2296` (Lemma WMC(2)).

This is a witness for the WM algebra on TWO; it does not certify `D_v!=0` or
the spatial condition from `G_S` alone by an O(nL) algorithm, and it does not
close TWO.

## 4. Obstruction: letter-count data do not certify WM

**Obstruction O-WMC-LAYOUT (layout sensitivity).** [proved by witness;
verifier [D]]

The tuple `(h,f_b,v,D_v,Vsig)` does not determine `Nbad_geom` or `Vsp`.
Witness: `S_frag` is obtained from `S_TWO` by swapping `S_TWO[500]='A'` with
`S_TWO[4500]='C'` (the first residual non-A).  Then

- `f_b(S_frag)=f_b(S_TWO)=(4561,471,491,477)`, so `D_{C-G}=-20` and `D_A=8` are
  unchanged;
- but the A-run is fragmented into maximal A-blocks of lengths 500 and 3999, so
  `Nbad_geom(S_frag)=2797 > 2296 = Nbad_geom(S_TWO)` (501 fewer good starts);
- for `v^(C-G)`, `L'*Vsp(S_frag) = 1097443/29970000 = 0.036618...`, which is
  still below `1600 = D_v^2*Vsig` in this single swap but larger than
  `L'*Vsp(S_TWO)=0.03214...`.  (A stronger fragmentation can make the WM(5)
  condition fail; the obstruction here is the loss of determination by letter
  counts/run parameters, not a claim that every swap breaks WM.)

Moreover `S_frag` has a different run-block decomposition (and hence a
different G_S / realized layout) even though its letter counts agree.  Thus a
WM certificate requires the realized run-block/layout data (equivalently the
G_S-realized truth), not merely the letter-count summary.

This obstruction does not prove impossibility of an O(nL) G_S-based WM
certificate; it only rules out certification from `f_b` alone.

## 5. What is not claimed

- No closure of TWO, no new branch in Theorem RM, no change to `c_RM`.
- No O(nL) algorithm that computes/certifies `D_v!=0` and `Nbad/Vsp` from
  `G_S`.
- No treatment of D_v==0 cases, large-lcm cases, J!=2, h==L, or other noise
  rates.
- No Lean proof.

## 6. Verifier

[verify_506_two_multirun_meter_cert.py](verify_506_two_multirun_meter_cert.py)
(standard library, `python3 -I`).  Checks [A] WM(1) identity on small random
multi-run decompositions, [B] TWO witness D_v/A_{v,j}/Nbad/Vsp/WM(5), [C]
layout reorderings preserve Nbad_geom, [D] fragmentation obstruction
(same f_b, larger Nbad_geom), [L] local link targets exist.  `--mutate` makes
one block fail and exits 1.

## 7. Ledger

- Question: give one exact checked weighted multi-run meter
  statement/witness/obstruction for the TWO case, building on merged
  TWO/XREP-RM notes.
- Result: Lemma WMC records the geometric WM certificate and the
  singleton-fibre determination of its data; Proposition TWO-WMC rechecks the
  TWO witness (`D_{C-G}=-20`, `D_A=8`, `Nbad_geom=2296`, one accidental
  CGT-periodic window makes pattern-Nbad 2295, WM(5) passes for
  `v^(C-G), v^(A)`); Obstruction O-WMC-LAYOUT shows letter counts alone do not
  determine Nbad_geom/Vsp (swap witness keeps f_b and D_v but fragments the
  A-run, increases Nbad_geom to 2797, and worsens L'*Vsp).
- Epistemic class: proved algebraic/containment statements + numerical witness
  + explicit obstruction witness. No M2 closure claim.
- Assumptions: scope lock of #506 M2; imported two-meter/XREP-RM statements.
- Evidence: this note, `python3 -I docs/research/verify_506_two_multirun_meter_cert.py`
  (`OK`), `--mutate` fails.
- Failed approaches: none (small synthesis/check step).
- Recommended next packet: a G_S-computable Nbad/Vsp upper-bound or
  certification criterion (or an impossibility witness for run-parameter-only
  certification) that would turn Lemma WMC into an algorithmic certificate; keep
  below M2 closure.
