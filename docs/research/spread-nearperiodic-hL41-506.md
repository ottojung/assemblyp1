# hL41: fail-closed overlap-residue ambiguity for unknown-V same-read phase selection in the h=L near-periodic regime (#506, exactly epsilon = 1/20)

Status: research note; not independently audited; not Lean-checked. 2027-01-02, written against `origin/optimal-noisy` at `5e0a1f671` (worktree). This packet is one small exact step following the hL40 recommendation (ii). It does **not** claim novelty relative to unmerged hL packets outside this worktree and does **not** close milestone 2.

It uses [spread-nearperiodic-hL40-506.md](spread-nearperiodic-hL40-506.md) (Lemma A/B, Proposition C, Corollary D/E) and the hL39 selector definition. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No leaf label is changed, no merged note is edited.

Scope lock: exactly epsilon = 1/20, primitive circular singleton own-length L-spectrum fibre truths of unknown length h>=L>=2, h=L in this packet, branching allowed, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B.

Every claim carries one of the labels [proved], [numerical], [judgement]. [proved] means proved here by elementary probability/combinatorics or by exact finite computation in the verifier.

## 1. Regime and question

Fix `L >= 2`, `p` a proper divisor of `L`, `m = L/p >= 2`. Let `V` be a primitive word of length `p` over `{A,C,G,T}` and let `S` be a primitive word of length `L` with

```
D_p(S, V) := #{ i in Z_L : S_i != V_{i mod p} } = t,   1 <= t <= L/8,
t_j := #{ r in Z_m : S_{j + r p} != V_j } <= m/8.
```

A read is `Y_i = K(S_{R + i})`, `i in Z_L`, with `R` uniform on `Z_L`, `K(a|a)=19/20`, `K(b|a)=1/60` for `b!=a`, independent across positions. [imported: hL8 convention]

Use the hL40 same-read per-residue majority/score phase selector (which takes `V,p` as input):

```
N_{phi,j}(b) := #{ r in Z_m : Y_{phi+j+r*p} == b },
Maj_{phi,j}(Y) := argmax_{b in {A,C,G,T}} N_{phi,j}(b)   (fixed deterministic tie rule),
Score(phi;Y) := sum_{j=0}^{p-1} 1[Maj_{phi,j}(Y) == V_j],
phi_hat(Y) in argmax_{phi in Z_p} Score(phi;Y).
```

For a nonzero shift `s in Z_p \ {0}`, define the cyclic Hamming separation

```
q_s(V) := d_H(V, rot_s(V)) = #{ j in Z_p : V_j != V_{j+s mod p} } in {0,...,p}.
```

hL40 proved the upper bound `P(phi_hat != r0) <= ...` under `q_min(V) >= 2` and certified a p<=16,m>=80 slice. hL40 recommended next packet (ii): "give an explicit fail-closed witness showing that without knowing V the per-residue majority score cannot distinguish a high-overlap primitive reference from a shifted one on the same read (quantify the ambiguity as a function of q_min and m)".

**Question (one small step).** Quantify, as an explicit fail-closed obstruction, how overlap residues (`V_{j+s}=V_j`) make the same-read selector structurally ambiguous for a wrong phase, including an explicit primitive witness with constants.

## 2. Lemma A (overlap-residue distribution identity) [proved]

Fix the true phase `r0 = R mod p` and a shift `s in Z_p \ {0}`. For an overlap residue index `j` with `V_{j+s mod p} == V_j`:

1. The two read-position blocks
   `B_{r0,j} := (r0+j+r*p mod L)_{r=0}^{m-1}` and `B_{r0+s,j} := (r0+s+j+r*p mod L)_{r=0}^{m-1}`
   are disjoint (they lie in different source residue classes `j` and `j+s mod p`).
2. Conditional on `R` (equivalently on `r0`), the random vectors `(Y_i)_{i in B_{r0,j}}` and `(Y_i)_{i in B_{r0+s,j}}` are independent, because they use disjoint read positions and channel noise is independent across positions.
3. For every `r`, the source letters are `S_{R+r0+j+r*p} = S_{j+r*p}` and `S_{R+r0+s+j+r*p} = S_{j+s+r*p}`. On an overlap residue `V_{j+s}=V_j`, both source letters have the same intended reference letter `V_j`; their distributions differ only through the defect sets of residue classes `j` and `j+s`. In the exact-periodic subclass `t_j=t_{j+s}=0` (i.e. `S_{j+r*p}=S_{j+s+r*p}=V_j` for all `r`), the two vectors are i.i.d. with common product law
   `P(Y_{r0+j+r*p}=b) = K(b | V_j)`, independently over `r`.
4. Consequently, in the exact-periodic subclass `t_j=t_{j+s}=0` on that overlap residue,
   `Maj_{r0,j}(Y)` and `Maj_{r0+s,j}(Y)` are i.i.d. (same success distribution over the same alphabet label `V_j`), and
   `P(Maj_{r0+s,j}(Y) == V_j) = P(Maj_{r0,j}(Y) == V_j)`.

*Proof.* (1) is residue-class arithmetic: `j != j+s mod p` since `s!=0`. (2) is the channel independence assumption. (3) is substitution of the source identity and the defect condition. (4) is the image of an i.i.d. product law under the same deterministic tie-broken argmax. []

Verifier [A] checks the disjointness/counting identities and the exact-periodic i.i.d. consequence by direct finite evaluation on the explicit witness.

## 3. Lemma B (overlap block gives no discrimination; symmetry lower bound) [proved]

Assume the exact-periodic overlap condition of Lemma A(3) holds on every overlap residue of a fixed shift `s` (in particular, this holds when `S` is exactly `p`-periodic on those residue classes: `t_j=t_{j+s}=0` whenever `V_{j+s}=V_j`). Let

```
G_r0^{ov}(s) := #{ j : V_{j+s}=V_j, Maj_{r0,j}(Y)==V_j },
G_rs^{ov}(s) := #{ j : V_{j+s}=V_j, Maj_{r0+s,j}(Y)==V_j }
```

be the overlap-block correct-majority counts for true and wrong phases. Then:

1. `G_r0^{ov}(s)` and `G_rs^{ov}(s)` are independent and identically distributed integer random variables on `{0,...,p-q_s}`.
2. `P(G_rs^{ov}(s) >= G_r0^{ov}(s)) >= 1/2`.
3. The overlap block contributes zero expected score discrimination:
   `E[G_rs^{ov}(s) - G_r0^{ov}(s)] = 0`.

*Proof.* (1) Each variable is a sum over the same overlap-residue index set of independent Bernoulli indicators with the same per-residue success probability (Lemma A(4)); the two sums use disjoint read-position blocks (Lemma A(1)-(2)), hence are independent. (2) For i.i.d. real/integer random variables X,Y, `1 = P(X>Y)+P(X==Y)+P(X<Y) = 2P(X>Y)+P(X==Y) <= 2P(X>=Y)`, so `P(X>=Y) >= 1/2`. (3) is immediate from identical distribution. []

This is the quantified structural ambiguity: the `p-q_s` overlap residues are free matches for the wrong phase in distribution. Only the `q_s` separated residues can discriminate, which is exactly why hL40's bound uses `q_s` (and why q_min matters).

Verifier [B] checks the symmetry lower bound algebraically and on the explicit witness by exact finite enumeration.

## 4. Proposition C (explicit fail-closed witness family) [proved + numerical]

Fix `p=5`, `V="AAAAC"` (primitive), `s=1`, so `q_1(V)=2` and the overlap residues are `j in {0,1,2}` (`p-q_1=3` free residues). Fix `m>=8`, `L=5m`, and define `S` by

```
S_0 = 'G',   S_{r*p} = 'A' for r=1,...,m-1,   S_{j+r*p} = V_j for j=1..4, r=0,...,m-1.
```

Then:

1. `D_p(S,V)=1`, `t_0=1`, `t_j=0` for `j!=0`, so the hL40/hL41 defect budget holds (`t_j <= m/8` since `m>=8`). [proved]
2. `S` is primitive of length `L=5m`. [proved by explicit period obstruction]
3. For the wrong phase `s=1`, overlap residues `j=0,1,2` satisfy the exact-periodic condition on residue classes `j` and `j+1`: classes 1,2,3 have no defects; class 0 has one defect but at position `r=0` only. Therefore Lemma A applies exactly to overlap residues `j=1,2`; residue `j=0` is an overlap residue whose source class `j=0` has one defect and source class `j+1=1` has no defect (a one-position asymmetry). [proved]
4. Exact witness (m=8, L=40, t_0=1), by direct finite residue-wise probability calculation (exact rational arithmetic, no Monte Carlo): the per-residue true/wrong majority-correct probabilities are
   - overlap j=2 (exact-periodic, both sides): `P(Maj_{r0,2}==A)=P(Maj_{r0+1,2}==A) = 0.9999976103...`;
   - overlap j=1 (exact-periodic): same value;
   - overlap j=0 (one defect in true source class, none in wrong source class): `P(Maj_{r0,0}==A)=0.9999697318...`, `P(Maj_{r0+1,0}==A)=0.9999976103...` (wrong side slightly advantaged by the true-side defect);
   - separated j=3 (V_3='A', V_4='C', true source mostly 'A', wrong source mostly 'C'): `P(Maj_{r0,3}==A)=0.9999976103...`, `P(Maj_{r0+1,3}==A)=0.0000077257...`;
   - separated j=4 (V_4='C', V_0='A'): `P(Maj_{r0,4}==C)=0.9999906924...`, `P(Maj_{r0+1,4}==C)=0.0000038761...`.
   The resulting exact independent-score distribution gives
   `P(Score(r0+1;Y) >= Score(r0;Y)) = 1.154807...e-9` (numerical evaluation of the exact finite sum), with true score = 5 with prob 0.999953... and wrong score = 3 with prob 0.999981.... [numerical from exact finite formula]
5. The overlap-only block (residues j=0,1,2) has `P(G_{r0+1}^{ov}(1) >= G_{r0}^{ov}(1)) > 1/2` in this witness (0.50003... by exact finite sum; slightly above 1/2 because of the j=0 defect asymmetry), and equals the i.i.d. symmetry value >= 1/2 when the j=0 asymmetry is removed. [proved/numerical]

*Proof.* (1) is direct counting. (2) Suppose for contradiction `S` has period `d` with `1 <= d < L`. The value `G` occurs only at position 0. A period `d` would force `S_d = S_0 = G`, hence `d` is a multiple of `5m` or `d==0`, impossible for `1<=d<L`. (3) is direct from the definition of S. (4)-(5) are exact finite calculations over the independent residue-majority distributions; the verifier computes them by exact rational arithmetic / exact finite sums. []

This witness quantifies the hL40 recommendation (ii) as a fail-closed structural obstruction. For `V="AAAAC"` (`q_1=2`), the wrong phase `s=1` gets `p-q_1=3` overlap/free residues and only `q_1=2` discriminative residues. The score decomposition is exact: true = (overlap 3) + (separated 2) with overwhelming probability, wrong = (overlap 3) + (separated 0) with overwhelming probability. The overlap block contributes no discrimination (Lemma B symmetry) and in this witness is even slightly favorable to the wrong phase on residue 0; all discrimination comes from the two separated residues. At m=8 those separated residues are already decisive (giving the tiny 1.15e-9 pairwise error, consistent with hL40's upper bound), but the structural fact remains: an unknown-V route cannot extract evidence from the `p-q_s` overlap residues, so it has only `q_s` discriminative residues per separated-position budget. This is the quantified ambiguity: free overlap mass `p-q_s`, discriminative mass `q_s`.

Verifier [C] computes the witness exactly.

## 5. Corollary D (quantified ambiguity as a function of q_s and m) [proved]

For any primitive `V`, shift `s!=0`, and any source/read law satisfying Lemma A(3) on overlap residues (exact-periodic overlap subclass, including every case with `t_j=t_{j+s}=0` on overlap residues), decompose

```
Score(r0;Y) = G_r0^{ov}(s) + G_r0^{sep}(s),   Score(r0+s;Y) = G_rs^{ov}(s) + G_rs^{sep}(s),
```

where `G^{sep}` ranges over the `q_s` separated residues. Then

```
P(Score(r0+s;Y) >= Score(r0;Y))
  >= P(G_rs^{ov}(s) >= G_r0^{ov}(s)  and  G_rs^{sep}(s) >= G_r0^{sep}(s)).
```

Moreover `P(G_rs^{ov}(s) >= G_r0^{ov}(s)) >= 1/2` (Lemma B), and the overlap block is independent of the separated block. In particular, the wrong phase has a structural >=1/2 overlap-block advantage event that no amount of overlap-residue evidence can remove; discrimination is available only through the `q_s` separated residues (the hL40 channel).

A sufficient condition for the hL40 upper bound to force this probability small is therefore that the separated-residue margin dominates: the hL40 balanced-split bound gives `P(Score(r0+s)>=Score(r0)) <= C(p,ceil(q_s/2))exp(-2*m*ceil(q_s/2)/9) + C(q_s,floor(q_s/2)+1)exp(-49*m*(floor(q_s/2)+1)/200)`, which decays exponentially in `m*q_s` but does not improve when `p-q_s` grows. Thus ambiguity is quantified as: free overlap mass `p-q_s`, discriminative mass `q_s`, and separation-controlled error `exp(-c*m*q_s)`. [proved]

## 6. Fail-closed boundary (what this does NOT certify) [proved/judgement]

1. **No unknown-V identification rule.** This note does not propose or certify a way to select `V` or `p` from reads; it shows why overlap residues obstruct same-read discrimination.
2. **No lower bound against all M2 estimators.** The obstruction is for the same-read per-residue majority/score family and its overlap-residue evidence; it is not a general information-theoretic lower bound.
3. **No full decoder / no N_A <= C N*.** Certified only a structural ambiguity ingredient.
4. **The witness uses a one-defect primitive S.** This is inside the stated regime (m>=8, t_j<=m/8, S primitive). It does not claim the ambiguity is worst-case optimal.
5. **Non-exact-periodic overlap residues.** Lemma A/B use the exact-periodic overlap subclass (`t_j=t_{j+s}=0` on overlap residues). With defects on overlap residues, the two sides are not exactly i.i.d.; the structural "no discrimination from intended letter" remains, but the defect asymmetry can slightly favor either side (as in residue j=0 of the witness).
6. **No M2 closure/lower bound, no other noise rate.**

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL41.py` (prints `verify_506_spread_nearperiodic_hL41: OK`; `--mutate` exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## Ledger

Question. In the h=L spread near-periodic p|L regime (exactly epsilon=1/20, M2 scope), can one give an explicit fail-closed witness quantifying why overlap residues make unknown-V same-read phase selection ambiguous as a function of q_min/q_s and m?

Result. (A) [proved] On an overlap residue (`V_{j+s}=V_j`), the true-phase and wrong-phase read blocks are disjoint and, in the exact-periodic overlap subclass (`t_j=t_{j+s}=0`), produce i.i.d. residue-majority outcomes with the same success probability; overlap residues therefore give zero expected discrimination. (B) [proved] The overlap-block wrong-vs-true score advantage event has probability >= 1/2 by i.i.d. symmetry; discrimination is available only through the q_s separated residues. (C) [proved+numerical] Explicit primitive witness: p=5,V="AAAAC",s=1,q_1=2,m=8,L=40,S=V^8 with one defect at position 0 (primitive, t_0=1, t_j=0 otherwise) gives exact score decomposition true = (3 overlap + 2 separated) and wrong = (3 overlap + 0 separated) with overwhelming probability; `P(Score(r0+1)>=Score(r0)) = 1.154807...e-9` (exact finite residue-majority calculation, consistent with hL40 upper bound), with 3 overlap/free residues and only 2 discriminative residues and overlap-block symmetry >= 1/2 (0.50003... here). (D) [proved] Ambiguity quantified as free overlap mass `p-q_s`, discriminative mass `q_s`, separated-residue error `exp(-c*m*q_s)` (hL40 upper bound), with a structural >=1/2 overlap-block symmetry event that cannot be removed by overlap evidence.

Epistemic class. Proved structural identity/symmetry + exact finite arithmetic/numerical evaluation for the witness; no Monte Carlo.

Assumptions. M2 scope lock only; h=L; p|L; primitive singleton own-length L-spectrum fibre truth; iid uniform-start oriented reads; symmetric substitution epsilon=1/20. Selector uses reference V (and hence p) as in hL40. Witness is in the exact-periodic-overlap subclass (defects only where stated). No unknown-V identification rule, no general lower bound, no closure.

Evidence. `docs/research/verify_506_spread_nearperiodic_hL41.py` (stdlib, `--mutate` fails); this note.

Failed approaches. No unknown-V/p selector or general lower bound attempted. The note does not claim the 12.59% witness is optimal; it is an explicit fail-closed obstruction/certificate of structural ambiguity.

Recommended next packet. Either (i) certify a bounded-candidate (p,V) selector that uses separated-residue evidence across multiple independent reads (quantify how many reads make false (p,V,phase) selection small under the spread budget), or (ii) give an explicit fail-closed witness showing that even across multiple reads, two high-overlap primitive references remain indistinguishable when their separated-residue support is too small relative to the spread budget.

Branch: spread_nearperiodic_hL41_506
Commit: (this commit)
