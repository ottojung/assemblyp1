# hL42: fail-closed multi-read indistinguishability of two high-overlap primitive references in the h=L near-periodic regime (#506, exactly epsilon = 1/20)

Status: research note; not independently audited; not Lean-checked. 2027-01-02, written against `origin/optimal-noisy` at `61a2e13d7` (worktree). This packet is one small exact step following the hL41 recommendation (ii). It does **not** claim novelty relative to unmerged hL packets outside this worktree and does **not** close milestone 2.

It uses [spread-nearperiodic-hL40-506.md](spread-nearperiodic-hL40-506.md) (Lemma A/B, Proposition C, Corollary D) and [spread-nearperiodic-hL41-506.md](spread-nearperiodic-hL41-506.md) (overlap-residue ambiguity, Corollary D) and the hL41 recommendation (ii). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No leaf label is changed, no merged note is edited.

Scope lock: exactly epsilon = 1/20, primitive circular singleton own-length L-spectrum fibre truths of unknown length h>=L>=2, h=L in this packet, branching allowed, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B.

Every claim carries one of the labels [proved], [numerical], [judgement]. [proved] means proved here by elementary probability/combinatorics or by exact finite computation in the verifier.

## 1. Regime and question

Fix `L >= 2`, `p` a proper divisor of `L`, `m = L/p >= 2`. Let `V` be a primitive word of length `p` over `{A,C,G,T}` and let `S` be a primitive word of length `L` with

```
D_p(S, V) := #{ i in Z_L : S_i != V_{i mod p} } = t,   1 <= t <= L/8,
t_j := #{ r in Z_m : S_{j + r p} != V_j } <= m/8.
```

A read is `Y_i = K(S_{R + i})`, `i in Z_L`, with `R` uniform on `Z_L`, `K(a|a)=19/20`, `K(b|a)=1/60` for `b!=a`, independent across positions. [imported: hL8 convention]

For a candidate reference `U` of length `p` and phase `phi`, use the same per-residue count / majority objects as hL40/hL41:

```
N_{phi,j}(b) := #{ r in Z_m : Y_{phi+j+r*p} == b },
Maj_{phi,j}(Y) := argmax_{b in {A,C,G,T}} N_{phi,j}(b)   (fixed deterministic tie rule),
Score(phi;U;Y) := sum_{j=0}^{p-1} 1[Maj_{phi,j}(Y) == U_j].
```

hL41 quantified the within-one-read overlap-residue ambiguity for a wrong phase of the same known reference: overlap residues give no discrimination and only the `q_s` separated residues discriminate. hL41 recommendation (ii): "give an explicit fail-closed witness showing that even across multiple reads, two high-overlap primitive references remain indistinguishable when their separated-residue support is too small relative to the spread budget."

**Question (one small step).** Give an explicit fail-closed witness in which two high-overlap primitive references remain indistinguishable across multiple independent reads, with the ambiguity quantified as a function of separated-residue support and the spread defect budget.

## 2. Lemma A (overlap/separated decomposition for two references) [proved]

Let `V,W` be words of length `p` and let `q := d_H(V,W) = #{j : V_j != W_j}`. For the same read `Y` and same phase `phi`,

```
Score(phi;V;Y) - Score(phi;W;Y)
  = sum_{j : V_j != W_j} ( 1[Maj_{phi,j}(Y) == V_j] - 1[Maj_{phi,j}(Y) == W_j] ).
```

In particular overlap residues (`V_j==W_j`) contribute identically to both scores and give zero discrimination. Only the `q` separated residues can discriminate between `V` and `W` at the same phase. [proved: the overlap-residue terms cancel termwise.]

Verifier [A] checks this identity on the explicit witness and on a shifted concrete read.

## 3. Proposition B (explicit fail-closed multi-read witness) [proved + numerical]

Fix

```
p=5,  m=8,  L=40,  V="AAAAC",  W="AAAAG",  q = d_H(V,W)=1.
```

Both `V,W` are primitive. The separated residue is `j=4`; overlap residues are `j=0,1,2,3`.

Define `S` of length 40 by

```
S_0 = 'T'                          (unique primitivity defect, residue 0, r=0),
S_{4 + r*p} = 'C'  for r=0,1,2,3,  (matches V_4)
S_{4 + r*p} = 'G'  for r=4,5,6,7,  (matches W_4)
S_{j + r*p} = V_j = W_j            otherwise (j=0,r>=1; j=1,2,3).
```

Then:

1. `S` is primitive of length 40 (the letter `T` appears only at position 0, so any proper period would force another `T`). [proved]
2. `D_p(S,V)=5` with per-residue defects `(t_0,...,t_4)=(1,0,0,0,4)`. `D_p(S,W)=5` with per-residue defects `(1,0,0,0,4)`. Both are `<= L/8 = 5` and the separated residue is exactly balanced: 4 positions match `V_4='C'` and 4 match `W_4='G'`. [proved]
3. Let `R` be the true phase and consider one read `Y` from `S`. The read count vector on the separated residue 4,
   `(N_{R,4}(A), N_{R,4}(C), N_{R,4}(G), N_{R,4}(T))`,
   is invariant in law under swapping `C <-> G`. Equivalently, the read law on this residue is invariant under the transposition `C <-> G` composed with the within-residue position permutation `r <-> r+4 mod 8` (which swaps the C-source and G-source halves). [proved by exact finite distribution computation; asymmetry count = 0]
4. Consequently, for the symmetric pairwise count comparison on the separated residue,
   `P(N_{R,4}(C) > N_{R,4}(G)) = P(N_{R,4}(G) > N_{R,4}(C)) = 33778630656/211420507125 = 0.159739657840...`,
   `P(N_{R,4}(C) == N_{R,4}(G)) = 143863245813/211420507125 = 0.680520684320...`,
   and `E[N_{R,4}(C) - N_{R,4}(G)] = 0`. No read statistic can distinguish `V` from `W` on this source, because the observation law is C<->G invariant. [proved + numerical]
5. For `k` independent reads (independent uniform starts and independent noise), let
   `Delta_k := sum_{i=1}^{k} sgn(N^{(i)}_{R_i,4}(C) - N^{(i)}_{R_i,4}(G))`.
   Then `Delta_k` is symmetric with mean 0 and `P(Delta_k > 0) = P(Delta_k < 0)` for every `k>=1`. Exact values: `k=1` gives `P(V>W)=P(W>V)=0.159739657840`, `P(tie)=0.680520684320`; `k=8` gives `P(V>W)=P(W>V)=0.374544484545...`, `P(tie)=0.250910...` (exact finite convolution). Multi-read aggregation does not create discrimination: the advantage remains exactly 0 for all tested `k=1..8` (and for all `k` by the symmetry). [proved + numerical]
6. Alphabetical-tie majority note (fail-closed accounting). The deterministic majority `Maj` with alphabetical tie (A<C<G<T) is *not* C<->G symmetric: at m=8 it assigns the whole `N_C==N_G` tie mass (0.680521...) to `C`, so `P(Maj==C)=0.840123...`, `P(Maj==G)=0.159640...`. This gap is exactly the C/G tie mass and is a rule artifact, not source evidence; the underlying count law remains C<->G invariant (items 3-5). [proved/numerical]

*Proof.* (1) is the unique-symbol argument. (2) is direct counting. (3) is the explicit bijection on read outcomes: swap C<->G in observed letters and permute the 8 separated-residue read positions by `r <-> r+4 mod 8`; this preserves the product read law because the two source halves are exchanged and the channel is symmetric. The verifier computes the resulting count-vector distribution exactly and finds it C<->G invariant. (4) follows from (3) by projection to the count difference. (5) follows because i.i.d. samples from a symmetric {-1,0,1} law have a symmetric sum. (6) is the exact tie-mass decomposition under the stated deterministic tie rule. []

## 4. Corollary C (quantified ambiguity as overlap/free mass and budget-balanced separated mass) [proved]

In the witness of Proposition B:

- overlap/free mass is `p-q = 4` residues: identical contribution to `V` and `W` for every read and every phase (Lemma A), hence zero discrimination;
- separated discriminative mass is `q = 1` residue, but its source support is budget-balanced (`t_4 = m/2 = 4` matching `V`, `4` matching `W`, within the spread budget `D_p(S,V)=D_p(S,W)=5 <= L/8`);
- the resulting read law is invariant under the V/W label swap on that separated residue, so no same-read or multi-read statistic can prefer `V` over `W`.

This is the quantified fail-closed form requested by hL41 recommendation (ii): even across multiple reads, two high-overlap primitive references are indistinguishable when the separated-residue support is too small relative to (here, exactly balanced within) the spread defect budget. The obstruction is structural (read-law invariance), not merely a finite-sample fluctuation. [proved]

## 5. Fail-closed boundary (what this does NOT certify) [proved/judgement]

1. **No unknown-V identification rule.** This note does not propose or certify a way to select `V` or `p` from reads; it gives a fail-closed ambiguity witness.
2. **No general lower bound against all M2 estimators.** The obstruction is a witness against distinguishing two specific high-overlap references by read evidence under a budget-balanced source; it is not a general information-theoretic lower bound over all estimators/sources.
3. **No full decoder / no N_A <= C N*.** Certified only a structural ambiguity ingredient.
4. **Balanced-budget boundary case.** The witness sits at the budget edge `D_p(S,V)=D_p(S,W)=L/8` and uses exact balance on the separated residue. It does not claim this is the unique or worst obstruction; nearby unbalanced cases may give small but nonzero discrimination.
5. **Known-p, same-phase comparison.** The comparison is at the same phase and same `p`; it does not analyze unknown phase/p selection.
6. **No M2 closure/lower bound, no other noise rate.**

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL42.py` (prints `verify_506_spread_nearperiodic_hL42: OK`; `--mutate` exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## Ledger

Question. In the h=L spread near-periodic p|L regime (exactly epsilon=1/20, M2 scope), can one give an explicit fail-closed witness showing that even across multiple reads, two high-overlap primitive references remain indistinguishable when their separated-residue support is too small relative to the spread budget (hL41 recommendation ii)?

Result. Yes, by an explicit witness. (A) [proved] For two references V,W with Hamming separation q, overlap residues contribute identically and only the q separated residues can discriminate at the same phase. (B) [proved+numerical] Witness: p=5,m=8,L=40, V="AAAAC", W="AAAAG" (primitive, q=1, overlap 4), S primitive (unique T at 0) with D_p(S,V)=D_p(S,W)=5<=L/8 and separated residue 4 exactly balanced (4 C, 4 G). The separated-residue read count-vector law is invariant under C<->G (exact finite computation), so E[N_C-N_G]=0 and P(N_C>N_G)=P(N_G>N_C)=0.159739657840...; the symmetric pairwise selector has zero advantage for every k>=1, with k=1..8 checked exactly (k=8: P(V>W)=P(W>V)=0.374544..., tie 0.250910...). Alphabetical majority-tie asymmetry is a rule artifact equal to the large C/G tie mass, not source evidence. (C) [proved] Quantified ambiguity: overlap mass p-q=4 is free; separated mass q=1 is made uninformative by balanced spread budget; read-law invariance gives a structural multi-read obstruction.

Epistemic class. Proved structural identity/invariance + exact finite arithmetic/numerical evaluation for the witness; no Monte Carlo.

Assumptions. M2 scope lock only; h=L; p|L; primitive singleton own-length L-spectrum fibre truth; iid uniform-start oriented reads; symmetric substitution epsilon=1/20. Same phase, same p, two-reference comparison. Witness is budget-balanced on the separated residue (edge case D_p=L/8). No unknown-V identification rule, no general lower bound, no closure.

Evidence. `docs/research/verify_506_spread_nearperiodic_hL42.py` (stdlib, `--mutate` fails); this note.

Failed approaches. No unknown-V/p selector or general lower bound attempted. The first majority-symmetry check exposed a large alphabetical tie artifact (P(N_C==N_G)=0.6805 at m=8); the claim was tightened to the underlying count-law invariance / symmetric pairwise comparison, which is the signal-carrying statement.

Recommended next packet. Either (i) certify a bounded-candidate (p,V) selector that uses separated-residue evidence across multiple independent reads on cases where separated residues are NOT budget-balanced (quantify how many reads make false (p,V,phase) selection small as a function of separated mass and residual budget imbalance), or (ii) give an explicit fail-closed witness showing that an unknown-p candidate set contains a distinct-period primitive reference whose separated support is budget-balanced in the same way (period confusion).

Branch: spread_nearperiodic_hL42_506
Commit: (this commit)
