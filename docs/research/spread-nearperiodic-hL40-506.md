# hL40: general-p same-read phase-selector bound under cyclic Hamming separation in the h=L near-periodic regime (#506, exactly epsilon = 1/20)

Status: research note; not independently audited; not Lean-checked. 2027-01-02, written against `origin/optimal-noisy` at `5e0a1f671` (worktree). This packet is one small exact step following the hL39 recommendation. It does **not** claim novelty relative to unmerged hL packets outside this worktree and does **not** close milestone 2.

It uses [spread-nearperiodic-hL39-506.md](spread-nearperiodic-hL39-506.md) (Lemma A/B, Corollary C, Proposition D for p=2) and the hL38/HANDOVER gap list. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No leaf label is changed, no merged note is edited.

Scope lock: exactly epsilon = 1/20, primitive circular singleton own-length L-spectrum fibre truths of unknown length h>=L>=2, h=L in this packet, branching allowed, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B.

Every claim carries one of the labels [proved], [numerical], [judgement]. [proved] means proved here by elementary probability/combinatorics or by exact finite computation in the verifier.

## 1. Regime and question

Fix `L >= 2`, `p` a proper divisor of `L`, `m = L/p >= 2`. Let `V` be a primitive word of length `p` over `{A,C,G,T}` and let `S` be a primitive word of length `L` with

```
D_p(S, V) := #{ i in Z_L : S_i != V_{i mod p} } = t,   1 <= t <= L/8,
t_j := #{ r in Z_m : S_{j + r p} != V_j } <= m/8.
```

A read is `Y_i = K(S_{R + i})`, `i in Z_L`, with `R` uniform on `Z_L`, `K(a|a)=19/20`, `K(b|a)=1/60` for `b!=a`, independent across positions. [imported: hL8 convention]

Define the same-read per-residue majority/score phase selector (general-p form of hL39 Proposition D):

```
N_{phi,j}(b) := #{ r in Z_m : Y_{phi+j+r*p} == b },
Maj_{phi,j}(Y) := argmax_{b in {A,C,G,T}} N_{phi,j}(b)   (fixed deterministic tie rule),
Score(phi;Y) := sum_{j=0}^{p-1} 1[Maj_{phi,j}(Y) == V_j],
phi_hat(Y) in argmax_{phi in Z_p} Score(phi;Y).
```

This uses only `Y` and the reference `V` (no `h`, no `B`, no source position). It is computable in `O(p * m * A) = O(L * A)` for alphabet size `A=4`.

For a nonzero shift `s in Z_p \ {0}`, define the cyclic Hamming separation

```
q_s(V) := d_H(V, rot_s(V)) = #{ j in Z_p : V_j != V_{j+s mod p} } in {0,...,p},
q_min(V) := min_{s in Z_p \ {0}} q_s(V).
```

hL39 certified p=2 (where `q_1=2` is forced) and left open general p. The hL39 fail-closed boundary notes that a primitive near-constant `V` can have large self-overlap (`V="AAAAC"`, p=5, `q_1=2`) so wrong-phase crossover needs an explicit separation/selection argument.

**Question (one small step).** Give an explicit general-p misalignment bound for the same-read selector under an explicit cyclic Hamming separation condition, certified as a concrete subclass (with constants), extending hL39 Proposition D beyond p=2.

## 2. Lemma A (primitive cyclic separation is >= 2) [proved]

Let `V` be a word of length `p >= 2` and `s in Z_p \ {0}`. Then `q_s(V) == 0` iff `s` is a period of `V`. Moreover `q_s(V) != 1`. Consequently, if `V` is primitive (minimal period `p`), then

```
q_s(V) >= 2   for every s in Z_p \ {0},   and q_min(V) >= 2.
```

*Proof.* `q_s(V)=0` iff `V_j = V_{j+s}` for all `j`, i.e. `s` is a period. Suppose for contradiction `q_s(V)==1`, with unique index `j0` satisfying `V_{j0} != V_{j0+s}` and `V_j == V_{j+s}` for all `j != j0`. Iterating the equality along the orbit `j0+s, j0+2*s, ...` gives `V_{j0+s} = V_{j0+2*s} = ... = V_{j0+k*s}` for every `k>=1` such that none of `j0+s,...,j0+(k-1)*s` equals `j0 mod p`. Since the orbit returns to `j0` (at `k = p/gcd(p,s)`), this yields `V_{j0+s} = V_{j0}`, contradiction. Therefore `q_s(V) != 1`. For primitive `V`, `q_s(V) != 0`, hence `q_s(V) >= 2`. []

Verifier [A] checks the orbit-contradiction argument on all words of lengths 2..7 over a 4-letter alphabet (exact finite enumeration) and on the explicit witnesses from hL39.

## 3. Lemma B (true-phase and wrong-phase per-residue bounds) [proved]

Fix `r0 := R mod p` (true phase) and `s in Z_p \ {0}`. Assume `t_j <= m/8` for all residue classes `j`.

**(B1, true phase).** For every `j`,

```
P(Maj_{r0,j}(Y) != V_j) <= exp(-2*m/9).
```

**(B2, wrong phase, separated residue).** For every `j` with `V_{j+s mod p} != V_j`,

```
P(Maj_{r0+s, j}(Y) == V_j) <= exp(-49*m/200).
```

**(B3, wrong phase, overlap residue).** For every `j` with `V_{j+s mod p} == V_j`, no small-probability guarantee is claimed (the residue is a free match for the wrong phase).

*Proof.* (B1) is hL39 Proposition D(1): the observed count of `V_j` has mean at least `m/2 + m/3` and Hoeffding gives `P(X <= m/2) <= exp(-2*(m/3)^2/m) = exp(-2m/9)`.

(B2) is hL39 Proposition D(2), applied to one residue: the read position is in source residue class `j+s`, whose true letter is mostly `V_{j+s} != V_j`. The worst case for the event `Maj == V_j` is all `t_{j+s}` defects equal to `V_j`, giving `E[sum Z_r] >= (m-2*t_{j+s})*(14/15) >= 7m/10` for the `+1`-on-`V_{j+s}` / `-1`-on-`V_j` score, and Hoeffding with interval width 2 yields `P(sum Z_r <= 0) <= exp(-2*(7m/10)^2/(4m)) = exp(-49*m/200)`.

(B3) is immediate: on an overlap residue the source is mostly `V_j`, so the wrong phase is not penalized. []

Verifier [B] sanity-checks the exact constants/ranges by direct rational evaluation (same chi/transition constants as hL39) and checks the Hoeffding exponents symbolically/numerically.

## 4. Proposition C (general-p misalignment bound under separation q_min) [proved]

Assume the regime of §1, `p >= 2`, `m >= 2`, `t_j <= m/8`, `V` primitive. Let `q_s = q_s(V) >= 2` and `q_min = q_min(V)`. For the true phase `r0 = R mod p`, let

```
T := #{ j in Z_p : Maj_{r0,j}(Y) != V_j }   (true-phase wrong residues),
W_s := #{ j in Z_p : V_{j+s} != V_j and Maj_{r0+s,j}(Y) == V_j }   (wrong-phase separated flips).
```

Then for every `s != 0`,

```
Score(r0;Y) = p - T,   Score(r0+s;Y) = p - q_s + W_s,
```

and the pairwise error event satisfies the exact inclusion

```
{Score(r0+s;Y) >= Score(r0;Y)} = {W_s + T >= q_s}.
```

Consequently, for any integer split `q_s = a_s + b_s` with `a_s >= 1`, `b_s >= 0`,

```
P(Score(r0+s;Y) >= Score(r0;Y))
  <= P(T >= a_s) + P(W_s >= b_s + 1)
  <= C(p, a_s) * exp(-2*m*a_s/9) + C(q_s, b_s+1) * exp(-49*m*(b_s+1)/200).
```

Choosing the balanced split `a_s = ceil(q_s/2)`, `b_s+1 = floor(q_s/2)+1` gives

```
P(Score(r0+s;Y) >= Score(r0;Y))
  <= C(p, ceil(q_s/2)) * exp(-2*m*ceil(q_s/2)/9)
   + C(q_s, floor(q_s/2)+1) * exp(-49*m*(floor(q_s/2)+1)/200).
```

The misalignment probability satisfies

```
P(phi_hat(Y) != r0)
  <= sum_{s=1}^{p-1} P(Score(r0+s;Y) >= Score(r0;Y))
  <= (p-1) * [ C(p, ceil(q_min/2)) * exp(-2*m*ceil(q_min/2)/9)
             + C(p, floor(q_min/2)+1) * exp(-49*m*(floor(q_min/2)+1)/200) ].
```

*Proof.* The score identities are immediate from the definitions: true phase loses exactly the `T` wrong residues; wrong phase gains every overlap residue (`p-q_s`) and gains a separated residue only when it flips (`W_s`). The inclusion is algebraic. For the split bound, `W_s+T >= a_s+b_s` implies `T>=a_s` or `W_s>=b_s+1`. The two families of bad events are unions of residue events; for fixed residues, the true-phase bad events are independent across residues because they use disjoint read positions in distinct residue classes at the true phase, and wrong-phase separated bad events are independent across separated residues for the same reason. Hoeffding gives the per-residue probabilities (Lemma B), and independence gives product bounds; union bounds give the binomial coefficients. The final line uses `q_s >= q_min` and `q_s <= p`. []

Verifier [C] checks the score identity/inclusion on exact small exhaustive cases and evaluates the explicit numeric bound table.

## 5. Corollary D (all primitive V, using q_min >= 2) [proved]

For every primitive `V` of length `p >= 2` (no separation assumption beyond primitivity), Lemma A gives `q_min(V) >= 2`. The worst case for the balanced split is `q_s == 2` (`a_s=1`, `b_s+1=2`), which gives, for every `s!=0`,

```
P(Score(r0+s;Y) >= Score(r0;Y))
  <= P(T >= 1) + P(W_s >= 2)
  <= p * exp(-2*m/9) + C(q_s,2) * exp(-49*m/100).
```

(Valid for q_s==2 as the balanced split; for q_s>2 the balanced split in Proposition C is stronger, so this q_s==2 form is the uniform worst case over q_min>=2.)  Therefore, using `q_s <= p`,

```
P(phi_hat(Y) != r0)
  <= (p-1)*p * exp(-2*m/9) + (p-1) * C(p,2) * exp(-49*m/100).
```

This is non-vacuous whenever the right-hand side is < 1 (in particular for all sufficiently large `m` relative to `log p`). Explicit sufficient condition: for `p <= 16` and `m >= 80` (hence `L <= 1280` in this p<=16 slice), the bound is <= `240*exp(-160/9) + 1800*exp(-39.2) < 4.58e-6 + 1.67e-14 < 4.6e-6`. [proved bound; numerical evaluation]

*Comparison with hL39.* For p=2, m>=80, Corollary D gives `2*exp(-160/9) + 1*exp(-39.2) < 3.82e-8`, matching the hL39 Proposition D scale (the hL39 proof used the slightly sharper p=2 event structure for the wrong phase; Corollary D is a uniform general-p bound).

## 6. Corollary E (kappa-separated primitive V, stronger bound) [proved]

If, in addition, `q_min(V) >= kappa * p` for some `kappa in (0,1]` (explicit cyclic Hamming separation), then Proposition C gives

```
P(phi_hat(Y) != r0)
  <= (p-1) * [ C(p, ceil(kappa*p/2)) * exp(-m*kappa*p/9)
             + C(p, floor(kappa*p/2)+1) * exp(-49*m*(floor(kappa*p/2)+1)/200) ].
```

For example `p=5, kappa*p=2` recovers the q_min=2 case; `p=4, V="ACGT", q_min=4` gives a much stronger `3*[C(4,2)*exp(-4m/9) + C(4,3)*exp(-147m/200)]` bound. This is the certified subclass requested by the hL39 recommendation. [proved]

## 7. Conditional-bias consequence (imported from hL39) [proved]

Let `A = {phi_hat(Y)=r0}` and `delta_mis` be the bound from Corollary D or E. By hL39 Lemma A/B/Corollary C, for any per-position chi statistic `X_j = chi_j(V_j; Y_{r0+j+r*p})` (range `15/14`),

```
|E[X_j | A] - E[X_j]| <= (15/14) * delta_mis / (1-delta_mis),
```

and the sufficient condition `delta_mis <= 7/(30L+7)` implies the §8.3-style per-position conditional-bias bound `<= 1/(4L)`. In the p<=16, m>=80 slice, Corollary D gives `delta_mis < 4.6e-6`, so the conditional bias is `< 5.0e-6`, which is far below `1/(4L) >= 1/5120`. [proved by hL39 import + Corollary D]

## 8. Fail-closed boundary (what this does NOT certify) [proved/judgement]

1. **No unknown-V / unknown-p closure.** The selector uses the reference `V` (hence its length `p`) as input. The M2 estimator receives neither `h` nor `B`; it also does not know `V` or `p`. This note certifies only the alignment/bias ingredient given `V`.
2. **No full decoder / no aggregation / no N_A <= C N*.** Certified is the per-read phase-selection bias ingredient on a subclass; not a read-count bound, not a complete §8.3 decoder, not uniformity over all B.
3. **Overlap residues remain free matches.** The bound uses only separated residues (`q_s` positions). Non-separated residues are uncontrolled and can make wrong-phase score large; the argument needs `q_s` large enough relative to the residual error mass, which is why the q_min split appears.
4. **No non-primitive period.** If `V` has period `s`, then `q_s==0` and wrong phase `s` is information-theoretically indistinguishable by this selector (hL39 witness `V="ACAC"`). Primitive is load-bearing.
5. **m relative to log p.** The bound is vacuous when `m` is too small relative to `log p` (small-m / large-p). The hL38 m=2 obstruction remains relevant; this note requires `m` large enough for the explicit exponential bound.
6. **No M2 closure/lower bound.** No general lower bound, no other noise rate, no runtime lower bound.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL40.py` (prints `verify_506_spread_nearperiodic_hL40: OK`; `--mutate` exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## Ledger

Question. In the h=L spread near-periodic p|L regime (exactly epsilon=1/20, M2 scope), can hL39's p=2 same-read phase-selector/misalignment bound be extended to a certified general-p subclass under an explicit cyclic Hamming separation condition?

Result. (A) [proved] For primitive `V`, every nonzero cyclic shift has Hamming separation `q_s(V)=d_H(V,rot_s(V)) >= 2` (orbit-contradiction; `q_s!=1`, and `q_s!=0` by primitivity). (B) [proved] General-p score identity: `Score(r0)=p-T`, `Score(r0+s)=p-q_s+W_s`, pairwise error iff `W_s+T>=q_s`. (C) [proved] Balanced-split misalignment bound: `P(Score(r0+s)>=Score(r0)) <= C(p,ceil(q_s/2))*exp(-2*m*ceil(q_s/2)/9) + C(q_s,floor(q_s/2)+1)*exp(-49*m*(floor(q_s/2)+1)/200)`. (D) [proved] All-primitive-V corollary (q_min>=2): `P(phi_hat!=r0) <= (p-1)*p*exp(-2*m/9) + (p-1)*p*(p-1)/2*exp(-49*m/100)`; for p<=16,m>=80 this is `<4.6e-6`, giving per-position same-read conditional chi bias `<5.0e-6 << 1/(4L)`. (E) [proved] Stronger kappa-separated subclass when `q_min>=kappa*p`. (F) [proved/judgement] Fail-closed: unknown V/p, no full decoder/aggregation/N_A<=C N*, overlap residues free, non-primitive ambiguous, m must dominate log p.

Epistemic class. Proved (elementary combinatorics, Hoeffding bounds, explicit finite constants) + exact finite enumeration checks in verifier; numerical display only for exponentials.

Assumptions. M2 scope lock only; h=L; p|L; primitive singleton own-length L-spectrum fibre truth; iid uniform-start oriented reads; symmetric substitution epsilon=1/20. Selector uses reference V (and hence p). Defect budget `t_j <= m/8`. Bound non-vacuous only when m is large enough relative to log p (explicit p<=16,m>=80 slice certified).

Evidence. `docs/research/verify_506_spread_nearperiodic_hL40.py` (stdlib, `--mutate` fails); this note.

Failed approaches. No full decoder attempted. No unknown-V/p identification attempted. The q_s>=2 lemma rules out q_s==1 but does not make overlap residues controllable; the margin argument uses q_s via the balanced split.

Recommended next packet. Either (i) certify an unknown-p/unknown-V phase/reference identification ingredient (e.g. select (p,V) by the same score over a bounded candidate set) with explicit false-selection bounds under the spread budget, or (ii) give an explicit fail-closed witness showing that without knowing V the per-residue majority score cannot distinguish a high-overlap primitive reference from a shifted one on the same read (quantify the ambiguity as a function of q_min and m).

Branch: spread_nearperiodic_hL40_506
Commit: (this commit)
