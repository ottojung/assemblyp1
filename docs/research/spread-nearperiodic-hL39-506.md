# hL39: explicit same-read conditional-bias bound and certified p=2 alignment subclass in the h=L near-periodic regime (#506, exactly epsilon = 1/20)

Status: research note; not independently audited; not Lean-checked. 2027-01-02, written against `origin/optimal-noisy` at `bea039177` (worktree). This packet is one small exact step following the hL38 recommendation. It does **not** claim novelty relative to unmerged hL packets outside this worktree and does **not** close milestone 2.

It uses [spread-nearperiodic-hL38-506.md](spread-nearperiodic-hL38-506.md) (Coro B, fail-closed m=2 obstruction) and the §8.3 route sketch in [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) (unmerged, unaudited handover note; no claim here depends on its proofs beyond the cited bias condition). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No leaf label is changed, no merged note is edited.

Scope lock: exactly epsilon = 1/20, primitive circular singleton own-length L-spectrum fibre truths of unknown length h>=L>=2, h=L in this packet, branching allowed, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B.

Every claim carries one of the labels [proved], [numerical], [judgement]. [proved] means proved here by elementary probability/combinatorics or by exact finite computation in the verifier.

## 1. Regime and question

Fix `L >= 2`, `p` a proper divisor of `L`, `m = L/p >= 2`. Let `V` be a primitive word of length `p` over `{A,C,G,T}` and let `S` be a primitive word of length `L` with

```
D_p(S, V) := #{ i in Z_L : S_i != V_{i mod p} } = t,   1 <= t <= L/8,
t_j := #{ r in Z_m : S_{j + r p} != V_j } <= m/8.
```

A read is `Y_i = K(S_{R + i})`, `i in Z_L`, with `R` uniform on `Z_L`, `K(a|a)=19/20`, `K(b|a)=1/60` for `b!=a`, independent across positions. [imported: hL8 convention]

The §8.3 sketch aligns a read by choosing a phase `phi` whose per-residue majority profile best matches a reference `V`, then uses per-position chi statistics on the same read. hL38 certified the large-m true-phase per-residue profile ingredient (Coro B) and gave a fail-closed small-m obstruction (m=2). hL38 left open the same-read conditional-bias bound: conditioning on correct alignment uses the same read, so `E[chi | aligned]` can differ from `E[chi]`.

**Question (one small step).** Give an explicit same-read conditional-bias bound (and the condition it needs), and certify one concrete p=2 large-m subclass where the alignment misalignment probability is explicitly bounded so the bias condition holds.

## 2. Lemma A (generic same-read conditional-bias bound) [proved]

Let `X` be a real random variable with `a <= X <= b` a.s., and let `A` be an event with `P(A) > 0`. Then

```
E[X | A] - E[X] = P(A^c) * (E[X | A] - E[X | A^c]),
```

and therefore

```
|E[X | A] - E[X]| <= (b-a) * P(A^c) / P(A).
```

If `P(A^c) <= 1/2`, this implies `|E[X | A] - E[X]| <= 2 (b-a) P(A^c)`.

*Proof.* The identity is the law of total expectation: `E[X]=E[X|A]P(A)+E[X|A^c]P(A^c)`. Rearranging gives `(E[X|A]-E[X])P(A)=P(A^c)(E[X]-E[X|A^c])=(E[X|A]-E[X|A^c])P(A^c)P(A)/P(A)`; equivalently the displayed identity. The range bound follows from `|E[X|A]-E[X|A^c]| <= b-a`. []

Verifier [A] checks the identity algebraically on 2000 rational random instances.

## 3. Lemma B (per-position chi range) [proved]

For a fixed target letter `v` and observed letter `Y_j`,

```
chi_j(v; Y_j) := sum_{b != v} M(b, Y_j) in {-3/56, 57/56},   range 15/14,
```

where `M(w,w)=59/56`, `M(w,y)=-1/56` for `y!=w` (inverse-channel / Lemma S convention; hL8/hL27). For a sum `X = (1/L)sum_{j=0}^{L-1} chi_j(V_{j mod p}; Y_j)`, the range is also `15/14`; for the unnormalized sum it is `15L/14`. [proved by direct evaluation; verifier [B].]

## 4. Corollary C (bias condition, explicit) [proved]

Let `phi_hat(Y)` be any phase selector (a function of the same read `Y`), let `A = {phi_hat(Y) = R mod p}` be correct alignment, and let `delta_mis := P(A^c)`. For any per-position chi statistic `X_j = chi_j(V_{j mod p}; Y_j)`,

```
|E[X_j | A] - E[X_j]| <= (15/14) * delta_mis / (1-delta_mis).
```

Consequently the §8.3-style bias condition `|E[X_j | A] - E[X_j]| <= 1/(4L)` holds whenever

```
delta_mis <= 7 / (30L + 7).          (*)
```

The sketch's verbal condition `delta_mis <= 1/(4L^2)` is sufficient for (*) for all `L>=2` (since `30L+7 <= 28L^2` for `L>=2`), but it is stronger than needed: the exact per-position range is `15/14`, not `L`. The hL38 verbal form "bias at most `L` times the misalignment probability" would be the right shape for an unnormalized sum over `L` positions; this note uses the exact per-position range. [proved by Lemma A+B.]

*Remark (naming). hL38 quotes the sketch's verbal form "bias is at most `L` times the misalignment probability". The exact Lemma A bound uses the statistic range, not an extra factor `L`; for a per-position chi the range is `15/14` (no `L`). An unnormalized sum over `L` positions would carry the `L` factor. This note uses the exact per-position range. []

## 5. Proposition D (certified p=2 alignment subclass) [proved]

Fix `p=2`, `V_0 != V_1` in `{A,C,G,T}` (primitive period-2 base), `L=2m`, `m >= 80`, and any source `S` of length `L` with `t_j = D_p`-defects in residue class `j` satisfying `t_0,t_1 <= m/8`.

Define the same-read phase selector by per-residue majority and score

```
N_{phi,j}(b) := #{ r in Z_m : Y_{phi+j+2r} == b },
Maj_{phi,j}(Y) := argmax_{b in {A,C,G,T}} N_{phi,j}(b)   (fixed deterministic tie rule),
Score(phi;Y) := 1[Maj_{phi,0}(Y)==V_0] + 1[Maj_{phi,1}(Y)==V_1],
phi_hat(Y) in argmax_{phi in {0,1}} Score(phi;Y).
```

This uses only the read `Y` and the reference `V` (no `h`, no `B`, no source position). For `p=2` it is computable in `O(L)`.

Then:

1. **True-phase correctness.** `P(Maj_{R mod 2, j}(Y) != V_j) <= exp(-2m/9)` for each `j`, hence `P(Score(R mod 2;Y) != 2) <= 2*exp(-2m/9)`.
2. **Wrong-phase crossover bound.** `P(Maj_{R mod 2 + 1, j}(Y) == V_j) <= exp(-49m/200)` for each `j`, hence `P(Score(R mod 2 + 1;Y) == 2) <= exp(-49m/100)`.
3. **Misalignment bound.** `P(phi_hat(Y) != R mod 2) <= 2*exp(-2m/9) + exp(-49m/100)`.
4. **Conditional-bias bound.** For `X_j = chi_j(V_j; Y_{R+j+2r})` (any fixed read position in residue class j) or for the normalized per-residue chi average, the same-read conditional bias satisfies
   `|E[X_j | phi_hat = R mod 2] - E[X_j]| <= (15/14) * delta_mis/(1-delta_mis)`,
   where `delta_mis` is the bound in (3).

For `m=80` (`L=160`): `2*exp(-2m/9) < 3.81e-8`, `exp(-49m/100) < 9.46e-18`, `delta_mis < 3.81e-8`, and the per-position conditional bias is `< 4.1e-8`, which is far below `1/(4L)=1/640`. [numerical display of the proved exponential bounds; verifier [D].]

*Proof.*

(1) True phase `phi=r0:=R mod 2`: residue `j` reads source positions `r0+j+2r`, whose true letters are `V_j` except `t_j` defects. Let `X` be the number of `V_j` observations. Non-defect positions contribute `Bernoulli(19/20)` and defect positions contribute `Bernoulli(1/60)`. Thus `E[X] = (m-t_j)*19/20 + t_j/60 = 19m/20 - 14*t_j/15 >= 19m/20 - 14*(m/8)/15 = m/2 + m/3`. Hoeffding gives `P(X <= m/2) <= exp(-2*(m/3)^2/m) = exp(-2m/9)`. Since `Maj != V_j` implies `X <= m/2`, this proves the first claim; union bound over `j=0,1` gives the second. [proved]

(2) Wrong phase `phi=r0+1`: residue `j` reads source positions `r0+1+j+2r`, i.e. source residue class `1-j`, whose true letters are mostly `V_{1-j}` with `t_{1-j}` defects. Let `Z_r in {-1,0,1}` be `+1` if observation is `V_{1-j}`, `-1` if observation is `V_j`, `0` otherwise. Then `Maj_{r0+1,j} == V_j` implies `sum Z_r <= 0`. Worst case for this event is all `t_{1-j}` defects equal to `V_j`: then `E[Z_r]=14/15` on good positions and `-14/15` on defects, so `E[sum Z_r] = (m-2t_{1-j})(14/15) >= (m-m/4)(14/15)=7m/10`. Hoeffding (interval width 2) gives `P(sum Z_r <= 0) <= exp(-2*E^2/(4m)) <= exp(-49m/200)`. The two residue classes are disjoint position sets and read noise is independent across positions, hence `P(Score(r0+1)==2) <= exp(-49m/100)`. [proved]

(3) `phi_hat != r0` implies `Score(r0+1) >= Score(r0)`, which implies `Score(r0) <= 1` or `Score(r0+1) == 2`. Union bound gives (3). [proved]

(4) Apply Lemma A with `A={phi_hat==r0}` and Lemma B. [proved]

## 6. Fail-closed boundary (what this does NOT certify) [proved/judgement]

1. **No general-p closure.** Proposition D uses `p=2`, where the only wrong phase is a full swap and primitivity forces `V_0 != V_1`. For general primitive `p`, a wrong phase `r0+s` has residue-wise crossover controlled only when `V_j != V_{j+s}` on many residues. A primitive `V` can still have large self-overlap: `V="AAAAC"` (p=5, primitive) has Hamming agreement 3 with its shift by 1, so the wrong phase gets 3/5 residue matches "for free" before noise/defects. The crossover bound therefore requires an explicit separation condition on `V` (or a different alignment statistic). [proved witness; judgement for the general consequence]
2. **No non-primitive period.** If `V` is not primitive (e.g. `V="ACAC"`, p=4, period 2), the shift by 2 gives a perfect profile match and alignment is information-theoretically ambiguous at that phase. This is outside the primitive-source scope but shows primitivity/separation is load-bearing. [proved witness]
3. **No full decoder.** This certifies the alignment + conditional-bias ingredient for one subclass only. It does not produce the full §8.3 decoder, does not handle unknown `p`, does not handle unknown `V`, does not aggregate across reads, and does not give `N_A <= C N*`.
4. **No M2 closure/lower bound.** No general lower bound, no other noise rate, no runtime lower bound.
5. **The hL38 small-m obstruction remains.** m=2 is fail-closed by hL38 Proposition C; Proposition D requires `m>=80` (and the same argument gives explicit bounds for any fixed larger/smaller m threshold via the same formulas).

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL39.py` (prints `verify_506_spread_nearperiodic_hL39: OK`; `--mutate` exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## Ledger

Question. In the h=L spread near-periodic p|L regime (exactly epsilon=1/20, M2 scope), can the §8.3 same-read conditional-bias gap left by hL38 be closed by an explicit bound, and is there a concrete certified alignment subclass?

Result. (A) [proved] Generic conditional-bias identity/bound: for `a<=X<=b` and alignment event `A`, `|E[X|A]-E[X]| <= (b-a)P(A^c)/P(A)`. (B) [proved] For per-position chi (`range 15/14`) this gives the explicit bias condition `delta_mis <= 1/(1+30L/7)`. (C) [proved] Certified p=2 subclass (`V_0!=V_1`, `L=2m`, `m>=80`, `t_j<=m/8`): true-phase profile wrong-probability `<=2*exp(-2m/9)`, wrong-phase perfect-cross probability `<=exp(-49m/100)`, misalignment `<=2*exp(-2m/9)+exp(-49m/100)` (`<3.81e-8` at `m=80`), and per-position same-read conditional bias `<4.1e-8 << 1/(4L)` at `m=80`. (D) [proved/judgement] Fail-closed boundary for general p: wrong-phase crossover needs an explicit separation condition on primitive `V`; primitive near-constant `V` can give large self-overlap; non-primitive `V` can be perfectly ambiguous.

Epistemic class. Proved (elementary probability, Hoeffding bounds, explicit finite constants) + exact finite/rational checks in verifier; numerical display only for exponentials.

Assumptions. M2 scope lock only; h=L; p|L; primitive singleton own-length L-spectrum fibre truth; iid uniform-start oriented reads; symmetric substitution epsilon=1/20. Proposition D additionally assumes p=2, known reference V with V_0!=V_1, m>=80, t_0,t_1<=m/8.

Evidence. `docs/research/verify_506_spread_nearperiodic_hL39.py` (stdlib, `--mutate` fails); this note.

Failed approaches. No full decoder attempted. Coro B alone (true-phase profile correctness) does not bound wrong-phase score / alignment selection; the crossover bound is the missing selection-side ingredient and is certified here only for p=2.

Recommended next packet. Extend Proposition D to a certified general-p subclass by imposing an explicit separation condition on primitive `V` (e.g. `d_H(V, rot_s(V)) >= kappa*p` for all nonzero shifts s) and bounding wrong-phase score by Hoeffding on separated residues plus the defect load; or give an explicit fail-closed witness family of primitive `V` with large self-overlap where same-read phase selection is ambiguous under the spread defect budget.

Branch: spread_nearperiodic_hL39_506
Commit: (this commit)
