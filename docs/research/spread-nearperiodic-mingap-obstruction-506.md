# h=L spread near-periodic: min-gap (nearest marked-neighbor) obstruction (#506, M2)

Status: research note; not audited; not Lean-checked. 2026-12-31, written
against `origin/optimal-noisy` at `8915e1e12`. It builds on
[spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md)
(audited PASS with repairs R-SPCA-1..R-SPCA-4),
[spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md),
[spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md),
and the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No leaf label
is changed and milestone 2 is not claimed.

Scope lock: exactly `epsilon = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output. No other noise rates.

Labels: **[proved]** (proved here / direct finite-exact check), **[numerical]**
(exact arithmetic on stated instances), **[judgement]** (interpretation), **[open]**.

## Question

For `h = L` spread near-periodic (near-constant, few defects) words, is the
natural nearest marked-neighbor (minimum circular gap) statistic a cheap
`O(L)`-per-read alternative to all-lag correlation? Give an explicit
obstruction/certificate boundary.

## Setup

`L = h >= 5`, circular word `S` over DNA alphabet of size 4 with background
letter `a`, defect set `P = {x : S_x != a}`, `f = |P|`. Read
`Y_j = S_{R+j}` with iid symmetric substitution, `epsilon = 1/20`. Mark
`z_j = [Y_j != a]`, `p_bg = P(z_j=1 | bg) = 1/20`,
`p_def = P(z_j=1 | def) = 59/60`. [proved: channel constants as in the
correlation note.]

Let `pos(1) < ... < pos(Z)` be the marked positions of `z` (circularly). Define
the circular gap multiset and min-gap

```
G(z)   = {(pos(i+1)-pos(i)) mod L : i=1,...,Z}   (convention G(z)={L} if Z<=1),
g_min(z) = min G(z) in {1,...,L}.
```

Also let `A_d(z) = sum_{j in Z_L} z_j z_{j+d}` be the number of marked pairs at
cyclic distance `d` (so `A_1(z)` counts adjacent marked pairs and
`g_min(z) <= 1 iff A_1(z) >= 1`).

Two-defect unique-lag family (as in the h=L note): for odd `L>=5` and
`d0 in {2,...,L-2}`,
`P_{L,d0}={0,d0}`, `S_{L,d0}(0)=S_{L,d0}(d0)=b!=a`, else `a`. The family is
non-adjacent when `d0 notin {1,L-1}`; the two defects are adjacent when
`d0 in {1,L-1}`.

## 1. The min-gap statistic is O(L) and noiselessly correct [proved]

**Lemma 1 (cost and noiseless identity).** [proved; verifier [A],[B]]

`g_min(z)` is computable by one pass over the read (`O(L)` word-RAM work, `O(1)`
extra words beyond the mark scan). For a noiseless read from `S_{L,d0}`
(`z_0=z_{d0}=1`, others `0`),

```
g_min(z) = min(d0, L-d0).
```

Thus in the noiseless channel the min-gap is an exact `O(L)` certificate of the
undirected defect lag `d0` for the two-defect family.

*Proof.* A single scan records the first/previous marked position and the
running minimum cyclic gap. In the noiseless two-defect case the only two marks
are at distance `d0` and `L-d0`.  ∎

## 2. Noise-floor obstruction (adjacency count is d0-blind) [proved]

**Lemma 2 (adjacency expectation formula).** [proved; verifier [C],[D]]

Let `A_1(z) = sum_{j in Z_L} z_j z_{j+1}`. For any circular word with defect
set of size `f` and `q_j = P(z_j=1 | S_j) in {p_bg,p_def}`,
`E[A_1] = sum_{j in Z_L} q_j q_{j+1}`. In particular:

- Null (`f=0`): `E[A_1 | a^L] = L * p_bg^2 = L/400`.
- Two-defect non-adjacent (`P={0,d0}`, `d0 notin {1,L-1}`):
  `E[A_1 | S_{L,d0}] = (L-4) * p_bg^2 + 4 * p_bg * p_def = L/400 + 14/75`.
- Two-defect adjacent (`d0 in {1,L-1}`):
  `E[A_1 | S_{L,d0}] = (L-3) * p_bg^2 + 2 * p_bg * p_def + p_def^2`.

The non-adjacent defect-minus-null shift is

```
E[A_1 | S_{L,d0}] - E[A_1 | a^L] = 4 * p_bg * (p_def - p_bg) = 14/75,
```

which is a constant independent of `L` and independent of `d0`.

*Proof.* Conditional on the genome, marks are independent across positions, so
`E[z_j z_{j+1}] = q_j q_{j+1}` and linearity gives the sum. In the non-adjacent
case exactly four cyclic adjacencies touch a defect and the other `L-4` are
background-background; the adjacent case has two defect-background and one
defect-defect adjacency. The difference is
`4*p_bg*p_def - 4*p_bg^2 = 4*p_bg*(p_def-p_bg) = 4*(1/20)*(14/15)=14/75`.  ∎

**Corollary 2a (d0-independence obstruction).** [proved; verifier [E]]

For fixed `L`, every non-adjacent two-defect lag `d0 in {2,...,L-2}` gives the
same adjacency expectation `L/400 + 14/75`. Therefore the adjacency count `A_1`
(and the nearest-neighbor/min-gap event `g_min <= 1 = [A_1>=1]`, which is
driven by this same adjacency floor) carries no `d0`-dependent expectation
signal at all: it cannot distinguish different non-adjacent defect lags `d0`,
only a constant family-vs-null shift. [proved at the `A_1` expectation level;
min-gap probabilities are witnessed by exhaustive small-L enumeration in Lemma
3.]

## 3. Noise-floor scale and finite witness [proved / numerical]

**Lemma 3 (noise floor).** [proved; verifier [D],[F]]

Under the null word, `E[A_1]=L/400`. Thus at `L=400` the null read has expected
one adjacent marked pair from noise alone; at `L=4000` it has expected ten.
The non-adjacent defect shift is `14/75 ~= 0.1867` for every such `d0`, so the
defect-vs-null shift in `A_1` is `O(1)` while the null floor is `Theta(L)`.

Exhaustive channel enumeration (`L in {5,...,9}`, all `2^L` mark vectors,
exact `Fraction` probabilities) confirms the formulas above and witnesses the
noise floor. For `L=9`, the null has
`P(g_min<=1)=5446018289/256000000000 ~= 0.02127`, while non-adjacent
two-defect words are `d0=2: 113206779043/768000000000 ~= 0.14740`,
`d0=3: 47773510881/256000000000 ~= 0.18662`,
`d0=4: 425659633129/2304000000000 ~= 0.18475` (same noise-floor order; small
differences come from the fixed two-defect positions in this small-`L` witness,
not from a usable `d0`-identification signal). In contrast the noiseless
min-gap would separate `d0=2,3,4` as `2,3,4`. [proved finite witness]

## 4. Boundary statement

The min-gap is a natural `O(L)`-per-read statistic and is exact in the
noiseless two-defect case (Lemma 1). Under the `epsilon=1/20` channel it is
obstructed as a distinguisher of defect lag: noise creates a `Theta(L)` adjacent
marked-pair floor, while the defect contribution to adjacency is constant and
independent of the non-adjacent lag `d0` (Lemma 2, Corollary 2a). This sharpens
the h=L obstruction by exhibiting a concrete cheap statistic whose failure mode
is explicit: min-gap/adjacency sees noise-noise contacts, not the defect
distance. It does not rule out other non-quadratic `O(L)` statistics, does not
give an all-lag certifier, and does not close milestone 2. [judgement]

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_mingap_obstruction.py`
  (stdlib-only; exact `Fraction` arithmetic and exhaustive small-channel
  enumeration; prints
  `verify_506_spread_nearperiodic_mingap_obstruction: OK`; `--mutate` flips one
  assertion and exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md)
- [spread-nearperiodic-correlation-506-audit.md](spread-nearperiodic-correlation-506-audit.md)
- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md)
- [spreadnearperiodic4-sparsepair-506.md](spreadnearperiodic4-sparsepair-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
