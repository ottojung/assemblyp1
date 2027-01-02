# h=L spread near-periodic: fixed-lag O(L) placement-free distinguisher for the balanced large-D witness family (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`research/506-s51-spread-nearperiodic-hL6-20270102`). It is one concrete
follow-up step to
[spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md),
[spread-nearperiodic-hL2-506.md](spread-nearperiodic-hL2-506.md) (facts
restated where used),
[spread-nearperiodic-hL3-506.md](spread-nearperiodic-hL3-506.md),
[spread-nearperiodic-hL4-506.md](spread-nearperiodic-hL4-506.md), and
[spread-nearperiodic-hL5-506.md](spread-nearperiodic-hL5-506.md). No merged
note is edited, no leaf label is changed, and milestone 2 is not claimed.

Scope lock (M2): exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rates. No closure claim.

Labels: **[proved]** (proved here / direct finite-exact check),
**[numerical]** (exact arithmetic on stated instances), **[model-boundary]**
(standard cost model / route boundary, not a lower bound), **[open]**.

Companion verifier:
[verify_506_spread_nearperiodic_hL6.py](verify_506_spread_nearperiodic_hL6.py)
(stdlib only; `python3 -I`; exact integer/Fraction comparisons).

## Question

hL5 gave an `O(L)` placement-free histogram gate that recovers background mass
but proved a fail-closed obstruction for histogram-only large-D genome
recovery on the balanced family. Its recommended next packet (i) asked for a
non-histogram `O(L)`-per-read placement-free statistic that distinguishes the
balanced large-D witness family with an explicit finite-sample bound under the
M2 read budget. This note gives that statistic and bound for the explicit hL5
witness family, together with a fail-closed boundary showing that one fixed
lag is not a universal large-D certifier.

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}`, `|Sigma|=q=4`, circular strings of length
`L=h`. A read is `Y_j = S_{R+j}` with `R` uniform on `Z_L`, iid symmetric
substitution `epsilon=1/20`. The estimator receives neither `h` nor `B`.
`D_eff(S)=L-max_a n_a(S)`; large-D balanced family means `D_eff(S)=3L/4`
(histogram `(L/4,L/4,L/4,L/4)`). Named small-defect boundary:
`tau_*(L)=ceil((ln(2.5 L)+ln(8.7 L))/1.255)` (imported, not re-derived).

For a lag `d != 0 mod L`, define the cyclic mismatch count

```
M_d(S) := sum_{j in Z_L} [S_j != S_{j+d}]  in {0,...,L}.
```

This is the lag-`d` component of the all-lag circular mismatch profile
(`M(d)=L-m(d)` in hL2/hL3 notation), but evaluated at one fixed lag.

## 1. Noise separation constants (proved)

**Lemma 1 (pairwise mismatch channel).** [proved]

For two positions read independently through symmetric `q=4` substitution with
`epsilon=1/20`,

```
p_same := P(Y_j != Y_{j+d} | S_j == S_{j+d})     = 29/300,
p_diff := P(Y_j != Y_{j+d} | S_j != S_{j+d})     = 871/900,
gap    := p_diff - p_same                          = 196/225.
```

*Proof.* For equal inputs, equal outputs have probability
`(1-epsilon)^2 + (q-1)(epsilon/(q-1))^2 = (19/20)^2 + 3*(1/60)^2 = 271/300`,
so `p_same=29/300`. For different inputs, equal outputs have probability
`2(1-epsilon)(epsilon/(q-1)) + (q-2)(epsilon/(q-1))^2 = 2*(19/20)*(1/60) + 2*(1/60)^2 = 29/900`,
so `p_diff=871/900`. QED. [proved; verifier `check_noise_constants`.]

## 2. O(L) placement-free fixed-lag statistic (proved)

**Lemma 2 (fixed-lag statistic).** [proved]

For fixed `d` and read `Y in Sigma^L`:

1. `M_d(Y)` is computable by one cyclic pass over `L` positions (one
   comparison and at most one increment per position), cost `O(L)` time and
   `O(1)` extra words beyond the read/counters.
2. `M_d` is placement-free (rotation-invariant): `M_d(rot_r(Y))=M_d(Y)`.
3. It is non-histogram in general: genomes with identical symbol histograms
   can have different `M_d` values.
4. For one noisy read, `E[M_d(Y) | S] = (L-M_d(S)) * p_same + M_d(S) * p_diff
   = L*p_same + M_d(S)*gap`.

*Proof.* (1) is the definition. (2) is the cyclic change of variables
`j' = j+r`. (3) is witnessed by the balanced family below. (4) linearity of
expectation and Lemma 1: each position contributes `p_same` or `p_diff`
according to whether the genome matches at lag `d`. QED. [proved; verifier
`check_placement_free`, `check_not_histogram_only`,
`check_expected_separation`.]

## 3. Certified distinction of the hL5 balanced large-D witness family (proved)

Use the hL5 balanced large-D witness family, generalized to every `L` divisible
by `8`:

```
S1^(L) = (A,C,G,T)^(L/4),           period 4,
S2^(L) = (A,A,C,C,G,G,T,T)^(L/8),   period 8,
S3^(L) = A^(L/4) C^(L/4) G^(L/4) T^(L/4), block.
```

**Proposition 3 (fixed-lag witness distinction).** [proved]

For every `L >= 16` divisible by `8`:

1. `S1^(L),S2^(L),S3^(L)` are balanced large-D: histogram `(L/4,L/4,L/4,L/4)`,
   `D_eff=3L/4 > tau_*(L)`, and pairwise not cyclic rotations.
2. `M_1(S1^(L))=L`, `M_1(S2^(L))=L/2`, `M_1(S3^(L))=4`.
3. The noisy expectations are
   `E[M_1(Y)|S1^(L)] = L*p_diff`,
   `E[M_1(Y)|S2^(L)] = (L/2)*p_same + (L/2)*p_diff`,
   `E[M_1(Y)|S3^(L)] = (L-4)*p_same + 4*p_diff`,
   with pairwise gaps `(L/2)*gap`, `(L/2-4)*gap`, `(L-4)*gap`.
4. Let `Delta_1 := L/2-4` be the closest-pair genome mismatch-count gap
   (`S2` vs `S3`) and `gamma := Delta_1*gap/2 = 49*(L-8)/225`. For `n` iid
   reads and the nearest-mean decision rule on `bar_M_1 = (1/n)sum_t M_1(Y^t)`,
   Hoeffding's inequality gives

```
P_S(wrong among {S1,S2,S3}) <= 6 * exp(-2*n*gamma^2 / L^2),  S in {S1,S2,S3}.
```

   Consequently `n >= L^2 * ln(48/delta) / (2*gamma^2)` suffices for error
   `<= delta` over the three witnesses (union over 3 pairwise tests).

5. Explicit constants at `epsilon=1/20`, `delta=1/8`:
   `L=16, Delta_1=4, gamma=392/225, n>=164`;
   `L=32, Delta_1=12, gamma=392/75, n>=73`;
   `L=64, Delta_1=28, gamma=2744/225, n>=54`;
   `L=256, Delta_1=124, gamma=12152/225, n>=44`.

*Proof.* (1) is direct counting/rotation. (2) is direct: in `S1` every
adjacent symbol differs (period 4 over `A,C,G,T,A,...`), in `S2` exactly the
two boundaries inside each 8-block differ (`A|A,C|C,G|G,T|T` gives 4 mismatches
per 8), in `S3` only the four block boundaries differ. (3) is Lemma 2(4). (4)
for each genome `M_1(Y^t) in [0,L]` are iid; Hoeffding gives
`P(|bar_M_1-E|>=gamma) <= 2exp(-2n gamma^2/L^2)`. The nearest-mean rule among
the three candidates is wrong only if `bar_M_1` is at least half the nearest
pairwise expectation gap away from its true mean; the nearest gap is
`Delta_1*gap=2gamma`, and a union bound over the two relevant pairwise
boundaries (or 3 pairs / 6 one-sided events) yields the stated formula. (5)
is exact evaluation of that formula. QED. [proved; verifier
`check_witness_family_basic`, `check_lag1_profile`,
`check_expected_separation`, `check_finite_sample_bound`,
`check_decision_rule` (Monte Carlo sanity only, not the proof).]

**Interpretation (narrow).** This answers hL5 recommendation (i) on the
explicit hL5 witness family: a non-histogram `O(L)`-per-read placement-free
statistic (`M_1`) separates that family with an explicit finite-sample
Hoeffding bound. The bound is `O(log(1/delta))` for this fixed-shape family
because the closest mismatch-count gap scales linearly with `L`.

## 4. Fail-closed boundary: one fixed lag is not universal (proved)

**Proposition 4 (single-lag non-universality).** [proved]

There exist balanced large-D circular genomes with identical histogram and
identical `M_1` but different full mismatch profiles (hence not
rotation-equivalent in this witness). Explicitly, over `A,C,G,T`, `L=8`:

```
A = AACCGTGT,  profile (M_1,...,M_7) = (6,6,8,8,8,6,6),
B = AACGCTTG,  profile (M_1,...,M_7) = (6,7,8,6,8,7,6).
```

Both have histogram `(2,2,2,2)`, `D_eff=6`, `M_1=6`, and are not rotations,
but `M_2` and `M_4` distinguish them.

*Proof.* Direct finite check. [proved; verifier
`check_single_lag_not_universal`.]

## 5. Route boundary (model-boundary, no closure)

- [proved] `M_d` is `O(L)` per read, placement-free, non-histogram, and
  certifies the hL5 balanced witness family with explicit `n(delta)`.
- [proved] A single fixed lag is not a universal large-D certifier
  (Proposition 4).
- [model-boundary] The full all-lag mismatch profile is `O(L log L)` per read
  by FFT (hL2/hL4 route) and `O(L^2)` directly; a constant number `k` of fixed
  lags is `O(kL)`.
- [open] This does not give a universal large-D genome proposer/certifier for
  all balanced (or all large-D) genomes, does not give a finite-sample
  certificate for arbitrary large-D families under the M2 target, and does not
  decide whether some `O(L)`-per-read placement-free statistic package suffices
  beyond this witness family. The M2 budget comparison `N_A <= C N*(B,L,delta)`
  is not established here (no `N*` lower/upper bound is computed).

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL6.py` (prints
  `verify_506_spread_nearperiodic_hL6: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [spread-nearperiodic-hL2-506.md](spread-nearperiodic-hL2-506.md)
- [spread-nearperiodic-hL3-506.md](spread-nearperiodic-hL3-506.md)
- [spread-nearperiodic-hL4-506.md](spread-nearperiodic-hL4-506.md)
- [spread-nearperiodic-hL5-506.md](spread-nearperiodic-hL5-506.md)
- [spread-nearperiodic-fft-alllag-506.md](spread-nearperiodic-fft-alllag-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Can the hL5 balanced large-D histogram-only obstruction be
addressed by one concrete non-histogram `O(L)`-per-read placement-free
statistic with an explicit finite-sample bound?

**Result:** One concrete step, certified on the explicit witness family (not a
closure). (A) [proved] The fixed-lag cyclic mismatch count
`M_d(Y)=sum_j [Y_j!=Y_{j+d}]` is `O(L)`, placement-free, and non-histogram;
under `epsilon=1/20` it has exact read-mismatch separation
`p_same=29/300`, `p_diff=871/900`, `gap=196/225`. (B) [proved] For the hL5
balanced large-D family `S1^(L)=(A,C,G,T)^(L/4)`, `S2^(L)=(A,A,C,C,G,G,T,T)^(L/8)`,
`S3^(L)=A^(L/4)C^(L/4)G^(L/4)T^(L/4)`, `M_1` distinguishes all three with
explicit Hoeffding bound `n >= L^2*ln(48/delta)/(2*gamma^2)`,
`gamma=49*(L-8)/225` (e.g. `delta=1/8`: `n>=164` at `L=16`, `n>=44` at
`L=256`). (C) [proved/model-boundary] A single fixed lag is not universal:
`AACCGTGT` and `AACGCTTG` share histogram and `M_1` but differ at `M_2,M_4`.
Universal large-D recovery remains open.

**Epistemic class:** proved finite/algebraic identities and explicit witness
family; Hoeffding finite-sample certificate for that family; route-level cost
boundary (not a word-RAM lower bound); no closure claim.

**Assumptions:** M2 scope lock; `h=L`; symmetric substitution `epsilon=1/20`;
`tau_*(L)` named small-defect boundary imported from sepgen convention; `L`
divisible by 8 for the generalized witness family.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL6.py`;
`python3 scripts/check-research-docs.py`.

**Failed approaches / not claimed:** no universal large-D genome
proposer/certifier; no single-lag universal certificate; no M2 budget
comparison to `N*(B,L,delta)`; no full-profile finite-sample certificate; no
word-RAM lower bound; no milestone 2 closure.

**Recommended next packet:** either (i) extend the fixed-lag witness-family
certificate to a small explicit multi-lag `O(kL)` statistic package that
distinguishes an explicit larger balanced large-D class (with a stated
non-collision condition and finite-sample bound), or (ii) give a fail-closed
obstruction showing an explicit balanced large-D family that is not
distinguishable by any fixed constant number of lag mismatch counts at
`epsilon=1/20` (with explicit constants), while keeping the FFT all-lag
evaluator as the certified route.
