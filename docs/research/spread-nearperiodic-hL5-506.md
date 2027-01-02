# h=L spread near-periodic: O(L) histogram regime gate and fail-closed large-D proposer obstruction (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-01, written
against `origin/optimal-noisy` (packet branch
`research/506-s51-spread-nearperiodic-hL5-20270101`). It is one concrete
follow-up step to
[spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md),
[spread-nearperiodic-hL2-506.md](spread-nearperiodic-hL2-506.md) (facts
restated where used),
[spread-nearperiodic-hL3-506.md](spread-nearperiodic-hL3-506.md), and
[spread-nearperiodic-hL4-506.md](spread-nearperiodic-hL4-506.md). No merged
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
[verify_506_spread_nearperiodic_hL5.py](verify_506_spread_nearperiodic_hL5.py)
(stdlib only; `python3 -I`; exact integer/Fraction comparisons).

## Question

Extend hL3/hL4 by one concrete step toward an `O(L)`-per-read or placement-free
proposer for the remaining large-`D` case, or give a fail-closed obstruction
with explicit witness/constants. No closure claim.

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}`, `|Sigma|=q=4`, circular genome/read strings of
length `L=h`. For background letter `a`, `n_a(Y)=|{j: Y_j=a}|`,
`D_a(S)=L-n_a(S)`, `D_eff(S)=min_a D_a(S)=L-max_a n_a(S)`, and
`a*(S)` is a minimizer (lexicographic tie). Small-defect regime:
`D_eff(S) <= tau_*(L)`, `tau_*(L)=ceil((ln(2.5 L)+ln(8.7 L))/1.255)` (named
boundary, imported from sepgen/hL4). Large-D regime: `D_eff(S) > tau_*(L)`.
hL3: Routine F gives `O(q L log L)` exact all-lag mismatch counts for every
`D_eff` (not `O(L)`); direct defect route is `O(D_eff * L)`. hL4: FFT is an
`O(L log L)` all-lag evaluator boundary; no `O(L)` all-lag evaluator/certifier
is exhibited.

A per-read proposer/gate is *placement-free* when its output is invariant under
the unknown cyclic rotation `R` of the read (equivalently, it uses only
rotation-invariant read summaries).

## 1. O(L)-per-read placement-free histogram regime gate (proved)

**Definition (histogram gate).** For a read/string `Y in Sigma^L`, let
`H(Y)=(n_A(Y),n_C(Y),n_G(Y),n_T(Y))`. Define

```
a_hat(Y) := argmax_{a in Sigma} n_a(Y)   (lexicographic tie),
D_hat(Y) := L - n_{a_hat(Y)}(Y),
gate(Y)  := (a_hat(Y), D_hat(Y), [D_hat(Y) <= tau_*(L)]).
```

**Lemma 1 (O(L), placement-free, exact on noiseless string).** [proved]

1. `H(Y)` is computable by one pass over `Y` (`L` symbol increments) plus
   `O(q)` argmax work; output is `(a_hat,D_hat,gate)`. Cost `O(L+q)=O(L)` per
   read, `O(q)` extra words.
2. `H(Y)` is placement-free (rotation-invariant): `H(rot_r(Y))=H(Y)` for every
   `r`.
3. On a noiseless genome/read `Y=S`, `a_hat(S)=a*(S)`, `D_hat(S)=D_eff(S)`, and
   the gate classifies `S` into small-defect / large-D exactly by the named
   `tau_*(L)` boundary.
4. The induced **majority-background constant proposer**
   `P_const(Y) := a_hat(Y)^L` is `O(L)` per read and placement-free, with
   circular Hamming error `d_H(S,P_const(S)) = D_eff(S)` (and the same for
   every rotation, since `P_const(S)` is constant).

*Proof.* (1) is counting. (2) rotation permutes positions. (3) is the identity
`D_eff(S)=L-max_a n_a(S)`. (4) a constant string differs from `S` at exactly the
positions where `S != a_hat(S)`. QED. [proved; verifier
`check_D_eff_bounds`, `check_regime_gate_correctness`,
`check_constant_proposer_cost_and_error`.]

**Numerical/noise-side sanity (exact expectation).** [numerical, exact Fraction]
For a genome `S` with defect count `D=D_eff(S)` against `a*`, the expected read
histogram under `epsilon=1/20` is
`E[n_{a*}(Y)|S] = (L-D)(1-epsilon) + D*epsilon/3`,
`E[n_b(Y)|S] = D_b(S)(1-epsilon) + (L-D_b(S))*epsilon/3` for `b!=a*`.
For `D=3,L=100` this gives margin
`E[n_{a*}]-E[n_C] = (L-2D)(1-4epsilon/3)=1316/15 = 87.73...`. Thus the
background letter is strongly separated in expectation in the small-defect case.
This is only a per-read expectation check, not a finite-sample certificate.
[verifier `check_expected_histogram_small_defect_signal`.]

## 2. Remaining large-D case: fail-closed obstruction

The gate/proposer in Lemma 1 is `O(L)` and placement-free, but it is only a
background/mass summary. The remaining large-D question is whether an
`O(L)`-per-read placement-free proposer can recover the large-D genome itself
(not just `a*,D_eff`).

**Proposition 2 (histogram-only placement-free obstruction, large-D).** [proved]

Fix `L` divisible by 4 and let `Bal_L` be the balanced large-D family of
circular genomes with symbol histogram `(L/4,L/4,L/4,L/4)` (so
`D_eff = 3L/4 > tau_*(L)` for relevant `L>=16`).

1. For every `S in Bal_L`, the histogram gate returns `D_hat(S)=3L/4` and a
   tie-broken background letter; `P_const` has Hamming error `3L/4` to `S`.
2. For every `S,S' in Bal_L`, the one-read noisy output-histogram law has the
   same expectation `E[H(Y)|S]=E[H(Y)|S']=(L/4,L/4,L/4,L/4)` (symmetric
   channel + balanced input multiset). More strongly, the histogram-only
   summary `H(S)` itself is identical: `H(S)=H(S')`.
3. There exist explicit `S1,S2,S3 in Bal_L` with identical histograms but
   pairwise distinct circular words (not rotations), with minimum circular
   Hamming distances `12,12,12` for `L=16`:
   `S1=(A,C,G,T)^4`, `S2=(A,A,C,C,G,G,T,T)^2`,
   `S3=(A,A,A,A,C,C,C,C,G,G,G,G,T,T,T,T)`.
4. Consequently any placement-free proposer whose per-read decision depends only
   on the symbol histogram `H(Y)` (or any function of histogram-only
   information) cannot distinguish `S1,S2,S3`, and cannot recover a large-D
   genome in `Bal_L` beyond the tie-broken constant class. This is a
   fail-closed obstruction for the histogram-only route.

*Proof.* (1) is Lemma 1(4) with `D_eff=3L/4`. (2): for each output letter `b`,
`E[n_b(Y)|S]=sum_j Pr(Y_j=b|S_j)=n_b(S)(1-epsilon)+(L-n_b(S))epsilon/3=L/4`
since `n_b(S)=L/4`. (3) is direct finite verification (also pairwise non-rotation
and pairwise circular Hamming distances). (4) identical histogram-only inputs
force identical histogram-only outputs. QED. [proved; verifier
`check_histogram_only_obstruction_witness`, `check_large_D_regime_boundary`.]

**Route boundary (cost/information, explicit).** [model-boundary]

- Histogram gate / constant proposer: `O(L)` per read, placement-free, recovers
  only `(a_hat,D_hat)` / constant string; on large-D balanced witnesses error
  is `D_eff=L*3/4` (for `L=256`, error 192).
- Direct all-lag mismatch profile: `L(L-1)` position-lag evaluations (`65280`
  for `L=256`), `O(L^2)`.
- FFT all-lag mismatch profile (Routine F): `O(q L log L)` arithmetic operations
  (`9` FFTs for DNA), not `O(L)`.
- Therefore this step gives an `O(L)` placement-free proposer only for the
  background/mass gate; it does **not** give an `O(L)`-per-read placement-free
  proposer that reconstructs large-D genomes. Closing the large-D case would
  require a non-histogram-only `O(L)` per-read mechanism (or a different
  admissible route) with a finite-sample certificate under the #506 budget.
  [open]

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL5.py` (prints
  `verify_506_spread_nearperiodic_hL5: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [spread-nearperiodic-hL2-506.md](spread-nearperiodic-hL2-506.md)
- [spread-nearperiodic-hL3-506.md](spread-nearperiodic-hL3-506.md)
- [spread-nearperiodic-hL4-506.md](spread-nearperiodic-hL4-506.md)
- [spread-nearperiodic-alllag-followup-506.md](spread-nearperiodic-alllag-followup-506.md)
- [spread-nearperiodic-fft-alllag-506.md](spread-nearperiodic-fft-alllag-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Can the remaining large-`D` h=L spread near-periodic case be
extended by one concrete step toward an `O(L)`-per-read or placement-free
proposer?

**Result:** One concrete step, fail-closed. (A) [proved] An explicit
`O(L+q)`-per-read placement-free histogram regime gate computes
`(a_hat,D_hat,small/large-D)` and the majority-background constant proposer
`P_const(Y)=a_hat(Y)^L` with exact Hamming error `D_eff(S)`; it classifies the
named `tau_*(L)` regime exactly on noiseless strings. (B) [proved] For the
balanced large-D family (`D_eff=3L/4`), histogram-only placement-free
information is identical across explicit non-rotation genomes
`(A,C,G,T)^4`, `(A,A,C,C,G,G,T,T)^2`, `(A,A,A,A,C,C,C,C,G,G,G,G,T,T,T,T)` (same
histogram, same expected noisy histogram `(L/4,...,L/4)`, pairwise circular
Hamming distance 12 at `L=16`), so no histogram-only placement-free proposer can
recover the large-D genome; the constant proposer remains at Hamming error
`3L/4`. (C) [model-boundary/open] This gives an `O(L)` background/mass gate but
no `O(L)`-per-read placement-free large-D genome proposer; non-histogram
all-lag routes remain `O(L log L)` (FFT) or `O(L^2)` (direct).

**Epistemic class:** proved finite/algebraic identities and explicit witness
family; exact expectation sanity check; route-level cost boundary (not a
word-RAM lower bound); no closure claim.

**Assumptions:** M2 scope lock; `h=L`; symmetric substitution `epsilon=1/20`;
`tau_*(L)` as named small-defect boundary (sepgen convention, imported).

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL5.py`;
`python3 scripts/check-research-docs.py`.

**Failed approaches / not claimed:** no `O(L)` all-lag evaluator/certifier; no
large-D genome proposer from histogram-only data; no finite-sample noisy
certificate; no word-RAM lower bound; no milestone 2 closure.

**Recommended next packet:** either (i) exhibit a non-histogram `O(L)`-per-read
placement-free statistic that distinguishes the balanced large-D witness family
with an explicit finite-sample bound under the M2 read budget, or (ii) prove a
stronger fail-closed obstruction showing that any `O(L)`-per-read translation-
invariant statistic (beyond histogram) fails on an explicit large-D family at
`epsilon=1/20` (with constants), while keeping FFT as the only certified
all-lag evaluator.
