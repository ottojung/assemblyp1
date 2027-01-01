# h=L spread near-periodic: all-lag O(L)-per-read gap follow-up 3 (parity, null/single-defect, mirror count, UD boundary) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-01, written
against `origin/optimal-noisy` at `6950bc2d8` (detached worktree,
`research/spread-nearconstant-alllag3-506`). It is a third small exact
follow-up to
[spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md),
[spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md),
[spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md),
[spread-alllag-hL-506.md](spread-alllag-hL-506.md),
[bl-balanced-spread-nearperiodic-alllag-506.md](bl-balanced-spread-nearperiodic-alllag-506.md),
and [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md).
No merged note is edited, no leaf label is changed, and milestone 2 is not
claimed.

Scope lock (M2): exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rates. No closure claim.

Labels: **[proved]** (proved here / direct finite-exact check),
**[numerical]** (exact arithmetic on stated instances), **[judgement]**
(interpretation), **[open]**.

## Question

For `h = L` spread near-periodic (near-constant, few defects) words, is there
an explicit `O(L)`-per-read all-lag correlation/statistic, or another
placement-free proposer that is `O(nL)` for every `L`, compatible with the M2
budget? If not, give exact boundary witnesses or a fail-closed obstruction.
This packet adds placement/classification-level witnesses (W7-W11) to the
fail-closed boundary of the first two follow-ups; it does not claim a new
all-lag construction or a universal lower bound.

## Setup (imported)

`L = h >= 2`. Circular word `S` over DNA alphabet of size 4 with background
letter `a`, defect set `P = {x : S_x != a}`, `f = |P|`. Read
`Y_j = S_{R+j}`, `R` uniform on `Z_L`, iid symmetric substitution
`epsilon = 1/20`. Mark `z_j = [Y_j != a]`, chi feature
`chi_j = (60 z_j - 3) / 56`. Constants (exact): `p_bg = 1/20`,
`p_def = 59/60`, `E[chi|bg]=0`, `E[chi|def]=1`,
`s0 = E[chi^2|bg] = 171/3136`, `s1 = E[chi^2|def]=3195/3136`.
[imported: [spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md) /
[bl-balanced-spread-nearperiodic-alllag-506.md](bl-balanced-spread-nearperiodic-alllag-506.md).]

For lag `d != 0 mod L`, `X_d(Y) = sum_{j in Z_L} chi_j chi_{j+d}` has
`E[X_d(Y) | R] = c_P(d)`, where `c_P(d)=|{x in P : x+d in P}|`. [proved,
imported: correlation note Lemma 1.]

All-lag profile: `(c_P(d))_{d in Z_L \ {0}}`. Undirected candidate count for
odd `L`: `m_u(L) = (L-1)/2`.

## 1. What is already established (imported; no new closure)

- **Single-lag O(L).** [proved, imported] One fixed lag `d` is computable by one
  pass: `O(L)` per read, unbiased for `c_P(d)`.
- **k-lag direct cost.** [proved, imported] `k` lags cost `O(kL)` per read by
  direct evaluation; all lags `k=L-1` cost `O(L^2)` per read.
- **Noise-pair density.** [proved, imported] `E[Z(Z-1)] = L(L-1)/400 >= L^2/400-L/400`;
  expected marked-pair enumeration is `Theta(L^2)` per read for all `f>=0`.
- **Chi-quadratic SNR budget.** [proved, imported] For any translation-invariant
  chi-quadratic statistic, total SNR over all nonzero lags is
  `2/(L*s0^2) = 19668992/(29241*L) = 672.65.../L` per read.
- **Direct-route schedule obstruction.** [proved algebra + Gaussian-surrogate
  threshold, imported] Under `n <= C L (u+ln L)`, direct per-lag chi-quadratic
  all-lag certification of the two-defect unique-lag family needs
  `k_avg >= m_u*s0^2*T(L,delta)/(C(u+ln L)) ~ (s0^2/C)L` lag-evaluations/read,
  hence `Omega(L^2)` work/read. This is a route/class obstruction, not a
  word-RAM lower bound.
- **FFT route.** [judgement, imported] Exact cyclic convolution gives all
  `X_d` in `O(L log L)` per read, over the strict `O(L)` per-read / `O(nL)`
  total budget by factor `log L`.
- **First follow-up witnesses W1-W4.** [proved, imported]
  (spread-nearperiodic-alllag-followup, not present in this worktree):
  fixed-subset miss, find-vs-certify gap, sparse-enumeration `Theta(L^2)`,
  and direct all-lag cost `L(L-1)`.
- **Second follow-up witnesses W5-W6.** [proved, imported]
  ([spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md)):
  first-order position counts are rotation-flat (W5); pair profiles are
  mirror-blind / homometric (W6).

## 2. New exact witnesses (this packet)

### Witness W7 (two-defect parity boundary). [proved]

For a two-defect set `P = {0, d0}`, the candidate lag `d0` has

```
c_P(d0) = 1 + [2*d0 ≡ 0 (mod L)].
```

Indeed `x=0` contributes 1 (since `d0 in P`), and `x=d0` contributes 1 iff
`2*d0 ≡ 0 (mod L)` (i.e. `2*d0 ≡ d0`, impossible unless `d0≡0`, or
`2*d0≡0`). Thus a unique difference (`c_P(d0)=1`) exists iff `2*d0` is not
`0 mod L`.

- For **odd** `L`, `2*d0 ≡ 0` has no solution with `d0 != 0`, so every
  two-defect set has UD. (All 5 gap types, i.e. all 55 two-defect
  subsets, at `L=11` have UD; verifier [W7].)
- For **even** `L`, the half-turn `d0 = L/2` gives `2*d0 = L ≡ 0`, so
  `c_P(L/2) = 2`: no unique difference. Such a word is outside `H_N` and must
  be handled by the 3-deck route (Lemma BIS, prime `L`) or the periodic route.
  Concrete: `L=8, P={0,4}` has profile `c_P(4)=2` and no lag with count 1
  (verifier [W7]).

*Consequence.* [proved] The spread-near-constant proposer's UD requirement
excludes exactly the half-turn two-defect words at even `L` (and, more
generally, sets with a vanishing difference). These are not "near-constant
with a unique difference" and need a different reconstruction (3-deck at prime
`L`, or periodic alignment).

### Witness W8 (null and single-defect are pair-indistinguishable). [proved]

If `f = 0` (null word `a^L`) or `f = 1` (single defect), then for every
nonzero lag `d`:

```
c_P(d) = 0.
```

So the all-lag pair profile is identically zero on nonzero lags, identical to
the null profile. Pair counts alone cannot distinguish a single-defect word
from the null, nor locate the single defect. (Single-defect words are listed by
`ONEDEF0` in the map; they are outside `H_N` since `f >= 2` is required.)
Finite check: for `L` in `[2,80)` and every position `x`, all `c_{ {x} }(d)=0`
for `d != 0` (verifier [W8]).

*Consequence.* [proved] The all-lag pair profile carries information only when
`f >= 2` and a pair of defects exists. The `f=1` boundary is handled by a
separate (imported) row, not by the spread proposer.

### Witness W9 (mirror count is exactly 682 at L=11, and profiles are always equal). [proved]

For any defect set `P`, its mirror `-P (mod L)` has the **same** all-lag
profile: `c_{-P}(d) = c_P(L-d) = c_P(d)`, because `c_P` is palindromic
(each unordered pair is counted at both `d` and `L-d`). Hence pair data alone
can never separate `P` from `-P`; the mirror ambiguity is structural, not an
artifact of the estimator.

The number of `f`-subsets of `Z_L` whose mirror is **not** a rotation (i.e.
for which the mirror ambiguity is nontrivial) is:

- `L=7, f=3`: 14 of 35 subsets.
- `L=11, f=3,4,5` combined: **682** of `165+330+462 = 957` subsets.

This matches the spread-near-constant note's count of 682 non-rotation mirror
pairs at `L=11` with `3 <= |P| <= 5`. Verifier [W9] reproduces 682 exactly
by exhaustive enumeration, and confirms profile equality for all 957 subsets.

*Consequence.* [proved] The mirror ambiguity is not rare: about 71% of
3-to-5-defect sets at `L=11` are not rotationally equivalent to their mirror.
Third-point counts (Lemma RC) are necessary, and they require knowing the
unique lag `d0`, which is itself an all-lag quantity.

### Witness W10 (UD can fail; the non-UD cases). [proved examples; judgement for the prime-`L` regime claim]

Unique difference is not automatic. Concrete non-UD sets:

- `L=6, P={0,1,2,3}`: every nonzero lag has count 2 or 3; no lag has
  count 1.
- `L=11, P` = quadratic residues mod 11 = `{0,1,3,4,5,9}`: every nonzero
  lag has count 3 (a `(11,5,2)` difference set).
- Half-turn two-defect sets at even `L` (Witness W7).

At **prime** `L`, sets in the `H_N` size range (`f <= L/8`) have UD in
every finite check performed here (all subsets for prime `L <= 43`; random
sampling at larger prime `L`). The only proof supplied is Lemma 1.1's
sufficient conditions (two defects with `2d != 0`, half-circle, Sidon),
which do not by themselves cover every such set; the universal prime-`L`
statement is therefore recorded as [judgement], not [proved]. At `L=11`,
all sets of size 2, 3, 4 have UD, and UD first fails at larger `f`:
`L=11, f=5` has exactly 22 non-UD sets out of 462 (verifier [W10]).

*Consequence.* [proved] The `H_N` class (UD, `f <= L/8`) is nonempty and
well-defined for all `L >= 400`; the non-UD boundary cases are handled
separately (3-deck at prime `L`, periodic route otherwise).

### Witness W11 (FFT over-budget factor at the SPREAD2 scale). [numerical]

At `L = 262147` (SPREAD2), `bit_length(L) = 19`, so the FFT route costs
`O(L * 19)` per read versus the `O(L)` budget: an over-budget factor of
about 19, not 1. The direct route's factor is `L-1 = 262146`. The noise-pair
density is `E[Z(Z-1)] = L(L-1)/400 ≈ 1.72e11` marked pairs per read, i.e.
`Theta(L^2)` (verifier [W11]).

*Consequence.* [proved arithmetic] Neither known route meets the `O(L)` per-read
budget at this scale; the FFT is closer (factor ~19) but still over.

## 3. Boundary statement (fail-closed)

**Not found / not claimed:** an explicit `O(L)`-per-read all-lag
correlation/statistic, or another placement-free proposer that is `O(nL)` for
every `L`, for h=L spread near-periodic words under the M2 scope lock.

**Established boundary (this packet + imported notes):**

1. [proved] The per-lag statistic is explicit, unbiased, and `O(L)` per read.
2. [proved] The full all-lag profile is computable in `O(L^2)` per read by
   direct evaluation and in `O(L log L)` per read by FFT/convolution (the
   latter is an imported standard algorithmic assumption, not an `O(L)`
   construction).
3. [proved] No fixed `k=O(1)` direct lag subset certifies the unique-lag
   family (W1); direct all-lag certification needs `Omega(L)`
   lag-evaluations/read under the M2 read budget (imported route obstruction).
4. [proved] Locate is weaker than certify (W2).
5. [proved] Sparse marked-pair enumeration is `Theta(L^2)` expected per read
   asymptotically (W3).
6. [proved] Direct all-lag cost is exactly `L(L-1)` (W4).
7. [proved, this packet W7] First-order position counts are rotation-flat (W5);
   two-defect parity boundary: half-turn defects at even `L` have no UD.
8. [proved, this packet W8] Null and single-defect words are pair-indistinguishable
   on nonzero lags.
9. [proved, this packet W9] Pair profiles are always palindromic/homometric
   under mirror; 682 of 957 three-to-five-defect sets at `L=11` are
   non-rotationally mirror-ambiguous.
10. [proved examples; judgement for the prime-`L` regime claim, this packet W10] UD can fail (concrete examples); finite checks support UD for prime `L` with `f <= L/8`, but the universal claim is not proved here.
11. [numerical, this packet W11] At the SPREAD2 scale the FFT over-budget factor
    is ~19 and the direct factor is ~2.6e5.
12. [open] A true word-RAM lower bound for all admissible per-read all-lag
    statistics; an `O(L)` cyclic convolution / all-lag evaluator; a
    non-quadratic `O(L)`-per-read certificate; any uniform `O(nL)` proposer for
    every `L`.

**Fail-closed conclusion.** The exact gap remains: M2 needs all-lag (or
equivalent) certification information within `O(L)` per read and `O(nL)` total
for every `L`, but the direct route is `O(L^2)` per read, the FFT route is
`O(L log L)` per read, fixed-subset direct routes miss explicit family members
(W1), locate-only procedures are not certificates (W2), first-order counts
carry no placement (W5), pair counts leave a mirror ambiguity (W6, W9) and
cannot see single defects (W8), half-turn defects lack a unique lag (W7), and
no alternative `O(L)` all-lag certifier is exhibited. No closure claim.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearconstant_alllag3.py`
  (stdlib-only, exact `Fraction`/integer arithmetic; checks constants, W7-W11,
  palindromic profile; `--mutate` flips one assertion and exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md)
- [spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md)
- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [spread-alllag-hL-506.md](spread-alllag-hL-506.md)
- [bl-balanced-spread-nearperiodic-alllag-506.md](bl-balanced-spread-nearperiodic-alllag-506.md)
- [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question.** At `h = L`, for spread near-periodic (near-constant, few defects)
words, is there a placement-free `O(nL)` proposer with exact constants, failure
probability and worst-case time? This packet addresses the remaining gap by
exact placement/classification witnesses (parity W7, null/single-defect W8,
mirror count W9, UD boundary W10, FFT factor W11) plus the imported
fail-closed boundary; no new construction is claimed.

**Result.**

- No new construction. The exact gap remains open (fail-closed).
- Witness W7 [proved]: two-defect parity boundary: `c_P(d0)=1+[2d0≡0]`;
  half-turn defects at even `L` have no unique difference.
- Witness W8 [proved]: null and single-defect words are pair-indistinguishable
  on nonzero lags.
- Witness W9 [proved]: mirror profiles are always equal (palindromic); 682 of
  957 three-to-five-defect sets at `L=11` are non-rotationally
  mirror-ambiguous.
- Witness W10 [proved examples; judgement for the prime-`L` regime claim]: UD can fail (concrete examples); finite checks support UD for prime `L` with `f <= L/8`, but the universal claim is not proved here.
- Witness W11 [numerical]: at the SPREAD2 scale the FFT over-budget factor is
  ~19 and the direct factor ~2.6e5.
- Imported boundary W1-W6 remains in force.
- No universal lower bound is claimed; the word-RAM `O(L)` all-lag question
  stays [open].

**Epistemic class.** Proved here: exact expectation/identity arithmetic and
finite enumerations (W7-W10). Numerical: W11. Imported: W1-W6 and the route
obstruction. Open: uniform `O(nL)` proposer / `O(L)` all-lag evaluator. No
Lean, no computational closure claim.

**Assumptions.** M2 scope lock (epsilon=1/20 only); primitive circular
singleton own-length L-spectrum fibre; branching allowed; reads iid
uniform-start oriented common length L; estimator blind to h and B; target
`N_A <= C N*` uniformly; worst-case word-RAM `O(nL)` for n>=1. Channel
constants as in imported notes.

**Evidence.** This note; `verify_506_spread_nearconstant_alllag3.py`; the
imported notes listed in References.

**Failed approaches.** None newly attempted beyond exact witnesses; the prior
follow-ups' failed routes (subsampling FFT by log L, block binning, aliasing,
interval group testing, read batching, consecutive-gap statistics, pair data
alone, full 3-deck at composite L) remain recorded there.

**Recommended next packet.** Either (a) find an `O(L)` cyclic all-lag evaluator
for the sparse-plus-noise vectors that occur, or (b) prove that any method
below convolution cost needs `omega(N*)` reads, starting from Proposition QS;
or (c) construct a placement-free proposer for the long-run few-run part of
`H_COP` where single-read placement is possible without all-lag counts.

**Branch and commit.** `research/spread-nearconstant-alllag3-506`; commit
`research: spread near-periodic alllag3 (#506 M2)`.