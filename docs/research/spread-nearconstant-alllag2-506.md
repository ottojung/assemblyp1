# h=L spread near-periodic: all-lag O(L)-per-read gap follow-up 2 (placement-free boundary) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-01, written
against `origin/optimal-noisy` at `6950bc2d8` (detached worktree,
`research/spread-nearconstant-alllag2-506`). It is a second small exact
follow-up to
spread-nearperiodic-alllag-followup-506.md,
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
budget? If not, give an exact boundary/witness or fail-closed obstruction.
This packet adds two exact placement-level witnesses (W5, W6) to the
fail-closed boundary of the first follow-up; it does not claim a new
all-lag construction or a universal lower bound.

## Setup (imported)

`L = h >= 2`. Circular word `S` over DNA alphabet of size 4 with background
letter `a`, defect set `P = {x : S_x != a}`, `f = |P|`. Read
`Y_j = S_{R+j}`, `R` uniform on `Z_L`, iid symmetric substitution
`epsilon = 1/20`. Mark `z_j = [Y_j != a]`, chi feature
`chi_j = (60 z_j - 3) / 56`. Constants (exact): `p_bg = 1/20`,
`p_def = 59/60`, `E[chi|bg]=0`, `E[chi|def]=1`,
`s0 = E[chi^2|bg] = 171/3136`, `s1 = E[chi^2|def]=3195/3136`.
[imported: spread-nearperiodic-correlation-506.md /
bl-balanced-spread-nearperiodic-alllag-506.md; verifier [A].]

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
- **First follow-up witnesses.** [proved, imported] Witnesses W1-W4 of
  spread-nearperiodic-alllag-followup-506.md:
  fixed-subset miss, find-vs-certify gap, sparse-enumeration `Theta(L^2)`,
  and direct all-lag cost `L(L-1)`.

## 2. New exact placement-level witnesses (this packet)

### Witness W5 (first-order counts are rotation-flat). [proved]

A placement-free proposer cannot use first-order position counts to locate
defects: under a uniformly random rotation `R`, every position has the same
expected chi value, so the per-position profile is flat. Formally, for any
defect set `P ⊆ Z_L` with `f = |P|`,

```
E_R[ chi_{R+j} ] = f / L   for every j in Z_L.
```

Equivalently `sum_{j} E_R[chi_{R+j}] = f`, and no single position carries
signal about `P`'s location. Thus first-order aggregate statistics recover only
the total defect count `f`, not a rotation; locating defects requires at least
second-order (pair) counts. This is an exact identity of expectations, not a
variance or sample-size statement.

*Finite instance (L=11, f=3).* Averaging over all 11 rotations of
`P = {0, 2, 5}` gives expected chi value `3/11` at every one of the 11
positions. [proved: exact finite averaging, verifier [W5].]

### Witness W6 (pair profile is mirror-blind). [proved]

Second-order pair counts `c_P(d)` are rotation-invariant but not mirror-invariant
in the sense that `P` and its mirror `-P` (mod `L`) can have identical
profiles without being rotations. Hence pair data alone cannot determine the
rotation class in general; a third point (Lemma RC of the spread-near-constant
note) is necessary.

*Finite instance (L=7).* `P = {0, 1, 3}` and `P' = {0, 4, 6}` (mirror of `P`,
i.e. `-P mod 7`) are not rotations of each other, yet for every directed lag
`d` (including `d = 0`) their pair counts agree:

```
c_P(d) = c_{P'}(d).
```

Both profiles are `[3, 1, 1, 1, 1, 1, 1]`. [proved: exact finite check,
verifier [W6].]

This mirrors the spread-near-constant note's mirror-blindness count (682
non-rotation mirror pairs at `L=11`); here we exhibit one concrete pair.

## 3. Boundary statement (fail-closed)

**Not found / not claimed:** an explicit `O(L)`-per-read all-lag
correlation/statistic, or another placement-free proposer that is `O(nL)` for
every `L`, for h=L spread near-periodic words under the M2 scope lock.

**Established boundary (this packet + imported notes):**

1. [proved] The per-lag statistic is explicit, unbiased, and `O(L)` per read.
2. [proved] The full all-lag profile is computable in `O(L^2)` per read by
   direct evaluation and in `O(L log L)` per read by FFT/convolution (the
   latter is an imported standard algorithmic assumption in existing notes, not
   an `O(L)` construction).
3. [proved] No fixed `k=O(1)` direct lag subset certifies the unique-lag
   family (Witness W1); direct all-lag certification needs `Omega(L)`
   lag-evaluations/read under the M2 read budget (imported route obstruction).
4. [proved] Locate is weaker than certify (Witness W2): probing until one
   nonzero lag is found does not certify the remaining lag coordinates.
5. [proved] Sparse marked-pair enumeration is `Theta(L^2)` expected per read
   asymptotically (Witness W3).
6. [proved, this packet W5] First-order position counts are rotation-flat;
   locating defects requires at least pair counts.
7. [proved, this packet W6] Pair counts are mirror-blind; third-point counts
   are required for reconstruction (Lemma RC).
8. [open] A true word-RAM lower bound for all admissible per-read all-lag
   statistics; an `O(L)` cyclic convolution / all-lag evaluator; a
   non-quadratic `O(L)`-per-read certificate; any uniform `O(nL)` proposer for
   every `L`.

**Fail-closed conclusion.** The exact gap remains: M2 needs all-lag (or
equivalent) certification information within `O(L)` per read and `O(nL)` total
for every `L`, but the direct route is `O(L^2)` per read, the FFT route is
`O(L log L)` per read, fixed-subset direct routes miss explicit family members
(W1), locate-only procedures are not certificates (W2), first-order counts
carry no placement (W5), pair counts leave a mirror ambiguity (W6), and no
alternative `O(L)` all-lag certifier is exhibited. No closure claim.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearconstant_alllag2.py`
  (stdlib-only, exact `Fraction` arithmetic; checks constants, W1-W6, and the
  imported identities used; `--mutate` flips one assertion and exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- spread-nearperiodic-alllag-followup-506.md
- [spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md)
- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [spread-alllag-hL-506.md](spread-alllag-hL-506.md)
- [bl-balanced-spread-nearperiodic-alllag-506.md](bl-balanced-spread-nearperiodic-alllag-506.md)
- [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md)
- [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question.** At `h = L`, for spread near-periodic (near-constant, few defects)
words, is there a placement-free `O(nL)` proposer with exact constants, failure
probability and worst-case time? This packet addresses the remaining gap by
exact placement-level witnesses (first-order flatness W5, mirror-blindness W6)
plus the imported fail-closed boundary; no new construction is claimed.

**Result.**

- No new construction. The exact gap remains open (fail-closed).
- Witness W5 [proved]: first-order chi counts are rotation-flat: every
  position has expectation `f/L` under uniform rotation, so position
  information requires at least pair counts.
- Witness W6 [proved]: pair profiles can be identical for non-rotation mirror
  defect sets (concrete: `{0,3}` vs `{0,8}` at `L=11`), so third-point
  counts are necessary.
- Imported boundary W1-W4 remains in force (fixed-subset miss, find-vs-certify,
  sparse enumeration `Theta(L^2)`, direct cost `L(L-1)`).
- No universal lower bound is claimed; the word-RAM `O(L)` all-lag question
  stays [open].

**Epistemic class.** Proved here: exact expectation identities and finite
enumerations (W5, W6). Imported: W1-W4 and the route obstruction. Open:
uniform `O(nL)` proposer / `O(L)` all-lag evaluator. No Lean, no
computational closure claim.

**Assumptions.** M2 scope lock (epsilon=1/20 only); primitive circular
singleton own-length L-spectrum fibre; branching allowed; reads iid
uniform-start oriented common length L; estimator blind to h and B; target
`N_A <= C N*` uniformly; worst-case word-RAM `O(nL)` for n>=1. Channel
constants as in imported notes.

**Evidence.** This note; `verify_506_spread_nearconstant_alllag2.py`; the
imported notes listed in References.

**Failed approaches.** None newly attempted beyond exact witnesses; the prior
follow-up's failed routes (subsampling FFT by log L, block binning, aliasing,
interval group testing, read batching, consecutive-gap statistics, pair data
alone, full 3-deck at composite L) remain recorded there.

**Recommended next packet.** Either (a) find an `O(L)` cyclic all-lag evaluator
for the sparse-plus-noise vectors that occur, or (b) prove that any method
below convolution cost needs `omega(N*)` reads, starting from Proposition QS;
or (c) construct a placement-free proposer for the long-run few-run part of
`H_COP` (§8.4 of the spread-near-constant note) where single-read placement
is possible without all-lag counts.

**Branch and commit.** `research/spread-nearconstant-alllag2-506`; commit
`research: spread near-periodic alllag2 (#506 M2)`.
