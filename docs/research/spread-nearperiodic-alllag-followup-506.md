# h=L spread near-periodic: all-lag O(L)-per-read gap follow-up (fail-closed boundary) (#506 M2)

Status: research note; not audited; not Lean-checked. 2026-12-31, written
against `origin/optimal-noisy` at `6950bc2d8` (detached worktree,
`research/506-s51-spread-nearperiodic-alllag-followup-20261231`). It is a
follow-up to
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
budget? If not, give an explicit finite witness/counterexample showing the
obstacle.

## Setup (imported)

`L = h >= 2`. Circular word `S` over DNA alphabet of size 4 with background
letter `a`, defect set `P = {x : S_x != a}`, `f = |P|`. Read
`Y_j = S_{R+j}`, `R` uniform on `Z_L`, iid symmetric substitution
`epsilon = 1/20`. Mark `z_j = [Y_j != a]`, chi feature
`chi_j = (60 z_j - 3) / 56`. Constants (exact): `p_bg = 1/20`,
`p_def = 59/60`, `E[chi|bg]=0`, `E[chi|def]=1`,
`s0 = E[chi^2|bg] = 171/3136`, `s1 = E[chi^2|def]=3195/3136`.
[imported: spread-nearperiodic-correlation-506.md / bl-balanced-spread-nearperiodic-alllag-506.md; verifier [A].]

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
  `X_d` in `O(L log L)` per read (same as the spread-near-constant note's
  `AC`(FFT) assumption), which is over the strict `O(L)` per-read / `O(nL)`
  total budget by factor `log L`.

## 2. Explicit finite witnesses / counterexamples (this follow-up)

The witnesses below are concrete instances showing the obstacle. They do not
constitute a universal lower bound.

### Witness W1 (fixed-subset miss; constructive). [proved]

Family: odd `L>=5`, `d0 in D_u(L)={1,...,(L-1)/2}`, `P_{L,d0}={0,d0}`.
Profile: `c_{P_{L,d0}}(d0)=c_{P_{L,d0}}(L-d0)=1`, else `0` (Lemma 4 of the
bl-balanced note). 

For any deterministic undirected lag set `D ⊆ D_u(L)` with `|D| < m_u(L)`, let
`d0 in D_u(L) \ D`. Then for the true word `S_{L,d0}` every lag statistic in
`D` has mean `E[X_d|R,S_{L,d0}] = c_{P_{L,d0}}(d)=0` for all `d in D` (and for
the null word `a^L` also `0`). Therefore the `D`-restricted per-read evidence
is mean-identical on `S_{L,d0}` and on `a^L` at every evaluated lag: `D` does
not certify the presence of the unique lag `d0`.

*Finite instance (L=11, m_u=5).* For every 2-lag set `D` (10 choices), exactly
3 of the 5 possible true lags `d0` are missed (mean profile on `D` is all-zero,
same as null). Example: `D={1,2}` misses `d0 in {3,4,5}`; no 2-lag set covers
all 5 candidates. The only covering set is `D_u(11)={1,2,3,4,5}`.
[proved: exhaustive finite check, verifier [W1].]

*Consequence.* [proved] Any fixed-subset direct evaluator that is `O(L)` per
read uses `k=|D|=O(1)` lags and fails to certify some member of the unique-lag
family for every sufficiently large odd `L` (whenever `k < m_u(L)`).

### Witness W2 (find-vs-certify gap). [proved as a boundary witness]

Consider an adaptive locator on the promise family `{a^L} ∪ {S_{L,d0} : d0 in D_u(L)}`
with a perfect lag oracle `O(d)=c_P(d)` (stronger than noisy reads). A locator
may probe lags in order and halt at the first `d` with `O(d)=1`; on `S_{L,3}`
(`L=11`) it returns `d0=3` after probes `{1,2,3}`. This is a valid locator.

But it is not an all-lag certificate: it has not checked `d=4,5`. The
uninspected lags remain logically possible in the non-promise setting (a
different word could have its unique lag at 4 or 5, or have non-unique
structure). A certificate for the full all-lag profile / all-lag decision must
justify every lag's value (or justify why unchecked lags cannot be the true
one). In the unique-lag family with unknown `d0`, ruling out every other
candidate is exactly the all-lag coverage requirement of Witness W1.

*Finite witness.* `L=11`, true `S_{11,3}`: locator probes `1,2,3`, outputs
`d0=3`. Unchecked set `{4,5}` has true profile values `0,0` here, but the
locator has produced no evidence for those coordinates; for true `S_{11,5}` the
same probe prefix `1,2,3` would be all-zero and the locator would continue.
Thus "found a nonzero lag" is weaker than "certified the full all-lag profile".
[proved: finite witness arithmetic, verifier [W2].]

### Witness W3 (sparse-enumeration is not O(L) asymptotically). [proved]

The sparse-pair route enumerates marked positions and increments lag counters.
Expected ordered marked pairs are `E[Z(Z-1)] = L(L-1)/400`.

Finite instances (exact): `L=11 -> 0.275`; `L=101 -> 25.25`; `L=401 -> 401`;
`L=4001 -> 40010`. This is `Theta(L^2)` as `L -> infinity` (coefficient
`1/400`), so not `O(L)` per read. (It is numerically small at tiny `L`; the
obstruction is asymptotic.) [proved: exact rational arithmetic, verifier
[W3].]

### Witness W4 (all-lag direct evaluation cost is exactly (L-1)*L). [proved]

For `L=11`, direct evaluation of all `L-1=10` directed lags by the formula
`X_d = sum_j chi_j chi_{j+d}` performs `10*11=110` position-lag evaluations per
read (one per `(d,j)` pair). For `L=401`, `160400`. This is `L(L-1)=Theta(L^2)`,
not `O(L)`. A single lag costs `L`. [proved: counting, verifier [W4].]

## 3. Boundary statement (fail-closed)

**Not found / not claimed:** an explicit `O(L)`-per-read all-lag
correlation/statistic, or another placement-free proposer that is `O(nL)` for
every `L`, for h=L spread near-periodic words under the M2 scope lock.

**Established boundary (this follow-up + imported notes):**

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
6. [open] A true word-RAM lower bound for all admissible per-read all-lag
   statistics; an `O(L)` cyclic convolution / all-lag evaluator; a
   non-quadratic `O(L)`-per-read certificate; any uniform `O(nL)` proposer for
   every `L`.

**Fail-closed conclusion.** The exact gap remains: M2 needs all-lag (or
equivalent) certification information within `O(L)` per read and `O(nL)` total
for every `L`, but the direct route is `O(L^2)` per read, the FFT route is
`O(L log L)` per read, fixed-subset direct routes miss explicit family members
(W1), locate-only procedures are not certificates (W2), and no alternative
`O(L)` all-lag certifier is exhibited. No closure claim.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_alllag_followup.py`
  (stdlib-only, exact `Fraction` arithmetic; checks constants, W1-W4, and the
  imported identities used; `--mutate` flips one assertion and exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md)
- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [spread-alllag-hL-506.md](spread-alllag-hL-506.md)
- [bl-balanced-spread-nearperiodic-alllag-506.md](bl-balanced-spread-nearperiodic-alllag-506.md)
- [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md)
- [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
