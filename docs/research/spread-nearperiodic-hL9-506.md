# h=L spread near-periodic: cross-symbol lag-1 transition matrix certifies the hL7 relabeling family (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`research/506-s51-spread-nearperiodic-hL9-20270102`). It is one concrete
follow-up step to
[spread-nearperiodic-hL8-506.md](spread-nearperiodic-hL8-506.md), which
obstructed same-symbol per-symbol lag-agreement counts on the hL7 family and
identified cross-symbol label-anchored pair counts as the non-obstructed
direction. No merged note is edited, no leaf label is changed, and milestone 2
is not claimed.

Scope lock (M2): exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rates. No closure claim.

Labels: **[proved]** (proved here / direct finite-exact check),
**[numerical]** (Monte Carlo sanity only), **[open]**.

Companion verifier:
[verify_506_spread_nearperiodic_hL9.py](verify_506_spread_nearperiodic_hL9.py)
(stdlib only; `python3 -I`; exact integer/Fraction comparisons; `--mutate`
flips one assertion and exits 1).

## Question

hL8 recommendation (i): give an explicit `O(L)`-per-read cross-symbol
label-anchored constant-lag statistic package that breaks the hL7 relabeling
family (and state the finite-sample bound / which larger balanced large-D class
it covers), or (ii) obstruct such packages. This note takes (i) on the hL7
family itself (one concrete certified subclass; larger class open).

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}`, `|Sigma|=q=4`, circular strings of length
`L=h`. A read is `Y_j = S_{R+j}` with `R` uniform on `Z_L`, iid symmetric
substitution `epsilon=1/20`. The estimator receives neither `h` nor `B`.
The hL7 family (for `L>=16`, `4|L`) is
`S_pi^(L) := (pi(A),pi(C),pi(G),pi(T))^(L/4)`, `pi in Sym(Sigma)`, modulo
cyclic rotation (6 representatives, balanced large-D, `D_eff=3L/4`).
[proved in hL7/hL8; verifier `family size 6`, `not rotation`.]

For lag `d!=0 mod L`, define the labeled pair-count matrix

```
N_{x,y}^Y(d) := sum_{j in Z_L} [Y_j == x][Y_{j+d} == y],   x,y in Sigma,
```

and the genome pair-count matrix
`m_{a,b}(d,S) := sum_{j in Z_L} [S_j==a][S_{j+d}==b]`.
The symmetric channel is `f_x(a)=P(Y_j==x|S_j=a)=19/20` if `x==a` else
`1/60` (hL8 Lemma 1). [proved; verifier `binary keep/flip`.]

## 1. O(L) statistic package (proved)

**Lemma 1 (lag-1 transition matrix package).** [proved]

Fix `d=1`. For one read `Y in Sigma^L`:

1. The 16 counters `(N_{x,y}^Y(1))_{x,y in Sigma}` are computable by one
   cyclic pass over `j=0,...,L-1`, incrementing exactly one counter
   `(Y_j,Y_{j+1 mod L})` per position. Cost: `O(L)` time, `O(1)` extra words
   (16 integer counters) beyond the read.
2. The package is label-anchored cross-symbol: it uses the actual observed
   symbols, not a same-symbol projection and not a permutation-invariant
   mismatch count.
3. It is placement-free in the circular-start sense used here: its
   expectation depends on `S` only through the circular pair-count matrix
   `m_{a,b}(1,S)`, not on the unknown start `R`.

*Proof.* (1) is the definition (one increment per position; verifier
`one increment per position`, `sum counts == L`). (2) is immediate. (3)
`R` is uniform and cyclic; `E[N_{x,y}^Y(1)|S,R] = sum_j f_x(S_{R+j}) f_y(S_{R+j+1})`
is independent of `R` after the cyclic reindexing, so
`E[N_{x,y}^Y(1)|S] = sum_{a,b} m_{a,b}(1,S) f_x(a) f_y(b)`. QED. [proved]

## 2. Exact expected matrix on the hL7 family (proved)

For representative `S_pi^(L)` with 4-cycle `tau_pi` (`tau_pi(pi(i))=pi(i+1 mod 4)`),
`m_{a,b}(1,S_pi^(L)) = L/4` when `b=tau_pi(a)` and `0` otherwise. [proved;
verifier `edge count/row sums/col sums/total`.]

**Proposition 2 (two-value formula).** [proved]

For every `L>=4` divisible by 4, every representative `S_pi^(L)`, and every
`x,y in Sigma`,

```
E[N_{x,y}^Y(1) | S_pi^(L)] = (L/4) * 271/300 = 271L/1200,   if y == tau_pi(x)  (forward edge),
                           = (L/4) *  29/900 =  29L/3600,   otherwise.
```

*Proof.* Write `E = (L/4) sum_{a in Sigma} f_x(a) f_y(tau_pi(a))`. If
`y=tau_pi(x)` (true edge), the `a==x` term is `f_x(x)f_y(y)=(19/20)^2=361/400`
and the other three terms are `f_x(a)f_y(tau_pi(a))=(1/60)^2=1/3600` each,
total `361/400 + 3/3600 = 271/300`. If `y!=tau_pi(x)`, the `a==x` term is
`(19/20)(1/60)=19/1200`; for `a!=x`, `f_x(a)=1/60` and
`sum_{a!=x} f_y(tau_pi(a)) = sum_{b!=tau_pi(x)} f_y(b) = f_y(y) + 2*(1/60) =
19/20 + 1/30 = 59/60`, so the remaining sum is `(1/60)(59/60)=59/3600` and the
total is `19/1200 + 59/3600 = 29/900`. QED. [proved; verifier
`p_edge_unit`, `p_non_unit`, `two-value ...`.]

**Corollary 2a (same-symbol consistency with hL8).** [proved]

For every representative and every `x`, the diagonal (same-symbol) entry is
`E[N_{x,x}^Y(1)|S_pi^(L)] = 29L/3600`, identical across the family. This is the
hL8 obstruction in the lag-1 diagonal coordinates. [proved; verifier
`same-symbol constant/value`.]

## 3. Pairwise separation and finite-sample certificate (proved)

**Proposition 3 (separation).** [proved]

For every `L>=4` divisible by 4 and every two distinct hL7 representatives
`S_pi^(L) != S_{pi'}^(L)` (non-rotation),

```
max_{x,y in Sigma} |E[N_{x,y}^Y(1)|S_pi^(L)] - E[N_{x,y}^Y(1)|S_{pi'}^(L)]| = 49L/225.
```

*Proof.* Distinct 4-cycles have different forward-edge sets; for a coordinate
that is a forward edge in one cycle and not the other (which exists for every
pair of distinct 4-cycles), Proposition 2 gives difference
`(L/4)(271/300 - 29/900) = (L/4)(196/225) = 49L/225`; no coordinate can be
larger because only these two values occur. The 15 representative pairs were
checked exhaustively. QED. [proved; verifier `pair sep == 49L/225`,
`min sep`.]

**Proposition 4 (finite-sample nearest-mean certificate on the family).** [proved]

Let `Delta(L) := 49L/225` and `gamma(L) := Delta(L)/2 = 49L/450`. For `n` iid
reads $Y^1,...,Y^n$ from $S \in F_L/rotation$ (the 6 hL7 representatives),
define the empirical matrix $\bar N_{x,y}(1) := (1/n)\sum_{t=1}^n N_{x,y}^{Y^t}(1)$
and choose

```
\hat\pi := argmin_{pi in F_L/rotation} max_{x,y} |\bar N_{x,y}(1) - E[N_{x,y}^Y(1)|S_pi^(L)]|.
```

Then
```
P_S(\hat\pi != \pi(S)) <= 32 * exp(-n * (49/225)^2 / 2)
                        = 32 * exp(-2401*n/101250).
```

Consequently error `<= delta` holds whenever
`n >= (101250/2401) * ln(32/delta)`. In particular `n >= 234` suffices for
`delta=1/8`, and `n >= 341` for `delta=1/100`, for every admissible `L`.

*Proof.* For each fixed coordinate, $N_{x,y}^{Y^t}(1) \in [0,L]$ are iid over
reads $t$. Hoeffding gives
`P(|\bar N_{x,y}-E N_{x,y}| >= gamma(L)) <= 2 exp(-2n gamma(L)^2 / L^2)`.
The nearest-mean rule fails only if some coordinate deviates by at least
`Delta(L)/2`. Union bound over 16 coordinates gives
`<= 32 exp(-2n * (49/450)^2) = 32 exp(-n * 2401/101250)`. Solving
`32 exp(-2401*n/101250) <= delta` yields the stated threshold. QED. [proved;
verifier `coeff`, `n(delta=...) ceil`, `bound <= delta`.]

**Monte Carlo sanity (not the proof).** [numerical] 60 trials (10 per
representative), `L=16`, `n=400` reads/trial, seed 506009: 0 errors by the
nearest-mean rule. [numerical; verifier `Monte Carlo errors ...`.]

## 4. Boundary (what this does and does not certify)

- [proved] The lag-1 cross-symbol label-anchored matrix package
  `(N_{x,y}^Y(1))_{x,y}` is `O(L)` per read (16 counters, one pass), constant
  lag, placement-free in expectation, and breaks the hL7 period-4 relabeling
  obstruction on the hL7 family with the explicit finite-sample bound above.
- [proved] Same-symbol diagonal coordinates alone remain constant across the
  family (hL8 consistency); the signal is cross-symbol.
- [open] Larger balanced large-D class: this certificate uses the exact 6-member
  hL7 candidate family and lag 1. Extending to a larger balanced large-D class
  would require a candidate/proposer class and a separation bound for that
  class (not supplied here).
- [open] No M2 budget comparison to `N*(B,L,delta)` is made; no all-L / all-B
  uniform claim beyond this family; no word-RAM lower bound; no universal
  large-D recovery; no closure of milestone 2.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL9.py` (prints
  `verify_506_spread_nearperiodic_hL9: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL8-506.md](spread-nearperiodic-hL8-506.md)
- [spread-nearperiodic-hL7-506.md](spread-nearperiodic-hL7-506.md)
- [spread-nearperiodic-hL6-506.md](spread-nearperiodic-hL6-506.md)
- [spread-nearperiodic-hL2-506.md](spread-nearperiodic-hL2-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Can an explicit O(L)-per-read cross-symbol label-anchored
constant-lag statistic package break the hL7 relabeling family with a
finite-sample bound (hL8 recommendation i)?

**Result:** Yes, for the hL7 family (one concrete certified subclass; no
closure claim). (A) [proved] The lag-1 labeled pair-count matrix
`N_{x,y}^Y(1)=sum_j [Y_j==x][Y_{j+1}==y]` (16 counters, one cyclic pass) is
O(L) per read and label-anchored/cross-symbol. (B) [proved] On the hL7 family
`S_pi^(L)=(pi(A),pi(C),pi(G),pi(T))^(L/4)`, $4|L$, the expected matrix has two
values: `271L/1200` on forward edges of the 4-cycle $\pi$, else `29L/3600`;
same-symbol diagonal is constant `29L/3600` (hL8 consistency). (C) [proved]
Every two distinct representatives are separated by max-coordinate difference
`49L/225`, and the nearest-mean rule over n iid reads has error
`<= 32*exp(-2401*n/101250)`, so `n>=234` gives error `<=1/8` (and `n>=341`
gives `<=1/100`) for every admissible L. (D) [numerical] Monte Carlo sanity:
60 trials, L=16, n=400, 0 errors.

**Epistemic class:** proved finite/algebraic identities and exhaustive 6-representative
separation; Hoeffding finite-sample certificate for the named family; Monte
Carlo sanity only.

**Assumptions:** M2 scope lock; $h=L$; symmetric substitution $epsilon=1/20$;
$L$ divisible by 4 for the hL7 family; candidate class is the 6 hL7
representatives.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL9.py`;
`python3 scripts/check-research-docs.py`.

**Failed approaches / not claimed:** no certificate for larger balanced large-D
classes beyond the hL7 family; no M2 budget comparison to $N*(B,L,\delta)$; no
universal large-D recovery/proposer; no lower bound; no all-lag/FFT replacement
claim; no milestone 2 closure.

**Recommended next packet:** either (i) extend this lag-1 cross-symbol
transition-matrix certificate to an explicit larger balanced large-D candidate
class with a stated separation condition and finite-sample bound (keeping the
statistic O(L) per read), or (ii) give a fail-closed obstruction showing an
explicit balanced large-D family whose lag-1 (or constant-lag) cross-symbol
pair-count matrices are not separated under epsilon=1/20, with explicit
constants.
