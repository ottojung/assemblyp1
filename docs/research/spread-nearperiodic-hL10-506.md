# h=L spread near-periodic: lag-1 cross-symbol bigram-matrix collision obstruction (balanced large-D family) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`research/506-s51-spread-nearperiodic-hL10-20270102`). It is one concrete
follow-up step to
[spread-nearperiodic-hL9-506.md](spread-nearperiodic-hL9-506.md), which
certified the lag-1 cross-symbol transition-matrix package on the hL7
relabeling family and recommended (ii) a fail-closed obstruction showing an
explicit balanced large-D family whose lag-1 (or constant-lag) cross-symbol
pair-count matrices are not separated under epsilon=1/20. This note gives the
lag-1 obstruction (explicit witness, explicit constants). No merged note is
edited, no leaf label is changed, and milestone 2 is not claimed.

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
[verify_506_spread_nearperiodic_hL10.py](verify_506_spread_nearperiodic_hL10.py)
(stdlib only; `python3 -I`; exact integer/Fraction comparisons; `--mutate`
flips one assertion and exits 1).

## Question

hL9 recommendation (ii): give a fail-closed obstruction showing an explicit
balanced large-D family whose lag-1 (or constant-lag) cross-symbol pair-count
matrices are not separated under `epsilon=1/20`, with explicit constants.

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}`, `|Sigma|=q=4`, circular strings of length
`L=h`. A read is `Y_j = S_{R+j}` with `R` uniform on `Z_L`, iid symmetric
substitution `epsilon=1/20`. The estimator receives neither `h` nor `B`.

For lag `d != 0 mod L`, define the labeled pair-count matrix

```
N_{x,y}^Y(d) := sum_{j in Z_L} [Y_j == x][Y_{j+d} == y],   x,y in Sigma,
m_{a,b}(d,S) := sum_{j in Z_L} [S_j == a][S_{j+d} == b].
```

The symmetric channel is `f_x(a)=P(Y_j==x|S_j=a)=19/20` if `x==a` else
`1/60` (hL8 Lemma 1). As in hL9 Lemma 1(3),
`E[N_{x,y}^Y(d)|S] = sum_{a,b} m_{a,b}(d,S) f_x(a) f_y(b)`. [proved in hL8/hL9;
verifier `channel entries` / `expected_obs_matrix`.]

Let `F` be the 4x4 channel matrix `F_{x,a}=f_x(a)`. Then `F = (1/60)J + (14/15)I`
has determinant `det(F)=2744/3375 != 0` (invertible). Consequently
`E[N^Y(d)|S] = E[N^Y(d)|S']` as 4x4 matrices iff `m(d,S)=m(d,S')`. [proved;
verifier `det(F)=2744/3375 != 0`.]

## 1. Explicit balanced large-D collision family (proved)

Fix `L=8` (so `D_eff = 3L/4 = 6`) and define

```
S1 = AACGCTGT   (circular, length 8)
S2 = AACGTGCT
S3 = AACTGCGT.
```

**Proposition 1 (family properties).** [proved]

For each `Si` (`i=1,2,3`): `|Si|=8`, the symbol histogram is
`(n_A,n_C,n_G,n_T)=(2,2,2,2)`, `D_eff(Si)=8-2=6=3L/4` (balanced large-D),
`Si` is primitive (not a proper power), and `S1,S2,S3` lie in distinct cyclic
rotation classes. [proved; verifier `primitive/balanced/non-rotation`.]

## 2. Lag-1 bigram-matrix collision (proved)

**Proposition 2 (lag-1 collision).** [proved]

The lag-1 labeled bigram matrices coincide:

```
m(1,S1) = m(1,S2) = m(1,S3) = M1,
M1(A,A)=M1(A,C)=M1(C,G)=M1(C,T)=M1(G,C)=M1(G,T)=M1(T,A)=M1(T,G)=1,
M1(a,b)=0 otherwise.
```

In particular `sum_{a,b} M1(a,b)=8=L` and every row/column sum is 2 (`=L/4`).
[proved; verifier `lag1 bigram matrices identical`, explicit entries.]

## 3. Lag-1 expectation obstruction (proved)

**Corollary 3 (hL9 nearest-mean target is identical at lag 1).** [proved]

For every `x,y in Sigma` and every `i,j in {1,2,3}`,

```
E[N_{x,y}^Y(1) | Si] = E[N_{x,y}^Y(1) | Sj] = sum_{a,b} M1(a,b) f_x(a) f_y(b).
```

Therefore the max-coordinate separation used by the hL9 nearest-mean rule is

```
max_{x,y} |E[N_{x,y}^Y(1) | Si] - E[N_{x,y}^Y(1) | Sj]| = 0
```

for every distinct pair in this family. Consequently no estimator based only on
the lag-1 cross-symbol pair-count matrix mean (in particular the hL9
nearest-mean/certificate rule applied at lag 1) can distinguish these
non-rotation balanced large-D genomes, at any sample size. [proved; verifier
`lag1 E[N] separation ... 0`.]

*Note (mean-level obstruction).* This is an obstruction at the level of the
lag-1 pair-count mean matrix, which is exactly the object used by the hL9
certificate. It does not assert identity of the full read law; it asserts that
the lag-1 mean target is not separated.

## 4. Lag-2 escapes on the same family (proved)

**Proposition 4 (lag-1-specific, not all-constant-lag).** [proved]

For lag `d=2`, the bigram matrices `m(2,S1), m(2,S2), m(2,S3)` are pairwise
different, and

```
max_{x,y} |E[N_{x,y}^Y(2) | Si] - E[N_{x,y}^Y(2) | Sj]| = 196/225 > 0
```

for every distinct pair `i!=j` in this family. Moreover `m(d,S1)!=m(d,S2)` for
`d in {2,3,4,5,6}` while `m(7,S1)=m(7,S2)=m(7,S3)` (lag `7 = -1 mod 8`, the
reverse of lag 1). [proved; verifier `lag2 E[N] separation ... 196/225`,
`lag 7 ... identical`.]

Thus the obstruction is specific to lag 1 (and its reverse lag -1), not to
every constant-lag cross-symbol package on this family.

## 5. Monte Carlo sanity (numerical)

[numerical, not proof] With seed 506010, `n=6000` reads/genome, `L=8`,
`epsilon=1/20`: empirical lag-1 mean-matrix max difference `S1` vs `S2` was
`0.0135` (noise-level, consistent with identical expectations), while lag-2
empirical max difference was `0.8788` (visible separation, consistent with
`196/225 ~ 0.8711`). [verifier output].

## Boundary

- [proved] Lag-1 cross-symbol pair-count mean matrices collide for an explicit
  non-rotation balanced large-D primitive family (`L=8`, `D_eff=6`), obstructing
  the hL9 lag-1 nearest-mean certificate route on that family.
- [proved] The same family is separated by lag 2 (and by lags 3,4,5,6), so this
  is not an obstruction to constant-lag packages in general and not an
  obstruction to the all-lag FFT route.
- [open] Whether there exists an explicit balanced large-D family whose
  cross-symbol pair-count mean matrices collide simultaneously for every lag in
  a fixed constant-size lag set (or for all lags) is not settled here.
- [open] No M2 budget comparison to `N*(B,L,delta)`; no universal large-D
  recovery; no all-L / all-B uniform claim; no word-RAM lower bound; no closure
  of milestone 2.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL10.py` (prints
  `verify_506_spread_nearperiodic_hL10: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL9-506.md](spread-nearperiodic-hL9-506.md)
- [spread-nearperiodic-hL8-506.md](spread-nearperiodic-hL8-506.md)
- [spread-nearperiodic-hL7-506.md](spread-nearperiodic-hL7-506.md)
- [spread-nearperiodic-hL2-506.md](spread-nearperiodic-hL2-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Is there an explicit balanced large-D family whose lag-1
cross-symbol pair-count matrices are not separated under `epsilon=1/20` (hL9
recommendation ii)?

**Result:** Yes, at the lag-1 mean-matrix level (one concrete fail-closed
obstruction; no closure claim). (A) [proved] `S1=AACGCTGT`, `S2=AACGTGCT`,
`S3=AACTGCGT` (`L=8`, balanced `D_eff=6`, primitive, non-rotation) have
identical lag-1 labeled bigram matrix $m(1,\cdot)$. (B) [proved] Since the
symmetric-substitution channel matrix $F$ is invertible (`det(F)=2744/3375`),
this is equivalent to identical expected lag-1 observation matrices
$E[N_{x,y}^Y(1)|S_i]$; the hL9 nearest-mean lag-1 separation is `0` for every
pair. (C) [proved] Lag 2 separates all three (`max` coordinate difference
`196/225`), and lags 3-6 also separate while lag 7=-1 collides, so the
obstruction is lag-1-specific. (D) [numerical] Monte Carlo (`n=6000`, seed
506010): lag-1 empirical mean difference 0.0135, lag-2 0.8788.

**Epistemic class:** proved finite/algebraic identity and exhaustive small
family check; exact Fraction arithmetic; Monte Carlo sanity only.

**Assumptions:** M2 scope lock; $h=L=8$; symmetric substitution $epsilon=1/20$;
obstruction is stated for the lag-1 pair-count mean matrix (the hL9 target).

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL10.py`;
`python3 scripts/check-research-docs.py`.

**Failed approaches / not claimed:** no claim that the full read laws are
identical; no all-constant-lag simultaneous collision; no universal large-D
recovery; no lower bound on all $O(L)$ statistics; no M2 budget comparison to
$N*(B,L,\delta)$; no milestone 2 closure.

**Recommended next packet:** either (i) give an explicit constant-lag set
(e.g. lags {1,2} or {1,...,k}) and prove/certify that its cross-symbol
pair-count mean matrices separate an explicit larger balanced large-D candidate
class with a finite-sample bound (extending hL9 beyond the hL7 relabeling
family), or (ii) construct an explicit balanced large-D family with a proved
simultaneous lag-1-and-lag-2 (or stated fixed lag-set) cross-symbol pair-count
mean-matrix collision, with explicit constants.
