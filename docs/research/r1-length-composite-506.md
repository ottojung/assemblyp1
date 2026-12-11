# R1 length guard and composite check, by porting the audited R2 branch B* (#506)

Status: **research note, partial result, independently audited** (see
`r1-length-composite-audit-506.md`: all five items PASS with display-level
repairs only: take `z0` as a maximiser of `delta_z` in the Lemma 5.1(iii) bad
case, the simulated-read variance is `L + 1 + L/2000`, and `B*` repair 8 is only
partly applied, which is harmless; `B_R1*` is promise-certified on `W_R1`, and
full `X9'` stays open), session 49,
2026-12-11, branch `research/506-s49-r1len-20261211`, base
`origin/optimal-noisy` at `ccda070`. No Lean formalization, no manuscript
claim, no milestone completion. Issue #506, milestone 2, exactly
`eps = 1/20` symmetric substitution, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Milestone 2
remains open.

This note ports the audited R2 branch `B*` of
[r2-length-composite-506.md](r2-length-composite-506.md) (audited in
[r2-length-composite-audit-506.md](r2-length-composite-audit-506.md)) to the
R1 regime `L < h < 6L/5` on the `WinSep` home class `W_R1` of
[regime-r1-cover-506.md](regime-r1-cover-506.md) (audited in
[regime-r1-cover-audit-506.md](regime-r1-cover-audit-506.md)). The short
answers are:

* **The port succeeds.** The R1 branch `B_R1*` of Sec. 3 is
  promise-certified under Definition P on the home class `W_R1` with the
  *same* explicit constants as `B*`: `C0 = 10^8`,
  `N_q(B,L,u) = ceil(1536 B^4 (u+1)/L)` and `c_q = 4096/c_B = 215040000`
  (Theorem 7.1). The only R1-specific change in the branch is the lower
  length guard: `J >= ceil(6L/5)` becomes `J >= L+1` (Sec. 3.1). The upper R1
  edge is not imposed; the deterministic caps `J <= Bcap` and `J <= Kguard`
  are the upper guards (Remark 4.4).
* **The gap lemma ports without change.** Its proof never uses the band, only
  `L >= 400`, `g` `WinSep` with `J <= Kguard`, and `S` a class truth not a
  rotation of `g` with `|S| >= L`. It therefore covers `|S| = L` (the R1
  boundary truth), `|S| = |g|`, `|S| < |g|` and `|S| >> |g|` (Theorem 5.4
  and Sec. 5.6).
* **The R1 boundary is sound.** A truth of length exactly `L` is outside the
  home class `R1 = {h : L < h < 6L/5}` but inside the (P-sound) quantifier.
  The guard `J >= L+1` makes every candidate strictly longer than such a
  truth, which is the "shorter rival" case of the gap lemma; no separate
  argument is needed (Remark 4.3).
* **What is not proved:** `X9'` on the full R1 home class (truths outside
  `W_R1`, and `L < 400`), the uncoupled composite statement `(COMP)`, and
  the exact-evaluation interface `(O3)`. These remain exactly as stated in
  Sec. 8.

Sources read: the scope lock; the research-orchestration rules; the R1
coverage note and its audit; the R2 length-and-composite note and its audit;
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V/`VERIFY_u`, `X1'`-`X5'`, `X2'(c)`, `X5(2)`, `X5(3)`);
[r2-composite-check-506.md](r2-composite-check-506.md) with
[r2-composite-check-audit-506.md](r2-composite-check-audit-506.md)
((V1)-(V3), the pairwise `6N*` bound, the length-only cap obstruction);
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md) (`Clust`,
Theorem 3.7, Lemma 1.4, the amplification repair);
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) Sec. 7
(`X5(2)`, `c_B = 1/52500`); and
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) (`X5(3)`). Where
a note and its audit disagree, the audit's corrected statement is used.

Companion finite verifier:
[`verify_506_r1_length_composite.py`](verify_506_r1_length_composite.py)
(standard library only; exact integer/`Fraction` arithmetic, with series
brackets for `ln 2` and `e`).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | R1 length guards `J >= L+1`, `J <= Bcap`, `J <= Kguard`: deterministic cap `\|g\| <= Bcap`, `\|g\| <= Kguard`, and `B <= Bcap` under `n >= C0 N*` | **PROVED here** (Sec. 4), with the B* audit's factor repair `40/21` |
| 2 | Gap lemma `E_S[d_g]-E_g[d_g] >= delta-bar/4 >= L/(4\|S\|)` for every rival class truth `S`, `\|S\| <= B`, including `\|S\| = L` and `\|S\| >> \|g\|` | **PROVED here by port** (Sec. 5), with the B* audit's Lemma 5.2(a) mgf repair |
| 3 | Branch-coupled `O(nL)` nearest-window-distance test against a Monte Carlo reference, exact integer precision, worst-case caps, at `n >= 10^8 N*` | **PROVED here for `B_R1*`** (Secs. 3, 6); branch-coupled form only |
| 4 | Definition P for `B_R1*` on home class `W_R1` with `C0 = 10^8`, `N_q = ceil(1536 B^4 (u+1)/L)`, `c_q = 215040000` | **PROVED here** (Sec. 7), conditional on the audited `Clust` adaptation |
| 5 | Sample size against the audited `N*` lower bounds in R1 (`X5(2)` at `B > L`, `X5(3)` at `B = L`) | **PROVED here** (Sec. 7.3), explicit ratio `c_q = 4096/c_B` |
| 6 | `X9'` on the full R1 home class `{L < h < 6L/5}` | **NOT PROVED**: `(P-complete)` only on `W_R1`, and `L < 400` is not covered |
| 7 | Uncoupled `(COMP)` for arbitrary simple `g <= B`, exact `(O3)` evaluation | **NOT PROVED**; bypassed in this branch, not constructed |
| 8 | `(LEN)` for the original `Clust` decoder `E` off `W_R1` | **OPEN**; not needed by `B_R1*` because of the cap plus purity certificate |

Headline: `B_R1*` is a promise-certified branch on `W_R1` with `C0 = 10^8`
and `c_q = 215040000`. This discharges the `WinSep` subclass of `X9'`, not
`X9'`, and not milestone 2.

## 1. Setting

### 1.1 Benchmark (source fact)

Fix `L >= 2`. The truth class `C_506 = C_506(L)` consists of primitive
circular DNA words `S` over `{A,C,G,T}` of unknown length `h = |S| >= L`
whose own-length `L`-spectrum fibre is a singleton. Branching is allowed.
Reads are `n` iid oriented uniform-start length-`L` windows of `S`, each
coordinate independently substituted with probability `1/20`:
`q_S(y) = (1/h) sum_{r in Z_h} prod_i K(S_{i+r}, y_i)`, with
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`. The estimator receives
`n, L, delta` and the reads, never `h` or `B`.

For `B >= L` and `0 < delta <= 1/8`,

```
N*(B,L,delta) = inf { n : some (randomized, unrestricted, B,L,delta-dependent)
                 estimator has sup_{S in C_506, |S|<=B}
                 Pr[output not a rotation of S] <= delta }.
```

### 1.2 R1 and the `WinSep` home class

`R1 = {h : L < h < 6L/5}` (`X4` of composition3). The R1 coverage note proves
`L < h < 6L/5` for `W_R1`:

```
W_R1 = {S in C_506 : L >= 400, L < |S| < 6L/5,
        Hamming(W_x,W_y) >= 2L/5 - 1 for all x != y},
```

where `W_x` is the length-`L` window of `S` at start `x`. The separation
condition is abbreviated `WinSep(2/5 - 1/L)`. On `R1` one has `B > L`
automatically for a truth `|S| <= B`, because `|S| > L`; this is what makes
`X5(2)` applicable on the home class.

Two facts from the R1 note are used. First, `WinSep` at `L >= 6` implies
distinct windows and `(L-1)`-mers, primitivity and a singleton fibre
(middle-band3 Lemma 1.4, audited band-free). Second, `W_R1` is nonempty for
every `L >= 400`: the R1 note's Lemma 7.1 (audited PASS) exhibits a `WinSep`
truth at `h = L+1` by an Azuma union bound. The `h = L+1` instance is the R1
boundary closest to `h = L`; it is a legitimate home truth.

### 1.3 Definition P and Definition V

Quoted from composition3 Sec. 3.2 (audited). For every integer `u >= 3`,
`VERIFY_u` is a fixed deterministic predicate on `(C, Y_1..Y_n, L)` with
worst-case `O(nL)` word-RAM work. A branch `q = (H_q, N_q, out_q)` with `out_q`
in worst-case `O(nL)` work and using `VERIFY_u` is **promise-certified** with
constants `C_0 >= 1`, `c_q` if:

* **(P-complete)** for every `S in H_q`, `B >= |S|`, `u >= 3` and
  `n >= N_q(B,L,u)` with `N_q <= c_q N*(B,L,2^-u)`, `out_q` returns a verified
  certificate for a rotation of `S` with probability at least `1-2^-u`;
* **(P-sound)** for every `L >= 2`, `B >= L`, `S in C_506` with `|S| <= B`,
  `u >= 3` and `n >= C_0 N*(B,L,2^-u)`,
  `Pr[out_q returns a verified (g,C) with g not a rotation of S] <= 2^-u`.

### 1.4 Yardstick facts (imported, audited)

With `t = log2(1/delta)`, `c_B = 1/52500`, `c_= = 10^{-8}`:

* `X5(1)`: `N*` is nondecreasing in `B`;
* `X5(2)`: `N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`;
* `X5(3)`: `10^{-8} L(u+ln L) <= N*(L,L,2^-u) <= 15000 L(u+ln L)`;
* `X2'(c)`: `N*(B,L,2^-(u+1)) <= 5 N*(B,L,2^-u)` (not used in the main
  theorem; see Sec. 7.1).

## 2. Imported results at their audited scopes

### 2.1 The R1 `Clust` adaptation

**Imported (R1 coverage note Theorem 4.1, audited PASS with repairs).** Let
`L >= 400`, `t >= 3`, and let `S` satisfy `WinSep(2/5-1/L)` with
`L < |S| < 6L/5`. For every `B >= |S|` and `n >= 192 B^4 t/L` there is a
deterministic length-blind estimator (`Clust` with `G = 64`, amplified as in
middle-band3) receiving `n, L, t` but neither `h` nor `B`, outputting `S` up
to rotation with error at most `2^-t`, in worst-case `O(nL)` word-RAM work.

The proof is the middle-band3 proof with the band's lower edge located: it is
not used, and `h < K` holds in R1 because `K >= 6L/5 > h` for `L >= 400`.
The audit's repairs apply verbatim: the amplification must be `g = t` (or
use the sharper per-copy failure), and the minor gaps A.2.5-A.2.8 are
recorded. In the branch below, `Clust` is run once per block at base
confidence `t0 = 3`; middle-band3 Theorem 3.7 at `t0 = 3` gives per-run
failure at most `1/48` (the theorem's `2^-t` form at `t = 3` is weaker). The
branch does its own `nb`-block majority instead of amplifying inside the
block, so the `g = t` repair is not exercised (Sec. 6.3).

### 2.2 The `B*` gap lemma and purity certificate

**Imported (R2 length-and-composite note Secs. 3-6, audited with repairs).**
The gap lemma and the branch-coupled nearest-distance test are independent of
the R2 band. The audit's verdict is: the gap lemma is PASS for every rival
length, conditional on replacing the Lemma 5.2(a) Hoeffding step by the mgf
bound; the test/work/concentration steps are PASS with the repairs listed in
Sec. 2.4 below. Secs. 5-6 of this note restate the ported statement and proof
for R1, including the repairs, rather than re-import them blindly.

### 2.3 Membership `(V1)-(V3)`

**Imported (composite-check Proposition 3.1, audited PASS).** `(V1)-(V3)` are
decidable in `O(h_g L)` work; any `g` passing them lies in `C_506` with simple
spectrum. In the branch, `h_g = J` and `J <= Bcap <= n` under the relevant
guards, so this is `O(nL)`.

### 2.4 The `B*` audit repairs applied here

1. **Factor in the cap.** `nL/(1000u) >= (C0 c_B/1000) B^4 = (40/21) B^4`, not
   `(40000/21) B^4` (Sec. 4.1). `C0 c_B/1000 = 40/21 >= 1`.
2. **Lemma 5.2(a).** The plain Hoeffding exponent is short by a factor 4;
   replace it by the Markov-mgf bound (Sec. 5.3).
3. **Work accounting.** Compute `n_b, N_A, U, m_A, m', Bcap, Kguard` once
   before the block loop; charge the per-block cycle checks and the one-time
   `K` evaluation; specify bounded-time simulation coins with per-read bias
   at most `tau/100` (or an exact uniform-word primitive), and take Bernstein
   deviations at `0.98 tau` (Sec. 3.3).
4. **Integer forms.** `WinSep` is the integer test `5*dist >= 2L-5`;
   certificate field lengths are checked from the header before any entry
   loop; plurality in `VERIFY_u` means max-count (seeds are not in the
   certificate); header arithmetic saturates (Sec. 3.4).
5. **Sec. 7.3 exponent.** `Bcap^4 <= nL/(1000u) <= n^2` because
   `L <= 1000 u n`, hence `Bcap^2 <= n` and `J^2 L <= nL` (Sec. 3.3).
6. **Lemma 6.1 floors.** `m' = floor(n_b/U)` because `U >= 2`; the factor `L`
   in `nL <= 12u N_A L` is restored; the `Bcap = L` case of
   `1000 Bcap^4 u <= nL` at the completeness scale holds because `B >= L`
   (Sec. 6.1).
7. **Factor 5.** Not used: the theorem is proved directly at interface
   exponent `u` with `C0 = 10^8`; `X2'(c)` is not invoked (Sec. 7.1).
8. **Bernstein.** One-sided form as applied; the third completeness event
   `Ehat > L/20 + tau` is dropped.

### 2.5 The port in one table

| Item | `B*` (R2, audited) | `B_R1*` (R1, this note) |
|---|---|---|
| Home class | `W_band`: `L>=400`, `6L/5<=h<K`, `WinSep` | `W_R1`: `L>=400`, `L<h<6L/5`, `WinSep` |
| Lower length guard | `J >= ceil(6L/5)` | `J >= L+1` |
| Upper length guard | `J <= Bcap`, `J <= Kguard` | same |
| `Clust` block scale | `N_A >= 192B^4/L` at `t0=3` | same |
| `N_q` | `ceil(1536B^4(u+1)/L)` | same |
| `c_q` | `4096/c_B = 215040000` | same |
| `C0` | `10^8` | same |
| Gap lemma | any rival `S<=B` | same; the R1 band is not used |
| `N*` lower bound used for `c_q` | `X5(2)` (`B>L` on `W_band`) | `X5(2)` (`B>L` on `W_R1`) |
| `N*` yardstick at `B=L` | `X5(3)` | same |

## 3. The R1 branch `B_R1*`

### 3.1 Guards and computable caps

`B_R1*` takes `(Y_1..Y_n, L, u)` with interface exponent `u >= 3`. Internal
confidence is `u_int = u+1`, with `nb = u+1` blocks. Guards, in order, each
`ABSTAIN` on failure:

1. `L < 400`: `ABSTAIN` (the R1 `Clust` adaptation and the gap-lemma constants
   are proved for `L >= 400`).
2. `n < L` or `u > n`: `ABSTAIN` (header comparisons; at the promise scale
   both are inactive, Sec. 7.3).
3. Length caps, computed once:

```
Bcap(n,L,u) = max{ L, max{ b >= 0 integer : 1000 * b^4 * u <= n L } },
Kguard(L)   = L * 2^{ceil(L/25)} + L.
```

`Bcap` is computed by binary search on `[0, n+L+1]` with saturated
multiplication capped at `nL+1` (`O(log(n+L))` word operations). `Kguard` has
`O(L)` bits, constructed by a shift in `O(nL)` work under guard 2.

Per block (after the block parameters are computed once), the length guards
are

```
L + 1 <= J <= Bcap,      J <= Kguard.
```

`J >= 2` follows from `J >= L+1 >= 401`. The B* guard `J >= ceil(6L/5)` is
**not** used: in R1 the home truths satisfy `h < 6L/5`, so that guard would
exclude all of them. The upper R1 edge is not imposed (Remark 4.4).

Constants (all checked in the companion script): `C0 = 10^8`,
`c_B = 1/52500`, `1000` in `Bcap`, guard coefficient `100` for the test-read
count, Bernstein constant `A = 25`, gap constant `gamma = 1/4`,
`c_q = 4096/c_B = 215040000`.

### 3.2 Per-block decoding and test

Partition the first `nb * n_b` reads into `nb` consecutive blocks of size
`n_b = floor(n/nb)` (remaining `< nb` reads unused). Block `b` proceeds:

1. **A reads.** `N_A = floor(n_b/2)`. Run `Clust` (audited, `G = 64`,
   `t0 = 3`) on them: seed cap `U = floor((N_A L/192)^{1/4})` (`U = 0` if
   `N_A L < 192`), `m_A = min(floor(N_A/U), K*ceil(60L))` if `U >= 1` else
   `0`. Survivor clusters `1..J` (`J <= min(U, m_A) <= sqrt(N_A)`),
   second-pass assignments of the first `m_A` reads, per-cluster plurality
   majorities `M_1..M_J`. If `U = 0`, `m_A = 0`, or the majorities do not
   form a simple directed cycle spelling a word `g_b`: block failure.
2. **Length guards.** Require `L+1 <= J <= Bcap` and `J <= Kguard`.
3. **B reads (fresh).** `m' = min(floor(n_b/U), n_b - N_A)` reads immediately
   after the A segment (`m' = 0` if `U = 0`). Require the saturated guard
   `m' * L >= 100 * Bcap^3`, else block failure. For each B read compute
   `d_i = min_j Hamming(Y_i, M_j)` by brute force
   (`m' * J * L <= n_b * L` since `m' <= n_b/U` and `J <= U`). Let
   `Dbar = (1/m') sum d_i`.
4. **Simulated reference.** Generate `m'' = m'` fresh reads from the candidate
   law `q_{g_b}` (uniform window of `g_b`, then 5% symmetric substitution;
   branch coins, independent of the block reads given `g_b`), using
   bounded-time coins as in Sec. 3.3. Compute their nearest-majority
   distances by the same brute force and `Ehat = (1/m'') sum`.
5. **Purity test.** With `tau = sqrt(25L/m')`, accept the block iff
   `Dbar <= Ehat + 2 tau`. In integers: `S_B - S_sim <= 0` or
   `(S_B - S_sim)^2 <= 100 L m'`, where `S_B, S_sim` are the integer distance
   sums. No floating point.

Canonicalize each successful block's `g_b` by least rotation (`O(J)` letter
comparisons). If strictly more than `nb/2` successful blocks share one
canonical word `g`, that is the candidate; otherwise `ABSTAIN`. Finally check
`WinSep(g)` with the integer test `5*dist >= 2L-5` for every pair of distinct
windows (`O(J^2 L)` once; `J <= Bcap` and `J >= L+1` imply `Bcap > L`, so
Sec. 3.3 applies). On failure `ABSTAIN`; else return `(g,C)` with certificate
`C` from the first majority block.

### 3.3 Work

Parameters (`n_b, N_A, U, m_A, m', Bcap, Kguard`, thresholds) are computed
once: `O(log n + L)` word operations, `O(nL)` under guard 2.

Per block: `Clust` `O(N_A L)` (audited Lemma 3.2); B distances and simulated
distances `O(m' J L) <= O(n_b L)` each; simulation generation `O(m' L)` (with
bounded-time coins below); cycle check `O(J L)`. Summing over `nb` blocks,
`O(nb * n_b * L) = O(nL)`. Canonicalization and Boyer-Moore majority:
`O(nb * J) <= O(nb * sqrt(N_A)) <= O(n)` letter operations. The one-time
`K = ceil(L sqrt(V^L))` (or `Khat = L 2^{L/25}+1 >= K`) costs `O(L^2)` or
`O(L)` bits, `O(nL)` under `n >= L`.

Final `WinSep` check: `J >= L+1` and `J <= Bcap` give `Bcap > L`, so the
maximiser term of `Bcap` applies: `1000 Bcap^4 u <= nL`. Then
`Bcap^4 <= nL/(1000u) <= n^2` because `L <= 1000 u n` (guards `n >= L`,
`u >= 3`), hence `Bcap^2 <= n` and `J^2 L <= Bcap^2 L <= nL`. This is the B*
audit's corrected exponent chain.

**Bounded-time simulation coins.** To have a literal worst-case bound, a
simulated read is generated from a fixed number of random words rather than
by unbounded rejection: `b` bits per coordinate and `r` bits for the start,
chosen so that the per-read total variation from `q_{g_b}` is at most
`tau/(100L)`. Per coordinate, partitioning `[0,2^b)` into a keep interval and
four substitute intervals gives TV at most `4*2^{-b}`; the start word mod
`J` gives TV at most `J/2^r`. Since `tau >= sqrt(25L/n)`, `b, r = O(log(nL))`
and each is `O(1)` words in the word-RAM model. The simulated mean `mu'`
then satisfies `|mu' - E_g| <= tau/100`, and the Bernstein deviations in
Sec. 6 are taken at `0.98 tau` around `mu'` (equivalently `0.99 tau` around
`E_g`), whose exponent `(0.98)^2 * 25/3 = 8.003 >= 8` still closes both
budgets. (Alternatively, exact uniform word generation may be
taken as a primitive; the branch uses the bounded-bias construction.)

Total: worst-case `O(nL)` word-RAM for all `n >= 1` (degenerate blocks fail
in `O(1)` each, `nb <= n` by guard 2, so `O(n)` there).

### 3.4 Certificate and `VERIFY_u`

The certificate `C` contains: block index `b*`, `J`, `m_A`, `m'`, the word
`g`, the majorities `M_1..M_J`, the cluster assignment of each of the first
`m_A` A reads of block `b*`, and the `m'` simulated reads.

`VERIFY_u(C, Y, L)` at interface exponent `u` is the fixed deterministic
predicate:

1. **Header checks first, saturated:** `L >= 400`, `n >= L`, `u >= 3`,
   `u <= n`; recompute `Bcap` and `Kguard`; require
   `J in [L+1, min(Bcap,Kguard)]`, `m_A <= N_A`, `m' <= n_b - N_A`,
   `m'*J <= n_b`, `m'*L >= 100*Bcap^3`; exact field lengths: exactly `J`
   majorities of length `L`, exactly `m_A` assignments in `[1,J]`, exactly
   `m'` simulated reads of length `L`. Reject before reading entries if any
   fails.
2. **Recompute:** plurality of each `M_j` in its assigned A reads as the
   max-count predicate (`O(m_A L)`); the simple-cycle spelling is a rotation
   of `g` (`O(JL)`); `WinSep(g)` as `5*dist >= 2L-5` (`O(J^2L)`, only reached
   when `J >= L+1`, whence `Bcap > L` and the bound above applies); B and
   simulated distances from the certificate reads
   (`O(m' J L) <= O(n_b L)` each); the integer purity test.

Total `O(nL)` on branch-produced certificates. This is the B* audit's
repair (ii): the branch runs internally at `u+1` (`nb = u+1` blocks) while
the interface exponent of `VERIFY_u` and Definition P is `u`; `VERIFY_u`
recomputes the internal test, so no monotonicity of tests in the exponent is
needed. Deterministic `(V1)-(V3)` plus `WinSep` force any accepted `g` to be a
simple-spectrum `WinSep` member of `C_506` (Sec. 2.3 and middle-band3
Lemma 1.4).

## 4. Length guards

### 4.1 The deterministic cap

**Lemma 4.1 (cap; proved here, with the B* audit's factor repair).** Every
`g` returned by `B_R1*` satisfies `|g| <= Bcap(n,L,u)` and
`|g| <= Kguard(L)` deterministically. Under the promise
`n >= C0 N*(B,L,2^-u)` with `C0 = 10^8`, one has `B <= Bcap(n,L,u)`.

*Proof.* The first sentence is the per-block guard plus the majority (the
returned word is a block word). For the second: if `B = L`, then
`Bcap >= L = B` by the `max`. If `B > L`, `X5(2)` gives
`N* >= c_B B^4 u/L`, hence

```
nL/(1000u) >= C0 c_B B^4 / 1000 = (40/21) B^4 >= B^4,
```

so `B` belongs to the set defining `Bcap` and `B <= Bcap`. The audited note
displayed `(40000/21)B^4` by dropping the `/1000`; the correct factor is
`40/21`, and `C0 c_B/1000 = 40/21 >= 1`. `[]`

### 4.2 `K <= Kguard`

**Lemma 4.2 (proved here, importing the audited inequality).** For
`L >= 400`, `K = ceil(L sqrt(V^L)) <= Kguard(L)`.

*Proof.* `sqrt(V) <= 1027/1000` since `(1027/1000)^2 = 1054729/10^6 >=
3307/3136`, and `(1027/1000)^25 <= 2` (exact integer inequality, verifier).
Hence `sqrt(V)^L <= 2^{L/25} <= 2^{ceil(L/25)}` and
`K <= L*2^{ceil(L/25)} + 1 <= Kguard`. `[]`

Consequently `J <= Kguard` implies `J <= 4L 2^{L/25+1}`, used for `eps_L`
and the TV term.

### 4.3 The R1 boundary near `h = L`

Three length ranges meet at the bottom of R1:

* `h = L` (`R0`, not in R1): outside the home class, but inside the
  (P-sound) quantifier for every `B >= L`.
* `h = L+1, ..., ceil(6L/5)-1` (`R1`): home truths, including the `h = L+1`
  boundary where `WinSep` truths exist (R1 note Lemma 7.1).
* `h >= 6L/5` (`R2` and above): outside the home class, inside (P-sound).

The guard `J >= L+1` is exactly the lower R1 edge (integer lengths): a home
truth has `J = h > L`, so it passes. For a truth `S` with `|S| = L`, every
passing candidate has `J >= L+1 > |S|`; this is the "rival shorter than `g`"
case of the gap lemma, where an all-good configuration would force `J | h`
and hence `J <= h`, a contradiction, so a bad index exists and the
combinatorial bound `delta-bar >= L/h = 1` applies (Lemma 5.1(iii), case 1).
No R1-specific separation of `h = L` is needed. The same holds for
`|S| = L` when `B > L`.

### 4.4 The upper R1 edge

The branch does **not** impose `J < ceil(6L/5)`. The home truths satisfy it,
so completeness is unaffected; and the purity certificate is length-agnostic
(the gap lemma covers every `J <= Kguard`), so imposing it would only
strengthen soundness. The deterministic upper guards are `Bcap` and
`Kguard`. If one prefers a literal R1-shaped candidate set, adding
`J < ceil(6L/5)` leaves every constant in Theorems 5.4, 6.1, 6.2 and 7.1
unchanged.

## 5. The gap lemma

### 5.1 Setting

Fix `L >= 400`, a candidate `g` with `WinSep(2/5-1/L)` and
`J = |g| <= Kguard`, and any truth `S in C_506` not a rotation of `g`, with
`h = |S| >= L`. (The band `h < 6L/5` is **not** used; this is why the lemma
covers `h = L`, `h = J`, `h < J` and `h >> J`.) For a read `y`, let
`d_g(y) = min_x Hamming(y, W_x^g)`. For a clean window `w`, let
`e(w) = E[d_g(Y)]` with `Y` a noisy read of `w`. Let `w_z` be the windows of
`S` (`z in Z_h`), `delta_z = dist(w_z, {W_x^g})`, `x(z)` a nearest window of
`g`, and `delta-bar = (1/h) sum_z delta_z`.

### 5.2 Lemma 5.1 (`delta`-sequence; proved here, all rival lengths)

(i) `|delta_{z+1} - delta_z| <= 1` for all `z`.
(ii) If `delta_z, delta_{z+1} < 7L/50`, then `x(z+1) = x(z)+1` in `Z_J`
(the nearest window is unique).
(iii) `delta-bar >= L/h`.

*Proof.* (i) With `x = x(z)`, compare `w_{z+1}` with `W_{x+1}^g`: the last
`L-1` coordinates of `W_x^g` are the first `L-1` of `W_{x+1}^g`, so
`dist(w_{z+1}, W_{x+1}^g) <= delta_z + 1`; symmetrically in the other
direction. This is valid for all `h, J`.

(ii) Uniqueness: any other window is at distance at least
`(2L/5-1)-delta_z > (13/50)L-1 > 7L/50 > delta_z` from `w_z` when
`L > 25/3`. If `x(z+1) != x(z)+1`, then
`dist(W_{x(z)+1}^g, W_{x(z+1)}^g) <= (delta_z+1)+delta_{z+1} <
(7/25)L+1 < 2L/5-1` for `L > 50/3`, contradicting `WinSep`.

(iii) If some `delta_{z0} >= 7L/50`, put `P = max_z delta_z >= 7L/50`. By
(i), `delta_{z0+i} >= P-i` for `0 <= i < P`. The indices are distinct mod
`h` because `P <= L <= h` (here `h >= L` is used, including `h = L`), so
`sum_z delta_z >= P(P+1)/2 >= L` for `L >= 4650/49`, in particular
`L >= 400`.

If all `delta_z < 7L/50`, (ii) gives `x(z) = x0+z` in `Z_J` for all `z`;
wrapping around `Z_h` forces `J | h` and, nearest windows being unique,
`delta_z = dist(w_z, W_{x0+z}^g)`. Summing, `sum_z delta_z =
L * #{j : S_j != g_{x0+j}}`, since each letter position lies in exactly `L`
windows. The count is at least `1`: `0` would make `S` a repetition of `g`,
imprimitive if `h > J` (excluded from `C_506`) and a rotation of `g` if
`h = J` (excluded by hypothesis). Hence `sum_z delta_z >= L` and
`delta-bar >= L/h`. `[]`

**R1 remark.** At `h = L` and `J > h`, the all-good case is impossible
(`J | h` would give `J <= h`), so it reduces to the first case; the proof
above is uniform.

### 5.3 Lemma 5.2 (per-window means; proved here with the audit repair)

(a) `e(v_x) <= L/20` and `e(v_x) >= L/20 - J L 2^{-L/3}` for every window
`v_x` of `g`.
(b) If `dist(w, {W_x^g}) = delta < 7L/50` with nearest window `v`, then
`e(w) >= L/20 + (14/15) delta - eps_L`, where
`eps_L := J L 2^{-(109/1000)L+6/5} <= 1/50` for `L >= 400`.
(c) If `delta >= 7L/50`, then `e(w) >= delta - L/20`.

*Proof.* (a) Upper: `d_g(Y) <= dist(Y,v_x)`, mean `L/20`. Lower: as in the
audited note,
`d_g(Y) >= dist(Y,v_x) - sum_{x'!=x} (dist(Y,v_x)-dist(Y,v_{x'}))_+`,
and each summand is at most `L * P(dist(Y,v_{x'}) <= dist(Y,v_x))`. The
audited proof bounded this probability by a Hoeffding exponent
`-(162/625)L`, which is too strong by a factor 4 (audit Sec. 2.2). Replace it
by the Markov-mgf estimate: at `delta = 0` the per-position mgf factors of
(b) are `1` on positions where `v_x = v_{x'}` and at most `2^{-6/5}` where
they differ (the type-11 factor). Hence

```
P(dist(Y,v_{x'}) <= dist(Y,v_x)) <= (2^{-6/5})^{dist(v_x,v_{x'})}
  <= 2^{-(6/5)(2L/5-1)} <= 2^{-L/3}
```

for `L >= 90/11` (exponent `(6/5)(2L/5-1) >= L/3`). Summing over the `J`
windows gives the stated lower bound.

(b) With `v` the nearest window to `w`, `E[dist(Y,v)] = L/20 + (14/15)delta`
(per position `1/20` on agreements and `59/60` on disagreements). For
`x' != v`, bound `P(dist(Y,v_{x'}) <= dist(Y,v))` by the mgf at `s = 1`:
with clean letter `a = w_i`, `b = v_i`, `c = v_{x',i}`,

* `b = c`: factor `1`;
* `a = b != c`: `(19/20)e^{-1}+e/60+1/30 <= 2^{-6/5}`;
* `a = c != b`: `(19/20)e+e^{-1}/60+1/30 <= 2^{29/20}`;
* `a` neither: `19/20+(e+e^{-1})/60+1/60 <= 2^{1/25}`

(all with the exact bracket `27/10 <= e <= 28/10`, verifier). The position
counts satisfy `dist(v,v') >= 2L/5-1` and the number of positions with
`a != b` is `delta`. Optimizing the counts (audit Sec. 2.2: the worst case is
all replacement positions of the `a = b != c` type) gives

```
P <= 2^{[-(12/25)L + 6/5 + (53/20)delta]}
```

so for `delta <= 7L/50` the exponent is at most
`[-(109/1000)L + 6/5]`. Summing over `J <= 4L 2^{L/25+1}` windows gives
`eps_L <= 4L^2 2^{-(69/1000)L+11/5} <= 1/50` for `L >= 400` (endpoint plus
the monotone ratio `((L+1)/L)^2 2^{-31/500} <= 1`; verifier).

(c) `d_g(Y) >= delta - dist(Y,w)` by the triangle inequality against every
window of `g`, and `E[dist(Y,w)] = L/20`. `[]`

### 5.4 Lemma 5.3 (frequency total variation; proved here)

Let `beta` be the fraction of `z` with `delta_z >= 7L/50` and `freq` the
empirical distribution of `x(z)` over `Z_J`. Unless `beta = 0` (then `freq`
is exactly uniform by Lemma 5.1(ii)), `TV(freq, uniform_J) <=
beta(J/2+1)`.

*Proof.* Good indices form maximal cyclic runs; within a run `x(z)`
increments by `1`, so a run of length `ell` contributes at most `J` to
`sum_x |visits_x - ell/J|`. The number of runs is at most the number of bad
indices `beta h`. The bad part contributes at most `2 beta h` to the `L1`
distance; divide by `2h`. `[]`

### 5.5 Theorem 5.4 (gap; proved here)

`E_S[d_g] - E_g[d_g] >= delta-bar/4 >= L/(4h)`.

*Proof.* Decompose

```
E_S[d_g] - E_g[d_g]
  = avg_z [e(w_z) - e(v_{x(z)})] + (avg_z e(v_{x(z)}) - avg_x e(v_x)).
```

Second term: at least
`-TV(freq,uniform) * (max_x e(v_x) - min_x e(v_x)) >= -TV * J L 2^{-L/3}` by
Lemma 5.2(a). If `beta > 0`, `beta <= delta-bar/(7L/50)` and `TV <= beta J`
(Lemma 5.3, `J >= 2`), so the term is at least
`-(50/7) delta-bar J^2 2^{-L/3} >= -delta-bar/1000` (using
`J <= 4L 2^{L/25+1}`; verifier). If `beta = 0` the term is `0`.

First term: good `z` with `w_z != v_{x(z)}` contribute at least
`(14/15)delta_z - eps_L` (Lemma 5.2(b) minus `e(v) <= L/20`); good `z` with
`w_z = v_{x(z)}` contribute `0`. The number of good indices with
`w_z != v_{x(z)}` is at most `sum_good delta_z` (each such `delta_z >= 1`), a
fraction at most `delta-bar_good`. Bad `z` contribute at least
`delta_z - L/10 >= (2/7)delta_z` (Lemma 5.2(b)(c)). Averaging,

```
first term >= (14/15 - eps_L) delta-bar_good + (2/7) delta-bar_bad
            >= (2/7 - 1/50) delta-bar.
```

Subtracting the TV term,

```
>= (2/7 - 1/50 - 1/1000) delta-bar = (1853/7000) delta-bar >= delta-bar/4.
```

Lemma 5.1(iii) gives `delta-bar >= L/h`. `[]`

### 5.6 What the port covers, and what it does not

* **`h = L`.** Covered: the combinatorial case splits on `J | h`; since
  `J >= L+1 > h`, the all-good case is impossible and `delta-bar >= 1`.
* **`h >> J`.** Covered: in the all-good case `J | h` and the letter count is
  at least one, so `delta-bar = L/h` (tight for a near-periodic truth, one
  letter defect in a repetition of `g`); in the bad case
  `delta-bar >= P(P+1)/(2h)`.
* **`h < J`.** Covered: the all-good case is impossible, the bad case applies.
* **`h = J`.** Covered: the all-good case forces `S` to be a rotation of `g`
  (excluded), so the count is at least one.
* **Not used:** `h < 6L/5`, `WinSep(S)`, `S in W_R1`. The rival may be any
  class truth `|S| <= B`, separated or not, in any regime.

## 6. Purity test: per-block bounds and majority

Condition throughout on the A reads of a block, hence on `g_b`, its
majorities, `J`, `m'`. B reads and simulation reads are independent given the
A reads. Write `E_g = E_g[d_g]` for the candidate `g_b` when it is `WinSep`,
and `E_S[d_{g_b}]` for the truth. Let `tau = sqrt(25L/m')`.

**Variance fact.** Conditional on a start, `d_g(Y)` changes by at most `1`
per noise coordinate, so Efron-Stein gives `Var(d_g(Y) | start) <= L`;
unconditionally `Var(d_g(Y)) <= L + Var_x(e(v_x)) <= L+1`, since the range of
`e(v_x)` is at most `J L 2^{-L/3} <= 1/100` (Lemma 5.2(a)). For the
bounded-bias simulation the variance is at most `L+2`: the TV perturbation
`tau/(100L)` per read changes the first two moments by at most `O(L/1000)`.
Bernstein gives, for an average of `m'` independent copies with mean `mu`,

```
P(|avg - mu| >= 0.98 tau) <= exp(-(0.98)^2 m' tau^2/(2Var + (2/3)L tau))
  <= exp(-8),
```

because `m' tau^2 = 25L`, `tau <= 1/40` (from `m' >= 100 Bcap^3/L >=
100 L^2`), and the denominator is at most `2(L+1) + (2/3)L/40 <= 3L`.

### 6.1 Lemma 6.1 (per-block completeness; proved here)

On `W_R1` at `n >= 1536*nb*B^4/L` (`nb = u+1`), each block succeeds (exact
majorities, all guards, purity pass) with probability at least `1-1/24`,
independently across blocks.

*Proof.* At this scale `n_b = floor(n/nb) >= 8(192B^4/L) - 1 >=
4(192B^4/L)` and `N_A = floor(n_b/2) >= 192B^4/L` (since `192B^4/L >= 1`
for `B >= L >= 400`). The audited `Clust` adaptation (Sec. 2.1) at `t0 = 3`
gives exact majorities (`J = h`, `g_b` a rotation of `S`, `WinSep`) with
probability at least `1-1/48`. On that event the guards pass: `J = h` lies in
`(L, 6L/5)`, so `J >= L+1`; `h <= B <= Bcap` (Lemma 4.1 argument with
`nL/(1000u) >= (1536/1000)B^4 >= B^4`); `h < K <= Kguard` (Lemma 4.2). The
`m'` guard holds by the B* chain: `U >= B >= 2` (audited ceiling), so
`m' = floor(n_b/U) >= n_b/U - 1 >= 2*192^{1/4} N_A^{3/4} L^{-1/4} - 1 >=
7X'-1` with `X' = N_A^{3/4} L^{-1/4} >= 1`, while `Bcap^3/L <= X'/20` (from
`1000 Bcap^4 u <= nL <= 12u N_A L`, i.e. `Bcap^4 <= 3N_A L/250`, and
`(3/250)^{3/4} <= 1/20`; verifier; the `Bcap = L` case holds because
`nL >= 1536(u+1)B^4 >= 1000u L^4`). Hence `7X'-1 >= 5X' >= 100 Bcap^3/L`.
Conditional on the exact event, majorities are the true windows,
`E_g[d_g] <= L/20`, B reads are fresh reads of `S`, and simulation reads are
fresh reads of `q_{g_b} = q_S` with the same mean structure. The three
one-sided Bernstein events (with the `0.98 tau` repair) each have probability
at most `exp(-8) <= 1/256`; off their union `Dbar <= Ehat + 2tau` and the cap
passes. Total failure at most `1/48 + 3/256 <= 1/24`. Independence across
blocks is by disjoint read sets and independent coins. `[]`

### 6.2 Lemma 6.2 (per-block soundness; proved here)

Fix `b` and condition on its A reads. Let `F_b` be the event that block `b`
outputs a word `g_b` that is `WinSep`, not a rotation of the truth `S`, and
passes the purity test. Under the promise `n >= C0 N*(B,L,2^-u)`
(`C0 = 10^8`, `|S| <= B`), if the deterministic guards pass and `g_b` is
`WinSep` not a rotation of `S`, then `P(F_b | A reads) <= 1/20`. Hence
`P(F_b) <= 1/20` unconditionally, and the `F_b` are independent across
blocks.

*Proof.* If a guard fails, or `g_b` is not a simple cycle word, or not
`WinSep`, or a rotation of `S`, then `F_b` is empty. Assume the guards pass
and `g_b` is `WinSep`, not a rotation of `S`. By Lemma 4.1,
`|S| <= B <= Bcap` under the promise, so the `m'` guard gives
`m' >= 100 Bcap^3/L >= 100|S|^3/L`; also `m' >= 100L^2`, so `tau <= 1/40`.
Simulation reads are independent of B reads given the A reads, with mean
`E_g` and variance at most `L+1`; Bernstein gives
`P(Ehat > E_g + 0.99 tau | A) <= exp(-8) <= 1/256` (0.98 tau around
`mu'`, using `mu' <= E_g + tau/100`). On
`Ehat <= E_g + 0.99 tau` the test threshold is at most `E_g + 2.99 tau`. By
Theorem 5.4, `E_S[d_{g_b}] >= E_g + delta-bar/4` with `delta-bar >= L/|S|`
(Lemma 5.1(iii)). Moreover `3tau <= delta-bar/8`: `tau^2 = 25L/m' <=
L^2/(4|S|^3)` (from `m' >= 100|S|^3/L`) and `(delta-bar/24)^2 >=
(L/(24|S|))^2 = L^2/(576|S|^2)`, and `L^2/(4|S|^3) <= L^2/(576|S|^2)` iff
`|S| >= 144` (verifier; `|S| >= L >= 400`). So a purity pass needs
`Dbar <= E_S[d_{g_b}] - delta-bar/8` (deviation at least
`delta-bar/8 = (gamma/2) delta-bar` with `gamma = 1/4`). Hoeffding for
`[0,L]`-bounded summands:

```
P <= exp(-2m'(delta-bar/8)^2/L^2) <= exp(-m'/(32|S|^2))
   <= exp(-25/8) <= 1/22,
```

using `delta-bar >= L/|S|`, `m'/|S|^2 >= 100|S|/L >= 100` and
`e^{25/8} >= 22` (verifier). Total at most `1/22 + 1/256 <= 1/20`.
Independence across blocks as in Lemma 6.1. `[]`

Note the proof uses no upper bound on `|S|` other than `|S| <= B <= Bcap`
under the promise, and no lower bound on `|S|` other than `|S| >= L`. It
covers `|S| = L` and `|S| >> |g|`.

### 6.3 Majority amplification

For `p < 1/2`, `P(Bin(nb,p) >= nb/2) <= exp(-nb D(1/2||p))`. Completeness
failure is at most `exp(-nb D(1/2||1/24))` with
`D(1/2||1/24) = (1/2)ln(144/23) >= ln 2` (iff `144 >= 92`), i.e. at most
`2^{-nb} = 2^{-(u+1)} <= 2^-u`. Soundness failure (at least `nb/2` blocks
with `F_b`) is at most `exp(-nb D(1/2||1/20))` with
`D(1/2||1/20) = (1/2)ln(100/19) >= ln 2` (iff `100 >= 76`), i.e. at most
`2^-u`.

## 7. The R1 branch under Definition P

### 7.1 Exponent convention and constants

The branch is run at interface exponent `u` (Definition P/V), with
`nb = u+1` internal blocks. Majority failure is charged in probability at
`2^{-(u+1)} <= 2^-u`. `VERIFY_u` is the fixed predicate of Sec. 3.4 at
interface `u`, recomputing the internal test; no monotonicity of tests in the
exponent is used. `L < 400` abstains. The factor `5` of `X2'(c)` is **not**
used: `Bcap` is defined at interface `u`, Lemma 4.1 applies `X5(2)` at
`t = u` directly, and Lemma 6.2's hypothesis is the interface promise
`n >= C0 N*(B,L,2^-u)`. The `u -> u+1` shift is paid only in probability
(`nb = u+1` blocks), never in a sample threshold at `2^{-(u+1)}`. This is the
B* audit's corrected reading of Sec. 7.1 of the R2 note.

### 7.2 Theorem

**Theorem 7.1 (proved here on the stated imports).** Let
`H_q = W_R1 = {S in C_506 : L >= 400, L < |S| < 6L/5, WinSep(2/5-1/L)}`.
The branch `B_R1*` of Sec. 3, with `VERIFY_u` of Sec. 3.4, worst-case `O(nL)`
word-RAM work, is promise-certified under Definition P with

```
C0 = 10^8,
c_q = 4096/c_B = 215040000,
N_q(B,L,u) = ceil(1536 B^4 (u+1)/L).
```

*Proof.* **(P-complete)** Lemma 6.1 plus majority amplification (Sec. 6.3)
gives a verified rotation of `S` with probability at least `1-2^-u` for
`n >= N_q`. On `W_R1` one has `B >= |S| > L`, so `X5(2)` applies:
`N_q <= 2*1536 B^4(u+1)/L = 3072 B^4(u+1)/L <= 4096 B^4 u/L <=
(4096/c_B) N*` (`(u+1) <= 4u/3` for `u >= 3`; the ceil is absorbed by the
factor `2` since `1536 B^4(u+1)/L >= 1`).

**(P-sound)** For `L < 400` the branch abstains. For `L >= 400`, a verified
wrong return requires a strict majority of blocks outputting the same wrong
`WinSep` word `g*` and passing the purity test, i.e. at least `nb/2` events
`F_b` (the final `WinSep` check forces `g*` to be `WinSep`). Lemma 6.2 and
the Chernoff bound (Sec. 6.3) give probability at most `2^-u` at
`n >= C0 N*(B,L,2^-u)`. Work is Sec. 3.3. `[]`

### 7.3 Sample size against the audited lower bounds in R1

On the home class `W_R1`, `B > L`, so the applicable lower bound is `X5(2)`:
`N* >= c_B B^4 u/L`. The comparison is

```
N_q <= 3072 B^4 (u+1)/L <= 4096 B^4 u/L = (4096/c_B) N*
     = 215040000 N*,
```

with equality at `u = 3` in the middle step. This is the same `c_q` as B*.
At the R1 boundary `B = L` (which is not in `W_R1`, but is in the
(P-sound) quantifier), the yardstick is `X5(3)`:
`10^{-8} L(u+ln L) <= N*(L,L,2^-u) <= 15000 L(u+ln L)`. The promise
`n >= C0 N* >= L(u+ln L)` makes the guards `n >= L` and `u <= n` inactive
and gives `Bcap >= L` (Lemma 4.1, `B = L` case); no `N_q` comparison is
needed for `(P-sound)`. The `B = L` Theta bound is thus used exactly where
it applies.

### 7.4 What is discharged of `X9'`

`X9'` asks for a promise-certified branch with home class
`H_9 = {S in C_506 : L < |S| < 6L/5}` (all `L >= 2`), `N_9 <= c_9 N*`,
(P-complete) on all of `H_9`, (P-sound), and `O(nL)` work.

Discharged by Theorem 7.1: a promise-certified branch with the smaller home
class `W_R1 = {L >= 400, L < h < 6L/5, WinSep}`, `C0 = 10^8`,
`c_q = 215040000`, `N_q = ceil(1536 B^4 (u+1)/L)`. In composition3's status
table this closes the `X9'` row only for its `W_R1` subclass: the
`(P-complete)` entry "`h`-correct on subclasses; verified form OPEN; all of
`R1` OPEN" becomes "verified form and (P-sound) PROVED on `W_R1`; all of
`R1` still OPEN".

Not discharged: (P-complete) on `R1 \ W_R1` (non-`WinSep` truths, and all
`L < 400`), which `B_R1*` cannot cover because its final `WinSep` check
rejects every non-`WinSep` word. A separate branch (or a different decoder
and certificate) is still required for full `X9'`.

## 8. Exact remaining open statements

1. **(COMP_R1^unc) uncoupled composite test.** There are absolute `C0` and
   a worst-case `O(nL)` test `Psi(Y_1..Y_n,g,u)` such that for all
   `L >= 400`, `B >= L`, `u >= 3`: soundness for all `S,g in C_506` with
   `|S|,|g| <= B`, `g` simple-spectrum, `g` not a rotation of `S`, and
   `n >= C0 N*(B,L,2^-u)`: `Pr_{q_S}[accept] <= 2^-u`; completeness for all
   `g in W_R1`, `B >= |g|`, `n >= 192 B^4 u/L`:
   `Pr_{q_g}[accept] >= 1-2^-u`. The branch-coupled test of Sec. 3 is not
   such a `Psi`: it consumes the winning block's A assignments, B indices
   and simulated reads, and its soundness is proved only for the majority
   branch output.
2. **`(O3)` exact evaluation.** A deterministic `O(L)`-per-read word-RAM
   evaluation of `q_g(y)` with precision sufficient for likelihood-sum
   signs. Open; bypassed, not constructed, no lower bound claimed.
3. **Full `X9'` home class.** `(P-complete)` on `R1 \ W_R1` and a verified
   form for `L < 400`. The residual `Rem_R1` of the R1 coverage note is
   nonempty at small `L` (the `h = 127` witness) and open at `L >= 400`.
4. **`(LEN_R1)` for the original `Clust` decoder.** The open statement of the
   R1 coverage note Sec. 6.5 is unchanged; `B_R1*` does not need it because
   the cap `Bcap` is deterministic and the case `B < |g| <= Bcap` is handled
   by the purity certificate (Theorem 5.4 is length-agnostic).

## 9. Finite verifier

`python3 docs/research/verify_506_r1_length_composite.py` checks, with exact
`Fraction`/integer arithmetic and rational series brackets for `ln 2` and
`e`:

* **A:** `e in [27/10,28/10]`, `ln 2 in [0.693,0.7]`;
  `ln 2 >= 45472/65625` (the `c_B` reduction).
* **B:** R1 arithmetic: `6L/5 > L`; `L+1 < 6L/5` for `L >= 6`;
  `ceil(6L/5)-1 >= L+1`; the integer boundary cases at `L = 400, 401`;
  `|R1| = 5, 19` at `L = 30, 100`.
* **C:** `C0*c_B/1000 = 40/21 >= 1`; `c_q = 4096*52500 = 215040000`;
  `3072(u+1) <= 4096u` at `u = 3` (equality) and for `u = 3..1000`;
  `N_q` argument at least `1`.
* **D:** `sqrt(V) <= 1027/1000`, `(1027/1000)^25 <= 2` (exact integers), so
  `K <= Kguard`.
* **E:** gap-lemma thresholds: `4650/49 <= 400`; `(7/25)400+1 <
  (2/5)400-1`; `25/3 < 400`; `50/3 < 400`; `1853/7000 >= 1/4`;
  `144 <= 400`; the `h = L` bad-index count `P(P+1)/2 >= L` at `P = 7L/50`
  for `L = 400`.
* **F:** per-window mgf constants: type-11 `<= 2^{-6/5}` (exact fifth
  power), type-10 `<= 27/10 <= 2^{29/20}`, type-01 `<= 51/50 <= 2^{1/25}`;
  the Hoeffding-insufficiency check `81/1250 < 693/3000`; the mgf repair
  `(11/75)400 >= 6/5`.
* **G:** decay endpoints: `eps_L(400) <= 1/50`; TV coefficient
  `<= 1/1000`; the common monotone ratio with exponents `31/500` and
  `19/75` at `L = 400`.
* **H:** Bernstein/Hoeffding budgets: `e^{25/8} >= 22`, `e^8 >= 512`,
  `25/3 >= 8`, `1/22+1/256 <= 1/20`, `1/48+3/256 <= 1/24`;
  Chernoff conditions `100 >= 76`, `144 >= 92`.
* **I:** floors and work: `192^{1/4} >= 37/10`;
  `(3/250)^{3/4} <= 1/20`; `400 <= 1000*3*400`; the `WinSep` integer-form
  equivalence `5d >= 2L-5` iff `d >= 2L/5-1` on an integer grid.
* **J:** pairwise context constants: `3(u-2) >= u` (`u >= 3`);
  `192(u+1) <= 256u`; the dyadic identity
  `1-(1-2^{1-u})^2 = 2^{2-u}(1-2^{-u})`.
* **K:** R1 nonemptiness constants: `49L^2/(800h) > 49L/960` for
  `h < 6L/5`, and `2 ln 400 < 49*400/960` (using `400 < 512` and
  `ln 2 < 0.7`).

Finite checks are evidence for the finite instances and endpoint
inequalities; the universal statements (`L >= 400`, all `B`, all `u`, all
rival truths) are the arguments in Secs. 4-7.

## Ledger

* **Question.** For R1 truths (`L < h < 6L/5`) at `eps = 1/20`, port the
  audited R2 branch `B*` (deterministic length guards, branch-coupled
  nearest-window-distance composite test with a Monte Carlo reference, and
  the gap lemma `E_S[d_g]-E_g[d_g] >= L/(4|S|)`) so as to prove (P-sound)
  and (P-complete) on a home class, with explicit `C0`, `N_q`, a sample-size
  check against the audited `N*` lower bounds, `O(nL)` work, and the B*
  audit repairs applied.
* **Result.** The port succeeds on `W_R1` (the `WinSep` R1 subclass). The
  R1-specific guard change is `J >= L+1` (instead of `J >= ceil(6L/5)`);
  the caps `J <= Bcap`, `J <= Kguard`, the gap lemma and the purity test are
  unchanged and valid for every rival `|S| <= B`, including `|S| = L` and
  `|S| >> |g|`. Theorem 7.1: `B_R1*` is promise-certified under Definition P
  on `W_R1` with `C0 = 10^8`,
  `N_q = ceil(1536 B^4 (u+1)/L)`, `c_q = 4096/c_B = 215040000`. Full `X9'`,
  the uncoupled `(COMP)` and `(O3)` remain open.
* **Epistemic class.** Analytical proof by port and adaptation, importing
  the audited R1 `Clust` adaptation and the audited `B*` gap/purity results
  at their stated scopes; exact finite computations (companion verifier);
  explicit open statements. Not independently audited, no Lean, no
  milestone completion.
* **Assumptions.** The #506 benchmark and scope lock; exactly `eps = 1/20`;
  Definition P/V of composition3 (audited); R1 `Clust` adaptation at its
  audited repaired scope (`t0 = 3`, `G = 64`, amplification repair not
  exercised); `X5(2)` with `c_B = 1/52500`, `X5(3)`; standard Hoeffding,
  Bernstein, Efron-Stein and Chernoff inequalities as stated; bounded-time
  simulation coins (or an exact uniform-word primitive).
* **Evidence.** Proofs in Secs. 3-7;
  `verify_506_r1_length_composite.py`; the audited notes cited at section
  level (`regime-r1-cover-506.md`, `r2-length-composite-506.md`,
  `composition3-promise-506.md`, `r2-composite-check-506.md` and their
  audits).
* **Failed approaches.** Carrying the B* guard `J >= ceil(6L/5)` into R1
  would exclude every R1 home truth (the R1 band lies below `6L/5`). Plain
  Hoeffding for Lemma 5.2(a) is short by a factor 4 (repaired by the mgf
  bound). Recomputing `U`/`Bcap` per block breaks the literal `O(nL)` bound
  (parameters computed once). Unbounded rejection sampling for simulation
  coins has no worst-case bound (bounded-bias coins specified). Deriving
  `|g| <= B` from length alone is impossible (audited length-only cap
  refutation); the purity certificate is needed and is used. Claiming
  full-`X9'` coverage from `W_R1` would be an overclaim; it is not made.
* **Recommended next packet.** (i) Independent audit of this port,
  especially the R1 guard change, the `h = L` boundary in Lemma 5.1(iii),
  and the `m'` guard chain. (ii) A (P-complete) branch on `R1 \ W_R1`
  (non-`WinSep` truths) or a covering theorem emptying the residual at
  `L >= 400`. (iii) Uncoupled `(COMP)` from `(Y,g,u)` alone, or `(O3)`
  restricted to branch-produced simple candidates with precision.
* **Branch and commit.** `research/506-s49-r1len-20261211`; this note and
  its verifier are committed on that branch (signed commits in the branch
  history). Base `origin/optimal-noisy` at `ccda070`.
