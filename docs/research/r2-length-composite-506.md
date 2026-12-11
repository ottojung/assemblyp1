# Closing (LEN) and (COMP) for the R2 branch by a purity certificate (#506)

Status: **research note, partial result, independently audited** (see
`r2-length-composite-audit-506.md`: the length caps, the gap lemma for every
rival length, the `O(nL)` test and branch `B*` pass with stated repairs, among
them a Hoeffding exponent in Lemma 5.2(a) that is too strong by a factor 4 and a
corrected factor-5 paragraph; `B*` is promise-certified on `W_band`, and `X8'`
stays open on the rest of R2), session 49,
2026-12-11, branch `research/506-s49-r2len-20261211`, base
`origin/optimal-noisy`. No Lean formalization, no manuscript claim, no
milestone completion. Milestone 2 remains open.

This note answers the packet on the R2 middle-band branch at exactly
`eps = 1/20`. The short answers are:

* **(1) (LEN): replaced by a deterministic branch-side cap, proved
  here.** The original (LEN) for the audited decoder `E` off `W_band`
  is neither proved nor refuted here. The new branch `B*` of Sec. 3
  abstains unless the candidate length satisfies
  `|g| <= Bcap(n,L,u)` and `|g| <= Kguard(L)` (computable guards,
  Sec. 3), so every returned length obeys the deterministic cap
  (LEN*) of Sec. 4. Under the promise `n >= C0 N*` one has
  `B <= Bcap`, so the cap does not exclude home lengths. The case
  `B < |g| <= Bcap` left open by the cap is closed by the purity
  test of Sec. 6, not by length information.
* **(2) (COMP): proved here in branch-coupled form; exact `(O3)`
  evaluation is bypassed, not constructed.** For branch-produced
  candidates — simple spectrum, `WinSep`, length at most `Bcap` —
  Sec. 6 gives an `O(nL)` test based on the mean Hamming distance
  to the nearest candidate window (the max term of the likelihood,
  Sec. 6.1), compared with a Monte Carlo reference simulated from
  the candidate itself. Test and simulation reads are capped at
  `m' <= n_b/U` per block (Sec. 3), which is what makes the
  brute-force nearest-window computation `O(nL)` overall; all
  arithmetic is exact integer arithmetic (Sec. 3.4). The key input
  is the gap lemma of Sec. 5: for a `WinSep` candidate `g` and any
  rival truth `S` not a rotation of `g`,
  `E_S[d_g] - E_g[d_g] >= (1/4) * mean_z delta_z >= L/(4|S|)`,
  where `delta_z` is the distance from the `z`-th window of `S` to
  the window set of `g`. The original (COMP) for arbitrary simple
  `g <= B` with a test `Psi(Y,g,u)` is **not** proved in that
  generality; Sec. 8 states exactly what is and is not claimed
  about `(O3)` and about the exact GLR cost.
* **(3) Audit repairs applied; resulting branch stated in Sec. 7.**
  The `u -> u+1` shift is charged the factor `5` of `X2'(c)` when
  the internal lemmas are quoted at exponent `u+1` (Sec. 7.1); the
  internal exponent is reconciled with `VERIFY_u` by defining the
  branch at interface exponent `u` with `nb = u+1` blocks and
  `VERIFY_u` recomputing the winning block's test (Sec. 3.4); the
  branch abstains for `L < 400` (Sec. 3.1). With these, `B*` is
  promise-certified under Definition P with home class `W_band`,
  `C0 = 10^8` and `c_q = 215040000` (Sec. 7). This is the
  `WinSep` subclass of `X8'`; it does not discharge `X8'` on the
  full residual band `R2 \ W_band`, which remains open.

Sources read: the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V/`VERIFY_u`, `X1'`-`X5'`, in particular `X2'(c)` and
`X5(2)`-`X5(3)`);
[middle-band-certified-branch-506.md](middle-band-certified-branch-506.md)
with [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
(Definition P, Lemma 5.3, the score-test failures);
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md)
(Theorem 6.1, clustering `Clust`, Lemma 1.3 m-sequences, Lemma 1.4);
[regime-r2-promise-check-506.md](regime-r2-promise-check-506.md) with
[regime-r2-promise-check-audit-506.md](regime-r2-promise-check-audit-506.md);
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
Sec. 7 (`X5(2)`);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) (`X5(3)`).
The composite-check note `r2-composite-check-506.md` on branch
`research/506-s49-compchk-20261211` and its independent audit
`r2-composite-check-audit-506.md` on branch
`research/506-s49-ccaudit-20261211` were read in full; their
Theorem 2.6 (pairwise bound), Proposition 3.1, Lemma 3.2 and
Theorems 4.1-4.2 are used only at the scopes their audit confirms
(Sec. 2). Where a note and its audit disagree, the audit's corrected
statement is used.

Companion finite verifier:
[`verify_506_r2_length_composite.py`](verify_506_r2_length_composite.py)
(standard library only; exact `Fraction`/integer arithmetic; `ln 2`
and `e` bracketed by series with explicit tails; 51 checks).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | (LEN) for the audited decoder `E` off `W_band` | **OPEN** (neither proved nor refuted here) |
| 2 | (LEN*) deterministic cap `\|g\| <= Bcap` and `\|g\| <= Kguard` for the new branch `B*`, with `B <= Bcap` under the promise | **PROVED here** (Sec. 4) |
| 3 | Gap lemma for `WinSep` candidates: `E_S[d_g]-E_g[d_g] >= delta-bar/4 >= L/(4\|S\|)` | **PROVED here** (Sec. 5) |
| 4 | `O(nL)` purity/nearest-distance test with Monte Carlo reference, exact integer precision, worst-case caps, at `n >= 10^8 N*` | **PROVED here** (Secs. 3, 6), branch-coupled form only |
| 5 | Original (COMP) for all simple `g <= B` via `Psi(Y,g,u)` | **NOT PROVED** in that generality (Sec. 8) |
| 6 | Exact `(O3)` per-read evaluation of `q_g` | **OPEN**; bypassed here, not constructed; no lower bound claimed |
| 7 | Fastest known exact rigorous composite (GLR) cost | `O(4^{Bcap} nL)` with `(O3)` (upper bound imported from the audited composite-check note, no lower bound) |
| 8 | Definition P for `B*` on home class `W_band` | **PROVED here** (Sec. 7), conditional on the audited clustering theorem at its repaired scope |
| 9 | Definition P for R2 on the full home class `X8'` | **NOT PROVED**; residual `R2 \ W_band` open |

## 1. Setting

Benchmark and scope lock as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
`eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`; `C_506 = C_506(L)` primitive circular words,
`h = |S| >= L >= 2`, singleton own-length `L`-spectrum fibre;
`p_S` the length-`L` window law, `q_S = K^{tensor L} p_S` the read
law; `n` iid uniform-start oriented reads; estimator gets neither
`h` nor `B`; `t = log2(1/delta)`, integer exponent `u >= 3` with
`delta = 2^-u` in Definition P.

```
N*(B,L,delta) = inf{ n integer : some (randomized, unrestricted,
    B,L,delta-dependent) estimator has sup_{S in C_506, |S|<=B}
    Pr[output not a rotation of S] <= delta }.
```

Imported yardstick facts (composition3 `X5`, audited):
`N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L` with the explicit safe
constant `c_B = 1/52500` (`X5(2)`; the derivation
`(ln 2)/(684 v5)`, `v5 = 45472/855`, gives `>= 1/52500`, verifier
block V3), and `10^-8 L(u+ln L) <= N*(L,L,2^-u) <= 15000 L(u+ln L)`
(`X5(3)`); `N*` nondecreasing in `B`; and `X2'(c)`:
`N*(B,L,2^-(u+1)) <= 5 N*(B,L,2^-u)` (five-fold majority).

The home class is the audited `WinSep` band (middle-band3
Definition 1.2, audited with repairs)

```
W_band = {S in C_506 : L >= 400, 6L/5 <= |S| < K,
          Hamming(W_x,W_y) >= 2L/5 - 1 for all x != y},
K = ceil(L sqrt(V^L)),  V = 3307/3136.
```

Definition P and Definition V are quoted in composition3 Sec. 3.2
(audited): a branch with `VERIFY_u` (Definition V) is
promise-certified with `C0, c_q` if (P-complete) holds on its home
class `H_q` at `N_q <= c_q N*`, and (P-sound) holds for all `S`
with `|S| <= B` at `n >= C0 N*(B,L,2^-u)`.

## 2. What is imported from the composite-check note and its audit

The composite-check note (branch `research/506-s49-compchk-20261211`)
proved the pairwise part at `n >= 6 N*` with no cross-length `(US)`
and reduced (P-sound) for R2 to (LEN) + (COMP). Its independent
audit (`research/506-s49-ccaudit-20261211`) returned PASS or PASS
with repairs on every item except the exact-window refutation
(conditional, below). This note imports, at the audited scopes:

* **Theorem 2.6 / Corollary 2.7 (pairwise bound).** For every class
  pair `|S|,|T| <= B`, `n0 = N*(B,L,2^-u)` satisfies
  `n0 D(q_S,q_T) >= ((u-2) ln 2)/2`, hence the pair-knowing Bayes
  test has both errors `<= 2^-u` at `n >= 6 n0`. Repairs applied
  here: Lemma 2.2's test reads "declare `Q` iff `q >= p`" (the
  audited proof's direction; the note's statement had `P`/`Q`
  interchanged), and `C0 = 6` is the minimal *integer* for this
  argument at `u = 3` (sharp real threshold `~5.03`); the displayed
  bound `C0 >= 2u/(u-2)` as a real lower bound is not used. This
  pairwise bound is context only: the `B*` proof below does not
  use it (the gap lemma of Sec. 5 replaces it for `WinSep`
  candidates).
* **Proposition 3.1 (membership check).** (V1)-(V3) force a returned
  `g` into `C_506` with simple spectrum in `O(nL)` deterministic
  work. **PASS** in the audit; used in Sec. 3.
* **Lemma 3.2 (length-only caps).** No sub-check depending only on
  `(|g|,n,L,u)` certifies `|g| <= B`. **PASS** in the audit. The
  guard of Sec. 4 is therefore a cap at `Bcap(n,L,u)`, not a
  certificate of `|g| <= B`; the remaining length gap is closed
  statistically in Sec. 6.
* **Theorems 4.1-4.2 and Sec. 4.3 (GLR cost).** `B`-known composite
  at `C0 = 1` unrestricted (PASS); list version conditional on
  `(O3)` (PASS conditional); exact GLR cost `O(4^{Bcap} nL)` with
  `(O3)` as an upper bound with no lower bound claimed (PASS as an
  upper bound). Sec. 8 uses these at exactly those scopes.
* **Sec. 4.4(a) score-only refutation at `L = 2`** (PASS at its
  stated scope; not an `L >= 400` refutation).
* **Sec. 4.4(b) exact-window-count refutation: FAIL as stated**
  (audit Sec. 5.5): correct at the decoder completeness scale
  `n_q`, but `(P-sound)` there needs `n_q >= C0 N*`, i.e. an
  `X5(5)`-type upper bound that is open. The corrected conditional
  statement is recorded here and not used: the test of Sec. 6 uses
  Hamming distances to nearest windows, not exact-window counts,
  so neither the refutation nor its missing premise applies to it.
* **Proposition 4.3 repairs (audit Sec. 6.2), applied in Sec. 7:**
  (i) one exponent step `u -> u+1` costs a factor `5` in `N*` via
  `X2'(c)`, not `2` (the `2` is only the union bound
  `2·2^{-(u+1)} = 2^-u`); (ii) the branch's internal exponent is
  reconciled with `VERIFY_u` by running the branch at interface
  exponent `u` with internal confidence `u+1` and defining
  `VERIFY_u` to recompute the internal test; (iii) an `ABSTAIN`
  guard for `L < 400` is added, since (LEN)/(COMP) were stated for
  `L >= 400` while (P-sound) quantifies over all `L >= 2`.

Clustering import (audited middle-band3, with its audit's repairs):
`Clust` with `G = 64`, base confidence `t0 = 3` recovers the exact
window multiset of every `W_band` truth from `N >= 192 B^4/L` reads
(`192 = G·t0`) with error at most `1/48 = 2^-3/6`, in `O(NL)`
worst-case work (middle-band3 Theorem 3.7, audit Sec. A PASS with
repairs, Sec. F corrected tails). The aggregation repair of audit
Sec. F.3(i) is used: `nb = u_int` blocks (not `ceil(u_int/3)`)
with strict-majority agreement, each block at base confidence
`t0 = 3`. Theorem 6.1's statement at that repaired aggregation is
what Sec. 7 imports; the original `g = ceil(t/3)` amplification
(Lemma 3.8 as stated) was **FAIL** in the audit and is not used.

## 3. The branch `B*`

### 3.1 Guards and computable caps

`B*` takes `(Y_1..Y_n, L, u)` with interface exponent `u >= 3`
(the branch is run by the composition selector at its exponent
`U = ti + s`; here `u` denotes that exponent). Internal confidence
is `u_int = u+1`, with `nb = u+1` blocks. Guards, in order, each
`ABSTAIN` on failure:

1. `L < 400`: `ABSTAIN` (audit repair (iii); `O(1)`).
2. `n < L` or `u > n`: `ABSTAIN` (`O(1)` header comparisons; at the
   promise scale `n >= 1536 B^4(u+1)/L >= u` and `n >= L`, so both
   are inactive there).
3. Length cap (computed below): `Bcap = Bcap(n,L,u)`.

```
Bcap(n,L,u) = max{ L, max{ b >= 0 integer : 1000 * b^4 * u <= n L } },
Kguard(L)   = L * 2^{ceil(L/25)} + L.
```

`Bcap` is computed by binary search on `[0, n+L+1]` with saturated
multiplication capped at `nL+1` (`O(log(n+L))` word operations).
`Kguard` has `O(L)` bits (`O(L/log(nL))` words), constructed by a
shift in `O(nL)` work under guard 2. Lemma 4.2 below shows
`K <= Kguard`, so the home band passes the `Kguard` guard.

Constants used throughout (all verified in the companion script):
`C0 = 10^8` (interface (P-sound) constant), `c_B = 1/52500`,
`1000` in `Bcap`, guard coefficient `100` for the test-read count
(Sec. 3.2), Bernstein constant `A = 25`, gap constant `gamma = 1/4`.

### 3.2 Per-block decoding and test

Partition the first `nb * n_b` reads into `nb` consecutive blocks
of size `n_b = floor(n/nb)` (remaining `< nb` reads unused). Block
`b` (independent reads, independent simulation coins) proceeds:

1. **A reads.** `N_A = floor(n_b/2)` reads. Run `Clust` (audited,
   `G = 64`, `t0 = 3`) on them: seed cap
   `U = floor((N_A L/192)^{1/4})` (`U = 0` if `N_A L < 192`),
   `m_A = min(floor(N_A/U), K·ceil(60L))` if `U >= 1` else `0`.
   Survivor clusters `1..J` (`J <= min(U, m_A) <= sqrt(N_A)`),
   second-pass assignments of the first `m_A` reads, per-cluster
   plurality majorities `M_1..M_J` (ties keep the seed letter).
   If `U = 0` or `m_A = 0` or the majorities do not form a simple
   directed cycle spelling a word `g_b` (checks (V1)-(V3) of the
   composite-check note, Proposition 3.1): block failure.
2. **Length guards.** Require `ceil(6L/5) <= J <= Bcap`,
   `J <= Kguard`, and `J >= 2`. (Home truths have `J = h` in this
   range, Sec. 7.)
3. **B reads (fresh).** `m' = min(floor(n_b/U), n_b - N_A)` reads
   immediately after the A segment in the block (`m' = 0` if
   `U = 0`). Require the guard `m' * L >= 100 * Bcap^3`
   (saturated integer check), else block failure. For each B read
   compute `d_i = min_j Hamming(Y_i, M_j)` (brute force:
   `m' * J * L <= n_b * L` since `m' <= n_b/U` and `J <= U`;
   this cap is the worst-case cap of the packet). Let
   `Dbar = (1/m') sum d_i`.
4. **Simulated reference.** Generate `m'' = m'` fresh reads from
   the candidate law `q_{g_b}` (uniform window of `g_b`, then 5%
   symmetric substitution; branch coins, independent of the block
   reads given `g_b`): `O(m'L)` coin operations. Compute their
   nearest-majority distances by the same brute force
   (`O(m'JL) <= O(n_b L)`) and `Ehat = (1/m'') sum`.
5. **Purity test.** With `tau = sqrt(25L/m')`, accept the block iff
   `Dbar <= Ehat + 2 tau`. The test is the exact integer test
   `S_B - S_sim <= 0` or `(S_B - S_sim)^2 <= 100 L m'`, where
   `S_B, S_sim` are the integer distance sums (since
   `(2 tau)^2 = 100L/m'` and `m'' = m'`). No floating point.

Canonicalize each successful block's `g_b` by least rotation
(`O(J)` letter comparisons). If strictly more than `nb/2`
successful blocks share one canonical word `g`, `g` is the
candidate; otherwise `ABSTAIN`. Finally check `WinSep(g)`:
pairwise Hamming distance at least `2L/5 - 1` between distinct
windows of `g` (`O(J^2 L)`, once; `J <= Bcap <= n` gives
`O(nL)`, Sec. 7.3). On failure `ABSTAIN`; else return `(g, C)`
with certificate `C` from the first majority block (Sec. 3.4).

### 3.3 Work

Per block: `Clust` `O(N_A L)` (audited Lemma 3.2, input size
`N_A`); B distances and simulated distances `O(m'JL) <= O(n_b L)`
each; simulation generation `O(m'L)`. Sum over blocks
`O(nb * n_b * L) = O(nL)`. Canonicalization and Boyer-Moore
majority: `O(nb * sqrt(N_A)) <= O(sqrt(nb n)) <= O(n)` letter
operations (using `J <= sqrt(N_A)`). Final `WinSep` check
`O(nL)` (Sec. 7.3). Guards and caps `O(nL)` as above. Total
worst-case `O(nL)` word-RAM for all `n >= 1` (degenerate blocks
fail in `O(1)` each, `nb <= n` by guard 2, so `O(n)` there).

### 3.4 Certificate and `VERIFY_u`

The certificate `C` contains: block index `b*`, `J`, `m_A`, `m'`,
the word `g`, the majorities `M_1..M_J`, the cluster assignment
of each of the first `m_A` A reads of block `b*`, and the `m'`
simulated reads. `VERIFY_u(C, Y, L)` (Definition V, at interface
exponent `u) is the fixed deterministic predicate: header checks
first (`L >= 400`, `n >= L`, `u >= 3`, `u <= n`, recompute `Bcap`
and `Kguard`, `J` in `[ceil(6L/5), min(Bcap,Kguard)]`, `m_A <= N_A`,
`m' <= remaining`, `m'*J <= n_b`, `m'*L >= 100*Bcap^3`, all with
saturated arithmetic, rejecting before reading entries if any
fails); then plurality of each `M_j` in its assigned A reads
(`O(m_A L)`), simple-cycle spelling is a rotation of `g`
(`O(JL)`), `WinSep(g)` (`O(J^2L)`, only reached when
`J >= 6L/5`, whence `Bcap > L` and the bound of Sec. 7.3 applies),
B distances and simulated distances from the certificate reads
(`O(m'JL) <= O(n_b L)` each, by the checked `m'*J <= n_b`), and
the integer purity test of step 5. Total `O(nL)` on
branch-produced certificates (envelope checks precede all reads
of entries). This is the reconciliation of audit repair (ii):
the branch runs internally at `u+1` (`nb = u+1` blocks, failure
`2^{-(u+1)}` by majority, Sec. 6) while the interface exponent of
`VERIFY_u` and of Definition P is `u`; `VERIFY_u` includes the
internal test, so no monotonicity of internal tests in the
exponent is needed.

Deterministic `(V1)-(V3)` plus `WinSep` force any accepted `g`
to be a simple-spectrum `WinSep` member of `C_506` (Proposition
3.1 of the composite-check note, audited PASS; `WinSep` implies
simple by middle-band3 Lemma 1.4).

## 4. (LEN*) the deterministic length cap

**Lemma 4.1 (cap; proved here).** Every `g` returned by `B*`
satisfies `|g| <= Bcap(n,L,u)` and `|g| <= Kguard(L)`,
deterministically. Moreover, under the promise
`n >= C0 N*(B,L,2^-u)` with `C0 = 10^8`, `B <= Bcap(n,L,u)`.

*Proof.* The first sentence is guard 2 of Sec. 3.2 applied
per block plus the majority (the returned word is a block word).
For the second: if `B = L`, `Bcap >= L = B` by the `max`. If
`B > L`, `X5(2)` gives `N* >= c_B B^4 u/L`, so
`nL/(1000u) >= (C0 c_B/1000) B^4 = (40000/21) B^4 >= B^4`
(`C0 c_B = 10^8/52500 = 40000/21 >= 1000`, verifier), hence
`floor((nL/(1000u))^{1/4}) >= B` (for integer `B`,
`floor(x^{1/4}) >= B` iff `x >= B^4`). `[]`

**Lemma 4.2 (`K <= Kguard`; proved here).** For `L >= 400`,
`K = ceil(L sqrt(V^L)) <= Kguard(L)`.

*Proof.* `sqrt(V) <= 1027/1000` since `(1027/1000)^2 =
1054729/10^6 >= 3307/3136` (verifier), and
`(1027/1000)^25 <= 2` (verifier, exact integer inequality), so
`sqrt(V)^L <= 2^{L/25} <= 2^{ceil(L/25)}` and
`K <= L·2^{ceil(L/25)} + 1 <= Kguard` (`L >= 1`). `[]`

Also `J <= Kguard` implies `J <= 4L·2^{L/25+1}` (since
`ceil(L/25) <= L/25+1` and `L <= L·2^{L/25+1}`), used for the
union bounds in Sec. 5; in particular
`ln J <= (L/25+1) ln 2 + ln(4L)`.

This replaces (LEN): the event `|g| > Bcap` has probability `0`
for `B*`. The remaining case `B < |g| <= Bcap` is handled by the
purity test (Sec. 6), whose soundness (Sec. 5) needs only
`|S| <= B <= Bcap` under the promise, via the `m'` guard
`m' >= 100 Bcap^3/L >= 100 |S|^3/L`. For the *original* decoder
`E` (aggregation `ceil(u/3)`, no purity test), (LEN) remains
open; no counterexample for decoder-produced simple candidates
is exhibited here or in the audited notes (composite-check
Lemma 3.2 remark (c)).

## 5. The gap lemma

Fix a candidate `g` with `WinSep(2/5 - 1/L)`, simple spectrum,
`J = |g| <= Kguard`, `L >= 400`. For a read `y` let
`d_g(y) = min_x Hamming(y, W_x^g)`. For a clean window `w` let
`e(w) = E[d_g(Y)]` with `Y` a noisy read of `w`. Let `S` be any
truth in `C_506` not a rotation of `g`, `h = |S|`, windows
`w_z` (`z` in `Z_h`), `delta_z = dist(w_z, {W_x^g})`,
`x(z)` a nearest window of `g` to `w_z`, and
`delta-bar = (1/h) sum_z delta_z`.

**Lemma 5.1 (`delta`-sequence; proved here).**
(i) `|delta_{z+1} - delta_z| <= 1` for all `z`.
(ii) If `delta_z, delta_{z+1} < 7L/50` then
`x(z+1) = x(z)+1` in `Z_J` (the nearest window is unique).
(iii) `delta-bar >= L/h`.

*Proof.* (i) Let `x = x(z)`. Comparing `w_{z+1}` with `W_{x+1}^g`:
the last `L-1` coordinates of `W_x^g` are the first `L-1` of
`W_{x+1}^g`, so `dist(w_{z+1}, W_{x+1}^g) <= delta_z + 1`
(drop the first-coordinate contribution of `delta_z`, add at
most `1` for the last coordinate). Hence `delta_{z+1} <=
delta_z+1`; symmetrically `delta_z <= delta_{z+1}+1`.
(ii) If `delta_w < 7L/50`, the nearest window is unique: any
other window is at distance at least `2L/5-1-delta_w >=
(13/50)L-1 > (7/50)L > delta_w` from `w_z` (`L > 25/3`).
If `x(z+1) != x(z)+1`, then
`dist(W_{x(z)+1}^g, W_{x(z+1)}^g) <= (delta_z+1) + delta_{z+1}
< (7/25)L+1 < 2L/5-1` for `L > 50/3`, contradicting `WinSep`.
(iii) If some `delta_{z0} >= 7L/50`, put `P = max_z delta_z >=
7L/50`. By (i) along the forward path,
`delta_{z0+i} >= P-i` for `0 <= i < P` (indices distinct mod
`h` since `P <= L <= h`), so
`sum_z delta_z >= P(P+1)/2 >= L` for `L >= 400`
(`P(P+1)/2 >= L` iff `L >= 4650/49`; verifier).
If all `delta_z < 7L/50`, (ii) gives `x(z) = x0+z` in `Z_J` for
all `z`; wrapping around `Z_h` forces `J | h` and, the nearest
window being unique, `delta_z = dist(w_z, W_{x0+z}^g)`. Summing,
`sum_z delta_z = L · #{j : S_j != g_{x0+j}}`, since each letter
position lies in exactly `L` windows. The count is at least `1`:
if it were `0`, `S` would be `g` repeated `h/J` times —
imprimitive if `h > J` (excluded from `C_506`), a rotation of
`g` if `h = J` (excluded by hypothesis). Hence
`sum_z delta_z >= L` again, and `delta-bar >= L/h`. `[]`

**Lemma 5.2 (per-window means; proved here).** With `e` as above:
(a) `e(v_x) <= L/20` and `e(v_x) >= L/20 - J L 2^{-L/3}` for
every window `v_x` of `g`.
(b) If `dist(w, {W^g_x}) = delta < 7L/50` with nearest window
`v`, then `e(w) >= L/20 + (14/15) delta - eps_L`, where
`eps_L := J L 2^{-(109/1000)L+6/5} <= 1/50` for `L >= 400`
(using `J <= 4L 2^{L/25+1}`).
(c) If `delta >= 7L/50`, then `e(w) >= delta - L/20`.

*Proof.* (a) `d_g(Y) <= dist(Y, v_x)`, whose mean is `L/20`.
For the lower bound, `d_g(Y) >= dist(Y,v_x) -
sum_{x'!=x} (dist(Y,v_x)-dist(Y,v_{x'}))_+`. Each summand is at
most `L · P(dist(Y,v_{x'}) <= dist(Y,v_x))`. The difference is a
sum of `L` independent variables in `[-1,1]` with mean
`(14/15) dist(v_x,v_{x'}) >= (14/15)(2L/5-1) >= (9/25)L`
(per-position mismatch probabilities `1/20` on agreeing
positions and `59/60` on differing ones; difference `56/60 =
14/15`; `(14/15)(2/5-1/L) >= 9/25` for `L >= 400`, verifier).
Hoeffding gives probability at most `exp(-2L(9/25)^2) =
exp(-(162/625)L) <= 2^{-L/3}` (since `162/625 >= ln2/3` via
`ln2 <= 7/10`, verifier). Summing over `J` windows gives (a).
(b) With `v` the nearest window to `w`,
`E[dist(Y,v)] = L/20 + (14/15)delta` (same per-position
calculation), and
`e(w) >= E[dist(Y,v)] - sum_{x' != v} L·P(dist(Y,v_{x'}) <=
dist(Y,v))`. For the probability, write the difference as
`sum_i xi_i`, `xi_i = 1{Y_i != v_{x',i}} - 1{Y_i != v_i}`.
Markov on `exp(-sum xi_i)` at `s = 1`:
`P(sum xi_i >= 0) <= prod_i E[exp(-xi_i)]`. Per position, with
clean letters `a = w_i`, `b = v_i`, `c = v_{x',i}`: if `b = c`
the factor is `1`; if `a = b != c` it is
`(19/20)e^{-1} + e/60 + 1/30 <= 2^{-6/5}`; if `a = c != b` it is
`(19/20)e + e^{-1}/60 + 1/30 <= 2^{29/20}`; if `a` is neither
it is `19/20 + (e+e^{-1})/60 + 1/60 <= 2^{1/25}` (all with
`27/10 <= e <= 28/10`, verifier block V5). The counts satisfy
`n_{11}+n_{10}+n_{01} = dist(v,v') >= 2L/5-1` and
`n_{10}+n_{01} <= delta` (both types need `a != b`). The worst
case is `n_{10} = delta` (replacement coefficients
`6/5+29/20 > 6/5+1/25`, verifier), giving exponent at most
`[-(12/25)L + 6/5 + (53/20)delta] ln 2 <=
[-(109/1000)L + 6/5] ln 2` for `delta <= 7L/50`. Summing over
`J` windows and inserting `J <= 4L 2^{L/25+1}` gives
`eps_L <= 4L^2 2^{-(69/1000)L+11/5} <= 1/50` for `L >= 400`
(endpoint `L = 400` plus the monotone ratio
`((L+1)/L)^2 2^{-31/500} <= 1`; verifier block V7 — the exponent
`69/1000 >= 31/500` makes the same ratio check apply).
(c) `d_g(Y) >= delta - dist(Y,w)` pointwise (triangle
inequality against every window of `g`), and
`E[dist(Y,w)] = L/20`. `[]`

**Lemma 5.3 (frequency total variation; proved here).** Let
`beta` be the fraction of `z` with `delta_z >= 7L/50` (bad
indices) and `freq` the empirical distribution of `x(z)` over
`Z_J`. Unless `beta = 0` (in which case `freq` is exactly
uniform by Lemma 5.1(iii)),
`TV(freq, uniform_J) <= beta·(J/2 + 1)`.

*Proof.* Good indices (`delta_z < 7L/50`) form maximal cyclic
runs; within a run `x(z)` increments by `1` (Lemma 5.1(ii)), so
each run visits each `x` either `floor(ell/J)` or `ceil(ell/J)`
times for run length `ell`, contributing at most `J` to
`sum_x |visits_x - ell/J|`. The number of runs `R` is at most
the number of bad indices (`R <= beta·h`, each run followed by
a bad index). Hence
`sum_x |good_x - (1-beta)h/J| <= R·J`, and the bad part
contributes at most `2 beta h` to the `L1` distance. Dividing
by `2h` gives the bound. `[]`

**Theorem 5.4 (gap; proved here).**
`E_S[d_g] - E_g[d_g] >= delta-bar/4 >= L/(4h)`.

*Proof.* Decompose
`E_S[d_g] - E_g[d_g] =
  avg_z [e(w_z) - e(v_{x(z)})] +
  (avg_z e(v_{x(z)}) - avg_x e(v_x))`.
Second term: at least `-TV(freq,unif) · (max_x e(v_x) -
min_x e(v_x)) >= -TV · J L 2^{-L/3}` by Lemma 5.2(a). If
`beta > 0`, `beta <= delta-bar/(7L/50)` (bad indices have
`delta_z >= 7L/50`) and `TV <= beta·J` (Lemma 5.3, `J >= 2`),
so the term is at most
`(50/7) delta-bar J^2 2^{-L/3} <= delta-bar/1000`
(`J <= 4L 2^{L/25+1}`; endpoint plus monotonicity, verifier
block V9). If `beta = 0` the term is `0`.
First term: good `z` with `w_z != v_{x(z)}` contribute at
least `(14/15)delta_z - eps_L` (Lemma 5.2(b) minus
`e(v) <= L/20`); good `z` with `w_z = v_{x(z)}` contribute
`0`. The number of good indices with `w_z != v_{x(z)}` is at
most `sum_{good} delta_z` (each such `delta_z >= 1`), i.e. a
fraction at most `delta-bar_good`. Bad `z` contribute at least
`delta_z - L/10 >= (2/7)delta_z` (Lemma 5.2(b)(c):
`e(w_z) - e(v) >= delta_z - L/10`, and `delta_z >= 7L/50`
implies `L/10 <= (5/7)delta_z`). Averaging,
first term `>= (14/15 - eps_L) delta-bar_good +
(2/7) delta-bar_bad >= (2/7 - 1/50) delta-bar`
(`eps_L <= 1/50`). Subtracting the total-variation term,
`>= (2/7 - 1/50 - 1/1000) delta-bar = (1853/7000) delta-bar
>= delta-bar/4` (verifier). Lemma 5.1(iii) gives
`delta-bar >= L/h`. `[]`

Remark. The statistic `Dbar` is the mean of the max-term
approximate log-likelihood: with
`s-tilde_g(y) = -ln J - L ln 60 + (L - d_g(y)) ln 57`
(the largest single window term of `q_g(y)`), mean
`s-tilde` is an affine decreasing function of `Dbar`. Theorem
5.4 is thus a separation lemma for the approximate likelihood
score with a simulated reference `Ehat`, not for the exact
score `log q_g` (whose mean shift is not controlled by `KL`
alone: composite-check Sec. 4.4(a), audited).

## 6. The purity test: per-block bounds and majority

Condition throughout on the A reads of a block, hence on the
candidate `g_b`, its majorities, `J`, `m'`. B reads and
simulation reads are independent given the A reads (disjoint
read sets, fresh simulation coins). Write `E_g = E_g[d_g]`
for the (random, A-measurable) candidate `g_b` when it is
`WinSep`; `E_S[d_{g_b}]` similarly. `tau = sqrt(25L/m')`.

Variance fact (used for Bernstein): conditional on a start,
`d_g(Y)` as a function of the `L` independent noise coordinates
changes by at most `1` per coordinate, so by Efron-Stein
`Var(d_g(Y) | start) <= L`. Unconditionally
`Var(d_g(Y)) <= L + Var_x(e(v_x)) <= L + 1`, since the range
of `e(v_x)` is at most `JL2^{-L/3} <= 1/100 <= 1`
(Lemma 5.2(a), verifier). Bernstein's inequality therefore gives,
for an average of `m'` independent copies with mean `mu`,
`P(|avg - mu| >= tau) <= exp(-m' tau^2/(2Var + (2/3)L tau))
<= exp(-8)`, because `m' tau^2 = 25L`, `tau <= 1/40` (from the
guard `m' >= 100 Bcap^3/L >= 100 L^2`, so
`tau^2 = 25L/m' <= 1/(4L)`), and the denominator is at most
`2(L+1) + (2/3)L·(1/40) <= 3L` (exponent `>= 25L/(3L) = 25/3
>= 8`; verifier).

**Lemma 6.1 (per-block completeness; proved here).** On
`W_band` at `n >= 1536·nb·B^4/L` (`nb = u+1`), each block
succeeds (exact majorities, all guards, purity pass) with
probability at least `1 - 1/24`, independently across blocks.

*Proof.* `n` at this scale gives `n_b = floor(n/nb) >=
8·(192B^4/L) - 1 >= 4·(192B^4/L)` and
`N_A = floor(n_b/2) >= 192B^4/L` (since `192B^4/L >= 1` for
`B >= L >= 400`; verifier block V16). The audited clustering
theorem (Sec. 2) gives exact majorities (`J = h`, `g_b` a
rotation of `S`, `WinSep`) with probability at least `1-1/48`.
On that event the deterministic guards pass: `J = h` lies in
`[6L/5, K)`, `h <= B <= Bcap` (Lemma 4.1 argument with
`nL/(1000u) >= (1536/1000)B^4 >= B^4`), `h < K <= Kguard`
(Lemma 4.2), and `m' >= 100 Bcap^3/L`: indeed at this scale
`U >= B >= 2` (audited ceiling), so `m' = floor(n_b/U) >=
n_b/U - 1 >= 2·192^{1/4} N_A^{3/4} L^{-1/4} - 1 >= 7X' - 1`
with `X' = N_A^{3/4}L^{-1/4} >= 1`, while
`Bcap^3/L <= X'/20` (from `1000 Bcap^4 u <= nL <= 12uN_A`,
i.e. `Bcap^4 <= 3N_AL/250`, and `(3/250)^{3/4} <= 1/20`;
verifier block V17), so `7X'-1 >= 5X' >= 100 Bcap^3/L`.
Conditional on the exact event, majorities are the true
windows, `E_g[d_g] <= L/20` (Lemma 5.2(a) upper bound; here
`g_b` is a rotation of `S`), B reads are fresh reads of `S`,
and simulation reads are fresh reads of `q_{g_b} = q_S` law
with the same mean structure. Bernstein (above) bounds each
of `Dbar > E_g + tau`, `Ehat < E_g - tau`,
`Ehat > L/20 + tau` by `exp(-8) <= 1/256`; off their union
`Dbar <= Ehat + 2tau` and the cap passes. Total failure at
most `1/48 + 3/256 <= 1/24` (verifier). Independence across
blocks is by disjoint read sets and independent coins. `[]`

**Lemma 6.2 (per-block soundness; proved here).** Fix `b` and
condition on its A reads. Let `F_b` be the event that block
`b` outputs a word `g_b` that is `WinSep`, not a rotation of
the truth `S`, and passes the purity test. Under the promise
`n >= C0 N*(B,L,2^-u)` (`C0 = 10^8`, `|S| <= B`), if all
deterministic guards of Sec. 3.2 pass and `g_b` is `WinSep`
not a rotation of `S`, then
`P(F_b | A reads) <= 1/20`. Hence `P(F_b) <= 1/20`
unconditionally, and the `F_b` are independent across blocks.

*Proof.* If any guard fails, or `g_b` does not exist as a
simple cycle word, or `g_b` is not `WinSep`, or `g_b` is a
rotation of `S`, then `F_b` is empty. Assume the guards pass
and `g_b` is `WinSep`, not a rotation of `S`. By Lemma 4.1,
`|S| <= B <= Bcap` under the promise, so the `m'` guard gives
`m' >= 100 Bcap^3/L >= 100|S|^3/L`; also `m' >= 100L^2`
(`Bcap >= L`), so `tau <= 1/40` as above.
Simulation reads are independent of B reads given the A reads,
with mean `E_g` and variance at most `L+1` (variance fact,
applied to the candidate law `q_{g_b}`); Bernstein gives
`P(Ehat > E_g + tau | A) <= exp(-8) <= 1/256`.
On `Ehat <= E_g + tau` the test threshold is at most
`E_g + 3tau`. By Theorem 5.4,
`E_S[d_{g_b}] >= E_g + delta-bar/4` with
`delta-bar >= L/|S|` (Lemma 5.1(iii)). Moreover
`3tau <= delta-bar/8`: `tau^2 = 25L/m' <= L^2/(4|S|^3)` (from
`m' >= 100|S|^3/L`) and `(delta-bar/24)^2 >=
(L/(24|S|))^2 = L^2/(576|S|^2)`, and
`L^2/(4|S|^3) <= L^2/(576|S|^2)` iff `|S| >= 144`
(verifier; `|S| >= L >= 400`). So the test passing needs
`Dbar <= E_S[d_{g_b}] - delta-bar/8` (deviation at least
`delta-bar/8 = (gamma/2) delta-bar` with `gamma = 1/4`).
Hoeffding for `[0,L]`-bounded summands:
`P <= exp(-2m'(delta-bar/8)^2/L^2) <= exp(-m'/(32|S|^2))`
(using `delta-bar >= L/|S|`) `<= exp(-25/8) <= 1/22`
(since `m'/|S|^2 >= 100|S|/L >= 100` and `e^{25/8} >= 22`;
verifier). Total `<= 1/22 + 1/256 <= 1/20` (verifier).
Independence across blocks as in Lemma 6.1. `[]`

Majority amplification (standard Chernoff bound
`P(Bin(nb,p) >= nb/2) <= exp(-nb·D(1/2||p))` for `p < 1/2`):
completeness failure `<= exp(-nb·D(1/2||1/24))` with
`D(1/2||1/24) = (1/2)ln(144/23) >= ln 2` (iff `144 >= 92`;
verifier), i.e. at most `2^{-nb} = 2^{-(u+1)} <= 2^-u`.
Soundness failure (at least `nb/2` blocks with `F_b`) is at
most `exp(-nb·D(1/2||1/20))` with
`D(1/2||1/20) = (1/2)ln(100/19) >= ln 2` (iff `100 >= 76`;
verifier), i.e. at most `2^-u` as well.

## 7. The resulting R2 branch under Definition P

### 7.1 Exponent convention and constants (audit repairs)

The branch is run at interface exponent `u` (Definition P/V).
Internally it uses `nb = u+1` blocks; majority failure is
charged at exponent `u+1` (`2^{-(u+1)} <= 2^-u`). Quoting the
internal lemmas at exponent `u+1` would require thresholds
`C0^{int} N*(B,L,2^{-(u+1)})`; by `X2'(c)` with `s' = 1`,
`N*(2^{-(u+1)}) <= 5 N*(2^-u)`, so the interface constant is
`C0 = 5 · C0^{int}` — this is the factor `5` of audit repair
(i), absorbed here by taking `C0 = 10^8` directly with
`Bcap` defined at interface `u` (Lemma 4.1 uses
`N*(2^-u) >= c_B B^4 u/L` at interface `u`). `VERIFY_u` is
defined in Sec. 3.4 to recompute the internal test at `u+1`
confidence; no monotonicity claim is used. `L < 400` abstains
(audit repair (iii)).

### 7.2 Theorem

**Theorem 7.1 (proved here, on the stated imports).** Let
`H_q = W_band` (`L >= 400`). The branch `B*` of Sec. 3, with
`VERIFY_u` of Sec. 3.4, worst-case `O(nL)` word-RAM work
(Sec. 3.3), is promise-certified under Definition P with

```
C0 = 10^8,
c_q = 4096/c_B = 215040000,
N_q(B,L,u) = ceil(1536 B^4 (u+1)/L).
```

*Proof.* (P-complete): Sec. 6 Lemma 6.1 plus majority
amplification gives a verified rotation of `S` with
probability at least `1-2^-u` for `n >= N_q`; and
`N_q <= 2·1536B^4(u+1)/L <= 4096B^4u/L <= (4096/c_B)N*`
(`(u+1) <= 4u/3` for `u >= 3`; `X5(2)`; ceil absorbed by the
factor `2` since `1536B^4(u+1)/L >= 1`).
(P-sound): for `L < 400` the branch abstains. For `L >= 400`,
a verified wrong return requires strict majority of blocks
outputting the same wrong `WinSep` word `g*` and passing the
purity test, i.e. at least `nb/2` events `F_b` (Sec. 6,
final `WinSep` check forces `g*` to be `WinSep`). Lemma 6.2
and Chernoff give probability at most `2^-u` at
`n >= C0 N*(B,L,2^-u)`. Work is Sec. 3.3. `[]`

This discharges the `WinSep` subclass of `X8'` (composition3
Sec. 6.4: "`X8'`: `h`-correct on `W_band`; verified form OPEN"
— the verified form on `W_band` is now closed by Theorem
7.1). It does **not** discharge `X8'` on its full home class
`{6L/5 <= |S| < K}`: truths in `R2 \ W_band` (the residual of
middle-band3 Sec. 6) have no proved (P-complete) for `B*`
(the branch will typically abstain or fail its guards there,
which is sound-side harmless but leaves Theorem 3.1'' of
composition3 conditional on the remaining branches). No
milestone is claimed.

### 7.3 Work bound for the final `WinSep` check

`J <= Bcap` and `J >= 6L/5` (checked before `WinSep`), so
`Bcap > L`, whence `1000 Bcap^4 u <= nL` by definition of
`Bcap`. Then `Bcap^2 <= n` (since `Bcap^4 <= nL/(1000u) <=
n^4` iff `L <= 1000u n^3`, true for `n >= L >= 400`,
`u >= 3`; verifier), so `J^2 L <= Bcap^2 L <= nL`.

## 8. `(O3)`, the original (COMP), and the exact GLR cost

Exact `(O3)` — a deterministic `O(L)`-per-read word-RAM
evaluation of `q_g(y)` with precision sufficient for
likelihood-sum signs — remains **open** (middle-band-certified
audit Sec. 6.5), and this note does not construct it and does
not prove it impossible for branch-produced candidates. What
Sec. 6 uses instead is the max-term statistic `d_g` computed
by brute force over the `J <= U` majorities, but only for
`m' <= n_b/U` test reads and `m'` simulated reads per block:
the worst-case cap `m'·J·L <= n_b·L` is what keeps the total
at `O(nL)`, at the price of using a subsample of the reads
for the test (the remaining reads are used by `Clust` or
unused). Precision is exact: all quantities are integers,
the threshold test is the integer inequality of Sec. 3.2
step 5.

Consequently the original (COMP) of the composite-check note
(a single `Psi(Y_1..Y_n,g,u)` in `O(nL)`, sound for all simple
`g` with `|g| <= B` and complete on `W_band`) is **not proved
here in that generality**: the test of Sec. 6 is coupled to
the winning block's certificate (A assignments, B indices,
simulated reads), requires `g` `WinSep` with
`|g| <= min(Bcap,Kguard)`, and its soundness is proved only
for the majority-aggregated branch output, not for an
arbitrary presented `g`. Whether an uncoupled `O(nL)` test
exists at `n >= C0 N*` remains open. The gap lemma (Sec. 5)
is the ingredient that was missing for `WinSep` candidates:
pairwise separation at the `N*` scale alone (Theorem 2.6,
audited) does not give a composite test, because the union
bound over rivals is exactly what `(COMP)` must discharge;
here it is discharged by the candidate-only nearest-distance
statistic with the simulated reference, whose mean gap
`>= L/(4|S|)` is uniform over rivals `S <= B` (with the `m'`
guard converting the `Bcap` cap into the sample exponent).

Fastest rigorous exact composite test known: the GLR over
all rivals of length at most `Bcap` costs `O(4^{Bcap} nL)`
with `(O3)` and `O(4^{Bcap} n Bcap L)` without (composite-check
Sec. 4.3, audited PASS as an upper bound; `Bcap` there is the
same `(nL/u)^{1/4}` scale up to the absolute constant).
**No lower bound** on composite testing at the `N*` scale is
proved here or in the audited notes; in particular this note
does not claim that `O(nL)` composite testing is impossible
in general — Sec. 6 is a counterexample to that claim within
the branch-coupled `WinSep` scope.

## 9. Finite verifier

`python3 docs/research/verify_506_r2_length_composite.py`
(51 checks, ends `r2-length-composite checks passed`) checks,
with exact `Fraction`/integer arithmetic (`ln 2` and `e`
bracketed by series with explicit tails):

1. `e` bracket `[27/10, 28/10]`, `e^{1/8} >= 9/8`,
   `e^{25/8} >= 22`.
2. `ln 2` bracket `[0.693, 0.7]` via the atanh series.
3. `c_B`: `(ln2)/(684v5) >= 1/52500` reduced to
   `ln2 >= 45472/65625`.
4. Band ceiling: `(1027/1000)^2 >= 3307/3136`,
   `(1027/1000)^25 <= 2`.
5. Mgf bounds at `s = 1`: type-11 `<= 2^{-6/5}`, type-10
   `<= 27/10 <= 2^{29/20}`, type-01 `<= 51/50 <= 2^{1/25}`;
   type-10 worst-case replacement; rate coefficient
   `-109/1000`.
6. Decay bounds: monotonicity ratio
   `((L+1)/L)^2 2^{-31/500} <= 1` for `L >= 400` (covers all
   exponents `>= 31/500`), endpoints
   `eps_L(400) <= 1/50`, `eps'_var(400) <= 1/100`, TV
   coefficient at `400 <= 1/1000`; Hoeffding rate
   `162/625 >= (ln2)/3`; per-position mean `>= 9/25`.
7. `delta`-algebra: triangle threshold `4650/49 <= 400`,
   increment/uniqueness thresholds, bad-window ratio `2/7`.
8. `gamma >= 1/4` arithmetic; `tau` condition `h >= 144`.
9. Exponents: Hoeffding `25/8`, Bernstein `25/3 >= 8`,
   per-block `1/22+1/256 <= 1/20`, completeness
   `1/48+3/256 <= 1/24`; Chernoff
   `D(1/2||1/20) >= ln2` iff `100 >= 76`,
   `D(1/2||1/24) >= ln2` iff `144 >= 92`.
10. `Bcap`/`C0`/`c_q` constants: `C0 c_B >= 1000`,
    `1536 >= 1000`, `c_q = 215040000`, `(u+1) <= 4u/3`.
11. Floors: `192^{1/4} >= 37/10`, `(3/250)^{3/4} <= 1/20`,
    `X, X' >= 1` at scale; work bound `Bcap^2 <= n` smallest
    case.

Finite checks are evidence for the finite instances and
constant inequalities; the universal statements (`L >= 400`,
all `B`, all `u`) are the arguments in the text (monotonicity
ratios are checked at the endpoint `L = 400` with the
decreasing-ratio argument stated at each use).

## Ledger

* **Question.** Close (LEN) and (COMP) for the R2 self-check
  at `eps = 1/20`: prove (LEN) off `W_band` or replace it by a
  branch-side guard; give an `O(nL)` approximate-likelihood
  composite test for branch-produced candidates at
  `n >= C0 N*` with worst-case caps and stated precision, or
  prove `(O3)` restricted fails and state the fastest rigorous
  composite cost; apply the audit repairs (factor `5`,
  internal-exponent/`VERIFY_u` convention, `L < 400` guard) and
  state the resulting branch under Definition P.
* **Result.** (LEN) for the audited `E` remains open; (LEN*)
  deterministic cap `|g| <= Bcap(n,L,u)`, `|g| <= Kguard(L)`
  proved for the new branch `B*` (Sec. 4), with `B <= Bcap`
  under the promise. (COMP) proved in branch-coupled form:
  nearest-distance (max-term approximate likelihood) test
  with Monte Carlo reference, `O(nL)` with the caps
  `m' <= n_b/U`, `J <= min(Bcap,Kguard)`, exact integer
  precision (Secs. 3, 6), via the gap lemma
  `E_S[d_g]-E_g[d_g] >= delta-bar/4 >= L/(4|S|)` for
  `WinSep` candidates (Sec. 5). Original uncoupled (COMP)
  not proved; exact `(O3)` open and bypassed; fastest known
  exact GLR `O(4^{Bcap}nL)` with `(O3)` (upper bound, no
  lower bound). Resulting branch: `B*` is promise-certified
  under Definition P on home class `W_band` with
  `C0 = 10^8`, `c_q = 215040000` (Theorem 7.1); `X8'` on the
  full class and milestone 2 remain open.
* **Epistemic class.** Proved analytical results in this note
  (Secs. 4-7) conditional on the audited clustering theorem
  at its repaired scope and on audited `X5(2)`, `X5(3)`,
  `X2'(c)`; exact finite computations (verifier, 51 checks);
  explicit open statements ((LEN) for `E`, uncoupled (COMP),
  `(O3)`, residual band). No Lean, no general lower bound, no
  milestone completion.
* **Assumptions.** `#506` scope lock; `eps = 1/20`; Definition
  P/V of composition3 (audited); middle-band3 clustering
  Theorem 3.7 with audit repairs (per-block success
  `>= 47/48` at `192B^4/L`, ceiling `U >= B`); `X5(2)` with
  `c_B = 1/52500`, `X5(3)`, `X2'(c)` (audited); composite-check
  results only at audited scopes (Sec. 2). Standard
  inequalities used as stated: Hoeffding, Bernstein,
  Efron-Stein variance bound, Chernoff bound.
* **Evidence.** Proofs in Secs. 3-7;
  `verify_506_r2_length_composite.py` (51 exact checks);
  audited notes cited at section level.
* **Failed approaches.** Proving (LEN) for the original `E`
  by seed counting: the extra-seed probability is controlled
  by `m·q2` only through the audited (selection-sensitive)
  argument, and at the `Clust` cap `m ~ K·60L` the crude
  pair-union bound `m^2 q2/(2h)` does not close at
  `L = 400`; the purity certificate avoids seed counting
  entirely. Length-only caps for `|g| <= B`: refuted
  (composite-check Lemma 3.2, audited). Candidate-only exact
  score: refuted at `L = 2` (audited) and mean shift not
  controlled by `KL` alone — replaced by the nearest-distance
  statistic with simulated reference. Exact-window counts:
  refutation is conditional on open `X5(5)` (audit Sec. 5.5);
  not used. Threshold `0.05L` without simulated reference:
  fails when `E_g[d_g]` is below `L/20` by more than the gap
  (Sec. 6 discussion) — the Monte Carlo reference removes
  the absolute `eps'_var` term. Installation of the factor
  `2` for the `u -> u+1` shift in `N*`: corrected to `5`
  (audit repair).
* **Recommended next packet.** (i) Independent audit of this
  note, especially Sec. 5 (gap lemma constants) and the
  `Clust` import scope. (ii) Extend the purity certificate
  from `W_band` to the residual band, or prove the residual
  admits no `WinSep` purity certificate and needs a different
  home-class branch. (iii) Decide uncoupled (COMP): can the
  certificate be removed (test from `(Y,g,u)` alone) at the
  same `C0`? (iv) `X5(5)`-type upper bound would make the
  exact-window refutation unconditional and is still the
  yardstick gap.
* **Branch and commit.** `research/506-s49-r2len-20261211`;
  this note and its verifier are committed on that branch
  (signed commits in the branch history).
