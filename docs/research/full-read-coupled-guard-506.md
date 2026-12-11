# B = L longer-truth guard via a branch-coupled composite test: the nearest-window adaptation refuted on explicit families (#506)

Status: **research note, refutation of the proposed adaptation, session 49,
2026-12-11, branch `research/506-s49-blguard-20261211`, base
`origin/optimal-noisy` at `0cc38c2b`. Independently audited in
`full-read-coupled-guard-audit-506.md` (`bd1ae63`): no FAIL; the two
refutation families PASS; the McDiarmid step needs a deconditioning term
(repaired there, conclusions unchanged); the `C0 = 10^9` arithmetic holds
only at `B > L`; the `WinSep` check is `O(L^2)` (cyclic autocorrelation),
not unavailable; `(GUARD)` stays open.** No Lean, no merge, no manuscript or
slide change. This note does not close milestone 2, does not discharge
`X10'` of the promise composition, and claims no general lower bound and no
impossibility for other statistics. It settles the packet question for the
adapted nearest-window statistic: the r2len gap lemma does **not** extend to
general length-`L` candidates. Two explicit class families give, against the
legitimate length-`L` candidate `g = A^{L-1}C`, a negative gap (length
`L+1` truth) and an exponentially small positive gap (doubled length-`2L`
truth), so the branch-coupled one-sided purity test accepts the wrong
candidate with probability `> 7/8` at `n = ceil(C0 N*)` for every fixed
`C0`. A conditional WinSep slice is stated exactly (§6); no `B = L` branch
is upgraded.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2; exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`). No other noise rate, no
engineering, no known-length-only claim is made.

Sources read and used, at their audited (or, where flagged, branch) scopes:
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V/`VERIFY_u`, `X8'`, `X10'`, `X5` items 1-4);
[alignment-promise-check-506.md](alignment-promise-check-506.md) with
[alignment-promise-check-audit-506.md](alignment-promise-check-audit-506.md)
((P-sound) for `|S| = L` at `C0 = 2 x 10^12` only; `L < |S| <= B` open);
[full-read-blocks-506.md](full-read-blocks-506.md) with
[full-read-blocks-audit-506.md](full-read-blocks-audit-506.md) (slice
(P-sound) at `C0 = 2.4 x 10^12`, full (P-sound) open);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md)
((P-complete) on its home class, (P-sound) outside open);
[full-read-dispatch-506.md](full-read-dispatch-506.md) with its audit
(R1 certificate, `A^{L-1}C` is R1);
[r2-composite-check-506.md](r2-composite-check-506.md) with
[r2-composite-check-audit-506.md](r2-composite-check-audit-506.md)
(pairwise Bayes test at `6 N*`, Bhattacharyya bound, (LEN)/(COMP) missing
statements). The two unmerged branch notes were read in full:
`origin/research/506-s49-blsound-20261211` at `f9683f7e`
(`full-read-length-guard-506.md`: exact-match, order-`L` law and fixed-span
guards refuted; (GUARD) stated; polynomial bound
`N*(L+1,L,1/8) <= 36 L^5`, `N*(2L,L,1/8) <= 160 L^5`; Euler branch not fully
(P-sound)) and `origin/research/506-s49-r2len-20261211` at `932b3f8`
(`r2-length-composite-506.md`: branch-coupled (COMP) for R2 via the
nearest-window statistic against a Monte Carlo reference, gap lemma
`E_S[d_g] - E_g[d_g] >= L/(4|S|)` for `WinSep` candidates). Where a note and
its audit disagree, the audit is used.

Companion finite verifier:
[`verify_506_full_read_coupled_guard.py`](verify_506_full_read_coupled_guard.py)
(standard library only; exact `Fraction`/integer arithmetic; 62 `[ok]`
checks). Recorded output is in §8.

Labels: **proved** (argument here), **imported** (proved in an audited
note, or in the two branch notes above at the scopes quoted), **verified
finite** (exact bounded computation, evidence only), **open**.

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`. `d_g(y) = min_x Hamming(y, W_x^g)` is the r2len statistic
(max-term approximate log-likelihood, affine in the mean of `s-tilde_g`).

- **Theorem 1 (adapted test defined; §2).** The r2len purity test adapts
  verbatim to a length-`L` candidate `g` (fresh test reads, Monte Carlo
  reads simulated from `q_g`, cap `m' <= n_b/L` so the brute-force
  `O(m' L^2)` distance work is `O(n_b L)`, threshold
  `tau = sqrt(25 L/m')`, exact integer test). It is complete for a correct
  candidate by McDiarmid concentration (proved here). Its soundness would
  need a uniform gap `E_S[d_g] - E_g[d_g] >= gap(L,|S|) > 0` for every
  class truth `S` with `|S| > L`.
- **Theorem 2 (negative gap; §3.2).** For `g = T := A^{L-1}C` (length `L`)
  and `S_1 := A^L C` (length `L+1`), both in `C_506(L)`,
  `E_{S_1}[d_g] - E_g[d_g] = (14/15)/(L+1) * ((59/60)^{L-1} + (19/20)^{L-1} - 1)`.
  This is **negative for all `L >= 24`** (exact sign threshold; the bracket
  is decreasing in `L`) and tends to `-(14/15)/(L+1)`. The claimed gap
  `>= L/(4|S|) > 0` is false; even its sign is wrong. `g` is not `WinSep`
  (minimum window distance `2`), so no r2len lemma applies to it. `g` is
  R1 and is a legitimate output of the dispatch Euler branch (§5).
- **Theorem 3 (exponentially small gap; §3.3).** For `b = 8` (any fixed
  `b >= 8`, `L > 2b+2`), `S_{L,b} := A^{2L-2-b} C A^b C` (length `2L`) and
  the same `g = T`,
  `E_S[d_g] - E_g[d_g] = ((L-b-1)/(2L)) * (196/225) * ((59/60)^{L-2} + (19/20)^{L-2})`
  `> 0` but `<= (392/225) (59/60)^{L-2}`: exponentially small, eventually
  `< L/(4|S|) = 1/8`. Resolving it needs
  `m' = Omega(L (60/59)^{2L})` test reads, whereas at `u = 3` the soundness
  scale obeys the imported polynomial upper bound
  `N*(2L,L,1/8) <= 160 L^5` (blsound Theorem 2), so the needed `m'` exceeds
  `C0 N*` for every fixed `C0` and large `L` (§4).
- **Corollary (test refuted as a (P-sound) guard; §4).** Wrapped around any
  branch that outputs `T` (in particular the dispatch Euler branch, which
  outputs `T` under `S_{L,8}` with probability tending to `1`, imported),
  the adapted one-sided test accepts the wrong candidate with probability
  `>= 1 - 2 exp(-25/2) > 7/8` at `n = ceil(C0 N*(2L,L,1/8))`, for every
  fixed `C0` and all large `L`. It therefore does not give the (P-sound)
  clause of Definition P for the `B = L` branches. No branch is upgraded;
  per-branch status is in §7. The general guard `(GUARD)` of blsound §6
  remains **open**; this note refutes the nearest-window adaptation, not
  every statistic.
- **Conditional slice (§6).** If a length-`L` candidate happens to be
  `WinSep(2/5 - 1/L)` with `L >= 400`, the r2len gap proof extends verbatim
  (`gap >= L/(4|S|)`) and the needed test reads fit under `C0 = 10^9` via
  `X5(2)` (proved arithmetic). No audited `B = L` branch guarantees a
  `WinSep` output (`T` above is R1, near-periodic, and fails `WinSep`
  maximally), and checking `WinSep` for a length-`L` candidate in `O(nL)`
  at the sharp completeness scale is not supplied (§6). The slice does not
  discharge any (P-sound) clause.

## 1. Setting and imports

Benchmark and scope lock as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
`C_506(L)` is the class of primitive circular words of length `h >= L`
with singleton own-length `L`-spectrum fibre. `p_S` is the length-`L`
window law, `q_S = K^{tensor L} p_S`. Definition P / Definition V are as
in composition3 §3.2 (audited): (P-sound) requires, for every
`S in C_506` with `|S| <= B`, every `u >= 3`, and every
`n >= C0 N*(B,L,2^-u)`, that a verified wrong word is returned with
probability `<= 2^-u`. It is strongest at `B = |S|`. The `B = L` branches
currently prove at best slice (P-sound) on `{|S| = L}` (alignment check at
`C0 = 2 x 10^12`; blocks at `C0 = 2.4 x 10^12`; Euler/R1 slice per dispatch
audit), with the `L < |S| <= B` part open. The packet asks whether a
branch-coupled composite test against the length-`L` candidate `g` closes
exactly that part in `O(nL)` at `n >= C0 N*`.

Imported yardstick facts (composition3 `X5`, audited):

- monotonicity of `N*` in `B`;
- `X5(2)`: `N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`, safe constant
  `c_B = 1/52500`;
- `X5(3)`: `10^-8 L(u + ln L) <= N*(L,L,2^-u) <= 15000 L(u + ln L)`;
- `X2'(c)`: `N*(B,L,2^-(u+1)) <= 5 N*(B,L,2^-u)`.

Imported from blsound (branch note, proofs there): `N*(L+1,L,1/8) <= 36 L^5`
and `N*(2L,L,1/8) <= 160 L^5` (Theorem 2 there, from an explicit pairwise
Bhattacharyya separation and a union bound; the general `X5(5)` remains
open); `T = A^{L-1}C` and `S_1 = A^L C` are in `C_506(L)` (singleton fibre
by the loop-deletion argument, §3 there); the doubled family
`S_{L,b} = A^a C A^b C`, `a = 2L-2-b`, `8 <= b < (L-2)/2`, is in
`C_506(L)` (Lemma 4.1 there); the dispatch Euler branch (Branch E) outputs
the verified class `[T]` under `S_{L,8}` with probability tending to `1`
at `n >= C0 N*(2L,L,1/8)` for every fixed `C0` (Theorem 5 there).

Imported from r2len (branch note, **not** independently audited; used here
only as the object being adapted, and its `WinSep` gap proof is re-checked
in §6 under hypothesis): for a `WinSep(2/5 - 1/L)` candidate `g` and any
rival truth `S` not a rotation of `g`,
`E_S[d_g] - E_g[d_g] >= delta-bar/4 >= L/(4|S|)`, where
`delta_z = dist(w_z, {W^g_x})`, `delta-bar = (1/h) sum_z delta_z >= L/h`
(Lemmas 5.1-5.4 there). The composite-check pairwise bound (Theorem 2.6
there, audited; pair-knowing Bayes test at `C0 = 6`, then `O(nL)` only
conditional on the open interface `(O3)`) is context: it is pairwise, not
composite-uniform over rivals, and §3 shows the candidate-only mean
statistic `d_g` does not inherit a uniform gap without `WinSep`.

## 2. The adapted branch-coupled test

Fix a candidate `g` with `|g| = L` produced by a `B = L` branch from a
first read batch (the "A reads"). The adaptation of r2len §3.2 to
`J = |g| = L` is:

1. **Fresh test reads.** Take `m'` fresh reads `Y'_1, ..., Y'_{m'}`
   (disjoint from the A reads), with the work cap `m' <= n_b/L` where
   `n_b` is the block size. Compute
   `d_i = d_g(Y'_i) = min_{0 <= x < L} Hamming(Y'_i, W_x^g)` by brute
   force: `m' * L * L <= n_b L`, i.e. `O(n_b L)` word-RAM. (Computing all
   `L` rotation distances for an arbitrary `g` is a cyclic correlation;
   the `O(L log L)` FFT route per read is `O(nL log L)` overall, and no
   `O(L)`-per-read exact evaluation is known — `(O3)` is open, labelled
   conjecture in the sources. The cap is what keeps the brute-force test
   inside `O(nL)`; it is load-bearing in §4.)
2. **Monte Carlo reference.** Simulate `m'' = m'` fresh reads from
   `q_g` (uniform window of `g`, then the `eps = 1/20` channel), by branch
   coins independent of the test reads given `g`; compute their
   `d_g`-values by the same brute force (`O(n_b L)`) and
   `Ehat = (1/m'') sum`. Generation is `O(m' L)`.
3. **One-sided purity test.** With `tau = sqrt(25 L/m')`, accept iff
   `Dbar <= Ehat + 2 tau`, implemented exactly as the integer test
   `S_B - S_sim <= 0` or `(S_B - S_sim)^2 <= 100 L m'`, where `S_B, S_sim`
   are the integer distance sums. Blocking over `nb = u+1` independent
   blocks with strict-majority agreement, exactly as in r2len §6, lifts a
   constant per-block error `< 1/2` to `<= 2^-u`; the refutation in §4 is
   already at `u = 3` for a single block, so blocking does not affect it.

Guards inherited from r2len that are inapplicable or harmful at `B = L`
are dropped or flagged: there is no `Bcap` (the candidate length is
already `L`), and a guard `m' >= 100 L^2` of r2len type would abstain at
every completeness-scale input (there `n = O(L(u + ln L))` and
`m' <= n/L = O(u + ln L)`), so the adaptation must not require it. The
concentration below (McDiarmid) needs no such guard.

**Lemma 2.1 (concentration; proved here).** *Condition on the latent
starts of the test reads (resp. simulated reads). Each noise coordinate
changes one `d_i` by at most `1`, hence `Dbar` by at most `1/m'`.
McDiarmid's bounded-differences inequality over the `m' L` independent
noise coordinates gives, for every `t >= 0`,*
`Pr[Dbar - E_S[d_g] >= t] <= exp(-2 m' t^2 / L)`, *and the same for
`Ehat` about `E_g[d_g]`. *At `t = tau` the bound is `exp(-50)`; at
`t = tau/2` it is `exp(-25/2)`. Both are `< 1/16` (exact: `e > 27/10`
gives the bound, verifier block [J]). The bound is uniform in the starts
after conditioning, hence unconditional.*

In particular the adapted test is **complete** for a correct candidate:
under `S` a rotation of `g`, `E_S[d_g] = E_g[d_g]`, and rejection needs a
deviation `>= tau` in one of the two means, probability
`<= 2 exp(-50) << 2^-u` per block at `u = 3` (majority blocking handles
general `u` as in r2len). Completeness is not the obstruction. Soundness
needs `E_S[d_g] - E_g[d_g] >= gap > 0` uniformly over rivals `S` with
`|S| > L` — the exact analogue of r2len Theorem 5.4 with `J = L`. §3
refutes it.

## 3. Exact gaps for the candidate `g = A^{L-1}C`

Let `T = A^{L-1}C`, `g = T`, `W_g` its `L` windows (words with exactly one
`C` and `L-1` `A`'s). `T` is primitive with singleton fibre for all
`L >= 2` (blsound §3). Its minimum pairwise window distance is `2`
(windows with the `C` in adjacent positions), so `T` is not
`WinSep(2/5 - 1/L)` for any `L >= 4` (distance `2 < 2L/5 - 1` iff
`L > 15/2`; verifier block [I] checks spots) — indeed for every `L >= 8`.

**Lemma 3.1 (`d_T` formula; proved here).** *For a read `Y`,*
`d_T(Y) = n_nonA(Y) - 1{exists C in Y} + 1{Y = A^L}`, *where `n_nonA`
counts positions with letter `!= A`.*

*Proof.* A window `v` of `T` has one `C` at some position `p` and `A`'s
elsewhere, so `Hamming(Y,v) = 1{Y_p != C} + #{j != p : Y_j != A}`.
Minimizing over `p`: if `Y` has a `C`, put `p` there, giving
`n_nonA - 1`; if `Y` has no `C` but a non-`A`, put `p` at a non-`A`
position, giving `n_nonA`; if `Y = A^L`, every `p` gives `1`. ∎

Consequently, for a clean window `w`, `e(w) := E[d_T(Y)]` with
`Y ~ K^{tensor L}(., w)` depends only on the number of `C`'s in `w`
(the three statistics above are symmetric in positions, and the noise is
coordinatewise i.i.d. within each letter type). Write `e_c` for the value
with `c` letters `C` and `L-c` letters `A`. Per coordinate:
`E[n_nonA]` contributes `(L-c)/20 + c*59/60` (a clean `A` is disturbed
with probability `3/60 = 1/20`; a clean `C` becomes non-`A` with
probability `59/60`); `Pr[no C in Y] = (59/60)^{L-c} (1/20)^c`;
`Pr[Y = A^L] = (19/20)^{L-c} (1/60)^c`. Hence, exactly,

```
e_0 = L/20 - 1 + (59/60)^L + (19/20)^L,
e_1 = (L-1)/20 + 59/60 - 1 + (59/60)^{L-1}/20 + (19/20)^{L-1}/60,
e_2 = (L-2)/20 + 2*(59/60) - 1 + (59/60)^{L-2}/400 + (19/20)^{L-2}/3600.
```

(`E_g[d_T] = e_1`, since every window of `T` has exactly one `C`.)
Verifier block [C] verifies all three closed forms against exhaustive
enumeration of `Sigma^L` for `L = 4..7`, and block [D] the
position-independence spot checks.

### 3.2 Family 1: `S_1 = A^L C` vs `T` — negative gap

`S_1` has length `L+1` and is in `C_506(L)` (blsound §3). Its `L+1`
length-`L` windows are: one `A^L` (the window omitting the `C`) and `L`
windows with exactly one `C` — the latter are precisely `W_T` as a
multiset. Therefore

`E_{S_1}[d_T] - E_T[d_T] = (e_0 - e_1)/(L+1)`.

From the closed forms,
`e_0 - e_1 = -(14/15) + (14/15)[(59/60)^{L-1} + (19/20)^{L-1}]`, i.e.

```
E_{S_1}[d_T] - E_T[d_T] = (14/15)/(L+1) * [ (59/60)^{L-1} + (19/20)^{L-1} - 1 ].  (1)
```

The bracket is strictly decreasing in `L` (both bases `< 1`) and tends to
`-1`. It is `< 0` iff `(59/60)^{L-1} + (19/20)^{L-1} < 1`; the first such
`L` is `24` (exact evaluation, verifier block [F]).

**Theorem 2 (negative gap; proved here).** *For every `L >= 24`, with
`g = A^{L-1}C` and truth `S_1 = A^L C`, `E_{S_1}[d_g] - E_g[d_g] < 0`,
and the gap tends to `-(14/15)/(L+1)` as `L -> infinity`. The r2len-type
claim `gap >= L/(4|S|) > 0` is false for length-`L` candidates in
general; the sign itself is reversed.* (Mechanism: the single all-`A`
window of `S_1` is *closer* to `W_T` on average than a typical window of
`T` itself, because a noisy read of `A^L` usually has no `C`, and then
`d_T = n_nonA` without the `-1` discount a `T`-window read usually earns
from its surviving `C`.)

### 3.3 Family 2: the doubled family — exponentially small positive gap

Fix `b >= 8` (the audited blsound range; any fixed `b` works) and
`L > 2b+2`, `a = 2L-2-b`, `S_{L,b} = A^a C A^b C` (length `2L`, in
`C_506(L)` by blsound Lemma 4.1). Counting length-`L` windows by their
`C`-count (a window contains both `C`'s iff it covers the short
`C`-to-`C` arc of length `b+1`; it contains none iff it lies in the long
`A`-run): `n_0 = n_2 = L-b-1` windows with `0` resp. `2` `C`'s, and
`n_1 = 2b+2` windows with one `C` (verifier block [G], exact counts).
Hence `E_S[d_T] - E_T[d_T] = [n_0 (e_0 - e_1) + n_2 (e_2 - e_1)]/(2L)` with
`n_0 = n_2`. From the closed forms,
`e_0 - e_1 = -(14/15) + (14/15)[(59/60)^{L-1} + (19/20)^{L-1}]` and
`e_2 - e_1 = (14/15) - (7/150)(59/60)^{L-2} - (7/450)(19/20)^{L-2}`, so the
`O(1)` terms cancel exactly and

```
E_{S_{L,b}}[d_T] - E_T[d_T]
  = ((L-b-1)/(2L)) * (196/225) * [ (59/60)^{L-2} + (19/20)^{L-2} ]  (2)
  <= (392/225) * (59/60)^{L-2}.
```

**Theorem 3 (exponentially small gap; proved here).** *For the doubled
family against `g = T`, the gap is positive but exponentially small in
`L`; in particular it is `< L/(4|S|) = 1/8` for all large `L` (verifier
block [H] spots `L = 100, 200, 400`; the bound above gives all large `L`).
No polynomial lower bound `gap >= gap(L,|S|)` of r2len type
(`>= L/(4|S|)`) holds.* (Mechanism: the `n_0 = n_2` many zero-`C` and
two-`C` windows have mean advantages `~-14/15` and `~+14/15` that cancel;
only the exponentially rare "no surviving `C`" / "all-`A`" events break
the tie.)

## 4. The adapted test accepts the wrong candidate at the `N*` scale

**Theorem 4 (adapted test refuted; proved here from Theorems 2-3 and the
imports).** *Fix the adapted test of §2 (any `m' >= 1` with `m' <= n_b/L`,
any blocking). For every fixed `C0` and all sufficiently large `L`, at
`u = 3` and `n = ceil(C0 N*(2L,L,1/8))`:*

- *(doubled family) the test accepts the wrong candidate `T` under
  `S_{L,8}` with probability `>= 1 - 2 exp(-25/2) > 7/8`. Wrapped around
  the dispatch Euler branch (which outputs `[T]` under `S_{L,8}` with
  probability tending to `1`, imported), the wrapped branch is not
  (P-sound) for any `C0`.*
- *(family 1) the test accepts the wrong candidate `T` under `S_1 = A^L C`
  with probability `>= 1 - 2 exp(-50) > 7/8`, at every `m' >= 1`.*

*Proof.* Family 1: the mean of `Dbar - Ehat` under `S_1` is
`gamma_1 = E_{S_1}[d_T] - E_T[d_T] < 0` (Theorem 2). Rejection requires
`Dbar - Ehat > 2 tau`, hence `(Dbar - E_{S_1}) + (E_T - Ehat) > 2 tau`,
so one summand exceeds `tau`; Lemma 2.1 bounds this by
`2 exp(-50)`. The sign of the gap makes the one-sided test accept
regardless of sample size: more reads only concentrate `Dbar` below the
threshold.

Family 2: the mean gap `gamma_2 > 0` satisfies
`gamma_2 <= (392/225)(59/60)^{L-2}` (Theorem 3). At
`n = ceil(C0 N*(2L,L,1/8))` the imported upper bound
`N*(2L,L,1/8) <= 160 L^5` gives `n <= 160 C0 L^5 + 1`, so the work cap
forces `m' <= n/L <= 160 C0 L^4 + 1` and
`tau = sqrt(25L/m') >= c(C0) L^{-3/2}` for a constant `c(C0) > 0`. Since
`gamma_2 / tau <= const(C0) * L^{3/2} (59/60)^{L-2} -> 0` (exponential
beats polynomial; ratio argument in the verifier's design, block [M]
spots), `gamma_2 <= tau` for all large `L` (fixed `C0`). Rejection then
requires `(Dbar - E_S) + (E_T - Ehat) > 2 tau - gamma_2 >= tau`, so one
summand exceeds `tau/2`; Lemma 2.1 bounds this by `2 exp(-25/2)`. A
smaller `m'` only enlarges `tau` and strengthens the conclusion.
Majority blocking over `nb = 4` blocks at `u = 3` changes the bound by a
union bound over blocks, still `< 1/8`. Composition with the Euler
branch's imported output probability (`-> 1`) gives the (P-sound)
violation: wrong verified acceptance `> 7/8 > 1/8 = 2^-3`. ∎

**Needed sample size (packet item (b)).** For the doubled family, a
`d_g`-mean test with threshold scale `tau` needs `tau << gamma_2`, i.e.
`25 L/m' << gamma_2^2`, i.e. `m' >> 400 L/gamma_2^2 >=
400 L (225/392)^2 (60/59)^{2L-4}` (using the upper bound on `gamma_2`):
exponential in `L`. With the `O(nL)` brute-force cap `m' <= n/L` this
needs `n` exponential in `L`, while the soundness scale is polynomial:
`C0 N*(2L,L,1/8) <= 160 C0 L^5 + 1` (imported upper bound). For every
fixed `C0` the needed `m'` exceeds `C0 N*` for large `L` (exact spot:
at `C0 = 10^8` the needed-`m'` lower formula already exceeds
`160 * 10^8 * L^5` at `L = 2000`, verifier block [L]; the asymptotic
statement for general fixed `C0` is the ratio argument above). The
audited lower bounds `X5(2)` (`N* >= c_B B^4 u/L`) and the sharp
`B = L` scale `Theta(L(u + ln L))` go the wrong way to rescue this: they
lower-bound the allowed `n`, but the test is already given `n` at the
upper-bound scale and cannot manufacture the missing exponential factor.
For family 1 the one-sided test needs infinite `n` (wrong sign); a
two-sided variant `|Dbar - Ehat| <= 2 tau` would need
`m' = Omega(L/gamma_1^2) = Omega(L^3)` (large `L`), which *would* fit
under `X5(2)` at `B = L+1` with a large `C0` — but the two-sided variant
still fails family 2 by the same exponential-vs-polynomial argument,
and it is not the r2len purity test (whose one-sided form is what makes
its `WinSep` proof work). This is recorded as a remark, not a claim: no
two-sided or reweighted variant is proved or refuted here in general
(§8).

## 5. Why the candidate `T` is in scope

`T = A^{L-1}C` is a primitive singleton-fibre word (blsound §3), is R1 at
`k_s = 9` for `L >= 10` (dispatch audit), is near-periodic of total
defect `1`, and is the output of the dispatch Euler branch under
`S_{L,8}` with high probability (blsound Theorem 5). A branch-coupled
guard must be sound for the candidate the branch actually outputs; a
guard that is sound only for `WinSep` candidates does not cover the
Euler branch, the near-periodic branch on its home class, or any branch
that can output a low-distance-window word. Conversely, the refutation
does **not** show that every `B = L` branch outputs `T` under long
truths: the blocks branch's self-check requires a balanced ACAG
candidate (`T` is not one), so it would abstain on `T` for structural
reasons; whether it abstains on *every* long truth is its own open
/ported question (blsound §5), untouched here. §7 states the per-branch
status exactly.

## 6. The conditional `WinSep` slice (positive statement, inapplicable)

For completeness, the r2len gap argument does extend to length-`L`
candidates *under its hypothesis*:

**Lemma 6.1 (conditional gap; proved here by re-running r2len §5 with
`J = L`).** *Let `L >= 400`, `g` of length `L` with
`WinSep(2/5 - 1/L)` and simple spectrum, and `S in C_506` not a rotation
of `g`, `h = |S|`. Then `E_S[d_g] - E_g[d_g] >= delta-bar/4 >= L/(4h)`.*

*Proof sketch.* r2len Lemma 5.1(i)-(ii) is unchanged (`J = L` only enters
the window count). For (iii): if some `delta_z >= 7L/50`, the
`P(P+1)/2 >= L` path argument (`L >= 400`) gives `sum delta_z >= L`. If
all `delta_z < 7L/50`, uniqueness gives `x(z) = x0 + z` in `Z_L`; wrapping
around `Z_h` forces `L | h`, and `sum_z delta_z = L * #{j : S_j !=
g_{x0+j}}` (each letter position lies in exactly `L` windows), which is
`>= L`: count `0` would make `S` a repetition of `g` (imprimitive if
`h > L`, excluded; a rotation if `h = L`, excluded). Lemmas 5.2-5.3 and
Theorem 5.4 of r2len then apply verbatim: the only `J`-dependent inputs
are `eps_L <= 1/50` and the TV bound, both monotone in `J` and valid for
`J = L <= 4L 2^{L/25+1}` at `L >= 400` (unchanged constants). ∎

Sample arithmetic under the hypothesis (proved here): with gap
`gamma >= L/(4h)`, McDiarmid (Lemma 2.1) at deviation `gamma/4` needs
`exp(-m' gamma^2/(8L)) <= 1/20`, satisfied by `m' >= 6400 h^2/L` together
with `tau <= gamma/4` (same condition: `tau^2 = 25L/m' <= (L/16h)^2` iff
`m' >= 6400 h^2/L`). The brute-force cap `m' <= n_b/L` then needs
`n_b >= 6400 h^2`, i.e. `n >= 20000 u h^2` over `nb = u+1` blocks
(loose constants). By `X5(2)`, `n >= C0 N*(B) >= C0 c_B B^4 u/L >=
C0 c_B h^4 u/L`, whose ratio to `20000 u h^2` is `C0 c_B h^2/(20000 L)
>= C0 c_B L/20000 >= C0/(52500 * 10000)` at `L >= 2`; so `C0 = 10^9`
suffices uniformly (exact: `10^9 * (1/52500) * 2 = 38095 > 20000`,
verifier block [K]). *If* the gap held, item (b) of the packet would be
satisfied at `C0 = 10^9`. It does not hold without `WinSep`
(Theorems 2-3), and:

- no audited `B = L` branch guarantees a `WinSep` output on its home
  class (counterexamples: `T` is R1 and near-periodic; balanced block
  words have rotation-window pairs at distance `2` across a block
  boundary shift by one);
- checking `WinSep` for a length-`L` candidate by pairwise window
  distances costs `O(L^3)`, which is not `O(nL)` at the sharp
  completeness scale `n = Theta(L(u + ln L))`; no `O(nL)` `WinSep`
  check at that scale is supplied here (the r2len `O(J^2 L) <= O(nL)`
  bound there used `J >= 6L/5` and a `Bcap` definition incompatible with
  the `B = L` sharp scale, §2).

So Lemma 6.1 yields no (P-sound) clause for any current `B = L` branch.

## 7. Per-branch consequences for (P-sound)

"Slice" = `|S| = L` only. All statements at `eps = 1/20`, Definition P.

| `B = L` branch | Slice (P-sound) (imported) | Effect of the adapted coupled test |
|---|---|---|
| Dispatch Euler (R1) | proved on slice (dispatch audit, slice reading); full (P-sound) **refuted** (blsound Thm 5) | **Still refuted, now also through the guard**: the test accepts `[T]` under `S_{L,8}` w.p. `> 7/8` at `n = ceil(C0 N*)` (Thm 4). No `C0` repairs it. |
| Alignment + verifier `V` (alignment-promise-check) | proved on slice at `C0 = 2 x 10^12` (audited, `|S| = L` only) | **Not upgraded.** The coupled test is unsound as a standalone guard on candidate `T` (Thms 2-4); whether the alignment decoder outputs `T` under `S_{L,8}`/`S_1` is unproved, so no new counterexample for this composite is claimed — and no clause is gained. |
| Blocks ACAG | proved on slice at `C0 = 2.4 x 10^12` (audited) | **Not upgraded, not refuted.** `T` is not a balanced ACAG candidate, so the branch abstains on the refuting candidate for structural reasons; its behaviour on all long truths remains open (blsound §5). The coupled test adds nothing: it is not a sound universal guard. |
| Near-periodic | **open** even on slice outside home class (final audit) | **Not upgraded.** `T` is in its home class and fails `WinSep`; the test accepts `T` under `S_1` (Thm 2/4). Its missing slice soundness is a separate open item. |

In particular, the packet's option (c) — a (P-sound) clause per `B = L`
branch with explicit `C0` via this test — is **not** obtained for any
branch. The exact failure point is the gap lemma: without `WinSep`,
`E_S[d_g] - E_g[d_g]` has no positive uniform lower bound (Theorems 2-3),
so no threshold `tau(n,L,u)` at the `C0 N*` scale separates the laws
through this statistic.

## 8. Finite verifier

`python3 docs/research/verify_506_full_read_coupled_guard.py` (standard
library only, exact `Fraction`/integer arithmetic). Blocks: [A] channel
constants; [B] `d_T` formula by exhaustion (`L = 4..7`); [C] `e_0, e_1,
e_2` closed forms by exhaustion; [D] position-independence spots;
[E]-[F] family-1 counts, gap formula, sign threshold `L = 24`; [G]
doubled-family primitivity, window counts, gap formula (2);
[H] gap bound and `< 1/8` spots; [I] `T` not `WinSep` spots; [J]
concentration constants via `e > 27/10`; [K] hypothetical-`WinSep`
`C0 = 10^9` arithmetic; [L] needed-`m'` exponential formula spot
(`L = 2000` exceeds the `C0 = 10^8` polynomial scale, exact);
[M] exponential-vs-polynomial ratio spots. Recorded output 2026-12-11:

```
[ok] lambda=14/15 (exact)
[ok] V=E[M^2]=3307/3136 (exact)
[ok] d_g formula for A^(L-1)C by exhaustion, L=4 (exact finite)
[ok] d_g formula for A^(L-1)C by exhaustion, L=5 (exact finite)
[ok] d_g formula for A^(L-1)C by exhaustion, L=6 (exact finite)
[ok] d_g formula for A^(L-1)C by exhaustion, L=7 (exact finite)
[ok] e0 closed form, L=4 (exact finite)
[ok] e1=E_g closed form, L=4 (exact finite)
[ok] e2 closed form, L=4 (exact finite)
[ok] e0 closed form, L=5 (exact finite)
[ok] e1=E_g closed form, L=5 (exact finite)
[ok] e2 closed form, L=5 (exact finite)
[ok] e0 closed form, L=6 (exact finite)
[ok] e1=E_g closed form, L=6 (exact finite)
[ok] e2 closed form, L=6 (exact finite)
[ok] e0 closed form, L=7 (exact finite)
[ok] e1=E_g closed form, L=7 (exact finite)
[ok] e2 closed form, L=7 (exact finite)
[ok] e2 independent of C positions (L=6, 4 windows, exact finite)
[ok] e1 independent of C position (L=6, exact finite)
[ok] S=A^L C window C-counts, L=10: {0: 1, 1: 10} (exact)
[ok] S=A^L C window C-counts, L=24: {0: 1, 1: 24} (exact)
[ok] S=A^L C window C-counts, L=40: {0: 1, 1: 40} (exact)
[ok] S=A^L C window C-counts, L=100: {0: 1, 1: 100} (exact)
[ok] gap1 formula =(14/15)/(L+1)*[sum-1], L=4 (exact)
[ok] gap1 formula =(14/15)/(L+1)*[sum-1], L=5 (exact)
[ok] gap1 formula =(14/15)/(L+1)*[sum-1], L=6 (exact)
[ok] gap1 formula =(14/15)/(L+1)*[sum-1], L=24 (exact)
[ok] gap1 formula =(14/15)/(L+1)*[sum-1], L=100 (exact)
[ok] gap1 first negative at L=24 (exact)
[ok] doubled S primitive, L=19 b=8 (exact finite)
[ok] doubled window C-counts n0=n2=L-b-1, n1=2b+2, L=19 b=8: {0: 10, 1: 18, 2: 10} (exact)
[ok] gap2 formula, L=19 b=8 (exact)
[ok] doubled S primitive, L=25 b=8 (exact finite)
[ok] doubled window C-counts n0=n2=L-b-1, n1=2b+2, L=25 b=8: {0: 16, 1: 18, 2: 16} (exact)
[ok] gap2 formula, L=25 b=8 (exact)
[ok] doubled S primitive, L=30 b=9 (exact finite)
[ok] doubled window C-counts n0=n2=L-b-1, n1=2b+2, L=30 b=9: {0: 20, 1: 20, 2: 20} (exact)
[ok] gap2 formula, L=30 b=9 (exact)
[ok] doubled S primitive, L=40 b=12 (exact finite)
[ok] doubled window C-counts n0=n2=L-b-1, n1=2b+2, L=40 b=12: {0: 27, 1: 26, 2: 27} (exact)
[ok] gap2 formula, L=40 b=12 (exact)
[ok] doubled S primitive, L=100 b=8 (exact finite)
[ok] doubled window C-counts n0=n2=L-b-1, n1=2b+2, L=100 b=8: {0: 91, 1: 18, 2: 91} (exact)
[ok] gap2 formula, L=100 b=8 (exact)
[ok] A^LC primitive spot (exact)
[ok] gap2 <= (392/225)(59/60)^(L-2), L=100 (exact)
[ok] gap2 < 1/8=L/(4h), L=100 (exact)
[ok] gap2 <= (392/225)(59/60)^(L-2), L=200 (exact)
[ok] gap2 < 1/8=L/(4h), L=200 (exact)
[ok] gap2 <= (392/225)(59/60)^(L-2), L=400 (exact)
[ok] gap2 < 1/8=L/(4h), L=400 (exact)
[ok] A^(L-1)C min window dist=2 < 2L/5-1, L=10 (exact)
[ok] A^(L-1)C min window dist=2 < 2L/5-1, L=24 (exact)
[ok] A^(L-1)C min window dist=2 < 2L/5-1, L=100 (exact)
[ok] A^(L-1)C min window dist=2 < 2L/5-1, L=400 (exact)
[ok] (27/10)^50>16 so 2exp(-50)<1/8 (exact)
[ok] (27/10)^25>2^12 so 2exp(-25/2)<1/8 (exact)
  [info] C0=100000000: C0*c_B*L at L=2 is 3809.5 (exact), need >=20000
  [info] C0=1000000000: C0*c_B*L at L=2 is 38095.2 (exact), need >=20000
  [info] C0=10000000000: C0*c_B*L at L=2 is 380952.4 (exact), need >=20000
[ok] hypothetical C0=10^9 suffices, 10^8 does not (exact)
[ok] tau<=gamma/4 iff m'>=6400 h^2/L (exact)
  [info] L=24: needed-m' lower formula ~6.626e+03, 160*C0*L^5 at C0=1e8 = 1.274e+17
  [info] L=50: needed-m' lower formula ~3.308e+04, 160*C0*L^5 at C0=1e8 = 5.000e+18
  [info] L=100: needed-m' lower formula ~3.552e+05, 160*C0*L^5 at C0=1e8 = 1.600e+20
[ok] needed-m' lower formula > 160*10^8*L^5 at L=2000 (exact)
[ok] exp-vs-poly ratio <1 at spots L=600,1000,10000 (exact)
OK: all full-read-coupled-guard checks passed
```

Count: 62 `[ok]` checks.

## 9. Limitations and what remains open

- The refutation is for the r2len nearest-window one-sided purity test
  (and its constant-threshold variants at the `C0 N*` scale, by the same
  gap argument). It is **not** a proof that no `O(nL)` branch-coupled
  statistic exists. `(GUARD)` (blsound §6) remains open.
- Not refuted here (and not claimed): a two-sided nearest-distance test
  (§4 remark: fixes family 1 at polynomial scale, still fails family 2
  for the canonical threshold — a full anti-concentration treatment of
  arbitrary Dbar-only thresholds is not given); reweighted per-read
  distances; sketch/likelihood tests conditional on `(O3)`; branch-specific
  abstention of the blocks branch on long truths.
- Already refuted elsewhere and consistent here: exact-match counts and
  fixed-span marginals on the same families (blsound Theorems 3-4);
  spectrum-agreement alone (block pair, alignment-check audit);
  cross-batch stability on `A^{L-1}C` (alignment-check §6).
- The `WinSep` conditional slice (§6) is a correct gap statement with
  fitting sample arithmetic, but no current `B = L` branch outputs
  `WinSep` candidates and no `O(nL)` `WinSep` check at the sharp scale
  is supplied. Whether a redefined home subclass with `WinSep` outputs
  and a linear check exists is open.
- No Lean, no milestone claim, no general `O(nL)` lower bound. The
  convolution obstruction for exact likelihood evaluation remains a
  labelled conjecture in the sources.

## Ledger

- **Question.** For the `B = L` branches at `eps = 1/20`, can (P-sound)
  against truths `S` with `L < |S| <= B` be obtained in `O(nL)` at
  `n >= C0 N*(B,L,delta)` by a branch-coupled test against the specific
  length-`L` candidate `g` — concretely, by adapting the r2len
  nearest-window-distance statistic with a Monte Carlo reference, proving
  a uniform gap `E_S[stat] - E_g[stat] >= gap(L,|S|)` (including
  `A^L C` vs `A^{L-1}C` and the doubled family), and fitting the needed
  sample size under `C0 N*` via `X5(2)`, the sharp `B = L` scale, and
  `N*(L+1) <= 36 L^5`?
- **Result.** No for this statistic, with explicit families. The adapted
  test is defined (§2) and complete, but the gap lemma is false without
  `WinSep`: against `g = A^{L-1}C`, truth `A^L C` gives an exactly
  negative gap from `L = 24` (`-(14/15)/(L+1)` asymptotically, Thm 2),
  and the doubled truth `A^{2L-2-b} C A^b C` gives an exponentially small
  positive gap `<= (392/225)(59/60)^{L-2}` (Thm 3). The one-sided test
  therefore accepts the wrong candidate with probability `> 7/8` at
  `n = ceil(C0 N*)` for every fixed `C0` (Thm 4); the doubled family
  would need exponentially many test reads, exceeding the polynomial
  soundness scale `N*(2L) <= 160 L^5` (imported upper bound). No (P-sound)
  clause is obtained for any `B = L` branch (§7 table); the Euler branch
  is refuted through the guard as well, the blocks branch is neither
  upgraded nor refuted, and `(GUARD)` remains open. A `WinSep`-conditional
  gap does hold with fitting arithmetic at `C0 = 10^9` (§6) but applies
  to no current branch output.
- **Epistemic class.** Mathematical proof (exact gap computations,
  concentration, sample-size comparisons) conditional on the audited
  imports listed in §1 and on blsound's Theorems 2/5 at their stated
  scopes; exact finite computation (verifier, 62 checks). The r2len
  `WinSep` proof is reused only under its hypothesis (§6). No Lean, no
  general lower bound, no milestone completion.
- **Assumptions.** `#506` scope lock; exactly `eps = 1/20`; Definition
  P/V of composition3 (audited); `X5(2)` with `c_B = 1/52500`, `X5(3)`,
  `X2'(c)` (audited); blsound polynomial `N*` upper bounds and class
  memberships (§§3-4 there); dispatch R1 status of `A^{L-1}C` (audited).
  Standard inequality used as stated: McDiarmid bounded differences.
- **Evidence.** Proofs in §§2-7; `verify_506_full_read_coupled_guard.py`
  (62 exact checks: exhaustion of `d_T` and of `e_0/e_1/e_2` for
  `L = 4..7`, window-count and primitivity spots, gap formulas (1)-(2),
  sign threshold `L = 24`, exponential-vs-polynomial spots).
- **Failed approaches.** (i) Nearest-window gap without `WinSep`:
  refuted by sign (family 1) and by scale (family 2) — the `eps_L`
  decay terms in r2len Lemma 5.2 are exactly what `WinSep` buys, and
  `A^{L-1}C` windows at distance `2` make them `Theta(1)`.
  (ii) One-sided purity threshold: accepts whenever the gap is negative,
  at every sample size. (iii) Two-sided threshold as a rescue: fixes
  family 1 polynomially but not family 2 (exponential gap), and departs
  from the r2len test. (iv) `WinSep` restriction of the candidate:
  vacuous for current branches and not checkable in `O(nL)` at the sharp
  scale by the supplied method. (v) Carrying over the r2len
  `m' >= 100 Bcap^3/L` guard: abstains at every `B = L` completeness
  input. (Monte Carlo exploration of the same gaps during the packet
  agreed with the exact formulas once the window-counting was corrected;
  the exact formulas are the evidence.)
- **Recommended next packet.** Independent audit of this note (especially
  Lemma 3.1/`e_c` algebra, Theorem 4's `tau` lower bound at the imported
  `N*(2L)` upper scale, and the §6 `J = L` re-run). Then either (i) attack
  `(GUARD)` with a statistic whose mean gap is proved uniform over
  length-`L` candidates (not nearest-window), or (ii) prove
  branch-specific abstention of the blocks branch on long truths, or
  (iii) formalize an anti-concentration statement closing all
  `Dbar`-only threshold variants. `(GUARD)`, `(O3)`, cross-length `(US)`
  and `X5(5)` remain open as labelled in blsound §6.
- **Branch and commit.** `research/506-s49-blguard-20261211`; this note
  and `verify_506_full_read_coupled_guard.py` are committed on that branch
  (signed commits in the branch history). Not merged.
