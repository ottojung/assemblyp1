# `B = L` candidates against longer truths via the pairwise route: pairwise Bhattacharyya separation transfers, the composite `O(nL)` candidate-only gap does not (#506)

Status: **independently audited in `full-read-pairwise-guard-audit-506.md`
(`f86a21d`): the transfer (Theorem 1) PASS; the composite negative findings
PASS with repairs; the reduction to (BL-GAP) PASS with repairs (the displayed
threshold needs `C0` unbounded in `u`; use `t = sqrt(2/m')` with
`C0 = 128/c_*`, add an `n < L` guard, and fix the quantifier order); the
verifier PASS with minor repairs**. Research note, reduction to one exact open separation statement,
session 49, 2026-12-11, branch `research/506-s49-blpair-20261211`, base
`origin/optimal-noisy` at `8bb17e9` (pulled first; worktree initially created at `b0f7976`, rebased onto the raised tip before committing).** No Lean, no merge, no
manuscript or slide change. This note does not solve milestone 2, does not
discharge `X10'` of the promise composition, and claims no general lower
bound and no impossibility for statistics other than the named ones. It
answers the packet question in two parts: the *pairwise* separation needed
by the medium-length route **does** transfer to length-`L` candidates
(Theorem 1, imported at its audited scope), but every *composite* realization
of that route proposed so far — rival enumeration/GLR, the nearest-window
mean statistic, fixed-order/fixed-span marginals, exact-match counts, and
the blocks branch's own rounded spectrum/pair statistics — fails on explicit
class families at the honest `C0 N*(h,L,delta)` budget (Theorems 2–3). The
exact remaining open statement is the scalar candidate-only gap `(BL-GAP)`
of §7 (sufficient for a `P`-sound guard, not claimed necessary), together
with its general-test form `(GUARD_BL)`; both are tested on the known hard
families in §5.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2; exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`). No other noise rate is considered.

Sources read and used, at their audited statements unless flagged:
`composition3-promise-506.md` with `composition3-audit-506.md` (Definition P,
Definition V/`VERIFY_u`, `X10'`, yardstick `X5` items 1–4);
`r2-composite-check-506.md` with `r2-composite-check-audit-506.md`
(Theorem 2.6/Corollary 2.7 pairwise bound at `6N*`, PASS with repairs;
Theorems 4.1–4.2 and the GLR cost bound, PASS as bounds; score-only
refutation at `L = 2`, PASS at its scope; exact-window refutation at the R2
scale, FAIL as stated there and conditional on `X5(5)` — not used here);
`r2-length-composite-506.md` with `r2-length-composite-audit-506.md`
(branch `B*` on `W_band`: caps `Bcap`/`Kguard` with the `40/21` repair, the
`WinSep` gap lemma, the branch-coupled nearest-window test, PASS with
repairs); `r1-length-composite-506.md` with `r1-length-composite-audit-506.md`
(the same ported to R1 with guard `J >= L+1`, PASS with repairs);
`full-read-length-guard-506.md` with `full-read-length-guard-audit-506.md`
(spike lemma, exact-match and order-`L` refutations, the doubled family,
`(GUARD)`, the polynomial bounds `N*(L+1,L,1/8) <= 36L^5`,
`N*(2L,L,1/8) <= 160L^5`, PASS with the placement-average and verifier
repairs recorded there);
`full-read-coupled-guard-506.md` with `full-read-coupled-guard-audit-506.md`
(adapted nearest-window test refuted: exact negative and exponentially
small gaps, PASS with the McDiarmid-deconditioning and two-sided-variant
corrections; the `WinSep`-conditional slice at `B > L`, PASS with scope
repair);
`nstar8-cross-length-us-506.md` with `nstar8-audit-506.md` (cross-length
`(US)` OPEN, no counterexample; Proposition 4.1 `p_S != p_T`);
`full-read-blocks-506.md` with `full-read-blocks-audit-506.md` (slice
`(P-sound)` at `C0 = 2.4 x 10^12`, full `(P-sound)` open there).
The blocks-branch abstention note on
`origin/research/506-s49-blabst-20261211` at `fc06f40`
(`full-read-blocks-abstain-506.md`, the `S_a` family) is **UNAUDITED
context**: its population spectrum/pair equalities are independently
recomputed exactly in this note's verifier (block F), but its
concentration-to-output step is used only at that unaudited scope and is
labelled as such wherever it is load-bearing.

Companion finite verifier:
[`verify_506_full_read_pairwise_guard.py`](verify_506_full_read_pairwise_guard.py)
(standard library only; exact `Fraction`/integer arithmetic except lines
labelled NUMERIC; 100 checks). Recorded output is in §9.

Labels: **proved** (argument here), **imported** (proved in an audited note
named), **conditional** (proved under a stated hypothesis), **verified
finite** (exact bounded computation, evidence only), **open**.

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`. `D(P,Q) = -ln sum_y sqrt(P(y)Q(y))` is the Bhattacharyya
divergence. `g` is a length-`L` candidate, `S` a longer truth (`h = |S| > L`),
both in `C_506(L)`.

- **Theorem 1 (pairwise separation transfers; §2).** For every
  `L >= 2`, `u >= 3`, and every pair `(g,S)` as above, with
  `n0 = N*(h,L,2^-u)` (the budget the truth `S` itself forces),
  ```
  n0 * D(q_g,q_S) >= ((u-2) ln 2)/2,
  n0 * min(KL(q_g||q_S), KL(q_S||q_g)) >= (u-2) ln 2,
  ```
  and the oracle Bayes test for the known pair has both errors `<= 2^-u`
  at every `n >= 6 n0`. Since `B >= h` and `N*` is nondecreasing in `B`,
  the same test works at the honest budget `n >= 6 N*(B,L,2^-u)` whatever
  (unknown) `B` is. The exact separation this route needs is `D`, not `KL`
  alone: the `KL` form is necessary but, for general laws, not sufficient
  (the audited abstract ratio example). No `(US)`, no `WinSep`, and no
  length restriction are used. This is the audited Theorem 2.6/Corollary
  2.7 of the composite-check note applied at `B = h`; the length-`L`
  restriction on `g` is vacuous for it.
- **Theorem 2 (enumeration does not give an absolute-constant composite;
  §3).** Turning the pairwise test into a composite test by running it
  against every rival of length `<= Bcap` costs `Omega(M n L)` work under
  `(O3)` (and `O(4^{Bcap} nL)` is the fastest known exact GLR upper bound),
  with `M` exponential in `Bcap`, and the union bound needs per-pair
  exponent `u + ceil(log2 M) >= u + 2Bcap - O(1)`, so the `C0` supplied by
  the audited stability conversion grows exponentially in `Bcap`. Absolute
  `C0` and `O(nL)` follow from enumeration only when `M = O(1)` — i.e. when
  a short list is promised to contain the truth, which a longer truth
  defeats. `(O3)` (exact `O(L)`-per-read evaluation of `q_g`) is open.
- **Theorem 3 (the r2len candidate-only gap does not transfer; §5.1).**
  For the nearest-window statistic `d_g`, the uniform gap
  `E_S[d_g] - E_g[d_g] >= L/(4|S|) > 0` that makes the medium-length
  branch `B*` (and its R1 port) work is false at `|g| = L` in both
  directions: against `g = A^{L-1}C`, the truth `A^L C` gives an exactly
  negative gap from `L = 24`, and the doubled truth `A^{2L-2-b}CA^bC`
  (`b = 8`) gives a positive gap `<= (392/225)(59/60)^{L-2}`, too small to
  resolve at `n <= 160 C0 L^5` for any fixed `C0` (audited coupled-guard
  note; rechecked exactly here). The `WinSep` hypothesis is exactly what
  the gap proof buys, and no current `B = L` branch guarantees a `WinSep`
  output (audited witnesses for all four branches).
- **Reduction (§§4, 7).** A candidate-only per-read mean statistic
  `phi_g in [0,1]`, computable in `O(L)` per read, gives a `P`-sound
  `O(nL)` guard (fixed-candidate form) **if** it satisfies the uniform
  normalized gap
  ```
  (BL-GAP)   min over g,S as above of  gamma(g,S)^2 * N*(h,L,2^-u) / u  >=  c_* > 0
             with gamma(g,S) = E_S[phi_g] - E_g[phi_g]  (signed),
  ```
  for one absolute `c_*`. This is the exact separation the pairwise route
  needs once it is made composite and `O(nL)`. `(BL-GAP)` for the scalar
  mean form is **open**; it is sufficient, not proved necessary, for the
  general guard `(GUARD_BL)` of §7. No current `B = L` branch is upgraded:
  Euler is refuted outright, blocks is refuted on longer truths by the
  `S_a` family (unaudited note; population equalities verified finite
  here), alignment-`V` and near-periodic keep only their slice status
  (§6 table).

## 1. Setting and the guard requirement

Benchmark and scope lock as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). `C_506(L)`
is the class of primitive circular words of length `h >= L` with singleton
own-length `L`-spectrum fibre. `q_S` is the read law. Definition P and
Definition V are as in composition3 §3.2 (audited): a branch is
promise-certified if **(P-complete)** holds on its home class at
`N_q <= c_q N*` and **(P-sound)** holds for every `S` with `|S| <= B` at
`n >= C0 N*(B,L,2^-u)`. Every current `B = L` branch proves at best
**(P-complete)** on its subclass and (P-sound) on the slice `{|S| = L}`;
the `|S| > L` part is what is at issue.

A shared guard for a length-`L` candidate is a randomized worst-case
`O(nL)` test `Psi(Y_1..Y_n, g, u)`, `|g| = L`, with absolute `C_G, C0`:

- **(G-complete)** if `|S| = L`, `g` a rotation of `S`, and
  `n >= C_G L(u + ln L)`, then `Pr[Psi accepts] >= 1 - 2^-u`;
- **(G-sound, fixed candidate)** if `|S| = h > L`, `B >= h`,
  `n >= C0 N*(B,L,2^-u)`, then `Pr_S[Psi accepts g] <= 2^-u`.

The strong form `Pr_S[exists length-L g accepted] <= 2^-u` is what a
selector without a union bound needs; the refutations below already fail
the fixed-candidate form at a single `g`, which is stronger. Note the
budget honesty built into (G-sound): a truth of length `h > L` forces
`B >= h`, and `N*` is nondecreasing in `B`, so the weakest (hence the
binding) hypothesis is at `B = h`: `n >= C0 N*(h,L,2^-u)`. The estimator
does not know `h` or `B`; every statement below is phrased so that the
thresholds depend only on `(n,L,u,g)` and the reads.

Imported yardstick (composition3 `X5`, audited): monotonicity in `B`;
`N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L` with `c_B = 1/52500`;
`10^-8 L(u+ln L) <= N*(L,L,2^-u) <= 15000 L(u+ln L)`;
`N*(B,L,2^-(u+1)) <= 5 N*(B,L,2^-u)` (`X2'(c)`). Imported polynomial upper
bounds (length-guard note Theorem 2, audited):
`N*(L+1,L,1/8) <= 36L^5`, `N*(2L,L,1/8) <= 160L^5`. The general uniform
upper bound `X5(5)` (`N* <= C B^4 t/L`) remains **open** and is not used.

## 2. The pairwise separation transfers (Theorem 1)

**Theorem 1 (proved by import, at `B = h`).** *Let `L >= 2`, `u >= 3`,
`g in C_506` with `|g| = L`, `S in C_506` with `|S| = h > L`. Put
`n0 = N*(h,L,2^-u)`. Then*
```
n0 * D(q_g,q_S) >= ((u-2) ln 2)/2,                            (2.A)
n0 * min(KL(q_g||q_S), KL(q_S||q_g)) >= (u-2) ln 2,           (2.B)
```
*and the Bayes test declaring `g` iff `q_g(Y) >= q_S(Y)` has both errors
`<= e^{-nD} <= 2^-u` at every `n >= 6 n0`.*

*Proof.* This is Theorem 2.6 and Corollary 2.7 of
[r2-composite-check-506.md](r2-composite-check-506.md) (audited PASS with
repairs: the Bayes-test direction, and `C0 = 6` as the minimal integer for
that argument at `u = 3`) with the ceiling taken as `B := max(|g|,|S|) = h`.
Both words are in the class `|.| <= B`; `g` is not a rotation of `S`
(lengths differ), so `D > 0` (their Lemma 2.5: `q_g = q_S` would force
`p_g = p_S` by invertibility of `K`, impossible cross-length by nstar8
Proposition 4.1, audited). The estimator attaining `n0` at ceiling `h`
induces a pair test with both errors `<= 2^-u`; Bretagnolle–Huber
(Lemma 2.1 there) and the necessity lemma (Lemma 2.3) give (2.A), and
`D <= minKL/2` (Lemma 2.4) gives (2.B). Sufficiency is Lemma 2.2 there:
at `n >= 6n0`, `nD >= 3(u-2) ln 2 >= u ln 2` for `u >= 3` (verifier block
A, exact). Finally `n >= C0 N*(B,.)` with `B >= h` implies
`n >= 6 N*(h,.)` once `C0 >= 6`, by monotonicity. `[]`

So the separation the pairwise route needs is exactly (2.A): a lower bound
on the *affinity* divergence at the scale of the truth-forced budget. Three
clarifications, all imported at audited scope:

1. **`KL` alone is the wrong sufficient statistic.** (2.B) is necessary,
   but Corollary 2.7 does not follow from `minKL`: for general laws
   `minKL/D` is unbounded (composite-check Proposition 2.8, audited; the
   abstract three-point family there is not a read-law pair, and boundedness
   of `minKL/D` over read-law pairs is neither proved nor needed). A proof
   route that lower-bounds only `KL(q_g||q_S)` at the `(US)` scale therefore
   does not by itself give the pairwise test at `C0 N*`.
2. **No `(US)` is needed pairwise.** Cross-length `(US)`
   (`KL >= cL/B^4` uniformly) is **open** (nstar8, audited; no
   counterexample found). The explicit unconditional bound audited there
   and in the length-guard note,
   `D >= (1/8)(4lambda^2)^m unit^2 >= (98/225) unit^2` with
   `unit = gcd(h,L)/(hL)` and `m >= 1` the first non-vanishing marginal
   order (scope `h, L <= 2L` there; verifier block B recomputes the values
   for the three families of §5), is positive but weak at the adjacent
   lengths: multiplied by the `X5(2)` lower bound `c_B h^4 u/L` it gives
   only `O(u/L)` for `h = L+1` (verifier block B, exact with a rigorous
   `ln 2` bracket), far below `((u-2)ln2)/2`. Hence the relative form
   (2.A) — separation measured against `N*` itself — is strictly stronger
   than what the explicit absolute bounds currently deliver, and is the
   correct statement of "the budget that `S` forces". (Uniform `(US)` at
   the `cL/B^4` scale *would* give (2.A) from `X5(2)`, since then
   `N* D ≳ N* KL/…` up to the `minKL/D` bridge of item 1; it is open and
   would not by itself give a composite `O(nL)` test, §3.)
3. **The test is an oracle.** Theorem 1 knows both laws. Removing the
   oracle — one test, from `(Y,g,u)` alone, sound against *every* longer
   `S` simultaneously in the fixed-candidate sense and in `O(nL)` time —
   is the whole remaining problem (§§3–4). With `B` known and unrestricted
   work a composite test exists at `C0 = 1` (composite-check Theorem 4.1,
   audited: accept iff an optimal `B`-estimator outputs the `g`-class);
   that is length-`B`-known and superlinear, not the pairwise route.

## 3. Enumeration/GLR does not implement the pairwise route in `O(nL)`

**Theorem 2 (method cost; proved here from imported bounds).** *The
composite test obtained by running the pairwise Bayes test of Theorem 1
against every rival `R` with `|R| <= Bcap`, where
`Bcap = Bcap(n,L,u)` is the r2len cap
`max{L, max{b : 1000 b^4 u <= nL}}`, has, under `(O3)`, work
`Omega(M n L)` where `M >= 4^{Bcap}` is the rival count, and the union
bound over rivals needs per-pair exponent
`u' = u + ceil(log2 M)`; the audited stability conversion
(`X2'(c)`) then supplies only an exponential-in-`Bcap` sufficient `C0`.
In particular this route gives absolute `C0` and `O(nL)` only if
`M = O(1)`.*

*Proof.* The rival count is `M <= sum_{h<=Bcap} 4^h <= (4/3)4^{Bcap}`
(verifier block H, exact), and `ceil(log2 M) >= 2Bcap - O(1)`. Under
`(O3)` each likelihood `q_R(Y_i)` costs `O(L)`, so evaluating all rivals
costs `Omega(M n L)` for the literal enumeration (an upper bound, not a
lower bound on all algorithms; the fastest known exact GLR upper bound is
`O(4^{Bcap} nL)` with `(O3)`, `O(4^{Bcap} n Bcap L)` without —
composite-check §4.3, audited PASS as an upper bound). Statistically, under
`s` the GLR errs only if some rival beats `s` pairwise; by Theorem 1 at
exponent `u'` each pairwise error is `<= e^{-nD} <= 2^{-u'}` once
`n >= 6 N*(Bcap,2^{-u'})`, and the union bound over `M` rivals closes at
`2^{-u}`. Converting `N*(B,2^{-u'})` to `N*(B,2^{-u})` by `X2'(c)` costs
the factor `5^{ceil((u'-u)/2)}`, exponential in `Bcap` (this is a
sufficient constant from that conversion, not a proved necessary one).
The audited list version (composite-check Theorem 4.2) is exactly the
`M = O(1)` case: absolute `C0 = 6·5^{ceil(ceil(log2 M)/2)}` and `O(MnL)`
work, *conditional on `(O3)`* and on the promise that the list contains
the truth. A longer truth `S` is not in any `O(1)` list computable from
`(Y,g)` alone by any audited result; enumerating all lengths `<= Bcap`
is the exponential list above. `[]`

Two honest-budget remarks. First, under the promise `n >= C0 N*(B,.)` with
`C0 = 10^8` one has `B <= Bcap` (r2len Lemma 4.1, audited with the `40/21`
factor repair), so `Bcap` is a legitimate *ceiling* for rival lengths; but
`N*(Bcap)` may exceed `n/C0` (`X5(5)` open), so Theorem 1 at ceiling
`Bcap` does not apply at the given `n` — the ceiling must stay at `h`,
which the estimator does not know. Second, `(O3)` — deterministic
`O(L)`-per-read word-RAM evaluation of `q_g(y)` with likelihood-sign
precision — is **open** (middle-band-certified audit, imported). Naively
`q_g(y) = (60^{-L}/L) sum_x 57^{matches(y,W_x^g)}` costs `O(L^2)` per read
for `|g| = L`; the `O(L log L)` FFT route per read is `O(nL log L)`
overall. No superlinear lower bound for composite testing is proved here
or in the audited notes; the word-RAM convolution obstruction remains a
labelled conjecture in the sources.

## 4. What a candidate-only mean statistic would need: `(BL-GAP)`

The medium-length branches `B*` (R2) and `B_R1*` (R1) do not enumerate
rivals. They use one candidate-only statistic, the mean nearest-window
distance `d_g`, whose mean gap over *every* rival is uniform
(`>= L/(4|S|)` for `WinSep` `g`), compared against a Monte Carlo reference
simulated from `q_g`, with the work cap `m' <= n_b/U` making the
brute-force distances `O(nL)`. This section states the exact analogue
needed at `|g| = L`, proves that it suffices, and thereby isolates the
open separation statement. The scalar-mean form is a *template*: §5 tests
the proposed instances, and §7 records that `(BL-GAP)` is sufficient, not
claimed necessary, for a general guard.

**Definition (admissible statistic).** For each `L` and each `g` with
`|g| = L`, an admissible `phi_g : Sigma^L -> [0,1]` is a deterministic
function computable in worst-case `O(L)` word operations per read (after
`O(L^2)` preprocessing in `g`, which is `O(nL)` when `n >= L`), uniformly
in `g`. The nearest-window failure below is partly that `d_g/L` costs
`O(L^2)` per read naively, forcing the cap `m' <= n/L`.

**Lemma 4.1 (mean-gap sufficiency; proved here).** *Suppose admissible
`phi_g` exist with an absolute `c_* > 0` such that for all `L >= 2`,
`u >= 3`, `g` of length `L` in `C_506`, and `S in C_506` with
`h = |S| > L`,*
```
gamma(g,S) := E_S[phi_g] - E_g[phi_g]  >=  sqrt(c_* u / N*(h,L,2^-u)).   (BL-GAP)
```
*Then there is an absolute `C0` and a worst-case `O(nL)` test satisfying
(G-complete) and (G-sound, fixed candidate).*

*Proof sketch (constants loose; the displays are the load-bearing steps).*
Split the reads into `nb = u+1` blocks. In each block use `m'` fresh test
reads and `m'` simulated reads from `q_g` (`O(m'L)` coins, bounded-bias
specification as in the audited R1 port, or exact uniform words),
compute the means `Dbar`, `Ehat` of `phi_g`, and accept the block iff
`Dbar <= Ehat + 2t` with `t = gamma_hat/4` proxied by the Hoeffding scale
`t = sqrt(8(u+3)/m')` (take `m'` the full block size; `phi_g` costs
`O(L)` per read so no `n/L` cap is needed). Hoeffding for `[0,1]`
variables gives each mean within `t` of its expectation with probability
`>= 1 - 2e^{-2m't^2}`; with the displayed `t` and `gamma >= 4t` (which
holds at `n >= C0 N*(h)` for `C0` absolute in terms of `c_*`, since
`m' ≍ n/(u+1)` and `(BL-GAP)` is exactly `gamma^2 N*/u >= c_*`), a wrong
block acceptance needs a deviation `>= gamma/4`, probability
`<= 1/20` after the two means (the r2len per-block budget; cf. their
Lemma 6.2, audited). Strict-majority over `nb = u+1` blocks lifts
per-block `< 1/20` to `<= 2^-u` by Chernoff
(`D(1/2||1/20) >= ln 2`, iff `100 >= 76`), as in the audited r2len §6.
Completeness: under `S` a rotation of `g` the two means have the same
expectation and the same Hoeffding bound applies at any `m' >= 1`.
Work is `O(nL)` by admissibility plus `O(m'L)` simulation per block.
The estimator uses only `(n,L,u,g)`; `h` enters only through the promise
`n >= C0 N*(h) <= C0 N*(B)`. `[]`

Contrapositive use: to refute a proposed admissible statistic it suffices
to exhibit, for arbitrarily large `L` (and fixed `u`, say `u = 3`), a class
pair `(g,S)` with `|g| = L < h` and `gamma(g,S) <= 0`, or
`gamma(g,S)^2 N*(h,L,2^-u)/u -> 0` along the family (using an upper bound
on `N*` at that `h`, since the budget is at most a constant times it).
§5 does this for every statistic proposed so far. Note `(BL-GAP)` at
`h > L` is vacuous for the score `s_g = log q_g`: it is unbounded and not
known to be `O(L)`-per-read, so it is outside the admissible class until
`(O3)` is resolved (§5.3).

## 5. Testing `(BL-GAP)` on the known hard families

### 5.1 The nearest-window statistic `d_g`: sign and scale both fail

Imported (coupled-guard note, audited PASS with repairs; verifier blocks
C–D here recheck the exact formulas independently). For
`g = T := A^{L-1}C` (primitive, singleton fibre, R1, and the output of the
dispatch Euler branch under the doubled truth):

- **Family 1, `S_1 = A^L C` (`h = L+1`).**
  `E_{S_1}[d_T] - E_T[d_T] = (14/15)/(L+1) * [(59/60)^{L-1} + (19/20)^{L-1} - 1]`,
  strictly decreasing bracket, **negative for all `L >= 24`**, tending to
  `-(14/15)/(L+1)`. Normalized `gamma = gap/L < 0`: `(BL-GAP)` fails its
  sign. (Mechanism there: the all-`A` window of `S_1` is on average
  closer to `W_T` than a typical `T`-window, because its noisy reads
  usually have no `C` and miss the `-1` discount.) A two-sided variant
  would need `m' = Omega(L^3)`-scale reads at `B = L+1`; the coupled audit
  corrects the note's remark: at the `X5(2)` scale this needs
  `C0 = Omega(L)`, not a fixed `C0` — and it still fails Family 2.
- **Family 2, doubled `S_{L,b} = A^{2L-2-b} C A^b C` (`h = 2L`, `b = 8`).**
  ```
  E_S[d_T] - E_T[d_T] = ((L-b-1)/(2L)) * (196/225) * [(59/60)^{L-2} + (19/20)^{L-2}]
                      <= (392/225)(59/60)^{L-2}  > 0,
  ```
  exponentially small; in particular `< L/(4h) = 1/8` for large `L`
  (verifier spots `L = 100,200,400`, exact). Resolving it through the mean
  needs `m' >> 400L/gamma^2`, exponential in `L`, while the honest budget
  is polynomial: `n <= 160 C0 L^5 + 1` from the imported
  `N*(2L,L,1/8) <= 160L^5` (verifier: at `C0 = 10^8` the needed-`m'` lower
  formula already exceeds that scale at `L = 2000`, exact). Hence
  `gamma^2 N*/u -> 0`: `(BL-GAP)` fails its magnitude, for every fixed
  `C0`. The one-sided adapted test therefore accepts the wrong candidate
  with probability `> 7/8` at `n = ceil(C0 N*)` (audited Theorem 4 there,
  with the deconditioning repair).

The gap proof for `B*` uses `WinSep` three times (unique nearest window,
increment step, `eps_L` decay); `T` has minimum window distance `2`
(verifier block I), so none applies. Conditional slice (**imported**,
coupled-guard §6 as repaired by its audit): if `g` *is*
`WinSep(2/5 - 1/L)` with `L >= 400`, the gap `>= L/(4h)` does hold at
`J = L` and the sample arithmetic closes at `C0 = 10^9` **at `B > L`**
(the audit's scope repair) — our rivals have `h > L`, hence `B > L`, so
the scope is met for soundness against longer truths. But the slice is
vacuous for current branches: no audited `B = L` branch guarantees a
`WinSep` output (explicit witnesses for all four branches in the coupled
audit §4.3, PASS), and the Euler branch provably outputs the non-`WinSep`
`T` under `S_{L,8}`. (Checking `WinSep` itself is `O(L^2)` cyclic
autocorrelation, hence `O(nL)` at `n >= L`; the coupled audit corrects the
note's contrary remark. Availability of the check does not create a
`WinSep` output.)

### 5.2 Fixed-order, fixed-span, and exact-match statistics: gap exactly or exponentially zero

Imported (length-guard note, audited PASS; verifier blocks C, E here).
For the doubled family against the same `T`, **every** marginal of span
`<= b` coincides exactly (their Lemma 4.2; rechecked by exact counting:
`k`-mer laws for `k <= b+1`, pair `(C,C)` lags differing only at
`d = b+1`, and all `5988` span-`<=8` size-`<=3` pattern laws at
`L = 25, b = 8`). Consequently any admissible `phi_g` measurable with
respect to a span-`<=b` read marginal — fixed-order spectrum integrality
`INT_k` (`k = 9` is the audited front end), fixed-span pattern guards,
fixed-lag pair guards, well-supported-window counts at fixed `k` — has
`gamma = 0` exactly on this family. Exact-match counts
`N_hit(g) = #{i : Y_i in W_g}` have per-read mean gap at most
`L(19/20)^L` under *every* truth (each `q(w) <= (19/20)^L`), hence
`gamma^2 N*/u -> 0` at the polynomial budget `N*(L+1) <= 36L^5`
(their Theorem 3(a), audited). The inverse-channel order-`L` empirical
law fails completeness outright at the sharp scale by the spike lemma
(their Theorem 3(b), audited, for the stated threshold forms
`tau <= 1/(2L)`): it is not a `(BL-GAP)` failure but a variance failure —
per-read inverse statistics are exponentially small except on
exponentially rare spike reads.

### 5.3 The exact score `s_g = log q_g`: entropy cancellation; `(O3)` open

For `s_g`, `E_S[s_g] - E_g[s_g] = -KL(q_S||q_g) - (H(q_S) - H(q_g))`
(one line; verifier NUMERIC identity spot). The entropy difference is
uncontrolled in general, so `KL` separation (Theorem 1) does not imply a
score-mean gap. Two audited exact witnesses delimit this: at read length
`2` the pair `g = 0011`, `S = 01` has *identical* `s_g` laws although
`KL = 0.5094...` (composite-check §4.4(a), audited PASS at its scope —
candidate length `4 !=` read length `2`, so it refutes the score-only
*principle*, not a `B = L` instance); and at read length `3` the pair
`S = A^{198}C`, `g = A^{199}C` has `KL in [3.97e-8, 3.97e-8]` and score
mean gap `2.67e-4 < 1/8` (composition3 Remark 3.3'', audited PASS;
reproduced NUMERIC in verifier block G; again the candidate is the longer
word). For the two `B = L` hard families above the score gap is in fact
nonzero at small `L` (verifier NUMERIC: `E_S s_T - E_T s_T < 0` for
`L = 2..7` on Family 1) — **not** refuted there. The score route is blocked
instead by computability and uniformity: `s_g` is not admissible until
`(O3)` is proved (§3), and no uniform bound on
`|H(q_S) - H(q_g)|` vs `KL` over class pairs with `|g| = L < h` is proved
in any audited note. Claiming a score-based `(BL-GAP)` would require both;
claiming its impossibility would require a pair at `|g| = L` with exact
cancellation, which none of the audited notes exhibits. Both directions
are **open**; this note asserts neither.

### 5.4 The blocks branch statistics and the `S_a` family: rounded gap zero

Imported context (blabst note, **unaudited**; population part verified
finite here, verifier block F). At `L = 1600`, `h = 1601`, for
`200 <= a <= 223`,
```
S_a = A^a C^{975} A^{423-a} G^{203},     g_a = A^a C^{974} A^{423-a} G^{203}.
```
Exact finite facts (this verifier, independent implementation):
`S_a` is primitive; its cyclic `9`-mer counts are
`(A^9,C^9,G^9) = (407,967,195)` with each of the `32` boundary windows
once; at scale `lambda = 1600/1601` the rounded counts parse to
`(S_A,m_2,m_4) = (423,974,203)` (every population value `> 1/10` from a
half-integer, minimum `333/3202`); the population grid pair vector
(`E Qhat_d` from the mixture formula at `e = h-L = 1`, lags
`d = 203 + 100j`, `j = 1..13`, every positive value `> 1/4` from a
half-integer) rounds to the candidate `g_a`'s exact pair vector, and the
split search over `s in [200,223]` matches **uniquely at `s = a`** for
every `a`. All `(L-1)`-mers and `L`-windows of `S_{200}, S_{221}, S_{223}`
are distinct (singleton fibre by the functional-graph argument there).
Hence the blocks branch's own rounded statistics have population gap
*zero after rounding* on this family: `(BL-GAP)` fails for that statistic
(the unrounded values differ from the candidate integers by less than the
rounding margin). The blabst note's further step — concentration at the
displayed margins forces the branch to output the verified wrong `g_a`
with probability `>= 1 - 2^-u` at some `n >= C0 N*(1601,1600,2^-u)` for
every `C0,u`, refuting full `(P-sound)` for ACAG — is **unaudited** and is
recorded here only at that scope; the packet's premise adopts it, and the
population equalities it rests on are exactly the finite facts above.
The named guard families do *not* refute the blocks branch (verifier:
`A^L C` and the doubled family fail its spectrum parse; the scaled
witness `A^{408}C^{408}A^{408}G^{408}` at `h = 1632` parses to
`(800,400,400)` but its population pair vector matches no split — the
last clause is the blabst population computation, partially rechecked
here only for the parse).

Pairwise check on the same family (Theorem 1 applies): `gcd(1600,1601)=1`,
explicit `D >= (98/225)/(1600^2 · 1601^2) ≈ 6.7e-14` (verifier block B),
while `N*(1601,1600,2^-u) >= c_B · 1601^4 u/1600` (`X5(2)`). The oracle
pairwise test therefore separates `g_a` from `S_a` at six times the
truth-forced budget even though the blocks statistics do not — the failure
is in the statistic, not in the information.

## 6. Length guards, work caps, and per-branch consequences

**Length guards do not transfer as discriminators.** The r2len caps are
`Bcap(n,L,u) = max{L, max{b : 1000b^4u <= nL}}` and
`Kguard(L) = L·2^{ceil(L/25)} + L` (audited). At `J = |g| = L` both are
vacuous (verifier block J): `L <= Bcap` always, `L <= Kguard` always. The
useful direction `B <= Bcap` under the promise still holds (audited
Lemma 4.1 with the `40/21` repair) but says nothing about a length-`L`
candidate. The r2len test-read guard `m'L >= 100·Bcap^3` cannot be carried
over: at the `B = L` completeness scale `n = Theta(L(u+lnL))` it would
require `m' >= 100L^2` while the brute-force work cap for `d_g` at
`J = L` is `m' <= n/L = O(u+lnL)` — abstention at every completeness
input (coupled-guard §2, audited scope). Dropping the guard (as the
adaptation does) removes exactly the hypothesis that converts `Bcap`
into the sample exponent in the medium-length proof; `(BL-GAP)` replaces
it by the `N*(h)`-relative form, which needs no guard because `h` is
charged to the budget, not estimated.

| `B = L` branch | Slice / home status (imported) | Effect of the pairwise route |
|---|---|---|
| Dispatch Euler (R1) | `(P-complete)` on R1; slice `(P-sound)` (dispatch audit, slice reading) | **Refuted in full**: outputs verified `[A^{L-1}C]` under `S_{L,8}` w.p. `-> 1` at every `C0` (length-guard Thm 5, audited with the stated verifier repair); the `d_g` guard also accepts (Thm 3 above) |
| Blocks ACAG | `(P-complete)` on balanced class, slice `(P-sound)` at `C0 = 2.4x10^12` (audited) | **Refuted on longer truths** by `S_a` (unaudited blabst; population equalities verified finite here, §5.4). Not upgraded |
| Alignment + verifier `V` | slice `(P-sound)` at `C0 = 2x10^12`, `|S| = L` only (audited) | **Not upgraded**: no uniform gap proved for its statistic; behaviour on `S_a`/doubled families unproved either way |
| Near-periodic | `(P-complete)` on home class; `(P-sound)` outside open (audited) | **Not upgraded**: `A^{L-1}C` is in its home class and fails `WinSep` maximally; missing slice soundness is separate |

No branch gains a full `(P-sound)` clause from Theorem 1, from
enumeration (Theorem 2), from `d_g` (Theorem 3), or from the `WinSep`
conditional slice (no `WinSep` output guarantee). This is a failed
construction record for the named routes, not an impossibility theorem:
branch-coupled statistics beyond the named ones, vector-valued
goodness-of-fit statistics, and approximate-likelihood sketches are not
refuted here.

## 7. The exact open statements

**`(BL-GAP)` — OPEN (scalar-mean form).** *There exist an absolute
`c_* > 0` and admissible statistics `phi_g` (§4: `[0,1]`-valued,
`O(L)`-per-read) such that for every `L >= 2`, `u >= 3`, `g in C_506` with
`|g| = L`, and `S in C_506` with `h = |S| > L`,*
```
gamma(g,S) = E_S[phi_g] - E_g[phi_g] >= sqrt(c_* u / N*(h,L,2^-u)).
```
By Lemma 4.1, `(BL-GAP)` implies `(GUARD_BL)` below with an absolute
`C0`. Tested in §5: **false** for `phi_g = d_g/L` (sign, Family 1;
magnitude, Family 2), for every span-`<=b` marginal statistic (exactly
`0`, doubled family), for exact-match counts (exponentially small), and
for the blocks branch's rounded statistics (`0` after rounding, `S_a`).
Untested/open for: the exact score (outside the admissible class until
`(O3)`; entropy term uncontrolled, §5.3), all-lag pair statistics
(`O(nL log L)` by FFT per read in general, `O(nL^2)` naive — the doubled
family *is* detected at lag `b+1`, so this class is not refuted by
marginals, only by the `O(nL)` budget), and any statistic whose per-read
cost is `O(L)` but whose definition is not a fixed marginal.

**`(GUARD_BL)` — OPEN (general-test form).** *There exist absolute
`C_G, C0` and a worst-case `O(nL)` randomized test `Psi(Y,g,u)`,
`|g| = L`, satisfying (G-complete) and (G-sound, fixed candidate) of §1
for all `L >= 2`, `u >= 3`, with the soundness budget taken at `B = h`
(worst case, by monotonicity).* `(BL-GAP) => (GUARD_BL)`; the converse is
not claimed (a general test need not be a per-read mean). Boundary facts
(imported, audited): with `B` known and unrestricted work, the analogue
holds at `C0 = 1`; for a known pair, at `C0 = 6` (Theorem 1); conditional
on `(O3)` and an `O(1)` rival list containing the truth, at absolute
`C0` (Theorem 2, `M = O(1)` case). The gap is precisely: composite
uniformity over all `h > L` rivals + `O(nL)` computation + `B`-blindness,
at the `N*(h)`-relative budget.

What would close it, in order of the audited landscape: (i) an admissible
`phi_g` satisfying `(BL-GAP)` uniformly over non-`WinSep` length-`L`
candidates — the `WinSep` slice shows the shape of the proof and exactly
which hypothesis must be replaced; (ii) `(O3)` restricted to
branch-produced length-`L` candidates with precision, plus a uniform
score-gap bound controlling `H(q_S) - H(q_g)` (the entropy term is the
exact obstruction identified in §5.3); or (iii) a runtime lower bound
for composite testing at the `N*(h)` scale — currently only the
labelled convolution conjecture, **not** a theorem in any audited note,
and not claimed here. Cross-length `(US)` remains open and, by §2 item 1
and §5.3, would settle neither the `minKL/D` bridge nor the entropy term
by itself.

## 8. Limitations

- Theorem 1 is pairwise and oracle; it does not give a composite test.
  Theorem 2 bounds the *enumeration method*; no `O(nL)` lower bound for
  composite testing is proved.
- `(BL-GAP)` is a scalar-mean template. Vector-valued statistics (full
  empirical-law goodness-of-fit in a computable norm, all-lag
  autocorrelations at `O(nL)` via word-level tricks) and branch-coupled
  tests that are not candidate-only means are neither proved nor refuted.
  In particular the all-lag pair statistic detects the doubled family at
  lag `b+1`; its exclusion here is the `O(nL)` per-read budget, not
  information.
- The `S_a` refutation of the blocks branch rests on an unaudited note
  for its concentration step; only its population equalities are verified
  finite here. At the audited scope alone, the blocks branch's
  longer-truth status reverts to the coupled-guard table (open, not
  upgraded) — either way no `(P-sound)` clause is obtained.
- Score-gap statements for the `B = L` families are numeric at small `L`
  only (labelled NUMERIC in the verifier); no exact-cancellation pair with
  `|g| = L < h` is exhibited, and none is claimed not to exist.
- Small-`L` singleton-fibre checks in the verifier are among binary
  rivals with the forced letter count (exhaustive for spectrum-sharing
  rivals, as argued there); the all-`L` memberships used in the text are
  the audited lemmas cited.

## 9. Finite verifier

`python3 docs/research/verify_506_full_read_pairwise_guard.py` (standard
library only) checks, with exact `Fraction`/integer arithmetic except
lines labelled NUMERIC:

- [A] pairwise constants: `3(u-2) >= u`, `(u-2) >= u/3`, the dyadic
  identity (exact);
- [B] explicit `D` lower-bound values `98/(225L^2(L+1)^2)` (S1),
  `49/(450L^2)` (doubled, `gcd = L`), at `L = 1600,h = 1601` (`S_a`);
  the `X5(2)`-product below `((u-2)ln2)/2` and decreasing (exact `ln 2`
  bracket); the `36L^5`/`160L^5` exponent inequalities (exact bracket);
- [C] small read laws `L = 2..7` (S1) and `L = 5..8` (doubled `b = 2`
  analogue): normalization, primitivity, singleton fibre among binary
  rivals with forced C-count, `d_T` formula by exhaustion (`L = 4..6`),
  exact `d`-gap formulas (1)–(2), and NUMERIC `D > Dlb`, `KL,TV > 0`,
  score-gap sign (floats, corroboration only);
- [D] exact sign threshold `L = 24` for Family 1; doubled `b = 8` gap
  bound `< 1/8` at `L = 100,200,400`; needed-`m'` lower formula exceeding
  `160·10^8·L^5` at `L = 2000` (exact);
- [E] doubled marginal equalities by exact counting (`k <= b+1`, pair lags,
  `5988` span-`<=8` patterns);
- [F] `S_a` family: primitivity, `9`-mer counts, rounded parse
  `(423,974,203)`, spectrum margin `333/3202`, pair margin `> 1/4`,
  rounded pair vector, unique split `s = a` for all `a in [200,223]`,
  candidate spectrum/pair equality, distinct `(L-1)`-mers/`L`-windows at
  `a = 200,221,223`, scaled-witness parse, `A^L C` parse failure (exact);
- [G] score witness at read length `3` (exact laws; NUMERIC
  `KL ≈ 3.97e-8 < 1e-6`, gap `≈ 2.67e-4 < 1/8`) and the `L = 2` score
  blindness grouping (exact; scope caveat in §5.3);
- [H] rival-count bound `(4/3)4^B` and `ceil(log2 M_B) >= 2B-1` (exact);
- [I] `T` minimum window distance `2 < 2L/5-1` (exact finite);
- [J] `Bcap >= L` vacuity and the `m' <= n/L` work-cap equivalence (exact).

Recorded output 2026-12-11 (tail):

```
[ok] doubled: all 5988 span<=8 size<=3 pattern laws equal (exact counts)
[ok] S_221: length 1601 and primitive (exact finite)
[ok] S_221 spectrum margin min=333/3202 > 1/10 (exact)
[ok] S_221 pair margin min=0.3620 > 1/4 (exact)
[ok] S_221 rounded pair vector as in note (exact)
[ok] S_a family a=200..223: spectrum parse (423,974,203), candidate spectrum and grid pair vector match, unique split s=a (exact)
[ok] S_200: all (L-1)-mers and L-windows distinct (exact finite)
[ok] S_221: all (L-1)-mers and L-windows distinct (exact finite)
[ok] S_223: all (L-1)-mers and L-windows distinct (exact finite)
[ok] scaled witness h=1632 parses to (800,400,400) (exact)
[ok] A^L C at L=1600: spectrum parse fails (no C^9/G^9) (exact)
[ok] score witness laws normalise at read length 3 (exact)
[ok] NUMERIC score witness: KL=3.97e-08<1e-6, |score gap|=0.000267<1/8 (float; exact law above)
[ok] score blindness at L=2 (g=0011,S=01): T_g law identical (exact; candidate-length!=read-length scope)
[ok] rivals sum_{h<=B}4^h <= (4/3)4^B at B=10 (exact)
[ok] rivals sum_{h<=B}4^h <= (4/3)4^B at B=100 (exact)
[ok] rivals sum_{h<=B}4^h <= (4/3)4^B at B=1600 (exact)
[ok] ceil(log2 M_B) >= 2B-1 for B=2..59 (exact)
[ok] T min window distance 2 < 2L/5-1, L=10 (exact finite)
[ok] T min window distance 2 < 2L/5-1, L=24 (exact finite)
[ok] T min window distance 2 < 2L/5-1, L=100 (exact finite)
[ok] Bcap(n,L,u) >= L always, so J=L passes the cap vacuously (exact)
[ok] brute-force d_g work cap m'.J.L<=nL with J=L iff m'<=n/L (exact)
OK: 100 full-read-pairwise-guard checks passed
```

The computations are evidence for the finite instances; the
all-parameter statements are the proofs and imports cited.

## Ledger

- **Question.** Does the medium-length pairwise route — tell the found
  genome from any one rival at `n ≳ N*`, check fast against all rivals,
  with length guards `Bcap`/`Kguard` — transfer to `B = L` candidates
  against longer truths at the honest budget `n >= C0 N*(B,L,delta)`
  (`B` unknown, worst case `B = h`), in `O(nL)` time? Which separation
  (KL or test statistic) is needed, and does it hold on the `S_a` family
  and the guard families?
- **Result.** Pairwise, yes: the exact needed separation is the
  Bhattacharyya bound `n0 D(q_g,q_S) >= ((u-2)ln2)/2` at
  `n0 = N*(h,L,2^-u)`, which is **proved** for every pair (audited
  Theorem 2.6, applied at `B = h`), giving the oracle Bayes test at
  `6N*` with no `(US)` and no `WinSep`; the `KL` form is necessary only.
  Composite in `O(nL)`, no route known: enumeration/GLR is exponential
  in `Bcap` and needs `(O3)`; the `d_g` mean gap fails by sign
  (`A^L C`, `L >= 24`) and by exponential scale (doubled family);
  fixed-span/exact-match gaps are `0`/exponentially small (doubled, S1);
  the blocks rounded statistics have gap `0` after rounding on `S_a`.
  Reduced to the single open scalar separation `(BL-GAP)` (§7), sufficient
  for `(GUARD_BL)` by Lemma 4.1, tested and refuted for the named
  statistics. No `B = L` branch is upgraded; no impossibility claimed.
- **Epistemic class.** Analytical reduction: Theorem 1 and the family
  facts are imported at audited scopes (with audit repairs noted);
  Theorem 2 and Lemma 4.1 are proved here from those imports; `(BL-GAP)`
  and `(GUARD_BL)` are explicit **open** statements; the `S_a` branch
  refutation is unaudited context with its population core verified
  finite here. Exact finite computation (100 checks), floats only where
  labelled NUMERIC. No Lean, no milestone claim.
- **Assumptions.** `#506` scope lock; exactly `eps = 1/20`; Definition
  P/V with `N*` comparator knowing `B` not `h`; audited `X5` items 1–4
  (`c_B = 1/52500`), the audited polynomial upper bounds at `B <= 2L`,
  `u = 3`; standard Hoeffding/Chernoff inequalities as stated.
- **Evidence.** Proofs/imports in §§2–6; `verify_506_full_read_pairwise_guard.py`
  (100 checks: exact read laws and gaps at small `L`, exact marginal and
  `S_a` population counts, exact needed-`m'` comparison, labelled numeric
  divergences).
- **Failed approaches.** `KL`-only pairwise sufficiency (abstract ratio
  example; entropy term for the score). Enumeration/GLR at absolute `C0`
  (exponential rivals + `(O3)`). Nearest-window gap without `WinSep`
  (negative/exponential gaps). Fixed-span/fixed-lag/exact-match guards
  (equal marginals; exponentially rare hits). Carrying the r2len
  `m' >= 100Bcap^3/L` guard to the sharp scale (abstains everywhere).
  Length-only discrimination by `Bcap`/`Kguard` at `J = L` (vacuous).
  Treating `S_a` population rounding as a gap (it is the refutation).
- **Recommended next packet.** Independent audit of this note (especially
  the `B = h` application of Theorem 2.6, the Lemma 4.1 constants, and
  the `S_a` population formulas). Then either (i) construct an admissible
  `phi_g` meeting `(BL-GAP)` uniformly over non-`WinSep` length-`L`
  candidates, or prove `(BL-GAP)` false for every admissible `phi_g` by a
  uniform argument (not by instance); or (ii) resolve `(O3)` for
  branch-produced length-`L` candidates plus a uniform entropy-term bound
  for the score route methodologies; or (iii) attack `(GUARD_BL)` with a
  non-mean `O(nL)` statistic (e.g. all-lag autocorrelations inside the
  word budget), stating its exact separation analogue of `(BL-GAP)`.
- **Branch and commit.** `research/506-s49-blpair-20261211`; this note and
  `verify_506_full_read_pairwise_guard.py` are committed on it (signed
  commits in the branch history). Not merged.
