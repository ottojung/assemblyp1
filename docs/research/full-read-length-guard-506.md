# One shared soundness guard for every `B = L` branch against longer truths: the proposed guards refuted, the general `O(nL)` guard open (#506)

Status: **research note, refutation of the proposed guard forms, session 49,
2026-12-11, branch `research/506-s49-blsound-20261211`, base
`origin/optimal-noisy` at `66928c18` (pulled first); independently audited in
`full-read-length-guard-audit-506.md`: the spike lemma, the exact-match and
order-`L` refutations and the doubled family PASS; the Euler-branch item passes
with a repair (the cyclic-index front end is biased for `h > L`, so use the
placement average, which keeps the audited constant); `(GUARD)` is stated
faithfully but is sufficient, not necessary, at `B = L`.** No Lean, no merge, no
manuscript or slide change. This note does not solve milestone 2, does not
discharge `X10'` of the promise composition, and claims no general lower
bound. It **refutes** the guard mechanisms proposed in the packet (exact
window counts, empirical order-`L` window-law consistency, fixed-order
spectrum integrality, and fixed-span marginal tests) on explicit class
families, refutes full (P-sound) for the dispatch Euler branch as defined,
and states the exact remaining open statement for a general `O(nL)`
length-blind guard. Update: weak `(GUARD)` for `L < h < 2L` is proved by
[full-read-bl-guard-close-506.md](full-read-bl-guard-close-506.md) (audited,
with repairs); the strong `(GUARD)` was **OPEN** at that point (it is now supplied for `Psi_long` by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md), new and independently audited, for `h >= 2L`, together with Theorem SG-2L for `L < h < 2L`; exactly `eps = 1/20`, contiguous circular uniform-start read model, `B >= |S|` in soundness; `X10'`'s decoder half remains open): the proof in [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) (audited, with repairs) rests on Lemma CV, which is refuted for this read model by the kernel-checked `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` (see [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)); [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) restores, for the modified test `Psi_U'`, only the `L < |S| < 2L` part of the strong guard (Theorem SG-2L), so `h = 2L`, `h > 2L` and everything needing all `|S| > L` were open at that point. **Update 2026-12-13:** [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new note, independently audited: PASS with repairs R-1..R-3 and verifier items V-1..V-2) supplies the `h >= 2L` part for the modified test `Psi_long`, modulo its Section 2 imports at their audited scopes; with Theorem SG-2L for `L < h < 2L` this yields the strong `(GUARD)` for all `h > L`, at exactly `eps = 1/20`, for the contiguous circular uniform-start read model, with `B >= |S|` in soundness; downstream items that need more than the guard (`X10'`'s decoder/slice half) remain open; `X10'` still needs its decoder half.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2; exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`).

Sources read and used, at their audited statements:
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P with
Definition V, obligations `X7'`-`X10'`, `X5` items 1-4);
[full-read-dispatch-506.md](full-read-dispatch-506.md) with
[full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md) (R1
rigidity certificate, spectrum front end, Branch E status);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md)
((P-complete) on its home class, (P-sound) outside open);
[full-read-blocks-506.md](full-read-blocks-506.md) with
[full-read-blocks-audit-506.md](full-read-blocks-audit-506.md)
((P-complete) on the balanced four-block class, (P-sound) on the
`|S| = L` slice at `C0 = c_q = 2.4 x 10^12`, full (P-sound) open);
[r2-composite-check-506.md](r2-composite-check-506.md) with
[r2-composite-check-audit-506.md](r2-composite-check-audit-506.md)
(two-point Bhattacharyya bound with `C0 = 6` for a known pair, composite
test with `B` known at `C0 = 1` unrestricted, length-cap obstruction,
missing statements (LEN) and (COMP));
[noisy5-full-length-lower-506.md](noisy5-full-length-lower-506.md)
(`X5(3)` at `B = L`, used through the audited `X5`);
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) with
[nstar6-audit-506.md](nstar6-audit-506.md),
[nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md) with
[nstar7-audit-506.md](nstar7-audit-506.md),
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) with
[nstar8-audit-506.md](nstar8-audit-506.md) (cross-length separation:
Theorem 3 bounds (M) and (U), Proposition 4.1 `p_S != p_T`, uniform `(US)`
OPEN).

Companion finite verifier:
[`verify_506_full_read_length_guard.py`](verify_506_full_read_length_guard.py)
(standard library only; exact `Fraction`/integer arithmetic except lines
labelled NUMERIC). Recorded output is in Section 7.

Labels: **proved** (argument here), **imported** (proved in an audited
note), **verified finite** (exact bounded computation, evidence only),
**open**.

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`, `M = K^{-1}` (`59/56` diagonal, `-1/56` off),
`alpha = 59/56`, `u >= 3` an integer exponent (`delta = 2^-u` in
Definition P).

The packet asks for one `O(nL)` guard `Psi(Y_1..Y_n, g, u)`, `|g| = L`,
such that for every class truth `S` with `|S| > L`, at
`n >= C0 N*(B,L,2^-u)` (any `B >= |S|`), it rejects every length-`L`
candidate `g` with probability `>= 1 - 2^-u`, while for `|S| = L` it
accepts the correct candidate already at the `B = L` count
`n = C L(u + ln L)`. The suggested mechanisms were the number of distinct
well-supported `L`-windows and consistency of the empirical `L`-window
law with a length-`L` circular word.

- **Theorem 1 (exact-match and order-`L` law guards refuted; Sections 2-3).**
  No guard depending only on the exact-match count
  `N_hit(g) = #{i : Y_i in W_g}` can satisfy the packet requirements, and
  no threshold-consistency guard on the empirical order-`L` window law
  (inverse-channel frequencies on candidate windows, including
  well-supported-window counts at inverse-mass threshold `>= 1/(2L)`) can
  satisfy completeness at the `B = L` count. Witness pair:
  `S = A^L C` (`h = L+1`) against `T = A^{L-1}C` (`h = L`), both primitive
  with singleton `L`-spectrum fibre. The refutation uses an explicit
  polynomial upper bound `N*(L+1,L,1/8) <= 36 L^5` (Theorem 2, proved here
  from the audited separation bounds) to place the soundness scale inside
  the exponential spike window.
- **Theorem 2 (doubled family; Section 4).** For `8 <= b < (L-2)/2` and
  `a = 2L-2-b`, the word `S_{L,b} = A^a C A^b C` (length `2L`) and
  `T = A^{L-1}C` (length `L`) are both in `C_506(L)`, and their clean
  read laws agree on **every** marginal of span at most `b` (hence on all
  `k`-mer laws for `k <= b+1`, on letter counts, and on pair marginals at
  every lag `d < L` with `d != b+1`). Consequently every fixed-order
  spectrum-integrality guard `INT_k`, every fixed-span pattern guard
  `PAT_D`, and every fixed-lag pair guard (with the natural
  `1/(4L)`-calibrated thresholds) accepts the wrong candidate `T` under
  `S_{L,b}` with probability tending to `1` at `n >= C0 N*`, for every
  fixed `C0`, while passing completeness under `T`. For `k = 9` this is
  the audited spectrum front end.
- **Corollary (Euler branch; Section 4.4).** The dispatch Euler branch
  (R1 home class) as defined in
  [full-read-dispatch-506.md](full-read-dispatch-506.md) Section 6 is
  **not** fully (P-sound) under Definition P for any `C0`: under
  `S_{L,8}` it outputs the wrong verified word `T` with probability
  tending to `1` at `n >= C0 N*(2L,L,1/8)`. Its slice soundness on
  `{|S| = L}` is unaffected.
- **No branch is upgraded (Section 5).** Composing any `B = L` branch
  with the refuted guard classes does not give full (P-sound) to any
  branch. The blocks branch keeps its proved slice (P-sound) at
  `C0 = 2.4 x 10^12` with the `|S| > L` part open (no counterexample for
  that branch is constructed here; its pair-vector self-check may
  abstain on long truths, unproved). The near-periodic branch lacks even
  slice soundness outside its home class, and the alignment branch is
  not a Definition-P branch at all.
- **General guard: OPEN (Section 6).** The exact missing statement
  `(GUARD)` is stated there. Information-theoretically a guard exists
  with `B` known and unrestricted work at `C0 = 1`
  ([r2-composite-check-506.md](r2-composite-check-506.md) Theorem 4.1,
  audited), and pairwise at `C0 = 6` (Theorem 2.6 there). The `O(nL)`,
  length-blind, composite form is open; it is the `(COMP)`-type
  obligation specialized to the length-`L` candidate set. Proving it
  would need either an `O(nL)` likelihood evaluation (`(O3)`, open) plus
  a composite-uniformity argument over `4^L` candidates, or a new
  statistic with uniform separation; refuting it in general would need
  a runtime lower bound (convolution-type), which is labelled conjecture
  in the sources and is not proved here. Cross-length `(US)` is open
  ([nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md)) and
  would not by itself suffice (Section 6.2).

## 1. Setting and the guard requirement

### 1.1 Read law and Definition P

`S in C_506(L)` is primitive circular of length `h >= L` with singleton
own-length `L`-spectrum fibre. A read is a uniform-start length-`L`
window of `S` with each coordinate passed through `K` independently.
`p_S` is the length-`L` window law (uniform over the `h` starts, with
multiplicities), `q_S = K^{tensor L} p_S`. Marginals: for offsets
`O subseteq [0,L-1]`, the read marginal on `O` is the channel applied to
the clean pattern law (count of starts matching the pattern, divided by
`h`), by stationarity, for every `h`.

Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Section 3.2
(audited): a branch `q = (H_q, N_q, out_q)` in worst-case `O(nL)` work,
returning `ABSTAIN` or a `VERIFY_u`-verified `(g,C)`, is promise-certified
with `C0, c_q` if **(P-complete)** holds on `H_q` at
`n >= N_q(B,L,u) <= c_q N*(B,L,2^-u)` and **(P-sound)** holds for every
`S in C_506` with `|S| <= B` at `n >= C0 N*(B,L,2^-u)`. Every `B = L`
branch in the audited notes proves (P-complete) on its home class and at
best (P-sound) on the slice `{|S| = L}`; the `|S| > L` part of (P-sound)
is open in all of them (blocks audit Section 5.4; near-periodic-final
Section 4.3; composition3 Section 6.4).

`N*(B,L,delta)` is the minimax requirement with comparator knowing `B`
but not `h` (composition3 Section 1.2). The audited yardstick `X5` gives:
monotonicity in `B`; `N* >= c_B B^4 t/L` for `B > L` with
`c_B = 1/52500` the sample constant used in composition3 Section 8;
`10^-8 L(t+ln L) <= N*(L,L,delta) <= 15000 L(t+ln L)`. Here
`t = log2(1/delta)`, so at `delta = 2^-u` read `t = u`.

### 1.2 The guard requirement and the guard classes refuted

A **shared length guard** for the packet is a randomized test
`Psi(Y_1..Y_n, g, u)` with worst-case `O(nL)` word-RAM work (for `n >= 1`;
the reads have total length `nL`) such that for absolute `C_G, C0`:

- **(G-complete)** if `|S| = L`, `g` is a rotation of `S`, and
  `n >= C_G L(u + ln L)`, then `Pr[Psi accepts] >= 1 - 2^-u`;
- **(G-sound)** if `|S| > L`, `B >= |S|`, `n >= C0 N*(B,L,2^-u)`, and
  `|g| = L` is not a rotation of `S` (automatic, lengths differ), then
  `Pr[Psi accepts g] <= 2^-u`.

The strong form needed for composition without a union bound over
candidates is `Pr_S[exists length-L g accepted] <= 2^-u`; the refutations
below already fail the fixed-candidate form (G-sound) at the single
candidate `g = T`, which is stronger.

Guard classes (decision rules) considered, exactly as suggested in the
packet or calibrated in the audited notes:

- **(G-exact)** any decision depending only on
  `N_hit(g) = #{i : Y_i in W_g}`, `W_g` the set of distinct length-`L`
  windows of `g`.
- **(G-law)** threshold consistency of the empirical order-`L` window
  law: with `p̂_w = (1/n) sum_i prod_j M(w_j, Y_{i,j})` (unbiased for
  `p_S(w)`), accept `g` iff `max_{w in W_g} |p̂_w - 1/L| <= tau` for a
  threshold `tau = tau(L) <= 1/(2L)` (the candidate law of a length-`L`
  truth is uniform: `p_g(w) = 1/L` on `W_g`). The well-supported count
  `#{w in W_g : p̂_w >= 1/(2L)}` is the case `tau = 1/(2L)` up to the
  majority convention; both forms are handled by Lemma 3.1. Thresholds
  `tau` within `exp(-Theta(L))` of `1/L` are not a consistency test (they
  accept on the spike scale itself) and are not covered; see Section 6.
- **(G-int,k)** fixed `k >= 1`: estimate `k`-mer frequencies `f̂_w` by the
  sliding-window inverse-channel estimator (windows inside reads);
  accept iff `max_w dist(L f̂_w, Z) <= 1/4`. For `k = 9` this is the
  audited front-end rounding of
  [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
  Theorem A1 (exact at `n >= 14000 L(u+lnL)` when `h = L`).
- **(G-pat,D)** fixed `D >= 0`: for every pattern of span at most `D`
  (relative offsets in `[0,D]`, `5^{D+1}` patterns), compute the
  placement-averaged inverse frequency over placements inside reads;
  accept `g` iff every estimate is within `1/(4L)` of the candidate's
  clean pattern frequency. Fixed-lag pair guards are the subfamily of
  two-point patterns.

Lemma 1.1 (fixed-order concentration, any `h`; proved here by the
standard colouring argument). *Fix `k >= 1` (resp. `D >= 0`). There is an
absolute `c_k > 0` (resp. `c_D > 0`) such that for every truth
`S in C_506` of any length `h`, every `L >= 2k`, and
`eps = 1/(4L)`,*

```
Pr[ max_w |f̂_w - f_w| > eps ] <= 2 * 4^k * exp(-c_k n / L),
```

*and analogously for placement-averaged pattern frequencies with
`5^{D+1}` patterns and exponent `c_D n / L`. In particular, at
`n = C L(u + ln L)` with `C` large depending only on `k` (resp. `D`), the
error is at most `2^-u`; and at `n >= const * L^3` (any fixed `u >= 3`)
the estimates lie within `eps` of the population values with probability
tending to `1` as `L -> infinity`.*

*Proof sketch.* Condition on the latent start of a read. Windows at
spacing at least `k` use disjoint coordinates, hence are independent
bounded variables (`|prod M| <= alpha^k`, variance at most
`alpha^{2k}`); colour placements by offset modulo `k` (resp. `D+1`)
within each read, apply Bernstein per colour (reads independent), and
union-bound over the `4^k` (resp. `5^{D+1}`) statistics. This is the
technique of [near-periodic-final-506.md](near-periodic-final-506.md)
Section 2.2 and of the audited front end; the population mean of the
sliding statistic is the clean `k`-window frequency `f_w = c_w(S)/h` for
every `h` by stationarity. For `k = 9`, `h = L`, the imported audited
constant is `14000` (verifier block [H]). `[]`

## 2. A polynomial upper bound on `N*` at `B <= 2L` (needed for Section 3)

The exact-match refutation needs an upper bound on the soundness scale
`n = C0 N*(L+1)` for the just-above-`L` family. The audited lower bound
`X5(2)` goes the wrong way; the following bound is proved here from the
audited separation machinery. (The general upper bound `X5(5)`,
`N* <= C B^4 t/L`, remains open; the bound here loses a factor `B`.)

**Lemma 2.1 (pairwise Bhattacharyya separation; proved here from
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) Theorem 3,
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md)
Lemmas 1-2, and [r2-composite-check-506.md](r2-composite-check-506.md)
Lemma 2.1).** *Let `S, T in C_506` be non-rotations with lengths
`h, h' <= 2L`, `g0 = gcd(h,h')`, `unit = g0/(h h')`, and `m` the first
non-vanishing marginal order of `D = p_S - p_T`. Then*

```
D(q_S, q_T) >= (1/8)(4 lambda^2)^m unit^2 >= (98/225) unit^2.
```

*Proof.* `D != 0`: same length by the singleton fibre, cross-length by
nstar8 Proposition 4.1 (audited). Let `J`, `|J| = m`, attain `m`. By the
collapse lemma (nstar6 Lemma 2 / nstar8 Lemma 5.2),
`K^{tensor m} D_J = lambda^m D_J`. By the support lemma (nstar6 Lemma 1,
audited with its one-slice repair) `|supp D_J| >= 2^m`, and every nonzero
entry of `D_J` is an integer multiple of `unit` (nstar8 Section 2;
same-length entries are multiples of `1/h = unit`). Hence
`||D_J||_1 >= 2^m unit` and the `J`-marginals of the read laws differ in
total variation by `TV_J >= (1/2) lambda^m ||D_J||_1
>= (1/2)(2 lambda)^m unit`. Bretagnolle-Huber (r2 Lemma 2.1, proved
there) gives affinity `rho_J <= sqrt(1 - TV_J^2)`, so
`D_J = -ln rho_J >= TV_J^2/2 >= (1/8)(4 lambda^2)^m unit^2`. Affinity
does not decrease under marginalization (Cauchy-Schwarz on fibres), so
`D(q_S,q_T) >= D_J`. Since `4 lambda^2 = 784/225 > 1` and `m >= 1`, the
second inequality follows. `[]`

**Theorem 2 (polynomial `N*` at `B <= 2L`, `u = 3`; proved here).**
*`N*(L+1, L, 1/8) <= 36 L^5` and `N*(2L, L, 1/8) <= 160 L^5` for all
`L >= 2`.*

*Proof.* Maximum likelihood over the finite class
`{S in C_506 : |S| <= B}` (at most `sum_{h<=B} 4^h` words) errs under `S`
only if some rival `T` has likelihood at least `q_S`'s; by the pairwise
Bayes lemma (r2 Lemma 2.2) each rival wins with probability at most
`rho(S,T)^n = exp(-n D(q_S,q_T))`. Union bound.

`B = L+1`: `unit >= 1/(L(L+1))`, so by Lemma 2.1
`D >= (98/225)/(L^2 (L+1)^2) >= 1/(10 L^4)` (since
`98*10 L^2 >= 225 (L+1)^2` for `(L+1)^2 <= 4L^2`; verifier block [C],
exact). Number of rivals `M <= 2 * 4^{L+1}`. At `n = 36 L^5`,
`nD >= 3.6 L >= (2L+6) ln 2 >= ln(8M)` (using `ln 2 < 0.693148`, exact
bracket in verifier block [B]; the affine inequality holds at `L = 2`
with margin `2.2137*2 - 4.159 > 0` and has positive slope difference).
Hence error `<= M e^{-nD} <= 1/8`.

`B = 2L`: `unit >= 1/(4L^2)`, so `D >= (98/225)/(16 L^4)
= 49/(1800 L^4) >= 1/(37 L^4)`. Rivals `M <= (4/3) 4^{2L} <= 2*4^{2L}`.
At `n = 160 L^5`, `nD >= (160/37) L >= (4L+4) ln 2 >= ln(8M)` (endpoint
`L = 2`: `320/37 = 8.649 >= 12 ln 2`; slope `160/37 > 4 ln 2`;
verifier block [C]). `[]`

Remark. The same argument gives `N*(B,L,2^-u) = O(B^4 (B+u))` for general
`B` (min pairwise `D >= c/B^4`, at most `4^{B+1}` rivals). This is weaker
than the open `X5(5)` by the factor `(B+u)/u` and is not claimed as
`X5(5)`.

## 3. Exact-match and order-`L` guards refuted

Let `S_1 = A^L C` (`h = L+1`) and `T_1 = A^{L-1}C` (`h = L`). Both are
primitive (one `C`). Both have singleton `L`-spectrum fibre: in the
order-`(L-1)` de Bruijn graph every vertex except `A^{L-1}` has
outdegree simple `1` (all `(L-1)`-mers containing the single `C` occur
once with a forced next letter), and `A^{L-1}` has loop edge `A^L` and
exit edge `A^{L-1}C` (for `T_1` the loop multiplicity is `0`); deleting
loops leaves a simple directed cycle, and loops are consecutive at the
unique visit to `A^{L-1}`. (Finite exhaustive check, verifier block [D].)

**Lemma 3.1 (spike lemma; proved here).** *For any truth `S` of any
length, any window `w in Sigma^L`, and `n` reads,*

```
Pr[ exists i : Hamming(Y_i, w) < L/40 ] <= n exp(-L/800).
```

*On the complementary event, every inverse statistic satisfies
`|prod_j M(w_j, Y_{i,j})| <= exp(-0.049 L)` for all `i`, and hence
`|p̂_w| <= exp(-0.049 L)`.*

*Proof.* Conditional on the latent start and window, coordinate `j` of
read `i` mismatches `w_j` with probability at least `1/20` (equality if
the latent letter equals `w_j`, else `59/60`), independently over `j`.
So the mismatch count `J_i` stochastically dominates
`Bin(L, 1/20)`, and Hoeffding gives
`Pr[J_i < L/40] <= exp(-2L (1/20 - 1/40)^2) = exp(-L/800)`; union over
`i`. If `J_i >= L/40`, then with `alpha = 59/56`,
`|prod M| = alpha^{L-J_i} (1/56)^{J_i} = alpha^L 59^{-J_i}
<= exp(-L[(ln 59)/40 - ln alpha])`, and
`(ln 59)/40 - ln alpha >= 0.049` by the exact brackets of verifier
block [B] (`ln 59 = 6 ln 2 + ln(59/64)`, `ln alpha = ln(59/56)`). `[]`

**Theorem 3 (G-exact and G-law refuted; proved here).**

*(a) (G-exact.)* No decision rule depending only on `N_hit(g)` satisfies
(G-complete) and (G-sound) simultaneously (for any fixed `C_G, C0`).*

*(b) (G-law.)* For every threshold `tau(L) <= 1/(2L)`, the threshold guard
fails (G-complete) at `n = C_G L(u+ln L)` for all sufficiently large `L`
(any fixed `C_G, u`).*

*Proof.* (a) Fix `C_G, C0`, take `u = 3`, `g = T_1`. Per read,
`p := Pr[Y in W_{T_1}] <= L (19/20)^L` under **every** truth law, since
each window `w` has `q(w) <= (19/20)^L` (every channel factor at most
`19/20`). Hence for any acceptance set defined by `N_hit`, at a common
`n` the acceptance probabilities under `T_1` and `S_1` differ by at most
the total variation between `Bin(n,p_T)` and `Bin(n,p_S)`, at most
`nL(19/20)^L` (per-coordinate maximal coupling). Apply at
`n = ceil(C0 N*(L+1,L,1/8))`: by Theorem 2, `n <= 36 C0 L^5 + 1`, so the
variation is at most `(36 C0 L^5+1) L (19/20)^L -> 0` as `L -> infinity`
(`(19/20)^L` beats any fixed polynomial; verifier block [I], numeric
grid plus exact ratio `((L+1)/L)^6 (19/20) < 1` eventually). By
(G-complete) at `n` (note `n >= C_G L(3+ln L)` eventually, since
`N* >= c_B (L+1)^4 * 3/L` by `X5(2)`), acceptance under `T_1` is
`>= 7/8`; hence acceptance of the wrong candidate under `S_1` is
eventually `> 3/8 > 1/8`, violating (G-sound).

(b) Take `w_0 in W_{T_1}`, e.g. `w_0 = A^{L-1}C`. Since
`tau <= 1/(2L)`, acceptance requires `p̂_{w_0} >= 1/L - tau >= 1/(2L)`.
By Lemma 3.1, with probability at least `1 - n exp(-L/800)` (union over
reads; `n = C_G L(u+lnL)` is polynomial in `L` for fixed `C_G, u`),
`|p̂_{w_0}| <= exp(-0.049 L) < 1/(4L)` for large `L` (verifier block [J]:
numeric grid plus exact coefficient bound and monotonicity for
`L >= 21`). Hence acceptance probability tends to `0` under `T_1` itself:
(G-complete) fails. The well-supported count
`#{w : p̂_w >= 1/(2L)}` is `0` with probability tending to `1` under both
truths at these scales (union over the `L` candidate windows in
Lemma 3.1), so a majority-support acceptance rule fails completeness
directly. `[]`

Remark (scope). An arbitrary function of the **full** order-`L` empirical
law is an arbitrary function of the reads (`K^{tensor L}` is invertible),
so Theorem 3(b) is stated for the threshold-consistency forms suggested
in the packet, not for arbitrary read functions. That distinction is
exactly the open general guard of Section 6. Likewise
[r2-composite-check-506.md](r2-composite-check-506.md) Section 4.4(b)
refutes exact-window counts at the R2 decoder scale; Theorem 3(a) is the
same mechanism at the `B = L+1` soundness scale, with the polynomial
upper bound of Theorem 2 supplying the missing comparison (the r2 audit
flagged that comparison as conditional on an `X5(5)`-type bound; here it
is proved for `B <= 2L`).

## 4. The doubled family: fixed-local guards refuted, Euler branch refuted

### 4.1 Construction and class membership

Fix integers `L, b` with `8 <= b < (L-2)/2` and put `a = 2L-2-b`
(so `a > L-1 > b >= 8`, `a != b`). Let

```
S = A^a C A^b C   (cyclic, length 2L),        T = A^{L-1} C  (length L).
```

**Lemma 4.1 (proved here).** *`S` and `T` are in `C_506(L)` (primitive,
singleton own-length `L`-spectrum fibre).*

*Proof.* `T` is handled in Section 3. Rotate `S` to start at the first
`C`: `C A^b C A^a` on `Z_{2L}`, `C`-set `{0, b+1}`. A period shift maps
the `C`-set to itself; the only nontrivial possibility is shift by
`b+1`, which would require `2b+2 = 0 mod 2L`, i.e. `b+1 = L`,
contradicting `b < (L-2)/2 < L-1`. Hence primitive.

Singleton fibre: consider the order-`(L-1)` de Bruijn graph of `S`.
Vertices are the occurring `(L-1)`-mers:
`v0 = A^{L-1}` (starts `0..a-L+1` in the `A^a` block);
`A^j C A^{L-2-j}` for `j <= b` (occurs once, at the second `C`) and for
`j >= L-2-b` (occurs once, at the first `C`);
`A^j C A^b C A^{L-3-b-j}` for `0 <= j <= L-3-b` (occurs once, on the
short `C`-to-`C` arc). (`(L-1)`-mers with `j` strictly between `b` and
`L-2-b` do not occur as one-`C` windows: at the first `C` the window
already contains the second `C`, and before the second `C` the starting
position lies in the first block. This uses `b < (L-2)/2`.) Outgoing
edges: `v0` has the loop `A^L` with multiplicity `a-L+1` and the single
exit `A^{L-1}C` (the last `A^{L-1}` window in the block is followed by
`C`); every other vertex occurs once, hence has exactly one outgoing
edge (next letter `A`, except the vertex `A^{L-2-b} C A^b`, whose unique
occurrence is followed by the second `C`). Delete the loops at `v0`:
the remaining graph `G'` has outdegree `1` at every vertex, the same
number of edges and vertices (`L+b+1`), and `S`'s own traversal deleting
loops is a closed trail using every edge of `G'` exactly once, visiting
`v0` only at the ends. A functional digraph with a covering closed trail
is a simple directed cycle, so every Euler circuit of `G'` spells the
same cyclic word. In the full graph, loops at `v0` are inserted at the
unique `G'`-visit to `v0`, hence are consecutive cyclically. Every word
with the same `L`-spectrum therefore spells the same rotation class as
`S`. `[]`

Finite exhaustive checks: verifier blocks [D]-[E] enumerate Euler
circuits for `T`, `A^L C`, and `S_{L,b}` at `(L,b) = (19,8), (21,8),
(23,9), (25,8), (27,10), (29,8)` (all singleton, primitive).

### 4.2 Local marginal equality

**Lemma 4.2 (proved here).** *For every pattern `P` (partial letter
assignment on offsets `O subseteq [0,D]` with `D <= b`), the normalized
clean pattern frequencies in `S` and `T` are equal. Hence their noisy
read marginals on every coordinate set of span at most `b` are equal.
In particular: `k`-mer laws agree for all `k <= b+1`; pair marginals at
every lag `d < L`, `d != b+1`, agree (and differ at `d = b+1`).*

*Proof.* Both words use only letters `A, C`. Let `c` be the number of
`C`'s (`2` for `S`, `1` for `T`); in both cases `c/h = 1/L`.

- Some specified letter is `G` or `T`: count `0` in both.
- At least two specified `C`'s at offsets `i1 < i2`: in `S` this needs
  two `C`'s at clockwise distance `i2-i1 <= D <= b`, but the `C`
  spacings are `b+1` and `a+1`, both `> b`; in `T` there is one `C`.
  Count `0` in both.
- Exactly one specified `C` at offset `i1`, all other specified letters
  `A`: starts are forced to `x = (C position) - i1` for each `C`. The
  specified neighbours are `A` in both words: around each `C` of `S` the
  `A`-runs on both sides have length at least `min(a,b) = b >= D`, and
  in `T` the runs have length `L-1 >= D`. Count `c`, normalized frequency
  `c/h = 1/L` in both.
- No specified `C` (all specified letters `A`, `r = |O|` of them):
  a start is bad iff some specified offset lands on a `C`. For each
  offset exactly `c` starts are bad, and the bad start sets for distinct
  offsets are disjoint (two specified offsets landing on `C`'s would
  force a `C` spacing at most `D <= b`, impossible as above). Good count
  `h - c r`, normalized `1 - r/L` in both words.

Pair lags: for `1 <= d < L`, all normalized pair frequencies are
determined by `c/h = 1/L` and the both-`C` frequency
`Q_d(C,C)/h` (inclusion-exclusion over the two-letter alphabet). The
latter is `0` in `T`, and in `S` is `1/(2L)` if `d = b+1` (the short
spacing; `a+1 > L` is out of range) and `0` otherwise. `[]`

Verifier block [F] checks the `k`-mer and pair equalities by exact
counting at several `(L,b)` (including `L = 100`), and block [G] checks
all `5989` patterns of size at most `3` and span at most `8` at
`L = 25, b = 8` by exact counting.

### 4.3 Fixed-local guards accept the wrong candidate

**Theorem 4 (proved here).** *Let `k >= 1` or `D >= 0` be fixed. Choose
`b >= max(8, k-1, D)` and `L > 2b+2`. Then the guard classes (G-int,k)
and (G-pat,D) can be calibrated to satisfy (G-complete) (Lemma 1.1; for
`k = 9` the audited front end), but at `n >= C0 N*(2L,L,2^-u)` with
`u = 3` and any fixed `C0`, the candidate `g = T` is accepted under
`S = S_{L,b}` with probability tending to `1` as `L -> infinity`,
violating (G-sound).*

*Proof.* By Lemma 4.2 the population frequencies tested by the guard are
identical under `S` and `T`; under `T` they are multiples of `1/L`
(counts in `T`), hence also under `S` (integrality), resp. equal to the
candidate values (patterns). By Lemma 1.1 the estimates are within
`1/(4L)` of the population values with probability at least
`1 - 2 * 4^k exp(-c_k n/L)` (resp. patterns), and
`n >= C0 N* >= C0 c_B (2L)^4 * 3/L` by `X5(2)`, so the exponent is at
least `const * C0 L^2 -> infinity`. The guard therefore accepts with
probability tending to `1`, although `T` is not a rotation of `S`. `[]`

Remark. The same argument refutes guards based on the number of distinct
well-supported `k`-windows for any fixed `k <= b+1`: the supports and
population frequencies coincide.

### 4.4 The Euler branch is not fully (P-sound)

**Theorem 5 (proved here).** *Branch E of the dispatch (estimated
`9`-mer spectrum; output the unique realization when it exists and is
rigid), as a candidate Definition-P branch, is not (P-sound) for any
constant `C0`.*

*Proof.* Take `b = 8`, `L` large, `S = S_{L,8}`, `B = 2L`, `u = 3`,
`n >= C0 N*(2L,L,1/8)`. The front-end estimator of Lemma 1.1 (`k = 9`,
general `h`; the audited Theorem A1 is the `h = L` case) satisfies
`max_w |f̂_w - f_w(S)| <= 1/(4L)` with probability tending to `1`, since
the exponent is at least `const * C0 L^2`. Rounding `L f̂_w` to the
nearest integer therefore returns the integers `L f_w(S) = L f_w(T)`
(Lemma 4.2: `9`-mer laws of `S` and `T` agree, and `L f_w(T)` is the
`9`-mer count vector of `T`). The truth `T = A^{L-1}C` satisfies R1
(dispatch Section 3.3, audited), hence is `9`-mer rigid (dispatch
Theorem A), so Branch E outputs the verified rotation class `[T]`. But
`T` is not a rotation of `S` (lengths `L` vs `2L`). The wrong-output
probability tends to `1`, exceeding `2^-3` for large `L`, for every fixed
`C0`. `[]`

Status note. The dispatch audit (verdict 20) passes Branch E as
promise-certified with the argument that a wrong output needs a wrong
spectrum estimate. That argument is correct on the slice `{|S| = L}`,
where the front end recovers the truth's own counts. Cross-length, the
front end rounds frequencies to counts **of total `L`**; under
`S_{L,8}` that rounding is exact for `T`'s spectrum, which is the
failure. The composition3 status "(P-sound) OPEN for `X10'`
(Section 6.4)" is the correct prior status in the composition; Theorem 5
refutes it for Branch E as defined. No such counterexample is claimed
for the blocks or near-periodic branches (Section 5).

## 5. Branch-by-branch consequences (Task 2)

Slice inputs are the audited statements; "upgraded" means full
Definition-P (P-sound) for all `S` with `|S| <= B` at the stated `C0`.

| `B = L` branch | (P-complete) home class | (P-sound) on slice `{|S|=L}` | After the proposed guards |
|---|---|---|---|
| Dispatch Euler (R1) | `R1` (dispatch Thm B, audited) | proved (dispatch audit Sec. 5, slice reading) | **Refuted**: Thm 5, every `C0`. INT_9 guard also accepts (Thm 4) |
| Blocks ACAG | balanced four-block, `L >= 1600` (blocks Thm 2) | proved, error `<= 2^{-(u+1)}` at `C0 = c_q = 2.4 x 10^12` (blocks Thm 3, audit repair Sec. 5.3) | **Open, not upgraded**: the standalone guards fail (Thms 3-4), but the branch's own pair-vector check under long truths is unanalyzed; no counterexample for this branch is constructed here |
| Near-periodic | total-defect-1 class, restricted range (near-periodic-final Thm C; audit: (P-complete) fails as a DP statement for `s > 16L-3`) | **open** outside home class (Sec. 4.3 there; no counterexample exhibited) | **Open, not upgraded**: a long-truth guard alone cannot repair the missing slice soundness |
| Dispatch alignment (`(H)`) | `(H)`, `L >= 100` (promise-correct only) | **open**; not a Definition-P branch (no certificate; dispatch audit verdict 19) | Not upgraded |
| `k`-mer decoder subclasses | rigid etc. (`h`-correct only) | no verified branch | Not applicable |

Conditional statement (not claimed): **if** a general guard `(GUARD)` of
Section 6 existed with constant `C0^g`, then composing it with a
slice-sound branch (blocks ACAG; Euler branch composed, despite
Theorem 5 for the bare branch) would give full (P-sound) at
`C0 = 5 * max(C0^{slice}, C0^g)` (the factor `5` is the `u -> u+1`
exponent shift via `X2'(c)` stability, as repaired in the r2 audit
Section 6). Near-periodic and alignment would additionally need their
missing slice soundness first. No such `C0` is established here for any
branch.

## 6. What remains open: the general `O(nL)` guard

### 6.1 Exact statement

**(GUARD) — OPEN.** *There exist absolute constants `C_G, C0` and a
randomized worst-case `O(nL)` word-RAM test `Psi(Y_1..Y_n, g, u)`
(`|g| = L`) such that for all `L >= 2`, `B >= L`, integers `u >= 3`, and
`S in C_506` with `|S| <= B`:*

- *(completeness) if `|S| = L`, `g` a rotation of `S`, and
  `n >= C_G L(u + ln L)`, then `Pr[Psi accepts] >= 1 - 2^-u`;*
- *(soundness, strong form) if `|S| > L` and `n >= C0 N*(B,L,2^-u)`, then
  `Pr[exists length-L g : Psi accepts g] <= 2^-u`.*

Known boundary facts (imported, audited):

- With `B` known and unrestricted work, `(GUARD)` holds at `C0 = 1`:
  [r2-composite-check-506.md](r2-composite-check-506.md) Theorem 4.1
  (test = run an optimal `B`-known estimator, accept its output class).
- For a **known pair** `(S,T)`, the Bayes test works at `C0 = 6`:
  Theorem 2.6/Corollary 2.7 there, from `N* D(q_S,q_T) >= ((u-2) ln2)/2`
  for every pair `<= B`. No `(US)` is needed pairwise.
- With a list of `M = O(1)` rivals containing the truth and all lengths
  `<= B`, pairwise tests work in `O(nL)` **conditional on `(O3)`**
  (exact `O(L)`-per-read evaluation of `q_g(y)`), Theorem 4.2 there.
  `(O3)` is open; the exact GLR over all rivals of length `<= Bcap(n)`
  costs `O(4^{Bcap} nL)` with `(O3)` (upper bound, no lower bound).

The gap is precisely: `O(nL)` computation + length-blindness + uniformity
over all `4^L` length-`L` candidates simultaneously. `(GUARD)` is
sufficient, not necessary, for upgrading a slice-sound branch (a branch
may abstain on long truths for branch-specific reasons, as is open for
the blocks branch).

### 6.2 Why the audited separation notes do not settle `(GUARD)`

Cross-length `(US)` (`KL >= c L/B^4` uniformly) is **open**
([nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) Section 6;
no counterexample found). The strongest unconditional bounds there
(Theorem 3 (M)/(U)) give, for a long/short pair at `h ~ L`,
`KL >= const/(h^2 L^2)`, a factor `~L` below the `(US)` scale
`L/h^4 ~ 1/L^3`; Theorem 2.6 of r2-composite-check gives separation only
relatively to the true `N*`, pairwise. Even a proof of `(US)` would not
yield `(GUARD)` in `O(nL)`: a union bound over all length-`L` candidates
costs `2L` in the exponent (composition3 audit Section 4.2), and exact
likelihood evaluation for a length-`L` candidate is a cyclic
correlation of the read against the candidate at all shifts — the
`O(nL log L)` convolution route is known, `O(nL)` is the labelled
word-RAM convolution conjecture in the sources. No superlinear lower
bound for composite testing at the `N*` scale is proved here or in the
audited notes; a structure-exploiting `O(nL)` guard is not ruled out.

### 6.3 Remaining sub-opens (exact)

1. `(GUARD)` above (general `O(nL)` length-blind guard), or a
   branch-specific abstention proof for the blocks branch on long
   truths (window-law expectations of its cyclic spectrum/pair
   statistics for `|S| > L`).
2. `(O3)` restricted to length-`L` candidates produced by `B = L`
   branches, including finite-word precision.
3. Uniform cross-length `(US)` (nstar8 open; missed class characterized
   there by inequalities on `m`, `g`, and unique-`K`-mer counts).
4. Near-periodic slice soundness outside its home class, and a verifier
   for the alignment branch (both open in their audits).
5. `X5(5)` (uniform `N* <= C B^4 t/L` for `B > L`): open in general;
   Section 2 proves only `N*(B) = O(B^4(B+u))` (via Lemma 2.1) and the
   `B <= 2L`, `u = 3` cases of Theorem 2.

## 7. Finite verifier

`python3 docs/research/verify_506_full_read_length_guard.py` (standard
library only) checks:

- [A] channel constants, `V`, `sum_a M(a,Y)^2 = 871/784`, spike
  Hoeffding constant `1/800`, `alpha^9 < 1.7`, `alpha^18 < 3` (exact);
- [B] rigorous `ln 2` bracket inside `(0.693147, 0.693148)` and spike
  coefficient `(ln 59)/40 - ln(59/56) >= 0.049` via exact `atanh`
  brackets (exact);
- [C] `Dmin` constants `98/225`, `49/1800 >= 1/37`, and the exponent
  inequalities for `N*(L+1) <= 36L^5`, `N*(2L) <= 160L^5` at `u = 3`
  (exact arithmetic with the [B] bracket);
- [D] singleton `L`-spectrum fibre for `A^{L-1}C` and `A^L C`,
  `L = 5..16`, by exhaustive Euler enumeration (exact finite);
- [E] primitivity and singleton fibre for the doubled family at
  `(L,b) = (19,8), (21,8), (23,9), (25,8), (27,10), (29,8)` (exact finite);
- [F] `k`-mer law equality for `k <= b+1` and pair-lag equality off the
  spacing, at `(L,b) = (25,8), (30,9), (40,12), (100,8)` (exact counts);
- [G] all span-`<=8` patterns of size at most `3` (5989 patterns) have
  equal normalized laws at `L = 25, b = 8` (exact counts);
- [H] audited front-end constant `8C_B = 13296.36... <= 14000` (exact);
- [I] exact-match decay ratio `((L+1)/L)^6 (19/20) < 1` (exact) and
  numeric log-TV grid (labelled NUMERIC);
- [J] spike threshold and union-bound grids (labelled NUMERIC, with the
  exact coefficient bound from [B]).

Recorded output 2026-12-11:

```
[ok] channel constants alpha=59/56, lambda^2=196/225 (exact)
[ok] V=E[M^2|match]=3307/3136 (exact)
[ok] sum_a M(a,Y)^2 = 871/784 (exact)
[ok] Hoeffding spike exponent 2*(1/40)^2=1/800 (exact)
[ok] alpha^9<1.7, alpha^18<3 (exact)
[ok] ln2 in [0.693147181,0.693147181] inside (0.693147,0.693148) (exact bracket)
[ok] spike coeff ln59/40-ln(59/56) >= 0.04975 >= 0.049 (exact brackets)
[ok] Dmin coefficient (1/8)(4 lambda^2)=98/225 (exact)
[ok] B=L+1 Dmin>=1/(10L^4) at L=2
[ok] B=L+1 Dmin>=1/(10L^4) at L=3
[ok] B=L+1 Dmin>=1/(10L^4) at L=299
[ok] B=L+1: dcoef/(L^2(L+1)^2) >= 1/(10L^4) for all L=2..499 (exact)
[ok] B=2L: Dmin >= 49/(1800 L^4) >= 1/(37L^4) (exact)
[ok] B=L+1: (36/10)L >= (2L+6)ln2 for spot L (exact bracket)
[ok] B=2L: (160/37)L >= (4L+4)ln2 for spot L (exact bracket)
[ok] exponent slopes dominate (exact bracket)
[ok] T=A^(L-1)C singleton L-fibre, L=5..16 (exact finite)
[ok] S=A^L C primitive singleton L-fibre, L=5..16 (exact finite)
[ok] doubled S=A^28CA^8C primitive singleton, L=19 b=8 (exact finite)
[ok] doubled S=A^32CA^8C primitive singleton, L=21 b=8 (exact finite)
[ok] doubled S=A^35CA^9C primitive singleton, L=23 b=9 (exact finite)
[ok] doubled S=A^40CA^8C primitive singleton, L=25 b=8 (exact finite)
[ok] doubled S=A^42CA^10C primitive singleton, L=27 b=10 (exact finite)
[ok] doubled S=A^48CA^8C primitive singleton, L=29 b=8 (exact finite)
[ok] k-mer laws equal for k=1..9, L=25 b=8 (exact counts)
[ok] pair lags equal off spacing b+1=9, differ at b+1, L=25 (exact counts)
[ok] k-mer laws equal for k=1..10, L=30 b=9 (exact counts)
[ok] pair lags equal off spacing b+1=10, differ at b+1, L=30 (exact counts)
[ok] k-mer laws equal for k=1..13, L=40 b=12 (exact counts)
[ok] pair lags equal off spacing b+1=13, differ at b+1, L=40 (exact counts)
[ok] k-mer laws equal for k=1..9, L=100 b=8 (exact counts)
[ok] pair lags equal off spacing b+1=9, differ at b+1, L=100 (exact counts)
[ok] all span<=8 patterns of size<=3 have equal normalized laws (5989 patterns, exact counts)
[ok] front-end 8C_B=13296.36 <= 14000 (exact)
[ok] ((L+1)/L)^6*(19/20)<1 for L=120..399 (exact)
[ok] NUMERIC exact-match logTV<log(1/2) at L=20000,100000,500000 for C0=1 (float, evidence only)
[ok] NUMERIC exact-match logTV<log(1/2) at L=20000,100000,500000 for C0=1000000 (float, evidence only)
[ok] NUMERIC exact-match logTV<log(1/2) at L=20000,100000,500000 for C0=1000000000000 (float, evidence only)
[ok] NUMERIC spike union log-bound <log(1/8) at L=200000,1000000 (float, evidence only)
[ok] NUMERIC exp(-0.049L)<1/(4L) at L=300..50000 (float, evidence only)
[ok] spike coeff > 1/21, threshold function eventually increasing (exact)
OK: 63 full-read-length-guard checks passed
```

The computations are evidence for the finite instances; the
all-parameter statements are the proofs in Sections 2-4.

## 8. Limitations

- Refutations are for the stated guard classes (threshold/exact-count
  forms). Adaptive guards, likelihood sketches, subsampled convolutions,
  and branch-coupled abstention are not refuted; `(GUARD)` is open.
- Theorem 5 refutes Branch E as defined (rounding to total-`L` counts).
  A modified Euler branch with a cross-length spectrum check is a
  different branch; none is supplied here.
- No counterexample is constructed for the blocks branch's behaviour on
  long truths, and none for near-periodic slice soundness (open there).
- The polynomial bound of Theorem 2 is at `u = 3`, `B <= 2L` (plus the
  remark's weaker general bound); it does not prove `X5(5)`.
- No Lean, no milestone claim, no general `O(nL)` lower bound.

## 9. Ledger

- **Question.** Does one shared `O(nL)` guard reject every length-`L`
  candidate whenever `|S| > L` at `n >= C0 N*(B,L,delta)`, while accepting
  the true candidate at the `B = L` count, thereby discharging the
  `|S| > L` part of (P-sound) for every `B = L` branch at `eps = 1/20`?
- **Result.** No, for the proposed mechanisms. Exact-match counts
  (Thm 3a, pair `A^L C` vs `A^{L-1}C`) and empirical order-`L` window-law
  consistency (Thm 3b, spike lemma) fail; fixed-order/fixed-span
  marginal guards fail on the doubled family `A^a C A^b C` vs
  `A^{L-1}C`, whose span-`<=b` marginals coincide exactly (Thm 4). The
  dispatch Euler branch is not fully (P-sound) for any `C0` (Thm 5).
  No `B = L` branch becomes fully (P-sound) via these guards (Sec. 5).
  The general `O(nL)` length-blind guard `(GUARD)` remains open
  (Sec. 6), with `B`-known unrestricted (`C0 = 1`) and pairwise
  (`C0 = 6`) boundary facts imported.
- **Epistemic class.** Analytical proof (refutations with explicit
  families and constants; polynomial `N*` upper bound at `B <= 2L`
  derived from audited separation bounds) plus exact finite computation.
  `(GUARD)`, `(US)`, `(O3)`, `X5(5)` remain open as labelled. No Lean.
- **Assumptions.** `#506` scope lock; exactly `eps = 1/20`; Definition
  P/V with `N*` comparator knowing `B` not `h`; audited `X5(3)`, `X5(2)`
  (`c_B = 1/52500` sample constant), front-end Theorem A1, dispatch
  Theorem A/B, nstar6/nstar8 separation lemmas, r2 Lemmas 2.1-2.2.
- **Evidence.** Proofs in Sections 2-4; verifier output in Section 7
  (63 checks: exact counts, exhaustive singleton enumeration, exact
  `ln`/constant brackets, labelled numeric decay grids).
- **Failed approaches.** Exact window matches (exponentially rare,
  Thm 3a); inverse order-`L` empirical law (spike-driven, Thm 3b);
  fixed-order spectrum integrality and fixed-span/fixed-lag marginals
  (doubled family, Thm 4); bare Euler branch cross-length (Thm 5);
  deriving the exact-match refutation from `X5(2)` alone (wrong
  direction — replaced by the proved polynomial upper bound, Thm 2);
  claiming `(US)` would give the guard (union bound + `(O3)` remain,
  Sec. 6.2).
- **Recommended next packet.** Independent audit of this note (especially
  Lemma 4.1 classification, Lemma 2.1 constants, and Lemma 1.1 scope).
  Then either (i) prove branch-specific abstention of the blocks branch
  on long truths (cyclic statistic expectations for `|S| > L`), or
  (ii) attack `(GUARD)`/(COMP) for length-`L` candidates via an `O(nL)`
  approximate likelihood with uniform fluctuation bounds, or (iii)
  formalize the convolution obstruction in the word-RAM model. In
  parallel, near-periodic slice soundness remains open in its own audit.
- **Branch and commit.** `research/506-s49-blsound-20261211`; this note
  and `verify_506_full_read_length_guard.py` are committed on it (see
  the branch history).
