# Adaptive uniform-`C` shortlist refinement cannot decode `R1`: the uniform-`C` vote class (`UC`, route (a)) and its top-`K` adaptive form (`ADAPT-UC`, a two-pass shortlist form of route (b)) are obstructed (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note, not yet independently audited.** Session 50,
2026-12-13, branch `research/506-s50-r1next-20261213`, based on
`origin/optimal-noisy` at `523ece11` (merge 129, including the audited
R1 anchored-profile note). This packet starts from route (b) of the
audit and proves an exact obstruction for it in a precisely defined
form, together with route (a) as its `K = 1` case. No `O(nL)`
procedure meeting `(P-complete)` on `R1` is found; no general word-RAM
lower bound is claimed and no method outside the named class is ruled
out. Exactly `eps = 1/20` symmetric substitution; no other noise rate
is considered. No Lean, no manuscript change, no milestone completion.

Companion finite verifier:
[`verify_506_x10_cand3_r1_next.py`](verify_506_x10_cand3_r1_next.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness — finite
instances are labelled evidence for the listed instances only).

Labels: **proved here** (argument in this note), **imported audited**
(proved in a named audited note, at that scope), **verified finite**
(exact bounded computation; listed instances only), **context**
(named, not used in a proof), **open**, **standard** (named standard
theorem stated with its constant; not an audited import).

## 0. Result

Throughout `eps = 1/20`, `x0 = 19/20`, `y0 = 1/60`, `d0 = x0 - y0 =
14/15`, `L >= 2`, `u >= 3`, `B0 = 2000`, `L1 = 5000`, and `C_506`, `N*`,
Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections
1, 1.2, 3.2 (imported audited). `R1`, `R0`, `R_rem`, `N_rem` and
`(P-complete)` are as in
[x10-cand3-remainder-506.md](x10-cand3-remainder-506.md) Section 0
(imported audited, repaired): `R1` is the primitive `A`-else three-`C`
family with `L > L1` and cyclic gaps `(x,a,L-x-a)`, `1 <= x <= B0`,
`B0 < a < L-B0`, `B0 < L-x-a < L-B0` (so `Pk = {x}`). The operating
slice is `B = L`, so `h = L`; failure there at `u = 3` refutes
`(P-complete)`, which requires success `>= 1 - 2^-u` at every `u >= 3`
(audited slice logic,
[x10-cand3-r1-audit-506.md](x10-cand3-r1-audit-506.md) Section 7).
Sample sizes are `n0 = ceil(C_s L(3 + ln L))` with a fixed budget
constant `C_s >= 1`, and `n0 <= (4/3) C_s L(3+lnL)`,
`n0 >= 3L` (ceiling bound as in the audited R1 note Section 2).

**Word-RAM model (imported).** As in the audited R1 note Section 0: a
word holds `Theta(log(nL))` bits; an index, a lag, and a counter up to
`nL` fit in one word; one uniform draw costs `O(1)` word operations.
All `O(nL)` statements are worst-case over all inputs of `n` reads of
length `L`, including undersampled and adversarial inputs.

### 0.1 The class and the obstruction (proved here, for this class only)

Fix the anchor `x = 9` gratis (a strengthening: a length-blind member
that ignores the gratis anchor is still a member). For a read `y` let
`C_r = {t : y_t = C}` and, at anchor 9,
`A_r = {t : y_t = y_{t+9} = C}`. Fix integers `J >= 1`, `K >= 1`.

**Class `ADAPT-UC(J,K)`.** Stage 1 (first pass, over all `n` reads):
for each read, list `C_r` and `A_r` by one `O(L)` scan; if `C_r` is
nonempty, for each `t in A_r` make `J` independent uniform draws
`S` from the observed `C` positions `C_r` (estimator coins,
independent across anchors, reads and draws); a draw votes for lag
`a = S-(t+9) mod L`. Let `Cnt(a)` be the total vote count over all
reads and draws. The stage-1 shortlist is the set of `K` lags with
largest `Cnt` (any tie-break). Stage 2 (refinement): **any**
procedure, with any computation and reuse of the reads, whose output
lag lies in the shortlist. Work for the natural instance (exact
refinement: compute `Fbar_a` for the `K` shortlist lags and output
the argmax) is `O(nL)` worst-case for fixed `(J,K)`: scan `O(L)` per
read plus `J|A_r| <= JL` draws, plus `O(KL)` per read in stage 2. The
obstruction below allows arbitrary stage-2 computation, so it covers
every `O(nL)` stage-2 refinement with output in the shortlist. The
`K = 1` case is pure uniform-`C` argmax voting, class `UC(J)` — route
(a) of the audited R1 note Section 0.3(a).

**Theorem ADAPT.** Fix `C_s >= 1`, `J >= 1`, `K >= 1` integers and put
`M' = 10K`,
`L0(C_s,J,K) := max{10^9, 8000+10K,
160K*(62208000000 + 3317760000000000*J), 10^40*(J*C_s)^2}`.
For every `L >= L0(C_s,J,K)` (either parity), let `c0 = L-3009` and
`S = (9,3000,c0)`, `S' = (9,c0,3000)` (cyclic gaps; both in `R1`).
At `n = n0`, `u = 3`, every `ADAPT-UC(J,K)` estimator succeeds —
outputs the spike lag (`3000` under `S`, `c0` under `S'`) — with
probability at most `275/384 < 7/8` on **each** of `S` and `S'`, for
any tie-break and any stage-2 rule with output in the shortlist.
In particular (`K = 1`): every `UC(J)` estimator succeeds with
probability at most `165/256 < 7/8` on each member. Hence no
`ADAPT-UC(J,K)` estimator (any fixed `J,K`, either as a pure
uniform-`C` voter or as a two-pass adaptive refinement whose first
pass is the uniform-`C` vote and whose second pass only outputs a
shortlisted lag) is `(P-complete)` on `R1` at the `N*` scale: at the
slice `(B,u) = (L,3)` with `C_s := max(1, 15000 c_q)` as in the audited
slice logic, `n0` exceeds any hypothetical in-class gate `N_q`, yet
success is `< 7/8`.

The proof differs from the audited `SVOTE` proof (uniform *positions*)
in three places, all handled with explicit constants: the conditional
mean and variance carry the random denominators `|C_r|` (weighted
sums `H_r = (F_a-F_{a*})/|C_r|`, `G_r = (F_a+F_{a*})/|C_r|`,
`W_r = 1/|C_r|`, with `0` when `|C_r| = 0`); the weighted per-read
mean `E[H_r]` is bounded by a Cauchy–Schwarz covariance step using a
proved Chernoff lower tail for `|C_r|` (variance of `1/|C_r|` is
`O(L^-3)`); and the shortlist (not just argmax) step uses a Markov
count over a subfamily of `M' = 10K` competing lags, each beating the
spike lag with conditional probability `>= 13/32` on a good event of
probability `>= 7/8`. Uniform weighting by `1/|C_r| ~ 60/L` improves
the `SVOTE` signal-to-noise ratio only by the constant factor
`sqrt(60)`-order: the ratio still tends to `0` like
`O(sqrt(J C_s) L^{3/4} / L)`-terms made explicit in Section 4, because
the per-trial noise is inflated by the same weighting. Sampling
thirds uniformly among observed `C`'s is therefore not a way around
the `SVOTE` obstruction, and — the new point over route (a) alone —
allowing the first pass to shortlist `K` candidates for an exact
second pass does not rescue it for any fixed `K`: the true lag is
beaten by at least `K` other lags with probability `> 1/8` already.

### 0.2 Exact remaining open set

No completeness on `R1`, `R0`, or `N_rem` is proved. The two truths
above lie in `R1`, so the obstruction refutes `(P-complete)` for the
named classes on all of `R1` (a `(P-complete)` procedure must work on
every member, in particular these, for all large `L`). Everything
outside the named class remains exactly as open as in the audited R1
note Section 0.3. Inside route (b) specifically, the subcases **not**
covered by Theorem ADAPT are precisely:

1. stage-1 using a proper subcollection `n1 < n0` of reads
   (sample-split or bounded-read first stage, including the
   `O(1)`-read localisation suggested informally): Theorem ADAPT
   uses all `n0` reads in stage 1, the strongest first pass of this
   vote form; the `n1 < n0` scaling of the good-event bounds is not
   proved here;
2. growing shortlist `K = K(L) -> infinity` (stage-2 naive cost then
   superlinear; word-packed stage 2 is outside the class definition
   costed here, though the success bound would use only
   output-in-shortlist);
3. stage-1 shortlists by a rule other than top-`K` uniform-`C` votes
   (e.g. exact block sums, `SVOTE` uniform-position votes with
   top-`K` shortlist, threshold rules, data-dependent partitions);
4. stage-2 output outside the shortlist (the exact-profile problem of
   the audited R1 note, unchanged).

Route (c) (growing-class exact sums, `b = Theta(log L)`, argmax over
blocks) is untouched here and remains open exactly as recorded in the
audited R1 note Sections 0.2–0.3 and 7, including the computation
kinds (i)–(iii) and the argmax-over-many-blocks analysis. **Goal A
and milestone 2 are not achieved**; no general lower bound is claimed.

## 1. Scope, sources and imports

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly
`eps = 1/20`; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed;
`n` iid uniform-start oriented reads of common length `L`; estimator
gets neither `h` nor `B`; target `N_A <= C N*` uniformly in `B >= L`
and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output). The word-RAM model is the one
stated in Section 0.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-P) | Definition P (`(P-complete)`, `(P-sound)`), Definition V, `C_506`, `N*` | [composition3-promise-506.md](composition3-promise-506.md) §1, §1.2, §3.2 + audit | imported audited |
| (I-NUP) | `N*(L,L,delta) <= 15000 L(t + ln L)`, `t = log2(1/delta)` | [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) + audit, via x10-cand3-remainder §1 | imported audited |
| (I-C3) | Lemma 4.1 mean formula `E[F_g] = L y0^3 + 9y0^2 d0 + y0 d0^2 P(g) + d0^3 N_3(g)` (distinct offsets); Corollary 4.2 `P(g) <= 6` for primitive `A`-else `S`; Lemma 4.3 `N_3(g)=1` iff `g` is a rotation of `S` | [x10-cand3rest-506.md](x10-cand3rest-506.md) §§1–5 (audit FAIL→repairs, re-audit PASS with repairs applied) | imported audited (repaired version; its ledger records it has not itself been re-audited since the repairs) |
| (I-VAR) | `Var(F_g) <= 500L` (distinct offsets, at most three `C`'s); hence `Var(F_g ± F_h) <= 2000L` | x10-cand3rest §1, as imported in the audited R1 note §1 | imported audited |
| (I-REM) | `R1`/`R0` definitions and peak sets; open set `R_rem ∪ N_rem` | [x10-cand3-remainder-506.md](x10-cand3-remainder-506.md) §0, Thm 6.2 (repaired) | imported audited at the repaired scope |
| (I-R1) | `SVOTE`/`BLOCK_M`/`A0`/`SS-FFT` obstructions; uniform-`C` variant and adaptive refinement listed open; slice logic at `B=L`, `u=3` | [x10-cand3-r1-506.md](x10-cand3-r1-506.md) (audited, repairs R-A1–R-A6 applied) + [x10-cand3-r1-audit-506.md](x10-cand3-r1-audit-506.md) §2, §7 | imported audited |

**Standard theorems used (stated with constants).**
(S1) Berry–Esseen, independent centred form, constant `1`: for
independent centred summands with `sigma^2 = sum Var > 0`,
`sup_x |Pr[(sum)/sigma <= x] - Phi(x)| <= sum rho_i/sigma^3`.
(S3) `Phi(-1/8) >= 7/16` (normal density `<= 1/sqrt(2pi) < 1/2`).
Chebyshev, Markov and Cauchy–Schwarz for expectations are used in
their elementary forms. The Chernoff lower tail for `|C_r|` in
Section 3 is proved inline from Markov's inequality and the Bernoulli
moment generating function; the inequality `ln L <= 2 sqrt(L)` follows
from `ln t <= t-1` at `t = sqrt(L)`, and `ln 2 < 7/10` from the Taylor
series `ln 2 = sum_{k>=1} 1/(k 2^k)` with partial sum to `k=10` plus
tail `<= (1/11) 2^-10` (verifier [B]). No other external theorem is
used.

## 2. Setup for the proof

Fix `L >= L0(C_s,J,K)`, anchor `x = 9`, spike lag `a* = 3000` under
`S = (9,3000,c0)`, `c0 = L-3009` (the mirror argument under
`S' = (9,c0,3000)` is identical with `a* := c0`). For `a in A_9 :=
{1,...,L-1} \ {L-9}` the offsets `{0,9,9+a}` are distinct, so
(I-C3) Lemma 4.1 applies to `F_a(y) = #{t : y_t = y_{t+9} =
y_{t+9+a} = C}`. By (I-C3) Lemma 4.3 and Corollary 4.2,
`N_3(a*) = 1`, `N_3(a) = 0` for `a != a*` in `A_9`, `P(a) <= 6`, hence
with `common = L y0^3 + 9 y0^2 d0`
`E[F_{a*}] - E[F_a] in [d0^3 - 6y0d0^2, d0^3 + 6y0d0^2]
= [98/135, 3038/3375]` (verifier [A]); in particular
`|E[F_a] - E[F_{a*}]| <= 3038/3375 < 1`, and `E[F_a] >= L y0^3 =
L/216000` (all terms in Lemma 4.1 are nonnegative). Truths `S, S'`
are primitive `A`-else: their gaps `9, 3000, c0` are pairwise distinct
(`L > 6009`), and no nontrivial shift preserves
either mirror C-set (`{0,9,3009}` for `S`, `{0,9,L-3000}` for `S'`)
(checked at the finite instances, verifier [C]; in
general a period of an `A`-else word preserves its `C`-set, and a
shift preserving a 3-set with distinct gaps must be trivial by the
orbit argument of imported Lemma 4.3, as in the audited R1 note
Section 3.2). Both lie in `R1`: `9 <= B0`,
`3000, c0 in (B0, L-B0)` for `L > 5009`.

The competing subfamily is `A' = {4000, ..., 4000+M'-1}`,
`M' = 10K`. For `L >= L0`, every `a in A'` lies in `A_9`, differs
from `a*` and from `c0`, and has distinct offsets `{0,9,9+a}`
(verifier [C] instances; the inequalities are
`4000+M'-1 < L-2000` and `c0 = L-3009 > 4000+M'-1`, both implied by
`L >= 8000+10K`).

For a read `Y_r` write `u_t = 1[Y_t = C]`, `|C_r| = sum_t u_t`,
`W_r = 1/|C_r|` if `|C_r| > 0` and `W_r = 0` otherwise, and for
`a in A'`:
`G_{a,r} = (F_a + F_{a*})(Y_r) * W_r` (with `0 * x = 0`),
`H_{a,r} = (F_a - F_{a*})(Y_r) * W_r`.
Since `t -> t+9+a` is injective and every counted triple has its
third position in `C_r`, `0 <= F_a(Y_r) <= |C_r|`; also
`A_r subset C_r`. Hence `H_{a,r} in [-1,1]`, `G_{a,r} in [0,2]`,
and `|H_{a,r}|, G_{a,r}` are `0` when `|C_r| = 0`.

Conditional on all reads `Y`, consider one lag `a in A'` and the
vote difference `D_a = Cnt(a) - Cnt(a*)`. Each stage-1 trial
(anchor `t in A_r`, draw `j`) contributes
`xi = 1[S = t+9+a] - 1[S = t+9+a*] in {-1,0,1}` with, given `Y`,
`P(xi=1|Y) = u_{t+9+a}/|C_r|`, `P(xi=-1|Y) = u_{t+9+a*}/|C_r|`
(the two target positions are distinct since `a != a* mod L`;
trials with `|C_r| = 0` do not occur as `A_r` is then empty).
Trials are independent given `Y`. Summing over anchors,
`mu_a(Y) := E[D_a|Y] = J * sum_r H_{a,r}` and
`sigma_a^2(Y) := Var(D_a|Y)
= J * sum_r [ G_{a,r} - R_{a,r} ]` where
`R_{a,r} = sum_{t in A_r} (u_{t+9+a}-u_{t+9+a*})^2/|C_r|^2
<= |A_r|/|C_r|^2 <= W_r` (terms are `0` if `|C_r| = 0`).

Success under `S` requires `a*` in the shortlist. If at least `K`
lags `a in A'` satisfy `Cnt(a) > Cnt(a*)`, then `a*` has rank
`> K` and is excluded from the top-`K` shortlist under every
tie-break. Hence, with `N_beat = #{a in A' : D_a > 0}`,
`P(success) <= P(N_beat <= K-1)`. The rest of the proof lower-bounds
`P(D_a > 0) >= 91/256` for each `a in A'` (Section 4) and concludes
by Markov (Section 5).

## 3. Per-read weighted moments (proved here)

Work conditionally on the read rotation `r` at the slice `h = L`: a
read covers every truth position exactly once, so the indicators are
independent Bernoulli with exactly three parameters `19/20` (the
`C` positions) and `L-3` parameters `1/60`. All per-read bounds below
are uniform in `r`, hence unconditional.

**Lemma W.** Let `mu_C = E|C_r| = L/60 + 14/5` (verifier [A]).
Then (i) `E[W_r] <= 121/L`; (ii) `Var(W_r) <= 12960004/L^3`;
(iii) `P(|C_r| < mu_C/2) <= exp(-L/400)`.

*Proof.* (iii) Chernoff: for `t > 0`,
`P(|C_r| <= mu_C/2) <= e^{t mu_C/2} E[e^{-t|C_r|}]` by Markov, and
`E[e^{-t|C_r|}] = prod_i (1-p_i+p_i e^{-t})
= prod_i (1-p_i(1-e^{-t})) <= exp(-(1-e^{-t}) mu_C)` using
`1-x <= e^{-x}`. At `t = ln 2` the exponent coefficient is
`1/2 - (ln 2)/2 >= 1/2 - 7/20 = 3/20` (verifier [B]), so the bound is
`exp(-3 mu_C/20) <= exp(-L/400)` since `mu_C >= L/60`.
(i) `E[W_r] <= 2/mu_C + P(|C_r| < mu_C/2) <= 120/L + exp(-L/400)
<= 121/L` for `L >= 10^9`: `exp(-L/400) <= 1/L` follows from
`L/400 >= 2 ln L`, using `ln L <= 2 sqrt(L)` and `sqrt(L) >= 1600`
(verifier [B]).
(ii) `Var(W_r) <= E[(W_r - 1/mu_C)^2]`. On `{|C_r| >= mu_C/2}`,
`(W_r - 1/mu_C)^2 = (mu_C-|C_r|)^2/(|C_r|^2 mu_C^2)
<= 4(mu_C-|C_r|)^2/mu_C^4`; taking expectations and using
`Var(|C_r|) <= L/4` (each Bernoulli variance `<= 1/4`) and
`mu_C >= L/60` gives `<= L/mu_C^4 <= 12960000/L^3` (verifier [A]).
On the complement, `(W_r-1/mu_C)^2 <= (1+1/mu_C)^2 <= 4` for
`mu_C >= 1`, contributing `<= 4 exp(-L/400) <= 4/L^3` for
`L >= 10^9` (from `L/400 >= 3 ln L`, `sqrt(L) >= 2400`, verifier [B]).
Summing gives (ii). `[]`

**Lemma H (weighted mean).** For `a in A'`,
`|E[H_{a,r}]| <= 161121/L`.

*Proof.* `E[H] = Cov(F_a-F_{a*}, W_r) + E[F_a-F_{a*}] E[W_r]`.
By (I-VAR) `Var(F_a-F_{a*}) <= 2000L`; by Lemma W(ii) and
Cauchy–Schwarz,
`|Cov| <= sqrt(2000L * 12960004/L^3) = sqrt(25920008000)/L
<= 161000/L` (verifier [A]: `161000^2 = 25921000000`).
By Section 2, `|E[F_a-F_{a*}]| <= 3038/3375 < 1`, and by Lemma W(i)
`E[W_r] <= 121/L`. Sum: `<= (161000+121)/L`. `[]`

**Lemma VarH/G.** For `a in A'`:
`Var(H_{a,r}) <= 30000000/L` and `E[G_{a,r}] >= 1/108000`.

*Proof.* On `{|C_r| >= mu_C/2}`, `W_r <= 2/mu_C <= 120/L`, so
`E[H^2 1_good] <= (14400/L^2) E[(F_a-F_{a*})^2]
<= (14400/L^2)(2000L+1) <= 28814400/L`, using
`E[(F_a-F_{a*})^2] = Var + (E diff)^2 <= 2000L+1`. On the complement
`H^2 <= 1`, contributing `<= exp(-L/400) <= 1/L` (Lemma W(iii) and
`L >= 10^9`). Hence `Var(H) <= E[H^2] <= 28814401/L <= 30000000/L`
(verifier [V]). For `G`: by Cauchy–Schwarz,
`(E F_a)^2 = (E[sqrt(F_a W_r) sqrt(F_a |C_r|)])^2
<= E[F_a W_r] * E[F_a|C_r|] <= E[F_a W_r] * L E[F_a]`,
so `E[F_a W_r] >= E[F_a]/L >= 1/216000` (terms with `|C_r|=0`
contribute `0` to both sides consistently). Same for `a*`; adding,
`E[G_{a,r}] >= 2/216000 = 1/108000`. `[]`

## 4. Good events and the conditional beat probability

Define, for each `a in A'`, using thresholds from Section 3:

- `G_W`: `sum_r W_r <= 242 n0/L`.
- `G_G(a)`: `sum_r G_{a,r} >= n0/216000`.
- `G_H(a)`: `|sum_r H_{a,r} - E sum_r H_{a,r}| <= D_H` with
  `D_H = sqrt(n0)/(16 sqrt(432000 J))`, i.e.
  `D_H^2 = n0/(256*432000*J)`.

Let `G = G_W cap (cap_a G_G(a)) cap (cap_a G_H(a))`.

Failure probabilities (Chebyshev; reads independent):
`P(G_W^c) <= [n0 * E[W_r]] / (n0*121/L)^2 <= L/(121 n0) <= 1/363`,
using `Var(W_r) <= E[W_r] <= 121/L` (as `W_r in [0,1]`),
`E[sum W_r] <= 121 n0/L`, threshold deviation `>= 121 n0/L`, and
`n0 >= 3L` (verifier [V] arithmetic).
`P(G_G(a)^c) <= n0 * 4 / (n0/216000)^2 = 186624000000/n0
<= 62208000000/L`, using `Var(G) <= E[G^2] <= 2E[G] <= 4`,
`E[sum G] >= n0/108000`, deviation threshold `n0/216000`.
`P(G_H(a)^c) <= (n0 * 30000000/L)/D_H^2
= 30000000*256*432000*J/L = 3317760000000000 J/L` (verifier [V]),
using Lemma VarH.
Union bound over `M' = 10K` lags and the `L >= L0` term
`160K*(62208000000 + 3317760000000000*J)`:
`P(G^c) <= 1/363 + 1/16 < 1/8`, so `P(G) >= 7/8`.

On `G`, for each `a in A'`:
`sigma_a^2(Y) >= J [n0/216000 - 242 n0/L] >= J n0/432000`
(since `L >= 242*432000 = 104544000`, covered by `L >= 10^9`;
verifier [V]), hence `sigma_a(Y) >= 64`
(`J n0/432000 >= 4096` as `n0 >= 3L`, `L >= 10^9` gives
`3L >= 1769472000 = 432000*4096`, verifier [V]).
Also `|mu_a(Y)| <= J[n0 * 161121/L + D_H]` (Lemma H + `G_H(a)`).
Two terms, each `<= sigma_a(Y)/16`:
first, `J n0 * 161121/L / sigma_a(Y)
<= 161121*sqrt(432000)*sqrt(J n0)/L
<= 212035236 * sqrt(J C_s)/L^{1/4} <= 1/16`
for `L >= 10^40 (J C_s)^2`, using `sqrt(432000) <= 658`,
`n0 <= (4/3)C_s L (3+lnL)`, `3+lnL <= 3 sqrt(L)` (`L >= 9`), so
`sqrt(J n0) <= 2 sqrt(J C_s) L^{3/4}`, and
`(16*212035236)^4 <= 10^40` (verifier [V]);
second, `J D_H = sqrt(J n0/432000)/16 <= sigma_a(Y)/16` by
definition of `D_H`. Hence `|mu_a(Y)|/sigma_a(Y) <= 1/8` on `G`.

Conditional Berry–Esseen (S1): given `Y`, `D_a - mu_a(Y)` is a sum
of independent centred variables bounded by `2` in absolute value,
with `E|xi-mu|^3 <= 2 Var(xi)` per summand, so the error is
`<= 2/sigma_a(Y) <= 1/32`. Therefore on `G`,
`P(D_a <= 0 | Y) <= Phi(-mu_a/sigma_a) + 1/32
<= Phi(1/8) + 1/32 <= 19/32` (S3: `Phi(1/8) = 1-Phi(-1/8) <= 9/16`),
i.e. `P(D_a > 0 | Y) >= 13/32` (verifier [S]). Unconditioning,
`P(D_a > 0) >= P(G) * 13/32 >= (7/8)(13/32) = 91/256` for each
`a in A'`. The mirror argument under `S'` is identical with
`a* := c0` (`N_3(c0)=1`, `N_3(a)=0` for `a in A'`, same imported
bounds).

## 5. Markov count: shortlist obstruction and `(P-complete)` refutation

`E[N_beat] = sum_{a in A'} P(D_a > 0) >= M' * 91/256` with
`M' = 10K`. By Markov applied to the nonnegative integer
`M' - N_beat`,
`P(success) <= P(N_beat <= K-1) = P(M'-N_beat >= M'-K+1)
<= E[M'-N_beat]/(M'-K+1) <= M'*(165/256)/(9K+1)`
(since `M'-K+1 = 9K+1`). The coefficient identity
`10*165*384 = 633600 = 275*256*9` (verifier [S]) gives
`M'*(165/256)/(9K+1) = 1650K/(256(9K+1)) <= 275/384 < 7/8` for all
`K >= 1`; for `K = 1` the bound is exactly `165/256`. This holds on
each of `S, S'` separately, for every stage-2 rule with output in
the shortlist and every tie-break. `[]` (Theorem ADAPT)

For `(P-complete)`: Definitions P/V and the audited slice logic
(composition3 Section 3.2; audited R1 note Section 7) require
success `>= 7/8` at `(B,u) = (L,3)` whenever `n >= N_q` with
`N_q <= c_q N*`. With `C_s := max(1, 15000 c_q)`, `n0 >= N_q` at
`B = L` by (I-NUP) `N*(L,L,1/8) <= 15000 L(3+lnL)`. Success
`<= 275/384 < 7/8` at that slice (`h = L`, anchor gratis — both only
strengthen the estimator, and a length-blind member ignoring the
gratis anchor is still in the class) refutes `(P-complete)` for
every `ADAPT-UC(J,K)` procedure, for every fixed `(C_s,J,K)` once
`L >= L0(C_s,J,K)`. The same argument with `K=1` refutes pure
uniform-`C` voting `UC(J)`.

## 6. What is not proved (exact scope)

Repeated from Section 0.2 for emphasis, with no hidden strengthening:
stage-1 over `n1 < n0` reads (split-sample/bounded first stage);
growing `K(L)`; non-top-`K` stage-1 rules and non-uniform-`C` first
passes with shortlists; stage-2 output outside the shortlist;
route (c) growing-class exact sums and their argmax; `R0` and
`N_rem` by any method. The audited obstructions for `SVOTE`,
`SPARSE-EXACT`, `BLOCK_M` (fixed `M`), `A0`, and scoped `SS-FFT`
are imported at their audited scopes and are not repeated; Theorem
ADAPT is disjoint from them (uniform observed-`C` thirds, top-`K`
shortlist, arbitrary in-shortlist stage 2). No claim is made that
the `O(1)`-read localisation intuition is impossible in the
`n1 = O(1)` subcase: there the first-pass vote difference has
`sigma = O(1)` and the Berry–Esseen error above does not close;
that subcase is listed open in item 1 of Section 0.2.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_cand3_r1_next.py` (standard
library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness).

It checks: [A] `d0^3 = 2744/3375`, `6y0d0^2 = 98/1125`, signal
interval `[98/135, 3038/3375]`, `|E diff| < 1`, `y0^3 = 1/216000`,
`E|C_r| = L/60 + 14/5`, `60^4 = 12960000`,
`161000^2 >= 2000*12960004`; [B] `ln 2 < 7/10` by series partial
sum to `k=10` plus rational tail, Chernoff coefficient `3/20`,
`2400^2, 1600^2 <= 10^9`; [V] `658^2 >= 432000`,
`A1 = 212035236`, `(16 A1)^4 <= 10^40`, `242*432000 = 104544000`,
`432000*4096 = 1769472000`, `4*216000^2 = 186624000000`,
`186624000000/3 = 62208000000`,
`30000000*256*432000 = 3317760000000000`,
`14400*2001+1 <= 30000000`, `1/363+1/16 < 1/8`;
[S] `91/256`, `19/32`, `165/256`, Markov coefficient identity
`633600`, `275/384 < 7/8`; [C] finite instances at `L = 10000, 20000`:
`R1` gap inequalities, `Pk = {9}`, `C`-set non-invariance for both
mirror C-sets (hence primitivity for these `A`-else words), subfamily
lags in `A_9` distinct from spike/mirror with distinct offsets.

Recorded output 2026-12-13 (53 checks, all passing):

```
OK: all x10-cand3-r1-next checks passed (53 checks)
```

## 8. Ledger

- **Question.** #506 milestone 2, exactly `eps = 1/20`, scope lock
  of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
  starting from route (b) (adaptive refinement: cheap first pass
  localising the three true `C` letters, second pass only near
  them), either give a worst-case `O(nL)` word-RAM procedure meeting
  `(P-complete)` on `R1` with `N_A <= C N*` uniformly in `B >= L`,
  `0 < delta <= 1/8`, or prove the route fails with an exact
  obstruction; routes (a) uniform-`C` sparse sampling and
  (c) growing-class sums are the alternatives named in the audited
  R1 note.
- **Result.** Route (b) in the form `ADAPT-UC(J,K)` fails, and route
  (a) `UC(J)` is its `K=1` case: for every fixed `C_s, J, K` and
  `L >= L0(C_s,J,K)` (explicit in Section 0.1, with
  `L0 = max{10^9, 8000+10K, 160K*(62208000000+3317760000000000*J),
  10^40*(J*C_s)^2}`), every estimator whose first pass draws `J`
  uniform observed-`C` thirds per enumerated anchor, shortlists the
  top-`K` lags by votes, and outputs a shortlisted lag (stage 2
  otherwise arbitrary) succeeds with probability at most `275/384`
  (`165/256` for `K=1`) on **each** of the `R1` mirror truths
  `S=(9,3000,L-3009)`, `S'=(9,L-3009,3000)` at `n0`, `u=3`, `B=L`;
  success `< 7/8` there refutes `(P-complete)` on `R1` for the class.
  No procedure is found; `R_rem ∪ N_rem` remains exactly open as in
  the audited R1 note, with the route-(b) subcases listed in
  Sections 0.2/6 (proper-subcollection first stage including
  `O(1)`-read localisation, growing `K(L)`, non-top-`K` rules,
  in-shortlist constraint dropped) and route (c) untouched. No
  general lower bound claimed; milestone 2 not achieved.
- **Epistemic class.** Research note, proofs here from imported
  audited lemmas at their audited (repaired) scopes plus standard
  theorems (S1), (S3) stated with constants and elementary
  Chebyshev/Markov/Cauchy–Schwarz/Chernoff steps proved inline;
  finite verifier evidence for listed instances/constants only;
  **not yet independently audited**; no kernel check; no milestone
  completion.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`;
  obstruction at the slice `B = L`, `u = 3` (failure there refutes
  `(P-complete)`); primitive singleton-fibre truths; `n` iid
  uniform-start oriented reads; `N*`, Definition P/V and the
  word-RAM model as imported/stated.
- **Evidence.** Sections 2–5; verifier output in Section 7
  (53 exact checks, integers/Fraction only);
  `scripts/check-research-docs.py` passes on this branch (recorded
  at commit time); `git merge-tree` against
  `origin/optimal-noisy` clean (recorded at commit time).
- **Failed approaches.** Route (b) localisation by uniform-`C`
  voting: conditional signal-to-noise ratio is `<= 1/8` on a
  probability-`>=7/8` good event for **every** competing lag in an
  explicit `10K`-subfamily (weighted mean `O(J n0/L)` against
  conditional sd `>= sqrt(J n0/432000)`), so at least `K` lags beat
  the spike with probability `> 1/8` and exact refinement inside a
  fixed-size shortlist cannot recover it; pure uniform-`C` argmax
  (`K=1`) is the same obstruction. The `1/|C_r|` weighting gains
  only a constant factor over the audited uniform-position
  `SVOTE` analysis. Imported failed routes not repeated:
  `SVOTE`, `SPARSE-EXACT`, `BLOCK_M`, `A0`, scoped `SS-FFT`
  (audited R1 note), and bounded-anchor voting/two-block aggregation
  (remainder note Theorems E–F). Route (c) was not pursued to a
  claim here: its argmax-over-many-blocks step needs a maximum (not
  pairwise) analysis that the audited note leaves open, and no
  `O(nL)` computation of `b=Theta(log L)` exact class sums outside
  kinds (i)–(iii) is proved here.
- **Recommended next packet.** Either (i) the split-sample/bounded
  first-stage subcase of route (b) left open in Section 0.2(1)
  (`n1 < n0`, in particular `n1 = O(1)` localisation, where the
  Berry–Esseen step in Section 4 does not close and a
  small-`sigma` argument is needed), or (ii) route (c): an `O(nL)`
  computation of `b = Theta(log L)` class sums outside kinds
  (i)–(iii) together with the argmax-over-`Theta(L/log L)`-blocks
  analysis, or (iii) a word-RAM lower bound separating `O(nL)` from
  `O(nL log L)` for the anchored profile in a precisely delimited
  model.
- **Branch and commit.** `research/506-s50-r1next-20261213`, based
  on `origin/optimal-noisy` at `523ece11`; commits signed
  (Otto Jung, GPG `-S`, co-authored-by the managed agent identity);
  pushed to origin (verified with `git ls-remote`); no merge into
  `main`; no GitHub post.
