# The exact cyclic trace of `P_0` for the periodic-defect family: the majority certificate extended to `k = 72` (all `u >= 3`), `73/74/75` at explicit thresholds, and exactly where this bound stops (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **research note, proved here modulo the labelled audited imports of
Section 1, plus exact finite verification; unaudited; it is not Lean-checked,
no general lower bound is claimed, no milestone completion is claimed, and the
universal O5 statement stays OPEN. O5 stays OPEN.**

Session 50, 2026-12-16, branch `research/506-s50-o5trace-20261216`, based on
`origin/optimal-noisy` (tip `8acd440d`) with the audited O5 next packet merged
first (integrate commit `bb58197a`, containing audit commit `90a14bd5`). This
packet continues the O5 residual line of [x10-o5-res-506.md](x10-o5-res-506.md),
[x10-o5-next-506.md](x10-o5-next-506.md) (audit with repairs R-O5N-1--R-O5N-4 in
[x10-o5-next-506-review.md](x10-o5-next-506-review.md)), the vote/mass packets
[x10-o5-vote-506.md](x10-o5-vote-506.md) and [x10-o5-mass-506.md](x10-o5-mass-506.md).

Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. No merged note is edited except the O5 progress entry of
Section 8 and the joint block of the packet verifier
[verify_506_x10_o5_next.py](verify_506_x10_o5_next.py) (repair R-TR-1,
Section 2). No Lean, no manuscript or slide change.

Companion exact verifier:
[verify_506_x10_o5_trace.py](verify_506_x10_o5_trace.py) (standard library,
`fractions.Fraction`, and numpy float64 matmuls that are exact by the
< 2^53 partial-sum bound of Section 5.2; threads pinned to 1; no randomness
in any exact decision; rigorous rational logarithm bounds; block [H] is a
seeded Monte Carlo block labelled evidence only; the floats it prints are
display only).

Labels: **proved here** (argument from the literal read law and the labelled
audited imports), **imported audited** (proved in a named note with an
independent audit PASS at that scope), **verified finite** (exact bounded
computation; evidence only for the displayed instances), **attempted/failed**
(an argument that was checked and does not close what it aimed at), **open**.

## 0. Result

At the slice `B = L`, `L >= 400`, on the periodic-defect family `S_k`
(`L = 16k`, `k >= 25`, in `RES'` by (I-RES)), this note proves the following.

* **Repair R-TR-1 (the packet verifier's joint block; verified finite).**
  The joint block `[C]` of `verify_506_x10_o5_next.py` is repaired to compute
  the wrapped near joints `J(0,s)` cyclically (signed offsets on the integer
  line, no scan-boundary loss), to check the reflection symmetry
  `J(0,s) = J(0,L-s)` and `f(s) = f(L-s)` exactly for `1 <= s <= 30`, and to
  impose the union condition at `Psi`, not `Phi`. With the repair the packet
  verifier confirms the audited constants
  `C = 0.000357136...`, `Sigma0(25) = 0.259392...`,
  `P_lower(25) = 0.510829...`, `Bmax(25) = 0.068331296...`,
  `Psi(25) = 0.274166755...`, `Psi(40) = 0.049163884...`,
  `Psi(41) = 0.033348410...`, and the joint-law certificate range
  `25..40` (union condition at `Psi` holding at `u = 3`, failing at `k = 41`;
  `Psi > 0` exactly through `k = 43`). The repaired verifier prints
  `253 checks, 0 failed`. See Section 2.
* **Lemma 3.1 (margin algebra; proved here modulo (I-VOTE)).** For every
  counter `r`, writing `Good_r = sum_{d notin bad(r), d != 0} P_d >= 0`,
  `P - 2 B_r = P_0 - B_r + Good_r >= P_0 - B_r`. Hence any proved lower bound
  `P0_lb <= P_0` and any proved upper bounds `B_r <= B_r^ub` give the uniform
  margin `Psi_r >= P0_lb - B_r^ub - 1/10`, replacing the packet's
  `P_lower - 2 B_r^ub - 1/10` (which loses a factor of two on `B_r^ub` and
  uses a lower bound on `P` where the identity needs one on `P_0`).
* **Theorem 5.1 (exact `P_0` by cyclic trace; proved here + verified
  finite).** `P_0(k) = P[located at 0]` for the family is evaluated
  *exactly* as a rational `D_k / 60^{16k}` for every `25 <= k <= 80` by the
  cyclic Aho-Corasick trace of Section 5 (CRT over 337 primes `< 6 x 10^6`
  for `k = 80`; a priori bound `0 <= D_k <= 208 * 60^{16k}`). For example
  `P_0(25) = 0.548783257...`, `P_0(72) = 0.283044523...`,
  `P_0(80) = 0.252877821...` (display floats of exact rationals; the verifier
  checks rational brackets). The trace formula `(T_d - W)/60^L = P_d` is
  proved for the family in Section 5.1 and validated against brute-force
  enumeration on toy models (verifier `[C]`) and against direct big-integer
  traces at `k = 3, 5` (verifier `[E]`).
* **Theorem 6.1 (the extended certified range; proved here modulo imports).**
  With `Psi_lb(k) = P_0(k) - Bmax_ub(k) - 1/10`, where `Bmax_ub(k)` is the
  packet's Lemma 3.1/3.2 bound at the worst counter `r = 0` (Section 3.2),
  slice `(P-sound)` holds on `S_k` with `C_0 <= 6 x 10^8` (the conversion of
  (I-YARD) as in the audited Corollary 2.3):
  * for every `25 <= k <= 72` and **every** `u >= 3`
    (`Psi_lb(72) = 0.036134288...`, `A(72) = 2 L Psi_lb^2 = 3.008302... > ln 2`,
    union condition checked at `u = 3` with upper log bounds);
  * at `k = 73` exactly for `u >= 4`, at `k = 74` exactly for `u >= 7`, and at
    `k = 75` exactly for `u >= 25` (holds at the threshold with upper log
    bounds, fails one below with lower log bounds, `A > ln 2` throughout:
    `A(73) = 2.123457...`, `A(74) = 1.619001...`, `A(75) = 0.989073...`).
  This strictly extends the plain `Phi` range (`25..46` for every `u >= 3`,
  `k = 47` for `u >= 21`) and the joint-law range (`25..40`).
* **Where this bound stops (verified finite).** `Psi_lb(k) > 0` for
  `25 <= k <= 79` and `Psi_lb(80) = -0.002034670... < 0`. At `k = 76..79`
  the margin is still positive but `A(k) = 2 L Psi_lb(k)^2 < ln 2`
  (`A(76) = 0.659108... < ln 2 = 0.693147...`, decreasing thereafter), so by
  the `u`-form (Lemma 2.1 of the next packet, applied at `Psi_lb`) the union
  condition fails for **every** `u >= 0` at `76 <= k <= 79` for this bound.
  At `k = 80` already `Psi_lb < 0`. For `k > 80` this bound is **not
  evaluated** (exact `P_0` is computed only to `80` here); the true margin
  `P - 2 B_r - 1/10` is unknown there, and the located-mass obstruction
  `P < 1/10` for `k >= 414` (imported, Proposition 4.1 of the next packet) is
  unchanged. This is a stop of the certificate, not a refutation of
  `(P-sound)` (the gate `{P <= 1/3}` is then available, per (I-GATE)).
* **General `RES'` attempt (Section 4; Lemma proved, improvement
  attempted/failed).** Lemma 3.1 is general: on all of `RES'` the margin is
  at least `P0_lb - Bmax_ub - 1/10` for any proved `P0_lb <= P_0`. What is
  *not* proved is a uniform improvement of the packet's
  `P0_lb = p_loc - Sigma0` on `RES'` exploiting clustered hits; the attempted
  disjoint-origin exclusion does not beat `Sigma0` uniformly (Section 4).
  No general range beyond the packet's is claimed. O5 stays **OPEN**.

**Not proved.** The exact located mass `P` and true `B_r` of the family
(only `P_0` exactly and `B_r` by the packet bounds), the family certificate
for `k >= 76` by this bound (and unevaluated for `k > 80`), the gate
`{P <= 1/3}` for any `k`, the universal vote bound on `RES'`, `(P-complete)`
on `U \ E_16`, `B > L`, and composition into `X10'`. Nothing else is upgraded
and O5 stays **OPEN**.

## 1. Setting and imports

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`L >= 400` for the slice statements, `u >= 3`, and `C_506`, `H_10`, `N*`,
Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) (imported
audited). At the slice `B = L`, `C_506(L) = H_10(L)` is the set of primitive
length-`L` words, and one read has law
`q_S(y) = (1/L) sum_x prod_i K(S_{x+i}, y_i)`.

Notation is that of [x10-o5-next-506.md](x10-o5-next-506.md): `S_k` is
`(A^15 C)^k` with the `A` at position `7` replaced by `G`, `L = 16k`,
`c* = G` at `p = 7`; `Z[t] = Y[t+i0]`, `i0 = p - x`; `W_j = S[p-j..p-j+15]`
(`j = 0..15`); a hit is a pair `(j,t)` with `Y[t..t+15] = W_j` at origin
`t+j`; `N` is the number of hit origins of one read;
`P_d = P[located at d]`, `P = sum_d P_d = P[N=1]`, `f(sigma) = P[hit at
sigma]`, `J(u,v) = P[hit at u and hit at v]`, `p_loc = f(0)`,
`S_sum = S(k) = sum_{sigma != 0} f(sigma)`,
`Sigma0 = sum_{sigma != 0} J(0,sigma)`, and
`bad(r) = {d != 0 : S[p+r-d] != S[p+r]}`, `B_r = sum_{d in bad(r)} P_d`.
Signed offsets: for `d in Z_L` write `t(d) = d` if `d <= L/2` and
`t(d) = d - L` otherwise; near values depend only on `t` (locality, checked
in the verifiers).

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P/V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + audit | imported audited |
| (I-YARD) | `10^-8 L(t+ln L) <= N*(L,L,delta)`, `t = log2(1/delta)`; `C_0 <= 6 x 10^8` conversion | composition3 `X5(3)`; next packet Cor. 2.3 | imported audited |
| (I-DEF) | `ANCHOR` Definition 2.1, `SING`, `H^(16)`, located reads, hit origins | [x10-anchor-506.md](x10-anchor-506.md) + audit | imported audited |
| (I-E12) | `E1`, `E2`, chain rigidity, located counts, FKG-free vote bounds, `p_loc > 77/100` | [x10-anchor-off-506.md](x10-anchor-off-506.md) + audit | imported audited |
| (I-VOTE) | `E[G_r] - E[V_r] >= n (P - 2 B_r - 1/10)`; Hoeffding + union over `r` gives slice `(P-sound)` when the margin is positive and `2L(u+2)Psi^2 >= ln L + (u+3) ln 2` | next packet Thm. 3.3 proof; res packet Thm. 3.1 + audits | imported audited |
| (I-Z) | `Z`-coordinate product law; independence on disjoint position sets | [x10-o5-mass-506.md](x10-o5-mass-506.md) Section 2 + audit | imported audited |
| (I-SINGLE) | `P_d <= min(r_d, 1/60)` for `d != 0` | [x10-o5-vote-506.md](x10-o5-vote-506.md) + audit | imported audited |
| (I-GATE) | if `P <= 1/3` then `ANCHOR` abstains except with probability `3 x 2^-(u+2)` | [x10-o5-vote-506.md](x10-o5-vote-506.md) Thm. 4.1 as repaired + audit | imported audited |
| (I-RES) | hit characterisation of `S_k`, `S(k) = S(25) + (k-25) T`, `S_k in RES'` for `k >= 25` | [x10-o5-res-506.md](x10-o5-res-506.md) + review (R-O5R-1--4) | imported audited |
| (I-NEXT) | packet Lemmas 3.1-3.2 (`P_d <= f(d) - J(0,d)`; disjoint-chain product), located-mass obstruction `K0 = 414`, Lemma 2.1 (`u`-form), Thm. 2.2 (plain `Phi` range) | [x10-o5-next-506.md](x10-o5-next-506.md) as repaired + [review](x10-o5-next-506-review.md) | imported audited |

No unaudited statement is used as a premise. Two exact facts are used
constantly (I-RES, recomputed in both verifiers): `p_loc =
2019089894973348173767/2621440000000000000000 = 0.770221...` and
`S(k) = S(25) + (k-25) T` with `T = 0.013996493...`.

## 2. Repair R-TR-1: the packet verifier's joint block

**The defect (proved here by inspection + the reflection test).** The packet
verifier's `joint_hit_prob(S, sigmas)` scanned `v = lo..lo+L-1` with
`lo = min(sigmas)-15` and set a flag when a run of 16 completed at
`s <= v <= s+15`. For a wrapped origin `s = L-1` the completing positions
`L-1..L+14` lie past the scan end `lo+L-1 = L-16`, so every wrapped hit was
lost; symmetrically, runs straddling the scan start were lost for `s` near
`0` from below. Two further defects compounded it in block `[C]`: near joints
were keyed by `d % 400` (the `k = 25` length) for every `k`, and `f_at` used
the `k = 25` near table cyclically at the wrong length; and the `[C]` scan
imposed the union condition at `Phi` (`union_ok`) instead of at `Psi`,
spuriously extending the joint-law range to `42` (audit repairs R-O5N-1,
R-O5N-2).

**The repair (applied on this branch to
`verify_506_x10_o5_next.py`).** (i) `joint_hit_prob` now maps each sigma to
a signed representative relative to `sigmas[0]` and runs the same run DP over
the finite integer interval `[min-15, max+15]` with truth letters
`Z[v % L]`; every window of every origin lies inside the interval, so no hit
is lost at either end. (ii) Block `[C]` checks the reflection symmetry
`J(0,s) = J(0,L-s)` and `f(s) = f(L-s)` *exactly* for `1 <= s <= 30` (both
hold exactly; the defective version violated them, which is how the audit
detected the loss), spot-checks `k`-independence of the near signed values
at `k = 26` (including wrapped offsets) and of the far class values
`f(d) = fe[d % 16]` at `k = 26, 40`, and uses a cached per-`k` bound profile
with signed near offsets. (iii) `Bmax(k)` is evaluated at `r = 0`
(`bad(0)` is every `d != 0` since the `G` at `p` is unique, and every
`bad(r)` is a subset of `{d != 0}`; brute-force maxima over `r` at
`k = 25, 26` confirm the `r = 0` value). (iv) The scan imposes the union
condition at `Psi`.

**Confirmed constants (verified finite, repaired verifier `[C]`).**
`C = sum0n - p_loc Sn` with `0.000357136 < C < 0.000357137`,
`Sigma0(25) = 0.259392...`, `P_lower(25) = 0.510829...`,
`Bmax(25) = 0.068331296...`, `Phi(25) = 0.333909157...`,
`Psi(25) = 0.274166755...`, `Psi(40) = 0.049163884...` (union at `Psi` holds
at `u = 3`), `Psi(41) = 0.033348410...` (union at `Psi` fails at `u = 3`),
`Psi(43) > 0 > Psi(44)`, `Psi(46) = -0.037230886...`. The repaired joint-law
certificate therefore covers exactly `25..40` in the audit's sense (union
condition at `Psi` holding at `u = 3`, contiguous from `25`, failing at
`41`). This matches the independent audit verifier
(`verify_506_x10_o5_next_audit.py`, telescoping method) at every displayed
digit; the two computations share no joint-law code (interval DP here,
telescoping there).

## 3. The margin algebra and the packet `B_r` bound at `r = 0`

### 3.1 The identity

**Lemma 3.1 (proved here, modulo (I-VOTE)).** *For any `S in SING cap
C_506(L)`, `L >= 400`, and any counter `r`, with `Good_r` as in Section 0,*
`P - 2 B_r = P_0 - B_r + Good_r >= P_0 - B_r`. *Hence if `P0_lb <= P_0` is
proved and `B_r <= B_r^ub` is proved, then
`E[G_r] - E[V_r] >= n (P0_lb - B_r^ub - 1/10)` by (I-VOTE), and positivity of
the right side plus the union condition at the uniform minimum margin gives
slice `(P-sound)` exactly as in the proof of Theorem 3.3 of the next packet.*

*Proof.* Partition `{d != 0}` into `bad(r)` and its complement:
`P = P_0 + B_r + Good_r` by the definitions of `P_d`, `B_r`, `Good_r`.
Subtract `B_r`: `P - B_r = P_0 + Good_r`, so
`P - 2 B_r = P_0 - B_r + Good_r >= P_0 - B_r` since `Good_r >= 0`.
Combine with (I-VOTE) and `B_r <= B_r^ub`, `P_0 >= P0_lb`. `[]`

Remark. The packet's Theorem 3.3 instead lower-bounds `P` by `P_lower` and
subtracts `2 B_r^ub`. Lemma 3.1 is strictly stronger whenever
`P0_lb - B_r^ub > P_lower - 2 B_r^ub`, i.e. `P0_lb - P_lower + B_r^ub > 0`,
which holds in particular with the packet's own `P0_lb = P_lower =
p_loc - Sigma0 <= P_0` (union bound over other hits, (I-NEXT)/res packet).
No new input about `P_0` is needed for the algebra; the gain on the family
below comes from evaluating `P_0` exactly.

### 3.2 The worst counter is `r = 0`

**Lemma 3.2 (proved here).** *On `S_k`, with `bound_d` the Lemma 3.1/3.2
upper bound on `P_d` of (I-NEXT) (which does not depend on `r`),
`B_r <= B_0^ub := sum_{d != 0} bound_d` for every `r`, with equality of the
bound at `r = 0`.*

*Proof.* `B_r <= sum_{d in bad(r)} bound_d` by (I-NEXT) Lemmas 3.1-3.2
(`bound_d = min(f(d)-J(0,d), 1/60)` for the 60 dependent shifts,
`bound_d = f(d)(1-p_loc) prod_{u in U(d)}(1-f(u))` over the disjoint chain
otherwise; `1/60` from (I-SINGLE)). The `G` at `p` is the unique `G` in
`S_k`, so `bad(0) = {d != 0}` and the bound at `r = 0` is the full sum; every
other `bad(r) subseteq {d != 0}` gives a smaller partial sum of nonnegative
terms. `[]`

The near bounds use the repaired signed joints: for `min(d, L-d) < 31` with
signed offset `t`, `bound_d = min(f(t) - J(0,t), 1/60)`; far bounds use the
class values `fe[d % 16]` and `chain_len` of (I-NEXT). Both verifiers
compute `Bmax_ub(25) = 0.068331296...` (independent joint methods). Selected
exact values (display floats): `Bmax_ub(40) = 0.099979711...`,
`Bmax_ub(72) = 0.146910236...`, `Bmax_ub(80) = 0.154912491...`.

## 4. General `RES'`: the attempted uniform `P_0` improvement (failed)

Lemma 3.1 holds on all of `RES'`: the margin is at least
`P0_lb - Bmax_ub - 1/10` for any proved `P0_lb <= P_0` on the given `S` and
the packet bounds `B_r^ub` (whose proof uses only disjointness, (I-Z)).
The packet's uniform choice is `P0_lb = p_loc - Sigma0`.

**Attempted improvement (attempted/failed).** Replace the union bound
`P_0 >= p_loc - Sigma0` by excluding hits only at a set `U` of pairwise
disjoint far origins (windows disjoint from each other and from `0`):
`P_0 >= P(hit 0, no hit at U) - sum_{sigma notin U, sigma != 0} J(0,sigma)`
`= p_loc prod_{u in U}(1-f(u)) - (near sum) - p_loc * (far sum outside U)`,
using factorisation on disjoint windows. This was checked against the
`RES'` conditions (Definition 6.1 of the res packet: ARC/SPLITF'/SPLITCLEAN'
failures constrain adjacent runs and split intervals, but impose no bound
on `S_sum`, on `f(sigma)` at far origins, or on triple joints
`J(0,sigma,tau)` for clustered `sigma, tau`). The subtracted far sum is
`p_loc` times a partial sum of `f` that `RES'` does not control, and the
first term `<= p_loc` with equality only for `U = empty` (recovering
`p_loc - Sigma0`); every nonempty disjoint `U` trades a multiplicative loss
`prod(1-f(u))` against removing those `u` from the subtracted sum, and the
trade is favourable only when `sum_{u in U} f(u)` is large compared with
`1 - prod(1-f(u))` uniformly on `RES'`, which the `RES'` hypotheses do not
give (the near/wrapped origins responsible for most of `Sigma0` on the
family are precisely those that cannot enter a disjoint `U`). No uniform
improvement is therefore proved, and none is claimed. The exact trace of
Section 5 is family-specific (it uses the 16-periodicity of `S_k` away from
the defect) and does not extend to general `RES'` either. The general
`RES'` bound remains the packet's, with Lemma 3.1's factor-of-two algebra
improvement available to any future packet that supplies a better uniform
`P0_lb`.

## 5. The exact cyclic trace of `P_0`

### 5.1 The trace formula

Work in `Z` coordinates with the cyclic word `y` of length `L` (the read
rotated as in Section 1; the product law `prod_t K(Z[t], y[t])` is (I-Z)).
Let `W_j` (`j = 0..15`) be the anchor windows and let `A` be their
Aho-Corasick automaton (208 states including the root, verified finite in
verifier `[B]`; the 16 output states are single-pattern states). Scanning
`y` cyclically, an occurrence completing at position `t` with anchor `j` has
origin `t-15+j mod L`. For a marked origin `d`, let `M_d` be the product over
`t = 0..L-1` of the transition matrices that allow a transition iff it
creates no occurrence of origin `!= d` (at step `t`, with
`o = (t-d) mod L`, the allowed nonempty output is `{15-o}` when `o <= 15`,
and none otherwise), with integer weights `57` for a letter equal to `Z[t]`
and `1` otherwise; let `N` be the same product allowing no occurrence at
all. Write `T_d = trace(M_d)`, `W = trace(N)` (products in position order).

**Lemma 5.1 (trace formula; proved here).** *For the family (`L >= 400`),*
`P_d = (T_d - W) / 60^L` *for every `d`, in particular*
`P_0 = (T_0 - W)/60^L`.

*Proof.* Expand a trace as a sum over starting states and letter sequences:
for a fixed cyclic word `y`, its contribution to `T_d` (resp. `W`) is
`weight(y) = prod_t w_t(y[t])` times the number of closed walks of length
`L` in `A` labelled by `y` that respect the allowed outputs of `M_d` (resp.
`N`). The AC state after reading any 16 letters depends only on those 16
letters (the state is the longest pattern-prefix suffix of the text read so
far, of length `<= 16`; after 16 fresh letters every candidate suffix lies
inside them), so `A` synchronises after 16 steps. Hence a closed walk
following `y` cyclically coincides, after the synchronising steps and
therefore at every position of the cycle, with the canonical walk obtained
from the infinite periodic past of `y`; in particular there is at most one
closed walk per word in either product. Now classify `y` by its active
origin set (cyclic occurrences): (i) exactly one origin `d*`: `y` is located
at `d*`; it is aperiodic (a period `< L` would rotate the singleton active
set to a different origin), its canonical walk is allowed in `M_{d*}` and
forbidden in `N` and in every `M_d`, `d != d*`, contributing `weight(y)` to
`T_{d*} - W` and `0` to `T_d - W` otherwise. (ii) no origins: the canonical
walk never outputs, is allowed in both, and contributes `weight(y)` to both
traces (periodic zero-hit words included: synchronisation makes the closed
walk unique, so the contributions cancel exactly). (iii) at least two
origins: the canonical walk has a forbidden completion in both products,
contributing `0` to both. Summing, `T_d - W = sum_{y located at d} weight(y)`,
and `weight(y)/60^L = prod_t K(Z[t], y[t])` is the `Z`-coordinate probability
of `y`. `[]`

This is the subtraction form of the `(AC, offset)` trace reduced in
Section 5 of the next packet (audit PASS there); the offset component is
unnecessary here because the products are position-dependent in absolute
`Z` coordinates and the no-output trace `W` removes exactly the
zero-hit contribution shared by all `T_d`. The formula is validated
independently of the proof in verifier `[C]` (brute-force enumeration of all
observed words on two toy models, `w = 2, L = 6` and `w = 3, L = 9`, binary
alphabet: `(T_d - W)/4^L` equals the enumerated `P_d` for every `d`) and in
verifier `[E]` (direct big-integer traces at `k = 3, 5` for `d = 0`, plus
direct reflection `P_1 = P_47` at `k = 3`).

### 5.2 Period decomposition and CRT evaluation

For `d = 0` the 16 special positions are `t = 0..15` (allowed output
`{15-t}`); the remaining `L-16` positions allow no output. By cyclicity of
the trace (`trace(AB) = trace(BA)`), rotating the product to start at
position `16`,
`T_0 = trace(B_spec Q^{k-1})`, `W = trace(B_no Q^{k-1})`, where `B_spec`
(resp. `B_no`) is the 16-step product over `t = 0..15` with origin-0 outputs
allowed (resp. none, defect letter `Z[0] = G` included), and `Q` is the
no-output product over one defect-free period `t = 16..31` (letters
`A^9 C A^6`). The remaining blocks repeat `Q`: every block `[16b, 16b+15]`
with `b >= 1` equals `[16, 31]` letter by letter (for offset `j >= 1` both
indices are congruent mod `16` and not the defect, so the letters are the
defect-free periodic ones; at offset `0` both are `A`, the unique `G` being
`Z[0]`); verifier `[B]` checks all 79 blocks at `k = 80`.

*Repair note (2026-12-16, independent audit R-TRA-1).* The earlier sentence
"`Z[t+16] = Z[t]` for `t >= 1`" is literally false at `t = L-16`
(`Z[L] = Z[0] = G` while `Z[L-16] = A`); the block equality used here holds
by the letter-by-letter argument above. The trace and all its values are
unchanged.

Let `D_k = T_0 - W` (integer, `0 <= D_k <= 208 * 60^{16k}` since every
diagonal entry of either product is at most its row sum `<= 60^{16k}`), so
`P_0(k) = D_k / 60^{16k}`. `D_k` is evaluated exactly by CRT: for primes
`p < 6 x 10^6`, `B_spec`, `B_no`, `Q` and the powers `Q^m` are computed
modulo `p` by float64 matmuls; every partial sum is an integer
`< 208 * 5999993^2 = 7.49 x 10^15 < 2^53`, hence represented exactly in
float64 under any summation order, and converted to `int64` before reduction
mod `p` (verifier `[D]` validates this against Python integer matmuls on
seeded small matrices, and primality of every modulus by trial division).
For `k = 80` the product of the 337 primes exceeds the a priori bound
`208 * 60^{1280}` (7588 bits against 7569 bits), and each `k` uses the
shortest prefix exceeding `208 * 60^{16k}`; the reconstructed `D_k` is
checked to lie in the a priori range. `trace(B Q^m) mod p` is computed as
`sum_ij B[i,j] Q^m[j,i] mod p` in `int64` (the sum is at most
`208^2 * (6 x 10^6)^2 = 1.56 x 10^18 < 2^63`).

Selected exact values (verifier `[D]`; decimals are displays):

| `k` | `P_0(k)` | `Bmax_ub(k)` | `Psi_lb(k)` |
|---|---|---|---|
| 25 | 0.548783258 | 0.068331296 | +0.380451961 |
| 40 | 0.444253464 | 0.099979711 | +0.244273753 |
| 46 | 0.408246820 | 0.110835888 | +0.197410932 |
| 47 | 0.402536076 | 0.113252741 | +0.189283335 |
| 72 | 0.283044524 | 0.146910236 | +0.036134288 |
| 73 | 0.279085167 | 0.148935305 | +0.030149862 |
| 74 | 0.275181195 | 0.149033545 | +0.026147651 |
| 75 | 0.271331834 | 0.151031250 | +0.020300584 |
| 76 | 0.267536320 | 0.151073791 | +0.016462528 |
| 80 | 0.252877821 | 0.154912491 | -0.002034670 |

The verifier prints the full table `25..80`.

*Repair note (2026-12-16, independent audit R-TRA-2).* The `Psi_lb(25)` cell
was a transcription error, corrected from `+0.380451962` to `+0.380451961`
(the exact value is `0.380451961...`; the packet verifier prints
`+0.380451961`).

Monte Carlo (evidence only,
verifier `[H]`, `N = 4000`, seed `12345`, labelled not used): located
fraction `~0.6022`, `P_0 ~0.5477` against exact `0.548783...` at `k = 25`.

## 6. The extended certified range and where the bound stops

**Theorem 6.1 (proved here modulo (I-VOTE), (I-YARD), (I-NEXT)).** *Let
`Psi_lb(k) = P_0(k) - Bmax_ub(k) - 1/10` with `P_0(k)` exact (Theorem 5.1)
and `Bmax_ub(k)` as in Lemma 3.2. Then:*

1. *for every `25 <= k <= 72` and every `u >= 3`, slice `(P-sound)` holds
   on `S_k` at `n = 4L(u+2)` with `C_0 <= 6 x 10^8`;*
2. *at `k = 73` the union condition at `Psi_lb` holds exactly for `u >= 4`;
   at `k = 74` exactly for `u >= 7`; at `k = 75` exactly for `u >= 25`; slice
   `(P-sound)` holds there for those `u` (and the same `C_0` conversion);*
3. *at `76 <= k <= 79`, `Psi_lb(k) > 0` but `A(k) = 2L Psi_lb(k)^2 < ln 2`,
   so the union condition at `Psi_lb` fails for every `u >= 0`; at `k = 80`,
   `Psi_lb(k) < 0`. This bound certifies nothing at `k >= 76` (unevaluated
   for `k > 80`).*

*Proof.* By Lemma 3.1 + Lemma 3.2, every counter has margin at least
`Psi_lb(k)`; (I-VOTE) reduces slice `(P-sound)` to `Psi_lb(k) > 0` plus
`2L(u+2) Psi_lb^2 >= ln L + (u+3) ln 2`, with the `C_0` conversion from
(I-YARD) as in the audited Corollary 2.3. The verifier `[G]` checks, with
rigorous rational brackets for `ln 2` and `ln(16k)` (atanh series, width
`< 10^-20`): item 1, the condition at `u = 3` with upper log bounds and
`A(k) > ln 2` (upper bracket) for each `25 <= k <= 72`, hence for every
`u >= 3` (the difference of the two sides increases with slope
`A - ln 2 > 0`); item 2, holds at the stated threshold (upper bounds), fails
one below (lower bounds), and `A(k) > ln 2`, hence exactly for `u` at or
above the threshold; item 3, `Psi_lb(k) > 0` for `k <= 79`,
`Psi_lb(80) < 0`, and for `76 <= k <= 79`: `A(k) < ln 2` (lower bracket) and
`ln L + 3 ln 2 - 2A(k) > 0` (lower bounds), so by the `u`-form
`(u(A - ln 2) >= ln L + 3 ln 2 - 2A`, Lemma 2.1 of (I-NEXT) applied at
`Psi_lb`) the condition fails for every `u >= 0`. `[]`

**Remark 6.2.** The gain over the packet bounds is entirely the exact
`P_0`: the packet lower bound `p_loc - Sigma0` decays linearly
(`p_loc T = 0.010780...` per unit `k`) and is useless past `k ~ 65`, while
exact `P_0(k)` decays geometrically (ratio `~0.986` per period, the dominant
eigenvalue of the normalised no-output period product) and stays above
`0.25` through `k = 80`. The stop at `k = 76` is a union-bound stop
(`A < ln 2`), not a margin stop (`Psi_lb(76) = 0.016462528... > 0`): the
Hoeffding union certificate needs `2L Psi_lb^2 > ln 2`, and `Psi_lb` falls
below `sqrt(ln 2 / (2L))` while still positive. A sharper concentration
inequality or a bound using the true margin `P - 2B_r` (not `Psi_lb`) could
in principle go further; neither is proved here. Combined with the plain
`Phi` certificate (I-NEXT) the family range on record is now `25..72` for
every `u >= 3`, plus `73 (u >= 4)`, `74 (u >= 7)`, `75 (u >= 25)`.

## 7. What is not proved

* The exact located mass `P` and true `B_r` of `S_k` for any `k` (only
  `P_0` exactly, `25 <= k <= 80`, and upper bounds on `B_r`).
* Slice `(P-sound)` on `S_k` for `k >= 76` by this bound (exact stop
  identified above), for `k > 80` by any bound evaluated here, and the gate
  `{P <= 1/3}` for any `k` of the family.
* Any uniform improvement of `P0_lb` on general `RES'` (attempted, failed,
  Section 4); the universal vote bound on `RES'`; `(P-complete)` on
  `U \ E_16`; `B > L`; composition into `X10'`.

No general lower bound is claimed and no milestone is completed.

## 8. Gap-map update

*Gap-map update made by this packet:* a progress paragraph under O5 in
[m2-gap-map-506.md](m2-gap-map-506.md). The O5 label is unchanged (OPEN).

## 9. Finite verifiers

`python3 docs/research/verify_506_x10_o5_trace.py` (exact `Fraction` and
integer arithmetic in every decision; numpy only for the exact float64
modular matmuls of Section 5.2; rigorous atanh brackets for every logarithm;
seeded Monte Carlo in `[H]` labelled evidence only):

* `[A]` near joints cyclically with exact reflection symmetry
  `J(0,s) = J(0,L-s)`, `f(s) = f(L-s)` (`1 <= s <= 30`), `k`-independence
  spot checks, far factorisation;
* `[B]` 16 distinct anchor windows, 208 AC nodes, 16 singleton output
  states, identical defect-free period blocks at `k = 80`;
* `[C]` trace formula `(T_d - W)/4^L = P_d` against brute-force enumeration
  on toy models (`w = 2`, `L = 6` and `w = 3`, `L = 9`, every `d`);
* `[D]` float64 modular matmul exactness vs Python integers; modulus
  primality; CRT reconstruction of `D_k` in the a priori range for
  `k = 2..8` and `25..80`; brackets for `P_0(25), P_0(72), P_0(80)`;
* `[E]` direct big-integer traces equal CRT numerators at `k = 3, 5`
  (`d = 0`), direct reflection at `k = 3`;
* `[F]` `Bmax_ub` profile, `Bmax_ub(25)` bracket, brute-force maximum over
  `r` at `k = 25, 26` equals the `r = 0` value;
* `[G]` `Psi_lb(k) > 0` exactly for `25 <= k <= 79` (in the evaluated
  range), union thresholds `72` (all `u >= 3`), `73/74/75` (`4/7/25`),
  `A < ln 2` stop at `76..79`;
* `[H]` seeded Monte Carlo at `k = 25` (evidence only);
* `[I]` note text and gap map (O5 OPEN, repair present).

`python3 docs/research/verify_506_x10_o5_next.py` (repaired): 253 checks,
including the reflection checks and union-at-`Psi` range `25..40`.

## 10. Honesty

**Proved here (from the literal read law and the labelled audited
imports):** Lemma 3.1 (margin algebra), Lemma 3.2 (worst counter `r = 0` on
the family), Lemma 5.1 (trace formula), Theorem 6.1 items 1-3 modulo the
exact finite checks (the `P_0` values, `Bmax_ub` values, and log-bracket
checks). The general-`RES'` margin form of Lemma 3.1 is proved; no uniform
`P_0` improvement on `RES'` is proved (Section 4).

**Verified finite (exact, bounded):** the repaired packet constants and
range `25..40`; the exact rationals `P_0(k)`, `Bmax_ub(k)`, `Psi_lb(k)` for
`25 <= k <= 80`; the union thresholds `4/7/25` at `k = 73/74/75` and the
`A < ln 2` stop at `76..79`; `Psi_lb(80) < 0`; toy-model and small-`k` direct
trace validations. These are exact computations; the all-`u` statements are
the arguments above.

**Repair:** R-TR-1 (Section 2) applied to
`verify_506_x10_o5_next.py` on this branch.

**Repairs by the independent audit (2026-12-16):** R-TRA-1 (the
block-repetition justification of Section 5.2 is narrowed to the true
letter-by-letter statement), R-TRA-2 (the `Psi_lb(25)` table cell). See
[x10-o5-trace-506-review.md](x10-o5-trace-506-review.md).

**Attempted/failed:** a uniform clustered-hit improvement of `P0_lb` on
general `RES'` (Section 4); no claim.

**Imported audited:** the statements of the Section 1 table at their scopes.

**Open:** the exact `P` and `B_r` of the family; the family for `k >= 76`;
the gate; the universal vote bound on `RES'`; `(P-complete)` on `U \ E_16`;
`B > L`; composition into `X10'`. No general lower bound is claimed and no
milestone is completed.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O5 (majority/vote route): (1) repair the packet verifier's joint
  block so wrapped near joints are exact and reflection-checked, confirming
  the corrected constants and range `25..40`; (2) evaluate the exact cyclic
  trace (CRT modular arithmetic with a stated reconstruction bound) to
  extend the certified periodic-defect range beyond `k = 40` as far as it
  honestly goes, or show exactly where and why it stops; (3) attempt a
  `B_r` bound for general `S in RES'` exploiting clustered hits.
- **Result.** (1) Done: cyclic signed-offset joints, exact reflection
  `J(0,s) = J(0,L-s)`, union at `Psi`; constants and range `25..40`
  confirmed (253 checks). (2) Done with exact arithmetic: `P_0(k)` exact
  for `25 <= k <= 80` (CRT, 337 primes, a priori bound `208 * 60^L`); with the
  margin identity `P - 2B_r >= P_0 - B_r` the certified range is `25..72`
  for every `u >= 3`, `73` for `u >= 4`, `74` for `u >= 7`, `75` for
  `u >= 25`; the bound stops at `76` (`A = 2L Psi_lb^2 < ln 2`, every `u`
  impossible for this bound) with `Psi_lb` still positive, and
  `Psi_lb(80) < 0`; unevaluated for `k > 80`. (3) Lemma 3.1 proved in
  general; uniform `P_0` improvement on `RES'` attempted and failed (no
  claim). O5 stays OPEN; no other leaf upgraded.
- **Epistemic class.** Analytical research note with exact finite
  verification: proved statements on a named sub-family modulo audited
  imports, exact rational values on a finite range, one verifier repair,
  one explicitly failed general attempt; unaudited, not Lean-checked, no
  milestone completion, no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; Definition P/V; the Section 1 imports at their
  scopes.
- **Evidence.** Sections 2-6; `verify_506_x10_o5_trace.py` (434 checks,
  0 failed, ~96 s single-threaded; `[H]` Monte Carlo evidence only);
  `verify_506_x10_o5_next.py` repaired (253 checks, 0 failed).
- **Failed approaches.** The packet's non-cyclic joint scan (boundary loss,
  repaired); imposing the union condition at `Phi` (repaired to `Psi`); the
  uniform disjoint-origin exclusion for `P0_lb` on general `RES'`
  (Section 4); a `k`-independent exact `P` (only `P_0` traces are evaluated;
  `P = sum_d P_d` would need all `d`).
- **Recommended next packet.** Independent audit of this note and of the
  R-TR-1 repair; then either (a) exact traces for the remaining `P_d`
  classes on the family to evaluate the true margin `2P_0 - P - 1/10` past
  `k = 75`, or (b) a sharper concentration step replacing the Hoeffding
  union bound at small `Psi_lb`, or (c) a uniform `P_0` lower bound on
  `RES'` using triple-joint/cluster information beyond `Sigma0`.
- **Branch and commit.** `research/506-s50-o5trace-20261216`, based on
  `origin/optimal-noisy` with the audited O5 next packet merged; signed
  commits per `AGENTS.md`, pushed to `origin` by the ssh URL.
