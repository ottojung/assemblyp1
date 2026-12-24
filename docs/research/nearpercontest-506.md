# Near-periodic close-pair contests at `B = L`: log-truncated likelihoods, coset profiles, and the remaining obstruction (#506, exactly `epsilon = 1/20`)

Status: **research note, proved here (elementary identities, cost bounds, and
budget calculations); not independently audited, not Lean-checked.**  Session 51,
2026-12-24, branch `research/506-s51-nearpercontest-20261224`, based on
`origin/optimal-noisy` at `90b44028` (`origin/optimal-noisy`, 2026-12-24).  It
addresses the open near-periodic close-pair contest of
[tournament-bl-sep-506.md](tournament-bl-sep-506.md) §4 and
[tournament-bl-logsep-506.md](tournament-bl-logsep-506.md) §5 at `B = L`
(`h = L`).  No leaf label is changed and milestone 2 is not claimed.  Scope
lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Plain-words summary

At `B = L` every read is one noisy full rotation of the genome.  The
pairwise-likelihood test compares which of two candidate words explains the
reads better.  The previous `B = L` notes left two gaps for the close
log-near-periodic remainder: computing the profile of rotation match counts was
only `O(L log L)` per read, and turning that profile into an exact likelihood
needed big integers.  This note removes the big-integer bottleneck: the
log-likelihood of one read can be computed to the accuracy needed by the
tournament's rounded test from the top `O(log(nL))` match-count levels, which
fit in `O(1)` machine words.  The remaining cost is only the profile.  For a
candidate that repeats itself after a shift with `D` exceptions, the full
profile is computable in `O(L (g0 + D))` word operations per read
(`g0 = gcd(shift, L)`), by walking cosets and updating only the `D` changed
positions.  For the non-`SEP*` remainder this gives `O(L (g0 + ln L))` per read,
which is `O(L log L)` when `g0` is small but `Theta(L^2)` for near-squares.
The note also records the cheap `n/L`-read rounded phase at `B = L`: it costs
`O(nL)` per pair and already settles every same-length pair when
`L <= 710` (and more generally every pair with Bhattacharyya distance at least
about `2.8 x 10^-6`).  The exact `O(nL)` worst-case contest for all large-`L`
close log-near-periodic near-twin pairs remains open; the obstruction is
profile computation, not log extraction.

## 1. Setting

Fix `L >= 2`, `B = L = h`, alphabet `Sigma = {A,C,G,T}`, and exactly
`epsilon = 1/20`.  A candidate is a circular word `g in Sigma^L` (a rotation
class representative).  A read is `Y in Sigma^L`: under truth `S`, pick
`phi in Z_L` uniformly and apply the substitution channel `K` independently,
`K(a,a)=19/20`, `K(a,b)=1/60` for `a != b`.

For a rotation `theta in Z_L` write `M_theta(Y,g) = |{j in Z_L : Y_j = g_{j+theta}}|`,
`M*(Y,g) = max_theta M_theta(Y,g)`, and
`r_k(Y,g) = |{theta : M_theta(Y,g) = M*(Y,g) - k}|`.
As in [x10-fastlr-506.md](x10-fastlr-506.md) (repaired, R-FLR-1..10, PASS),
`P_g(Y) = (1/L)(1/60)^L S_g(Y)` and
`S_g(Y) = sum_{theta=0}^{L-1} 57^{M_theta(Y,g)} = 57^{M*} T(Y,g)`,
`T(Y,g) = sum_{k>=0} r_k(Y,g) 57^{-k} in [1,L]`.
The pairwise log-likelihood sum is
`Lambda(g,g') = sum_{r=1}^{n_2} log(P_g(Y_r) / P_{g'}(Y_r))`.

The non-`SEP*` remainder ([tournament-bl-logsep-506.md](tournament-bl-logsep-506.md),
PASS R-LS-1..8) is the set of distinct-rotation-class pairs with
`beta(g,g') = sum_theta f^{mm(rot_theta g',g)} > 0.40`,
`f = (sqrt(57)+1)/30`.  Lemma S gives, for such a pair,
`d(g,g') < ln(L/0.40)/1.255` and both words have a non-zero shift `s` with
`D_w(s) = mm(w, rot_s w) < tau_*(L) = ceil((ln(2.5L)+ln(8.7L))/1.255)`.

The tournament uses `n_2 >= n/2` second-half reads, `k <= 16` candidates,
`t = log2(1/delta) >= 3`, and the promise `n >= C N* >= C * 10^-8 * L * (t+ln L)`
(`X5(4)`, PROVED-AUDITED, E07 of [m2-gap-map-506.md](m2-gap-map-506.md)).
The TC-compatible two-sided form is
`Pr_g[phi=0]+Pr_{g'}[phi=1] <= C' sum_y min(P_g^m(y),P_{g'}^m(y))` at
`m = n/C''` reads ([tournament-composition-506.md](tournament-composition-506.md)
§4.4, R-TC-6).

## 2. Log-truncated likelihood extraction from a profile

This section removes the big-integer evaluation bottleneck recorded in
[x10-fastlr-506.md](x10-fastlr-506.md) Proposition 1 for the rounded-likelihood
route of [tournament-bgl-506.md](tournament-bgl-506.md) Lemma R.

**Lemma L (top-level truncation).** [proved]  Let `m >= 1`, `L >= 2`, and
`K = ceil(log_57(16 m L^2))`.  For any profile `M_0,...,M_{L-1} in {0,...,L}`,
let `M* = max_theta M_theta`, `r_k = |{theta:M_theta=M*-k}|`, and
`T_K = sum_{k=0}^{K} r_k 57^{-k}`.  Then
`0 <= ln T(Y,g) - ln T_K <= 1/(16 m L)`.
Moreover `N_K := 57^K T_K = sum_{k=0}^{K} r_k 57^{K-k}` is a non-negative
integer with `N_K <= L * 57^K <= 16 m L^3`, so `N_K` has bit length
`O(log(mL))` and fits in `O(1)` words of the `Theta(log(nL+2))`-bit word-RAM
model when `m <= n`.

*Proof.*  By definition of $K$, $57^K >= 16 m L^2$, hence
$T-T_K = sum_{k>K} r_k 57^{-k} <= L * 57^{-(K+1)} <= L/(57 * 16 m L^2) = 1/(912 m L) <= 1/(16 m L)$.
Since $T_K >= r_0 >= 1$, $ln T - ln T_K = ln(1+(T-T_K)/T_K) <= (T-T_K)/T_K <= 1/(16 m L)$.
The integer bound is $N_K <= 57^K sum_k r_k <= L 57^K$.  Also
$K <= 1 + log_57(16 m L^2)$, so $57^K <= 57 * 16 m L^2$ and
$N_K <= 912 m L^3$, which has bit length $O(log(mL))$.  ∎

**Proposition LT (rounded log-likelihood from a profile).** [proved, cost
bound]  Fix `m <= n_2` reads and assume a fixed-point log table for
`ln(1+a2^{-s})` (`s = ceil((1/2)log2(nL))`) as in Lemma R of
[tournament-bgl-506.md](tournament-bgl-506.md) (one-time `o(nL)` preprocessing,
as there).  Given the profile `(M_theta(Y,g))_{theta=0}^{L-1}` of one read,
one can compute a value `l^(g,Y)` with
`|l^(g,Y) - ln q_g(Y)| <= 1/(8mL)` in `O(L + log(nL))` word operations, using
`O(1)`-word integer/fixed-point arithmetic.  Consequently, for a pair `(g,g')`,
`Lambda^(g,g') := sum_{r=1}^{m} (l^(g,Y_r) - l^(g',Y_r))` satisfies
`|Lambda^ - Lambda| <= 1` and is exactly antisymmetric, and is computable in
`O(m (P(L) + L))` word operations once both profiles are available, where
`P(L)` is the per-read cost of producing one profile.

*Proof.*  From the profile compute `M*` and `r_0,...,r_K` in one `O(L)` pass
(`K+1 = O(log(nL))` counters).  Form `N_K` by the integer recurrence
`N_K = r_0*57^K + ... + r_K*57^0` in `O(K)` `O(1)`-word operations.  Compute
`ln q_g(Y) = -ln L - L ln 60 + M* ln 57 + ln(N_K) - K ln 57 = -ln L - L ln 60 + (M*-K) ln 57 + ln(N_K)`
by evaluating the four terms `ln L`, `L*ln 60`, `(M*-K)*ln 57`, and `ln(N_K)`
(each as an integer-coefficient multiple of a base logarithm, or as a direct
fixed-point value) to absolute accuracy `1/(64 m L)` each; this needs
`O(log(mL))`-bit fixed point (`O(1)` words), since the integer coefficients
have magnitude at most `L` (`O(1)` operations after the log table / range
reduction, as in Lemma R of tournament-bgl-506.md, R-BG-2).  The
log-truncation error is `<= 1/(16 m L)` by Lemma L and the fixed-point/log
evaluation error is `<= 4/(64 m L) = 1/(16 m L)`, so the total is
`<= 1/(8 m L)`.  Summing $m$ reads gives
$|Lambda^-Lambda| <= \sum_{r=1}^{m} (1/(8mL) + 1/(8mL)) = 1/(4L) <= 1/8 <= 1$.
Antisymmetry holds because the same `l^` is used for a word regardless of the
opponent.  ∎

**Corollary LT-TC (TC compatibility).** [proved]  The test
`phi(Y^m)=1[Lambda^(g,g')>0]` (tie to `g'`) satisfies
`Pr_g[phi=0] + Pr_{g'}[phi=1] <= 2e * sum_y min(P_g^m(y),P_{g'}^m(y))`.
It is therefore admissible in Theorem TC / §4.4 with `C'=2e`, `C''=1` (using
the second-half `m=n_2` reads).

*Proof.*  `phi=0` implies `Lambda(g,g') <= 1`, hence
`Pr_g[Lambda<=1] = sum_{y:P_g^m(y) <= e P_{g'}^m(y)} P_g^m(y) <= e sum_y min(P_g^m,P_{g'}^m)`.
Symmetrically `phi=1` implies `Lambda(g',g) < 1` under `g'`, giving the same
bound with roles swapped (the same calculation as Theorem T of
[near-twin-narrow-506.md](near-twin-narrow-506.md), R-NT-4).  ∎

*Remark (what this removes, and what it does not).*  Lemma R of
tournament-bgl-506.md computes the same rounded log-likelihood by evaluating
`sum_phi 57^{-(mm-M)}` as a value whose magnitude is controlled but whose exact
rational representation can have `Theta(L)`-bit denominators; it therefore
charges `O(m (|g|+|g'|) L)` and is used there on `m'=floor(n_2/B)` reads.
Proposition LT keeps the same `1/(8mL)` accuracy target but extracts the log
from `M*` and the top `K=O(log(mL))` levels, so the arithmetic after the profile
is `O(L+log(nL))` per read, not big-integer in `L`.  The remaining cost is the
profile `P(L)`.  This does **not** make the exact sign of `Lambda` cheap: exact
sign is a different target (Proposition 1 of x10-fastlr).  It does make the
rounded TC-compatible test cheap whenever the profile is cheap.

## 3. Coset profile for a near-periodic candidate

This makes hint (a) precise.  It is the profile-computation side; Proposition LT
supplies the log extraction.

Fix a candidate `g in Sigma^L` and a non-zero shift `s in Z_L` with
`D = D_g(s) = mm(g, rot_s g)`.  Let `Def(g,s) = {i in Z_L : g_i != g_{i+s}}`,
`|Def(g,s)|=D`, `g0 = gcd(s,L)`, and `L' = L/g0`.

**Lemma CP (coset difference identity).** [proved]  For every read `Y` and
every `phi in Z_L`,
`Delta_phi(Y,g;s) := M_{phi+s}(Y,g) - M_phi(Y,g)
 = sum_{i in Def(g,s)} (1[Y_{i-phi} == g_{i+s}] - 1[Y_{i-phi} == g_i])`.
In particular `Delta_phi` depends only on the `D` read symbols
`{Y_{i-phi} : i in Def(g,s)}` and is computable in `O(D)` word operations given
direct access to `Y,g,Def(g,s)`.

*Proof.*  `M_{phi+s}(Y,g)-M_phi(Y,g) = sum_{j in Z_L} (1[Y_j==g_{j+phi+s}] - 1[Y_j==g_{j+phi}])`.
The summand is zero unless `g_{j+phi+s} != g_{j+phi}`, i.e. `i := j+phi mod L`
lies in `Def(g,s)`.  Reindexing by `j = i-phi mod L` gives the formula.  Each
term is in `{-1,0,1}`.  ∎

**Proposition CP (profile by coset walk).** [proved, algorithmic]  Let
`g,s,D,g0,L'` be as above.  The full profile `(M_phi(Y,g))_{phi=0}^{L-1}` is
computable in `O(L (g0 + D))` word operations per read, using `O(L)` words of
workspace.

*Proof.*  Decompose `Z_L` into the `g0` cosets
`C_r = {r + k s mod L : k = 0,...,L'-1}`, `r=0,...,g0-1`, which partition `Z_L`
because `g0=gcd(s,L)`.  For each coset, compute the base value
`M_r(Y,g) = sum_{j=0}^{L-1} 1[Y_j==g_{j+r}]` directly in `O(L)`.  Then walk
`k=1,...,L'-1` by
`M_{r+k*s} = M_{r+(k-1)*s} + Delta_{r+(k-1)*s}(Y,g;s)`,
where each `Delta` costs `O(D)` by Lemma CP.  The coset cost is `O(L + L' D)`;
over `g0` cosets this is `O(g0 L + g0 L' D) = O(L(g0 + D))`.  The workspace is
the output array of `L` values plus the `D`-element defect list.  ∎

**Corollary CP-NP (non-`SEP*` candidates).** [proved, conditional on a
near-period shift]  If `g` has a non-zero shift `s` with `D_g(s) <= tau_*(L)`,
then its profile is computable in `O(L (g0 + tau_*(L))) = O(L (g0 + ln L))` word
operations per read.  If moreover `g0 = gcd(s,L) = O(ln L)` (in particular when
the near-period shift is coprime to `L`), this is `O(L log L)`.  If instead the
witness shift has large `g0` (the near-square/balanced-repetition regime,
e.g. `s=L/2`, `g0=L/2`), the bound is `Theta(L^2)$ in the worst case, no better
than the direct profile.

*Proof.*  Immediate from Proposition CP and `tau_*(L) = O(ln L)`.  The
near-square obstruction is the same one recorded in
[tournament-bl-logsep-506.md](tournament-bl-logsep-506.md) §5 / R-LS-6.  ∎

*Remark (finding the shift).*  A shift `s` minimizing `D_g(s)` (or certifying
that `min_{s!=0} D_g(s) <= tau_*(L)`) can be found in `O(L log L)` word
operations by the same cyclic-convolution profile applied to the autocorrelation
`D_g(s)=L-M_s(g,g)` (Lemma 2 of x10-fastlr, with both arguments equal to `g`),
or in `O(L * tau_*(L))$ by early abort.  This is preprocessing per candidate,
not per read.

*Remark (relation to hint b).*  The difference vector `Delta_phi` is a sum of
`D` shifted `{ -1,0,1}`-valued contributions (Lemma CP).  A bit-sliced/word-
packed evaluation of all `L` values of such a sum can reduce the word-operation
count below `D L` by a factor of about `w/log D` for `w`-bit words; with
`w = Theta(log(nL))` and $D=O(ln L)$ this gives
`O(L * D * log D / w) = O(L log log L)$ word operations per read, still short
of $O(L)$.  This note does not formalize that bit-sliced variant; the proved
bound used below is Proposition CP.

## 4. The cheap B=L rounded phase (all same-length pairs)

This makes hint (c) precise.  It is the B=L specialization of the cheap phase of
`TOUR2_B` ([tournament-bgl-506.md](tournament-bgl-506.md), PASS R-BG-1..10),
using `X5(4)` instead of `X5(2)`.

For a pair $(S,g)$ of distinct rotation classes in $C_L$, Lemma S of
[near-twin-narrow-506.md](near-twin-narrow-506.md) (PASS R-NT-1..9) gives
`D_B(q_S,q_g) >= lambda^2 / (2 L^2) = (98/225) / L^2 >= 0.435555/L^2`.

**Proposition BL (B=L cheap phase).** [proved]  Let $B=L$, $k<=16$,
$0<delta<=1/8$, $t=log2(1/delta)>=3$, $delta''=delta/(8e k)$,
$eta=ln(1/delta'')$, $m'=floor(n_2/L)$, and assume
$n >= C N*(L,L,delta)$ with $C>=3*10^14$ and $X5(4)$
(`N*(L,L,delta) >= 10^-8 * L * (t+ln L)$).  On the first $m'$ second-half reads
compute $Lambda^(S,g)$ by Lemma R / Proposition LT (accuracy $1$).  Then:

1. *Budget.* $m' >= 1.5*10^6 * (t+ln L) - 1$.
2. *Threshold.* $1.5*eta + 0.5 <= 4.14 * t$ for $3<=t$, $k<=16$.
3. *Soundness of strong beating.* For every fixed pair $(S,g)$, $g$ not a
   rotation of $S$,
   `Pr_S[Lambda^(g,S) >= eta] <= e*delta''$ and
   $Pr_S[Lambda^(S,g) <= eta] <= e^{(eta+1)/2} e^{-m' D_B(q_S,q_g)}`.
4. *Uniform same-length decision by the B=L budget.*  Under the promise, the
   right-hand side in (3) is $<=delta''$ whenever
   $D_B(q_S,q_g) >= 4.14*t/(1.5*10^6*(t+ln L)-1)$, hence in particular whenever
   $D_B(q_S,q_g) >= 2.76*10^-6$.
5. *Consequence of Lemma S.*  Since $D_B(q_S,q_g) >= 0.435555/L^2$, condition
   (4) holds whenever $L^2 <= 157874*(1+ln L/t)$ (sufficient).  At the worst
   case $t=3$ this holds up to $L=709$ (the exact crossover, checked by the
   verifier); for larger $t$ the threshold increases.  In particular all
   same-length pairs are settled by the $n/L$-read cheap phase for every
   $L <= 709$ and all $0<delta<=1/8$.

*Proof.*  (1) $n_2>=n/2 >= C*N*/2 >= 1.5*10^6 * L * (t+ln L)$, so
$m' >= n_2/L-1 >= 1.5*10^6*(t+ln L)-1$.
(2) $eta = ln(8e*k) + t ln 2 <= ln(128e) + 0.69315*t <= 5.852 + 0.69315*t$, so
$1.5*eta+0.5 <= 9.278 + 1.03973*t <= 4.14*t$ for $t>=3$ (at $t=3,k=16$ the value is $<12.398$).
(3) The first inequality is Markov: $Pr_S[Lambda(g,S) >= eta-1] <= e^{-(eta-1)}
<= e*delta''$, and $Lambda^>=eta$ implies $Lambda>=eta-1$.  The second is
Bhattacharyya--Chernoff: $Pr_S[Lambda(S,g) <= eta+1] <= e^{(eta+1)/2}
BC(q_S,q_g)^{m'}$, and $Lambda^<=eta$ implies $Lambda<=eta+1$.
(4) By (1)-(3) it is enough that $m' D_B >= 1.5*eta+0.5$, which is implied by
$(1.5*10^6*(t+ln L)-1)D_B >= 4.14*t$.
(5) Substitute $D_B>=0.435555/L^2$: need
$0.435555/L^2 >= 4.14*t/(1.5*10^6*(t+ln L)-1)$, i.e.
$L^2 <= 0.435555*(1.5*10^6*(t+ln L)-1)/(4.14*t)$; a sufficient condition is
$L^2 <= 157874*(1+ln L/t)$.  The verifier computes the exact crossover.  ∎

*Remark (cost and scope).*  Direct evaluation of $q_g(Y)$ is $O(L^2)$ per read
(all $L$ rotations, each by a length-$L$ comparison), so $m'$ reads cost
$O(m' L^2)=O(nL)$ per candidate.  This is worst-case $O(nL)$ and uses only
$X5(4)$ and Lemma S.  It settles every same-length pair in the regime of (5)
and every pair whose $D_B$ is above the absolute threshold in (4), including
all same-length pairs for moderate $L$.  It does **not** settle all large-$L$
same-length near-twins under the $m'=n_2/L$ read budget.

*Remark (using all reads).*  If the profile/log-likelihood were available at
$O(L)$ per read, one could use all $n_2$ reads at cost $O(nL)$, giving
threshold $D_B >= 4.13*t/(1.5*10^6*L*(t+ln L)-1)$, which is below $0.435555/L^2$
for all $L <= 6*10^5$ at $t=3$ (and larger for larger $t$).  Thus the
$O(L)$-profile question is the only obstacle to an all-pairs $B=L$ rounded test
under the $X5(4)$ budget; the read budget itself is ample up to very large $L$.

## 5. Synthesis for the non-SEP* close near-periodic remainder

Let $(g,g')$ be a non-`SEP*` pair in $C_L$ (distinct rotation classes,
`beta(g,g')>0.40`).  By Lemma S of tournament-bl-logsep-506.md,
$d(g,g') < ln(L/0.40)/1.255$ and there are non-zero shifts $s,s'$ with
$D_g(s) < tau_*(L)$, $D_{g'}(s') < tau_*(L)$.

**Covered cases (proved, TC-compatible).**

1. **All $L <= 709$ (worst-case $t=3$), all non-`SEP*` same-length pairs.**
   The $B=L$ cheap phase (Proposition BL) on $m'=floor(n_2/L)$ reads costs
   $O(m' L^2)=O(nL)$ per pair and gives a TC-compatible two-sided test
   (Corollary LT-TC).  Lemma S of near-twin-narrow gives
   $D_B(q_g,q_{g'}) >= 0.435555/L^2$, which is above the budget threshold in
   this range.  (Larger $t$ extends the range; the verifier prints the exact
   crossover.)

2. **All $L$ such that the budget threshold is met, i.e.
   $D_B(q_g,q_{g'}) >= 4.14*t/(1.5*10^6*(t+ln L)-1)$.**
   Same $O(nL)$ cheap phase.  This is a per-pair condition; it holds whenever
   the pair is not an extreme near-twin.

3. **All non-`SEP*` pairs whose two near-period shifts have small coset
   count, at $O(n L (g0 + g0' + ln L))$ per contest.**
   Compute profiles of $g,g'$ by Proposition CP in
   $O(L(g0+D_g(s))) + O(L(g0'+D_{g'}(s'))) = O(L(g0+g0'+ln L))$ per read.
   Extract rounded log-likelihoods by Proposition LT in $O(L+log(nL))$ per read.
   Use all $n_2$ reads: total $O(n L (g0+g0'+ln L))$ word operations, test
   `Lambda^ > 0` is TC-compatible by Corollary LT-TC.  In particular this is
   $O(n L log L)$ when $g0,g0' = O(ln L)$ (e.g. coprime near-period shifts).

4. **All pairs at $B=L$, by the FFT profile, at $O(n L log L)$ per contest.**
   The profile is computable in $O(L log L)$ word operations per read for any
   candidate (Proposition 1 of x10-fastlr, profile stage).  Proposition LT turns
   this into a TC-compatible rounded log-likelihood contest in $O(n L log L)$
   word operations, removing the big-integer $S_g(Y)$ accumulation / product
   comparison bottleneck identified in x10-fastlr Proposition 1.  This covers
   the whole non-`SEP*` remainder, but with a $\log L$ factor.

**Not covered (open).**

5. **The $O(nL)$ worst case for large-$L$ same-length near-twins with
   $D_B(q_g,q_{g'})$ below the $n/L$-read budget threshold.**  By Lemma S this
   requires $L > 709$ at $t=3$ (and larger for larger $t$).  The available
   read budget $n_2$ is itself ample up to $L$ of order $6*10^5$ at $t=3$
   (Remark after Proposition BL), so the obstruction is profile/log evaluation
   cost, not statistical power.
6. **Large-gcd near-period shifts.**  When the only small-defect shift has
   $g0=gcd(s,L)$ large (near-squares $g0=L/2$), Proposition CP costs
   $\Theta(L^2)$ per read; FFT still gives $O(L log L)$ but not $O(nL)$.

## 6. Precise obstruction and minimal remaining subcase

**Obstruction (proved as a cost separation).**  For $B=L$, the
rounded-likelihood test is TC-compatible (Corollary LT-TC) and its
log-extraction cost after the profile is $O(L)$ per read.  Therefore the only
obstruction to an $O(nL)$ contest is computing, for every read, enough
information about the profile $M_theta(Y,g)$ to determine $M*$ and the top
$K=O(log(nL))$ levels $r_0,...,r_K$ (or equivalently $l^(g,Y)$ to accuracy
$1/(8n_2 L)$).

**Minimal remaining subcase (open).**  Distinct rotation classes $g,g' in C_L$,
$L$ large, such that
- $beta(g,g')>0.40$ (non-`SEP*`; hence both $O(ln L)$-near-periodic and
  $O(ln L)$-close, Lemma S of tournament-bl-logsep), and
- $D_B(q_g,q_{g'}) < 2.76*10^{-6}$ (below the $n/L$-read budget threshold; in
  particular $L>688$ at $t=3$ by Lemma S of near-twin-narrow), and
- every small-defect shift of $g$ or $g'$ has large $gcd$ with $L$ (so the
  coset walk is not $O(L log L)$).

A worst-case $O(nL)$ method for this subcase, or a proof that the profile/log
cannot be computed in $O(L)$ amortized per read on this family under the
word-RAM model, would settle the $B=L$ contest question.

**Why the big-integer barrier is not the obstruction.**  X10-fastlr recorded
big-integer $S_g(Y)$ accumulation as a separate cost.  Proposition LT shows this
is not intrinsic to the TC-compatible contest: the rounded log-likelihood needs
only $O(\log(nL))$-bit integer/fixed-point arithmetic per read after the
profile.

## 7. Verifier and scope

The companion verifier is [verify_506_nearpercontest.py](verify_506_nearpercontest.py)
(standard library only).  It checks:

- [A] `K = ceil(log_57(16*m*L^2))` and the truncation inequality
  `L*57^{-(K+1)} <= 1/(16*m*L^2)`, on the grid used by the note;
- [B] Proposition LT numerically on exact small profiles: the truncated
  log-likelihood is within `1/(8*m*L)` of an exact high-precision reference;
- [C] Lemma CP / Proposition CP: coset-walk profile equals the direct profile
  for random and adversarial near-periodic words;
- [D] Proposition BL budget/threshold arithmetic, including the $t=3$ crossover
  and the $D_B>=2.76e-6$ consequence;
- [E] Lemma S (near-twin-narrow) consequence used here:
  $D_B >= 0.435555/L^2$ for sampled same-length non-rotation pairs, via the
  exact profile/BC formula at small $L$ and the formula itself;
- [F] Corollary LT-TC two-sided bound on a tiny exact two-hypothesis family:
  $Pr_g[Lambda^<=0] + Pr_{g'}[Lambda^>0] <= 2e*sum_y min(P_g^m,P_{g'}^m)$.

It does not prove the open subcase and does not test the FFT profile
implementation (that belongs to x10-fastlr's scope).

## Ledger

**Question:** At $B=L$, give an $O(nL)$ (or sharpest provable) method to decide
a pairwise contest between two close log-near-periodic candidates, compatible
with Theorem TC, or give a precise obstruction and isolate the minimal remaining
subcase.

**Result:** The big-integer obstruction is removed for the TC-compatible rounded
test: after the profile, $ln q_g(Y)$ is computable to accuracy $1/(8n_2 L)$ in
$O(L+log(nL))$ word operations (Lemma L, Proposition LT, Corollary LT-TC,
$C'=2e$, $C''=1$).  The profile is computable in $O(L(g0+D))$ per read for a
candidate with a known shift of defect $D$ and $g0=gcd(shift,L)$ (Lemma CP,
Proposition CP), hence $O(nL(g0+g0'+ln L))$ for a non-$SEP*$ close pair and
$O(nL log L)$ when the near-period shifts have $g0,g0'=O(ln L)$.  The FFT
profile gives a TC-compatible $O(nL log L)$ contest for every $B=L$ pair.
Separately, the direct $O(L^2)$-per-read cheap phase on $m'=floor(n_2/L)$ reads
is worst-case $O(nL)$ and settles every same-length pair with
$D_B>=2.76*10^{-6}$, which includes all $L<=709$ at $t=3$ by Lemma S
(Proposition BL).  The remaining obstruction is profile/log evaluation for
large-$L$ near-twins below the $n/L$-read budget threshold whose near-period
shifts have large $gcd$; the read budget is ample up to $L$ of order $6*10^5$.

**Epistemic class:** proved elementary identities, cost bounds, and
budget/threshold calculations; open remainder.  No Lean, no independent audit.

**Assumptions:** scope lock; exactly $\epsilon=1/20$; $B=L=h$; reads are noisy
full rotations (uniform start, iid substitution); word-RAM with
$Theta(log(nL+2))$-bit words; $X5(4)$ for the $N*$ budget (PROVED-AUDITED);
Lemma S of near-twin-narrow (PASS R-NT-1..9) for $D_B>=0.435555/L^2$; Lemma S /
$\beta$ definition of tournament-bl-logsep (PASS R-LS-1..8) for the non-$SEP*$
structure; Lemma R / Theorem T cost/rounding shape from tournament-bgl
(PASS R-BG-1..10) and near-twin-narrow; Theorem TC / §4.4 (PASS R-TC-1..8).

**Evidence:** proofs above; [verify_506_nearpercontest.py](verify_506_nearpercontest.py).

**Failed approaches / not claimed:** no $O(nL)$ worst-case profile for all
near-square/large-$gcd$ near-periodic candidates; no exact-sign $O(nL)$
big-integer comparison; no claim that non-$SEP*$ pairs have large $D_B$; no
claim that the $n/L$-read cheap phase covers all large $L$.

**Recommended next packet:** (a) formalize the log-truncated profile-to-contest
reduction as a clean audited lemma (it removes the x10-fastlr big-integer
bottleneck and is independent of the near-periodic structure); (b) attack the
large-$gcd$ near-periodic profile: either an $O(L)$ word-RAM method for
$D=O(ln L)$ shifted-indicator sums, or a lower-bound/obstruction showing that
$O(L log L)$ is necessary for this family; (c) compute/upper-bound $D_B$ for
explicit close near-periodic same-length pairs to see whether the $n/L$-read
budget gap is real or an artifact of the uniform $0.435555/L^2$ bound.
