# Independent audit of the read-law screen note `x10-r1-hsum-avg-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit; the author of this audit wrote none of the
audited note.** Audited note:
[x10-r1-hsum-avg-506.md](x10-r1-hsum-avg-506.md) on branch
`research/506-s50-hsumavg-20261215` at `ba8f64f1`. Audit branch
`research/506-s50-hsumavgaudit-20261215`, based on `ba8f64f1` as the
packet instructs; the audited branch's merge-base with
`origin/optimal-noisy` is `54e7d6ee`, and `origin/optimal-noisy` has
since advanced, so the audit branch is a descendant of `optimal-noisy`
at that commit rather than at its current tip. `git merge-tree` of the
audit branch into `origin/optimal-noisy` is clean (recorded in the
ledger). Independent checker:
[verify_506_x10_r1_hsum_avg_audit.py](verify_506_x10_r1_hsum_avg_audit.py)
(standard library only; exact integers/`Fraction`s; no floating point in
any decision; no randomness; **249,652 exact checks**; written from the
definitions and sharing no code with the author's
`verify_506_x10_r1_hsum_avg.py`).

Scope lock honored: exactly `eps = 1/20` symmetric substitution, primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of
common length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output. The audit works only at the slice `h = L = B`, `R1 (3C)`. No
other noise rate is considered; no general lower bound and no milestone
completion is claimed.

## 0. Verdict summary

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem LOCAL-FAIL (packet claim 1): identical expected local features on the explicit pair | **PASS with repair R-HA1** |
| 2 | Proposition FOURIER-FAIL (claim 2): vanishing SNR, modulo (S-BE), (I-R1) | **PASS with repair R-HA2** |
| 3 | Lemma RES-ID: exact residue sums in `O(L + s log s)` for `s | L` | **PASS** |
| 4 | Lemma RES-GAP: gap `Theta(1/ell)`, constants `Gamma = 1078/1125`, `98/375` | **PASS** |
| 5 | Lemma RES-VARLO: `Var(Z_r - Z_r') >= c_* L/ell_min` | **PASS** |
| 6 | Lemma RES-VARUP: `Var(Z_r - Z_r') <= 100 L/ell_min` via Efron-Stein | **PASS** |
| 7 | Theorem RES-FAIL (claim 3): argmax fails for `ell -> infinity`; `Theta(L log L)` for `ell = O(1)` | **PASS with repairs R-HA3, R-HA4** |
| 8 | Theorem SPECTRUM-FAIL (claim 4): `D9` leaves `Theta(L)` splits | **PASS with repairs R-HA5, R-HA6** |
| 9 | §5 named cheap witnesses; `CHI` verifies but does not search (claim 5) | **PASS** |
| 10 | §6 no change to `H_SUM^eta`, no leaf change, no EQUIV-BLOCK contradiction; O3 entry (claim 6) | **PASS with repair R-HA7** |
| 11 | Every named import used at a scope where it is proved or audited | **PASS** (table in §8) |
| 12 | Overclaim scan: no general lower bound or closure smuggled in | **PASS with repairs R-HA1-R-HA9** |
| 13 | Author's finite verifier `verify_506_x10_r1_hsum_avg.py` | **PASS** (runs; 639,983 checks as claimed) |
| 14 | Gap-map entry O3 for this packet | **PASS** (no closure claim) |

The mathematical content of the note survives independently: I re-proved
items 1, 3-6 and 8 myself and found no false theorem. The repairs are
scope and wording repairs (R-HA1 is the only one touching a hypothesis),
not refutations. No item FAILs.

## 1. Method

- Every proof was redone from the definitions in the audit note's own
  words before the author's argument was compared with it; the author's
  verifier was not used to justify any statement.
- The finite checks are in the independent checker; they use different
  instances and a different variance engine (an exact multilinear-chaos
  decomposition, validated against brute-force enumeration of all reads
  at `L = 8, 12`) from the author's verifier.
- Imports were traced to the note that states them and to that note's
  audit, and each use was checked against the statement's hypotheses
  (Section 8).
- All statements are at the `R1 (3C)` slice. Nothing here says anything
  about `B > L`, about other noise rates, or about algorithms outside
  the named screens.

## 2. Theorem LOCAL-FAIL (item 1: PASS with repair R-HA1)

**Re-proof.** Let `S` be a `3C` word with `C`-set `{0,1,1+a}` and `S'` the
same with `a'`; suppose all four large gaps are at least `R`. A cyclic
window of length `R` meeting the adjacent pair `{0,1}` has start
`t in [1-R, 1]`; a window meeting the third `C` at `p = 1+a` has start
`t in [p-R+1, p]`. The two start ranges are disjoint when `p > R`
(i.e. `a >= R`), and the same on the other side needs `L-1-a >= R`. Inside each
range the pattern multiset is fixed: the pair contributes `R-1` double
ones `{d,d+1}`, `d = 0..R-2`, and one single one at offset `0` and one at
offset `R-1`; the isolated `C` contributes one single one at each offset
`0..R-1`. Hence `W_R(S) = W_R(S')` as multisets, so for every observed
pattern `w` the expected count
`E[count_w] = sum_{windows v of S} P(channel(v) = w)` is the same
(the channel is positionwise with `p1 = 19/20`, `p0 = 1/60`).
For (ii), conditional on the rotation, window terms at cyclic distance
`> R` are functions of disjoint bit sets and are independent, so the
covariance matrix has at most `2R+1` nonzeros per row and each entry is at
most `1` in modulus; hence `Var(sum_t f) <= L(2R+1)` and
`Var(L^{-1} sum_t f) <= (2R+1)/L`, and `m` iid reads divide by `m`. (iii)
is `a != a'`.

**My exact checks** (checker [A]): the offset encoding was cross-checked
against the bit encoding; `W_R` agrees for the explicit pair
`L = 12000, x = 1, a = 4000` vs `6000` at both `R = 9` and `R = 2000`;
all `512` expected observed counts at `R = 9, L = 12000` agree as exact
`Fraction`s and sum to `L`; for every `L = 14..60` and every `1 <= R
<= L/7` all valid splits give the same window multiset; the expected
counts agree at `L = 35, R = 5`; and the variance display holds exactly
at `L = 14, R = 2` for `f = 1[(1,0)]`.

**Repair R-HA1 (scope).** The theorem is stated for `R <= L/7`, but
`§2.2`, `§5` and verifier [A] apply it at `R = B0 = 2000`, `L = 12000`,
where `2000 > 12000/7`. The proof needs only `a, L-1-a >= R` (not
`> 2R`), so the instance is genuinely covered. The repair restates
Lemma SUBSTR and Theorem LOCAL-FAIL with the condition actually used;
`R <= L/7` remains as a sufficient special case. This is a hypothesis
mismatch, not a false conclusion.

## 3. Proposition FOURIER-FAIL (item 2: PASS with repair R-HA2)

**Re-proof.** With `u_t = alpha_t + eps_t`, `alpha_t = p0 + d0 s_t`,
`Uhat = mu + Z`, `mu = d0 omega^tau Shat`, `|Shat| <= 3`,
`EY = |mu|^2 + S2`, `S2 = sum_t sigma_t^2`, so
`|E_S Y - E_{S'} Y| <= 9 d0^2 = 1764/225 < 8`.
`E|Z|^4 = 2S2^2 + |sum sigma_t^2 omega^{2t}|^2 - 3 sum sigma_t^4
+ sum E eps_t^4` (checker [F] confirms this identity exactly at `L = 4`
in `Q(i)` and `L = 6` in `Q(omega_6)` for every truth), so
`Var(|Z|^2) >= S2^2 - 3(19/400)S2`. Since
`E[(|Z|^2-S2)Z] = sum_t E eps_t^3 omega^t` and `|E eps_t^3| <= sigma_t^2`,
the cross covariance with `2 Re(mu-bar Z)` is at most `4|mu|S2 <= 12S2`.
Thus `Var(Y) >= S2^2 - 13S2`. `Y - EY` reduces to a multilinear form of
degree `<= 2` in the centred bits (`eps_t^2 = (1-2p_t)eps_t + sigma_t^2`)
and is rotation-invariant, so `(I-R1)` gives
`E|Y-EY|^3 <= 20000 Var(Y)^{3/2}`; Berry-Esseen `(S-BE)` on the average of
`m` iid copies has error `<= 20000/sqrt(m) -> 0`. The mean shift between
two truths is at most `9d0^2 sqrt(m)/sqrt(Var(Y)) = O(sqrt(log L/L)) -> 0`
for `m = Theta(L log L)`, so the two empirical-mean laws have total
variation `o(1)` and no test can succeed with probability `>= 7/8` on
both.

**Import scope.** `(S-BE)` is the bounded note `§1` (S1) iid form with
constant `1`; `(I-R1)` is Lemma HC's corollary for degree-`<=3`
multilinear forms, and `Y` is degree `<= 2` after the reduction above.
Both are used inside their audited scope.

**Repair R-HA2 (constant).** `S2 >= 59L/3600 >= 81` does not give
`Var(Y) >= 0.84 S2^2` (`68/81 < 0.84`). The correct chain uses
`S2 >= 59*5000/3600 = 1475/18`, whence `13/S2 <= 234/1475 <= 4/25` and
`Var(Y) >= 21/25 S2^2`. The repair states the sharper bound; the
conclusion is unchanged.

## 4. Residue lemmas (item 3: PASS)

### 4.1 Lemma RES-ID (PASS)

**Re-proof.** Fix a read `u`, `s | L`, and `r`. For each `t`,
`sum_{a in Z_L, a = r (s)} u_{t+x+a} = U_{(t+x+r) mod s}`: because
`s | L`, the map `a |-> (t+x+a) mod L` is a bijection of `Z_L` and
preserves residues mod `s`. Multiplying by `v_t = u_t u_{t+x}` and
summing over `t` grouped by `c = t mod s` gives
`sum_{a = r} F_a = sum_c V_c U_{c+x+r}`. Removing `a = 0` (residue `0`)
and `a = -x` (residue `-x`) gives the `A_x` sum. The cost is
`O(L)` for `U, V` plus one length-`s` cyclic convolution,
`O(s log s)` by FFT.

**My exact checks** (checker [B]): the identity against a direct
triple-by-triple accumulation, exhaustively over all `2^12` reads at
`L = 12` for `x in {1,2,3,5}` and every `s | 12`, and on four patterned
reads at `L in {24,36,60,120}` for several `x` and `s | L`.

### 4.2 Lemma RES-GAP (PASS)

**Re-proof.** For an `R1 (3C)` truth, `N_pair(0) = 3`, `N_pair(x) = 1`
and `N_pair(-x) = 1` (the only directed pairs at those distances are
the consecutive `C` pairs; `a0, c0 > B0 >= x` rules out the spurious
matches, and `a0 = 2x` does not create one because `a0` is a gap, not a
position). Since `sum_d N_pair(d) = 9`,
`sum_{a in A_x} P(a) = (9-3-1) + (9-1-3) = 10`, and `P(a) <= 6`. Then
`E Z_{r*} - E Z_r = y0 d0^2 (avgP_{r*} - avgP_r) + d0^3/ell_{r*}` with
`avgP_r <= 10/ell_min`, so the upper bound is
`y0 d0^2 10/ell_min + d0^3/ell_min = Gamma/ell_min`,
`Gamma = d0^3 + 10 y0 d0^2 = 1078/1125`; and
`avgP_{r*} >= 0`, `ell_r* <= ell_max`, `ell_min/ell_max >= 1/2` give
`d0^3/ell_max - 10 y0 d0^2/ell_min >= (d0^3/2 - 10 y0 d0^2)/ell_min
= (98/375)/ell_min`.

**My exact checks** (checker [C]): on `R1` triples with `x <= 20` and
`a0, c0 > 20`, including the edge cases `a0 = 2x`, `a0 = L-2x`,
`a0 = x+1`, `a0 = L//2`, `a0 = L-x-7`, I check `N_pair(+-x) = 1`,
`N_pair(0) = 3`, `P(a) <= 6` and `sum P = 10`; I also recompute
`E Z_{r*} - E Z_r` from the (I-C3) formula for `L in {120,240,336,1024}`
and several `s | L` with `ell_min/ell_max >= 1/2` and check both
inequalities against `Gamma` and `98/375`, and the exact values
`Delta = 98/135`, `Gamma = 1078/1125`, `98/375`.

### 4.3 Lemma RES-VARLO (PASS)

**Re-proof.** In `D = Z_r - Z_{r'} = sum_a c_a F_a` with
`c_a = +1/ell_r` or `-1/ell_{r'}`, the degree-3 part in `xi = u - p` is
`sum_{t,a} c_a xi_t xi_{t+1} xi_{t+1+a}`. For a triple of distinct
indices the anchored representation `(t, a)` is unique among lags in
`A_x` when `x = 1`: a second representation exists only for `a = 1`
(partner lag `L-1 = -x`) or `a = L-2` (partner lag `1 = x`), both
outside `A_x`; dropping those two lags (the author's conservative
choice) makes the monomials distinct. Distinct multilinear monomials in independent
centred variables are orthogonal, `E[monomial^2] = prod v_i >=
(59/3600)^3`, so
`Var(D) >= (59/3600)^3 L [(|R_r|-2)/ell_r^2 + (|R_{r'}|-2)/ell_{r'}^2]`.
Since `ell_min <= ell_r, ell_{r'} <= 2 ell_min`, the bracket is at least
`1/(4 ell_min)` (the function `(e-2)/e^2` is decreasing for `e >= 4`, so
the endpoints `e in {ell_min, 2 ell_min}` give the worst case).

**My exact checks** (checker [D]): no duplicate anchored triple among the
two residues at `L = 64, 96` (several `a0`); the alternative
representations of the dropped lags indeed have lag `x` or `-x`; the
exact variance of `Z_r - Z_{r'}` at the in-scope family instance
`L = 336, s = 16, ell_min = 20` is `>= c_* L/ell_min` with
`c_* = (59/3600)^3/4`; and the algebraic factor for every
`ell_min = 20..5000`.

### 4.4 Lemma RES-VARUP (PASS)

**Re-proof (Efron-Stein).** For independent bits,
`Var(D) <= sum_i E[Var(D | u_{-i})] = sum_i p_i(1-p_i) E[B_i^2]
<= (1/4) sum_i E[B_i^2]`, where `B_i` is the change under flipping bit
`i`. In `B_i` the triples containing `i` split into three roles:
- first position `t = i`: `u_{i+1}` times two sums of `u` over the
  disjoint classes `i+1+r`, `i+1+r'`; centred variance
  `<= 1/(2 ell_min)`, mean difference `<= 3/ell_min`;
- second position `t+1 = i`: the same with `u_{i-1}` and classes
  `i-1+r`;
- third position `t+1+a = i`: `v_{i-1-a}` summed over two classes;
  within a class the pairs are disjoint (`s >= 16`), across classes at
  most two covariances per pair, so the variance is `<= 3/(2 ell_min)`
  and the mean difference `<= 6/ell_min`.

Each role has second moment at most `10/ell_min` for `ell_min >= 20`,
so `E[B_i^2] <= 3*30/ell_min = 90/ell_min` and
`Var(D) <= (1/4) L 90/ell_min = 22.5 L/ell_min <= 100 L/ell_min`. The
rotation mixture is harmless because `D` and its mean are
rotation-invariant.

**My exact checks** (checker [D]/[E]): the exact variance at
`L = 336, s = 16, ell_min = 20` and `L = 352, s = 16, ell_min = 21` is
`<= 100 L/ell_min`; and the Efron-Stein inequality
`Var(D) <= (1/4) sum_i E[B_i^2]` is checked exactly at `L = 352` with the
same chaos engine. The role-by-role constants are re-derived above; the
note's "generous" constants are confirmed.

## 5. Theorem RES-FAIL (item 7: PASS with repairs R-HA3, R-HA4)

**Re-proof of case 1** (`ell/ln L -> infinity`). For a competitor
`r != r*`, `E Dbar_r <= -(98/375)/ell_min` by RES-GAP, and
`sd(Dbar_r) >= sqrt(c_* L/(ell_min m_reads))` by RES-VARLO. With
`m_reads <= 2 C0 L ln L` (`ln L >= 3`),
`t = |E Dbar_r|/sd <= const sqrt(ln L/ell_min) -> 0`. `D_r` is degree
`<= 3` and rotation-invariant, so `(I-R1)` gives the normalized third
moment bound and `(S-BE)` gives `Pr[Dbar_r > 0] -> 1/2`. Since
`Dbar_{r*} = 0` identically, `argmax != r*` on that event, so
`Pr[argmax != r*] >= 1/4`.

**Re-proof of case 2** (`ell <= K ln L`, `ell -> infinity`). Then
`s = L/ell -> infinity` and `ln s = ln L - O(log log L)`. RES-VARLO and
RES-VARUP give `sigma_r = sd(Dbar_r) = Theta(sqrt{L/(ell_min m_reads)})`
uniformly, and the standardized mean gaps satisfy
`tau_r = (E Z_{r*} - E Z_r)/sigma_r <= O(sqrt(ln L/ell_min)) = O(1)`.
For the centred standardized averages `X_r`, the Gaussian process `G`
with the same covariance has pairwise variances
`>= c_*/C_V = alpha_0^2`, so Sudakov gives `E max G -> infinity`, and
Borell-TIS gives `max G >= (1/2) E max G` with probability
`-> 1`. The CCK transfer at `Q = s-1 <= L`, `m_reads >= L ln L` and the
`(I-R1)` moments has error `<= 1/8` for large `L` (threshold depending
on `C0, C_CCK`). Since `Dbar_r/sigma_r = X_r - tau_r` and
`max X_r > sup tau_r` eventually, some competitor has `Dbar_r > 0`.

**Repair R-HA3 (event display).** Case 2 as written concludes
`Pr[max_r Dbar_r/sigma_r >= tau_r] -> 1`, which does not by itself say
`Dbar_r > 0` (the `tau_r` are positive gaps). The repair states the
proved event `Pr[max_r Dbar_r > 0] -> 1` and records the short
comparison above. No mathematical content is lost.

**Repair R-HA4 (subsequence).** The failure holds along a subsequence of
the family (case 1 or case 2 for every step choice, but not necessarily
for all `m`). The theorem already says this; the ledger now says it too.
A subsequence is all that is needed to refute uniform success.

**Bounded `ell = O(1)`.** The statistical identification is fine (gap
`Theta(1)`, `Var <= 2000L`, so the average concentrates), but `s =
Theta(L)` makes the exact residue computation a length-`Theta(L)`
convolution, `Theta(L log L)` by FFT and `Theta(L^2)` naive; no `O(L)`
exact cyclic convolution is known (the linear `BIN-CORR` problem). This
is a method obstruction, correctly not called a lower bound.

## 6. Theorem SPECTRUM-FAIL (item 8: PASS with repairs R-HA5, R-HA6)

**Re-proof.** For every split `a` with `a, L-1-a > B0`, the word
`g_a` with `C`-set `{0,1,1+a}` has the same cyclic 9-window multiset by
Lemma SUBSTR with `R = 9` (all gaps `> 2000 >= 9`). The number of such
`a` is `L-2-2B0`. Hence the order-9 front end of `CHI_u` passes or fails
identically on all of them, and evaluating the anchored triple at each
is the full profile, `Theta(L^2)` naive or `Theta(L log L)` per read by
FFT (I-KINDS).

**Repair R-HA5 (count).** The theorem displayed `L-2B0-1`; the correct
count is `L-2-2B0` (checker [G] at `L = 12000, B0 = 2000`: `7998`).

**Repair R-HA6 (distribution, not only mean).** The consequence
paragraph said the spectrum and local features are "constant in
expectation", which does not imply the candidate set is independent of
the truth. What is true is that the statistics are identically
distributed under every truth of the family (the true local window
multisets agree at every radius used and the channel acts
positionwise), so the generator's output distribution is the same for
all `Theta(L)` truths; then `E |Lambda| = O(1)` forces
`Pr[a0 in Lambda] = O(1/L)` for a uniformly chosen truth. The repair
states this.

## 7. §5 named witnesses and §6 (items 9, 10)

**§5 (PASS).** On the explicit pair `L = 12000, x = 1`, `a0 = 4000` vs
`6000`, the peak pair lags `<= 2000` identify `x = 1` under both, the
radius-`<=2000` window expectations agree (now covered by R-HA1 at
`R = 2000`), `D9` agrees, and the fixed-frequency power means differ by
at most `9d0^2` against an averaged standard deviation tending to
infinity. The anchored triple at the correct candidate is a genuine
statistical witness (`Delta = 98/135`, (I-C3)), but `CHI_u` only
verifies a given candidate. The note explicitly says this is a
statement about the named witnesses and not a nonexistence proof; the
audit agrees with that qualification.

**§6 (PASS with repair R-HA7).**
- EQUIV-BLOCK is about exact interval block sums on all binary reads;
  residue-class sums with growing `s` are different functionals, and
  with `s = Theta(L)` the residue computation is the `Theta(L log L)`
  FFT profile. Neither direction of EQUIV-BLOCK is invoked, so there is
  no contradiction. Correct.
- The local/Fourier features run in worst-case `O(L)` per read and fail
  to separate the explicit truths; no all-inputs exactness claim is
  used. Correct.
- Nothing computes, proves or refutes `H_SUM^eta`; the branch-scale
  hypothesis remains the single open hypothesis of BRANCH-CHI
  `(P-complete)`. Correct.
- **Repair R-HA7:** "the spike residue cannot be identified from them"
  is more than Theorem RES-FAIL proves (it treats the argmax screen);
  reworded to "the argmax screen from them fails".

The O3 gap-map entry added by the audited branch says "No leaf changes
status; O3 stays OPEN", matching the note's §6 and changing no leaf. It
makes no closure claim.

## 8. Import-scope table (item 11: PASS)

| Import | Used in | Audited scope (source) | Verdict |
|---|---|---|---|
| (I-C3) | RES-GAP, §5 | general anchor `x`, mean formula, `P(a) <= 6`, `N_3`, `Delta >= 98/135` (sound note §1, cand3rest §1-5 repaired) | in scope |
| (I-PEAK) | §2.2, RES-FAIL peak remark | `Pk` computed in `O(nL)`, failure `<= 4000 exp(-(6/235)(n/L))` (sound note (I-PEAK)) | in scope |
| (I-CHI) | §3, §5 | deterministic `O(nL)`, soundness, completeness on `R1` at `h = L`, failure allocation (fast note Theorem CHI) | in scope |
| (I-VAR) | RES-FAIL bounded-`ell` remark | `Var(F_a) <= 500L` (bounded note §3.1) | in scope |
| (I-R1) | FOURIER-FAIL, RES-FAIL cases 1-2 | Lemma HC corollary for degree-`<=3` multilinear forms at fixed rotation, `h = L` rotation-invariant (cand3-r1 §4.1-4.2, bounded §1) | in scope (`Y` degree `<= 2`; `D_r` degree `<= 3`) |
| (S-BE) | FOURIER-FAIL, RES-FAIL case 1 | Berry-Esseen constant `1`, iid form (bounded §1 (S1)) | in scope |
| (S-CCK) | RES-FAIL case 2 | exact statement of argmax note §1, applied as bounded §3.3: `Q <= L`, `n >= L ln L`, variances `1`, third/fourth moments from (I-R1) | in scope (error `-> 0` for fixed `C0`) |
| (S-BT) | RES-FAIL case 2 | Borell-TIS two-sided, scaled variance `1` (bounded §1) | in scope |
| (S-SUD) | RES-FAIL case 2 | Sudakov packing form, pairwise variance `>= alpha_0^2` (argmax note §1) | in scope |
| (I-KINDS) | §3, RES-FAIL bounded `ell` | kind (ii) FFT cost `Theta(nL log L)` (bounded Theorem B-comp) | in scope |
| (I-EQUIV-BLOCK) | §6 only | EQUIV-BLOCK, audited PASS (blocksum note + audit) | context only, not used as a step |

The Efron-Stein inequality is a standard elementary fact, stated with
its use; no other external theorem is used.

## 9. Author's verifier (item 13: PASS)

`python3 docs/research/verify_506_x10_r1_hsum_avg.py` passes and prints
`639983` exact checks, matching the note. It is standard-library only,
uses `Fraction`/integers for decisions, and its six sections match the
note's §7 description. Its `[A]` case `L = 12000, R = 2000` is the
instance repaired in R-HA1. No incorrect check was found; I did not use
it as evidence for any statement I re-proved.

## 10. Repairs applied

All on this branch, as signed commits (Otto Jung, GPG, `Co-Authored-By`
trailer for the managed agent identity).

- **R-HA1.** Lemma SUBSTR and Theorem LOCAL-FAIL: hypothesis `R <= L/7`
  weakened to the condition actually used (`a, L-1-a >= R`), covering
  `R = B0 = 2000` at `L = 12000`.
- **R-HA2.** FOURIER-FAIL: derive `Var(Y) >= 0.84 S2^2` from
  `S2 >= 1475/18`, not from `S2 >= 81`.
- **R-HA3.** RES-FAIL case 2: state the proved event `max_r Dbar_r > 0`.
- **R-HA4.** RES-FAIL: the failure is along a subsequence (ledger).
- **R-HA5.** SPECTRUM-FAIL: candidate count `L-2-2B0`.
- **R-HA6.** SPECTRUM consequence: identical distributions, not only
  equal means.
- **R-HA7.** §6: "argmax screen fails" instead of "cannot be
  identified".
- **R-HA8.** RES-FAIL case 2: rename the Sudakov separation constant
  `a0` to `alpha_0` (collision with the spike lag).
- **R-HA9.** Ledger: qualify `Theta(1/ell)` by `ell_min/ell_max >= 1/2`.

## 11. Ledger

- **Question.** Is the `hsumavg` note correct and honestly labelled: at
  `h = L = B`, `R1 (3C)`, exactly `eps = 1/20`, do the named local,
  spectrum, Fourier and residue screens fail to remove `BLOCK-SUM`, and
  is each theorem proved or correctly imported at its stated scope?
- **Result.** Yes, with nine scope/constant/wording repairs and no false
  theorem. LOCAL-FAIL, SPECTRUM-FAIL, RES-ID, RES-GAP, RES-VARLO and
  RES-VARUP are re-proved here; FOURIER-FAIL and RES-FAIL are correct
  modulo `(S-BE)`, `(I-R1)` and, in case 2, `(S-CCK)`, `(S-BT)`,
  `(S-SUD)`, all used inside their audited scopes. No `O(nL)`
  replacement certificate is proved, `H_SUM^eta` is unchanged, no leaf
  changes status, and O3 stays OPEN. No general lower bound and no
  milestone completion is claimed.
- **Epistemic class.** Independent audit of a research note, with exact
  finite checks (`249,652`) and re-proved mathematics. Not a Lean/kernel
  check; no lower bound.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; `R1 (3C)` at
  `h = L = B`, `L > L1`; the imports of Section 8 at their audited
  scopes; standard word-RAM with kind (ii) FFT accounting.
- **Evidence.** This note's re-proofs; the independent checker
  [verify_506_x10_r1_hsum_avg_audit.py](verify_506_x10_r1_hsum_avg_audit.py);
  the author's verifier (639,983 checks, re-run);
  `git merge-tree --write-tree origin/optimal-noisy HEAD` exits `0`
  (clean) at the branch tip; `python3 scripts/check-research-docs.py`
  passes.
- **Failed approaches.** No counterexample to a theorem was found.
  The tempting sharper readings refuted by the audit are: "`S2 >= 81`
  suffices for `0.84`", "`R <= L/7` covers the `R = B0` instance",
  "`max_r Dbar_r/sigma_r >= tau_r` is the proved event", and "the
  spectrum leaves `L-2B0-1` candidates".
- **Recommended next packet.** (a) The only residue regime not closed is
  `ell = O(1)`: either an `O(L)` exact algorithm for bounded-size
  grouping (outside kinds (i)-(iv)) or an EQUIV-strength proof for
  bounded-size residue/folded sums. (b) A length-`h` accepting
  certificate for `B > L` and `X9'` on `R1reg \ W_R1` remain the O3
  fronts. (c) Reconcile the `hsumavg` and `hsumn0` routes: both test
  read-law aggregation at `h = L`; no joint statement yet.
- **Branch and commit.** `research/506-s50-hsumavgaudit-20261215`, based
  on `ba8f64f1` (`origin/research/506-s50-hsumavg-20261215`); signed
  commits; pushed to origin and verified with `git ls-remote`; no merge
  into `main` or any other branch; no GitHub post.
