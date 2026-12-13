# Independent audit of the paired-subclass `(SUP')` note (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **independent audit**, session 50, 2026-12-12, branch
`research/506-s50-s2audit-20261212`, based on `origin/optimal-noisy` at
`d3a473a`. I wrote neither the audited note nor its verifier. Audited
objects: `docs/research/r2-sup2-506.md` and
`docs/research/verify_506_r2_sup2.py` on
`origin/research/506-s50-sup2-20261212` at `bf712d1` (note) /
`3b6ac0f` (verifier). Exactly `epsilon = 1/20` symmetric substitution
throughout; no other noise rate is considered. No Lean, no manuscript
change, no milestone completion. **`X8'`, `(PSOUND)`, `(SUP')` on all of
`R2_open`, and milestone 2 remain open.**

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Every import used inside its audited scope (Clust machinery and ceiling, capture tail, `X5(2)`, log bounds, wspec Lemmas 3.1/3.3, wlist Lemma 5.1, lowdun Lemma 2.1) | **PASS with repairs.** Scopes check out; the group adaptations are proved at the named steps. Repairs: say the plurality-majority step is *replaced* by pair recovery (only the clustering passes are unchanged); make the `B > L` side condition for `X5(2)` explicit (automatic on `R2_pair`); label the `q2` inequality as `q2`, not as the `q1` derivation. |
| 2 | Threshold `8L/25 - 1` at `epsilon = 1/20`: read-to-window and window-to-window tails, three-point factors at `s = -2`, union bounds, constant `1575000000` | **PASS with repairs.** All tails, factors, endpoints and the scale chain re-derive exactly in my verifier Blocks A–D. One display typo: the printed coefficient formula has a sign error (its stated value is correct). |
| 3 | Exact recovery and exact weights under `m_w = 1`, pairs at distance 1 and 2; worst-case `O(nL)` including clustering | **PASS with repairs.** One genuine proof gap: `alpha in [1/3, 2/3]` does not follow from the stated count event (exact counterexample below); the repair `alpha >= 1/5` with a weaker Hoeffding exponent still closes every endpoint (Block E). Specification repair: an empty block candidate must vote `ABSTAIN`. |
| 4 | Membership in `R2_open` / `C_506`; two-close-start family for every `L >= 400`; length- and `B`-blindness; correct abstention off the subclass | **FAIL as stated (repairable).** `R2_pair` as defined is **not** a subset of `R2_open` and is **not disjoint** from `H_gamma3`: its all-singleton part lies in `H_gamma3` (the note's own Sec. 1.3 says so). The *paired part* does lie in `R2_open`. The two-close-start family is valid after one exponent repair (E3, factor 2). The procedure is length- and `B`-blind, but it has **no off-promise soundness**: on `F_L` it silently outputs the wrong singleton `{A^L}`. Theorem 5.1 itself is unaffected by the relabelling. |
| 5 | Lemma R (superset rounding) and the `F_L` obstruction | **PASS with repairs.** Lemma R is proved and independently brute-forced on small instances. `F_L` membership/distances are correct; the failure claim needs the promise-scale qualifier and a one-line majority assembly (both supplied below). |
| 6 | Every status label; finite checks evidence only; reproduce the shipped verifier | **PASS with repairs.** Finite blocks are correctly labelled evidence. Shipped verifier reproduces exactly. Status repairs: R4 (membership), the coefficient display, "exact boundary" necessity ambiguity, `F_L` scale. |

Headline: **I found no counterexample to Theorem 5.1 (`(SUP'_pair)`) on
`R2_pair` as defined in Sec. 1.3.** Two proof gaps (the mixing-weight bound
and the E3 exponent) are real but repairable inside the existing budgets,
with exact replacement constants verified below. The one false claim is
the status claim that the whole defined class `R2_pair` is a subclass of
`R2_open` disjoint from `H_gamma3`; the paired part is, the singleton part
is in `H_gamma3`. After repairs R1–R8 (Sec. 7) the note's mathematical
content stands: `(SUP')` with `r = 0` on `R2_pair` (hence on its paired
part inside `R2_open`), exact weights, `C_0 = 1575000000`, `O(nL)`.

## 1. Method

I read on `origin/optimal-noisy`: the scope lock,
[r2-open-wspec-506.md](r2-open-wspec-506.md) (Secs. 1.1, 3.1, 3.3, 3.5),
[r2-open-wlist-506.md](r2-open-wlist-506.md) Lemma 5.1,
[r2-low-distance-next-506.md](r2-low-distance-next-506.md) Secs. 2.1, 2.3,
3.1, 3.5,
[r2-gamma-band-506.md](r2-gamma-band-506.md) Secs. 1–2.1,
[composition3-promise-506.md](composition3-promise-506.md) `X5`,
[r2-low-distance-unequal-506.md](r2-low-distance-unequal-506.md) Lemma 2.1
and Theorem 3.4; on their branches, the supalg note and its audit
`r2-sup-algorithm-audit-506.md` (the `(SUP')` schema conditions: radius
`r <= 3` or an explicit `|Ahat| = O(nL)` clause; `Bcap_G >= B` once
`C_0 c_B u >= Gamma`). I re-derived every analytic claim from the
definitions and wrote my own verifier
`verify_506_r2_sup2_audit.py` (standard library only, no import of the
shipped verifier, exact `int`/`Fraction`, 109354 checks): channel
constants, three-point factors at `s = -2`, the scale chain, budget
endpoints/coefficients, the two defect repairs, finite `F_L` data,
brute-force Lemma R, and the membership arithmetic. I ran the shipped
verifier separately (Sec. 6). No verdict rests on agreement between
agents.

## 2. Item 1: imports at audited scope

* **Definitions** `C_506`, `R2`, `K`, `V`, `N*` (wspec Sec. 1.1,
  audited). Matches Sec. 1.1 of the audited note. **PASS.**
* **`H_gamma3` tiers** (low-distance-next Sec. 3.1 table, Sec. 3.5
  coverage; audited with display repairs). The note imports only the
  tier-A threshold `8L/25 - 1` and *defines* `R2_pair` with that single
  threshold for all `L >= 400`, explicitly not claiming it is the tiered
  class. That is a definitional choice inside its rights. What matters
  for membership (Item 4) is the slope comparison, which the note does
  not display. **PASS as an import; see Item 4 for the consequence.**
* **`Clust_gamma` algorithm, work, ceiling** (gamma-band Sec. 2.1;
  low-distance-next Sec. 2.1; audited): `k_L = ceil(L/4)`,
  `U = floor((nL/192)^{1/4})`, `m = min(floor(n/U), 60L·Kguard)`,
  pruning counter `< 3L`, nearest-seed (least-minimizer) assignment in
  both passes. On `n_b >= 6144 B^4/L`, `U >= B >= h` and
  `E J_x = m/h >= 60L`. The audited note runs the leader/prune/second
  assignment passes unchanged; its Sec. 5.1 then runs pair recovery
  *instead of* the second-pass plurality majority. So "run unchanged"
  (Sec. 3 introduction) is literally false for the clustering *output*
  step; the clustering passes themselves — the only part the group
  adaptation touches — are unchanged, and the work bound is the same
  `O(mL)`. Repair R6 (wording only). **PASS with repair.**
* **Capture tail `q1`** (low-distance-next Sec. 2.1 "sharpened capture
  tail", audited): `log2(h q1) <= -1`, `log2(60L h q1) <= -1`,
  `log2(2h^2 q1/(27L)) <= -11` for `L >= 400` at clean distance
  `>= 8L/25 - 1` with `k_L = ceil(L/4)`. Used verbatim for inter-group
  capture: a read of group `G` is captured by another group's seed only
  if the clean distance is `>= tau`, since both windows of `G` are at
  distance `>= tau` from every outside window. Correct. (The bullet's
  "underlying inequality" `(179/150)^L3^{-L/4} <= 2^{-7L/50}` is the
  `q2` inequality, not the `q1` derivation (which is `r = 1/13`); it is
  rechecked in Block A. Labelling repair only.) **PASS.**
* **Seed/`R_j`/pruning skeleton** (low-distance-next Sec. 2.1,
  audit repairs 1b/1c). Substitutions windows → groups: `R_j` for a
  group is `Bin(2jh, |G|/h)` timing (valid: `m_w = 1` gives `|G|`
  starts per group); the sequential product `(60L h q1)^{29L}` uses
  `J_G >= 30L`; pruning splits pre-seed (geometric bound `2hq1`, seeds
  before the group seed are reads of outside windows, `<= h` of them
  on the no-duplicate event) and post-seed misassignment (Lemma 3.1).
  The cap interaction transfers: on the no-group-duplicate event the
  number of seeds created is at most the number of groups `<= h <= U`,
  so the cap never binds first. Each substitution is proved in place
  (Sec. 3 of the audited note). **PASS** (modulo the count-event repair
  R1 in Item 3).
* **Majority amplification** (low-distance-next Sec. 2.3: `nb = u+1`,
  `Bcap` constant `30000`, `D(1/2||1/24) = (1/2)ln(144/23) >= ln 2` via
  `144 >= 92`; audited). The note's per-block failure `<= 13/1000 < 1/24`
  feeds the same Chernoff bound. **PASS.**
* **`X5(2)`** (composition3 `X5` item 2; audited): `N*(B,L,2^-u) >=
  c_B B^4 u/L` for `B > L`, `c_B = 1/52500`. Application: `B >= h >=
  ceil(6L/5) > L` on `R2_pair`, so `B > L` always holds — the note
  should say this one line (repair, not a gap). **PASS with repair.**
* **Log bounds** `e in [27/10, 28/10]`, `ln 2 in [2/3, 7/10]`
  (gamma-band Sec. 1, audited verifier block A). Used only in those
  brackets. **PASS.**
* **wspec Lemma 3.1** (`gcd{m_w} = 1`, line 168) and **Lemma 3.3**
  (minimal-multiple rule, line 258; audited): used only in Lemma R,
  whose superset extension is proved there (Item 5). **PASS.**
* **wlist Lemma 5.1** (exact spectrum → rotation class, Hierholzer
  `O(h)`; audited): used only in the conditional composition remark.
  **PASS.**
* **lowdun Lemma 2.1** (`F_L, T_L in C_506 cap R2` for `L >= 400`;
  audited) and **Theorem 3.4** (`C(q_{F_L},q_{T_L})·h_T^2 <=
  143498438/L`): the first is load-bearing for Lemma 7.1 membership;
  the second is explicitly orientation only. Both checked.
  **PASS.**
* **Supalg note**: not imported for any proved claim; its `(SUP')`
  schema is the statement instantiated, and its `r <= 3` / total-output
  caveats from the supaudit are discharged here by `r = 0` plus the
  separate `hL <= Bcap_G·L = O(nL)` argument (Item 2). Tagging it
  "unaudited" is accurate on the base tree (its audit lives on a
  separate branch); nothing rests on it. **PASS.**

## 3. Item 2: clustering tails, three-point factors, constant

**Three-point factors at `s = -2`** (my Block B, exact enumeration over
all letter triples). Laws reproduced exactly:
`(0,0,0) → (8173/9000, 827/18000, 827/18000)`,
`(0,0,1) → (2567/27000, 47953/54000, 913/54000)`;
`Ue = 209069209/164025000` with `Ue^25 <= 512`;
`Ud = 171951371/492075000` with `Ud^2 <= 1/8`;
`F2 = 3473783051/492075000 <= 8` is the exact maximum over all `a != b`
patterns, and every `a = b` pattern is `Ue` or `Ud` by symmetry.
Count replacements in Lemma 3.1 are valid: `n_eq <= L - d0` because
all-equal coordinates avoid the `>= d0` positions where `w_i != y_i`;
`n_{w=w' != y} >= d0 - 2` because at most `|E| <= 2` differing
coordinates can hide in `E = {w_i != w'_i}`; `Ue > 1 > Ud` makes both
replacements conservative. `d0 = ceil(8L/25) - 1 <= d(w,y)` is exact
for integer Hamming distance `>= tau`.

One display typo (repair R7): the prose says the linear coefficient is
"`-(17/25)(9/25) + (8/25)(3/2) = -147/625`". As printed that expression
equals `+147/625`. The correct expression is
`(17/25)(9/25) - (8/25)(3/2) = -147/625`, and the combined budget
coefficient actually used in Block D, `-147/625 + 2/25 = -97/625`
(the `m h` terms), is correct (my Blocks B/D).

**Read tails.** Capture `q1` imported (Item 1). Duplicates:
`q2_group <= 3^{-k_L}(179/150)^{L-d}(1321/450)^d
<= 2^{-7L/50}(1321/537)^2` for `d <= 2`, using
`(1321/450)/(179/150) = 1321/537` exactly and the base-50 inequality
`2^{14}·179^{100} <= 3^{25}·150^{100}` (my Block A). Misassignment:
Lemma 3.1 above. All at `epsilon = 1/20` only.

**Union budgets T1–T6.** My Block D reproduces every shipped endpoint
at `L = 400` exactly (`H = 3·400·2^{17}`, `M = 60LH`): J-union,
`R_j` (`13H·2^{-L/8}`), no-seed (`H·2^{-29L}`), duplicates,
pruning/purity (`MH·p_ma` with `p_ma = Ue^{L-d0}Ud^{d0-2}F2^2`), and the
`F_L` capture endpoint — and the shipped monotonicity coefficient
checks (endpoint + increment via `ln 2 >= 2/3`, the audited method of
low-distance-next Sec. 1). **PASS.**

**Constant `C_0 = 1575000000`** (my Block C). `C_0·c_B = 30000` is
exactly the `Bcap_G` constant `Gamma = 30000`, so the supaudit
condition `C_0 c_B u >= Gamma` holds with room (`u >= 3`); hence
`n >= C_0 N*` gives `nL >= 30000 B^4 u`, i.e. `B <= Bcap_G`. Block
scale: `n_b >= (3/4)·30000 B^4/L - 1 = 22500 B^4/L - 1 >= 6144 B^4/L`
(the `-1` is absorbed since `B^4/L >= L^3`), so the audited ceiling
`U >= B` (`6144/192 = 32`, `floor((32B^4)^{1/4}) >= B`) and
`E J_w >= 60L` apply. Guard: `n_b >= n/(2u) - 1 >= (128/625)(n/u)` iff
`(369/1250)(n/u) >= 1`, true since `n/u >= 30000`. Majority:
`D(1/2||1/24) >= ln 2` iff `144 >= 92`; per-block `13/1000 < 1/24`.
**PASS.**

## 4. Item 3: pair recovery, exact weights, runtime

**Defect 1 (genuine gap, repairable).** Sec. 4 claims the two-sided
count event `J_w in [m/(2h), 2m/h]` "gives `alpha in [1/3, 2/3]`".
This implication is false (my Block E). Exact counterexample at the
ratio level: `J_{w1} = m/(2h)`, `J_{w2} = 2m/h` satisfies the stated
event but gives
`alpha = (1/2)/((1/2) + 2) = 1/5 < 1/3`.
Moreover Lemma 3.2(3) as stated gives only `J_w >= 30L`, which does not
imply `J_w >= m/(2h)` at all. So the minority-frequency computation
`1/60 + (1/3)(14/15) = 59/180` with gap `41/180` and exponent
`1681/270` is unjustified as written.

*Repair R1 (exact, verified in Block E).* Add the two-sided event
`J_w in [m/(2h), 2m/h]` to Lemma 3.2(3) — it is already budgeted in
Sec. 5.2 ("two-sided count concentration `1/1000`", the second `1/1000`
beside the `30L` J-union; total stays `<= 13/1000` if the two are
listed separately). Then `alpha, 1-alpha >= 1/5`, the differing-letter
mean is `>= 1/60 + (1/5)(14/15) = 61/300`, gap to `1/10` is `31/300`,
Hoeffding exponent `2J(31/300)^2 = 961L/750` at `J >= 60L` (the
conservative `2L/15` used in my Block E also suffices:
`(4H·1000)^{15} <= 2^{2L}` at `L = 400`, monotone by the coefficient
check). Replace `59/180, 41/180, 1681/270` accordingly in Sec. 4,
Block A and Block D `T8c2`. No other budget changes.

**Remaining recovery steps pass.** Common-coordinate plurality:
wrong only on a `7/15` deviation, Hoeffding `exp(-2J(7/15)^2)`, union
`<= 1/1000` (T8a; check `(6HL·1000)^{15} <= 2^{196L}`). Mean-`1/60`
letters exceeding `1/10`: gap `1/12`, exponent `5L/12` (T8c1).
Differing minorities: repaired above (T8c2). Orientation at `d = 2`:
`P(correct) = 65/72`, `P(wrong) = 19/600`, `EZ = 196/225` (my Block A);
Hoeffding for `Z in {-1,0,1}`, range 2, gives
`exp(-J(196/225)^2/2)` (T8d). Conditioning on the counts `J_w` makes
the cluster reads iid from the mixture with fixed `alpha`; the note
should say this one sentence. Pairs at distance 1 need no orientation;
distance-2 pairs get exactly the two variants on the success events.
No hard assignment is used, so the `1/30` bias never enters.

**Exact weights.** On the success event `|Ahat| = h` and `m_w = 1`, so
`thetahat_w = 1/|Ahat| = 1/h = m_w/h` with error `0`. Correct.

**Runtime.** Leader/second passes `O(mUL) = O(n_b L)` per block
(imported; `mU <= n_b`), summed `O(nL)`. Pair recovery scans each
cluster's reads once, `O(mL)` per block. Recovered centres per block
`<= 2 × survivors <= 2m` (survivors are reads among the `m` processed),
so hashing is `O(mL)` and sorting hashes costs `O(m log m)` with
`log2 m <= log2(60L) + log2 Kguard <= L` at `L >= 400` — the note
displays only the `Kguard` term; add the `log2(60L)` term (still
`<< L`). Majority over `nb = u+1` hashes is `O(u) = O(n)` by the
`u <= n` guard. Output `hL <= Bcap_G·L = O(nL)`: under the guards,
`Bcap_G^4 <= nL/(30000u) <= n^2/90000` gives `Bcap_G^2 <= n/300 <= n`
when `Bcap_G > L`, and `Bcap_G = L <= n` in the floor case; also
`log2 h <= L/25 + log2 L + 2 <= L`, so even explicit per-window weights
cost `O(hL)`. Undersampled inputs abstain after the guards. Two
specification repairs: **(R3a)** an empty block candidate (no surviving
clusters) must vote `ABSTAIN`, not vote the empty set — otherwise an
all-empty majority would make `thetahat_w = 1/|Ahat|` undefined
off-promise (on `R2_pair` success events this never occurs);
**(R3b)** state the weight encoding (uniform weight as the single pair
`(1, |Ahat|)` or implicit) and that `Bcap_G`/`Kguard` are computed by
the audited bounded-arithmetic guard architecture. **PASS with
repairs R1, R3.**

## 5. Item 4: membership, blindness, abstention

**Membership (the false status claim).** `R2_pair` is defined inside
`C_506 cap R2`, so `ceil(6L/5) <= h < K` and `C_506` membership hold by
definition. The claim "`R2_pair` is a subclass of `R2_open`, disjoint
from `W_band`/`H_gamma3`" (title, Sec. 0, ledger) is false for the
class as defined:

* *Paired part* (some component of size 2): `dmin <= 2`, below every
  tier threshold and the `W_band` threshold at all `L >= 400`
  (my Block H: slopes `8/25 > 29/100 > 13/50`, endpoints
  `2 < 127, 289, 1039, 159`). Hence paired truths lie in
  `R2 \ H_gamma3 = R2_open`. Correct.
* *All-singleton part* (no size-2 components): `dmin >= tau =
  8L/25 - 1`. But `tau` is the tier-A threshold (equality on
  `400 <= L < 1000`) and *exceeds* the tier-B/C thresholds
  (`8/25 > 29/100 > 13/50`; e.g. `tau(1000) = 319 > 289`,
  `tau(4000) = 1279 > 1039`). Hence singleton truths lie in
  `H_gamma3`, **not** in `R2_open`. The note's own Sec. 1.3 states
  exactly this ("truths in `R2_pair` with no pair component lie in
  `H_gamma3`"), contradicting its title/Sec. 0/ledger.
* The all-singleton part is nonempty, so this is a real
  counterexample class, not a vacuity: for `h = 2L` and a uniform
  random circular word, `(L-1)`-mer collisions have probability
  `<= 4^{-(L-1)/2}` per pair (graph exponent `>= ell/2` as in Lemma
  6.1's E2) and agreement `>= 17L/25 + 1` has probability
  `<= 3exp(-1849L/45000)` per pair (3-colouring as in E3 below); both
  unions are `< 1` at `L >= 400`. On the intersection all windows are
  distinct, pairwise distance `>= tau`, the de Bruijn graph is one
  cycle, so the word is in `C_506 cap R2` with `m_w = 1` and singleton
  components — a member of `R2_pair cap H_gamma3`.

*Repair R4.* Relabel throughout: "`R2_pair` (in `C_506 cap R2`) meets
`R2_open`; its paired part lies in `R2_open` and its all-singleton part
lies in `H_gamma3`." Delete "disjoint". Theorem 5.1 is unaffected: its
proof handles singleton clusters too, and restricted to the paired
part it is a statement inside `R2_open`.

**Two-close-start family (Lemma 6.1): valid after R2.** Matched pairs
are at distance exactly 1 (the differing offset is `j ≡ L - i (mod L)`;
the printed "`i + j = L`" misses `i = 0`, where `j = 0` — wording only,
finite Block G confirms distance 1 for all `4^6` words as evidence).
E2: the segment graph on `Z_L` has `ell >= ceil((L-1)/3)` edges,
exponent `ell - (#cycle components) >= ell/2` (each cycle has `>= 2`
edges), probability `<= 4^{-(L-1)/6}`, union endpoint/step exact
(my Block F). The de Bruijn deletion argument (unique repeated
`(L-1)`-mer `v0` at starts `1, L+1`; two paths; both Euler circuits
spell the same circular word up to rotation) is correct, as is
primitivity. **Defect 2 (E3 exponent):** with dependency degree
`<= 2`, three colour classes, deviation `>= 43L/100`, the derivable
crude Hoeffding bound is `3exp(-1849L/45000)` (per class:
`exp(-2(43L/300)^2/L)`), not `3exp(-1849L/22500)` as printed — the
printed exponent is twice the derivable one; shipped Block G checks
the wrong exponent (`1849·400/22500 >= 32`, whereas
`1849·400/45000 < 32`). *Repair R2:* replace the exponent by
`1849/45000` in Lemma 6.1 (E3) and Block G; the corrected endpoint
`6L^2 exp(-1849L/45000) <= 1/10` still holds at `L = 400` with exact
step (my Block F: `(60L^2)^{225}·10^{3698} <= 27^{3698}` and
`401^{90000}·10^{1849} <= 27^{1849}·400^{90000}`, using `e >= 27/10`).
Existence, `m_w = 1`, components = matched pairs, `6L/5 <= 2L < K`
(`3307^400 > 4·3136^400`, ratio `> 1`; my Block C) all stand.

**Blindness.** The procedure uses only reads and `(n, L, u)`:
`Bcap_G(n,L,u)`, `Kguard(L)`, `nb = u+1`. No `h`, no `B`. **PASS.**

**Abstention off the subclass: none.** Step 4 outputs any strict
majority candidate with no `VERIFY_u`-style certificate. On `F_L` the
procedure provably outputs `{A^L}` (Item 5) — a silent mis-decode of a
truth outside `R2_pair`. This does not violate `(SUP'_pair)`, which is
quantified over `R2_pair` only, and the note correctly leaves
`(P-sound)`/`(PSOUND)` untouched; but the procedure must not be sold
as abstaining correctly off-promise. Repair: state this explicitly at
Sec. 5.1/5.3 ("no off-promise soundness; `F_L` is mis-decoded").
**Verdict: FAIL for the literal membership/abstention claims;
PASS with repairs R2/R4 for the theorem and the family.**

## 6. Item 5: Lemma R and `F_L`

**Lemma R: PASS.** Re-derived independently: at `h' = h` every entry
(true or spurious) is within `1/(8Bcap) < 1/(2Bcap)` of an integer, so
`h` is accepted and rounding gives `m_w` / `0` (errors `<= 1/8`, no
ties); for `h' < h`, `gcd{m_w} = 1` (wspec Lemma 3.1) gives some
`w` with `dist(h'm_w/h, Z) >= 1/h` (in fact `>= h/gcd(h,h')`-denominator
`>= 1/h`), the count error is `<= h'/(8hBcap) <= 1/(8Bcap)`, so
`dist >= 7/(8Bcap) > 1/(2Bcap)` using `Bcap >= h`, and `h'` is
rejected. My Block G brute-forces it on small instances (finite
evidence only): all gcd-1 multiplicity vectors with sum `h <= 4`,
boundary errors `±1/(8hBcap)`, one spurious entry, `Bcap in {h, 2h}`,
`n in {1, 128}` — `min H_acc = h` and rounding correct throughout.
Conditional scope is stated correctly: *if* a future `(SUP')` gives a
superset with `1/(8hBcap)` accuracy, Lemma R + wlist Lemma 5.1 finish
the rounding. Not needed on `R2_pair` (error 0). No repair.

**`F_L`: PASS with repairs.** Membership `F_L in C_506 cap R2`
imported from lowdun Lemma 2.1 (audited); windows have `<= 3` non-`A`
letters (the four non-`A` positions `{L-1, L, L+1, 2L-1}` span `L+1`
positions either way round, so no length-`L` window contains all
four); pairwise distance `<= 6` by triangle inequality through `A^L`;
starts `0, L-1, L` give three distinct windows, so one threshold
component of size `>= 3`, `F_L notin R2_pair`, and `dmin <= 6 < tau`
puts it in `R2_open`. Finite data at `L in {400, 401, 500, 1000}` in
my Block G is evidence; the gap argument is the proof. Failure
mechanism: per-read capture bound
`2^{-7L/50}(1321/537)^6`, union endpoint `<= 1/64` (my Block D);
inside the single cluster a specific non-`A` letter has mean
`<= 7/300`, Hoeffding coefficient `529/375 > 1` at `m >= 60Lh`
(my Block G), so `A` is the unique letter above `1/10` at every
coordinate with probability `>= 1 - 1/1000` and recovery outputs
`{A^L}` — not a window (circular `A`-runs are `L-1, L-3`). Two repairs
(R5): state the promise scale (`n >= C_0 N*`, `B >= 2L`, so the guards
pass, `m >= 60Lh`, the seed survives pruning), and add the majority
assembly: per-block bad probability `>= 1 - 1/64 - 1/1000`, so by
Markov on the number of non-bad blocks the wrong candidate wins with
probability `>= 1 - 2·(1/64 + 1/1000) > 1 - 1/16`. Scope is correctly
route-only: this certifies failure of the Sec. 5.1 clustering route
on `F_L`, not a refutation of `(SUP')`; the lowdun Theorem 3.4 pair
bound is orientation only. **PASS with repair R5.**

## 7. Item 6: status labels, finite checks, shipped verifier

**Shipped verifier reproduced exactly:**
`ALL BLOCKS PASS (25466 exact checks)` (Blocks A–G, Block E reporting
3880 of 4096 good at `L = 6`). My verifier: 109354 exact checks.
Finite parts (shipped Blocks E/F; my Block G analogue/`F_L` instances/
Lemma R brute force) are labelled evidence/illustration in both, and
no claim rests on them — the `L = 6` analogue is not an instance of
any `L >= 400` statement and is used only as mechanism evidence.
**PASS.**

Status repairs (consolidated):

* **R1** (Item 3): two-sided count event into Lemma 3.2(3); `alpha in
  [1/5, 4/5]`; constants `61/300, 31/300, 961/750` (or conservative
  `2L/15`) replacing `59/180, 41/180, 1681/270` in Sec. 4, Blocks A/D.
* **R2** (Items 4/6): E3 exponent `1849/22500 → 1849/45000` in Lemma
  6.1 and shipped Block G (endpoint/step as in my Block F).
* **R3** (Item 3): empty block candidate votes `ABSTAIN`; weight
  encoding + `Bcap` computation one-liners; `log2(60L)` term in the
  sorting bound.
* **R4** (Item 4): relabel membership (paired part in `R2_open`,
  singleton part in `H_gamma3`); delete "disjoint"; fix title, Sec. 0,
  Sec. 10, ledger.
* **R5** (Item 5): `F_L` failure stated at promise scale with the
  majority assembly line.
* **R6** (Item 1): "Clust run unchanged" → "clustering passes
  unchanged; plurality majority replaced by pair recovery".
* **R7** (Item 2): coefficient display sign
  (`(17/25)(9/25) - (8/25)(3/2) = -147/625`).
* **R8**: qualify "exact boundary": the boundary is exact as the
  subclass definition and `F_L` certifies failure of *this* procedure
  outside it on that family; it is not proved that every truth outside
  `R2_pair` defeats the procedure, and `(SUP')` outside remains open —
  as Secs. 7–8 already say. Also state `B > L` explicitly in
  Theorem 5.1's proof.

Correct as stated: `(SUP')` on all of `R2_open` OPEN and not refuted;
`(SUP)` false as stated (cited to the supalg refutation, not relied
on — its separate audit now exists, which only strengthens the
citation); `(PSOUND)`, `X8'`, milestone 2 open; no Lean/milestone
claim; `r = 0` discharges the supaudit `r <= 3` schema caveat and
`C_0 c_B = 30000 = Gamma` discharges its `Bcap_G >= B` caveat.

## 8. What survives after repairs

`(SUP'_pair)` on `R2_pair` as defined in Sec. 1.3 (hence on its paired
part inside `R2_open`): `C_0 = 1575000000`, `r = 0`, `|Ahat| = h <=
Bcap_G`, exact weights, probability `>= 1 - 2^-u`, worst-case `O(nL)`,
length- and `B`-blind. Lemma R (conditional superset rounding).
Lemma 6.1 nonemptiness (paired family in `R2_open` for every
`L >= 400`). Lemma 7.1 route obstruction on `F_L` at promise scale.
Open unchanged: `(SUP')` on `R2_open \ R2_pair`, unequal
multiplicities, `(PSOUND)`, full `X8'`, milestone 2.

## Ledger

* **Question.** Independently audit the paired-subclass `(SUP')` note
  (#506 milestone 2, exactly `epsilon = 1/20`): imports at scope,
  clustering tails/factors/constant `1575000000`, exact recovery and
  `O(nL)` runtime under `m_w = 1`, membership/blindness/abstention,
  Lemma R and the `F_L` obstruction, status labels and finite checks.
* **Result.** No counterexample to Theorem 5.1 on `R2_pair` as defined.
  Two repairable proof gaps (mixing weight `alpha >= 1/3` false from
  the stated event — counterexample `alpha = 1/5`; E3 exponent twice
  the derivable bound), both closed by exact replacement constants
  inside the existing budgets. One false status claim: `R2_pair` is
  not a subset of `R2_open` disjoint from `H_gamma3` — the singleton
  part lies in `H_gamma3`; the paired part (the new content, nonempty
  for every `L >= 400`) lies in `R2_open`. The procedure is length- and
  `B`-blind with no off-promise soundness (mis-decodes `F_L`).
  Repairs R1–R8 listed. `(SUP')` on `R2_open`, `(PSOUND)`, milestone 2
  remain open; no lower bound claimed.
* **Epistemic class.** Independent audit: analytic re-derivations
  (proved), exact finite computations (evidence only where labelled),
  status/import review. No Lean, no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  definitions of the audited note Sec. 1.1; audited imports at their
  scopes; `u >= 3` integer.
* **Evidence.** Secs. 2–7 above;
  `docs/research/verify_506_r2_sup2_audit.py` (109354 exact checks);
  shipped verifier reproduced: `ALL BLOCKS PASS (25466 exact checks)`.
* **Failed approaches.** Breaking the three-point factors (exact
  enumeration agrees); the `s = -2` counting replacements (valid);
  the scale/guard/majority chain (exact); Lemma R rejection step
  (brute force agrees); the `F_L` gap argument (valid). Successful
  breaks: the `alpha >= 1/3` implication (ratio counterexample
  `1/5`), the E3 Hoeffding exponent (factor 2), and the
  `R2_pair ⊆ R2_open` status claim (singleton part in `H_gamma3`,
  nonempty by a random-word existence argument).
* **Recommended next packet.** Apply repairs R1–R8 to the sup2 note
  and its verifier (Blocks A/D/G constants), then integrate
  `(SUP'_pair)` as the paired-part completeness branch with an
  explicit no-soundness tag. Next mathematical steps unchanged:
  unequal multiplicities via soft pair weights + Lemma R; size-3
  components at diameter `<= 2`; a non-clustering statistic or a
  certified `(SUP')` refutation for `F_L`-type truths.
* **Branch and commit.** `research/506-s50-s2audit-20261212`, based on
  `origin/optimal-noisy`; this note and its verifier are committed on
  the branch (signed), not merged.
