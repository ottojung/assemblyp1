# Independent audit of `lemmaw-near-506.md` (#506 milestone 2, leaf O7, `o7nearaudit` packet)

Status: **independent audit review; no Lean, no milestone completion.**
It audits [lemmaw-near-506.md](lemmaw-near-506.md) and its companion
verifier [verify_506_lemmaw_near.py](verify_506_lemmaw_near.py) as
shipped on `origin/research/506-s50-o7near-20261216` (tip `2798cf55`).
This audit branch is based on that packet branch with
`origin/optimal-noisy` merged in. Exactly `epsilon = 1/20`; the scope
lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
applies unchanged (milestone 2, primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching
allowed, `n` iid uniform-start oriented reads of common length `L`, the
estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM
`O(nL)` for `n >= 1` including preprocessing and output).

Audit verifier, written for this review with no code shared with the
packet's verifier:
[`verify_506_lemmaw_near_audit.py`](verify_506_lemmaw_near_audit.py)
(standard library only; integers and `Fraction`s only; no randomness;
no floating point in any decision; `154303` exact checks; blocks
[1] channel algebra and sum-zero contraction, [2] exhaustive Gap Lemma
instances, [3] two-run and same-length partner instances, [4]
obstruction parameters, [5] NearPos inequalities, [6] runtime, [7]
DF floors, [8] dispatch/delta conversion, [9] text/scope).

Labels as in the packet note: **PASS**, **PASS with repairs**,
**FAIL**; **proved**, **imported audited**, **verified finite**,
**evidence**, **open**.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem NearNF: class NF precisely defined; every noisy width-`L` coordinatewise check with candidate-only subsets and read-independent thresholds fails at `B = 2L+12` for all `C` (completeness forces `tau_w >= q_g(w)`; wrong same-length and cross-length candidates accepted with probability `>= 7/8`); extends SpanObs `SN`/`PN_c` | **PASS with repairs** (R-NEAR-1: the SpanObs subsumption is only for candidate-only subsets; the NF theorem itself is correct) |
| 2 | Theorem NearDF: class DF; `tau_w < p_g(w) - e^{-L/10}` fails completeness; all `tau_w >= p_g(w) + e^{-L/10}` fail soundness; residual window is the open `mu`-condition | **PASS with repairs** (R-NEAR-2: mixed thresholds are not covered by the trichotomy; R-NEAR-3: `mu`-condition is sufficient, not exactly necessary, and the constants disagreed) |
| 3 | Theorem NearPos: `Psi_{lag1}` worst-case `O(nL)`; same-length Lemma W at `C1 = 8 x 10^13` (`5 C1` arbitrary `delta`) on `H2^{sl}`; cross-length on `lcm <= Lambda` with the `h_min` condition and sharp gap `1/lcm` | **PASS with repairs** (R-NEAR-4: `H2^{sl}` must be restricted to tested lags; R-NEAR-5: the `h_min >= 1` remark holds only at moderate `L`; the theorem, constants, gap and runtime are correct) |
| 4 | Imports (J1), (J3)--(J6), (J8), (J10), (J11) at their audited scopes; width-9 recovery labelled unaudited and not relied on | **PASS** |
| 5 | Scope: Lemma W in general and O7 stay OPEN, E27 unchanged, no general lower bound (obstructions cover exactly NF/DF), no other leaf upgraded | **PASS** |
| 6 | Packet verifier rerun: `3295` checks test the stated claims and are not vacuous | **PASS with repairs** (two checks were tautologies; replaced, count unchanged) |

AUDIT-STATUS: <<item 1 **PASS with repairs** (R-NEAR-1: the SpanObs subsumption is narrowed to candidate-only subsets - SpanObs also allows read-dependent subsets, which are outside NF; Theorem NearNF itself, its completeness forcing and the 7/8 soundness failure, is correct); item 2 **PASS with repairs** (Lemma DF-small and DF-large correct; R-NEAR-2: the trichotomy misses mixed thresholds - a threshold above the window is inert on the far event and does not by itself fail soundness, so the necessary form is tau_w >= p_g(w)-e^{-L/10} for all tested w with at least one in-window threshold; R-NEAR-3: the mu-condition is sufficient by Hoeffding and necessary only up to constants, and §0's 4 disagreed with §3.3's 2 sqrt(32); the exact constant is open); item 3 **PASS with repairs** (R-NEAR-4: H2^{sl} must require a differing profile at a tested lag k in [1,L-1]; R-NEAR-5: h_min >= 1 simplifies (HMIN) only at moderate L (L z0/u <~ 5 x 10^5), not in the huge-L obstruction range; runtime O(nL), the C1 = 8 x 10^13 / 5 C1 delta-uniform bounds, the 1/lcm gap and the h_min threshold are correct); item 4 **PASS** (imports (J1),(J3)-(J6),(J8),(J10),(J11) at their audited scopes; width-9 recovery labelled unaudited and not relied on); item 5 **PASS** (Lemma W in general and O7 stay OPEN, E27 unchanged, no general lower bound, no other leaf upgraded); item 6 **PASS with repairs** (packet verifier reruns OK (3295 exact checks); two checks were tautologies (`or True`) and are replaced by substantive ones with the count unchanged; independent audit verifier 154303 exact checks, no shared code)>>

Lemma W and O7 stay **OPEN**; E27 keeps its label.

## 1. Repairs

All repairs are applied inline in [lemmaw-near-506.md](lemmaw-near-506.md)
with dated notes and summarised in its appendix.

**R-NEAR-1 (2026-12-16, SpanObs subsumption).** Theorem SpanObs's classes
`SN`/`PN_c` allow a read-dependent subset `T(g)` and read-dependent
thresholds ([lemmaw-span-506.md](lemmaw-span-506.md) §4, class
definition). Class NF here requires `T(g)` to be a function of `g`
alone. The completeness-forcing argument genuinely needs that: a
read-dependent `T` could drop `w` exactly when `qhat(w) = 0`, so
`E_w` would not imply rejection and `tau_w >= q_g(w)` would not follow.
Hence the sentence "Theorem SpanObs's `SN`/`PN_c` are subsumed" is
narrowed to their candidate-only-subset members; the threshold
extension (from the floors `3z/n`, `c sqrt(q_g(1-q_g)z/n)` to every
read-independent threshold) is correct. Read-dependent variants remain
outside NF (note §6 item 2) and are not obstructed here.

**R-NEAR-2 (2026-12-16, DF trichotomy and window).** The theorem's
trichotomy "either has a tested threshold below the window, or has all
tested thresholds above it, or lies entirely in the window" misses the
mixed case (some above, some in the window). A tested threshold
`tau_w >= p_g(w) + e^{-L/10}` is *inert* on the far event `F_w`: there
`|Pdec(w)| <= e^{-L/10}` and `|Pdec(w) - p_g(w)| <= p_g(w) + e^{-L/10}
<= tau_w`, so that coordinate accepts and cannot drive rejection. A
mixed check can therefore be complete and sound if an in-window
coordinate separates, so the earlier "must have every tested threshold
in the window" is too strong. The repaired statement is: every tested
threshold is `>= p_g(w) - e^{-L/10}` (else Lemma DF-small fails
completeness), and at least one is `<= p_g(w) + e^{-L/10}` (else
Lemma DF-large fails soundness); separation is governed by the
in-window coordinates. Lemma DF-small and Lemma DF-large themselves are
correct.

**R-NEAR-3 (2026-12-16, `mu`-separation).** With `ell_w = p_g(w) -
tau_w`, completeness gives `ell_w <= mu_g(w) + t_0` (`t_0 = eps_L
sqrt(32/n)`), and rejection under `S` with probability `> 1/8` requires
`mu_S(w) < ell_w - t_0`. The two together give `mu_S < mu_g`; a positive
margin of order `eps_L/sqrt(n)` follows from the sharper tail exponents
available on each side, but not the displayed `2 sqrt(32) eps_L/sqrt(n)`.
That value is a *sufficient* condition for placing a separating
threshold between the two means (Hoeffding at `t_0` on both sides). The
note's §0 said "requires ... `4 e^{-L/10}/sqrt(n)`" while §3.3 said
`2 sqrt(32)`, so the two constants disagreed; both places now state the
sufficient form `2 sqrt(32)` and record that the exact constant is
open. This is a repair of a label and constant, not of the open status:
the window condition remains **open**.

**R-NEAR-4 (2026-12-16, `H2^{sl}`).** `Psi_{lag1}` tests only lags
`1 <= k <= L-1`. A same-length pair whose clean pair profiles differ only
at a lag `k >= L` is indistinguishable to the check, so `H2^{sl}` is now
defined with "differ at some tested lag `1 <= k <= L-1` and cell". This
matches the lags used in the Gap Lemma application and in the
cross-length corollary.

**R-NEAR-5 (2026-12-16, `h_min` remark).** The note said that "for the
`L` in the obstruction range" the condition `h_min >= 1` suffices. Since
`60000 K_* L z0/(C1 u)` grows like `7.3 x 10^{-7} L z0`, `h_min >= 1`
suffices only while `L z0/u <~ 5 x 10^5` (about `L ~ 6 x 10^4`). The
obstruction theorems need astronomically large `L` (the (T-D) threshold
already exceeds `10^20`), where (HMIN) is a genuine restriction. The
remark is narrowed accordingly; the `h_min` condition and its threshold
identity are correct.

## 2. Detailed findings

### 2.1 Theorem NearNF (item 1)

Class NF is defined precisely in §1.1: `T(g) subset supp(p_g)` with
`T` a function of `g` only, thresholds `tau_w = tau(g,w,n,u,L) >= 0`
deterministic, acceptance `|qhat(w) - q_g(w)| <= tau_w` for all
`w in T(g)` plus the header. The proof is correct:

- If `T(g)` is empty the check accepts whenever the header passes, and
  the header does pass at `n_L` (§1.2), so soundness fails at once.
- Otherwise completeness at truth `g`, candidate `g` (both in
  `C_506(L)`, `h = m' <= B_L`) gives `Pr_g[accept] >= 7/8`. On
  `E_w = {no read equals w}`, `qhat(w) = 0`, and
  `Pr_g[E_w^c] <= n_L q_g(w) <= n_L (19/20)^L <= 1/8` by (T-N), so
  `tau_w < q_g(w)` would give `Pr_g[accept] <= 1/8 < 7/8`. Hence
  `tau_w >= q_g(w)` on `T(g)`.
- Under truth `S_L`, the intersection `E` of the `E_w` has probability
  `>= 1 - n_L m' (19/20)^L >= 7/8` by (T-N); on `E` the deviation at
  each tested `w` is exactly `q_g(w) <= tau_w`, so the wrong candidate
  `g` is accepted with probability `>= 7/8 > 2^{-3}`.

The candidates `g'_L = A^(L+5)G` and `g_L = A^(L+12)C A^(L-2)C` are in
`C_506(L)` by (J6)/R-SPAN-6 and are not rotations of `S_L`. The
`n_L = ceil(4 C0 B^4(B+3)) >= C0 N*(B,L,1/8)` step is (J5), and
`n_L <= 5121 max(C0,1) L^5` is verified. The only overstated sentence is
the SpanObs subsumption (R-NEAR-1).

### 2.2 Theorem NearDF (item 2)

Lemma DF-small: on `F_w` (all reads at Hamming distance `> L/25` from
`w`), `|Pdec(w)| <= e^{-L/10}`; `Pr_g[F_w] >= 1 - n_L e^{-L/1250} >=
15/16` by (J10) and (T-D). If `tau_w < p_g(w) - e^{-L/10}` then the
deviation is `> tau_w` on `F_w`, so completeness fails. Correct.

Lemma DF-large: for `tau_w >= p_g(w) + e^{-L/10}`, on the intersection of
the `F_w` (probability `>= 1 - n_L |T(g)| e^{-L/1250} >= 7/8` by (T-D)),
the deviation is at most `p_g(w) + e^{-L/10} <= tau_w`, so the check
accepts under every truth. Correct, given the header passes.

The window analysis is where R-NEAR-2/R-NEAR-3 apply. The Hoeffding
bound conditioned on `cap_i F_w` is correct (iid reads, summands bounded
by `eps_L`), `|mu_x| <= eps_L` is correct, and the completeness step
`ell_w <= mu_g + t_0` is correct. The derivation after it overstated the
conclusion; the repaired text states the sufficient condition and keeps
the exact constant open. The note correctly does not claim any
obstruction inside the window.

### 2.3 Theorem NearPos (item 3)

I re-derived the check and its analysis:

- **Runtime.** `M = 16(L-1)` coordinates. Header `L <= m <= U`. If the
  header passes, `G m^4 u <= nL`, `m >= L >= 2`, so `L^3 <= n/(Gu) <= n`
  and `m^4 <= nL <= n^2`, hence `m <= n`. Candidate pair marginals cost
  `O(mL) <= O(nL)`, the reads cost `O(L)` per read for all lags, and each
  of the `16(L-1)` exact integer threshold comparisons is `O(1)` word
  operations. Header-failing inputs cost `O(log(n+L+1)) <= O(nL)`. The
  `U` binary search is over `[0,n+L+1]` with 4th powers of `O(log(nL))`
  bits, so it is `O(1)` words per step. Correct.
- **Moments.** `E_S X(k,a,b) = q_S(k,a,b)` and `Var = q(1-q) <= 1/4`;
  `z0 = u + ceil(log2(64(L-1))) + 1 >= ln(4M2^u)` since `ln t <= log2 t`
  and `ln 2 < 1`. (J1) then gives the simultaneous event with
  probability `>= 1 - 2^{-u}`.
- **Completeness (Lag-a').** For `g in [S]`, `q_g = q_S`. If
  `sigma^2 >= 16 z0/n` the variance floor gives
  `24(s^2+2z0/n) >= 3 sigma^2 >= 2 sigma^2`; otherwise the mean bound is
  `< (sqrt(32)+2/3) z0/n < (sqrt(48)+3) z0/n <= tau`. Correct.
- **Soundness (Lag-b').** On the event,
  `|q_S - q_g| <= (sqrt2+sqrt48) sqrt(sigma^2 z0/n) +
  (2/3+sqrt96+3) z0/n`, and
  `sqrt2+sqrt48 <= 17/2 < 21/2`,
  `2/3+sqrt96+3 <= 202/15 < 27/2` (all exact). Correct.
- **Gap Lemma.** I verified it exhaustively for all primitive binary
  circular words of lengths `2..6`, every lag `1 <= k < min(h,m)`, with
  the full 4-letter channel: whenever the clean pair profiles differ,
  some clean cell is `>= 1/lcm`, the clean `L2` norm is `>= 1/lcm`, and
  some noisy cell is `>= 49/(225 lcm)` (and `>= 49/(225h)` when
  `h = m`). The eigenvalue argument is correct: `K (x) K` has minimum
  eigenvalue `(14/15)^2` on the sum-zero subspace (verified exactly via
  the decomposition `D = a(x)1 + 1(x)b + E`).
- **Constants.** `K_* = 22325625/9604 <= 2400`, `6075/49 <= K_*`,
  `(COND)` same-length on `L = 2..500` and at `L = 10^4,10^5,10^6`,
  `lcm <= Lambda` on the two-run family, and the `h_min` identity
  `(B^2/Lambda)^2 = 60000 K_* L z0/(C1 u)` all check exactly.
  `C1 = 8 x 10^13 = (4/3) G 60000`, so (J4) gives `U >= B`.
- **Delta conversion.** At `u = ceil(log2(1/delta))`, `2^{-u} <= delta`
  and `u - log2(1/delta) in [0,1)`, so (J8) gives
  `N*(B,L,2^{-u}) <= 5 N*(B,L,delta)`; `5 C1` follows. Correct.
- **Cross-length.** `lcm <= Lambda` gives `(COND-cross)`; the `h_min`
  argument `lcm(h,m) <= hm/h_min <= B^2/h_min` is correct under equal
  width-9 rational spectra, and `1/lcm` is indeed sharper than the
  `1/(hm)` of psound-lag §6. The residual `{lcm > Lambda}` stays open.
- **Class definitions.** The only precision defect is the missing lag
  range in `H2^{sl}` (R-NEAR-4).

### 2.4 Imports (item 4)

Each import was checked against its source:

- (J1) Lemma Z1 of [psound-nonspread-506.md](psound-nonspread-506.md)
  §2.3, with `b = 1`, exactly the displayed studentised Bernstein form.
- (J3) `N* >= c_B B^4 t/L` with `c_B = (ln2)/(684 v5) > 1/60000` is the
  adjacent-length bound of
  [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
  §7 (there in the direct `B^4` form, `h' = B`, `g = B-1 >= B/2`; this is
  not the `(B-1)^4` nstar form, and both are valid; the audited value is
  `c_B = 1/52500`, so `1/60000` is safe).
- (J4) is composition3 §X1' item 3; the `U` here uses `u`, which equals
  `ti` in every application (dyadic `delta = 2^{-u}`, or
  `u = ceil(log2(1/delta))`), so the `ti <= (4/3)t` step applies.
- (J5) Lemma Upoly `N* <= 4B^4(B+u)` of
  [psound-wide-506.md](psound-wide-506.md) §4.1.
- (J6) Proposition 4.1 of psound-wide §4.2; the `g'_L` singleton fibre
  is R-SPAN-6 of [lemmaw-span-506.md](lemmaw-span-506.md) §4.
- (J8) X2'(c) of [composition3-promise-506.md](composition3-promise-506.md)
  §X2'.
- (J10) Lemma Typ and (J11) Lemma F2 of lemmaw-span §3 (with the
  R-SPAN-1 support restriction).
- Width-9 recovery: labelled unaudited in §5/§8 and not imported. This
  label is conservative (`b-gt-l-audit` item 12 PASSes Corollary B while
  [lemmaw4-506.md](lemmaw4-506.md) calls it unaudited); either way it is
  not relied on here.

### 2.5 Scope (item 5)

The note states "Lemma W in general and O7 remain **OPEN**", "E27 keeps
its label", "no general lower bound", and "no other leaf is upgraded".
The obstructions are exactly for the named classes NF/DF (read-independent
thresholds, candidate-only subsets) and the positive result is exactly on
the named classes `H2^{sl}` / `lcm <= Lambda`. The gap map's E27 entry is
untouched (`LABEL: OPEN`). No leaf is upgraded.

### 2.6 Packet verifier (item 6)

`python3 docs/research/verify_506_lemmaw_near.py` prints
`OK (3295 exact checks)` in well under a second. I inspected all eight
blocks: they use exact integers/Fractions, no randomness and no floating
point in decisions. Two checks were tautologies:

- `chk(not ok(10 ** 6) or True, "search sanity (inert)")` (block [D]);
- `chk(u == 3 or ... or u < 3 or True, "u minimality form")` (block [H]).

They are now replaced by substantive checks (`L = 10` is below the (T-N)
threshold; `u >= 3` and `2^{-(u-1)} > delta`), so the count remains
`3295`. The remaining checks are substantive: exact channel inverse and
gap constants, rational `e`/`ln`/Chernoff bounds, finite two-run spectra,
pair cells and fibres, (T-N)/(T-D) at explicit thresholds, (COND) grids,
runtime instances, (A1)/(A2) thresholds and delta conversion. Several
checks are weak-but-true instances of the definitions (e.g. the
`z0 >= 3 + ceil(log2)` line follows from the definition); the
all-parameter statements are proved in the note and the sharp finite
content is rechecked independently in the audit verifier.

## 3. Independent audit verifier

`python3 docs/research/verify_506_lemmaw_near_audit.py` prints
`OK: 154303 independent audit checks` in about 25 s. It shares no code
with the packet verifier and re-derives:

- the channel inverse, the `K = (14/15)I + (1/60)11^T` decomposition,
  the per-position moments `V = 3307/3136`, `U0 = 59/3136`, Lemma F2
  exhaustively at `L = 2,3`, and the sum-zero `(14/15)^2` contraction;
- the Gap Lemma by exhaustive pairs of primitive binary circular words,
  `h,m <= 6`, all lags, with the full channel (clean cell and `L2` gaps
  `>= 1/lcm`, noisy cell gap `>= 49/(225 lcm)`);
- the two-run and `g'_L` instances: `D_9` proportionality, `A^L` counts
  `6`/`13`, exact noisy `CC` cells, the `1/m` width-`L` gap, primitivity,
  the Parikh fibre, and order-2 separation `>= 1/h`;
- `n_L <= 5121 C0' L^5`, the header at explicit sizes, `(T-N)` directly
  at `L = 3000,4000,8000` and by minimal exact binomial thresholds for
  `C0 in {1,10^6}`, and the exact `(T-D)` threshold identity;
- `(COND)`, `Lambda`, the `h_min` identity and its moderate-`L`/large-`L`
  regimes, `C1 = (4/3) G 60000`, all on exact grids;
- the runtime implications, the `(A1)`/`(A2)` minimal thresholds, and
  the delta conversion;
- text/scope checks: the five repair tags are in the note, the gap map
  carries the audit entry and the `AUDIT-STATUS`, E27 keeps `OPEN`, and
  this review ends with the required line.

## 4. Conclusion

The packet's mathematical core is correct: NearNF is a valid obstruction
for class NF, NearDF is a valid two-sided obstruction outside the window
(with the window left open), and NearPos is a valid `O(nL)` positive
result on `H2^{sl}` and on the `lcm <= Lambda` cross-length class with
`C1 = 8 x 10^13`. Five statements needed narrowing (R-NEAR-1--R-NEAR-5),
none of which changes a proved inequality or upgrades a leaf. Lemma W in
general and O7 remain **OPEN**; E27 keeps its label.

Overall for merge into `optimal-noisy`: **PASS with repairs**
