# Support recovery for VOTE's block data: exact verdicts for `(DET)`, `(MAR)`, the guard and `(I)` at the ladder, with obstructions (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **research note, partial result; exact evaluation and obstructions.**
Session 50, 2026-12-21, branch `research/506-s50-o2support-20261221`, based on
`origin/optimal-noisy` at `2a2e8172`. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion.
**`(SUP')` on all of `R2_open`, `(P-complete)` and `(P-sound)` on
`R2_open`, `(PSOUND)`, `X8'`, `O2` and milestone 2 remain open; no leaf is
upgraded.** This note is **unaudited**; its labels are the note's own.

This note is the `O2` packet on the support-recovery half
`(DET)`/`(MAR)`/guard/`(I)` that supplies `VOTE`'s block data
([x10-o2-agg-506.md](x10-o2-agg-506.md) Sec. 4.1 and Sec. 6 item 3, after
`R-O2A-6`; [x10-o2-sup-506.md](x10-o2-sup-506.md) Sec. 6 and the
recommended next packet; [x10-o2-mid-506.md](x10-o2-mid-506.md) Sec. 6).
It builds on the repaired forms of
[r2-sup3-506.md](r2-sup3-506.md) (audits [r2-sup3-audit-506.md](r2-sup3-audit-506.md),
[r2-sup3-reaudit-506.md](r2-sup3-reaudit-506.md), repairs `R1-R14` in force),
[r2-sup5-506.md](r2-sup5-506.md) (repairs in force), and the `O2` series
[x10-o2-win-506.md](x10-o2-win-506.md) (`R-O2W-1..8`),
[x10-o2-sup-506.md](x10-o2-sup-506.md) (`R-O2S-1..4`),
[x10-o2-agg-506.md](x10-o2-agg-506.md) (`R-O2A-1..8`),
[x10-o2-mid-506.md](x10-o2-mid-506.md) (`R-O2M-1..7`),
[x10-o2-qs-506.md](x10-o2-qs-506.md) (`R-O2Q-1..10`),
[x10-o2-threshold-506.md](x10-o2-threshold-506.md) (`R-O2T-1..9`),
[x10-o2-polylog-506.md](x10-o2-polylog-506.md) (`R-O2PL-1..5`) and
[x10-o2-constant-506.md](x10-o2-constant-506.md) (`R-O2C-1..8`).
It does not reopen any recorded failed approach.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output).

Companion finite check:
[`verify_506_x10_o2_support.py`](verify_506_x10_o2_support.py) (standard
library only; exact `int`/`Fraction` arithmetic; logarithms as rational
brackets from a positive `atanh` series with a geometric remainder; no
floating point in any decision; no randomness; every block fatal on failure;
a mutation block that requires real checks to fail on semantically changed
inputs). It checks the finite instances and the exact arithmetic of
Sec. 2-Sec. 6; it checks no analytical proof.

## 0. Verdicts, in packet order

| # | Condition | Verdict at VOTE's block data |
|---|---|---|
| 1 | guard `U >= Bcap_eff`, `m >= 60 L Bcap_eff` | **PROVED** at the promise scale for every `R2` truth (Theorem 3.1, re-derived from [r2-sup3-506.md](r2-sup3-506.md) Lemma 4.5; exact at the ladder). |
| 2 | `(MAR)` | **PROVED at the three ladder instances** on the clustering event (Theorem 5.1, exact margins): `26 J_min/h^2` is at least `444.5`, `666.7`, `889.0` against `412.48`. Uniform over VOTE's class is **OPEN** (no uniform proof; the route obstruction of `R4`/Remark 7.1a is for general `R2`, and it is not instantiated in VOTE's class here). |
| 3 | `(DET)` | **REFUTED at `V_2`** at `u = 3` at the reference promise scale: conditional on the clustering event it fails with probability at least `1 - e^{-688483}` (`1 - 13/1000 - e^{-688483}` unconditionally, Theorem 4.1 and R-O2SU-1). **PROVED on an event at `V_3` and `V_4`**: conditional failure at most `400 e^{-718490}` resp. `400 e^{-10491751}` (add `13/1000` unconditionally). Hence not proved as an all-block condition for VOTE's block data. |
| 4 | `(I)` | **REFUTED at `V_2`, `V_3`, `V_4` for every admissible parameter** `m <= 60 L Kguard`, `M_G <= h`, `Bcap_eff >= h`: the mass term alone exceeds the threshold, with exact ratios at least `19.5`, `101.4`, `326.4` (Theorem 6.1). This is uniform in `n`, `B` and `u`. |

Consequences for the packet:

* The four conditions are **not** all provable for VOTE's block data. The
  exact obstructions are `(DET)` at `V_2` and `(I)` at every ladder instance;
  the guard is proved and `(MAR)` is proved at the ladder instances.
* `(I)` concerns the **weight clause** of `(SUP')`. `VOTE`'s own block data
  `(v, X_v, Y_v)` needs no weights once `v` is known (Sec. 1.1), so the `(I)`
  obstruction does not by itself obstruct VOTE's data. `(DET)` at `V_2` does obstruct the [r2-sup3-506.md](r2-sup3-506.md)
  route there, but `V_2` lies in `R2_pair`, where `(SUP')` is already proved
  ([r2-sup2-506.md](r2-sup2-506.md) Theorem 5.1, imported audited), so the
  goal at `V_2` is supplied independently.
* At the **pair of words** `S`, `T`, on the rung `V_3 = S` (a triangle
  component, not in `R2_pair`), the
  guard, `(DET)` and `(MAR)` hold on an explicit event. Conditional on the
  audited Theorem 7.1 of [r2-sup3-506.md](r2-sup3-506.md) -- whose Lemma 5.2
  has the recorded sketch gap for its fluctuation term -- this gives
  `Ahat = A_S` and hence `(v, X_v, Y_v)` (at `V_c` the support determines the
  `(L-2)`-profile: the `c` occurrences of `v` have distinct left and right
  extensions and every other middle occurs once, so counting the windows per
  middle recovers the multiplicities). The remaining obstruction there is
  `(I)` for the weights, not the support.
* `O2` stays **OPEN**: the support half on `R2_small` for classes outside
  `R2_pair` and the weight accuracy are not closed.

R-O2SU-6 (audit, 2026-12-21). At `V_3` the step from `Ahat = A_S` to
`(v, X_v, Y_v)` needs the support-to-profile argument now displayed, and
"the pair" is disambiguated from a pair component: it is the pair of words
`S`, `T` on a rung whose components are triangles.

Nothing open is called proved. No lower bound for general `O(nL)` word-RAM
algorithms is claimed. The finite computations are evidence for the listed
instances only.

Labels: **proved here** is a mathematical argument in this note; **imported
audited** a statement of a merged note with its recorded audit status;
**computed exact** a finite exact computation, evidence for the listed
instances only; **open** no proof.

## 1. Setting: VOTE's block data and the four conditions

### 1.1 VOTE's block data

`VOTE` ([x10-o2-agg-506.md](x10-o2-agg-506.md) Sec. 4.1) is the endpoint
aggregation on the *one-repeated-block class*: a simple profile with exactly
one repeated `(L-2)`-mer `v` of multiplicity `c in {2,3,4}`, all other
`(L-2)`-mers of multiplicity one, plus the hypothesis `(H_v)` (every window in
the component of a `v`-window has middle `v`). Its input is `L`, the **exact
block data** `(v, X_v, Y_v)` of the exact `(L-2)`-profile -- `X_v` the left
extensions, `Y_v` the right extensions, `|X_v| = |Y_v| = c` -- and the reads;
it outputs the block permutation `sigma : X_v -> Y_v`.

**What supplying the block data means.** `(SUP')` outputs `Ahat supseteq A_S`
with weights `thetahat_w` within `1/(8hBcap)` of `m_w/h`; the superset-scope
minimal-multiple rule of [r2-sup2-506.md](r2-sup2-506.md) Sec. 6.1 Lemma R
(audited) then returns the exact multiplicities `m` and `h` on `Ahat` (the
equality-scope [r2-sup3-506.md](r2-sup3-506.md) Lemma 6.5 applies on the event
`Ahat = A_S`), hence the exact `(L-2)`-profile (it is the multiset of the
windows' middles), hence `v`, `X_v`, `Y_v`. This is the support-recovery half
of `(SUP')` ([r2-sup3-506.md](r2-sup3-506.md) Sec. 7). The weight clause --
recovering `m_w` and `h` -- is a stronger requirement; `VOTE` itself needs
only `(v, X_v, Y_v)`, which the support `A_S` determines as sets given `v`.

R-O2SU-2 (audit, 2026-12-21). The delivered text invoked r2-sup3 Lemma 6.5,
which assumes `Ahat = A_S`, while `(SUP')` guarantees only `Ahat supseteq
A_S`; the superset form is r2-sup2 Sec. 6.1 Lemma R (audited). The sentence
now cites it and records the equality-scope case.

### 1.2 The four conditions, verbatim from their note

Throughout, `L >= 400`, `S in C_506 cap R2`, `tau = 8L/25 - 1`,
`Bcap = Bcap_G(n,L,u) = max{L, max{b in Z : 30000 b^4 u <= nL}}`,
`Bcap_eff = min(Bcap, Kguard(L))`, `Kguard(L) = L 2^{ceil(L/25)} + L`,
`n_b = floor(n/(u+1))`,
`U = floor((n_b L/192)^{1/4})`, `m = min(floor(n_b/U), 60 L Kguard(L))`, and
`J = J_G` is the read count of the cluster of a component `G` with total
multiplicity `M_G = sum_{w in G} m_w` ([r2-sup3-506.md](r2-sup3-506.md)
Secs. 1.1, 4.1, 4.4, 5, 6.4):

```
guard    U >= Bcap_eff   and   m >= 60 L Bcap_eff          (Sec. 4.4, 7.1 step 2)

(DET)    J / h^2  >=  2 ln(8 L Bcap/eps)                    (Lemma 5.1)

(MAR)    J * (1/h)^2 * 26  >=  L + ln(64^3)                  (Lemma 5.2)

(I_pair) sqrt(ln(4h/eps_C)/(2m))
         + (15/14) sqrt(ln(4hL/eps_A) h/(m M_G))  <= 1/(2hBcap_eff)
(I_tri)  sqrt(ln(4h/eps_C)/(2m))
         + 3 (15/14) sqrt(ln(8hL/eps_A) h/(m M_G)) <= 1/(2hBcap_eff)
                                                            (Theorem 7.2, 9.1)
```

`(DET)` and `(MAR)` are per component; `(I)` is per block, and
`eps_C = eps_A = 1/1000` at the audited boundary evaluation
([r2-sup3-506.md](r2-sup3-506.md) Sec. 9.2). `(DET)` is a sufficient
inequality for the split-set step, `(MAR)` a sufficient inequality for the
margin step, and `(I)` the accuracy hypothesis under which Lemma 6.5 returns
the exact multiplicities.

### 1.3 The reference promise scale

At `n = 30000 B^4 u / L` one has `Bcap = B` (the tier cap is exactly `B`).
By `X5(2)` (`N* >= c_B B^4 u/L`, `c_B = 1/52500`) and `C_0 = 1575000000 =
30000/c_B`, this is `n = C_0 c_B B^4 u/L <= C_0 N*`: it is the scale at which the tier
cap is exactly `B` (the audited analysis needs `n >= C_0 N*`, which is not
established there), and the scale at which
[r2-sup3-506.md](r2-sup3-506.md) Sec. 9 evaluates `(I)`. Whether
`n = 30000 B^4 u/L` is itself admissible depends on the unknown `N*`; a
failure there is a failure at the reference scale, not automatically at
every `n >= C_0 N*`. `(I)` is the exception: because `m` is capped, its
failure below is uniform in `n` (Theorem 6.1).

R-O2SU-4 (audit, 2026-12-21). "The smallest scale at which the audited
analysis is set up" was too strong: the analysis is set up at `n >= C_0 N*`,
and the displayed scale is only `C_0 c_B B^4 u/L <= C_0 N*`. The wording is
narrowed to the tier cap.

### 1.4 Imports, with status

* Definitions `C_506`, `R2`, `K`, `q_S`, `N*`, `R2_open`, `R2_small`,
  `R2_pair^m`, `R2_tri^m`, `Bcap`, `Kguard`, `Bcap_eff`, `Clust`, `X5(2)`:
  [r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 1.1,
  [r2-sup3-506.md](r2-sup3-506.md) Secs. 1-2, [r2-sup5-506.md](r2-sup5-506.md)
  Sec. 1 (**imported audited** with the recorded repairs).
* Benchmark, Definitions V/P: [composition3-promise-506.md](composition3-promise-506.md)
  Secs. 1, 3.2 (**imported audited**).
* `K(400) = 16356417`: [x10-o2-sup-506.md](x10-o2-sup-506.md) Block E / the
  `K` comparison of [r2-open-506.md](r2-open-506.md) (**imported audited pin**).
* `(SUP')` on `R2_pair`, `C_0 = 1575000000`, `r = 0`, exact weights:
  [r2-sup2-506.md](r2-sup2-506.md) Theorem 5.1 (**imported audited**).
* Support recovery on `R2_small` under `(DET)`, `(MAR)` and the guard:
  [r2-sup3-506.md](r2-sup3-506.md) Theorem 7.1/8.1, [r2-sup5-506.md](r2-sup5-506.md)
  Theorem 4.1 (**imported audited as conditional**; Lemma 5.2's fluctuation
  term is a recorded sketch).
* The pair's Eulerian facts:
  [r2-pos-506.md](r2-pos-506.md) Theorem 4.1 (`R-O2P-1..9` in force),
  [x10-o2-sup-506.md](x10-o2-sup-506.md) Theorems 3.1, 4.2, 5.1
  (`R-O2S-1..4` in force).
* `VOTE`, `(H_v)`, `n_0 = 26593`: [x10-o2-agg-506.md](x10-o2-agg-506.md)
  Sec. 4 (**imported at the repaired scope** `R-O2A-1..8`).

### 1.5 Not repeated

Recorded failed approaches are not retried: the fixed-point contraction, the
mass interface with a constant cap, the two non-search interfaces, the
sub-read branches, the score self-check, the marginal-Eulerian exact-oracle
route, the Eulerian-constrained support step as a decision device at the pair
([x10-o2-sup-506.md](x10-o2-sup-506.md) Sec. 4), the exact-window kind, the
exact-lookup and distance-query middle interfaces, and the capped trie. The
`Q_s` question is taken in its repaired form (`Q_s` is not `O(1)` on
`R2_small`, [x10-o2-qs-506.md](x10-o2-qs-506.md) Theorem 3.2, `R-O2Q-8`).

## 2. The ladder instances

### 2.1 Component structure (computed exact)

Let `V_BLOCK` be the `398`-mer `v` of [r2-mass-506.md](r2-mass-506.md)
Theorem 4.2 (the same datum as in [verify_506_r2_mass.py](verify_506_r2_mass.py)
for the audited r2-mass note and [verify_506_x10_o2_sup.py](verify_506_x10_o2_sup.py)
for the audited x10-o2-sup note; pinned by its SHA-256
in the companion verifier), `C_1..C_4 = AC, GT, CA, TG`, and
`V_c = v C_1 v C_2 ... v C_c`, so `V_3 = S` and `V_2`, `V_4` are the other
rungs of [x10-o2-sup-506.md](x10-o2-sup-506.md) Sec. 5.

**Lemma 2.1 [computed exact; verifier Block A].** At `L = 400`, for
`c = 2, 3, 4`, `V_c` has `h = 400c`, all `h` `L`-windows distinct and each
once, every `(L-1)`-mer once, and its `(L-2)`-profile is `v` with
multiplicity `c` plus `h - c` singletons. Its threshold graph `G_tau`
(`tau = 127`) has exactly `400` components, each the aligned `c`-tuple
`{i, i+L, ..., i+(c-1)L}`, every intra-component distance is exactly `2`
(diameter `2`), and distinct components are at distance at least `tau`. In
particular `c_G = M_G = c` for every component, and `(H_v)` holds. All
rungs lie in `C_506 cap R2` (and in `R2_open` by the recorded threshold
argument of [x10-o2-sup-506.md](x10-o2-sup-506.md) Sec. 5: `dmin = 2` is
below every `H_gamma3` tier and the `W_band` threshold), `V_2 in
R2_pair^m`, `V_3 in R2_tri^m = R2_small`, and `V_4` is outside `R2_tri^m`
(size `4`).

The structure agrees with the audited records: `400` triangles at the pair
([x10-o2-sup-506.md](x10-o2-sup-506.md) Theorem 4.1 item 3), the ladder
`V_2`, `V_3`, `V_4` (ibid. Sec. 5), and `(H_v)` ([x10-o2-agg-506.md](x10-o2-agg-506.md)
Sec. 4.1). The companion verifier re-derives it with independent code. The
Eulerian block at `v` is `K_{c,c}`: `c!` matchings, `(c-1)!` of them
single-cycle word spectra, and all spectra distinct -- the range table
`c = 2,3,4 -> 1,2,6` words of [x10-o2-sup-506.md](x10-o2-sup-506.md)
Theorem 5.1 (`R-O2S-2` in force).

### 2.2 The promise parameters (computed exact)

**Lemma 2.2 [computed exact; verifier Block B].** `Kguard(400) = 26214800`
and `60 L Kguard(400) = 629155200000`. At `u = 3`, `B = h` and
`n = 30000 h^4 u/L = 225 h^4`:

| `h` | `n` | `U` | `m` |
|---|---|---|---|
| `800` (`V_2`) | `92160000000000` | `2632` | `8753799392` |
| `1200` (`V_3`) | `466560000000000` | `3948` | `29544072948` |
| `1600` (`V_4`) | `1474560000000000` | `5264` | `70030395136` |

The cap `60 L Kguard` is inactive at all three (`m` is about `72`, `21`,
`9` times below it). Each `U` is the exact floor fourth root.

## 3. The guard: proved

**Theorem 3.1 (guard).** For every `L >= 400`, `S in R2`, `B >= h`, `u >= 3`
and `n >= 30000 B^4 u/L` (in particular at `n >= C_0 N*`):
`U >= Bcap_eff` and `m >= 60 L Bcap_eff`.

*Proof (re-derived; the same argument as the imported audited Lemma 4.5).*
Since `B <= Bcap` and `Bcap > L`,
`Bcap^4 <= nL/(30000u)`, while `n_b L/192 >= nL/(384u)` (as
`n_b = floor(n/(u+1)) >= n/(2u)`: `n(u-1) >= 2u(u+1)`, since
`n >= 30000 B^4 u/L`, `B >= 1`, `u >= 3` and `L >= 400`). Hence
`(n_b L/192)/Bcap^4 >= 30000/384 = 78.125 > 2^4`, so
`U = floor((n_b L/192)^{1/4}) >= 2 Bcap >= 2 Bcap_eff`.

For `m`: `m = min(floor(n_b/U), 60 L Kguard)`. If the cap binds, `m = 60 L Kguard >= 60 L Bcap_eff` because `Bcap_eff <= Kguard`. Otherwise
`m >= 2500 B^3/L` ([r2-sup3-506.md](r2-sup3-506.md) Lemma 4.3), and it
suffices that `B^3 >= 0.024 L^2 Bcap_eff`. Since `Bcap_eff <= B` it
suffices that `B^2 >= 0.024 L^2`, i.e. `B >= sqrt(0.024) L`; and
`B >= h >= 6L/5` with `(6/5)^2 = 36/25 >= 0.024`. `[]`

The verifier checks the exact inequalities at the three rungs (`U >= h`,
`m >= 60 L h`, `U >= 2h`) and `(6/5)^2 >= 0.024` exactly. This is a
**proved** verdict for the whole class at the promise scale; outside
`n >= 30000 B^4 u/L` or with `B < h` nothing is claimed. The guard is thus
not an obstruction for VOTE's block data.

R-O2SU-5 (audit, 2026-12-21). The step `n_b >= n/(2u)` was implicit in the
delivered proof; the one-line floor bound is added above.

## 4. `(DET)`

`(DET)` is `J/h^2 >= 2 ln(8 L Bcap/eps)` for every component, with `J` the
component's cluster read count. On the clustering event of
[r2-sup3-506.md](r2-sup3-506.md) Lemma 4.1, `J ~ Bin(m, M_G/h)` exactly, so
`J_min = m M_G/(2h)` holds with probability at least
`1 - e^{-m M_G/(8h)}` (Chernoff), and `J_max = 2m M_G/h` holds with
probability at least `1 - e^{-m M_G/(3h)}` (two-sided concentration).

### 4.1 Exact verdicts at the reference scale (computed exact)

**Theorem 4.1 [proved here; verifier Block D, exact rational log brackets;
conditional on the clustering event of [r2-sup3-506.md](r2-sup3-506.md)
Lemma 4.1].** At `u = 3`, `B = h`, `eps = 1/1000`, `n = 225 h^4`:

1. **`V_2` fails.** With `M_G = 2`, `E J = 21884498.48` is below the threshold
   `h^2 2 ln(8 L h/eps) = 27728989.56...`. By the Chernoff upper tail,
   conditional on the clustering event, `P[(DET) holds] <= e^{-688483}`;
   unconditionally `P[(DET) holds] <= e^{-688483} + 13/1000` (the clustering
   event has failure `13/1000`), so `(DET)` fails with probability at
   least `1 - 13/1000 - e^{-688483}`.
2. **`V_3` holds on an event.** With `M_G = 3`, `E J = 73860182.37` exceeds
   the threshold `63557966.02...`; by the Chernoff lower tail the failure
   probability is at most `e^{-718490}` per component, hence at most
   `400 e^{-718490} < e^{-718000}` over the `400` components (conditional on
   the clustering event; add `13/1000` unconditionally).
3. **`V_4` holds on an event.** With `M_G = 4`, `E J = 175075987.84` exceeds
   the threshold `114464871.81...`; the failure over `400` components is at
   most `400 e^{-10491751}` (conditional on the clustering event; add
   `13/1000` unconditionally).
4. **`eps` dependence at `V_2`.** The failure persists at `eps = 15/1000`,
   the entire per-block failure budget of Theorem 7.1, and the inequality
   holds in the mean only at `eps = 1/10` (checked exactly).

R-O2SU-1 (audit, 2026-12-21). The delivered Theorem 4.1 stated the
probability bounds unconditionally. They are bounds on the clustering event
of [r2-sup3-506.md](r2-sup3-506.md) Lemma 4.1, whose failure is `13/1000`
(ibid. Theorem 7.1); unconditionally the clustering failure is added. The
statement is narrowed above; the Chernoff exponents are unchanged and were
independently recomputed.

The exact threshold comparisons use rational brackets of the logarithms
(width below `10^-100`) and exact rational arithmetic; no floating point is
used in any decision.

### 4.2 What the `V_2` failure is and is not

It is an exact failure of the condition `(DET)` at `V_2`'s components at the
reference scale: there the condition holds with probability at most
`e^{-688483}`. It is
**not** a failure of support recovery at `V_2`: `V_2 in R2_pair`, where the
audited [r2-sup2-506.md](r2-sup2-506.md) Theorem 5.1 already proves
`(SUP')` with exact weights. It is also not claimed at every `n >= C_0 N*`:
the mean of `J` is about `21%` below the threshold at the reference scale and
grows like `n^{3/4}` while the threshold grows only like `(1/2) ln n` (the
`Bcap` growth is `n^{1/4}`), so a modest increase of `n` makes the mean
exceed it; the exact crossing in `n` depends on `Bcap(n)` and is not claimed
here. The reference scale is
exactly where [r2-sup3-506.md](r2-sup3-506.md) Sec. 9 and
[r2-sup3-reaudit-506.md](r2-sup3-reaudit-506.md) `R4` evaluate the
inequality; `R4` records a failure at the same `(L,h,B) = (400,800,800)`
point, `|G| = 2`, at `m = 2500 B^3/L`, while this note evaluates the actual
`m_promise`.

At the pair the condition is satisfiable on an event, so `(DET)` is not an
obstruction there. The all-block form for the whole class remains **OPEN**
(no uniform proof; [r2-sup3-506.md](r2-sup3-506.md) Remark 7.1a is a route
obstruction for general `R2` points and is not instantiated in VOTE's class
in this note).

## 5. `(MAR)`

`(MAR)` is `26 J/h^2 >= L + ln(64^3)`, i.e. `J/h^2 >= 15.864...`.

**Theorem 5.1 [proved here at the ladder; verifier Block E].** At the three
rungs, `u = 3`, `B = h`, on the clustering event with
`J >= J_min = m M_G/(2h)` (failure at most `e^{-m M_G/(8h)}` per component,
hence at most `400 e^{-2735562}` at `V_2`, `400 e^{-9232522}` at the pair and
`400 e^{-21884498}` at `V_4`), `(MAR)` holds. The values of
`26 J_min/h^2`, rounded to two decimals, are `444.53` (exactly
`444.528875375`), `666.79` (`666.7933130625`) and `889.06`
(`889.05775075`) against `412.48` (`L + ln(64^3) = 412.4766...`).

R-O2SU-3 (audit, 2026-12-21). The delivered text called the displayed
two-decimal numbers "exact values"; they are rounded. The exact rationals
are listed now.

This proves `(MAR)` for VOTE's block data at the three explicit instances.
Uniform `(MAR)` over VOTE's class is **OPEN**; the general-`R2` route
obstruction of Remark 7.1a (`26 J/h^2 -> 0 < L` at `h = floor(K/2)`) is not
claimed for VOTE's class; at the three ladder instances the spectra are
uniform and the components have `M_G = c_G = c <= 4` (the general
one-repeated-block class does not impose `m_w = 1`).

R-O2SU-7 (audit, 2026-12-21). "VOTE's class, whose spectra are uniform and
whose components have `M_G = c_G <= 4`" was too broad: uniformity of the
`L`-spectrum is a property of the ladder instances `V_c` (all `L`-windows
once), not of the one-repeated-block class as defined. The sentence is
narrowed to the instances.

## 6. `(I)`

### 6.1 The cap argument

`(I)` uses `m = min(floor(n_b/U), 60 L Kguard) <= 60 L Kguard`, `M_G <= h`,
and `Bcap_eff >= h` (since `h <= B <= Bcap` and `h <= Kguard`). Both
left-hand sides are decreasing in `m` and in `M_G`, and the right-hand side
`1/(2hBcap_eff)` is largest at `Bcap_eff = h`. Hence it suffices to test
`m = 60 L Kguard`, `M_G = h`, `Bcap_eff = h`, where

```
t_C^2 = ln(4h/eps_C)/(2m)  >=  ln(4h/eps_C)/(2 * 60 L Kguard),
Delta^2 = 1/(4h^4).
```

### 6.2 Exact obstruction

**Theorem 6.1 [proved here; verifier Block F].** At `L = 400`, for each of
`h = 800, 1200, 1600`, for every `m <= 60 L Kguard`, every `M_G <= h`,
every `Bcap_eff >= h` and `eps_C = 1/1000`, the mass term alone exceeds the
threshold:

```
t_C^2 / Delta^2 >= ln(4h/1000) * 2 h^4 / (60 L Kguard) > 19.5, 101.4, 326.4
                                                             (h = 800, 1200, 1600).
```

Hence both `(I_pair)` and `(I_tri)` fail for every admissible parameter. In
particular no `n`, `B` or `u` repairs it, and the exact weights `m` cannot be
recovered by the audited rounding route at these instances.

This is the strongest obstruction of the note. It is a statement about the
condition `(I)` (a sufficient accuracy hypothesis), not a lower bound on
every estimator: another estimator might reach `1/(8hBcap)` accuracy. But
within the audited route, `(I)` is refuted at VOTE's instances, and it is the
condition that `(SUP')`'s weight clause needs.

Relation to the record: [r2-sup4-506.md](r2-sup4-506.md) Sec. 6 (UNAUDITED;
re-derived in sup5) proves a failure of a related refined inequality
`(I_ass)` at the diagonal `B = h` for `|G| in {2,3}`; this note evaluates the
`(I)` of [r2-sup3-506.md](r2-sup3-506.md) exactly, at the `V_c` parameters,
uniformly over `m`, `M_G` and `Bcap_eff`, with `B` arbitrary.

## 7. What this decides for VOTE's block data

1. **Guard: proved** at the promise scale for all of `R2`. No obstruction.
2. **`(MAR)`: proved** at `V_2`, `V_3`, `V_4` on the clustering event;
   uniform over the class open.
3. **`(DET)`: refuted** at `V_2` at `u = 3` (reference scale); proved on an
   event at `V_3`, `V_4`; uniform over the class open.
4. **`(I)`: refuted** at all three rungs for every admissible parameter, and
   uniformly in `n`, `B`, `u`.

For the goal of supplying `(v, X_v, Y_v)`:

* At `V_2`: the sup3 route is obstructed by `(DET)`, but the goal is
  already supplied by the audited sup2 `(SUP')` on `R2_pair`.
* At `V_3 = S` (the first non-`R2_pair` case): guard, `(DET)`, `(MAR)` hold
  on an event, so the support step is not obstructed by these conditions;
  it remains conditional on [r2-sup3-506.md](r2-sup3-506.md) Theorem 7.1 and
  on its recorded Lemma 5.2 sketch gap. The weight clause is obstructed by
  `(I)`.
* At `V_4`: outside `R2_small` (size `4`); the evaluation is recorded for
  the range table only.

For the wider class `R2_small` (`R2_tri^m`): the note does not prove
`(DET)` or `(MAR)` uniformly, and `(I)` fails at every evaluated instance.
The support-recovery half for VOTE's block data is therefore **not proved**;
`O2` stays **OPEN**.

## 8. What is proved, imported, computed, open

**Proved here.** Theorem 3.1 (the guard, re-derived from the audited Lemma
4.5); Theorem 5.1 (`(MAR)` at the ladder); Theorem 6.1 (`(I)` fails at the
ladder for all admissible parameters); Theorem 4.1 (the `(DET)` verdicts,
with exact Chernoff bounds); the exact parameter comparisons of Sec. 2-Sec.
6.

**Imported audited (or at the recorded repaired scope).** The benchmark,
`Definitions V/P`, `X5(2)`, `N*`, `C_0` ([composition3-promise-506.md](composition3-promise-506.md));
`R2`, `R2_open`, `R2_small`, `Bcap`, `Kguard`, `Clust` ([r2-open-wspec-506.md](r2-open-wspec-506.md),
[r2-sup3-506.md](r2-sup3-506.md), [r2-sup5-506.md](r2-sup5-506.md));
`(SUP')` on `R2_pair` ([r2-sup2-506.md](r2-sup2-506.md)); the conditional
support recovery and the inequalities `(DET)`, `(MAR)`, guard, `(I)`
([r2-sup3-506.md](r2-sup3-506.md), audits `R1-R14`); the pair and
`V_2`, `V_4` structure ([r2-pos-506.md](r2-pos-506.md),
[x10-o2-sup-506.md](x10-o2-sup-506.md), `R-O2S-1..4`); `VOTE` and its
sample bound ([x10-o2-agg-506.md](x10-o2-agg-506.md), `R-O2A-1..8`).

**Computed exact (evidence for the listed instances only).**
[`verify_506_x10_o2_support.py`](verify_506_x10_o2_support.py): the ladder
structure, `X_v`, `Y_v`, the Eulerian range table, the promise parameters,
the rational log brackets, the `(DET)`/`(MAR)`/`(I)` comparisons and the
mutation block.

**Open.** `(DET)` and `(MAR)` uniformly on VOTE's class; support recovery on
`R2_small` outside `R2_pair`; the weight accuracy `(I)`; `(SUP')` on
`R2_open`; `(P-complete)` and `(P-sound)` on `R2_open`; `(PSOUND)`; `X8'`;
`O2`; milestone 2.

## 9. Finite verifier

`python3 docs/research/verify_506_x10_o2_support.py` (standard library only;
`int`/`Fraction`; no floating point in any decision; no randomness; every
block fatal; a mutation block). It runs in about `12` s and well under
`1.5 GB` peak memory. Blocks:

* **A.** The ladder `V_2`, `V_3`, `V_4`: `|v| = 398` and its SHA-256 pin,
  `h = 400c`, all `L`-windows distinct and once, every `(L-1)`-mer once,
  the `(L-2)`-profile, the `400` aligned components with all edges at
  distance `2`, `dmin = 2`, the `K_{c,c}` Eulerian block with `c!`
  matchings, `(c-1)!` word spectra and distinct spectra, `|X_v| = |Y_v| = c`,
  `(H_v)`, the `R2_small`/`R2_pair^m`/`R2_tri^m` memberships and
  `h < K(400)`.
* **B.** The promise parameters: `Kguard(400) = 26214800`,
  `60 L Kguard = 629155200000`, `K(400) = 16356417`, the exact `U` and `m`
  of Lemma 2.2, the guard checks and `(6/5)^2 >= 0.024`.
* **C.** The logarithm brackets: `ln 2` contains the audited `[2/3, 7/10]`,
  width below `10^-100`, monotonicity, and `ln 10^6 = 6 ln 10` consistency.
* **D.** `(DET)`: the `V_2` failure with exact Chernoff exponent, the pair
  and `V_4` successes with union bounds over `400` components, and the
  `eps` dependence.
* **E.** `(MAR)`: `26 J_min/h^2` against `L + ln(64^3)` at the three rungs,
  with the union-bound exponents.
* **F.** `(I)`: the cap ratios `> 19.5, 101.4, 326.4`, the mass term alone
  above the threshold, and the same at the exact promise `m`.
* **G.** Note pins: the exact strings `26214800`, `629155200000`, `16356417`,
  `2632`, `3948`, `5264`, `8753799392`, `29544072948`, `70030395136`, `127`
  occur verbatim in this note.
* **H.** Mutations, each a real semantic change whose assertion must fail:
  one letter of `v` (caught by the digest pin), connector `TG -> TA`
  (caught by the `(L-1)`-profile), `M_G = 1` at the pair and `M_G = 3` at
  `V_2` (caught by the `(DET)` verdict), `M_G` dropped from `(MAR)` at
  `V_2`, `(I)` reversed at `V_2`, `U` off by one and `K(400)` off by one.
* **I.** Statement fidelity: the four conditions, whitespace-normalized,
  occur verbatim both in [r2-sup3-506.md](r2-sup3-506.md) and in this note.

## Ledger

**Question.** At exactly `epsilon = 1/20`, under the #506 scope lock, in the
`O2`/`E13` setting: prove `(DET)`, `(MAR)`, the guard and `(I)` -- each
exactly as [r2-sup3-506.md](r2-sup3-506.md) defines it -- for `VOTE`'s block
data, or give the exact obstruction for each.

**Result.** The guard is **proved** at the promise scale for all of `R2`
(Theorem 3.1). `(MAR)` is **proved** at the explicit instances `V_2`, `V_3`,
`V_4` on the clustering event with exact margins `444.53`, `666.79`,
`889.06` against `412.48` (Theorem 5.1). `(DET)` is **refuted** at `V_2` at
`u = 3` at the reference scale (conditional on the clustering event, failure
probability at least `1 - e^{-688483}`; `1 - 13/1000 - e^{-688483}`
unconditionally) and **proved on an event** at `V_3` (`400 e^{-718490}`)
and `V_4` (Theorem 4.1, R-O2SU-1). `(I)` is **refuted** at all three instances for
every `m <= 60 L Kguard`, `M_G <= h`, `Bcap_eff >= h`: the mass term alone
exceeds the threshold with exact ratios at least `19.5`, `101.4`, `326.4`
(Theorem 6.1), uniformly in `n`, `B`, `u`. Hence the four conditions cannot
all be established for VOTE's block data. For `(v, X_v, Y_v)` the pair is
not obstructed by the guard/`(DET)`/`(MAR)` conditions (conditionally on
sup3 Theorem 7.1 and its Lemma 5.2 sketch), while `(I)` obstructs the weight
clause everywhere; `V_2` is obstructed by `(DET)` but already covered by
sup2's audited `(SUP')` on `R2_pair`. `O2` stays **OPEN**; no leaf is
upgraded.

**Epistemic class.** Proved here: the guard, the `(MAR)` instance bounds,
the `(DET)` verdicts with Chernoff bounds, and the `(I)` obstruction.
Imported audited (or at the recorded repaired scope): the benchmark and
Definitions V/P, `X5(2)`, `R2`/`R2_small` machinery, sup2 `(SUP')` on
`R2_pair`, sup3's conditional support recovery and its four inequalities,
the pair/ladder structure, `VOTE`. Computed exact: the finite instances of
Sec. 2-Sec. 6 in the companion verifier. Open: uniform `(DET)`/`(MAR)`,
`R2_small` support outside `R2_pair`, the weight accuracy, `(SUP')`,
`(PSOUND)`, `X8'`, `O2`, milestone 2. No general lower bound is claimed.

**Assumptions.** Exactly `epsilon = 1/20` symmetric substitution; the scope
lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`L >= 400`; the promise scale `n >= 30000 B^4 u/L` for the guard;
`Bcap_eff >= h`; `eps = 1/1000` for `(DET)`/`(MAR)` and
`eps_C = eps_A = 1/1000` for `(I)`, as at the audited boundary; the
clustering event of [r2-sup3-506.md](r2-sup3-506.md) Lemma 4.1 for the
concentration statements.

**Evidence.** [`verify_506_x10_o2_support.py`](verify_506_x10_o2_support.py)
(exact arithmetic, every block fatal, mutation block); the proofs of
Sec. 3-Sec. 6; the imported audited statements of Sec. 1.4.

**Failed approaches.** Not retried: the fixed-point contraction, the
constant-cap mass interface, the two non-search interfaces, the sub-read
branches, the score self-check, the marginal-Eulerian exact-oracle route,
the Eulerian-constrained support step as a decision device at the pair, the
exact-window kind, the exact-lookup and distance-query middle interfaces,
the capped trie. Newly obstructed here: the all-block `(DET)` at `V_2` and
the weight step `(I)` at `V_2`, `V_3`, `V_4`.

**Recommended next packet.** (a) The support step at the pair is now
conditional only on sup3 Theorem 7.1 and its Lemma 5.2 fluctuation gap: a
full derivation of that fluctuation bound (or a counterexample) is the
nearest decisive target; (b) a uniform `(DET)`/`(MAR)` argument for VOTE's
class, or an explicit VOTE-class truth at large `h` where `(DET)` fails
(the general-`R2` witness `h = floor(K/2)` is not shown to be in the class);
(c) a weight estimator that reaches `1/(8hBcap)` at the pair without `(I)`
(an identification-based mass step, as in [r2-sup4-506.md](r2-sup4-506.md),
UNAUDITED, whose refined bound still fails at the diagonal).

**Branch and commit.** `research/506-s50-o2support-20261221`, based on
`origin/optimal-noisy` at `2a2e8172`; see the tip commit for this note and
the verifier. Unaudited.
