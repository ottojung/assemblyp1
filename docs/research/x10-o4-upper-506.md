# The two missing SEQ-TC information steps at the `B = L` slice: exact structure, general-`e` evidence, and the precise obstructions (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **research note; independently audited 2026-12-17 with repairs
applied.** The audit
[x10-o4-upper-506-review.md](x10-o4-upper-506-review.md) (own verifier
[`verify_506_x10_o4_upper_audit.py`](verify_506_x10_o4_upper_audit.py),
2620 checks, no shared code) returns PASS with repairs U1-A1, U2-A1, U-A2,
applied here (Section 10); the repaired note is not re-audited. Neither
(Info-Upper) nor (Info-Off)
is proved or refuted here; both stay **conjectures** and O4 stays **OPEN**.
What is proved is the exact product/chain structure of the one-read count
law at the slice (Lemma U1) and the KL subadditivity over the residue
chains (Lemma U2). What is verified finite is the exact mean structure
(off-diagonal mean equality for `d != e`, diagonal gap
`98(L-e)/(225L) = tau_P (L-e)`), the exact KL matrices to `L = 32`
(diagonal `L*KL` growing, every off-diagonal term pointwise dominated by
the diagonal), and the `e = 1` cycle identity of the preceding note. What
is computed float is the general-`e` diagonal scaling: `L*KL` is largest at
`e = O(1)` and smallest at `e = L/4`, so a single constant `U` of order
`10^3` is plausible but **not proved**. Two natural proof routes are
blocked; the obstruction is recorded precisely (Section 5): the
chi-square between the two count laws is `Theta(1)`, not `O(1/L)`
(computed float), so no `KL <= chi-square` argument can reach `U/L`, and
the chain-product bound is loose by the same mechanism. The dense-rate
argument of the paper does not transfer to this class. No decoder is
constructed, no leaf is upgraded, no general lower bound is claimed. Not
Lean-checked. Session 50, 2026-12-16, branch
`research/506-s50-o4upper-20261216`, based on
`origin/research/506-s50-o4infoaudit-20261216` (`e00d9be5`).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506; milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output). No other noise rate is considered.

Companion exact verifier:
[verify_506_x10_o4_upper.py](verify_506_x10_o4_upper.py) (standard library
and `fractions.Fraction` only; exact integer/rational arithmetic with
rigorous `Fraction`-interval logarithms; no randomness; `169` checks).

Labels: **proved here**, **imported audited**, **verified finite** (exact
bounded computation; evidence only for the displayed instances),
**computed float** (floating-point computation; evidence only, not
exact), **heuristic** (labelled; never a premise), **conjecture**
(labelled; never a premise), **open**.

## 0. Result

The repaired Corollary 6.2 of the SEQ-TC note
[x10-o4-seq-506.md](x10-o4-seq-506.md) (audited with repairs S-A1-S-A7)
needs two unproved information bounds at the `B = L` slice,
(Info-Off) and (Info-Upper) (Section 1). The preceding information note
[x10-o4-info-506.md](x10-o4-info-506.md) (audited R-AUD1-R-AUD3) tested
them at small `L` and at `e = 1` and left both conjectures. This note
continues that line with three additions and no closure.

1. **Exact structure (proved here, Section 2).** For a fixed read start
   and orientation the read letters are independent, and the count
   `C_e` is a sum of `e` *independent* chain counts, one per residue
   class mod `e` (Lemma U1). Hence the one-read law is a convolution of
   `e` two-state-DP laws, and `KL(C_e) <= sum` of the chain KLs
   (Lemma U2). This is the structure every exact and float computation
   here (and in the two preceding notes) uses.
2. **Exact mean structure (verified finite, Section 3).** For all
   `d != e` in the grid, including `d = D'`, the start-and-orientation
   averaged mean of `C_e` is the *same* number; the diagonal `d = e`
   exceeds it by exactly `98(L-e)/(225L)`, i.e. the `Zbar` gap is exactly
   `tau_P = 98/(225L)` of the SEQ-TC note. This is the exact
   second-order mechanism: the off-diagonal difference of laws is purely
   second order. The equality does *not* force equality of laws
   (`L = 8`, `e = 2`: equal means, different exact laws).
3. **General-`e` evidence (computed float, Section 4).** At
   `L = 128, 256, 512, 1024` the diagonal `L*KL` is largest at `e = 1-2`
   and falls monotonically in `e`, reaching between about 0.39 and 0.45 of
   its `e = 1` value at `e = L/4` (0.3865 at `L = 128`, 0.4218 at
   `L = 256`; the `L = 128` row is just below two fifths, repair U-A2). So
   `e = O(1)` is the worst case on this range and a
   single `U` of order `10^3` is plausible; this is evidence only.
4. **Obstructions (Section 5).** For `L = 64, 128, 256` the chi-square
   between the two diagonal count laws is `2.70, 3.42, 3.78`
   (**computed float**): `Theta(1)`, while the proved lower bound on the
   KL is `Omega(1/L)` (Lemma INFO). Any route through
   `KL <= chi-square` therefore loses a factor `L` and cannot prove
   (Info-Upper) for any constant `U`. The chain-product bound of Lemma U2
   is loose for the same reason: it measures `Theta(1)` (`1.019` at
   `L = 64`, `e = 1`) while the true KL is `0.707` there, and it does not
   decay: pooling over the chains discards almost all of the per-chain
   information.
5. **Info-Off (Section 6).** Exact computation to `L = 32` gives, for
   every off-diagonal term, `KL_e(H_{D'}, H_d) <= KL_e(H_{D'}, H_e)`
   (pointwise domination, `Kappa = 1` per term; finite evidence). The
   missing step is per-term chi-square control, blocked exactly as in
   item 4.

So both steps stay conjectures; Corollary 6.2 stays conditional, and
O4 stays **OPEN**.

## 1. Setting and the two quoted steps

Exactly `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`. At
the `B = L` slice the truth has length `h = L`; a read is a uniform
rotation of `S` or of its reverse complement (start and orientation
uniform and independent of everything else), then iid symmetric
substitution. For `1 <= d <= L/2`, `H_d(L)` is the circular word with `T`
at `0`, `C` at `d`, `G` at `d+1` and `A` elsewhere (imported audited: seq
note Section 1; primitive, in `C_506(L)`, multiplicities `A*`).
`KL_e(P,Q)` is the per-read KL of the one-read target statistic
`Z_e^{T,C}` (equivalently of the pair count `C_e = #{i < L-e :
Y_i = T, Y_{i+e} = C}`, a bijection) between truths `P`, `Q`.
`D' = L//4+1`.

The audited note needs exactly the following two steps (seq note Section
6, quotes verbatim including the S-A5 repair):

**Conjecture (Info-Off).** There is an absolute `Kappa` such that for all
`L >= 20000`, all `D <= L/4`, `D' = L//4+1`, all scanned
`e in {1,...,D}`,

```
sum_{d=1, d != e}^{D-1} KL_e(H_{D'}, H_d) <= Kappa * KL_e(H_{D'}, H_e),
```

with `KL_e(H_{D'},H_e) >= 739/(1200 L)` at `e <= L/4` (Lemma INFO).

**Conjecture (Info-Upper).** There is an absolute `U` such that for all
`L >= 20000`, all `D <= L/4`, `D' = L//4+1` and all scanned
`e in {1,...,D}`,

```
KL_e(H_{D'}, H_e) <= U / L.
```

Both quantify over all `L >= 20000` with an existentially quantified
constant, so a finite computation can only bound the constants on its
range and look for counterexample trends; it can neither prove nor refute
either statement. `KL_e` is not symmetric, and the direction
`H_{D'} -> H_e` is the one used by Theorem KLB.

## 2. The exact one-read count structure (proved here)

Fix a truth `S` of length `L`, a read start `t` and an orientation, and let
`b_i = S_{t+i}` (`i < L`) be the base letters of the read window. The noisy
letters are independent with

```
P(Y_i = a) = alpha + beta [b_i = a],   alpha = 1/60, beta = 14/15.
```

For `1 <= e <= L-1` and `C_e = #{i < L-e : Y_i = T, Y_{i+e} = C}` write,
for each residue `r in {0,...,e-1}`, `J_r = {i : i equiv r mod e,
i <= L-e-1}` and `K_r = sum_{i in J_r} [Y_i = T][Y_{i+e} = C]`.

**Lemma U1 (chain decomposition; proved here).** `C_e = sum_r K_r`, the
`K_r` are independent, and the law of `K_r` is the two-state DP over the
chain letters `b_r, b_{r+e}, b_{r+2e}, ...` with state `a = [Y = T]` at
the previous chain letter: the initial state has mass
`(1-alpha-beta[b_r = T], alpha+beta[b_r = T])`, and at each later chain
letter `b` the weights are `alpha+beta[b = C]` on a success step from
state `T` (new state `0`, since a success forces `Y = C`; repair U1-A1),
`alpha+beta[b = T]` into state `T`, and
`1 - P(Y=T) - P(Y=C)` into state `0`.

*Proof.* The sets `{i, i+e}` for `i in J_r` lie inside the chain
positions `r, r+e, r+2e, ...`, and different chains use disjoint letters,
which are independent. A success at `i` is `[Y_i = T] and [Y_{i+e} = C]`,
which depends only on the two consecutive chain letters and on whether
the earlier one is `T`. Summing over `r` gives `C_e`. `[]`

**Lemma U2 (KL subadditivity over chains; proved here).** For two truths
`P, Q` and fixed `(L, e)`,
`KL(law_P(C_e) || law_Q(C_e)) <= sum_r KL(law_P(K_r) || law_Q(K_r))`.

*Proof.* `C_e` is the image of the vector `(K_0,...,K_{e-1})` under
summation, so data processing gives `KL(C_e) <= KL(joint)`; by Lemma U1
the joint law is the product of the `e` marginal laws, and `KL` of a
product is the sum of the `KL`s. `[]`

For a fixed start and orientation the two laws above are the exact
per-start laws (verified). The pooled (start- and orientation-averaged)
laws used in Sections 3-5 are mixtures, and the same bound holds for them
by joint convexity of `KL` followed by averaging the per-start bound
(repair U2-A1): `KL(pooled C_e) <= avg_t KL(C_e at t) <= avg_t sum_r
KL(K_r at t)`. The measured chain-product number of Section 5 is the
right-hand side `avg_t sum_r KL(K_r at t)`; the sum of the *pooled*
marginal KLs is at most that number (convexity) and is not what is
measured.

Lemma U2 is a true but weak bound: the sum over chains keeps the
information of each chain, while the pooled count loses it. Section 5
records the numerical size of this loss.

## 3. Exact finite facts (verified finite)

Verifier blocks [A]-[F]; all exact (`Fraction`) at `L <= 32`, weights
summing to `2L*60^L`.

* **[A] Law sanity.** Total weight `2L*60^L` and identical support for
  every truth at the same `(L,e)`.
* **[B] Mean structure.** For `L = 8, 16` and every `e <= L/4`, and for
  `L = 32` at `e = 1, 2`: the mean count under `H_d` equals the mean under
  `H_{D'}` for every `d != e` with `d <= D` (`D = L//4`), and the
  diagonal `d = e` exceeds it by exactly `98(L-e)/(225L)`. Dividing by
  `L-e` gives the exact `Zbar` gap `tau_P = 98/(225L)` of the SEQ-TC
  note (Lemma INFO's mean-gap input), here verified directly from the
  exact laws.
* **[C] Mean equality does not force law equality.** At `L = 8`, `e = 2`,
  `H_1` and `H_3` have exactly equal means as `Fraction`s and different
  exact laws (the SEQ-TC note's `L = 8` refutation, re-checked here).
* **[D] Diagonal KL (rigorous intervals).** `e = 1`: `0.352030682`
  (`L = 8`), `0.4742302632` (`16`), `0.5884135917` (`32`);
  `e = 2`: `0.2340008571`, `0.3653006726`, `0.5077887696`; `L*KL`
  strictly increases at `e = 1` (`2.82, 7.59, 18.83`).
* **[E] Off-diagonal terms.** At `(L,e)` in `{(8,2), (16,1), (16,2),
  (32,1), (32,2)}`, every term `KL_e(H_{D'}, H_d)` (`d < D`, `d != e`) is
  pointwise dominated by the diagonal `KL_e(H_{D'}, H_e)`, and the sum
  ratios are at most `0.0023, 1e-6, 3e-6, 1e-6, 2e-6`. Pointwise domination
  alone gives only `Kappa = D-1`; the `Kappa = 1` reading is finite
  evidence on the displayed instances only, not a proof.
* **[F] The `e = 1` cycle identity.** Cycle DP plus the mixture formula
  of Lemma I1 of [x10-o4-info-506.md](x10-o4-info-506.md) equals the
  rotation-average law exactly at `L = 8, 16, 32` for `d in {1, D'}`.

## 4. General-`e` scaling (computed float, evidence only)

Full-support float DP by Lemma U1 (validated against the exact laws at
`L = 16, 32` to the digits displayed, e.g. `L*KL = 7.5877` against the
exact `16 * 0.4742302632 = 7.587684` at `L = 16`, `e = 1`), no
truncation. Table: `L*KL` for `KL_e(H_{D'}, H_e)`.

```
L       e=1      e=2      e=L/16   e=L/8    e=L/4
128     106.1    102.2    83.3     65.1     41.0
256     225.4    221.6    178.3    143.4    95.1
512     418.7    415.2    331.6    270.6    187.8
1024    689.3    686.4    543.4    (not computed)
```

The `e = 1` row agrees with the accepted information note's curve
(`225.4, 418.7, 689.3` at `256, 512, 1024`), which continues to a peak
`~1110` near `L = 4096` and `709` at `L = 65536`. Reading: at fixed `L`,
`L*KL` decreases in `e` on the whole computed range, and at `e = L/4` it
is between about 0.39 and 0.45 of the `e = 1` value (0.3865 at `L = 128`,
0.4218 at `L = 256`, 0.4485 at `L = 512` from this table; repair U-A2: the
`L = 128` row is just below two fifths, so "between two fifths and a half"
was too strong). So the worst
scanned lag is `e = O(1)` on this range, and a single constant `U` of
order `10^3` is plausible. This is **computed float** evidence only (`L`
far below `20000`, finitely many points, general `e` only to `L = 1024`),
hence not a proof of (Info-Upper).

Mechanism (**heuristic**, labelled, never used): the count is sparse
(per-edge success probability of order `1/3600`, so `L/3600` successes on
average) and its law stays close to a Poisson law with the exact mean
`mu`; the measured `KL(exact || Poisson(mu))` is `0.059` (`H_{D'}`) and
`0.200` (`H_e`) at `L = 64`, `e = 1` (**computed float**). In that regime
two laws with means differing by `Delta mu = tau_P (L-e) ~ 98/225` have
KL of order `(Delta mu)^2/(2 mu) = (98/225)^2 * 3600/(2L) ~ 341/L`: the
right order with a constant of the hundreds, matching the float curve.

## 5. (Info-Upper): what a proof needs, and the obstruction

A proof needs `KL_e(H_{D'}, H_e) <= U/L` for every `L >= 20000` and
`e <= L/4` with an explicit absolute `U`. Lemma INFO proves the matching
lower bound `Omega(1/L)`, and the float curve is consistent with
`Theta(1/L)`, so the target is sharp in order; the difficulty is the
constant, uniform over `e`.

**Obstruction 1 (chi-square; computed float).** Since
`KL(P||Q) <= chi^2(P||Q) = sum (p-q)^2/q`, a chi-square bound is the
standard route to upper KL bounds. At the diagonal the measured
chi-square is `2.70` (`L = 64`), `3.42` (`128`), `3.78` (`256`) at
`e = 1`: it is `Theta(1)`, not `O(1/L)`. Therefore this route gives only
a `Theta(1)` KL bound and cannot prove (Info-Upper) for any absolute `U`
(it loses a factor `L` against the proved lower bound). Structurally
(**heuristic** explanation): the count is sparse with mean `L/3600`, the
`T`-edge is present under both truths and the `C`-edge under one, so the
two laws differ by a constant-order perturbation of a sparse count; for
sparse count laws with equal means up to `Theta(1)` the KL is
`Theta(1/L)` while the chi-square is dominated by rare counts and stays
`Theta(1)`.

**Obstruction 2 (chain-product bound; proved loose, measured).** Lemma U2
bounds the diagonal KL by the sum of the per-chain KLs. Measured
(**computed float**): that sum is `1.019` (`L = 64`, `e = 1`), `0.927`
(`256`, `e = 1`), `2.029`/`1.289` at `e = 2` and `2.615` at `e = L/4`
(`L = 64, 256`): `Theta(1)`, while the target is `O(1/L)` and the true KL
is `0.707` and `0.880` there. The bound stays `Theta(1)`: it shows no
`1/L` decay, since pooling over chains is exactly where the `1/L` is
lost, so this route cannot prove (Info-Upper) either.

**Why the dense-rate argument does not apply.** The paper's dense-read
regime has `Theta(L)` overlapping windows per read against `O(1)`
markers, which is not the sparse, single-marker, full-circle geometry of
this slice; its bounds do not transfer to this class. No transfer is
claimed here.

## 6. (Info-Off): what is verified and what is missing

Verified finite: exact mean equality off the diagonal ([B]), and
pointwise domination of every off-diagonal term by the diagonal ([E]).
The latter would give (Info-Off) with `Kappa = 1` on the displayed
instances if it held uniformly.

Missing: a uniform bound on `KL_e(H_{D'}, H_d)/KL_e(H_{D'}, H_e)` for
`d != e`. Since the means agree exactly off the diagonal, the natural
route is again a second-order (chi-square) comparison, and it is blocked
by the same computation as Obstruction 1: the per-term chi-square is
`Theta(1)` (the same marker-edge perturbation), while the diagonal KL is
`Omega(1/L)` (Lemma INFO). A proof would need a much sharper second-order
expansion of the count laws than chi-square, which is not supplied here.

A version with slowly growing `Kappa(L)` would still suffice for
Corollary 6.2 whenever `(Kappa(L)+1) U` stays polylogarithmic; no such
`Kappa(L)` is proved either.

## 7. The conditional corollary: exactly what it rules out

*If* (Info-Off) and (Info-Upper) hold with absolute `Kappa`, `U`, then the
repaired Corollary 6.2 of [x10-o4-seq-506.md](x10-o4-seq-506.md) applies
to target-measurable SEQ-TC front ends with worst-case work `<= C_w n L`
and gate `<= c_q N*`, at `u0 = max(3600, ceil(6 ln L))`, `D = D(L,u0)`:

```
D - 1 <= 8.7*10^6 (Kappa+1) U C_w c_q,
D - 1 > 45000 (Kappa+1) U C  =>  N_q(L,L,u0) > C N*(L,L,2^-u0).
```

What that rules out is a *growing lag budget* inside SEQ-TC: no such front
end can scan `D` lags with `D - 1` larger than a constant (depending on
`Kappa, U, C_w, c_q`) and still be `(P-complete)` at the gate with worst-case
linear work. It does not rule out constant-`D` front ends, front ends
outside SEQ-TC, or anything about `(P-sound)`, and it is not a general
lower bound. Both hypotheses remain **conjectures**.

## 8. Limits and failed approaches

* Exactness reaches `L = 32` for full `(d,e)` matrices (the integer DP is
  `O(L^3)`); the `U/L` regime is at `L >= 20000`, three orders of
  magnitude beyond, so no exact computation can prove (Info-Upper).
* General-`e` float evidence reaches `L = 1024`; `e = 1` reaches `65536`
  (accepted note). Larger `L` needs the `O(L^2)`-per-start convolution in
  a faster language; the pure-Python runs were cut off by the environment
  (SIGKILL at `L = 4096`, resource limit).
* The chi-square route and the chain-product route are recorded as
  blocked (Section 5) rather than pursued.
* No counterexample to either conjecture was found at any computed
  instance.

## 9. Gap-map update

One progress paragraph is added under O4 in
[m2-gap-map-506.md](m2-gap-map-506.md) before the "Closes M2 if proved?"
line, recording the exact structure, the general-`e` evidence and the two
obstructions. The O4 label is unchanged (**OPEN**).

## 10. Repairs from the independent audit (2026-12-17)

Independent audit: [x10-o4-upper-506-review.md](x10-o4-upper-506-review.md)
(own verifier
[`verify_506_x10_o4_upper_audit.py`](verify_506_x10_o4_upper_audit.py), 2620
checks, no shared code). Three statements are narrowed; no theorem count or
conclusion changes.

* **U1-A1** (Section 2, Lemma U1). The success step from state `T` had
  "new state `[b = T]`"; a success forces `Y_{i+e} = C`, so the new state
  is `0`. Checked exhaustively over all `4^m` chain contents for
  `m <= 4`: the literal reading mismatches the 4-state chain law on 128
  instances, the corrected reading on none. The weights themselves were
  correct.
* **U2-A1** (Section 2, Lemma U2). The proof as written is for a fixed
  start and orientation; the pooled laws used in Sections 3-5 need the
  joint-convexity step, now added. The measured chain-product number is
  the average of the per-start sums, which is what the bound justifies.
* **U-A2** (Status, Section 4, Ledger). "Between two fifths and a half" at
  `e = L/4` is too strong: the `L = 128` row is 0.3865. Narrowed to
  "between about 0.39 and 0.45" with the reproduced values.

## Ledger

- **Question.** At exactly `eps = 1/20`, gap-map leaf O4, the `B = L`
  slice: can the two missing SEQ-TC steps (Info-Upper)
  (`KL_e(H_{D'},H_e) <= U/L`) and (Info-Off) (off-diagonal KL sum
  `<= Kappa` times the diagonal) be proved, or what exactly obstructs
  them?
- **Result.** Neither is proved. Proved here: the chain decomposition of
  the one-read count law (Lemma U1) and KL subadditivity over chains
  (Lemma U2). Verified finite: the exact mean structure (off-diagonal
  equality, diagonal gap `tau_P (L-e)`), exact KL to `L = 32` with
  pointwise off-diagonal domination, and the `e = 1` cycle identity.
  Computed float: `L*KL` decreases in `e`, largest at `e = O(1)`, between
  about 0.39 and 0.45 at `e = L/4` (repair U-A2); a single `U` of order
  `10^3` is plausible. Two
  routes are blocked with the obstruction measured: chi-square is
  `Theta(1)` (not `O(1/L)`) and the chain-product bound is `Theta(1)`.
- **Epistemic class.** Analytical research note with two small proved
  lemmas, exact finite verification (`169` checks), and float evidence;
  both target steps stay labelled conjectures; not Lean-checked.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; `B = L`
  slice; `1 <= e <= D <= L/4`, `D' = L//4+1`; the `H_d` family; the
  audited SEQ-TC framework (Theorem KLB, repaired Corollary 6.2) at its
  audited scope.
- **Evidence.** Sections 2-4; [verify_506_x10_o4_upper.py](verify_506_x10_o4_upper.py)
  (`169` exact checks: law sanity, means, mechanism, diagonal intervals,
  off-diagonal domination, cycle identity, text); the accepted notes
  [x10-o4-seq-506.md](x10-o4-seq-506.md) and
  [x10-o4-info-506.md](x10-o4-info-506.md) with their audits.
- **Failed approaches.** Proving (Info-Upper) through
  `KL <= chi-square` (chi-square is `Theta(1)`); proving it through the
  chain-product bound (loses the `1/L` by pooling); transferring the
  paper's dense-rate bound (wrong regime: `Theta(L)` overlapping windows
  against `O(1)` markers); using mean equality off the diagonal as if it
  implied law equality (refuted exactly at `L = 8`).
- **Recommended next packet.** Either a sharp local expansion of the
  count law around the sparse Poisson limit (to get the `1/L` constant
  uniformly in `e`), or an entirely different route to (Info-Upper)
  (e.g. a martingale/Fisher-information bound along the chains), plus an
  independent audit of this note.
- **Branch and commit.** `research/506-s50-o4upper-20261216`, based on
  `origin/research/506-s50-o4infoaudit-20261216` (`e00d9be5`) with
  `origin/optimal-noisy` merged before the push; signed commit per
  `AGENTS.md`; pushed to `origin` by the ssh URL.
