# Independent audit of the R1 anchored-profile note before merge into `optimal-noisy` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit**, session 50, 2026-12-13, branch
`research/506-s50-r1profaudit-20261213`, based on
`origin/research/506-s50-r1prof-20261213` at `c75c0728` (unaudited).
The audited packet is `docs/research/x10-cand3-r1-506.md` with verifier
`docs/research/verify_506_x10_cand3_r1.py`. **This audit wrote none of
it.** Headline: the five obstruction conclusions — `SVOTE` success
`<= 165/256`, `SPARSE-EXACT` cost `Theta(nL^2)` worst case,
`BLOCK_M` success `<= 19/32`, `A0` success `<= 361/480`, scoped
`SS-FFT` success `<= 19/32` — all survive independent checking, and
the exact remaining open set `R_rem ∪ N_rem` is unchanged. Two proof
steps in Section 6 do not survive as written and are repaired below
with no change to any headline bound: the equality
`TV((X,Y),(Y,X)) = TV(Pois(λ+),Pois(λ-))` in Lemma 6.4 is false in
general (exact counterexample, verifier [T2]), so the large-`Λ`
Skellam bound `9/20` is not proved by that argument and is weakened
to `2/5` (all Theorem A0 uses is `>= 1/3`); and the Poisson-coupling
estimate `2Σs_i² ≤ 8θ/L³` in case (iii) rests on an unjustified bound
`Σs_i ≤ 2θ/L`, repaired by the deterministic bound `Σs_i ≤ 2θ` giving
`TV ≤ 8θ/L² ≤ 1/20` at the stated thresholds. The named classes are
precise and strengthened (anchor gratis), not straw men for the
routes they name, but their union does **not** exhaust natural
`O(nL)` ideas: the uniform-`C` sparse-sampling variant, adaptive or
data-dependent refinement, and growing-class exact sums by a
hypothetical `O(nL)` computation all fall outside every named class.
The note already lists these as open (Section 0.3(a)–(b)), so this is
a scoping confirmation, not a refutation. No general word-RAM lower
bound is claimed by the audited note or by this audit. Repairs
R-A1–R-A6 below are applied to the audited note as separate signed
commits following this audit commit on this branch.

Companion finite verifier (this audit's own, independent):
[`verify_506_x10_cand3_r1_audit.py`](verify_506_x10_cand3_r1_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness;
exhaustive or deterministic checks labelled finite evidence for the
listed instances only). 52 checks.

## 0. Verdict summary

| # | Item | Verdict |
|---|---|---|
| 1 | Imports vs merged repaired remainder + composition3 definitions | PASS (§1) |
| 2 | Class definitions precise, not straw men; natural `O(nL)` algorithms outside all classes | PASS with repair (wording/scope, §2) |
| 3 | `SVOTE` bound `165/256`; `SPARSE-EXACT` `Theta(nL^2)` and expected `>= nL^2/12960000` | PASS (§3) |
| 4 | Observed `C` positions per read are `Theta(L)`; rate `1/60` at exactly `1/20` | PASS (§3) |
| 5 | `BLOCK_M` bound `19/32`; hypercontractivity Lemma HC statement and constant | PASS with repair (wording, §4) |
| 6 | `A0` bound `361/480`; R0 three regimes cover all `(K,L)` with no gap | PASS with repair (R-A1, R-A2, R-A3; §5) |
| 7 | Scoped `SS-FFT` bound `19/32` | PASS with repair (R-A4; §6) |
| 8 | Obstructions at slice `B = L`, `u = 3` refute `(P-complete)` | PASS (§7) |
| 9 | Status honesty: class obstructions ≠ general lower bounds; open set unchanged | PASS with repair (R-A5, R-A6; §8) |

**Merge recommendation:** merge the R1 note (at `c75c0728`, via this
branch) into `optimal-noisy` after applying repairs R-A1–R-A6. No
headline bound, threshold `L0`, or open-set statement changes; R-A1
weakens only the internal large-`Λ` constant of Lemma 6.4 from `9/20`
to `2/5`, which Theorem A0 does not use.

## 1. Imports and interface (Item 1: PASS)

Checked against composition3-promise §1/§1.2/§3.2 (Definition P/V,
`C_506`, `N*`), the merged repaired
[x10-cand3-remainder-506.md](x10-cand3-remainder-506.md) (Theorem 6.2
open set; Theorems E–F scopes; Corollary G), its audit's repairs, and
[x10-cand3rest-506.md](x10-cand3rest-506.md) Lemmas 4.1/4.4/4.5,
Corollary 4.2, (I-VAR), (I-LAG):

- (I-P), (I-NUP) `N*(L,L,δ) ≤ 15000 L(t + ln L)`: as imported, scopes
  match (see §7 below for the slice use).
- (I-C3) Lemma 4.1 mean formula (distinct offsets), Corollary 4.2
  `P(g) ≤ 6` for primitive `A`-else truths, Lemma 4.3 anchoring
  (`N_3(g) = 1` iff rotation), Lemma 4.4 concentration
  `Pr[|ΔFbar − EΔF| ≥ 3/10] ≤ 2 exp(−n/(44500L))`, Lemma 4.5(2)
  tournament completeness: every use in the audited note is inside
  the stated hypotheses (mirror truths are primitive `A`-else
  three-`C` words in `C_506`; candidate offsets are distinct because
  the degenerate lag `L−x` is excluded from `A_x`). Lemma 2.1's use
  is correct: on the complement of Lemma 4.5(2)'s failure event the
  true class is the unique tournament winner, hence the unique
  argmax of `Fbar` over `G`. The audited note honestly carries the
  "repaired, not re-audited since" caveat for (I-C3)/(I-REM) in its
  import table.
- (I-VAR) `Var(F_g) ≤ 500L` (distinct offsets, at most three `C`'s)
  and the derived `Var(F ± F') ≤ 2000L`: matches cand3rest Lemma 4.4's
  proof scope; both uses in the audited note meet it.
- (I-LAG) pair means `E[P_d] = Ly0² + 2|C_S|y0d0 + d0²N_pair(d)`:
  used only for Theorem X (§3 below).
- Remainder Theorem F is **not** imported as a bound; the audited
  note's `BLOCK_M` differs from `BLOCK2` exactly where the remainder
  audit found the defect: `BLOCK_M` partitions `A_9`, excluding the
  degenerate lag `a = L−9` whose literal mean differs by `O(L)`.
  With that exclusion every lag has distinct offsets and the
  imported mean formula applies literally. This distinction is
  correctly drawn in the audited note (§4, scope paragraph).
- Standard theorems: Berry–Esseen (S1) with constant `1` (a safe
  weakening of the sharp `< 0.48`, as in the repaired remainder §1),
  Pinsker (S2) `TV ≤ √(KL/2)` with natural-log KL, and (S3)
  `Φ(−1/8) ≥ 7/16` (normal density `≤ 1/√(2π) < 1/2`, i.e. `π > 2`).
  Constants are stated as claimed; uses are the conditional
  (given reads) and iid forms, both within (S1). The elementary
  inequalities listed in §1 of the audited note check by the stated
  one-line calculus arguments. PASS.

## 2. Class definitions: precise, strengthened, but not exhaustive (Item 2: PASS with repair)

Each class is defined by its sampling/aggregation rule, work bound,
and output rule tightly enough that the proof's "correct output
requires event `E`" step is literally true:

- `SVOTE_x(J)`: anchor gratis, all anchors enumerated, `J` uniform
  draws per anchor, argmax vote (ties abstain). Correct output
  requires `Cnt(a0) > Cnt(c0)`. Giving the anchor gratis and
  enumerating **all** anchors strengthens the class, so the
  obstruction is stronger, not a straw man.
- `SPARSE-EXACT_x`: all pairs `(t,s) ∈ A_r × C_r`; cost statement is
  by definition of the iteration. Not a statistical claim.
- `BLOCK_M`: fixed `M`, equal contiguous groups over `A_9`
  (degenerate lag excluded), exact **normalized** block sums,
  output a lag in the argmax group. The proof shows correct output
  requires the argmax group to be the spike group `J`; this holds
  for *any* final choice of a lag inside the argmax group, even a
  read-dependent one. The §0.2 phrase "any function of the argmax
  group" undersells this; repaired by R-A5.
- `A0(c1)`: nonadaptive uniform triples, `1 ≤ K ≤ c1L` fixed,
  anchor-free. Correct output requires target count > mirror count.
- `SS-FFT(C_W)`: radix-2 FFT stage-1 kind (length `≥ 2L`, butterfly
  count `≥ L log2 L` per read by the kind's definition), block size
  `ceil(√L)`, `n1 ≥ N_BE`, total time `≤ C_W nL`. Scoped exactly as
  the audited note states; see §6 for the stage-2 caveat (R-A4).

**Natural `O(nL)` algorithms outside all named classes exist.** The
packet asks for one; there are three clean examples, all already
listed as open in the audited note (§0.3(a)–(b), §7), so the note's
honesty is confirmed:

1. **Uniform-`C` sparse sampling**: per anchor, sample the third
   position uniformly among the read's observed `C` positions
   (`J` fixed draws). Work is `O(nL)` (one `O(L)` scan per read to
   list `C_r` and `A_r`, `O(1)` per draw). This is outside `SVOTE`
   (uniform *positions*, not uniform observed `C`'s); the audited
   note's §3.2 scope paragraph and §7 correctly leave it open.
2. **Adaptive/data-dependent refinement**: e.g. a coarse-to-fine
   lag search whose later sampling distribution depends on earlier
   reads, or data-dependent block partitions. Outside `BLOCK_M`
   (fixed partition), `A0` (nonadaptive), and `SVOTE` (fixed `J`
   uniform draws). Listed open in §0.3(a).
3. **Growing classes `b = Θ(log L)` with exact class sums computed
   by a hypothetical `O(nL)` method outside kinds (i)–(iii)**:
   outside `BLOCK_M` (fixed `M`) by definition. Listed open in
   §0.3(b).

Verdict: the definitions are not straw men for the routes they
name (each is the strongest natural form of its route: anchor
gratis, all anchors enumerated, exact block sums, any final
in-group choice), and the note never claims exhaustiveness. PASS
with the wording repairs R-A4/R-A5.

## 3. `SVOTE`, `SPARSE-EXACT`, and `Θ(L)` observed `C` positions (Items 3–4: PASS)

**Theorem S recomputed.** With `x = 9`, `a0 = 3000`, `c0 = L−3009`,
imported Lemma 4.1 + Corollary 4.2 + Lemma 4.3 give
`Δ = E[F_3000] − E[F_c0] ∈ [d0³ − 6y0d0², d0³ + 6y0d0²]
= [98/135, 3038/3375]` (verifier [A2]: `d0³ = 2744/3375`,
`6y0d0² = 98/1125`). Good events: `G1` failure
`≤ 2exp(−n0/(44500L)) ≤ 1/16` since `n0/(44500L) ≥ C_s(3+lnL)/44500
> 4 > ln 32` on `L ≥ ceil(exp(1769472000/C_s))` (`e⁴ > 32` from
`e > 12/5`, verifier [B2]); `G2a` failure
`≤ 8000·108000²/(n0L) ≤ 1/16` by Chebyshev with
`Var(F+F') ≤ 2000L`, `m2 ≥ L/108000`, `n0 ≥ 3L`, `L ≥ 2·10⁸`
(verifier [V2]). On `G1 ∩ G2a` (probability `≥ 7/8`):
`μ(Y) ≤ (5/4)Jn0/L` (`8101/6750 ≤ 5/4`),
`σ²(Y) ≥ Jn0/(216000) − Jn0/L ≥ Jn0/432000` for `L ≥ 432000`
(per-trial `(p−p')² ≤ 1/L²`, `|A_r| ≤ L`), `σ(Y) ≥ 64`, and
`μ/σ ≤ 823√(Jn0)/L ≤ 823√(4JC_s)/L^{1/4} ≤ 1/8` for
`L ≥ 4·10¹⁶(JC_s)²` (`√432000 ≤ 658`, `13168⁴ ≤ 4·10¹⁶`, verifier
[V2]). Conditional Berry–Esseen with `E|ξ−μ_r|³ ≤ 2Var(ξ)`
(`|ξ−μ_r| ≤ 2` pointwise) gives `P(D ≤ 0 | Y) ≥ Φ(−1/8) − 2/σ
≥ 13/32`; unconditioning, error `≥ (7/8)(13/32) = 91/256` on each
mirror member, success `≤ 165/256 < 7/8` (verifier [S2]). The
mirror argument under `S'` is identical with lags swapped. PASS
exactly as stated.

**Theorem X recomputed.** Worst case all-`C` reads give
`|A_r| = |C_r| = L`, hence `L²` increments per read, `Θ(nL²)`
total on an admissible size-`nL` input: not worst-case `O(nL)`.
Under an `R1` truth, (I-LAG) with `N_pair(x) = 1` gives
`E|A_r| = Ly0² + 6y0d0 + d0² ≥ L/3600`; `A_r ⊆ C_r` gives
`E|A_r × C_r| ≥ E|A_r|² ≥ (L/3600)² = L²/12960000` by Jensen
(verifier [A2]). Expected cost therefore exceeds budget by factor
`≥ L/12960000 → ∞`. PASS exactly as stated. The remark's
`Θ(nL²/216000)` heuristic (`E|A_r|·E|C_r| ≈ (L/3600)(L/60)`) is
labelled a remark and is not load-bearing; the proof needs no
correlation assumption.

**`Θ(L)` observed `C` positions (Item 4).** This is exactly what
the audited note means and it is right at `eps = 1/20`. At `h = L`
a read covers each truth position once: exactly 3 positions are
clean-`C`, observed `C` with probability `x0 = 19/20`; the other
`L−3` positions are clean-non-`C`, observed `C` with probability
`eps/3 = 1/60` (substitution chooses one of the three other
letters uniformly, so a specific target letter gets `eps/3`).
Hence `E|C_r| = 3x0 + (L−3)y0 = Ly0 + 3d0 ≥ L/60` (verifier [A2],
checked as an exact identity). The "few `C` positions" premise
fails for observed reads because noise creates `C`'s at rate
`1/60` per position on `Θ(L)` positions, regardless of the genome
having only three `C`'s. Similarly `E|A_r| ≥ L/3600`. PASS.

## 4. `BLOCK_M` and the hypercontractivity lemma (Item 5: PASS with repair)

**Lemma HC is correct as stated, including the constant.**
Single variable: `E[(a+bη)⁴] ≤ a⁴ + 6a²b² + 31|a||b|³ + 59b⁴
≤ (a²+9b²)²`, the last step being `b²(12a² − 31|a||b| + 22b²) ≥ 0`,
a positive-semidefinite form since `31² = 961 ≤ 1056 = 4·12·22`
(verifier [H2]: discriminant check plus the polynomial identity on
an integer grid). Induction on `N` for all degrees simultaneously
is valid: `F = F0 + η_N F1` with `deg F0 ≤ k`, `deg F1 ≤ k−1`
(multilinearity in `η_N`), the pointwise single-variable bound,
triangle inequality in `L²`, and orthogonality
`E[F²] = E[F0²] + E[F1²]` give `E[F⁴] ≤ 9^{2k}(E[F²])²`. Corollary
for `k = 3`: `9⁶ = 531441`, `‖F‖₃ ≤ ‖F‖₄ ≤ 27‖F‖₂`,
`E|F|³ ≤ 27³(E[F²])^{3/2} = 19683·… ≤ 20000·…` (verifier [H2]).
Moment hypotheses at both `p ∈ {1/60, 19/20}` recomputed from
`m3² = (1−2p)²/(p(1−p))` (`3364/59` resp. `324/19`, both
`≤ (31/4)²`) and `m4 = (1−3pq)/(pq)` (`3423/59` resp. `343/19`,
both `≤ 59`), verifier [H2]. PASS.

**Variance lower bound (audited note Lemma 4.1, §4.2) rechecked.**
Given rotation `r`, `D_r` is multilinear in the indicators (all
lags in `A_9` have distinct offsets), so
`Var(D_r|r) = Σ_{S≠∅} c_S² Π_{i∈S} v_i` with
`v_i = p_i(1−p_i) ≥ 59/3600 ≥ 1/64`. Degree-3 triples with a single
representation (`t,t+9,t+9+a`) have `|c_T| ≥ 1/b_max`; a triple
with two representations has two forward-9 pairs, forces the
progression `{t,t+9,t+18}` with representations `(t,9)` and
`(t+9,L−18)` (for `L > 27`; a third forward pair would need
`L | 27`), and there are at most `2L` such representation pairs.
Hence at least `(b_J + b_{J'})L/2 ≥ b_min·L` degree-3 monomials
contribute, each `≥ b_max^{−2}(1/64)³`, giving
`Var(D_r) ≥ L/(524288 b_max)`. Rotation-invariance of the
conditional mean and law (full-circle sums at `h = L`) is correct.
Third moment via Lemma HC + Lemma 4.2: PASS.

**Mean and ratio.** Per lag, imported Lemma 4.1 summed over a
group gives the audited note's formula; the `b_J N_pair(9)` term
is common to both groups and cancels in the normalized
difference (the note omits this clause; R-A5 adds it). With
`pairsum_J ≤ 15` (crude subset bound: `Σ_{a∈J} N_pair(a) ≤ 6`,
`Σ_{a∈J} N_pair(9+a) ≤ Σ_d N_pair(d) = 9`; verifier [A2] checks
the totals `9` and `6` exhaustively for `L ≤ 12`), under `S`:
`1/(4b_max) ≤ μ ≤ 4/b_max` via `82/225 ≥ 1/4` and
`(d0³ + 15y0d0²) ≤ 2` (verifier [A2]); symmetric under `S'`.
Ratio `μ/σ_bar ≤ 8192√(C_sM)/L^{1/4} ≤ 1/8` for
`L ≥ 10²⁰(C_sM)²` (`65536⁴ = 2⁶⁴ ≤ 10²⁰`). Berry–Esseen error
`≤ 20000/√n0 ≤ 1/32` for `n0 ≥ 640000²`, which holds at
`L ≥ 2·10¹¹`. Hence `P_S(Dbar ≤ 0) ≥ 13/32`, success `≤ 19/32
< 7/8` on each mirror member (ties abstain, so success requires
`Dbar > 0`). Group separation at `a* = 3000` for `L > 12020` is
correct (`b_max < |c0 − 3000|`). PASS with repair R-A5 (wording
only: pair-sum derivation sentence and final-lag phrase).

## 5. `A0` and the R0 regimes (Item 6: PASS with repair R-A1–R-A3)

**Coverage: no gap.** Case (ii) is `θ ≥ 1769472000`, case (iii) is
`θ < 1769472000`; together they partition all `(K,L)` with
`1 ≤ K ≤ c1L`. Case (i) (`E[λ+ + λ−] ≤ 1/4`) overlaps harmlessly.
`θ = Kn0/L²` is deterministic given `(K,n0,L)`, so no randomness
hides in the case split. Good events `G1`/`G2a` have probability
`≥ 7/8` at `L ≥ L0_af` exactly as in §3 above (verifier [V2]).

**Case (i), scarce votes — R-A3 (wording).** As written,
`P(D = 0 | Y) = Π(1 − p_i − p'_i)` is false: `{D = 0}` also
contains cancelling-vote outcomes. The needed inequality
`P(D ≤ 0 | Y) ≥ P(no votes | Y) = Π(1−p_i−p'_i) ≥ 1 − (λ+ + λ−)`
is correct (no-vote event `⊆ {D = 0}`, and `Π(1−x_i) ≥ 1 − Σx_i`),
so error `≥ 3/4` stands. Repair: replace `=` by `≥` with the
subset clause.

**Case (ii), abundant votes: PASS.** `σ²(Y) ≥ θ/432000 ≥ 4096`
for `θ ≥ 1769472000` (`432000·4096 = 1769472000`, verifier [V2]);
`μ/σ ≤ 1646√(c1C_s)/L^{3/4} ≤ 1/8` for `L ≥ 10²⁴(c1C_s)²`
(verifier [V2]); conditional Berry–Esseen as in §3 gives error
`≥ 91/256`.

**Case (iii), intermediate — R-A1, R-A2 (proof repairs; bound
unchanged).** Lemma 6.3 (Poisson coupling) is correct as proved:
per-trial `TV(V_i,W_i) ≤ 2s_i²` (cell differences `≤ s²/2, s², s²`
plus outside mass `≤ s²`, halved), independent couplings sum to
`TV ≤ 2Σs_i²`. Its application in case (iii) bounds
`2Σs_i² ≤ 2·(2/L²)·(2θ/L)`, i.e. `Σs_i ≤ 2θ/L`. That premise is
unjustified conditional on `Y`: `Σs_i = Λ = (K/L³)Σ(F+F')`, and
`G1 ∩ G2a` supplies only *lower* bounds on `Σ(F+F')`; the average
of `F` is `Θ(L)`, not `≤ 2`. **R-A2:** use the deterministic
`F ≤ L`, giving `Λ ≤ 2Kn0/L² = 2θ`, hence
`TV ≤ 2·(2/L²)·2θ = 8θ/L² ≤ 8·1769472000/(2·10⁸)² ≤ 1/20`
(verifier [V2]: `160·1769472000 ≤ (2·10⁸)²`). The `1/20`
conclusion is unchanged at the stated `L0_af ≥ 2·10⁸`.

Lemma 6.4's large-`Λ` proof asserts
`TV((X,Y),(Y,X)) = TV(Pois(λ+),Pois(λ−))`. **This equality is
false in general** (R-A1): for `P = (1,5,5)/11`,
`Q = (5,1,5)/11` on three points, `TV(P,Q) = 4/11` but
`TV(P⊗Q, Q⊗P) = 64/121 > 4/11` (verifier [T2], exact). Data
processing gives only `TV(D,−D) ≤ TV(P⊗Q,Q⊗P)`, and the triangle
inequality through `Q⊗Q` gives the universal
`TV(P⊗Q,Q⊗P) ≤ 2TV(P,Q)`. With Pinsker
`TV(P,Q) ≤ √(1/112) ≤ 1/10` (KL `≤ 1/56` as proved: the
`λ-[(1+t)ln(1+t)−t] ≤ δ²/(2λ−)` step and `λ− ≥ 7Λ/16` are
correct), the repaired bound is `TV(D,−D) ≤ 1/5`, hence
`P(X ≤ Y) ≥ 2/5` for `Λ > 1` (replacing `9/20`). The small-`Λ`
case `P(X≤Y) ≥ e^{−Λ} ≥ 1/3` is unchanged. In case (iii) the
application needs only `≥ 1/3 − 1/20 = 17/60`, and
`2/5 − 1/20 = 7/20 ≥ 17/60` (verifier [S2]), so Theorem A0's error
`≥ (7/8)(17/60) = 119/480`, success `≤ 361/480 < 7/8`, is
unchanged. Whether `9/20` holds for the Poisson pair itself is
not proved here and is not needed; the audited argument for it
cannot be repaired by the false equality (numerically
`TV(D,−D)/TV(P,Q) → √2` for large Poisson means, so the chain
`TV(D,−D) ≤ TV(P,Q)` is false even for Poissons).

Also verified in case (iii): `δ²/Λ ≤ 337500θ/L² ≤ 1/64` for
`L ≥ 2·10⁸`, `θ < 1769472000` (verifier [V2]), and
`s_i = p_i + p'_i ≤ 2/L²` from `F ≤ L`. PASS with repairs
R-A1–R-A3.

## 6. Scoped `SS-FFT` (Item 7: PASS with repair R-A4)

Time cap: stage-1 FFT alone costs `≥ n1 L log2 L` (radix-2 kind,
length `≥ 2L`), so `n1 ≤ C_W n0/log2 L ≤ 6C_WC_sL` at `n0`
(`(3+lnL)/log2 L ≤ 4` via `ln2 < 7/10`, `(4/3)·4 ≤ 6`; verifier
[V2]). Block choice at `b = ceil(√L)`: second-from-bottom full
group `J` has smallest lag `a* ∈ [b, 3b)` (bottom remainder `< b`
plus the bottom full group), `c* = L−9−a*` lies in a distinct top
full group, both groups have size exactly `b`, and
`S = (9,a*,c*)`, `S' = (9,c*,a*) ∈ R1` for `L ≥ L0_ss` (`b > 2000`,
`a*,c* ∈ (2000, L−2000)`, gaps pairwise distinct hence primitive).
Verifier [C2] checks this indexing at the analogous finite
instance `L = 5000000`. Lemmas of §4.2 applied with
`b_min = b_max = b` give ratio
`μ/σ1 ≤ 3550√(C_WC_s/b) ≤ 1/8` for `b ≥ 28400²C_WC_s`
(`2·√3145728 ≤ 3550`, `28400² ≤ 10¹⁰ ≤ √L` at `L ≥ L0_ss`;
verifier [V2]), and Berry–Esseen error `≤ 1/32` by the scope
assumption `n1 ≥ N_BE`.

Two repairs (R-A4): (a) the step "`P(Dbar ≤ 0) ≥ 13/32`, hence
stage-1 selects `J` with probability at most `19/32`" needs the
left-limit sentence `P(Dbar < 0) = sup_{x<0} P(Dbar ≤ x) ≥
Φ(−μ/σ) − 1/32` (Berry–Esseen applied at `x ↑ −μ/σ`), after which
`P(select J) ≤ P(Dbar ≥ 0) ≤ 19/32` holds for **any** tie-break,
including ties in favour of `J`. (b) No `O(nL)` realization of
stage 2 (exact `Fbar_a` for `b = √L` lags within total budget
`C_W nL`) is exhibited in the audited note; Theorem SS is
conditional on class membership (total time `≤ C_W nL` assumed),
and is vacuous if the class is empty. Its content — the stage-1
time-versus-coarse-decision tradeoff for any member — is correct,
and the scope paragraph should say so. PASS with repair R-A4;
bound `19/32` unchanged (it is not `21/32`: the left-limit
argument removes the atom issue entirely).

## 7. Slice `B = L`, `u = 3` refutes `(P-complete)` (Item 8: PASS)

Definition P (composition3 §3.2) requires, for a branch with
`N_q(B,L,u) ≤ c_q N*(B,L,2^{−u})`, success probability
`≥ 1 − 2^{−u}` at **every** `u ≥ 3` and every `n ≥ N_q`.
At `u = 3` (`δ = 1/8`, `t = 3`) the imported bound
`N*(L,L,1/8) ≤ 15000L(3 + ln L)` gives, for any hypothetical
in-class `(P-complete)` procedure with constant `c_q`, the choice
`C_s := max(1, 15000 c_q)` (the audited theorems quantify over all
fixed `C_s ≥ 1`), whence `n0 = ceil(C_sL(3+lnL)) ≥ c_qN* ≥ N_q`
at the slice `B = L` (so `h = L`). Success `< 7/8` at `(B,u) =
(L,3)` therefore refutes `(P-complete)` for that procedure.
Giving the anchor gratis and fixing `h = L` only strengthens the
estimator class, so the refutation applies a fortiori to
length-blind members. The mirror truths lie in `C_506`: primitive
`A`-else three-`C` words at `h = L` have singleton own-length
fibre (the `L`-spectrum is the multiset of rotations, which
determines the rotation class), and `R1`/`R0` membership is
checked in §3/§5 above (verifier [C2] finite instances plus the
general directed-distance arguments). PASS.

## 8. Status honesty and remaining open set (Item 9: PASS with repair R-A5–R-A6)

The audited note claims no general lower bound, no completeness
on `R1`/`R0`/`N_rem`, and no milestone completion (status header,
§0.2 header "for the named classes only", §0.3, ledger). The open
set `R_rem ∪ N_rem` with `R_rem = R1 ∪ R0` matches remainder
Theorem 6.2's repaired statement verbatim, and subcases (a)–(d)
honestly list what remains open (non-class `O(nL)` computations,
growing-class argmax, bounded-read first stages, non-sampled
`R0` methods). Computation kinds (i)–(iii) are costed "by
definition of the kinds" and explicitly do not exclude a fourth
kind. This is accurate.

Two wording repairs: (R-A5, §4 above) the pair-sum derivation
sentence (`= 6+3 = 9` should be the crude subset bound `≤ 9`,
with the `N_pair(9)` cancellation made explicit) and the
`BLOCK_M` final-lag phrase. (R-A6) §7/§0.2 describe the pairwise
block signal-to-noise ratio at `b = Θ(log L)` as "`Θ(1)` /
`Θ(√C_s)`": what is proved is the *upper* bound
`≤ 4√(524288n0/(Lb))`, which is `O(√C_s)` (constant in `L`) for
`b = Θ(log L)` and therefore does not force the ratio to `0`;
the actual order would need a matching variance upper bound not
proved in the note. The conclusion drawn ("pairwise comparison
does not obstruct; argmax question open") is the correct
conservative one; only the `Θ` wording overstates. R-A6 also
fixes the §9 ledger's "`n1 ≤ 4C_WC_sL`" to the proved
`n1 ≤ 6C_WC_sL` of §5/§0.2, and disambiguates the §4.2 lemma
numbers from imported Lemma 4.1 at their §5 use. PASS with
repairs R-A5–R-A6.

## 9. Repairs (exact)

Applied to `docs/research/x10-cand3-r1-506.md` as separate signed
commits after this audit commit. Line references are to
`c75c0728`.

- **R-A1 (Lemma 6.4, §6).** Statement: replace "`≥ 9/20` if
  `Λ > 1`" by "`≥ 2/5` if `Λ > 1`". Proof: replace
  "`TV(D,−D) ≤ TV((X,Y),(Y,X)) = TV(Pois(λ+),Pois(λ−))`" by
  "`TV(D,−D) ≤ TV((X,Y),(Y,X)) ≤ TV((X,Y),(Y',Y)) +
  TV((Y',Y),(Y,X)) = 2TV(Pois(λ+),Pois(λ−)) ≤ 1/5` (triangle
  inequality through the intermediate law with both coordinates
  `Pois(λ−)`; each step has `TV = TV(Pois(λ+),Pois(λ−))` by the
  common-coordinate identity)", and "`(1 − 1/10)/2 = 9/20`" by
  "`(1 − 1/5)/2 = 2/5`". The application in case (iii) is
  unchanged (`≥ 1/3` in both subcases). §8 [S] description updated
  accordingly.
- **R-A2 (case (iii), §6).** Replace
  "`TV ≤ 2Σs_i² ≤ 2·(2/L²)·(2θ/L) = 8θ/L³ ≤ 1/20` for `L ≥ 10^6`
  at `θ < 1769472000` (absorbed in `L0_af`; indeed
  `8·1769472000/10^18 ≤ 1/20`)" by "`TV ≤ 2Σs_i² ≤
  2·(2/L²)·Λ ≤ 8θ/L² ≤ 1/20`, using the deterministic bound
  `Λ = (K/L³)Σ(F+F') ≤ 2Kn0/L² = 2θ` (since `F ≤ L`) and
  `θ < 1769472000 ≤ (2·10⁸)²/160` at `L ≥ L0_af ≥ 2·10⁸`".
- **R-A3 (case (i), §6).** Replace "`P(D = 0 | Y) =
  Π(1 − p_i − p'_i) ≥ 1 − (λ+ + λ−)`" by "`P(D ≤ 0 | Y) ≥
  P(\\text{no votes} | Y) = Π(1 − p_i − p'_i) ≥ 1 − (λ+ + λ−)`
  (the no-vote event is contained in `{D = 0}`)".
- **R-A4 (SS-FFT, §5).** (a) After the Berry–Esseen bound insert:
  "`P(Dbar_1 < 0) ≥ Φ(−μ/σ_1) − 1/32 ≥ 13/32` by applying
  Berry–Esseen at `x ↑ −μ/σ_1` and taking the supremum over
  `x < −μ/σ_1`; hence `P(select J) ≤ P(Dbar_1 ≥ 0) ≤ 19/32` for
  any tie-break." (b) Scope paragraph: add "No `O(nL)`
  realization of stage 2 within the budget is exhibited; the
  theorem is conditional on class membership (total time
  `≤ C_W nL` assumed) and is vacuous if the class is empty."
- **R-A5 (BLOCK_M wording, §0.2/§4.3).** (a) §0.2: "the final lag
  being any function of the argmax group" → "the final lag being
  any choice (even read-dependent) of a lag in the argmax
  group". (b) §4.3: replace "`Σ_a N_pair(9+a) = 6+3 = 9`" by
  "`Σ_{a∈J} N_pair(9+a) ≤ Σ_d N_pair(d) = 9` (crude subset
  bound)", and add "(the `b_J·N_pair(9)` term from the pair
  `(0,9)` is common to both groups and cancels in the
  normalized difference)" after the `E[S_J]/b_J` display.
- **R-A6 (status wording).** §0.2/§7 growing-class bullet:
  "`Θ(√C_s)` / `Θ(1)`" → "the proved upper bound is
  `O(√C_s)`, constant in `L` (a matching variance upper bound,
  hence the actual order, is not proved here)". §9 ledger:
  "`n1 ≤ 4C_WC_sL`" → "`n1 ≤ 6C_WC_sL`". §5: "By Lemmas 4.1–4.2"
  → "By Lemmas 4.1–4.2 of Section 4.2".

## 10. Finite verifier

`python3 docs/research/verify_506_x10_cand3_r1_audit.py`
(standard library and `fractions.Fraction` only; exact
integer/Fraction arithmetic; no floating point in any decision;
no randomness).

It checks: [A2] channel constants from `eps = 1/20`, signal
intervals, `82/225 ≥ 1/4`, `G1` endpoints, the `E|C_r| = L/60 +
3d0` identity, `3600²`, and pair totals `9`/`6` exhaustively for
`L ≤ 12` (finite evidence for the counting identity); [B2]
`e`/`ln2` brackets with rational tails; [V2] threshold
inequalities in polynomial form (`13168⁴ ≤ 4·10¹⁶`,
`65536⁴ = 2⁶⁴ ≤ 10²⁰`, `1646/10¹⁸ ≤ 1/8`, Chebyshev threshold,
`1769472000` sigma threshold, repaired Poisson bound
`160·1769472000 ≤ (2·10⁸)²`, SS-FFT thresholds); [H2]
hypercontractivity discriminant, single-variable polynomial
identity on an integer grid, standardized Bernoulli moments
recomputed from `p`, third-moment constant, Berry–Esseen
threshold; [S2] final fractions `91/256`, `165/256`, `19/32`,
`119/480`, `361/480` and the repaired Skellam arithmetic
(`2/5 − 1/20 = 7/20 ≥ 17/60`); [T2] the exact counterexample
`TV(P,Q) = 4/11 < 64/121 = TV(P⊗Q,Q⊗P) ≤ 2TV(P,Q)`; [C2] finite
instances: `Pk`/period checks for the R1 pair at `L = 10000` and
R0 pair at `L = 20000`, block-partition separation at
`L = 100000`, `M = 2,3`, the SS-FFT block-choice indexing at
`L = 5000000`, and a brute-force mean-formula check at one
`L = 5` instance (evidence for that instance only).

Recorded output 2026-12-13 (52 checks, all passing):

```
OK: all x10-cand3-r1-audit checks passed (52 checks)
```

## 11. Ledger

- **Question.** Independent audit, before merge into
  `optimal-noisy`, of the R1 anchored-profile note
  (`x10-cand3-r1-506.md` at `c75c0728`, #506 milestone 2, exactly
  `eps = 1/20`): are the named class definitions precise and
  non-straw-man, each success bound exact, the `Θ(L)` observed-`C`
  claim and `1/60` rate right, the hypercontractivity lemma and
  constant correct, the R0 regimes gap-free, the `B = L`, `u = 3`
  slice logic valid, and the status honest?
- **Result.** All five obstruction conclusions survive:
  `SVOTE ≤ 165/256` (PASS), `SPARSE-EXACT` `Θ(nL²)` worst case
  with `E|C_r| ≥ L/60` at rate `eps/3 = 1/60` (PASS), `BLOCK_M
  ≤ 19/32` via a correct degree-3 hypercontractivity lemma
  (constant `9^{2k}`, third-moment `≤ 20000`) (PASS with wording
  repair), `A0 ≤ 361/480` with gap-free three-regime coverage
  (PASS with repairs R-A1–R-A3: Lemma 6.4's TV equality is false
  in general — exact counterexample — weakened to `2/5`, final
  bound unchanged; Poisson `Σs_i²` derivation repaired to
  `8θ/L² ≤ 1/20`), scoped `SS-FFT ≤ 19/32` (PASS with repair
  R-A4: Berry–Esseen left-limit sentence for ties, stage-2
  emptiness caveat). Classes are precise and strengthened
  (anchor gratis) but not exhaustive: uniform-`C` sparse
  sampling, adaptive/data-dependent refinement, and
  growing-class exact sums outside kinds (i)–(iii) fall outside
  all named classes and remain open, as the note itself states.
  Slice logic and status honesty PASS (repairs R-A5–R-A6).
  Open set `R_rem ∪ N_rem` unchanged; no general lower bound
  claimed by either note.
- **Epistemic class.** Independent audit note; proofs/finite
  checks here from the audited note's stated imports at their
  audited scopes plus standard theorems as cited there; finite
  verifier evidence for listed instances only; repairs R-A1–R-A6
  applied as separate signed commits after this audit; no kernel
  check; no milestone completion.
- **Assumptions.** The #506 scope lock (exactly `eps = 1/20`;
  primitive singleton-fibre truths; branching; `n` iid
  uniform-start oriented reads; estimator blind to `h`/`B`;
  `N_A ≤ C N*` uniformly in `B ≥ L`, `0 < δ ≤ 1/8`; worst-case
  word-RAM `O(nL)`); Definition P/V and `N*` as in composition3;
  the word-RAM model as stated in the audited note §0.
- **Evidence.** Sections 1–8 above; verifier output in §10
  (52 exact checks, integers/Fraction only); the audited note's
  own verifier (65 checks) re-run and passing;
  `scripts/check-research-docs.py` passes on this branch.
- **Failed approaches (in this audit).** Two candidate gaps were
  investigated and resolved in the note's favour: the SS-FFT tie
  atom (Berry–Esseen left-limit gives `19/32` for any tie-break,
  no `21/32` loss) and the `BLOCK_M` final-lag restriction (the
  proof covers read-dependent in-group choices). Three genuine
  defects were found and repaired: Lemma 6.4's false TV equality
  (counterexample `P=(1,5,5)/11`, `Q=(5,1,5)/11`), case (iii)'s
  unjustified `Σs_i ≤ 2θ/L` premise, and case (i)'s false
  `P(D=0|Y)` equality (inequality direction correct). Attempts
  to find a straw-man or an in-class refutation of any headline
  bound failed; the natural outside-class examples above were
  confirmed already-open in the audited note.
- **Recommended next packet.** Merge the repaired R1 note into
  `optimal-noisy`. Next research packet as the audited note's
  §9 recommends: (a) an `O(nL)` algorithm outside the named
  classes for `R1` (uniform-`C` sampling analysis, adaptive
  refinement, or growing-class `b = Θ(log L)` argmax), or (b) a
  delimited word-RAM lower bound separating `O(nL)` from
  `O(nL log L)` for the anchored profile, or (c) bounded-read
  first stages (`n1 < N_BE`) for sample splitting.
- **Branch and commit.** `research/506-s50-r1profaudit-20261213`,
  based on `origin/research/506-s50-r1prof-20261213` at
  `c75c0728`; audit commits signed (Otto Jung, GPG `-S`,
  co-authored-by the managed agent identity), repairs as
  separate signed commits; pushed to origin (verified with
  `git ls-remote`); no merge into `main`; no GitHub post.
