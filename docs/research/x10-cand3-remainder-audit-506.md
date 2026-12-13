# Independent audit of the three-`C` remainder note before merge into `optimal-noisy` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit**, session 50, 2026-12-13, branch
`research/506-s50-r3caudit-20261213`, based on
`origin/research/506-s50-r3c-20261213` at `9631c14a` (unaudited). The
audited packet is `docs/research/x10-cand3-remainder-506.md` with verifier
`docs/research/verify_506_x10_cand3_remainder.py`. **This audit wrote none
of it.** Headline: Theorems A–D, the combined-branch completeness on
`H_S ∪ H_A ∪ R_collapse ∪ N_bin^good`, the slice soundness at `B = L`,
the union budget `21/32`, and the exact remaining open set
`R_rem ∪ N_rem` all survive independent checking (with the minor repairs
listed below). **Theorem F as stated FAILS**: the two-block class
`BLOCK2` includes the degenerate lag `a = L−9`, whose literal mean
differs from the value the proof uses by `59L/216000 + 24017/27000`
(`O(L)`, not `O(1)`), and the claimed symmetric error bound
`≥ 13/32` on *each* mirror member is false for the class as literally
defined; two further steps of the Section 7.3 proof (the pair-sum
bound `12` in place of `15`, and the two-disjoint-pairs fourth-moment
estimate) are unjustified as written. An exact literal repair is
given in §8 (error `≥ 31/32` on `S`, via a new ANOVA variance lemma
and Chebyshev), so the obstruction *conclusion* for `BLOCK2` stands,
but Theorem F must be restated before merge. No Lean, no manuscript
change, no milestone completion. Goal A is not achieved by the audited
note and this audit claims nothing new toward it beyond the repairs.

Companion finite verifier (this audit's own, independent):
[`verify_506_x10_cand3_remainder_audit.py`](verify_506_x10_cand3_remainder_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness; exhaustive
or deterministic sweeps labelled finite evidence for the listed
instances only). 51 checks.

## 0. Verdict summary

| # | Item | Verdict |
|---|---|---|
| 1 | Imports vs merged audited cand3rest + composition3 definitions | PASS with repair (minor, §1) |
| 2 | Letter-permutation symmetry at exactly `1/20`; blindness/`O(nL)` of renaming | PASS (§3) |
| 3 | Threshold constants `216000`, `84120`; `N_A(L,u+3)` scale | PASS (§2; invocation-exponent wording) |
| 4 | `N_ext ≤ 8·10^13 N*` uniform in `B ≥ L` | PASS with repair (wording, §4) |
| 5 | Soundness scope: slice `B = L` only vs Definition P | PASS as stated; exactly what is/is not shown in §4 |
| 6 | Union budget `21/32` | PASS (§4) |
| 7 | Remaining open set `R_rem ∪ N_rem` is the exact complement; no case dropped | PASS (§5) |
| 8a | Theorem D (relabelling does not extend) | PASS (§6) |
| 8b | Theorem E (bounded-anchor voting obstruction) | PASS with repairs (§7) |
| 8c | Theorem F (two-block aggregation obstruction) | **FAIL as stated**; exact repair in §8 |
| 9 | Corollary G; status honesty (method-class ≠ general lower bound) | PASS with repair (consequence of 8c) |

**Merge recommendation:** merge the audited note with Theorems A–D and
Corollary G after (i) restating Theorem F per repair R-F (§8.4) or
withdrawing its symmetric form, and (ii) applying the minor wording
repairs R-1–R-6 (§9). The completeness/soundness content (Theorems A–C)
needs no mathematical change.

## 1. Imports and interface (Item 1: PASS with repair)

Checked against the merged, audited and repaired cand3rest note on
`origin/optimal-noisy` (byte-identical to the copy on this branch) and
composition3-promise §1/§1.2/§3.2/§4 (items 1–4 of X5):

- (I-P) Definition P/V, `C_506`, `N*`: composition3 §1.1 gives the merged
  channel `K(a,a)=19/20`, `K(a,b)=1/60` for `a≠b`, uniform-start
  oriented reads, estimator receives neither `h` nor `B`. Definition P
  (§3.2 there) requires (P-complete) for every `B ≥ |S|` and (P-sound)
  for every `B ≥ L`, every `S` with `|S| ≤ B`. The audited note's
  "(P-complete)" is at the cand3rest scope (`|S| = L`, comparator `B`
  arbitrary); its "(slice P-sound) at `B = L`" is strictly weaker than
  Definition P's (P-sound). See §4 for exactly what is shown.
- (I-X5) monotonicity in `B` and `N*(L,L,2^-u) ≥ 10^-8 L(u+ln L)`:
  composition3 X5(1)(3) ✓.
- (I-NUP) `N*(L,L,δ) ≤ 15000 L(t+ln L)`: full-read-nstar-sharp as audited
  PASS (both bounds) ✓; used only for the ratio
  `N*(L,L,2^-(u+3)) ≤ 2·N*(L,L,2^-u)` scale comparison in Theorem C.
- (I-C3) `out_c3` Theorems 6.1–6.3 of repaired cand3rest, at repaired
  scope (`H_S`, `H_A` subsets of `C_506^AC`; `N_A(L,u) =
  ceil(2·10^5 L(u+ln_hi L))+1 ≤ 4·10^13 N*`; `C_0 = 4·10^13`; slice
  soundness; Lemmas 2.1–2.6, 3.1–3.3, 4.1–4.5, Corollary 4.6) ✓ — every
  use in the audited note is inside that scope, with two wording
  defects:
  - **R-1.** Lemma 2.2 ("mean bounds") is stated for "`S` an `A`-else
    three-`C` word" but its proof imports cand3rest Corollary 4.2
    (`P(g) ≤ 6`) and Lemma 4.3 (`N_3`), both of which need primitivity
    (`S ∈ C_506^AC`). Add that hypothesis to Lemma 2.2. Both
    applications satisfy it (completeness: `S ∈ R_collapse ⊂ C_506^AC`;
    soundness: `S ∈ C_506^AC` derived on `E_FE` before the lemmas are
    invoked), so this is a statement repair only. The same proof's
    soundness paragraph cites "imported Lemmas 2.3/4.3"; read
    "Corollary 4.2 and Lemma 4.3".
  - **R-2.** Theorem A's quantifier does not name the exponent at which
    `out_coll` is invoked. The proof's "front end at exponent `u+5`"
    matches invocation at exponent `u+3` (internal FE at `(u+3)+2`),
    which is also how §4 invokes it. State "run at exponent `u+3`" in
    Theorem A, or add the monotonicity remark for invocation at `u`.
    Numerically both readings close (verifier [A]).
- (I-FE), (I-VAR), (I-LAG): as imported in cand3rest §1 ✓ scopes match
  the uses (length-`L` truths; `|C_S| ≤ 3`; distinct offsets for `F`).
- `ln_hi ≤ ln L + 1` used only through the gate inequality ✓.

## 2. The collapse mode (Item 3: PASS)

- **Lemma 2.1 (split of `R`).** Re-derived and swept exhaustively in
  verifier [B] (`L ∈ {5001,6001,10000}`, all `x`, all middle `a`):
  `R1` members have `Pk = {x}`, `m = 2`; collapse members have
  `Pk = {x}`, `m = 1`; all-middle members have `Pk = ∅`, `m = 3`. The
  `m = 2` huge-gap exclusion is correct (two middle gaps sum to more
  than `2B0 = 4000 > B0 ≥ x`). Directed distances listed in the proof
  are complete and correct. Primitivity remark for `R_collapse`
  correct: a nontrivial `C`-set period would force equal gaps
  `x = L−2x`, i.e. `L = 3x ≤ 6000`, excluded by `L > 2x + 2000`.
- **Lemma 2.2 / threshold constants (Item 3).** Independently
  recomputed: `y0³ = 1/216000`; `9y0²d0 = 7/3000`;
  `6y0d0² = 98/1125`; `T(L) = μ0(L) + 3/10 = L/216000 + 701/1800`;
  integer form `216000·ΣF ≥ n(L + 84120)` exact
  (`216000·701/1800 = 84120`). Margins:
  `d0³ − 6y0d0² − 3/10 = 23/54 > 3/10` ✓ (verifier [A]). The
  `μ0` upper bound uses imported Corollary 4.2 (`P(g) ≤ 6`) — see R-1
  for the primitivity hypothesis that must be made explicit.
- **Lemma 2.3 (concentration).** Bernstein recomputed:
  exponent `(9/100)/(2(500+1/10)) = 9/100020 ≥ 1/44500` ✓;
  `|F − EF| ≤ L` valid. PASS.
- **Theorem A completeness.** Three events, each `≤ 2^{-(u+5)}` at
  `n ≥ N_A(L,u+3)`: FE (`2·10^5(u+3+lnL) ≥ 14000(u+5+lnL)`, difference
  `186000(u+lnL)+530000 > 0` ✓), peak union over `B0` lags
  (`(6/235)·2·10^5(u+3) ≥ (u+5)ln2 + ln4000`, value at `u=3` plus
  positive slope ✓ verifier [A]), `F`-test ✓. On them
  `E[F] − T(L) ≥ 23/54 > 3/10` forces acceptance. Total failure
  `≤ 3·2^{-(u+5)} ≤ 2^-u` ✓. PASS (subject to R-2 wording).
- **Theorem A soundness.** The `|C_S| = 3` case split is the imported
  repaired one (P2 of the cand3rest re-audit): off `E_FE` charged;
  `|C_S| ≠ 3` impossible on `E_FE` by the 9-mer identity
  `9|C_S| = 9|C_g| = 27`; support forcing (`D(g) = D(S)`, `g` `A`-else,
  `L > L1 ≥ 9`) gives `S` `A`-else; then `N_3 = 0` unless rotation and
  the `F`-deviation bound applies (R-1 hypothesis now met). The stated
  constant `10^27` dominates the operative `1.2·10^18` scale (the note
  itself flags this) ✓. PASS.
- **Work (Lemma 2.4) / `check_coll`.** `O(nL)`, deterministic,
  length-blind; caps (length, `A`-else three-`C`, collapse gaps,
  payload `≤ L`, `n=0` reject) before scans; exact integer test ✓.

## 3. Letter relabelling (Item 2: PASS)

- **Channel symmetry at exactly `1/20`.** In the merged model
  (composition3 §1.1), `K(a,a) = 19/20` and `K(a,b) = 1/60` for every
  `a ≠ b`: the substitution is uniform over the other three letters
  (each with probability `(1/20)/3 = 1/60`). Hence `K(πa,πb) = K(a,b)`
  for every letter permutation `π`, and Lemma 3.1's displayed
  computation `q_{πS}(πy) = q_S(y)` is exact. Independently verified
  exhaustively at `L=3` in integer numerators (all `S, y`, all 24
  permutations; verifier [R], 51-check run). PASS.
- **Membership (Lemma 3.2).** `π` bijects length-`|S|` words, rotation
  classes and own-length spectra; primitivity and singleton-fibre
  preserved ✓. PASS.
- **Classification (Lemma 3.3).** Permutable to `A`-else three-`C` iff
  present letters lie in a two-letter set containing `C`; proof correct
  and independently swept exhaustively at `L=5` (verifier [R]). For
  `S ∈ N` this is exactly `N_bin` ✓. `Pk` and `C`-gaps are
  `C`-position data, unchanged by `π_b` ✓.
- **Blindness and work.** `π_G, π_T` are fixed renamings needing
  neither `h` nor `B`; renaming is one `O(nL)` scan; the renamed run is
  `out_c3`/`out_coll` of §2/§4. The estimator remains ignorant of `h`
  and `B` ✓. PASS.
- **Theorem B transfer.** Standalone (single renamed run) the transfer
  is exact at the same scale `N_A(L,u+3) = N_ext(L,u)` ✓. In the
  combined branch an *earlier-variant interference* term is missing
  from the proof as written — repair R-3 in §4; the theorem statement
  survives. PASS with repair R-3.

## 4. The combined branch `out_c3ext` (Items 4, 5, 6)

- **Definition (§4).** Size gate `n ≥ N_ext(L,u) := N_A(L,u+3)`, then
  variants `ρ ∈ {id, π_G, π_T}` in fixed order, each `out_c3` at
  exponent `u+3` on `ρ`-renamed reads with the collapse sub-mode in
  the mode-`P` computed-`|Pk|=1` case; first verified output emitted
  with tag. Deterministic, length-blind, `O(nL)` (≤ 12× the imported
  constant set) ✓ (Lemma 4.1). Minor wording: "whenever mode `P`'s
  gate fires with computed `|Pk| = 1`" — the R2 gate *abstains* at
  `|Pk|=1`; read "whenever the mode-`P` peak computation returns
  `|Pk| = 1`". (R-4.)
- **Completeness — missing interference term (R-3, repair).** The
  proof shows the *designated* variant (id for `A`-else, `π_b` for
  letter `b`) succeeds with probability `≥ 1 − 2^{-(u+3)}`, and notes
  later variants cannot interfere. Earlier variants can emit first.
  Repair: an earlier variant `ρ'` emits only `check_c3`/`check_coll`
  -accepted outputs, which require `D(g) = Dhat` with `g` `A`-else.
  On its front-end event `E_FE(ρ')` (failure `≤ 2^{-(u+5)}` at
  `n ≥ N_ext`, since `2·10^5(u+3+lnL) ≥ 14000(u+5+lnL)`), `Dhat`
  equals the spectrum of the renamed truth `ρ'S`. For a designated
  `π_b` truth every earlier `ρ'` leaves the truth non-`A`-else
  (`id`, and `π_G` on a `{C,T}` word fixes both letters), so its
  spectrum contains a non-`{A,C}` 9-mer while every `A`-else `g` has
  `{A,C}`-supported spectrum — acceptance is impossible on `E_FE(ρ')`.
  Hence interference `≤ 2·2^{-(u+5)}`, total failure
  `≤ 2^{-(u+3)} + 2·2^{-(u+5)} = (6/32)2^-u ≤ 2^-u`. The theorem
  statement is unchanged; the proof gains this paragraph. (For
  `A`-else truths the designated variant is first, so no term arises.)
- **Scale `N_ext ≤ 8·10^13 N*` uniform in `B ≥ L` (Item 4).**
  `N_ext(L,u) = ceil(2·10^5 L(u+3+ln_hi L))+1 ≤ 2·10^5 L(u+4+lnL)+2
  ≤ 8·10^5 L(u+lnL) ≤ 8·10^13 N*(L,L,2^-u) ≤ 8·10^13 N*(B,L,2^-u)`,
  using `ln_hi ≤ lnL+1`, (I-X5) lower bound and monotonicity in `B`.
  The middle inequality needs `8·10^5L + 2 ≤ 6·10^5L(u+lnL)`; the note
  justifies it by "`u+lnL ≥ 3` … with room to spare", which alone
  leaves the `+2` unabsorbed at equality. With the imported
  `lnL ≥ ln2 > 0.69` it is strict: worst case
  `800001 ≤ 6·10^5·(369/100) = 2214000` (verifier [A]).
  **R-5:** replace the justification by this worst-case form.
  Uniformity in `B` itself is correct (only monotonicity of `N*` in
  `B` and the `B=L` lower bound are used). PASS with repair R-5.
- **Soundness: exactly what is and is not shown (Item 5).**
  *Shown:* slice soundness at `B = L` only — for `|S| = L`,
  `n ≥ C0_ext·N*(L,L,2^-u)` with `C0_ext = 1.2·10^26`, every variant's
  orig sub-mode is bounded by imported Theorem 6.3 at exponent `u+3`
  (scale check `4·10^13·30000·10^-8·1.2·10^26` recomputed in verifier
  [A]: `15000·2/10^-8 = 3·10^12`, `4·10^13·3·10^12 = 1.2·10^26` ✓);
  every collapse sub-mode by Theorem A's proof rerun at the
  `1.2·10^18` scale (FE/peak/F each `≤ 2^{-(u+5)}`; slope checks added
  in verifier [A] — the audited verifier [B] checked only the `u=3`
  values at the soundness scale, a benign omission given the margins);
  renaming soundness via Lemmas 3.1–3.2.
  *Not shown:* (P-sound) in the Definition P sense — soundness for
  truths with `|S| > L` (i.e. `B > L`, `h > L`) at any scale. In
  particular `out_c3ext` does **not** discharge composition3's X10'
  obligation, which needs (P-complete) on the full home class
  `H_10 = {|S| = L}` (here only the subclass `H_ext`) *and* (P-sound)
  for all `B ≥ L`, `|S| ≤ B`. The audited note states the slice
  restriction honestly ("slice (P-sound) at `B = L`", Corollary 6.1,
  ledger) and claims no composition into target `T`. **No repair
  needed to the statement**; integrators must not upgrade it.
- **Union budget (Item 6).** `3·2^{-(u+3)} + 3·3·2^{-(u+5)} =
  (3/8 + 9/32)2^-u = (21/32)2^-u ≤ 2^-u` ✓ recomputed exactly
  (verifier [A]). Overcounting the collapse sub-mode in mode `S`
  (where it never runs) is in the safe direction. PASS.

## 5. The remaining open set (Item 7: PASS)

Lemma 2.1 splits `R` into `R_collapse ⊎ R1 ⊎ R0` by middle-gap count
`m` (verifier [B] sweeps). Theorem 6.2's partition
`H_S, H_A, R_collapse, R_rem, N_bin^good, N_rem` was checked at the
predicate level over all `(letter content, L≤L1?, |Pk|≥2?, collapse?)`
cells (verifier [S]): exactly one class per cell, disjoint and
covering. `N_rem = (N \ N_bin) ∪ (N_bin with L>L1, |Pk|≤1,
non-collapse)` is exactly the complement of `N_bin^good` in `N`; the
collapse clause of `N_bin^good` at `L ≤ L1` lands in `H_S` after
renaming, consistently. One edge case the note leaves implicit:
the all-`C` word `CCC` at `L=3` lies in `{C,b}^L` for every `b` and in
`{A,C}^L`; it is non-primitive, hence outside `C_506`, so disjointness
inside `C_506` is unaffected (verifier [S]). Case update (i)–(iv)
verified: (i) closed, remainder empty; (ii) remainder
`R_ii = {S ∈ R_rem : some gap ≤ 8}` unchanged (collapse gaps all
`> 1000`, since `L−2x > 2000`); (iii) loses exactly `R_collapse`,
leaving `R_rem`; (iv) unchanged; in `N`, `N_bin^good` closed at every
`L`, `N_rem` open at every `L` including `L ≤ 5000`. No case is
silently dropped. Remark 6.3 (`R0` has no bounded anchor: an anchor
at `x0 ≤ B0` with `N_3 ≥ 1` would put `x0 ∈ Pk = ∅`) is correct.
PASS (optional one-line `CCC` remark).

## 6. Theorem D (Item 8a: PASS)

No permutation maps `S ∈ N \ N_bin` to an `A`-else word (Lemma 3.3;
such `S` uses ≥ 3 letter types). The many-to-one map `f` does not
intertwine the laws: `P(f(Y)=A | a≠C) = 59/60 ≠ 19/20` (verifier [R]),
while `C`-only statistics see the same law — correctly identified as
the exact obstruction. The equilateral `C`-set plus one `G` at
`L=6000` independently recomputed: primitive, `Pk = {2000}`,
`P(g) = 9 > 6`, `N_3(g) = 3` for a non-rotation `g`, and `D(S)`
contains a `G`-mer while `D(g)` is `{A,C}`-supported (verifier [R]).
The disclaimer ("obstructs the relabelling/`C`-indicator route only")
is present and accurate. PASS.

## 7. Theorem E: bounded-anchor voting (Item 8b: PASS with repairs)

The argument structure is sound and was re-derived line by line:
per-pair `ξ ∈ {−1,0,1}` with `P(ξ=±1|Y) = F/L²`; signal
`Δ ∈ [98/135, 3038/3375]` (imported Lemmas 4.1/4.3, Corollary 4.2;
`9,3000,c0` pairwise distinct so the mirror anchor has `N_3 = 0`);
good events `G1` (imported Lemma 4.4, failure `≤ 1/16` since
`C_s(3+lnL) ≥ 1769472000` and `1769472000/44500 > 4 > ln32`),
`G2a` (Chebyshev, verified threshold), `G2b` (Markov, `1/64`);
on `G1∩G2a∩G2b` (probability `≥ 13/16`),
`σ²(Y) ≥ n0K/(432000L)`, `σ(Y) ≥ 64`, `0 < μ(Y) ≤ (5/4)n0K/L²`
(positive on `G1` since `Δ − 3/10 = 115/270 > 0`); ratio
`μ/σ ≤ 823√(3C_s c1)/L^{1/4} ≤ 1/8` for
`L ≥ 4·10^16(C_s c1)²` (constants recomputed, verifier [V]).
The Berry–Esseen step is used correctly as a *lower* bound:
`P(D ≤ 0|Y) ≥ Φ(−μ/σ) − 2/σ ≥ Φ(−1/8) − 1/32 ≥ 7/16 − 1/32 = 13/32`,
where `Φ(−1/8) ≥ 7/16` uses density `≤ 1/√(2π) < 1/2`. Unconditioning
gives `169/512`, success `≤ 343/512 < 7/8` on each of `S, S'`. The
quantifier logic against (P-complete) at `u=3` is correct
(`N*(L,L,1/8) ≤ 15000L(3+lnL)`, so any fixed `c_q` is dominated by
some `C_s`, with `L0` allowed to depend on `(C_s,c1)`).
Repairs (minor):
- **R-6a.** §1 states Berry–Esseen for *iid* summands; §7.2 applies it
  to conditionally independent *non-identical* summands. Restate the
  standard theorem for independent centred summands
  (`≤ C·Σρ_i/σ³`, constant `1` a safe weakening) in §1. The bound
  `E|ξ−μ_r|³ ≤ 2Var(ξ)` (`|ξ−μ_r| ≤ 2` pointwise) and error `2/σ`
  are then correct as written.
- **R-6b.** Add `1 ≤ K` to class `V_x(K)` (the case `K=0` abstains
  always and errs with probability 1, so the theorem is unaffected).
- **R-6c.** `n0 = C_sL(3+lnL)` is real; read `n0 = ceil(·)`. The
  ceiling multiplies the ratio bound by at most `√(4/3)`, absorbed
  because `(6584²·4)² ≤ (2·10^8)²` (verifier [V]) — the third term of
  `L0_vote` already covers it. PASS with repairs R-6a–c.

## 8. Theorem F: two-block aggregation (Item 8c: FAIL as stated)

### 8.1 The degenerate lag

`BLOCK2` sums `F_a` over `J1 = {1..s}`, `J2 = {s+1..2s}` (`L=2s+1`)
with offsets `{0,9,9+a}`. For `a = L−9` (which lies in `J2` whenever
`s ≥ 9`) the offsets collide modulo `L`: `9+a ≡ 0`. Then
`F_{L−9}(y) = #{t : y_t = y_{t+9} = C} = P_9(y)`, a *pair* count with
mean `L y0² + 6y0d0 + d0²·N_pair(9)` (`N_pair(9)=1` for both mirror
truths), whereas the proof's "imported Lemma 4.1 summed over a block"
charges the distinct-offset formula value
`Ly0³ + 9y0²d0 + y0d0²·5`. The exact difference (verifier [D]) is

`D_a = 59L/216000 + 24017/27000`,

of order `L`, with the same sign under both truths. Consequences:

1. The block-mean interval `Δ1 ∈ [2156/3375, 3332/3375]` is wrong for
   the class as literally defined (prefix-sum computation, §7.3):
   the literal mean is `Δ1^lit = Δ1^formula − D_a ≈ −59L/216000`
   under *both* truths, so `Dbar < 0` with high probability under
   both, the output is always `J2`, error on `S` tends to `1` and
   error on `S'` tends to `0`. The claimed "`error ≥ 13/32` on each
   member" is therefore **false as stated** (subject to the variance
   lemma in §8.4, whose proof is elementary; the sign computation
   itself is exact and unconditional).
2. Even in formula-world, the pair-sum bound is off: the proof uses
   `Σ_{a∈J} N_pair(9+a) ≤ 6` "similarly shifted", but `J2` contains
   `a = L−9` with `9+a ≡ 0` and `N_pair(0) = 3`, giving `≤ 9`. The
   signal interval becomes `d0³ ± 15y0d0²`, i.e.
   `Δ1 ∈ [2009/3375, 3332/3375]` under `S` (verifier [D]).

### 8.2 The fourth-moment step

The expansion of `E[(D_r−Δ1)⁴]` over centred terms has two defects:

- The shift `E[D_r|r] − Δ1` is dropped: the centred terms are centred
  *given `r`*, and `D_r − Δ1 = ΣZ_i + (E[D_r|r] − Δ1)`. Repair via
  Minkowski (constants in §8.4).
- The two-disjoint-pairs bound "`≤ (ΣE Z_i²)²`" is unjustified as
  written: ordered two-pair tuples contribute
  `Σ_{(i,j),(k,l)} Cov_{ij}Cov_{kl}`, and bounding this by
  `(Σ_i Var_i)²` fails already for iid summands (factor 3 from the
  three pairings) and in general requires control of
  `Σ_{i<j} Cov_{ij} = (Var(ΣZ) − ΣVar_i)/2`, i.e. an *upper* variance
  bound of order `Ls`. The note's `Var(D_r) ≤ 40Ls²` is too weak by a
  factor `s` for this step (it would give `L²s⁴`, not `Ls⁴`).
  The connected-tuple count `69984Ls⁴` itself is correct.

### 8.3 What survives

The ANOVA variance *lower* bound `Var(D_r|r) ≥ Ls/262144` is correct
(orthogonality; degree-≥2 kept triples `≥ 2Ls − 3L ≥ Ls` after
excluding the `L` degenerate terms and the `2L` arithmetic-progression
representations; `min p(1−p) = 59/3600 ≥ 1/64`; degenerate monomials
are distinct degree-2 monomials and only add nonnegative variance).
The variance upper bound `EVar ≤ 38Ls²`, `Var ≤ 40Ls²` is also
correct as an upper bound (dependency degree `≤18s` per term) but is
insufficient for the literal repair; a sharper `O(Ls)` bound is
needed and available (§8.4).

### 8.4 Exact repair R-F (restated Theorem F)

**Lemma F1 (new; proved here in sketch, constants in verifier [D]).**
`Var(D_r|r) ≤ 9Ls`, hence `Var(D_r) ≤ 10Ls`.
*Sketch.* ANOVA given `r` (`p_i ∈ {1/60,19/20}`, `v_i ≤ 19/400`).
Degree 1: `|c_i| ≤ 13` — each of the three roles contributes an
interval-sum difference `|Σ_{J1}p − Σ_{J2}p| ≤ (14/15)·3 = 14/5`
(edge effects where the window hits one of the three `C`-positions
bounded crudely by `6·(19/20)²`), plus `≤ 2·(19/20)` from degenerate
monomials; contribution `≤ 169L·(19/400)`.
Degree 2: pairs at forward distance `9` have `|c_S| ≤ 14/5 + 1 + 1 ≤ 6`
(interval cancellation, the two AP representations cancel, plus the
degenerate monomial); all other appearing pairs lie in `≤ 2` triples,
`|c_S| ≤ 6`; at most `6Ls` pairs; contribution
`≤ 216Ls·(19/400)²`. Degree 3: `|c_S| ≤ 2`, at most `2Ls` triples;
contribution `≤ 8Ls·(19/400)³`. Sum `≤ 9Ls` (verifier [D]);
`Var(D_r) ≤ 9Ls + Var(E[D_r|r]) ≤ 9Ls + s² ≤ 10Ls` using the note's
`|E[D_r|r]| ≤ s` (which survives literally: the empty-term defect is
`59L/216000 ≤ s`, other terms unchanged).

**Theorem F (repaired statement).** For `BLOCK2` as literally defined
(prefix sums, degenerate lag included), anchor `x=9` gratis,
`n = n0 = C_sL(3+lnL)`, `L ≥ L0_block(C_s) := max{10^26, 3·10^16C_s²}`
(odd), the truth `S = (9,3000,L−3009)` satisfies
`Pr_S[error] ≥ 31/32 > 13/32` for all large `L`; hence `BLOCK2` is
not `(P-complete)` on `R1` at the `N*` scale. Under the mirror `S'`
the literal error is at most `1/32` — the symmetric claim is
withdrawn.

*Proof.* Literal mean under `S`:
`Δ1^lit ≤ 3332/3375 − 59L/216000 − 24017/27000 ≤ −57L/216000` for
`L ≥ 202692` (§8.1, verifier [D]). Chebyshev with Lemma F1:
`Pr_S[Dbar > 0] ≤ Var(Dbar)/(Δ1^lit)² ≤ (10Ls/(3L))/(57L/216000)²
≤ (5/3)(216000/57)²/L ≤ 1/32` for `L ≥ 10^26` (verifier [D]).
Output `J1` requires `Dbar > 0`; ties abstain. ∎
(Under `S'`, `Δ1^lit ≤ −2009/3375 − D_a < 0` by the same margin, so
`Pr_{S'}[Dbar ≥ 0] ≤ 1/32`: the literal class is one-sided.)
Remark: a symmetric BE version can be recovered only after
*redefining* the class to exclude `a = L−9` and normalize block sums
(§0.2's "larger-normalised block" vs §7.3's "larger mean" must be
made consistent); with Lemma F1 and the Minkowski repair
(`E[(D−Δ1)⁴] ≤ 234256Ls⁴`, `ρ ≤ 1531Ls³`, BE error `≤1/32` at
`L ≥ 10^26`, verifier [D]) the constants close, but this audit does
not recommend that route over the literal restatement above.

## 9. Corollary G, honesty, and consolidated repairs (Item 9)

Corollary G correctly uses the audited (I-NUP) upper bound: no
information-theoretic pair obstruction at `B=L`; Theorems D–F are
method-class obstructions only. The FFT remark (`O(nL log L)`,
context) and §8 disclaimers are honest; no general `O(nL)` lower
bound is claimed anywhere. The one honesty defect is Theorem F's
symmetric form (§8) and its propagation to §0.2 and the ledger
("error ≥ 13/32 on each member"). With R-F applied, honesty is
restored.

Consolidated repair list for the integrator (separate signed commits
on the audited branch, or applied at merge):
- **R-1** Lemma 2.2: add `S ∈ C_506^AC` (primitivity) hypothesis;
  fix "Lemmas 2.3/4.3" → "Corollary 4.2 and Lemma 4.3" in Theorem A's
  soundness paragraph.
- **R-2** Theorem A: name the invocation exponent `u+3` for
  `out_coll`.
- **R-3** Theorems B/C completeness: add the earlier-variant
  interference paragraph of §4 (front-end support argument,
  `≤ 2·2^{-(u+5)}`).
- **R-4** §4 wording: "mode-`P` peak computation returns `|Pk|=1`".
- **R-5** Theorem C scale: replace "`u+lnL ≥ 3` gives …" by the
  worst-case inequality `800001 ≤ 6·10^5(3+\ln2)` form.
- **R-6** §7: non-iid Berry–Esseen statement (§1), `1 ≤ K` in
  `V_x(K)`, `n0 = ceil(C_sL(3+lnL))` with the `√(4/3)` absorption.
- **R-F** Theorem F: restate per §8.4 (literal one-sided form with
  Lemma F1 + Chebyshev), correct the pair-sum constant `12 → 15`
  wherever the formula-world interval is quoted, delete or repair
  the two-disjoint-pairs fourth-moment sentence (Minkowski +
  Lemma F1 route if the BE form is retained under a redefined
  class), and fix §0.2/§7.3/ledger propagation. Also unify
  "larger-normalised" (§0.2) vs "larger mean" (§7.3).

The audited note's remaining content — collapse mode, relabelling,
combined branch completeness on `H_ext`, slice soundness, union
budget `21/32`, exact open set `R_rem ∪ N_rem`, Theorem D,
Theorem E, Corollary G — is **verified** subject to R-1–R-6.

## 10. Finite verifier

`python3 docs/research/verify_506_x10_cand3_remainder_audit.py`
(51 exact checks; integers/Fraction only). Blocks [A] threshold,
budget, scale and slope arithmetic; [B] Lemma 2.1 sweeps; [R]
equivariance/classification/f-channel/equilateral; [D] degenerate-lag
correction and repair constants; [V] Theorem E thresholds; [S]
partition predicates. The audited note's own verifier was also run
(69 checks, all passing) and `scripts/check-research-docs.py` passes;
see the audit branch commits for the recorded output. Full output of
this verifier is reproduced by running it.

## 11. Ledger (audit packet)

- **Question.** Careful independent audit, before merge into
  `optimal-noisy`, of the three-`C` remainder note
  (`x10-cand3-remainder-506.md` at `9631c14a`): check each theorem
  against merged audited cand3rest/composition3, the `1/20`
  permutation symmetry and blindness/work, threshold constants and
  `N_A(L,u+3)` scale, `N_ext` uniformity in `B≥L`, slice-only
  soundness scope, union budget `21/32`, exactness of the remaining
  open set, Section 7 Berry–Esseen/ANOVA derivations and the
  Theorem C ratio, and status honesty. PASS / PASS with repair /
  FAIL per item, exact repairs, own exact verifier.
- **Result.** Theorems A–D PASS (A,B with minor repairs R-1–R-4);
  Theorem C PASS with repair R-5 + interference repair R-3;
  Theorem E PASS with repairs R-6; **Theorem F FAIL as stated**
  (degenerate lag `a=L−9` mean defect `59L/216000+24017/27000`;
  pair-sum `12→15`; fourth-moment shift and two-pair steps
  unjustified; symmetric `13/32` false literally) with exact literal
  repair R-F (one-sided error `≥31/32` via new Lemma F1 +
  Chebyshev). Open set `R_rem ∪ N_rem` exact. Soundness shown only
  at `B=L`; Definition-P `(P-sound)` for `B>L` and X10' discharge
  explicitly not shown. Merge recommended after R-F restatement.
- **Epistemic class.** Independent audit of a research note;
  proofs re-derived here or in the named audited imports at their
  audited scopes; finite verifier evidence for listed instances
  only; Lemma F1 is proved in sketch here (constants verifier-checked)
  and must be written in full by the repair commit; no kernel check;
  no milestone completion; no general lower bound claimed.
- **Assumptions.** #506 scope lock (exactly `eps=1/20`, primitive
  singleton-fibre truths, unknown `h≥L≥2`, branching, oriented
  uniform-start reads, neither `h` nor `B` given, `N_A ≤ CN*`
  uniform in `B≥L`, `0<δ≤1/8`, worst-case `O(nL)`); audited imports
  at audited scopes; Berry–Esseen constant `≤1` (standard).
- **Evidence.** This note §§1–9; verifier
  `verify_506_x10_cand3_remainder_audit.py` (51 exact checks);
  audited verifier rerun (69 checks pass);
  `scripts/check-research-docs.py` passes; `git merge-tree` of this
  branch into `origin/optimal-noisy` clean (see commits).
- **Failed approaches (in the audited note, confirmed).** Letter
  relabelling beyond `N_bin`; many-to-one `f` (channel `59/60`);
  bounded-anchor voting at `u=3`; two-block aggregation as literally
  defined (degenerate lag dominates the mean — the class fails on
  `S` with error `→1`, which is the obstruction, but not symmetrically);
  peak-only generation on `R1`; bounded anchor on `R0`.
- **Recommended next packet.** Integrator applies R-1–R-6 and R-F as
  separate signed commits on `research/506-s50-r3c-20261213` (or at
  merge), then merges into `optimal-noisy`. Scientifically: an
  `O(nL)` word-RAM procedure computing enough of the all-lag anchored
  profile for `R1` (FFT is `O(nL log L)`), or a word-RAM convolution
  lower bound separating the two; filler reconstruction for `N_rem`.
- **Branch and commit.** `research/506-s50-r3caudit-20261213`, based
  on `origin/research/506-s50-r3c-20261213` at `9631c14a`; commits
  signed (Otto Jung, GPG `-S`, co-authored-by the managed agent
  identity); pushed to origin; no merge into `main`; no GitHub post.
