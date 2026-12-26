# BAL pair meter: a contiguous-pair length meter and its obstruction (#506, exactly `epsilon = 1/20`)

Status: research note; not audited; not Lean-checked. 2026-12-25, written against `origin/optimal-noisy` at `70d9a1f94`. It uses [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (Lemma LM, Theorem RM, the `BAL` obstruction, Lemma S, R-MD audit PASS with repairs R-MD-1..R-MD-5), [periodic-run-counts-506.md](periodic-run-counts-506.md) (Lemma FL, Lemma GI′, R-PR audit PASS), and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited, and milestone 2 is not claimed. Scope lock: exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, the estimator gets neither `h` nor `B`, target `N_A <= C N*(B, L, delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Every claim carries one of the labels [proved], [numerical] or [judgement]. [proved] means proved here, or composed here from cited results at their stated scope. Links are relative to `docs/research/`.

## Plain-words summary

`XREP-RM`'s branch `m` reads the unknown genome length from a single letter: average the inverse-channel indicator of a letter over all reads. This fails for `BAL` (a dominant `AC` run plus 50 balanced shuffled `A/C` letters, `h = 5000`, `L = 1000`) because every letter appears in the genome as often as the run word predicts (`delta_A = delta_C = 0`). The natural repair is to count contiguous **pairs** instead of letters. The pair `AA` never occurs in the periodic word `ACAC...` but occurs 13 times in `BAL`, so the pair meter sees it. This note states the contiguous-pair meter as an exact extension of Lemma LM, proves its mean/variance/margin, shows that it certifies `BAL`, and records the obstruction: a pair meter fails when every pair's composition is balanced with the run word (`delta_q = 0` for every pair `q`). No closure claim: this does not repair `TWO`, `SHADOW`, `SAMECTX`, or a balanced-pair dominant-run genome.

## 0. Conventions

As in [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §0 and [periodic-run-counts-506.md](periodic-run-counts-506.md) §0 [imported, audited]. `S` is a primitive circular word of length `h > L >= 2` over `{A,C,G,T}`. The channel is `K(a|a) = 19/20`, `K(b|a) = 1/60` for `b != a`; the inverse channel is `M(w,y)` (`59/56` on a match, `-1/56` otherwise), with `rho = 3307/3136` and `R = 59/56`. `G_S` is the order-`lambda` de Bruijn multigraph of `S` (`lambda = L - 1`). A contiguous pattern is a string `q = q[0]...q[r-1]`, `r >= 1`. `c(q)` is its cyclic count in `S` and `f_q := c(q)`. For a run class `P_j` of length `p_j`, `n_{j,q} := #{phi in Z_{p_j} : P_j^inf[phi, phi+r) = q}` is the number of phase occurrences of `q` per period.

## 1. The contiguous-pair meter

Fix `r = 2` and a contiguous pair `q = q1 q2` over the alphabet. Let `m := p * floor((L - 1)/p)` for a chosen period `p >= 1` (so `m` is the largest multiple of `p` not exceeding `L - 1`, and `m >= 2` when `L - 1 >= p`). For a read `Y` of length `L` with uniform start `s` (indices mod `h`), define the pair indicator and meter

`G_q(Y,c) := M(q1, Y[c]) * M(q2, Y[c+1])`, `c = 0, ..., m-1`,

`Z_q(Y) := (1/m) * sum_{c=0}^{m-1} G_q(Y,c)`.

For `r = 1` this is Lemma LM's `Z_b`. The packet uses `r = 2`.

**Lemma PM (pair meter).** [proved; verifier [A], [B], [C]] Let `S` have run classes `P_1, ..., P_J` at threshold `tau` as in [periodic-run-counts-506.md](periodic-run-counts-506.md) §0, and fix a pair `q`.

1. *(Mean.)* `E Z_q = f_q/h` for a uniformly placed noisy read.
2. *(Second moment and variance.)* `E[G_q(Y,c)^2 | S, s] <= rho^2` for every `c`, and `Cov(G_q(Y,c), G_q(Y,d) | S, s) = 0` whenever `|c-d| >= 2`. Consequently

   `Var(Z_q | S) <= 3 rho^2 / m + V_q`, where `V_q := (1/h) * sum_{s=0}^{h-1} (cnt_q(s,m)/m - f_q/h)^2`,

   and `cnt_q(s,m) := sum_{c=0}^{m-1} 1[S[s+c,s+c+2) = q]` is the number of `q`-occurrences in the read window's first `m` pair positions.
3. *(Graph identity.)* `f_q = F_q + sum_{j=1}^{J} n_{j,q} w_j`, where

   `F_q := sum_{non-cycle arrows e} c(e) * [e[0:2] = q] + sum_{j=1}^{J} sum_{phi : P_j^inf[phi,phi+2)=q} Delta_{j,phi}`

   is an integer determined by `G_S` without the windings `w_j` (it uses the non-cycle arrow counts and the flow deficits `Delta_{j,phi}` of Lemma FL [imported, audited]). In particular, for `J = 1` (`p = p_1`, `n_q = n_{1,q}`, `w = w_1`, `C = H_nc + sum_phi Delta_phi` as in Lemma GI′),

   `delta_q := p f_q - n_q h = p F_q - n_q C`,

   which is independent of `w`.
4. *(Spatial identity, J = 1.)* Let `d_{q,s} := cnt_q(s,m)/m - n_q/p`. Then `delta_q = p * sum_{s=0}^{h-1} d_{q,s}`. If the window `S[s, s + m + 1)` lies inside a maximal `P`-match (a run window in the sense that every pair position in it is `P`-periodic), then `d_{q,s} = 0`.
5. *(Route A for pairs: absent from every run word.)* If `n_{j,q} = 0` for every run class `j` but `f_q >= 1`, then `f_q = sum_{non-cycle arrows e} c(e) * [e[0:2] = q]` is a positive integer determined by the non-cycle arrows alone, `cnt_q(s,m) <= f_q`, and hence `V_q <= f_q^2/(h m)`. If, in addition, `|z^ - f_q/h| <= f_q/(3h^2)` and `h >= 2`, then `h^ := f_q / z^` satisfies `|h^ - h| < 1/2`.
6. *(Route D for pairs, J = 1.)* Assume `J = 1`, `delta_q != 0`, `p <= h/4`, and `m V_q <= delta_q^2`. If `|z^ - f_q/h| <= |delta_q|/(3h^2)`, then `h^ := delta_q / (p z^ - n_q)` satisfies `|h^ - h| <= 4p/11 < p/2`, and `w = round((h^ - C)/p)`. If only `p < h/2`, the same computation gives `|h^ - h| <= 2p/5 < p/2`.

*Proof.* (1) Condition on the start `s`. By independence of noise across read columns and Lemma S(a) [imported, audited: medium-and-dominant-runs-506.md §0 / Lemma S], `E[M(qi, Y[c+i]) | S, s] = 1[S[s+c+i] = qi]`, and the two columns are independent given `S,s`, so `E[G_q(Y,c) | S,s] = 1[S[s+c,s+c+2)=q]$. Averaging over `c` and then over uniform `s` gives `f_q/h`.

(2) For every letter `x`, `E[M(b,Y)^2 | X=x] = rho = 3307/3136` if `x=b` and `59/3136` if `x!=b` (Lemma S(b) [imported, audited]); in either case `E[M(b,Y)^2 | X=x] <= rho`. Therefore `E[G_q(Y,c)^2 | S,s] = E[M(q1,Y[c])^2 | S[s+c]] * E[M(q2,Y[c+1])^2 | S[s+c+1]] <= rho^2`. For `|c-d| >= 2`, the pair positions use disjoint read columns, hence are independent given `S,s`; for `|c-d| == 1` they share one column and in general are not independent. Thus

`Var(sum_{c=0}^{m-1} G_q(Y,c) | S,s) = sum_c Var(G_q(Y,c)|S,s) + 2 * sum_{c=0}^{m-2} Cov(G_q(Y,c), G_q(Y,c+1) | S,s) <= m rho^2 + 2(m-1) rho^2 = (3m-2) rho^2 <= 3m rho^2`.

Dividing by `m^2` gives `Var(Z_q | S,s) <= 3 rho^2/m`. Since `Var(Z_q | S) = E_s[Var(Z_q | S,s)] + Var_s(E[Z_q | S,s])` and `E[Z_q | S,s] = cnt_q(s,m)/m`, this is `<= 3 rho^2/m + V_q`.

(3) Every cyclic occurrence of `q` starts at some position `x` and lies in the arrow `W_x = S[x,x+L)`, whose first two letters are `S[x]S[x+1]`; conversely every arrow contributes its first-pair indicator once. A cycle arrow of class `j` at phase `phi` is `P_j^inf[phi, phi+L)` and contributes `1` exactly when `P_j^inf[phi,phi+2)=q`; by Lemma FL [imported, audited] its multiplicity is `alpha_{j,phi} = w_j + Delta_{j,phi}`. Summing over all arrows gives the formula. The displayed `F_q` uses only non-cycle counts and `Delta`'s. For `J=1`, Lemma GI′ [imported, audited] gives `h = C + p w`, hence `p f_q - n_q h = p(F_q + n_q w) - n_q(C + p w) = p F_q - n_q C`.

(4) Write `d_{q,s} = cnt_q(s,m)/m - n_q/p`. Since every pair position belongs to `m` windows and there are `f_q` `q`-occurrences total, `\sum_{s=0}^{h-1} cnt_q(s,m) = m f_q`, so `\sum_s d_{q,s} = f_q - h n_q/p = delta_q/p`. A window contained in a `P`-periodic long match has `S[s+c,s+c+2) = P^inf[phi+c, phi+c+2)` for `m` consecutive positions; because `p | m`, every phase pair appears exactly `m/p * n_q` times, so `cnt_q(s,m)=m n_q/p` and `d_{q,s}=0`.

(5) No cycle arrow contains `q` at its first pair, so the cycle contribution in (3) is zero and `f_q` is the non-cycle sum. Also `cnt_q(s,m) <= f_q` and `\sum_s cnt_q(s,m)=m f_q`, hence `\sum_s (cnt_q(s,m)/m)^2 <= (f_q/m) \sum_s cnt_q(s,m)/m = f_q^2/m`. The rounding margin is exactly Lemma LM(3) [imported, audited: medium-and-dominant-runs-506.md, Lemma LM]: `h^ = h/(1+u)`, `|u| <= 1/(3h)`, so `|h^-h| <= (1/3)/(1-1/(3h)) < 1/2` for `h>=2`.

(6) Exactly Lemma LM(4) [imported, audited] with `f_q, n_q, delta_q, d_{q,s}` in place of `f_b, n_b, delta_b, d_s`: `p z - n_q = delta_q/h` where `z=f_q/h`, and `|u| = p h |z^-z|/|delta_q| <= p/(3h)`, which is `<=1/12` when `p<=h/4` and `<1/6` when `p<h/2`. Therefore `|h^-h| <= (p/3)/(1-p/(3h)) <= 4p/11` or `<=2p/5` respectively. ∎

**Remark (general `r`).** [proved by the same argument; not used here] For a contiguous `r`-mer, `m := p*floor((L-r+1)/p)`, `G_q(Y,c)=\prod_{i=0}^{r-1} M(q[i],Y[c+i])`, the same proof gives `E Z_q=f_q/h` and `Var(Z_q|S) <= (2r-1) rho^r / m + V_q` (independence fails only within distance `r-1`). This is the bound stated informally in [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §7; the `r=2` case is enough for `BAL`.

## 2. BAL is certified by a pair meter

**Proposition BAL-PM.** [proved from Lemma PM; numerical for the witness data] Let `L=1000`, `P=AC` (`p=2`), and let `BAL` be `(AC)^{2475}` concatenated with `25` letters `A` and `25` letters `C` shuffled by `random.Random(50656)` (the BAL witness of [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §7 / [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3.4), `h=5000`. Then:

1. *(Single-letter meters fail.)* `f_A=f_C=2500` and `\delta_A=\delta_C=0`; there is no absent letter. [numerical]
2. *(A pair meter is available.)* The cyclic pair counts are `f_{AA}=13`, `f_{CC}=13`, `f_{AC}=2487`, `f_{CA}=2487`; `n_{AA}=n_{CC}=0`, `n_{AC}=n_{CA}=1`. Thus `\delta_{AA}=\delta_{CC}=26 != 0` and, since `AA` and `CC` are absent from the run word `AC`, route A for pairs applies to `q=AA` (and to `q=CC`): `f_{AA}=13` is a positive integer determined by the non-cycle arrows alone. [numerical for the counts; proved for the route]
3. *(Margin.)* For `L=1000`, `p=2`, `m=998`, `f_{AA}=13`, the read-count condition of Lemma PM(5) is `|z^ - f_{AA}/h| <= f_{AA}/(3h^2) = 13/(75,000,000)`. Since `V_{AA} <= f_{AA}^2/(h m)`, Bernstein's inequality for the centered average (range bound `|G_q - E[G_q]| <= R^2 + 1`, variance bound `3 rho^2/m + f_{AA}^2/(h m)`) gives this with failure probability at most `2^{-12}` using at most `Bpair(AA) := ceil((54 rho^2 h^4/(m f_{AA}^2) + 18 h^3/m + 2(R^2+1) h^2/f_{AA}) * ln(8192))` reads; numerically `Bpair(AA) = 2,025,514,118,961` (about `2.03 x 10^{12}`), which is far above the actual sample budget but finite and explicit. [numerical arithmetic; proved reduction to Lemma PM(5)]
4. *(No closure.)* This calculation does not by itself produce an `XREP-RM` branch, does not prove `BAL` is listed by the current family, and does not change the status of `BAL` in [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3.4 (it remains open in `F_{min}`). [judgement]

*Proof of (2), given the counts.* `P=AC` has period `2` and cyclic pair sequence `AC,CA,AC,CA,...`, so `n_{AA}=n_{CC}=0`, `n_{AC}=n_{CA}=1`. The cyclic count `f_{AA}=13>0` while `n_{AA}=0`, so Lemma PM(5) applies. The count `f_{AA}` is determined by non-cycle arrows by Lemma PM(3),(5). The explicit `BAL` string is the concatenation in the verifier [A] and has the stated pair counts. ∎

*Why the read count is large.* [judgement] The target precision is `f_{AA}/(3h^2)` in a frequency whose per-read standard deviation is about `sqrt(3)*rho/sqrt(m) ~ 0.058`. For a rare pair (`f_{AA}=13` out of `5000`) this is a relative precision problem: the Bernstein leading term is `54 rho^2 h^4/(m f_{AA}^2) * ln(8192)`, about `2.01 x 10^{12}` here, and the full bound is `2.03 x 10^{12}`. A common pair (`delta_{AC}=-26`, route D) gives the same order because the precision is `|delta_q|/(3h^2)` and the natural scale `|delta_q|` is comparable to `f_{AA}` in this example. Thus the pair meter certifies `BAL` in principle but not at the current `c_B h^4/L` budget unless a sharper pair statistic or a different parameterization is found.

## 3. Obstruction: balanced pair composition

**Proposition BAL-OB (pair-balance obstruction).** [proved] Let `J=1`, `P` primitive of length `p`, and suppose `S` is a non-pure genome over the same alphabet as `P` (every letter of `S` occurs in `P`) with `delta_q = 0` for every contiguous pair `q` over that alphabet.

1. Then `f_q = h n_q / p` for every pair `q`; in particular `f_q=0` for every pair absent from `P^inf`.
2. If, moreover, `p=2` and `P` is a two-letter alternation `ab` (`a!=b`) and `S` uses only `\{a,b\}`, then `S` is purely `P`-periodic: `S = (ab)^{h/2}` (and `h` is even). Consequently there is no non-pure `J=1` dominant-run genome over `\{a,b\}` whose pair composition is `ab`-balanced.
3. The obstruction does **not** apply to `BAL`: `BAL` uses only `\{A,C\}` but is not pair-balanced (`f_{AA}=13!=0`).

*Proof.* (1) is the definition `delta_q = p f_q - n_q h = 0`. (2) Over `\{a,b\}` the absent pairs from `(ab)^inf` are `aa` and `bb`. From (1), `f_{aa}=f_{bb}=0`. In a circular word over `\{a,b\}`, `f_{aa}=0` and `f_{bb}=0` force every `a` to be followed by `b` and every `b` by `a`, so the word is an alternation; primitivity/period `p=2` gives `S=(ab)^{h/2}`. (3) is Proposition BAL-PM(2). ∎

**What this does not cover.** [judgement]

* A genome over a larger alphabet than `P` may have `\delta_q!=0` for a pair `q` that uses a letter outside `P`; in that case route A for pairs already applies (and route A for single letters may also apply). `BAL` is the harder case because its tail uses only the run letters.
* Balanced pair composition over an alphabet larger than two letters, or with `p>2`, can occur without forcing `S` to be purely periodic; the pair meter is then obstructed and a longer contiguous `r`-mer meter (Remark above) would be needed. No example is constructed here.
* This note does not address `TWO` (`J>=2`, every letter used by some run word; a weighted multi-run meter is needed), `SHADOW` (ISO failure), `SAMECTX` ((R1) failure at long-run exits), or `HIGH-P`.
* The read count in Proposition BAL-PM(3) is not within the current `c_B h^4/L` budget; closing `BAL` inside the milestone-2 theorem would require a sharper argument or a different statistic.

## 4. Verifier

[verify_506_bal_meter.py](verify_506_bal_meter.py) (standard library, `python3 -I`, runs from `docs/research/` with no side folders) checks the finite/arithmetic claims in blocks [A]–[E], prints `OK: ... checks passed (5 blocks: A B C D E)` and exits 0 on success; exits 1 on failure. `--mutate` replaces one claim in every block by a false variant, prints `MUTATION: 5/5 blocks caught` and exits 1 (exit 2 if a block misses its mutation).

* **[A]** `BAL` witness: construction, `h`, letter counts, `\delta_A=\delta_C=0`, cyclic pair counts, `\delta_q` values, route-A applicability for `AA/CC`.
* **[B]** Lemma PM(1)-(2),(4) finite identities on random small genomes and on `BAL`: mean by exact enumeration of starts, the `3\rho^2/m + V_q` variance bound (using exact conditional variance under `K,M`), `delta_q = p \sum_s d_{q,s}`, and `d_{q,s}=0` inside a periodic window.
* **[C]** Lemma PM(3),(5),(6): graph identity `f_q = F_q + n_q w` / `delta_q = pF_q-n_qC` on small one-class genomes (including `BAL`-shaped), and the rounding margins for routes A and D.
* **[D]** Proposition BAL-OB(2): over `\{a,b\}`, `f_{aa}=f_{bb}=0` implies alternation (exhaustive small check) and the `BAL` non-obstruction.
* **[E]** Relative links of this note resolve in `docs/research/`.

Not checked: imported Lemmas S, FL, GI′, LM and Theorem RM; a full `XREP-RM` integration; any claim that a pair meter closes `BAL` at the `c_B h^4/L` budget.

## Ledger

**Question.** HANDOVER priority 4 (small exact note for #506 M2): give one precisely stated pair-meter lemma or obstruction for `BAL` in `XREP-RM` (what a pair meter can/cannot certify, explicit). No closure claim.

**Result.** Lemma PM states the contiguous-pair meter `Z_q` (mean `f_q/h`, variance `<=3\rho^2/m + V_q`, graph identity `f_q = F_q + \sum_j n_{j,q}w_j`, `J=1` spatial/delta identity, route-A and route-D rounding margins). Proposition BAL-PM applies it to `BAL`: single-letter meters fail (`\delta_A=\delta_C=0`), but `AA` is absent from the run word and present in `BAL` (`f_{AA}=13`, `\delta_{AA}=26`), so route A for pairs certifies `h` in principle; the explicit Bernstein read count at the stated precision is `2,025,514,118,961` (about `2.03 x 10^{12}`), far above the current budget. Proposition BAL-OB gives the obstruction: pair-balance `\delta_q=0` for all pairs blocks the meter; for `J=1`, `p=2`, alphabet `\{a,b\}` it forces a pure alternation, but `BAL` is not pair-balanced.

**Epistemic class.** [proved]: Lemma PM and Proposition BAL-OB. [numerical]: `BAL` counts, the Bernstein read-count arithmetic, and finite exhaustive/random checks in the verifier. [judgement]: the budget interpretation and the non-coverage remarks. No closure claim.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited results of [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) and [periodic-run-counts-506.md](periodic-run-counts-506.md); `L>=2`, `h>L` for the `BAL`-style application.

**Evidence.** [verify_506_bal_meter.py](verify_506_bal_meter.py) (`OK`, `--mutate` fails every block); the note's internal calculations.

**Failed approaches.** No new construction was attempted; the note records the budget obstruction (a rare-pair meter needs `\sim 3\rho^2 h^4/(m f_q^2)` reads, not `O(h^4/L)` in the rare-`f_q` regime) rather than claiming closure.

**Recommended next packet.** Either (a) a sharper pair-meter parameterization for `BAL` (use a common pair with route D and a different precision target, or combine several absent pairs to raise the signal), with an explicit budget comparison to `c_B h^4/L`; or (b) the `J>=2` weighted multi-run meter for `TWO` (HANDOVER priority 4, second half), stated as a lemma/obstruction with the same discipline.

**Branch and commit.** `research/506-s51-balmeter-20261225`, based on `origin/optimal-noisy` at `70d9a1f94`.
