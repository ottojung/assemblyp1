# Independent audit of the R2 low-distance next note (`r2-low-distance-next-506.md`) (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-r2naudit-20261211`, based on `origin/optimal-noisy` at
`13c51f1`. The auditor wrote neither the audited note nor its verifier.
The audited objects are `docs/research/r2-low-distance-next-506.md` and
`docs/research/verify_506_r2_low_distance_next.py`, fetched from
`origin/research/506-s49-r2next-20261211` at `462047f` (verifier at
`c355e30`); the branch was not edited. No Lean, no manuscript change, no
milestone completion. Exactly `epsilon = 1/20` throughout.

Context read on `origin/optimal-noisy`: [r2-low-distance-506.md](r2-low-distance-506.md)
with [r2-low-distance-audit-506.md](r2-low-distance-audit-506.md);
[r2-gamma-band-506.md](r2-gamma-band-506.md) with
[r2-gamma-band-audit-506.md](r2-gamma-band-audit-506.md);
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md) (`Clust`);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P/V,
`X5(2)`, `X5(3)`, `X2'(c)`);
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) with
[middle-band4-audit-506.md](middle-band4-audit-506.md) (`LenCert`, `(C1)`);
[r2-residual-band-506.md](r2-residual-band-506.md) with
[r2-residual-band-audit-506.md](r2-residual-band-audit-506.md) (`F_L`, the
`theta`-gap lemma); [composition-506.md](composition-506.md) (`X5`); and
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

Companion finite verifier:
[`verify_506_r2_low_distance_next_audit.py`](verify_506_r2_low_distance_next_audit.py)
(standard library only; 209 exact integer/`Fraction` checks, no Monte
Carlo; it imports neither the audited verifier nor any shipped verifier).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Repaired `B_gamma2`: every earlier-audit repair applied correctly, no new unproved claim | **PASS with repairs** (Sec. 2): all seven repairs are present and the pruning induction is sound; two displayed budget constants are short by about `1/4` bit under the stated `H(L)` and need the sharper `log2 Kguard` bound |
| 2 | Tiered `B_gamma3`: `(P-complete)` on each tier home class, `(P-sound)`, `N_q <= c_q N*`, `O(nL)`; constants and tier thresholds | **PASS with repairs** (Sec. 3): the branch theorem at the stated tiers is correct and the constants recompute; the remark that the tiers are "exactly where the Chernoff budgets close" is false (the duplicate line closes at `L = 573`, the gap endpoint at `L = 410`) |
| 3 | `(LOW-ML')` `B`-free with cap and tie convention; statistical part conditional on `(LOW-D)`; `F_L` mismatch case; `(C1)` conditional | **PASS with one display repair** (Sec. 4): Theorem 5.2 is correct; the Holder inequality direction in its proof text is written backwards, though the conclusion is the right one |
| 4 | Algorithmic part: `O(4^Bcap n Bcap L)` enumeration correct; no `O(nL)` algorithm or impossibility claimed | **PASS** (Sec. 5) |
| 5 | Sec. 6: exact list of what remains of `R2` complete and honest | **PASS** (Sec. 6) |
| 6 | Verifier runs, 2169 checks meaningful, exact where claimed | **PASS with repairs** (Sec. 7): it runs, ends `...2169 exact checks + labelled Monte Carlo`, and the arithmetic is exact; 1997 of the checks are one repeated inequality and a few checks are weaker than the note's labels |
| 7 | Merge safety | **PASS** (Sec. 8): `git merge-tree` into the current tip is clean, `git log origin/optimal-noisy..BRANCH \| grep -c 'Merge pull request'` is 0 |

Headline: **no mathematical error was found in the branch theorems.**
The repaired `B_gamma2` proof, the tier branch at `29/100 @ 1000` and
`13/50 @ 4000`, and the conditional `(LOW-ML')` arguments survive
independent re-derivation. The repairs are display-level: two budget
constants, the tier-threshold remark, the Holder direction, and a few
verifier checks. Full `X8'`, `(LOW-D)`, `(LOW-D-FL)`, `(LOW-D-C1)`,
`(LOW-ML'-ALG)`, the `(C1)` word and the remaining `R2` set stay open.

## 1. Method

I re-derived every analytic claim in the audited note from the definitions
and the cited audited statements, then wrote an independent verifier for
the finite constants and endpoint inequalities. I ran the audited verifier
separately: `python3 verify_506_r2_low_distance_next.py` ends
`r2-low-distance-next checks passed (2169 exact checks + labelled Monte
Carlo)` in about 2.2 s. No verdict rests on agreement between agents: each
is either a re-derivation recorded here or an exact computation in
[`verify_506_r2_low_distance_next_audit.py`](verify_506_r2_low_distance_next_audit.py).

## 2. Item 1: the repaired `B_gamma2`

The earlier audit ([r2-low-distance-audit-506.md](r2-low-distance-audit-506.md) Secs. 2-3)
asked for: sharpened `q1` (or explicit nearest-seed assignment), a charged
`R_j` budget, `43.8` in place of `>= 44`, `384` at the block level, a
displayed `3 tau` margin, `m'L >= 6000 Bcap^3`, two corrected verifier
endpoints, and a note that `(LOW-ML)` presumed `B`. All are present:

* **`q1` and nearest-seed assignment.** Sec. 2.1 states nearest-seed
  (least-minimizer) assignment in both passes and proves
  `log2 q1 <= -(343/2000)L + 273/40`. I re-derived it: with
  `Ms = 296/325 <= 2^{-1/8}`, `Md = 104/975 <= 2^{-16/5}`,
  `13^4 <= 2^15` and `d >= (8/25)L - 1`, the coefficient is
  `-(1-gamma)/8 - (16/5)gamma + 15/16 = -343/2000` and the constant is
  `-1/8 + 16/5 + 15/4 = 273/40`. Exact two-binomial tails at `L = 400`,
  `d = 127`, `k = 100`: `q1 <= 2^{-62}` (the claimed bound is
  `2^{-61.775}`), far stronger than the old `2^{-L/8}`.
* **The per-window pruning induction.** On the no-duplicate event `D`,
  a pre-seed read needs all earlier reads of `x` captured, each with
  probability `<= h q1`; hence `E[pre_x 1_D] <= sum_j (h q1)^j <= 2 h q1`
  (`h q1 <= 1/2`), and Markov over `h` windows gives `2h^2 q1/(27L)`.
  Post-seed misassignments give `m h p_ma/(27L)`. With `D^c <= 1/1000`
  the two pruning terms are `1/2000 + 1/2000`; the seven `1/1000`
  budgets total `7/1000 < 1/48`. This is the repair the earlier audit
  asked for and it goes through.
* **`R_j` budget.** `R_j > 2jh` iff `Bin(2jh,1/h) <= j-1 < mu/2`,
  `mu = 2j`; the Chernoff lower tail is `exp(-j/4)`. Summing over
  `j >= L` gives `<= 5 e^{-L/4}`, and over `x` at most
  `5\cdot 2^{H(L)-L/4} <= 2^{-10}` for `L >= 400`. Correct.
* **`43.8`.** `(8/25 - 2\cdot 13/125)400 - 1 = 219/5 = 43.8`, and the
  increment is `84.2 < 127`. Correct (and `>= 44` is indeed false).
* **`384`.** `N_A = floor(n_b/2) >= 192 B^4/L` needs
  `n_b >= 384 B^4/L`; the branch scale gives `n_b/2 >= 15000 B^4/L`.
  Correct.
* **`3 tau` margin.** `tau^2 = 25L/m'`, `m'L >= 6000|S|^3`, so
  `3tau <= delta-bar/54` reduces to `225\cdot 2916 <= 6000|S|`; it is
  displayed and holds for `|S| >= 110`, hence for `|S| >= L >= 400`.
* **`m'L >= 6000 Bcap^3`** is displayed as a guard, and the two `m'`
  chains (tier A and tiers B/C) are exact integer inequalities.
* **Verifier endpoints.** The audited verifier now checks
  `(4\cdot 400^2\cdot 50)^{25}2^{55} <= 2^{684}` and
  `(4\cdot 400^2)^5 2^{11}100^5 <= 2^{688}`, the correct fifth/twenty-fifth
  power forms.
* **`(LOW-ML)`.** Sec. 5.1 replaces `C_506(B)` by a data-derived cap and
  adds the uniqueness tie convention.

**Repair.** In Sec. 2.1, `log2(2h^2q1/(27L)) <= -(183/2000)L + log2 L + 273/40`
and `log2(mh\,p_ma/(27L)) <= -(29/125)L + 2log2 L + 33/5` are short by
about `1/4` bit if `H(L) = L/25 + log2 L + 2` is used literally: the first
constant is `5 - log2 27 + 273/40 = 7.075` (displayed `6.825`), the second
is `10 + 8/5 - log2 27 = 6.85` (displayed `6.6`). Both inequalities are
true with the sharper `log2 Kguard = L/25 + log2 L + log2 3` (constants
`6.24` and `6.34`), so the repair is to use that sharper bound or keep the
slack. The endpoints still hold with the displayed constants
(`-20.8 <= -11` and `-68.2 <= -11` at `L = 400`).

## 3. Item 2: the tiers below `8/25`

**Constants, recomputed.** At `tau = 23/100`, `r = 1/9`,
`theta = 101/1000`, `s = 5/4`:

* `Ms = 617/675 <= 2^{-129/1000}`, `Md = 283/2025 <= 2^{-283/100}`,
  `9^{100} <= 2^{317}`;
* `E1 = 129/1000 + (2701/1000)gamma0 - (317/100)(23/100)` is
  `18319/100000` at `29/100` and `1277/12500` at `13/50`; the `q1`
  constant is `-129/1000 + 283/100 + 317/100 = 5871/1000`;
* `q2 <= 3^{-k_L}(179/150)^L` with `3^{158} >= 2^{250}` and
  `(179/150)^{100} <= 2^{26}` gives rate `517/5000`;
* `p_ma` rate `8gamma0/5 - 1/5` is `33/125` (B) and `27/125` (C);
* the `s = 5/4` factors are `f_{11} <= 2^{-29/20}`,
  `f_{10} <= 2^{9/5}`, `f_{01} <= 2^{1/20}`; `f_{10} > 2^{7/4}` exactly
  (`f_{10}^4 > 2^7`), so the note's repair is real;
* `Egap = (29/20)gamma0 - (13/4)theta`, `M = Egap - 1/25` is
  `209/4000` (B) and `7/800` (C); uniqueness is `87` and `231`;
  `theta^2 L + theta` is `10.302` and `40.9`; the assembly
  `1/101 - 1/1000 = 899/101000 >= 1/200` is exact.

All budget lines close at their endpoints with the stated slopes, and the
increment condition `c > 3a/(2L0)` holds. `(P-complete)`,
`(P-sound)`, `N_q <= c_q N*` (`c_q = 1.4\cdot 10^{13}`,
`C0 = 10^{13}`, `C0 c_B/10^8 = 40/21 >= 1`), the `m'` chain and the
`O(nL)` accounting are as in the note and check out.

**Repair (thresholds).** The note's Sec. 3.2 remark says the tier
thresholds are "exactly where the Chernoff budgets above close with
margin". They are not. The tier-B duplicate line
`-(317/5000)L + 2log2 L + 8 <= -10` first holds at `L = 573` (exact
integer comparison `L^{10000}2^{90000} <= 2^{317L}` in my verifier), not
at `1000`. The tier-B gap endpoint
`(6L^2)^{20}2^{29} <= 2^{20ML}` first holds at `L = 410`. And the exact
duplicate tail `m q2` (with `m = 60L\,Kguard`) is `2^{-10.174}` at
`L = 400`, exceeds `2^{-10}` at `L = 403,404`, and at `L = 405` it is
below again. So `L0 = 1000` (and `4000`) are conservative, not forced;
the remark's own `2^{-10.17}` at `L = 400` is reproduced. The branch
theorem is unaffected because it is stated and proved at `L0 = 1000`
and `4000`.

Minor: the remark calls the `L = 400` duplicate computation a
"two-binomial convolution"; `q2` concerns two reads of the same window
and is the single binomial `Bin(L,29/300)` (the two-binomial law is
`q1`).

## 4. Item 3: `(LOW-ML')`

**Statement shape.** `(LOW-ML')` is now `B`-free: the cap
`Bcap_G(n,L,u) = max{L, max{b : Gamma b^4 u <= nL}}` is a function of
`(n,L,u)`, and the tie convention is explicit (the strong form asks the
truth to be the unique maximiser up to rotation, so every tie-breaking
rule returns a rotation and ties are charged to failure). Good.

**Theorem 5.2 (conditional on `(LOW-D)`).** I re-derived every step.
`C = 52500 Gamma` gives `C c_B = Gamma`; `X5(2)` puts the truth in the cap
and `Bc := Bcap_G >= B > L` because `S in R2`. Per pair,
`P_S(ell(T) >= ell(S)) <= exp(-n C(q_S,q_T)) <= exp(-n c_D/h^2)`.
The union bound `sum_{h=L}^{Bc} 4^h e^{-nc_D/h^2} <= Bc 4^{Bc}e^{-nc_D/Bc^2}`
is valid (the summand is increasing in `h`). From `Gamma Bc^4 u <= nL`
and `n >= Gamma L^3 u`,
`n/Bc^3 >= n^{1/4}(Gamma u/L)^{3/4} >= Gamma u`, hence
`n c_D/Bc^2 >= 2u Bc`. Finally
`2u Bc >= Bc ln4 + ln Bc + u ln2` follows from `ln4 <= 7/5`,
`ln Bc <= Bc/50` and `u ln2 <= uBc/500`; the coefficient form
`2u >= 7/5 + 1/50 + u/500` holds for every `u >= 1`. Correct.

**`F_L` (Lemmas 5.4-5.5).** The quantisation `|c_S h - 2L c_T|/(2Lh) >=
1/(2Lh)` is exact. The case constants are
`lambda^2/16 = 49/900`, `lambda^4/64`, `lambda^6/576 >= 1/1000`
(`lambda = 14/15`). The classification is correct: letter matching gives
`h = 2Lm`; lag-1 matching forces `m` blocks `CGT A^{a_i} C A^{b_i}`;
lag-2 matching forces `a_i, b_i >= 2`; `F_L^m` is imprimitive, so the
remaining `C_506` alternatives are exactly as stated. The note is honest
that `(LOW-D-FL)` covers only the block alternatives and that Lemma
5.4's `L^{-2}` loss cannot be absorbed by the Theorem 5.2 union bound.

**`(C1)` (Sec. 5.4).** Conditional on `(LOW-D-C1)`, the scale conversion
`65536 B^4(u+1)/L <= (65536/c_B) N*(B,L,2^{-(u+1)})
<= 5(65536/c_B) N*(B,L,2^{-u})` uses `X5(2)` and `X2'(c)` with
`s' = 1` (`N*(t+1) <= 5N*(t)`); the union bound
`4^h exp(-n c_D/h^2)` with `h >= 6L/5` dominates
`h ln4 + (u+1)ln2` for large `C`. Correct as a conditional statement.

**Display repair.** In the Lemma 5.4 proof the note writes "Holder,
`BC_s(fine) <= BC_s(coarse)`". The Holder inequality gives the opposite
pointwise direction, `BC_s(fine) >= BC_s(coarse)` (coarse-graining
increases `sum P^s Q^{1-s}`); equivalently `C(coarse) <= C(fine)`. The
conclusion `C(q_S,q_T) >= Delta^2/(4L^2)` is the correct data-processing
direction and is unaffected. My verifier checks the direction on the
example `P = (1,0)`, `Q = (0,1)` versus the constant coarse-graining.

## 5. Item 4: the algorithmic part

The capped class has `sum_{h<=Bcap} 4^h <= (4/3)4^{Bcap}` words; one word
costs `O(n h L)` (`n` reads, `h` windows, length-`L` products), so the
enumeration is `O(4^{Bcap} n Bcap L)`. Correct. The note explicitly says
`(LOW-ML'-ALG)` is **open, neither proved nor refuted**, that no `O(nL)`
exact-ML algorithm or `O(nL)` global-optimality verifier is known, and
that no superlinear lower bound is proved. That is exactly what the
packet asks: no `O(nL)` claim, no impossibility claim. The
`(C1)` enumeration `O(4^h n h L)` with `h <= L^2` is likewise correct.

## 6. Item 5: what remains of `R2`

`R2_open` is the exact complement in `R2` of `H_gamma3` at `L >= 400`:
the three tier ranges with `dmin` below the tier threshold. The tiers
partition `[400,infinity)` (`[400,1000)`, `[1000,4000)`, `[4000,infinity)`),
so the set algebra is exact. `F_L` is in `R2_open` for every `L >= 400`
(`dmin = 2` is below every tier threshold, and every `Sep` check rejects
it deterministically). The low-separation `(C1)` family at `L >= 2^{40}`
is in it (`dmin <= L/5 < 13L/50 - 1`). The `L < 400` boundary is the
short-read branch's home class `H(L) = {|S| < K4(L)}`, which contains
`R2(L)`; the note claims only that, not a solution. The table of fastest
proved methods is honest: enumeration ML is conditional on `(LOW-D)`;
P3 is a decoder for `F_L` with no certificate; P1 is exponential; `(C1)`
ML is conditional on `(LOW-D-C1)`. No lower bound and no milestone
completion is claimed. PASS.

## 7. Item 6: the audited verifier

It runs (about 2.2 s) and ends
`r2-low-distance-next checks passed (2169 exact checks + labelled Monte
Carlo)`. The arithmetic is exact `int`/`Fraction` except the two declared
float evaluations (the `L = 6` KL value and the labelled Monte Carlo
block, which proves nothing). What the count hides:

* `1997` of the `2169` checks come from the single loop
  `for u in range(3,2000): check(4u >= 3(u+1))`. They are true but are one
  inequality repeated; the distinct checks are about 172.
* The `s = 1` mgf check for `f_{10}` is `f10^5 <= 2^29`, i.e.
  `f10 <= 2^{29/5}`, not the claimed `f_{10} <= 2^{29/20}`. The claimed
  bound is true (`f10^20 <= 2^29` in my verifier), but the audited script
  does not test it.
* The tier-B/C uniqueness checks are `(g0-2theta)L0-1 > 2`, not the
  displayed `87`/`231`.
* The budget checks test the displayed endpoint constants, not their
  derivations (they cannot catch the `1/4`-bit constants of Sec. 2).

No check is false, and the universal statements are analytic in the note
as its header says. PASS with these repairs.

## 8. Item 7: merge safety

The branch is two commits on top of `b186095` (`c355e30` verifier,
`462047f` note). The current `origin/optimal-noisy` tip is `13c51f1`.
`git merge-base origin/optimal-noisy BRANCH = b186095`;
`git rev-list --count origin/optimal-noisy..BRANCH = 2`;
`git log origin/optimal-noisy..BRANCH | grep -c 'Merge pull request' = 0`;
and `git merge-tree --write-tree origin/optimal-noisy BRANCH` exits 0 with
no conflicts. The branch is behind the tip but merges cleanly and contains
no merge commits. PASS.

## 9. Repairs requested

1. Sec. 2.1: use `log2 Kguard = L/25 + log2 L + log2 3` (or correct the two
   constants `273/40 -> 7.075` and `33/5 -> 6.85`); the conclusions are
   unchanged.
2. Sec. 3.2 remark: replace "exactly where the Chernoff budgets close" by
   the computed thresholds (duplicate line `L = 573`, gap endpoint
   `L = 410`; exact `m q2` is `2^{-10.17}` at `L = 400`, above `2^{-10}`
   at `L = 403,404`); `L0 = 1000, 4000` are safe but conservative.
   Also `q2` is a single binomial, not a two-binomial convolution.
3. Sec. 5.3: reverse the Holder display to
   `BC_s(fine) >= BC_s(coarse)` (the conclusion stands).
4. Verifier: check `f10^20 <= 2^29`, the displayed uniqueness constants
   `87`/`231`, and (if kept) the corrected pre-seed constant. The
   repeated-`u` loop could be a single symbolic check.

## Ledger

* **Question.** Independently audit the R2 low-distance next note: the
  repaired `B_gamma2` against every earlier-audit repair, the tiered
  `B_gamma3` under Definition P (`(P-complete)`, `(P-sound)`,
  `N_q <= c_q N*`, `O(nL)`) with its constants and thresholds,
  `(LOW-ML')` and its statistical/partial cases, the enumeration cost and
  the absence of an `O(nL)` or impossibility claim, the exact remaining
  `R2` list, the 2169-check verifier and merge safety.
* **Result.** All seven items pass, four with display-level repairs. No
  branch theorem is false. The repaired `B_gamma2` pruning induction
  (`q1`-based, nearest-seed, `R_j` charged) is sound; the tier constants
  recompute and the branch is promise-certified at the stated
  `L0 = 1000/4000`; Theorem 5.2 and the Lemmas 5.4-5.5 are correct
  (Theorem 5.2 conditional on `(LOW-D)`, the `F_L` mismatch case
  unconditional, `(C1)` conditional on `(LOW-D-C1)`); the enumeration
  `O(4^{Bcap} n Bcap L)` is correct and no `O(nL)`/impossibility claim is
  made; `R2_open` is exact; the verifier runs with exact arithmetic; the
  branch merges cleanly with no merge commits.
* **Epistemic class.** Independent audit: analytic re-derivations
  conditional on the audited imports at their repaired scopes, exact
  finite computations in my 209-check verifier, and the audited verifier
  run separately. No Lean, no lower bound, no milestone completion.
* **Assumptions.** `#506` scope lock; exactly `epsilon = 1/20`;
  Definition P/V of composition3 (audited); `X5(2)` with
  `c_B = 1/52500`; `X5(3)`; `X2'(c)`; `Clust` at its repaired scope
  (`t0 = 3`, `nb = u+1`, two-binomial capture law, `M2 = 0` majority);
  `B*`/`B_gamma` architectures with their Sec. 6 repairs; `LenCert` at
  `L >= 2^40`; the residual gap lemma; the short-read branch at `L < 400`
  for the boundary statement only.
* **Evidence.** This note's re-derivations;
  [`verify_506_r2_low_distance_next_audit.py`](verify_506_r2_low_distance_next_audit.py)
  (209 exact checks); the audited `verify_506_r2_low_distance_next.py`
  (2169 checks + labelled Monte Carlo, run separately); the audited notes
  cited in the header.
* **Failed approaches.** Taking `H(L) = L/25 + log2 L + 2` as exact in the
  two budget constants (they need `log2 3`, not `2`). Reading `L0 = 1000`
  as forced by the duplicate budget (the Chernoff line closes at 573 and
  the exact tail passes at 400). Trusting the audited verifier's
  `f10^5 <= 2^29` as the claimed `f10 <= 2^{29/20}`. Taking the Holder
  direction as displayed. Treating the `2^{-10.17}` exact tail as uniform
  in `L` (it fails at 403, 404).
* **Recommended next packet.** (i) Apply the four repairs above to the
  note and verifier. (ii) `(LOW-D-FL)` for the Lemma 5.5 block
  alternatives, or a counterexample pair. (iii) A prefactor-sharp `q2`
  tail to unify tier B at lower `L` (or a proof that the exact tail
  stays within budget beyond the two exceptions `L = 403, 404`).
  (iv) `(LOW-ML'-ALG)`: subexponential
  exact ML over the capped class or a hardness result. (v) Feed the
  tier branch into the `X8'` composition once `(P-sound)` for the other
  branches exists.
* **Branch and commit.** `research/506-s49-r2naudit-20261211`, based on
  `origin/optimal-noisy` at `13c51f1`; this note and its verifier are
  committed on that branch (signed commits). Not merged.
