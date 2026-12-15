# Independent audit of the O5 residual packet: the hit characterisation, the majority certificate, the periodic-defect range, and the tightened residual `RES'` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`, `L >= 400`)

Status: **independent audit research note, PASS / PASS with repairs per item;
four repairs applied on this branch (R-O5R-1--R-O5R-4, all in
[x10-o5-res-506.md](x10-o5-res-506.md)); no closure is claimed, no general
lower bound is proved, the universal O5 statement stays OPEN, and it is not
Lean-checked.**

Session 50, 2026-12-15, branch `research/506-s50-o5resaudit-20261215`, based
on `origin/research/506-s50-o5res-20261215` (tip `040c9e61`) with
`origin/optimal-noisy` merged first. The audited object is the packet
[x10-o5-res-506.md](x10-o5-res-506.md) and its exact verifier
[verify_506_x10_o5_res.py](verify_506_x10_o5_res.py); I wrote neither.
Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. The scope is the one of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2, primitive circular singleton own-length `L`-spectrum fibre
truths, `n` iid uniform-start oriented reads of common length `L`, estimator
given neither `h` nor `B`), at the slice `B = L`, `L >= 400`. No Lean, no
manuscript or slide change.

Independent exact checker:
[verify_506_x10_o5_res_audit.py](verify_506_x10_o5_res_audit.py) (written
from the definitions for this audit; standard library and
`fractions.Fraction` only; no randomness in any exact block; no floating
point in any decision; 912 recorded checks). It shares no code with the
packet's verifier: the one-read hit probability is a run-length DP on the
per-position match indicators (not the packet's pending-window automaton),
cross-checked against an inclusion-exclusion telescoping identity derived
here; the two-window joint law is a paired run automaton over one full cycle;
and the `F_J` automaton is encoded by the right-run threshold needed by a
pending `c*`, validated against brute-force enumeration.

Labels: **proved** (my own argument below), **verified finite** (exact
bounded computation; evidence for the displayed instances), **imported
audited** (a statement of another note at its audited scope), **open**,
**repaired** (a repair applied on this branch).

## 0. Verdicts

| Item | Claim re-checked | Verdict |
|---|---|---|
| 1 | the hit characterisation: for the periodic-defect family every `W_j` is `A` except one `G` at offset `j` and one `C` at offset `(j+8) mod 16`, and the `G`/`C`/`A` pair form is equivalent to the literal hit definition (also as used for `RES'`) | **PASS** |
| 2 | the majority certificate: `B_r` and the vote, the cancellation `Sigma0 + S1 = S_sum`, `P - 2B_r >= p_loc - S_sum` at every counter, the Hoeffding/union condition, `C_0 <= 6 x 10^8`, and that slice `(P-sound)` follows for every truth in the range (not only in expectation) | **PASS** (no repair; one remark on the redundant independence step) |
| 3 | `S(k) = S(25) + (k-25) T` exactly, the range `25 <= k <= 45`, and the claim that `k = 46` fails the union arithmetic (`2L(u+2) Phi^2 = 11.765... < 11.9`) | **PASS with repairs** R-O5R-1--R-O5R-4 (the range is correct; the `k = 46` sentence is false with exact logs, plus three further repairs) |
| 4 | `RES'`: exact definition, `RES' subseteq RES`, family membership, the `L = 800` witness outside it, and that the four earlier pieces plus `RES'` still cover `SING \ H^(16)` with `R > 1/4` at `B = L` | **PASS** |
| 5 | scope: Monte Carlo evidence only and unused, O5 OPEN, nothing off the slice, nothing upgraded | **PASS** |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O5R-1--R-O5R-4 (applied on this review branch); the characterisation, the majority certificate and `RES'` pass as proved, the family range `25 <= k <= 45` is correct, and the universal O5 statement stays **OPEN**.>>

No counterexample was found to any proved claim of the packet. The packet's
own verifier runs and prints `265 checks, 0 failed`; my independent verifier
prints `912 checks, 0 failed`.

## 1. Setting and the statements re-used

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`L >= 400`, `u >= 3`. At the slice `B = L` every truth has `h = L`,
`C_506(L) = H_10(L)` is the set of primitive length-`L` words, and one read
has law `q_S(y) = (1/L) sum_x prod_i K(S_{x+i}, y_i)`: the start `x` is
uniform and, given it, positions are independently substituted.

`SING` is the set of words with some letter of multiplicity `1`; `c*` is the
least singleton letter, at position `p`; `W_j = S[p-j..p-j+15]`
(`j = 0..15`); `H^(16)` is the set of primitive words whose `L` cyclic
16-windows are pairwise distinct. A hit is a pair `(j,t)` with
`Y[t..t+15] = W_j`, at origin `t+j`; a read is located if all its hits share
one origin, and located at `d` if that origin is `i0 - d`, `i0 = p - x`.
`P_d = P[located at d]`, `P = sum_d P_d`,
`bad(r) = {d != 0 : S[p+r-d] != S[p+r]}`, `B_r = sum_{d in bad(r)} P_d`.

I use, at their audited scopes: the `ANCHOR` definition, `E1`, `E2` and
chain rigidity ([x10-anchor-off-506.md](x10-anchor-off-506.md) Theorem 1,
Lemma 2.4, audit PASS with R-AO1--R-AO5); `P_d <= r_d`,
`R = sum_{d != 0} r_d` and `p_loc`
([x10-anchor-su-506.md](x10-anchor-su-506.md) Section 3, audit PASS with
R-1--R-4); the singleton-origin bound `P_d <= min(r_d, 1/60)` and the vote
bounds ([x10-o5-vote-506.md](x10-o5-vote-506.md) Lemmas 2.1, 3.3, 3.4, 4.2,
Theorem 4.1 as repaired in R-O5V-1); the `Z`-coordinate product law
([x10-o5-mass-506.md](x10-o5-mass-506.md) Section 2, audit Section 1); and the
`RES` partition ([x10-o5-gen-506.md](x10-o5-gen-506.md) Section 6, audit with
R-O5G-1). I do not re-audit the interiors of those notes.

Exact values I recomputed: `p_loc = (19/20)^16 (7/4) =
2019089894973348173767/2621440000000000000000 = 0.770221670140... > 77/100`
(also equal to `P[hit at 0]` for the periodic-defect family, my run DP), and
`R(A^{399}C) = 47.473533633633...` (the audited anchor-off value).

## 2. Item 1: the hit characterisation (PASS)

**The family.** `S_k = (A^15 C)^k` with the `A` at position `7` replaced by
`G`, `L = 16k`, `c* = G` at `p = 7`. My verifier recomputes, for
`k = 2, 3, 25` and every `j in 0..15`, the literal window
`W_j = S_k[p-j..p-j+15]` and finds

```
W_j = A^j G A^7 C A^{7-j}      (j <= 7),
W_j = A^{j-8} C A^7 G A^{15-j} (j >= 8),
```

with exactly one `G` at offset `j`, exactly one `C` at offset `(j+8) mod 16`
and `A` at the other 14 offsets. This is exactly the packet's Lemma 2.1
statement; the short cyclic wrap for `j >= 8` (the `C` at `L-1` at offset
`j-8`) is handled correctly.

**The pair form.** A hit at origin `sigma` is `Y[t..t+15] = W_j` with
`t = sigma - j`, i.e. a window containing `sigma` whose letters are `G` at
`sigma`, `C` at `sigma +- 8`, `A` elsewhere. I checked the equivalence of
this form with the literal definition (over all `j`) in two ways:

* on a scaled exhaustive model (cyclic truth of period 4 `G A C A` at
  `L = 8`, window `w = 4`, so the windows have `G` at `j`, `C` at `j+2`, `A`
  elsewhere), over **all** `4^8` observed words and all `sigma`: no mismatch;
* on the real family at `k = 2, 3`, with 12 seeded observed words (substitution
  rates `1/4, 1/16, 1/2, 3/4, 1/8, 1`) and every `sigma in Z_L`: no mismatch.
  This is a finite combinatorial check, not a probabilistic one.

**As used for `RES'`.** For `S_k` the adjacent runs at `p` are `A^7 / A^7`,
`C` and `G` have adjacent runs `0`, and the characterisation gives
`W_15 = A^7 C A^7 G`, `W_0 = G A^7 C A^7`: neither is of the form `a1^15 c*`
or `c* a2^15`, and no letter has `alpha_a = beta_a = 15`. So both split
premises of `RES'` fail. Verified at `k = 25, 26, 45` in my checker. The
characterisation is used correctly.

## 3. Item 2: the majority certificate (PASS)

**Definitions.** `B_r = sum_{d in bad(r)} P_d` with
`bad(r) = {d != 0 : S[p+r-d] != S[p+r]}` is the vote packet's bad mass
(audited); the vote `G_r` (`V_r`) counts located reads voting correctly
(incorrectly) at counter `r`. These match [x10-o5-vote-506.md](x10-o5-vote-506.md).

**The cancellation.** Let `a = P_0`, `b = P - P_0`,
`Sigma0 = sum_{sigma != 0} P[hit at 0 and hit at sigma]` and
`S1 = sum_{sigma != 0} P[hit at sigma and not hit at 0]`. For every `sigma`
the two summands satisfy
`P(hit 0 and hit sigma) + P(hit sigma and not hit 0) = P(hit sigma)`
termwise, so `Sigma0 + S1 = S_sum` is an **exact identity** and needs no
independence. (The packet's remark that the far pairs are independent is
also true - I verified `P(hit 0 and hit sigma) = p_loc f(sigma)` at
`sigma = 40, 100, 200` on `S_25` with a paired run automaton - but it is
redundant.) I confirmed the packet's displayed values at `k = 25`:
`Sigma0 = 0.2543447968022153...`, `S1 = 0.08196771599620203...`, and
`Sigma0 + S1 = S(25)` exactly.

**The bound.** `P[hit at 0] >= p_loc` (a clean hit is a hit at 0),
`a = P[hit at 0] - P[hit 0, X >= 2] >= p_loc - Sigma0` (on
`{hit at 0, X >= 2}` the sum over `sigma != 0` of the hit indicators is at
least `1`), `b <= S1`, hence `a - b >= p_loc - S_sum`. By the audit of the
vote bounds, `E[G_r] - E[V_r] >= n(P - 2B_r - 1/10)`, and `B_r <= b` since
`bad(r) subseteq {d != 0}`, so

```
E[G_r] - E[V_r] >= n(P - 2b - 1/10) = n(a - b - 1/10) >= n Phi,
Phi = p_loc - S_sum - 1/10,
```

which is the packet's `P - 2 B_r >= p_loc - S_sum` at every counter. The
algebra `P - 2b = a - b` is checked on samples in my verifier.

**Hoeffding and the union.** The per-read contributions to `G_r - V_r` lie in
`[-1, 1]` and are independent across the `n` iid reads, so
`P[majority at r wrong] <= P[G_r - V_r <= 0] <= exp(-n Phi^2/2)`. The union
over the `L - 31` counters `|r| >= 16` is at most
`L exp(-2L(u+2)Phi^2) <= 2^{-(u+3)}` by the hypothesis. For the 31 counters
`|r| <= 15`, an accepted `g` has `g[0] = c*` unique, its 16 anchor windows
equal `Ahat = {W_j}`, so `g[q] = S[p+q]` there (Corollary 2.5 of
[x10-anchor-off-506.md](x10-anchor-off-506.md)); primitivity of `S` then
forces a wrong `g` to differ at some `|r| >= 16`, i.e. a wrong majority there.
The total is `2^{-(u+1)} + 2^{-(u+3)} + 2^{-(u+3)} = 3 x 2^{-(u+2)} <= 2^-u`.
This is a bound on the **probability**, via Hoeffding, for every truth meeting
the two hypotheses - not an expectation statement - so the answer to the
question is yes.

**`C_0`.** `n = 4L(u+2)` and `4(u+2) <= 6(u + ln L)` for `u >= 3`,
`L >= 2` (at the boundary `20 <= 18 + 6 ln 2`, `ln 2 > 1/3`), so by the
yardstick `n <= 6 x 10^8 N*(L,L,2^-u)`, i.e. `C_0 <= 6 x 10^8`; the yardstick
arithmetic is checked exactly (with rational `ln` bounds) in my verifier.

No repair is needed. The only remark: the sentence "the two sums are equal,
so they cancel" is correct but the equality is termwise, not a consequence of
independence.

## 4. Item 3: the family formula and the range (PASS with repairs)

**The exact linear function.** I recomputed `f(sigma)` independently (run DP
on the match indicators, cross-checked against inclusion-exclusion at
`sigma = 0, 16, 32, 100, 385`) and obtained

```
f_0 = 106267889209123588093/7864320000000000000000       = 0.013512660879...,
f_8 = 128640076411044343481/353894400000000000000000     = 0.000363498479...,
f_e = 9125497411309781803/1061683200000000000000000      = 0.000008595311...  (other e),
T   = 185748027952789429603/13271040000000000000000      = 0.013996493715...,
S(25) = 214234406872718773040899/637009920000000000000000 = 0.336312512798...,
```

all matching the packet. The near values `f(1..15), f(L-15..L-1)` are exact;
`S(k+1) - S(k) = T` and `S(k) = S(25) + (k-25)T` hold exactly for
`k = 26, 30, 45, 46, 48, 60, 100` (checked directly by summing the profile,
not by the formula). This part is correct.

**`Phi`.** `p_loc = 0.770221670140...`, so `Phi(k) = p_loc - S(k) - 1/10`
satisfies `Phi(48) = 0.011989801894... > 0 > Phi(49) = -0.002006691820...`,
exactly as claimed, and `Phi(45) = 0.053979283040... > 0`.

**The union range.** (Minor remark: the sentence "the union condition is
decreasing in `Phi`, so it is enough to check it at the largest `k`" is not a
proof as written, since `L = 16k` grows with `k`; the left side is in fact
decreasing on the range - the ratio of consecutive values is `< 1` at every
step, checked exactly in my verifier - and `[D]` checks every `k` anyway.)
With `L = 16k` and `u = 3` the condition is
`2 L (u+2) Phi^2 >= ln L + (u+3) ln 2`, i.e.
`160 k Phi(k)^2 >= ln(16k) + 6 ln 2`. Using rigorous rational bounds
`ln 2 in [L2_LO, L2_HI]` (atanh series with explicit remainder, bracket width
below `10^-30`) and `ln k` likewise, I checked every `k` in `25..45`: the
smallest margin is at `k = 45`, `20.979... >= 10.738...`. For `u >= 4` the
difference of the two sides increases in `u` because `2L Phi^2 > ln 2` on the
range (checked at every `k`). So the range `25 <= k <= 45` of Theorem 5.1 is
correct.

**Repair R-O5R-1 (`k = 46`).** The packet says "at `k = 46` the union
condition fails: `2 L (u+2) Phi^2 = 11.765... < 11.9 <= (u+3) ln 2 + ln L`".
The number `11.765...` is right, but the conclusion is false with exact
logarithms, and the displayed chain is reversed ( `(u+3) ln 2 + ln L <= 11.9`
would be the correct direction). Exactly:

```
k = 46, L = 736:  2 L (u+2) Phi^2 = 11.765869...  >=  ln 736 + 6 ln 2 = 10.760113...,
k = 47, L = 752:  2 L (u+2) Phi^2 =  5.078162...  <   ln 752 + 6 ln 2 = 10.781619...
```

(both with rigorous log bounds in my verifier). So only the conservative
check with `ln L <= 11 ln 2` fails at `k = 46` (`11.765... < 11.9`), and the
stated range `25..45` is not tight; `k = 47` is the first `k` where the exact
condition fails. The theorem claims only `25..45`, so nothing proved is lost;
the repair corrects the sentence.

**Repair R-O5R-2 (a denominator).** The displayed
`f_e = 9125497411309781803/106168320000000000000000` has one zero too few in
the denominator: as printed it equals `8.595...e-5`, not `8.595...e-6`. The
exact value is `9125497411309781803/1061683200000000000000000`.

**Repair R-O5R-3 (the near range).** The packet says "the 30 near-defect
values ... are between `2.485...e-6` and `8.478...e-6` ( ... `f(8) = f(L-8) =
f_8`)". The parenthetical contradicts the range: `f(8) = f(L-8) = f_8 =
3.635...e-4`. The 28 values with `s` not in `{8, L-8}` do lie in
`(2.485e-6, 8.479e-6)`; the repair restricts the range to them.

**Repair R-O5R-4 (`RES''`).** The packet's remark says `RES'' = RES' \ M`
"still contains `S_k` for `k >= 47`". Since `Phi(k) < 0` only for `k >= 49`,
the safe statement is `k >= 49`: at `k = 47` the union condition is not
refuted for all `u` (the two sides' difference grows with `u`, and the
condition holds there for large `u`), so `S_47` is not excluded from `M`.

## 5. Item 4: `RES'` (PASS)

**The definition.** `RES'` (Definition 6.1 of the packet) is: `S` at the
slice, `L >= 400`, `S in SING \ H^(16)`, `R(S) > 3/8`, and

1. ARC fails (as in `RES`);
2. for every `a1, a2 != c*` with `W_15 = a1^15 c*`, `W_0 = c* a2^15` and
   every pair of disjoint cyclic truth-`a1`/truth-`a2` intervals `I1, I2`,
   `F(|I1|) F(|I2|) > 1/3`;
3. for every `a != c*` with `alpha_a = beta_a = 15` and every pair of
   disjoint truth-`a` intervals, `Fclean(|I1|) Fclean(|I2|) > 1/3`.

This is exactly the complement in `T` of
`{R <= 3/8} cup ARC cup SPLITF' cup SPLITCLEAN'`, where `SPLITF'`,
`SPLITCLEAN'` are the general split classes of Lemmas 3.1-3.2 of
[x10-o5-gen-506.md](x10-o5-gen-506.md); so the cover
`T subseteq {R <= 3/8} cup ARC cup SPLITF' cup SPLITCLEAN' cup RES'` is the
complement tautology and the first four pieces have slice `(P-sound)` by the
gate. That is the correct way to state it: the four earlier pieces together
with `RES'` (not the adjacent-run `SPLITF`/`SPLITCLEAN`) cover
`SING \ H^(16)` with `R > 1/4`.

**`RES' subseteq RES`.** A pair of adjacent runs with `ell + r < L` is a pair
of disjoint intervals, so condition 2' implies condition 2 of `RES`
(Definition 6.1 of the packet), and 3' implies 3; condition 1 and the other
hypotheses are identical. The argument is correct.

**Family membership.** At `k = 25, 26, 45` I checked that the family has no
endpoint split premise (`W_15` and `W_0` contain both `G` and `C`) and no
clean split premise, and its `A`-runs are `7/7` at `p` (`alpha + beta = 14`),
so conditions 1-3 are vacuous or hold; `R >= 384 lambda > 3/8` (exact `R` at
`L = 400` is `3.032035835442...`, and `r_{16t} = 16 lambda` for `t = 1..24`).

**The `L = 800` witness.** `S = A^15 C G^15 A^250 G^250 T^269`: length 800,
`c* = C` at `p = 15`, primitive, not in `H^(16)`, runs `A^15 C G^15 A^250
G^250 T^269`, and exact

```
R(S) = 2312202072136354549816617461/587731230720000000000000000 = 3.934114696106... > 3/8.
```

It satisfies `RES`: for `A` and `G` the adjacent runs are `15` and `0` (so `M = 292`) and the longest run is `250 < 292`; `F(15)F(15) = 1 > 1/3`;
no letter has `alpha = beta = 15`. It is not in `RES'`: the two disjoint
`250`-arcs (truth `A` and truth `G`) give `F(250)^2 = 0.182278... <= 1/3`.
All exactly recomputed. One small note: the `R` value of the witness is not
computed by the packet's verifier `[F]`; it only checks the `Psi` value.
My verifier computes `R` from the definition (and calibrates the routine on
`R(A^{399}C) = 47.4735...`, the audited value).

## 6. Item 5: scope (PASS)

* **O5 OPEN.** The packet's Status, Section 0, Section 5, Section 7,
  Section 8 and Ledger all keep the universal O5 statement **OPEN**, and the
  gap-map paragraph added by the branch keeps the O5 label OPEN. Nothing is
  upgraded: the only proved statements are slice `(P-sound)` on the named
  family (and the certificate as a conditional theorem).
* **Monte Carlo evidence only and unused.** Block `[G]` is the only
  probabilistic simulation; the note labels it "evidence only", no theorem,
  lemma or proof line cites `[G]`, and its values (`P ~ 0.6022`,
  `P_0 ~ 0.5477`) are consistent with the rigorous two-sided bounds
  `0.433909... <= P_0 <= P <= 0.852189...` at `k = 25`. The packet's claims do
  not depend on it.
* **Nothing off the slice.** Every statement is at `B = L`, `L >= 400`;
  `B > L`, `(P-complete)` on `U \ E_16` and composition are explicitly left
  open.
* **Nothing upgraded.** No milestone completion and no general lower bound
  is claimed; the gap-map O5 entry stays `OPEN`.

The branch's O5 gap-map paragraph says the family "is not closed for
`k >= 46`": as a statement of what is proved (the theorem stops at 45) this
is conservative, and the audit notes that the certificate also holds at
`k = 46` (R-O5R-1).

## 7. Repairs applied on this branch

| Repair | Where | Change |
|---|---|---|
| R-O5R-1 | [x10-o5-res-506.md](x10-o5-res-506.md) Section 5, Theorem 5.1 proof | Replaced "at `k = 46` the union condition fails: `11.765... < 11.9 <= (u+3) ln 2 + ln L`" by: the conservative check with `ln L <= 11 ln 2` fails at `k = 46`, the exact condition still holds there (`11.765... >= 10.760...`), the range is not tight, and `k = 47` is the first exact failure (`5.078... < 10.781...`) |
| R-O5R-2 | Section 4, class values | `f_e` denominator `106168320000000000000000` -> `1061683200000000000000000` (the printed fraction now equals `8.595...e-6`) |
| R-O5R-3 | Section 4, near values | The stated range now covers only the 28 values other than `f(8) = f(L-8) = f_8`, and says that `f_8 = 0.000363...` is above it |
| R-O5R-4 | Section 6, Remark | `RES''` still contains `S_k` for `k >= 49` (not `k >= 47`) |

No theorem statement changes; R-O5R-1 corrects a false sentence about a case
outside the proved range, the others correct displays.

## 8. The independent verifier

`python3 docs/research/verify_506_x10_o5_res_audit.py` (912 exact checks,
`0` failed):

* `[A]` the window forms, the unique `G`/`C` offsets and `A` elsewhere for
  `k = 2, 3, 25`; the pair form against the literal definition on the scaled
  exhaustive model (`L = 8`, `w = 4`, all `4^8` words) and on 12 seeded
  observed words of the real family at `k = 2, 3` for every `sigma`.
* `[B]` the run DP against direct enumeration; `p_loc = (19/20)^16 7/4`;
  run DP against inclusion-exclusion; class locality; the exact `f_0`, `f_8`,
  `f_e`; the near values; `S(25)`, `T`, the exact slope and the linear
  function `S(k)` at `k = 26, 30, 45, 46, 48, 60, 100`; `Phi(48) > 0 >
  Phi(49)`.
* `[C]` the Hoeffding union condition with rigorous atanh-series log bounds
  for every `25 <= k <= 45`; `ln 2 < 7/10`; the `u`-monotonicity; the exact
  success at `k = 46` and failure at `k = 47`; the `C_0` yardstick arithmetic;
  the algebra `P - 2b = a - b`.
* `[D]` the paired run automaton: independence at far `sigma`, joint at most
  the marginals for the 60 near `sigma`, `Sigma0 = 0.2543447968...`,
  `S1 = 0.0819677159...`, `Sigma0 + S1 = S(25)` exactly, and the two-sided
  located bounds.
* `[E]` the `F_J` DP against brute force; the thresholds `F(291) > 1/3 >=
  F(292)`, `Fclean(168) > 1/3 >= Fclean(169)`, `F(195)^2 > 1/3 >= F(196)^2`,
  `Fclean(110)^2 > 1/3 >= Fclean(111)^2`, `F(250)^2 <= 1/3`; the family's
  adjacent runs, split premises and `r_{16t} = 16 lambda`; the `L = 800`
  witness (runs, primitivity, `H^(16)`, exact `R > 3/8`, `RES` conditions,
  and its exclusion from `RES'`).
* `[F]` note and gap-map text checks (O5 OPEN, Monte Carlo labelled evidence
  only, the gap map cites the note).

The author's verifier re-runs green on this branch (`265 checks, 0 failed`,
including its seeded `[G]` block).

## 9. Honesty

**Proved here (my own arguments):** the re-derivation of the hit
characterisation; the termwise form of the cancellation (independence is not
needed); the exact `S(k)` linearity check and the exact `k = 46` / `k = 47`
boundary of the union condition with rigorous log bounds; the `RES'`
implications. **Verified finite (exact, bounded):** the class values, the
near values, `Sigma0`/`S1`, the `F` thresholds, the witness profile and `R`.
These are evidence for the displayed instances; the all-`k` statements are
the arguments in the packet. **Imported audited:** the statements of
Section 1 above at their scopes. **Open:** the universal vote bound on
`RES`/`RES'`, the exact located probability and bad mass of the family, the
family beyond the certified range, the conditional `19/20` inequality,
`(P-complete)` on `U \ E_16`, `B > L`, composition into `X10'`. No general
lower bound is claimed and no milestone is completed.

## Ledger

- **Question.** Is the O5 residual packet at exactly `eps = 1/20`, slice
  `B = L`, `L >= 400`, correct: the hit characterisation of the
  periodic-defect family; the majority certificate `Phi = p_loc - S_sum -
  1/10 > 0` plus the Hoeffding union condition implying slice `(P-sound)`
  with `C_0 <= 6 x 10^8` via the cancellation `Sigma0 + S1 = S_sum`; the exact
  family formula `S(k) = S(25) + (k-25)T` and the range `25 <= k <= 45`
  (with the `k = 46` claim); and the tightened residual `RES'` with
  `RES' subseteq RES`, the family inside it and the `L = 800` witness
  outside it?
- **Result.** Yes, with four repairs. The characterisation is exact; the
  majority certificate is valid and gives a probability bound for every
  truth meeting its two hypotheses; `S(25)`, `T` and the linear function are
  exact and the range `25..45` is correct. The `k = 46` sentence is false
  with exact logarithms (the exact condition holds at `46`, fails at `47`;
  only the conservative `ln L <= 11 ln 2` check fails at `46`); the `f_e`
  denominator, the near-value range and the `RES''` boundary were corrected.
  `RES'` is exactly defined, contained in `RES`, contains the family and
  excludes the `L = 800` witness (`R = 3.934...`). Nothing is upgraded and
  O5 stays OPEN.
- **Epistemic class.** Independent audit research note with exact finite
  verification: per-item PASS / PASS with repairs, no closure, no general
  lower bound, no counterexample to the universal statement.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; Definition P/V; the packet's Section 1 imports at
  their audited scopes.
- **Evidence.** Sections 1-8; `verify_506_x10_o5_res_audit.py` (912 exact
  checks); the packet's own verifier re-run (`265 checks, 0 failed`).
- **Failed approaches.** None of my own; the packet's recorded failures
  (crude per-`sigma` union, exact transfer-matrix trace for `P`) are
  correctly labelled there. The one audit trap was the cyclic boundary of
  the two-window joint scan: initialising the run at `min - 15` and scanning
  only the union interval double-counts wrapped positions for `sigma` near
  `L`; scanning one full cycle from `min - 15` fixes it and then reproduces
  the packet's `Sigma0` exactly.
- **Recommended next packet.** Extend the certified family range to
  `k = 46` with sharper log bounds and check `k = 47` at larger `u`; then
  either an exact cyclic trace of the located mass for the family, or a
  `B_r` bound for general `S in RES'` from the joint law of the hit interval
  and the shift; the universal O5 statement stays OPEN.
- **Branch and commit.** `research/506-s50-o5resaudit-20261215`, based on
  `origin/research/506-s50-o5res-20261215` with `origin/optimal-noisy`
  merged; signed commits per `AGENTS.md`; pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**
