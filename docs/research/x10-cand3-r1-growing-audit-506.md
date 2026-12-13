# Independent audit of the growing-class R1 note before merge into `optimal-noisy` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit**, session 50, 2026-12-13, branch
`research/506-s50-r1caudit-20261213`, based on
`origin/research/506-s50-r1c-20261213` at `ea8280f4` (unaudited).
The audited packet is
[x10-cand3-r1-growing-506.md](x10-cand3-r1-growing-506.md) with verifier
[verify_506_x10_cand3_r1_growing.py](verify_506_x10_cand3_r1_growing.py).
**This audit wrote none of it.** Headline: Theorem G survives
independent checking. The imported per-read lemmas are used inside
their audited hypotheses (`b_min >= 4`, `b_min >= b_max/2`, distinct
classes, `h = L`, distinct offsets), the ratio arithmetic is exact, and
Berry-Esseen with constant `1` is valid for the iid average over the
`n0` reads. The headline conclusions survive: Theorem G (`<= 19/32` on
**each** mirror), the four computation-kind costs (each scoped), Lemma R,
the raw-sum threshold, and the open-set honesty. Several justifications
do not survive as written and are repaired below (R-B1-R-B8); **no
repair changes a headline bound**:

- **R-B1 (ln L bound, Section 4.1).** The parenthetical "ln L <= 42" at
  `L = 10^14 C_s` is false for `C_s` up to `10^13`: it would need
  `32.3 + 30 <= 42`. The true bound is `< 63` for `C_s <= 10^13` (and
  the boundary inequality holds exactly for `ln L <= 185`). The
  conclusion ((G) at `M = ceil(log2 L)` for `L >= 10^14 C_s`) is
  unchanged for the corrected bound.
- **R-B2 (raw sums, Section 4.2).** The per-lag constant
  `L y0^3 + 9 y0^2 d0` cancels between two classes only when they have
  equal size. For raw sums and unequal sizes the claimed mean bounds
  fail; at `L >= 222153` the uncancelled term alone exceeds the claimed
  envelope. Repair: restrict the raw-sum comparison to equal-size
  classes (or subtract the constant).
- **R-B3 (word-packed size condition, Sections 5.2-5.3 and Lemma R).**
  At `n = n0` the word is `w = Theta(log L)` bits and the advertised class
  size is `s = Theta(log L)`, which is **not** `O(w/(1+log w))` for any
  fixed constant. In the note's own model (unit-cost popcount) the
  correct condition is `s = O(w)`; the `O(w/(1+log w))` form is the
  correct one only when popcount costs `O(log w)`.
- **R-B4 (`(BUD)`, Section 5.3).** `n0 = ceil(...)` contributes a factor
  `4/3`: `m <= (4/3) C_W C_s (3+ln L) M`, not `C_W C_s (3+ln L) M`.
- **R-B5 (Section 2).** "`b_min >= b_max/2` (as `b_max >= 1`)" needs
  `b_max >= 2`; at `M = L-1` one has `b_min = 0`, `b_max = 1`. Under (G)
  this is immaterial.
- **R-B6 (Section 4.2 wording).** "no obstruction is possible there"
  should read "the pairwise bound cannot obstruct there": `(R) >= 1`
  makes the bound vacuous, it does not show the argmax is easy.
- **R-B7 (status wording).** The header's "no kind computes `M(L)` class
  sums in `O(nL)`" is a statement about kinds (i)-(iv) only (as
  Section 5.2 says); it should say so.
- **R-B8 (the note's verifier).** Two `[ok]` lines are vacuous: `[V]`
  "`L >= 4` for `(L-2) >= L/2`" only checks `10^14-2 >= 1`, and
  `[C] M=2: b_max < L-6009 (M>=3)` prints `[ok]` for a skipped check.

No general word-RAM lower bound is claimed by the audited note or by
this audit. `R_rem ∪ N_rem` remains open; milestone 2 is not achieved.

Companion finite verifier (this audit's own, independent):
[verify_506_x10_cand3_r1_growing_audit.py](verify_506_x10_cand3_r1_growing_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness). It
recomputes the channel constants from `eps = 1/20`, re-derives the mean
formula by exhaustive read enumeration at `L = 5, 6`, recounts the
variance lemma's monomials exhaustively at `L = 60, 100, 101`, and checks
the arithmetic of R-B1-R-B4 exactly. 173 checks.

## 0. Verdict summary

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem G: statement, imported lemmas at audited scopes, Berry-Esseen, step-by-step proof | PASS (§2) |
| 2 | Every constant, independently recomputed | PASS with repair (R-B1; §3) |
| 3 | "Exact normalized class sums given free" strengthens the estimator | PASS (§4) |
| 4 | Word-RAM costs of kinds (i)-(iv); scope of "no kind computes `omega(1)` sums in `O(nL)`" | PASS with repair (R-B3, R-B7; §5) |
| 5 | Lemma R (statement, proof, applicability, constants) | PASS with repair (R-B3; §6) |
| 6 | Raw-sum variant | PASS with repair (R-B2; §7) |
| 7 | Status honesty: class obstruction, not a general lower bound; what stays open | PASS with repair (R-B6, R-B7; §8) |
| 8 | Partition and ceiling arithmetic | PASS with repair (R-B4, R-B5; §9) |
| 9 | The note's own finite verifier | PASS with repair (R-B8; §10) |

**Merge recommendation:** merge the growing-class note (at `ea8280f4`,
via this branch) into `optimal-noisy` after applying R-B1-R-B8. Theorem G
and every headline conclusion are unchanged.

## 1. Imports and interface (Item 1: PASS)

Checked against the audited
[x10-cand3-r1-506.md](x10-cand3-r1-506.md) and
[x10-cand3-r1-audit-506.md](x10-cand3-r1-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) §1/§1.2/§3.2,
[x10-cand3-remainder-506.md](x10-cand3-remainder-506.md) §0 and
[x10-cand3rest-506.md](x10-cand3rest-506.md) §4.

- (I-P), (I-NUP), (I-C3), (I-REM), (I-R1) are the same imports at the
  same (repaired) scopes as the audited `R1` note. The audited note
  honestly carries the "repaired, not re-audited since" caveats for
  (I-C3)/(I-REM).
- `R1` in the audited note is exactly the remainder's `R1`: primitive
  `A`-else three-`C` words, `L > L1`, cyclic gaps `(x,a,L-x-a)` with
  `1 <= x <= B0`, `B0 < a, L-x-a < L-B0`, `Pk = {x}`. The mirrors
  `S = (9,3000,L-3009)`, `S' = (9,L-3009,3000)` satisfy these for
  `L > 6009` (`9 <= B0`, `3000, L-3009 in (B0, L-B0)`), are primitive
  (`A`-else with pairwise distinct gaps), and lie in `C_506` (primitive at
  `h = L` gives a singleton own-length fibre: the `L`-spectrum is the
  multiset of rotations, which determines the rotation class).
- Definition P: `(P-complete)` requires, for every `S in H_q`, `B >= |S|`,
  `u >= 3`, `n >= N_q(B,L,u)` with `N_q <= c_q N*`, success
  `>= 1 - 2^-u`. Failure at `B = L`, `u = 3`, one `n >= N_q` refutes it.
  At `u = 3`, `(I-NUP)` gives `N* <= 15000 L(3+lnL)`, so
  `n0 >= N_q` for `C_s = max(1, 15000 c_q)`.
- The word-RAM model is the note's Section 0 model (words of
  `Theta(log(nL))` bits), plus the explicitly stated bit-operation
  strengthening in Section 5.2.
- Berry-Esseen (S1) with constant `1` is a safe weakening of the sharp
  constant; the note states the independent (non-identically
  distributed) form and uses the iid form, which is its special case.
  The reads are iid, so no non-identical-distribution issue arises in
  Theorem G. (Lemma R does not use Berry-Esseen; it uses Markov on the
  fourth moment.)

One inherited precision point (not a defect of this note): `(P-complete)`
asks for a verified certificate for a rotation of `S`, while Theorem G
bounds the probability of outputting the spike lag `a0`. Under the
convention of the audited `R1` note (the returned certificate is the
anchored candidate `g_a`, which is a rotation of `S` iff `a = a0`, by
`N_3(a) = 1` iff `a = a0`), the two events coincide; the note inherits
this convention.

## 2. Theorem G step by step (Item 1: PASS)

**Statement.** For `C_s, C_W >= 1`, `M = M(L) >= 2`,
`L >= max{2*10^11, 12021}` and `b_max >= (G)`, every `GROW(M,C_W)`
estimator succeeds on each mirror with probability at most `19/32`.

**The class.** Stage 1 computes the exact normalized class sums by any
method; it selects an argmax class `J*`; stage 2 outputs a lag in `J*`
with any computation and total work `<= C_W nL`. The proof uses only
the argmax property and the output-in-class property, never the method
of stage 1, so it applies to every member (Section 4).

**Setup.** `J` contains `a0 = 3000`, `J'` contains `c0 = L-3009`,
`D_r = S_J^{(r)}/b_J - S_{J'}^{(r)}/b_{J'}`, `Dbar` its average over
`n0` iid reads, `mu = E D_r`, `sigma_bar^2 = Var(Dbar)`. Under (G),
`b_max <= (L-2)/M + 1 <= (L-2)/2 + 1 = L/2` and `L/2 < L - 6009` for
`L > 12018`; a class containing both lags contains the `L - 6009`
elements of `A_9` between them, so `J != J'`. Every lag of `A_9` has
distinct offsets `{0,9,9+a}` (`a != 0`, `a != L-9`, `L > 9`), so (I-C3)
Lemma 4.1 applies literally. Checked at `L = 12021 = min` in verifier
[G]/[C].

**Mean bounds (imported, uniform in `M`).** Per lag,
`E[F_a] = common + y0 d0^2 P(a) + d0^3 N_3(a)`, `P(a) <= 6`
(Corollary 4.2, primitive `A`-else mirrors), `N_3(a0) = 1`,
`N_3(a) = 0` for `a != a0`. Summing over a class and normalizing,
the `N_pair(9)` part of `P(a)` gives exactly `N_pair(9)` in both
`E[S_J]/b_J` and `E[S_J']/b_J'`, so it cancels exactly (the note mentions
a residual `|b_J - b_J'| <= 1`; the exact cancellation is even cleaner,
and the residual version is also absorbed). With
`pairsum_J = sum_{a in J}[N_pair(a) + N_pair(9+a)] <= 6 + 9 = 15`:
under `S`, `mu = y0d0^2(pairsum_J/b_J - pairsum_{J'}/b_{J'}) + d0^3/b_J`
satisfies
`mu >= d0^3/b_max - 30 y0 d0^2/b_max = (82/225)/b_max >= 1/(4b_max)`
(`1/b_J' <= 2/b_max`, `d0^3 >= 4/5`, `30y0d0^2 = 98/225`) and
`mu <= (d0^3 + 15y0d0^2)/b_J <= 2/b_min <= 4/b_max`
(`d0^3+15y0d0^2 = 3479/3375 <= 2`, `b_max <= 2b_min`). Under `S'` the
sign is reversed. This is uniform in `M`: only `b_min, b_max` enter.
PASS.

**Variance and third moment (imported).** Lemma 4.1 needs `b_min >= 4`,
`b_min >= b_max/2` (both hold under (G)) and gives
`Var(D_r) >= L/(524288 b_max)`, hence
`sigma_bar^2 >= L/(524288 b_max n0)`. Lemma 4.2 gives
`E|D_r - ED_r|^3 <= 20000 Var(D_r)^{3/2}`. I re-derived both uses: the
degree-3 monomial count (`b_J L - 2L` non-progression triples, each with
`|c| >= 1/b_max` and `prod v_i >= 64^{-3}`) and the hypercontractivity
induction with the moment bounds `m3^2 <= (31/4)^2`, `m4 <= 59` at both
`p in {1/60, 19/20}`; verifier [A]/[V] recompute them. PASS.

**Ratio.** `mu/sigma_bar <= (4/b_max) sqrt(524288 b_max n0/L)
= 4 sqrt(524288 n0/(L b_max)) =: (R)`. With
`n0 <= (4/3) C_s L(3+lnL)`,
`(R)^2 <= (16*524288*4/3) C_s(3+lnL)/b_max`, and `(R) <= 1/8` iff
`b_max >= (4/3)*1024*524288 C_s(3+lnL) = (715827882 + 2/3) C_s(3+lnL)`,
implied by (G). Verifier [G] checks `64*16*524288*4/3 = 715827882+2/3
<= 715827883` exactly. PASS.

**Berry-Esseen.** `n0 >= 3L >= 6*10^11 >= 640000^2` at
`L >= 2*10^11`; with Lemma 4.2 the iid Berry-Esseen error is at most
`20000/sqrt(n0) <= 20000/640000 = 1/32` (`20000*32 = 640000` exactly).
Verifier [G]. PASS.

**Conclusion.** `Phi(-1/8) >= 7/16` gives
`Pr_S[Dbar < 0] >= Phi(-1/8) - 1/32 >= 13/32` (left limit, so the atom
at `-mu/sigma_bar` is harmless). Success implies `J* = J` (since `a0`
lies only in `J`), hence `Dbar >= 0`; so `Pr[success] <= 19/32 < 7/8`.
The mirror is identical with `J, J'` exchanged. There is no gap in the
case distinction, in the tie-breaking (the proof covers any tie-break),
or in the positivity of `mu` under `S`. PASS.

I looked for a counterexample configuration: `J = J'` is excluded by
`b_max < L - 6009`; `b_J`, `b_J'` differ by at most one, so the mean
bounds cannot flip sign; the estimator cannot see the truth, and the
proof only needs the two specific classes. I found none.

## 3. Constants (Item 2: PASS with repair R-B1)

All values recomputed exactly (verifier [A], [G], [B]):

`d0 = 14/15`, `d0^3 = 2744/3375`, `6y0d0^2 = 98/1125`,
`15y0d0^2 = 49/225`, `d0^3 - 6y0d0^2 = 98/135`,
`d0^3 + 6y0d0^2 = 3038/3375`, `d0^3 + 15y0d0^2 = 3479/3375 <= 2`,
`82/225 >= 1/4`, `59/3600 >= 1/64`.
`16*524288 = 8388608`, `1024*524288 = 536870912 = 2^29`,
`(4/3)*536870912 = 715827882 + 2/3 < 715827883`.
`640000^2 = 409600000000`, `20000*32 = 640000`,
`3*2*10^11 >= 640000^2`.
`Phi(-1/8) - 1/32 >= 7/16 - 1/32 = 13/32`, `1 - 13/32 = 19/32 < 7/8`.
`8*531444*2000^2 = 17006208000000`,
`(98/135)^4 = 92236816/332150625`; the `(R2)` instance at
`C_s = 10^6`, `ln L = 100`, `s = 145` holds:
`10^12*103^2 >= 144*17006208000000/(92236816/332150625)`.
`(3479/3375)^2*524288*4/3 <= 862^2` and
`64*524288*(3479/3375)^2*4/3 > 47537714`.
`9^6 = 531441`, `27^3 = 19683 <= 20000`, `31^2 <= 4*12*22`.

**R-B1 (repair).** Section 4.1 checks the boundary at `L = 10^14 C_s`
with `ln L <= 42`, justified by "`ln C_s <= 30` for `C_s <= 10^13` and
`ln(10^14) <= 32.3`". But `32.3 + 30 > 62`, so `ln L <= 42` is false
throughout that range. The verifier's `[V]` boundary check only tests
`C_s = 1` (`lnL = 42` as a rational input), so it does not catch this.
The conclusion is nevertheless true with room to spare, and my verifier
checks it exactly:

- at `T = ln L = 63`: `10^14 >= 4*63*66*715827883` and
  `1/(8*63) >= 715827883/10^14` (boundary and monotonicity margin);
- the exact boundary inequality `10^14 >= 4T(3+T)715827883` holds at
  `T = 185` and fails at `T = 186`, so it holds for every `T <= 185`;
- `ln(10^27) > 42`: `e^42 < (11/4)^42 < 10^27` (exact integers), so at
  `L = 10^27 = 10^14 * 10^13` the note's `42` is genuinely too small;
- `ln(10^27) < 63`: `e > 1359/500`, `(1359/500)^3 > 20`,
  `20^21 > 10^27`, hence `e^63 > 10^27`.

Exact repair: replace `42` by `63` (or by `T` with `T <= 185`) in the
Section 4.1 boundary check and in the monotonicity margin, and in the
verifier's `[V]` block. The claim
"`M = ceil(log2 L)` is obstructed for `L >= 10^14 C_s`" then holds for
`ln(10^14 C_s) <= 185`, in particular for all `C_s <= 10^13`; for larger
`C_s` the threshold is the larger root of `L = 4T(3+T)715827883 C_s`,
`T = ln L` (the argument itself is monotone, only the starting point
moves).

## 4. Free exact class sums strengthen the estimator (Item 3: PASS)

`GROW` gives stage 1 for free in the *proof* (the obstruction never uses
how the sums are obtained) and constrains only the final output rule
(argmax class, lag inside it) and the total work. Hence:

- every estimator that computes the sums by any method whatsoever
  (prefix scans, FFT, sparse enumeration, word packing, a hypothetical new
  kind, adaptive or data-dependent methods within the partition) is a
  member, and is obstructed;
- the obstruction does not depend on the computation model of stage 1;
- giving the sums for free can only enlarge the class relative to any
  fixed computation kind, so the theorem is the strongest form of the
  `BLOCK_M` statistical obstruction at growing `M`.

This is genuinely a strengthening, not a straw man. PASS.

## 5. Word-RAM costs of kinds (i)-(iv) (Item 4: PASS with repair R-B3/R-B7)

- (i) per-class window/prefix scan: `Theta(M n L)`. Each class's window
  sums cost `Theta(L)` per read (every position influences the class
  sum), so `Theta(M L)` per read. Matches the audited `R1` note §0.2.
- (ii) per-read radix-2 FFT plus class summation: `Theta(n L log L)`
  (`M <= L` makes the summation negligible). Matches the audited source.
- (iii) sparse pair enumeration `A_r x C_r`: `Theta(n L^2)` worst case
  (all-`C` read). Matches Theorem X.
- (iv) word-packed: `O((1+|D|) n L/w)` per lag set `D` per read, by
  `v = u AND (u >> 9)`, `F_a = popcount(v AND (u >> (9+a)))`. Correct: the
  `i`-th bit of `v AND (u >> (9+a))` is `u_i u_{i+9} u_{i+9+a}`. For all
  `L` lags, `Theta(n L^2/w)`.

No cost is overstated in the direction of being too pessimistic for the
named kinds; (i)-(iii) are the audited source's costs and (iv) is the
cost of the displayed algorithm. Strictly, `Theta(n L^2/w)` for (iv) is
an upper bound for the named algorithm (each lag does `Theta(L/w)` work);
no matching lower bound over all bit-parallel schemes is claimed, and
the open list correctly keeps a hypothetical new kind open.

**R-B3 (repair).** The advertised refinement at class size
`Theta(log L)` needs `|D| = O(w)`, not `O(w/(1+log w))`: at `n = n0`,
`w = Theta(log L)` and `s = Theta(log L)`, so `s` is larger than
`c w/(1+log w)` by a factor `Theta(log log L)` for every fixed `c`.
Exact: at `w = 2s`, `w/(1+log2 w) <= 2s/(1+m)` with
`m = floor(log2(2s))`, and for every `c >= 1` with `s = 2^{2c}`,
`c*2s/(1+m) = 2cs/(2c+2) < s` (verifier [W]). Since `w/(1+log w)` is
increasing in `w` and `w >= log2(3L^2) > 2 log2 L`, this covers every
admissible `w`. In the note's stated model popcount is a primitive, so
per lag the cost is `O(L/w)` and `s = O(w)` gives `O(L)` per read; the
`O(w/(1+log w))` form is exactly right when popcount costs `O(log w)`.
Repair: state the sufficient condition as `|D| = O(w)` in the
primitive-popcount model (`O(w/(1+log w))` otherwise), and use
`s <= c w` in Lemma R.

**R-B7 (scope).** "No kind computes `M(L)` class sums in `O(nL)`" is
asserted for kinds (i)-(iv) only (Section 5.2 says "no kind (i)-(iv)").
The status header and Section 0.3 should carry the same qualifier; the
open list (Section 0.4 item 2) correctly keeps any other kind open.
Section 5.2's claim itself is correct: for `M = omega(1)` the four kinds
exceed `O(nL)` by the unbounded factors `M`, `log L`, `L`, `L/w`.

## 6. Lemma R (Item 5: PASS with repair R-B3)

The proof is correct: for `a in J`, `a != a0`,
`E D_a = d0^3 + y0d0^2(P(a0) - P(a)) >= d0^3 - 6y0d0^2 = Delta = 98/135`;
per read `E|X-EX|^4 <= 9^6 Var(X)^2` (Lemma HC, `k = 3`) with
`Var(X) <= 2000L` ((I-VAR) twice), so over `n0` reads
`E|Dbar_a - EDbar_a|^4 <= 531444 (2000L)^2/n0^2` (the exact iid
fourth-moment bound `m4/n^3 + 3(n-1)sigma^4/n^3` is at most
`531444 sigma^4/n^2`); Markov at `Delta`, union over `s-1` competitors,
`(R2)`. Ties are covered. The `(R2)` arithmetic is exact (verifier [H]
here and in the note's verifier).

Applicability: as in R-B3, the hypothesis `s <= c w/(1+log w)` is not met
at `s = Theta(log L)`; with `s <= c w` the refinement is `O(nL)` per read
in the stated model, and `(R2)` is what it is. The lemma is a genuine
positive result for the *last* step (given a correct winning class); it
does not by itself make the full route work, which the note says
explicitly. The 7/8 bound is for the argmax of `Fbar` over `J`, not for
the whole estimator (the class-argmax step is open), and the note says so.

## 7. Raw-sum variant (Item 6: PASS with repair R-B2)

Given `b_J = b_J'`, the paragraph is correct: the spike mean term is
`d0^3` (not `d0^3/b_J`), the pair term is at most `15 y0 d0^2`, the
variance lower bound drops the `1/b` normalization to
`b_min L (1/64)^3 >= b_max L/524288`, and
`mu/sigma_bar <= (3479/3375) sqrt(524288 n0/(b_max L)) <= 862
sqrt(C_s(3+lnL)/b_max)`, which is `<= 1/8` for
`b_max >= 64*524288*(3479/3375)^2*(4/3) C_s(3+lnL) > 47537714 C_s(3+lnL)`.
Verifier [R] recomputes the constants.

**R-B2 (repair).** For raw sums the per-lag constant
`common = L y0^3 + 9 y0^2 d0 = L/216000 + 7/3000` is multiplied by the
class size. If `b_J != b_J'`, `E[S_J - S_J']` contains
`(b_J - b_J') common`. Exact: `common(L) = 3479/3375` exactly at
`L = 222152` and exceeds it for every `L >= 222153` (verifier [R]);
Theorem G's range has `L >= 2*10^11`. Hence for `b_J > b_J'` the claimed
upper bound `mu <= d0^3 + 15y0d0^2` fails, and for `b_J < b_J'` the
claimed mean excess `>= 98/135` fails (in that case `mu` is large
negative, which actually makes `Pr[Dbar < 0]` larger, but the displayed
inequalities are not what is proved). Repair: add "for equal-size
classes `b_J = b_J'`" (e.g. when `M` divides `L-2`, or by restricting the
raw-sum argmax to classes of equal size), or compare the centred raw
sums `S_J - b_J (L y0^3 + 9 y0^2 d0)`. The status sentence "neither the
raw nor the normalized form is settled at class size `Theta(log L)`"
remains true.

## 8. Status honesty and open set (Item 7: PASS with repair R-B6/R-B7)

The note claims no general lower bound, no completeness on
`R1`/`R0`/`N_rem`, no milestone completion, and it scopes the
computation-kind statement. `R_rem ∪ N_rem` matches remainder
Theorem 6.2 verbatim. The open subcases it lists are the right ones:
the argmax at `b_max < (G)` (in particular class size `Theta(log L)`),
a new `O(nL)` computation kind, stage-2 rules outside exact refinement
and word packing, `B > L`, `R0`, `N_rem`.

**R-B6 (wording).** Section 4.2: "no obstruction is possible there" for
`b_max <= 8388608 C_s lnL`. What is proved is `(R)^2 >= 1`, i.e. the
pairwise upper bound is vacuous; the actual ratio could still be small
(no variance upper bound is proved). Repair: "the pairwise bound cannot
obstruct there".

**R-B7 (wording).** See Section 5.

One more precision point: Theorem G's final sentence "no such estimator
is `(P-complete)` ... for every pair `(C_s, C_W)`" is precise only for
the `C_s` at which (G) holds; the refutation needs `C_s >= 15000 c_q` to
place `n0` at or above `N_q`. Since (G) is an explicit hypothesis for the
chosen `C_s`, the theorem is honest; the corollary should say "for every
`(C_s, C_W)` with (G)". Not a mathematical defect.

## 9. Partition and ceiling arithmetic (Item 8: PASS with repair R-B4/R-B5)

- `b_max = ceil((L-2)/M) <= (L-2)/M + 1`, `b_min = floor((L-2)/M)`.
- `(G)` implies `b_max >= 5`, hence `b_min >= 4`.
- `b_min >= b_max - 1` always; `b_min >= b_max/2` for `b_max >= 2`.

**R-B5.** At `M = L-1`: `b_min = 0`, `b_max = 1`, so
`b_min >= b_max/2` is false when `b_max = 1` (verifier [D]). The text
"(as `b_max >= 1`)" should read "(for `b_max >= 2`; under (G) `b_max` is
huge)". Immaterial under (G).

**R-B4.** `(BUD)`: `m <= C_W n0/s = C_W (n0/L) M <= (4/3) C_W C_s
(3+lnL) M` by the ceiling bound `ceil(z) <= 4z/3` (`z >= 6`), not
`C_W C_s (3+lnL) M`. Also `s = b_J` is `floor` or `ceil` of `(L-2)/M`,
not exactly `L/M`; this only changes lower-order terms. Verifier [W].

The ceiling bound itself is checked on a finite sweep
(`ceil(z) <= 4z/3` for `6 <= z <= 40`).

## 10. The note's finite verifier (Item 9: PASS with repair R-B8)

`python3 docs/research/verify_506_x10_cand3_r1_growing.py` passes in the
audited version (56 checks, matching its recorded output) and, after
R-B8, in the repaired version (55 checks). It is exact
(integers/Fraction only). Two `[ok]` lines of the audited version were
vacuous:

- `[V]`: `ok(Fraction(10**14 - 2, 1) / 1 >= 1, "[V] L >= 4 for (L-2) >= L/2")`
  checked only `10^14 - 2 >= 1`. (The next line does check
  `(L-2)/2 >= L/4`, which is equivalent to `(L-2) >= L/2`.)
- `[C]`: for `M = 2` the expression `max(sizes) < L - 6009 if M >= 3 else True`
  is `True`, yet it printed `[ok] ... b_max < L-6009 (M>=3)`. At
  `L = 10000`, `M = 2`, `b_max = 4999 > 3991` indeed fails, which is
  consistent with the theorem's `L > 12018` requirement.

R-B8 replaces the first by the real inequality and the second by an
explicit `M >= 3` guard plus the valid `L = 12021`, `M = 2` instance
(also checked in my verifier [C]). Both were cosmetic; no decision
depended on them.

## 11. Repairs (exact)

Applied to `docs/research/x10-cand3-r1-growing-506.md` and its verifier
as separate signed commits after this audit commit.

- **R-B1.** Section 4.1: replace "with `ln L <= 42` (as `ln C_s <= 30`
  for `C_s <= 10^13` and `ln(10^14) <= 32.3 <= 14*3`; ...)" by "with
  `ln L <= 63` (as `ln(10^14 C_s) <= 32.24 + 30 < 63` for
  `C_s <= 10^13`; the exact boundary inequality holds for
  `ln L <= 185`; ...)". The note's verifier `[V]` boundary instance
  keeps `lnL = 42`; the `63` and `185` checks are in the audit verifier.
- **R-B2.** Section 4.2: "If the classes are compared by their raw sums
  `S_J`" -> "If the classes are compared by their raw sums `S_J` and have
  equal size `b_J = b_J'` (otherwise the per-lag constant
  `L y0^3 + 9 y0^2 d0` does not cancel)".
- **R-B3.** Section 5.2: "In particular `O(nL)` for
  `|D| = O(w/(1+log w))`" -> "... for `|D| = O(w)` in the stated model
  (unit-cost popcount), and `O(w/(1+log w))` if popcount costs
  `O(log w)`". Section 5.3 and Lemma R: `s <= c w/(1+log w)` ->
  `s <= c w`.
- **R-B4.** Section 5.3: `m <= C_W n0/s = C_W C_s (3+lnL) M` ->
  `m <= C_W n0/s <= (4/3) C_W C_s (3+lnL) M` (up to the `s` rounding).
- **R-B5.** Section 2: "`b_min >= b_max/2` (as `b_max >= 1`)" ->
  "(for `b_max >= 2`; under (G) `b_max` is huge)".
- **R-B6.** Section 4.2: "no obstruction is possible there" ->
  "the pairwise bound cannot obstruct there".
- **R-B7.** Status header: "no kind computes `M(L)` class sums in
  `O(nL)`" -> "no kind (i)-(iv) computes ...".
- **R-B8.** Note verifier: `[V]` replace the vacuous check by
  `(10**14 - 2) >= 10**14 // 2`; `[C]` for `M = 2` either print a skipped
  message or add the instance `L = 12021` where `b_max < L - 6009` holds.

## 12. Ledger

- **Question.** Independent audit, before merge into `optimal-noisy`, of
  the growing-class `R1` note (`x10-cand3-r1-growing-506.md` at
  `ea8280f4`, #506 milestone 2, exactly `eps = 1/20`): does Theorem G
  extend the audited `BLOCK_M` obstruction to `M = M(L)` classes with
  `b_max >= 715827883 C_s(3+lnL)`, are the computation-kind costs and
  the word-packed Lemma R right, is the raw-sum variant right, and is the
  status honest?
- **Result.** Theorem G PASS: `<= 19/32` on each mirror, with the
  imported Lemmas 4.1-4.2, HC and mean bounds at their audited scopes and
  Berry-Esseen constant `1` valid for the iid read average. "Exact
  normalized sums free" is a genuine strengthening. Computation-kind
  costs (i)-(iv) are correct as costs of the named kinds (scoped).
  Eight justification-level repairs (R-B1-R-B8): ln `L` bound `42 -> 63`
  (exact boundary `T <= 185`); raw-sum comparison needs equal class
  sizes; word-packed refinement at `Theta(log L)` needs `s = O(w)`, not
  `O(w/(1+log w))`; `(BUD)` factor `4/3`; `b_min >= b_max/2` needs
  `b_max >= 2`; two wording overstatements; two vacuous verifier lines.
  No headline bound, threshold or open-set statement changes.
- **Epistemic class.** Independent audit note; Theorem G is re-derived
  here from the audited imports at their scopes plus Berry-Esseen with
  constant `1`; finite verifier evidence (173 exact checks) for the
  listed constants and instances only; repairs applied as separate
  signed commits after this audit; no kernel check; no milestone
  completion.
- **Assumptions.** The #506 scope lock (exactly `eps = 1/20`;
  primitive singleton-fibre truths; branching; `n` iid uniform-start
  oriented reads; estimator blind to `h`/`B`; `N_A <= C N*` uniformly in
  `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`);
  Definition P/V and `N*` as in composition3; the word-RAM model as
  stated in the audited note, including its bit-operation strengthening
  for kind (iv).
- **Evidence.** Sections 1-10 above; the audit verifier
  `verify_506_x10_cand3_r1_growing_audit.py` (173 exact checks,
  integers/Fraction only; mean formula by exhaustive read enumeration at
  `L = 5, 6`; variance monomial count exhaustive at `L = 60, 100, 101`);
  the audited note's own verifier re-run (55 checks after R-B8, passing); other
  research verifiers run on the branch; `scripts/check-research-docs.py`
  passes.
- **Failed approaches (in this audit).** Attempts to break Theorem G
  failed: `J = J'` is excluded by `b_max < L - 6009`; the mean bounds are
  uniform in `M` because only `b_min, b_max` enter; the BE application is
  the iid form. Three candidate defects were confirmed: the `ln L <= 42`
  justification (R-B1; exact counterexample `L = 10^27`), the raw-sum
  common term (R-B2; exact threshold `L = 222152`), and the
  `w/(1+log w)` versus `Theta(log L)` mismatch (R-B3; exact at
  `w = 2s`). The vacuity and header wording (R-B6/R-B7) and the verifier
  lines (R-B8) are cosmetic.
- **Recommended next packet.** Merge the repaired growing-class note into
  `optimal-noisy`. Next research: the argmax over many classes at class
  size `Theta(log L)` (a maximum over correlated class sums; the
  pairwise bound is vacuous), a new `O(nL)` computation kind for
  `M(L) = omega(1)` class sums, or a delimited word-RAM lower bound
  separating `O(nL)` from `O(nL log L)` for the anchored profile.
- **Branch and commit.** `research/506-s50-r1caudit-20261213`, based on
  `origin/research/506-s50-r1c-20261213` at `ea8280f4`; audit commit
  signed (Otto Jung, GPG `-S`, co-authored-by the managed agent
  identity), repairs as separate signed commits; pushed to origin
  (verified with `git ls-remote`); no merge into `main`; no GitHub post.
