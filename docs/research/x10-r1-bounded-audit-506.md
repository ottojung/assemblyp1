# Independent audit of the bounded-class `R1` note before merge into `optimal-noisy` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit**, session 50, 2026-12-13, branch
`research/506-s50-r1boundedaudit-20261213`, based on
`origin/research/506-s50-r1bounded-20261213` at `5e8e9c79` (unaudited),
with `origin/optimal-noisy` at `5b37c62c` merged in first. The audited
packet is [x10-r1-bounded-506.md](x10-r1-bounded-506.md) with verifier
[verify_506_x10_r1_bounded.py](verify_506_x10_r1_bounded.py).
**This audit wrote none of it.**

Headline: the three-way settlement survives independent checking. The
main statements are not refuted by this audit:

- **Theorem B-stat** (`u = 3`, fixed `b`, free exact class sums, anchor
  `x = 9` gratis): every anchor-9 `R1` (`3C`) truth succeeds with
  probability `>= 7/8` at `C_s = 10^7 b^2`, so no such truth needs a
  growing class size and Theorem T is sharp in `b` at that budget.
- **Theorem B-comp**: the four named computation kinds are over budget
  at every fixed `b`; this is a method-class statement, not a general
  lower bound.
- **Theorem AS**: the new `ANCHOR-POS(tau,K)` design succeeds with
  probability at most `95/144` (`19/32` at `K = 1`) on each mirror.
- **Theorem REG**: `A^{h-1}C` at `h = L+1` has BA6 ambiguity order `h`,
  is outside `W_R1`, and is covered at the `h`-correct level by
  `MARK9`.

Eight repairs are recorded and applied as signed commits (Section 14);
none changes a headline constant or a bound. In particular the
pairwise-distinct hypothesis of Theorem B-stat is unused (R-B1), the
`L0_AS` display needs the `10K` term (R-B2), and the scaled census counts
pointed presentations, not rotation classes (R-B3). No gap-map leaf
changes status: O3 stays **OPEN** (Section 11). No `(P-sound)`
certificate for a bounded branch is proved, the general-`u` tail stays
open, and milestone 2 is not achieved. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered.

Companion finite verifier (this audit's own, independent):
[verify_506_x10_r1_bounded_audit.py](verify_506_x10_r1_bounded_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness; exhaustive
or deterministic checks labelled finite evidence for the listed
instances only).

Labels used below: **proved here** (in this audit), **imported audited**
(from a named merged note with an independent audit), **standard**
(named external theorem), **checked** (exact finite computation in the
companion verifier), **open**.

## 0. Verdict summary

| # | Packet item | Verdict |
|---|---|---|
| 1 | Quantifiers and scope: slice `B = L`, `u = 3`, anchor `x = 9` gratis, free sums | PASS (honest; limitations stated in the note) |
| 2 | Explicit statement that no `R1` truth needs growing class size; Theorem T sharp in `b` | PASS with repair R-B1 (unused hypothesis removed) and R-B8 (budget qualification) |
| 3 | Theorem B-comp: costs of kinds (i)-(iv), model, no general lower bound | PASS (scoped; the `Theta` costs are the named methods' costs) |
| 4 | Theorem AS: `ANCHOR-POS` refuted on the mirrors, `95/144` and `19/32` | PASS with repair R-B2 (`L0_AS` needs `7010+10K`) |
| 5 | Theorem REG: ambiguity order `h`, outside `W_R1`, covered by `MARK9` | PASS with minor repair R-B7 (`Q >= 1`) |
| 6 | No `(P-sound)` certificate for a bounded branch | PASS |
| 7 | General-`u` tail open | PASS |
| 8 | The uncovered set in note §0.5 is exact | PASS with repair R-B5 (growing-`b` class sums) |
| 9 | Census | PASS with repair R-B3 (`15576 = 3 x 5192`) |
| 10 | Epistemic labels | PASS with repairs R-B3, R-B4, R-B6, R-B8 |
| 11 | Which gap-map leaves change status | none; O3 stays OPEN (Section 11) |
| 12 | Berry-Esseen, Borell-TIS, CCK: constants and two-sidedness | PASS (CCK's factor is a maximum `∨`, not a product; Section 12) |

## 1. Quantifiers and scope (item 1: PASS)

The note states its slice everywhere it matters: `B = L` (hence `h = L`),
`u = 3`, anchor `x = 9` gratis, exact normalized class sums free in
Theorem B-stat, and word-RAM with `w = Theta(log(nL))`. It says
explicitly that failure at `u = 3` refutes `(P-complete)` while success
there is not full `(P-complete)`, that anchor-gratis is a strengthening
for obstructions and a limitation for the positive theorem, and that
`B > L`, `general u` and `(P-sound)` remain open. The ledger repeats
these as assumptions. This is honest: the positive theorem is explicitly
weaker than a decoder (no computation, no certificate), and the
obstructions are explicitly only for the named classes.

Two overloadings are handled well: `R1` (regime) versus `R1` (`3C` word
family) is disambiguated in §0.0, and `h = L` is stated as the operating
slice. I checked that the remainder note's `R1` (the word class) indeed
does not require `h = L` ([x10-cand3-remainder-506.md](x10-cand3-remainder-506.md)
§0), so the `B = L` qualifier is necessary and the note does not silently
assume it. `B > L` (`h > L`) stays in the open set (Section 8).

The one scope phrase I would tighten is "sharp in `b`": Theorem T holds
for every fixed `C_s` with `b_max -> infinity`, while B-stat uses
`C_s = 10^7 b^2`, which grows with `b`. The sharpness is therefore at a
`b`-dependent budget, and the repair R-B8 adds exactly that qualifier.
At a fixed `C_s` and growing `b` no sharpness is claimed (and none is
proved).

## 2. Does any `R1` truth need a growing class size? (item 2)

The note's argument is the pair:

- B-stat: every fixed `b >= 1` succeeds statistically at `u = 3`
  (free sums, anchor gratis, exact refinement);
- the audited Theorem T corollary
  ([x10-r1-argmax-506.md](x10-r1-argmax-506.md), audited in
  [x10-r1-argmax-audit-506.md](x10-r1-argmax-audit-506.md)): every
  `b_max -> infinity` fails for exact-argmax `GROW` on each mirror.

Hence the set of truths "whose classes must grow with `L`" (bounded fails
but growing succeeds) is empty. That conclusion is correct given the two
halves. The halves themselves:

- The Theorem T corollary is as stated: it uses only
  `b_max -> infinity`, `b_max <= sqrt(L)/2`, `b_min >= 45` eventually and
  `log Q >= (ln L)/2`, and covers `b_max > sqrt(L)/2` by Theorem G.
- B-stat: I re-derived the proof (Section 2.1 of the note) and checked
  every inequality. The mechanism is sound: Lemma GAP gives a gap
  `>= (3/5)/b_max`, Lemma VB gives a per-read variance
  `>= (59/3600)^3 L/b_max^2`, the Gaussian maximum is controlled by
  Jensen plus Borell-TIS in standardised units, and CCK transfers with an
  error `<= 3/128`. The refinement union bound is `<= 1/16` at
  `C_s = 10^7 b^2`.

**Repair R-B1 (scope).** Theorem B-stat's statement restricted to
pairwise distinct gaps `a0 != c0`, but the proof never uses it:
`R1` is primitive `A`-else by definition; `a0 notin {9, L-18}` follows
from `a0, c0 > B0`; and (I-C3) Lemma 4.3 is stated for arbitrary gaps
(it proves `N_3(g) <= 1` and `N_3(g) = 1` iff `g` is a rotation of `S`
for any primitive `A`-else `S`). The hypothesis is removed and §2 now
says so. Finite evidence for the two key lemmas on symmetric-gap truths
(`a0 = c0`) is in verifier [C2b] (113 truths, `L = 12..40`, `b = 1..5`).

With R-B1 and R-B8, this item is PASS.

## 3. Theorem B-comp (item 3: PASS)

The costs are exactly the growing note's
([x10-cand3-r1-growing-506.md](x10-cand3-r1-growing-506.md) §5, audited):
kind (i) per-class scans `Theta(M n L)`, kind (ii) radix-2 FFT
`Theta(n L log L)`, kind (iii) sparse enumeration `Theta(n L^2)` worst
case, kind (iv) word-packed per-lag popcount `Theta(n L^2 / w)` for all
lags. At `M = ceil((L-2)/b) = Theta(L/b)` for fixed `b` these are
`Theta(nL^2/b)`, `Theta(nL log L)`, `Theta(nL^2)`, `Theta(nL^2/w)`, each
over `C_W n L` by an unbounded factor.

What model are they in? They are costs of the four **named methods** in
the word-RAM model with `w = Theta(log(nL))`, with unit-cost bitwise
operations and popcount for kind (iv) (the growing note states this
model strengthening; if popcount costs `O(log w)` every constant is
divided by `1+log w`). They are not lower bounds for all algorithms
computing the class sums. The bounded note says this repeatedly: "No
method outside kinds (i)-(iv) is ruled out", "no unknown-kind lower
bound claimed", "no general word-RAM lower bound is claimed". I found no
place where the note upgrades them to a general lower bound. The packet's
own phrasing ("cannot compute") is only about the named kinds.

One inherited qualification: the `Theta` for kinds (i) and (ii) is the
method's operation count as argued in the growing audit (each class's
window sums cost `Theta(L)` per read; the FFT kind costs
`Theta(L log L)` per read), while the `R1` note states the matching
`O(...)` upper bounds. That is the same scoping the growing note and its
audit use, and the bounded note inherits it; it is not a claim about all
algorithms. PASS.

## 4. Theorem AS (item 4)

**Recomputation.** The per-read vote difference is
`xi = 1_{y_t = y_{t+9} = C} (u_{t+9+a} - u_{t+9+a*})`, with
`E[X_r] = tau(E F_a - E F_{a*})/L` and
`E F_a - E F_{a*} in [-3038/3375, -98/135]` (imported signal interval).
`Var(X_r) >= tau E[Var(xi|Y)]` and
`E[Var(xi|Y)] = E[xi^2] - E[(E[xi|Y])^2] >= 1/216000` at
`L >= 864000000`, from the exact identities I rechecked:
`E[xi^2] = (E F_a + E F_{a*} - 2 E H)/L`,
`E[xi|Y] = (F_a - F_{a*})/L`, `E H <= L y0^4 + 12`, `E F >= L y0^3`.
The signal-to-noise ratio is `<= 1205 sqrt(tau C_s)/L^{1/4} <= 1/8`,
the iid Berry-Esseen error is `<= 2 sqrt(216000 tau/n0) <= 1/32`, hence
`P(D_a > 0) >= (1 - Phi(1/8)) - 1/32 = Phi(-1/8) - 1/32 >= 13/32`.

Markov over the `10K` lags of `A'`:
`P(success) <= 10K(19/32)/(9K+1) <= (19/32)(10/9) = 95/144`, and
`95/144 < 7/8` because `95*8 = 760 < 1008 = 7*144`. At `K = 1`:
`(10)(19/32)/10 = 19/32`. Both values are reproduced exactly
(verifier [V2]); `10K/(9K+1) <= 10/9` is checked for `K = 1..10000`.

**Repair R-B2 (threshold).** The display
`L0_AS(C_s,tau) := max{864000000, 9640^4 (tau C_s)^2}` does not depend on
`K`, but the proof uses `A' = {4000,...,4000+10K-1} subset A_9` and
`A' cap {a*, L-9} = empty`, which need `L > 7009+10K`. The repair adds
`7010+10K` to the maximum and renames it `L0_AS(C_s,tau,K)`. This is a
quantifier repair only; no constant in the success bound changes.

With R-B2: PASS.

## 5. Theorem REG (item 5)

The claims and my independent recomputation:

- `S_L = A^{h-1}C`, `h = L+1`, `L > 5`, lies in `C_506(L)` and in
  `R1reg = {L < h < 6L/5}`. The fibre proof is complete: the `h = L+1`
  length-`L` windows of `S_L` are `A^L` once and `A^j C A^{L-1-j}` for
  `j = 0..L-1`; a word `T` with the same multiset has an all-`A` window,
  hence a cyclic run of `L` `A`s; if `T` had two `C`s every length-`L`
  window (missing one position) would contain a `C`; so `T` has exactly
  one `C` and is a rotation. `L < L+1 < 6L/5` iff `L > 5`.
- `D_s(S_L) = 2` for every `s != 0`: a rotation moves the unique `C`,
  creating exactly the two mismatches. Checked for `L = 2..200`
  (verifier [C4]).
- **Ambiguity order exactly `h`.** BA6 ([regime-r1-cover-506.md](regime-r1-cover-506.md)
  §2.1, audited) asks for a subgroup `H0 <= Z_h` of order `<= Q <= 6`
  with `D_s >= 2k + 12(Q+1) a_h^{(Q)}` for `s notin H0`, `k = h-L = 1`,
  `a_h^{(Q)} = ceil(sqrt(A_Q h b_h)) >= 1` (`A_Q = 47..57`,
  `b_h = ceil(log2 h)`). The threshold is at least
  `2 + 12*2*1 = 26 > 2 = D_s`, so every `s != 0` must lie in `H0`, i.e.
  `H0 = Z_h`, of order `h`. Hence `S_L` fails BA6 for every `Q <= 6`.
  The computation is exact and reproduced (verifier [C6]).
- **Outside `W_R1`.** `WIN_R1` needs `L >= 400` and
  `Hamming(W_x,W_y) >= 2L/5 - 1` for all `x != y`; here
  `Hamming(W_0,W_s) <= D_s = 2 < 2L/5 - 1` for `L >= 400`, and `L < 400`
  is excluded by the `L >= 400` clause. Correct.
- **Covered by MARK9.** The pattern `CAA` on offsets `{0,1,2}` occurs
  exactly once (at the single `C`), span `2 <= 9L/10`. MARK9 is audited
  coverage at the `h`-correct level in the regime note. Correct.

**Minor repair R-B7.** BA6's `A_Q` is defined for `Q = 1..6`, so the
sentence "for every `Q >= 0`" is changed to `Q >= 1`. No numeric change.

The distinction the note draws is exactly right: REG shows the BA6 /
per-class design needs growing `Q` on this family; it does not show the
family is uncovered, because MARK9 covers it. PASS.

## 6. No `(P-sound)` certificate for a bounded branch (item 6: PASS)

The note says no `(P-sound)` certificate for a bounded-class branch is
proved, and lists:
- the imported slice `(P-sound)` of `out_c3ext` (Theorem C of the
  remainder note at `B = L`, `C0_ext = 1.2*10^26`) is a property of that
  branch's checks, not transferred to a `GROW` output;
- `Psi^sharp` is sound for length-`L` candidates at `C = 2^203` but
  complete only on the rigid `H_R1` slice; the mirrors are not in it. I
  checked the mirror obstruction directly: in `S = (9,3000,3009)` the
  9-mer `A^8C` occurs with multiplicity 3 at the vertex `A^8` (ends of
  the long and short `A`-runs), violating `R1mult`'s non-loop
  multiplicity `<= 1` ([x10-decoder-506.md](x10-decoder-506.md) §0);
- `B > L` soundness stays open.

This matches [psound-selfcheck-506.md](psound-selfcheck-506.md) and its audit. No overclaim.

## 7. General-`u` tail (item 7: PASS)

§3.5 is right: the CCK error is polynomial in `L` (`L^{-1/8}` times
polylogarithms) and cannot be made `<= 2^{-u}` for `u -> infinity` at
fixed `L` by enlarging `C_s`. The full-profile general-`u` statement is
imported (tournament argmax at `N_A(L,u)`), but computing the full
profile is kind (ii), `Theta(nL log L)`, not bounded `GROW` in `O(nL)`.
The general-`u` bounded-`GROW` tail is therefore open. Correct.

## 8. Is the uncovered set of note §0.5 exact? (item 8)

§0.5 rests on the remainder note's exact set
`R_rem u N_rem`, `R_rem = R1 u R0`
([x10-cand3-remainder-506.md](x10-cand3-remainder-506.md) Theorem 6.2,
imported audited, repaired), and lists the `R1` (`3C`) subcases this
note does not settle. Against the R1 note's own open list
([x10-cand3-r1-506.md](x10-cand3-r1-506.md) §0.3) and the adaptive note's
([x10-cand3-r1-next-506.md](x10-cand3-r1-next-506.md) §0.2):

- bounded `GROW` at `u = 3`, anchor 9, free sums, exact refinement: now
  settled statistically (B-stat, after R-B1);
- computation of the class sums outside kinds (i)-(iv): open, and it
  must stay open at **growing** class size too (route (c) in the R1 and
  next notes: Theorem T refutes only the argmax half there). The note
  said "the bounded class sums"; **repair R-B5** changes this to "the
  class sums (fixed or growing class size)".
- other `O(nL)` decoders outside the refuted classes (including
  sample-split first stages, data-dependent choices, stage-2 rules
  outside exact refinement): open, covered by item (1)'s second half;
- anchor localization `x != 9`: open (item 2; R1 allows `x != 9`);
- general `u >= 4`: open (item 3);
- `(P-sound)` (slice transfer and `B > L`): open (item 4);
- `R0`, `N_rem`: open (item 5);
- `X9'` on `R1reg \ W_R1`: open (item 6).

With R-B5 the list matches the sources. One wording caution: item (4)
mentions `B > L` under `(P-sound)`, while `(P-complete)` at `B > L` is
also untouched; it is included in item (1)'s broad decoder clause, but
the note could say so. I do not count that as a separate repair.

## 9. Census (item 9)

Independently enumerated `L = 12..48`, all triples `1 <= i < j <= L-1`
with distinct gaps: `15576` pointed presentations. Canonicalising each
`C`-set up to rotation gives `5192` classes, and `15576 = 3*5192`
exactly. The note's "15576 truths" counts each rotation class three
times (three choices of the distinguished start), which is a counting
error in a finite-evidence sentence, not in a proof. **Repair R-B3**
rewrites it as "15576 pointed presentations = 3 x 5192 rotation classes"
in §6.4 and in the source verifier's `[C3]` label (which now asserts the
exact numbers). The per-instance checks (`P(a) <= 6`, Lemma GAP) are
unaffected; my own census check reproduces them for `L = 12..30`
(3354 pointed truths, Section 13).

## 10. Epistemic labels (item 10)

The note's label discipline is good: B-stat and AS are "proved here"
modulo named standard theorems, B-comp is "imported audited" costs,
REG is "proved here" from imported definitions, the census is "finite
evidence", and §0.5 is open. Checks:

- **R-B4.** The ledger says "45 exact checks" while §7 and the verifier say 46. Corrected to 46.
- **R-B6.** §0.4 said "(only `(P-complete)` on `W_R1` ∩ complement is proved)". The regime note proves `(P-complete)` **on `W_R1`** (Prop. 6.1); `S_L` is simply not in `W_R1`, and every `(P-sound)` clause there is open. Reworded.
- **R-B8.** "Theorem T is sharp in class size" now says "at the `b`-dependent budget `C_s = 10^7 b^2`".
- The growing note's status line still says "not yet independently audited" although its audit exists and its repairs (also labelled R-B1-R-B8, a different set) are applied; that is a stale status in an imported note, not an error in the bounded note (the bounded note cites it as audited, which the audit branch supports). The R-B1-R-B8 labels of this bounded-class audit are local to Section 14 and unrelated to the growing-class repairs of the same names.

With R-B3, R-B4, R-B6, R-B8: PASS.

## 11. Which gap-map leaves change status? (item 11)

**None.** The note addresses O3 and touches O4 (`R_rem u N_rem`), O5
(`(P-sound)`) and O7 (`Psi^sharp`), but it closes none of them:
- O3 (`X9'` on `R1`): remains **OPEN**. REG gives no promise-certified
  branch for `R1reg \ W_R1`; B-stat/AS are statistical/method statements
  at the slice, without computation or certificate.
- O4/O5/O7: unchanged.

[m2-gap-map-506.md](m2-gap-map-506.md) leaf O3 now records the progress
(see the update in that file): bounded `GROW` settled statistically at
`u = 3`, growing classes obstructed (Theorem T), named kinds obstructed,
`ANCHOR-POS` refuted, `REG` family covered only by `MARK9`. The leaf
stays OPEN.

## 12. Standard theorems: Berry-Esseen, Borell-TIS, CCK (item 12)

- **Berry-Esseen (S1), iid form, constant 1.** Used in AS with summands
  `X_r`, `|X_r| <= tau`, so `E|X-EX|^3 <= 2 tau Var(X)` and the error is
  `<= 2 tau/sqrt(n0 Var(X_r))`. The arithmetic to `1/32` is exact
  (verifier [V2]).
- **Borell-TIS (S-BT).** The note states the two-sided form with the
  factor 2 and applies it to the standardised process (`sigma_+ = 1`) at
  threshold `tau_-/2`. The standard one-sided upper-tail form is
  `P(sup G - E sup G >= t) <= exp(-t^2/(2 sigma_+^2))`; the two-sided form
  is the union of the two tails, so the factor 2 is correct and the use is
  conservative. The `E sup <= sqrt(2 ln Q)` bound (Jensen plus the
  moment-generating function) is correct.
- **CCK (S-CCK).** The quoted formula in the notes renders the paper's
  `∨` (maximum) as `v`: arXiv:1212.6906v6 Theorem 2.2 is
  `rho <= C{n^{-1/8}(M_3^{3/4} ∨ M_4^{1/2})(log(pn/gamma))^{7/8} + ...}`.
  It is **not** a product `M_3^{3/4} v M_4^{1/2}`. I verified the statement
  in the paper's HTML rendering. With this reading,
  `max(20000^{1/4}, 531441^{1/8}) < 12` is correct
  (`12^4 >= 20000`, `6^8 >= 531441`), and the `12` used in the transfer
  is right. The moments `M_3 <= 20000^{1/3}`, `M_4 <= 531441^{1/4}` come
  from Lemma HC applied to the per-read degree-3 form `Y_{rj}`, whose
  constant is coefficient-free (Lemma HC is a statement about multilinear
  polynomials, so the class-average coefficients `1/b` do not change it).
  The quantile bound `u(gamma) <= 27 gamma^{-1/4} Q^{1/4}` follows from
  the fourth moment by Markov. The error allocation `1/128` per term is
  exact (verifier [V3]).
  One caveat: `C_CCK` is symbolic, so the numeric constant in front is not
  independently pinned; the argument only needs an absolute constant,
  which is what the paper supplies.

## 13. Attempts to break it (my own exhaustive search)

The companion verifier is independent of the audited one (I did not
import or call it). It found no counterexample to any checked statement:

- **[C1]** For every primitive `A`-else three-`C` truth at `L = 10..24`
  (12410 truths) and every lag `g in A_9`: `P(g) <= 6` (maximum 4 at
  these `L`), `N_3(g) <= 1`, and `N_3(g) = 1` iff `O_g = {0,9,9+g}` is a
  translate of the `C`-set. This includes equal-gap truths. No
  counterexample to the imported Lemmas 4.1/4.3 instances.
- **[C2]** Scaled census `L = 12..30`, distinct gaps (3354 pointed
  truths), `b = 1..5`, all competitor classes: Lemma GAP's bound
  `gap_J >= 3/(5 b_max)` holds exactly, and every spike monomial
  `{t,t+xa,t+xa+a0}` is distinct with coefficient `1/|J*|` (the Lemma VB
  structure).
- **[C2b]** The same for 113 symmetric-gap truths (`a0 = c0`,
  `L = 12..40`) excluded by the audited statement but covered by the
  proof: no failure.
- **[C3]** Exact `Var(D_r)` by the orthogonal monomial expansion on 1798
  small instances (`L = 8..11`, all primitive truths, `b = 1..3`): the
  Lemma VB bound holds with a minimum ratio about 5384 (the bound is
  very loose, as expected).
- **[C4]** `D_s = 2` for `S_L`, `L = 2..200`.
- **[C5]** The singleton fibre of `S_L` by brute force over all `4^h`
  words, `L = 2..8`: exactly the `h` rotations.
- **[C6]** BA6 threshold `> 2 = D_s` for `Q = 1..6`; window Hamming
  `<= 2 < 2L/5 - 1` for `L >= 400`.
- **[C7]** The census `15576 = 3 x 5192`.

What I could not fully check: the exact numerical value of `C_CCK` (it is
a paper constant carried symbolically), and the large-`L` asymptotics are
proved, not exhaustively tested. My checks are finite evidence for the
listed instances; the all-parameter statements rest on the proofs.

## 14. Repairs applied

Applied on this branch as signed commits:

- **R-B1.** Remove the unused pairwise-distinct hypothesis from Theorem B-stat and §2.
- **R-B2.** Add `7010+10K` to `L0_AS` (renamed `L0_AS(C_s,tau,K)`).
- **R-B3.** Census wording in §6.4 and in the source verifier's `[C3]` label; the verifier now asserts `15576 = 3 x 5192`.
- **R-B4.** "45 exact checks" to 46 in the ledger.
- **R-B5.** The uncovered set's item (1) now keeps class-sum computation open at growing class size.
- **R-B6.** Correct the `W_R1` / `(P-complete)` wording in §0.4.
- **R-B7.** BA6 `Q >= 0` to `Q >= 1` (with `A_Q` defined for `Q = 1..6`).
- **R-B8.** Qualify "sharp in `b`" by the `b`-dependent budget.

None of these changes a theorem's mathematical content except R-B1
(which removes a hypothesis the proof does not use) and R-B2 (a missing
threshold term). The repaired note is not re-audited beyond this audit.

## 15. Finite verifier

`python3 docs/research/verify_506_x10_r1_bounded_audit.py` (standard
library and `fractions.Fraction` only; exact integer/Fraction arithmetic;
no floating point in any decision; no randomness).

Recorded output 2026-12-13: `OK: all x10-r1-bounded audit checks passed
(53 checks).`

The audited note's own verifier still passes after the repairs:
`python3 docs/research/verify_506_x10_r1_bounded.py` prints
`OK: all x10-r1-bounded checks passed (46 checks)`.

`python3 scripts/check-research-docs.py` passes on this branch.

`git merge-tree --write-tree origin/optimal-noisy
origin/research/506-s50-r1bounded-20261213` exits 0 (clean merge), and
so does the same merge-tree for this audit branch.

## 16. Ledger

- **Question.** #506 milestone 2, exactly `eps = 1/20`, scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
  gap-map leaf O3: independently audit the unmerged bounded-class
  packet [x10-r1-bounded-506.md](x10-r1-bounded-506.md) (Theorem B-stat
  at `u = 3` for fixed `b`, Theorem B-comp for the named kinds,
  Theorem AS for `ANCHOR-POS`, Theorem REG for `A^{h-1}C`), checking
  quantifiers, constants, the use of Berry-Esseen/Borell-TIS/CCK, the
  uncovered set, the census and the labels, and updating O3 if it passes.
- **Result.** PASS with repairs R-B1..R-B8. The headline statements
  survive: fixed `b >= 1` succeeds statistically at `u = 3`
  (`C_s = 10^7 b^2`, gate `2*10^15 b^2`) on every anchor-9 `R1` truth, so
  no such truth needs growing class size and Theorem T is sharp at that
  budget; the four named kinds are over budget at fixed `b`;
  `ANCHOR-POS` succeeds at most `95/144` (`19/32` at `K = 1`) on each
  mirror; `A^{h-1}C` has BA6 order `h`, is outside `W_R1`, and is
  covered by `MARK9`. Repairs: unused distinctness removed, `L0_AS`
  threshold, census wording, check count, growing-`b` class sums in the
  open set, `W_R1` wording, `Q >= 1`, sharpness budget. O3 stays OPEN.
- **Epistemic class.** Independent audit of a research note: source
  reading plus exact finite computation. The all-parameter statements
  are judged against their proofs and imports; the finite computations
  are evidence for the listed instances only. No new asymptotic theorem
  is proved here except the trivial extension R-B1 (same proof, no
  distinctness) and the arithmetic repairs.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`;
  `B = L`, `u = 3`, anchor `x = 9` gratis and free class sums where
  stated; the imported audited notes at their audited scopes; the
  word-RAM model with `w = Theta(log(nL))`; `C_CCK` a symbolic absolute
  constant.
- **Evidence.** The verdicts of Section 0, the recomputations of
  Sections 2-12, the companion verifier
  [verify_506_x10_r1_bounded_audit.py](verify_506_x10_r1_bounded_audit.py)
  (53 exact checks), the audited verifier (46 checks) and
  `scripts/check-research-docs.py`.
- **Failed approaches.** Trying to break B-stat by counterexample: no
  failure of Lemma GAP, of the Lemma VB monomial structure, or of the
  exact variance bound was found for any small instance, including
  equal-gap truths. Trying to break REG: the fibre argument is complete
  and the brute force agrees up to `L = 8`. Trying to read B-comp as a
  general lower bound: the note is explicitly scoped, and the growing
  note's costs are method costs. One initial misreading was corrected:
  the CCK factor is `∨` (maximum), not a product with `v`; a product
  reading would have been a real constant error, but the paper confirms
  the maximum.
- **Recommended next packet.** Either (a) extend Theorem B-stat to
  `u >= 4` with an exponential maximum tail (a chaos-concentration bound
  with explicit constants) and pair it with a `(P-sound)` certificate, or
  (b) an `O(nL)` computation kind outside (i)-(iv) for the `Theta(L/b)`
  class sums, or (c) anchor localization `x != 9` in `O(nL)`. For O3
  proper, a promise-certified branch on `R1reg \ W_R1` remains open even
  for the REG family (MARK9 covers it only at the `h`-correct level).
- **Branch and commit.** `research/506-s50-r1boundedaudit-20261213`,
  based on `origin/research/506-s50-r1bounded-20261213` at `5e8e9c79`,
  with `origin/optimal-noisy` at `5b37c62c` merged in; commits signed
  (Otto Jung, GPG `-S`, co-authored-by the managed agent identity);
  pushed to origin (verified with `git ls-remote`); no merge into `main`;
  no GitHub post.
