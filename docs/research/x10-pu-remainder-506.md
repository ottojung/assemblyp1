# Exact order-16 spectrum blindness on the `X10'` remainder pieces `P \ E_16` and `U \ E_16`: parametric pairs with equal `D_16`, no exact-spectrum decoder (#506 milestone 2, exactly `eps = 1/20`, gap-map leaves O4/O5)

Status: **research note, proved here modulo the labelled audited imports of
Section 1, plus exact finite verification; no decoder is proved, no general
lower bound is claimed, and it is not Lean-checked.** Session 50, 2026-12-13,
branch `research/506-s50-x10pu-20261213`, based on `origin/optimal-noisy` at
`e10489f6`. This packet takes up gap-map leaves O4 and O5
([m2-gap-map-506.md](m2-gap-map-506.md) Sections O4, O5) on the two
non-`T_16` remainder pieces `P \ E_16` and `U \ E_16` of the exact remainder
display of [x10-remainder-506.md](x10-remainder-506.md) Section 6 (after the
audit repair R1), and answers the packet's goals (1) and (2) with exact
obstructions for the natural family: the order-`k` spectrum estimates on
which every branch of the `X10'` decoder series is built.

* **Blindness lemma (Lemma 2.1, proved here).** If two truths of equal length
  have the same order-`k` spectrum, then no branch whose output is a function
  of an exact-enough estimate `Dhat_k` can be `(P-complete)` on a home class
  containing both: one of the two success probabilities is at most
  `1/2 + 2^-v`.
* **`P \ E_16`: a parametric exact collision (Theorem A, proved here).** Let
  `L` be a multiple of `20` with `4000 <= L <= 4^9`, let `V = A^19 C` be
  `20`-periodic, and for `a in {0,...,18}` let `S_a` be `V` with one defect
  `C` at position `a`. Then `S_0` and `S_18` are distinct rotation classes
  with **`D_16(S_0) = D_16(S_18)` literally**, and both lie in `P \ E_16`.
  (At `L = 4000` the same is verified for the other reflected pairs
  `S_a, S_{18-a}`, `a = 1..8`.) So the exact order-16 (and every lower
  order) spectrum family is not `(P-complete)` on `P \ E_16`, at any gate
  and any constant.
* **`U \ E_16`: an exact collision (Theorem B, proved here).** If every
  `16`-window of a word contains at most one non-`A` letter, then `D_16`
  depends only on the multiset of those letters, not on their positions.
  Hence two such words with the same marker letters at different positions
  are distinct classes with equal `D_16`. The instances `S_U` (`T, C, G` at
  `0, 100, 300`) and `S_U'` (at `0, 100, 500`, `L = 2000`) both lie in
  `U \ E_16`. So the exact order-16 spectrum family is not `(P-complete)`
  on `U \ E_16` either.
* **Pair-correlation consequence and census (proved here / verified
  finite).** `D_16` equality implies equality of the ordered `t`-lag letter
  pair matrices at every lag; for the `P` pair this follows also from the
  homometric `C`-sets (`{0} u 20Z`-coset versus `{18} u 20Z`-coset), and the
  binary census `L = 8..13` shows such collisions are common already among
  one-defect words (exact `L = 8` instance `AAACCAAC` vs `AAACAACC`).

**No decoder on `P \ E_16` or `U \ E_16` is proved here, and no `(P-sound)`
certificate is added.** What is proved is that the exact-spectrum family
cannot supply one. Goal (3) of the packet (`T_16 \ E_16` outside the
circuit-list family) is not attempted; Section 6 records it. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered. No
Lean, no manuscript change.

Companion finite verifier:
[`verify_506_x10_pu.py`](verify_506_x10_pu.py) (standard library and
`fractions.Fraction` only; exact integer/`Fraction` arithmetic; no
randomness; no floating point in any decision or printed value; about two
seconds). Recorded output is in Section 7.

Labels: **proved here** (argument in this note from imported statements),
**imported audited** (proved in a named note with an independent audit
PASS, at that scope), **verified finite** (exact bounded computation;
evidence only), **open**, **conjecture** (labelled).

## 0. Setting

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`M = K^{-1}` (`M(a,a) = 59/56`, `M(a,b) = -1/56`), `alpha = 59/56`,
`L >= 2`, `u >= 3` an integer, and `C_506`, `H_10`, `N*`, Definition P and
Definition V are as in [composition3-promise-506.md](composition3-promise-506.md)
Sections 1, 1.2, 3.2 (imported audited). `[S]` is the rotation class of the
circular word `S`. At `B = L` and `h = L`, `C_506(L) = H_10(L)` is the set of
primitive length-`L` words (I-SPEC), and a read is a noisy full rotation
`Y_x = S_{x+R}` with `R` uniform in `Z_L` and each coordinate independently
through `K`; `q_S` is its law.

For `k >= 9`, `H^(k) = {S in H_10 : the L cyclic k-windows of S are pairwise
distinct}`, `k*(S) = min{k >= 9 : S in H^(k)}`, `E_k` is the order-`k`
Eulerian class of [x10-t16-506.md](x10-t16-506.md) Section 2 (BEST count
`Phi_k`), and, at `L >= 400`,

```
T_16 = {S in RES \ H_R1 : k*(S) >= 16},
A    = (H_V u H_ACAG^bal) u A_dag u H_R1,
P    = {k* >= 16} cap (NP1-home \ A),
U    = {k* >= 16} cap (SUPERLIN \ [NP1-home u A]),
```

with `RES`, `H_V`, `H_ACAG^bal`, `A_dag`, `H_R1`, `NP1-home`, `SUPERLIN`
as in [x10-decoder-half-506.md](x10-decoder-half-506.md) Section 2 (I-DEF).
The exact remainder display used is

```
H_10 \ VC'' = (T_16 \ E_16) u (P \ E_16) u (U \ E_16)   (disjoint),
```

from [x10-remainder-506.md](x10-remainder-506.md) Section 6 (I-REM), audited
with repairs R-1--R-4. All words are read cyclically; `D_k(S)` is the cyclic
`k`-mer count vector and `A^j` is the literal run of `j` copies of `A`.

## 1. Scope, sources and imports

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20`
symmetric substitution; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching
allowed; `n` iid uniform-start oriented reads of common length `L`; the
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`
for `n >= 1` including preprocessing and output). This packet works at
`B = L` for the soundness slice, as every audited predecessor does.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-P) | Definition P, Definition V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + [audit](composition3-audit-506.md) | imported audited |
| (I-DEF) | the classes of Section 0 | [x10-decoder-half-506.md](x10-decoder-half-506.md) Sections 0.3, 2 and [x10-remainder-506.md](x10-remainder-506.md) Section 0 | imported audited definitions |
| (I-EUL) | Theorem U (adjacent-swap criterion, primitive form): `C` of primitive type is the unique Eulerian circuit of `G` up to rotation iff no adjacent excursion swap and no adjacent pair swap gives a different cyclic type sequence | [x10-euler-506.md](x10-euler-506.md) Section 2 + [audit](x10-euler-audit-506.md); connectivity in [x10-euler-conn2-506.md](x10-euler-conn2-506.md) | imported audited; unconditional |
| (I-T16) | `E_k` classes, `Proposition 2.1`, the order-16 branch, the remainder display after audit R1 | [x10-t16-506.md](x10-t16-506.md) + [audit](x10-t16-audit-506.md) PASS with repairs R1-R8 (applied) | imported audited |
| (I-REM) | the remainder display of Section 0 and nonemptiness of its three pieces | [x10-remainder-506.md](x10-remainder-506.md) + [audit](x10-remainder-audit-506.md) PASS with repairs R-1--R-4 (applied) | imported audited |
| (I-SPEC) | at `h = L` the own-length fibre is automatic; `C_506(L) = H_10(L)` | composition3 Section 1.1 | imported audited |
| (I-NP1) | `(P-complete)` on `NP1-home` by folding, `N_q = 3150 L(u+ln L)`, `c_q = 3.15x10^11`; slice `(P-sound)` open, reduced to `(ALIGN)`/`(NOBIAS)` | [near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) Theorem 2.1 + [audit](near-periodic-open-pieces-audit-506.md) | imported audited |

Context only, not used as a premise:
[x10-k16-506.md](x10-k16-506.md) Lemma 5.1 (the same blindness argument for
the four-marker family, imported there as audited),
[x10-circuit-likelihood-506.md](x10-circuit-likelihood-506.md) Theorem CL,
[x10-superlin-506.md](x10-superlin-506.md) Theorem O,
[x10-wholeread-decoder-506.md](x10-wholeread-decoder-506.md) Theorem A,
and [x10-np1-506.md](x10-np1-506.md). None of them contains the collisions
of Theorems A or B below.

## 2. Blindness of branches fed by exact spectrum estimates

**Definition (exact-estimate branch).** Fix `k = k(L)`. A branch is of
exact-estimate form at order `k` if it computes a vector `Dhat_k` from the
reads and its coins and outputs `G = F(Dhat_k, omega)`, with `omega`
independent of the reads and the truth.

**Lemma 2.1 (blindness; proved here; the same statement as
[x10-k16-506.md](x10-k16-506.md) Lemma 5.1, imported there as audited).**
*Let `S, S'` be truths of length `L` with `D_k(S) = D_k(S')`, and let a
branch of exact-estimate form satisfy `Pr[Dhat_k != D_k(truth)] <= 2^-v`
under each of `S, S'`. Then*

```
min( Pr[G = [S] | S], Pr[G = [S'] | S'] ) <= 1/2 + 2^-v.
```

*Proof.* Couple the two laws by using the same coins and setting
`Dhat_k = D_k(S) = D_k(S')` on the good event; on that event, of probability
at least `1 - 2^-v` under each truth, the output is the same random variable
`F(D_k, omega)`, with law `pi`. Then
`Pr[G = [S] | S] <= pi([S]) + 2^-v` and
`Pr[G = [S'] | S'] <= pi([S']) + 2^-v`, and `pi([S]) + pi([S']) <= 1` because
`[S] != [S']`. `[]`

For `u >= 3` and `v >= 2`, `1/2 + 2^-v <= 3/4 < 7/8 <= 1 - 2^-u`, so a branch
of exact-estimate form is not `(P-complete)` on a home class containing a
pair `S, S'` with equal order-`k` spectrum and distinct classes. The audited
spectrum branches of the `X10'` series (`out12` at order `9`,
`out_inv16`/`out_eu16` at order `16`) are of this form, with `Dhat_k`
obtained by the inversion of (I-FE) at its gate (`v = u+1` there); the
alignment, `ACAG` and anchor branches are not (repair R-A7).

## 3. The `P` piece

Let `L` be a multiple of `20` with `4000 <= L <= 4^9`, `p = 20`,
`M = L/20 >= 200`, `Y = {19 + 20j : 0 <= j < M}`, `V = A^19 C` (so
`V_x = C` iff `x in Y`), and for `a in {0,...,18}`

```
S_a = V with the single letter at position a changed to C
    = C at Y u {a},  A elsewhere.
```

`S_a` has `M+1` letters `C`. For `a = 19` the word would be `V` itself
(imprimitive), so `a` is taken in `{0,...,18}`.

**Lemma 3.1 (`P`-membership; proved here, finite parts verified at
`L = 4000`).** *For every `a in {0,...,18}`, `S_a` is primitive, lies in
`NP1-home`, satisfies `k*(S_a) >= 16`, and lies in neither `A_dag`,
`H_V`, `H_ACAG^bal` nor `H_R1`. Hence `S_a in P`.*

*Proof.* Position `a` differs from `V`, so `S_a` is one defect from the
minimal-period-`20` word `V`; `p = 20` divides `L`, `2p = 40 <= L`, and
`p <= H_max = sqrt(L/ln L)`: `ln L <= L/400` for `L >= 4000` (from
`ln 4000 < 42/5` and the decrease of `ln x / x` for `x >= e`), so
`20^2 ln L <= 400 L/400 = L`. This gives `NP1-home`. Primitivity: the
`C`-set is `Y u {a}`; if `p` is a period and `20` does not divide `p`, the
disjoint `20`-coset `Y+p` of size `M` would lie in `Y u {a}`, impossible
since `M >= 200 > 1`, so `20 | p` and then `a+p = a (mod L)`; hence the
minimal period is `L` (repair R-A1 in Section 9: the earlier
`gcd(20, a-19) = 1` sentence is not a proof, e.g. `a = 9` gives
`gcd(10,20) = 10`). The `15`-windows at a suitable `i` and `i+20` are
equal (repair R-A2), so `k* >= 16`.

The vertex `A^8` of `G_9(D_9(S_a))` has the non-loop out-edge `A^8 C` with
multiplicity at least `M-1 >= 199` (one for each `C` with eight preceding
`A`s; repair R-A3: the defect `C` need not be counted, and the count is
`M` for `a in {0,18}`, `M+1` for `a = 9` at `L = 4000`), so `R1mult` fails
(`S_a notin H_R1`); under the merged named multiplicity reading
`R1 = R1mult`, which also excludes `H_V` (`L >= 100`; repair R-A4: the
distinct-edge reading fails for `a = 0, 18` but not for `a = 9`). Every
`C`-run has length at most `2`, less than `ceil(L/8)`, so
`S_a notin H_ACAG^bal`. For `A_dag`: a `9`-mer with exactly one `C` is
`A^j C A^{8-j}` and occurs at every `C` whose two neighbouring `A`-runs are
both at least `8`, i.e. at least `M-1` times, hence is not unique; a `9`-mer
with two `C`s (necessarily the adjacent pair) has the `9`-mer
`A^j C A^{8-j}` at Hamming distance `1` at every far `C`; an all-`A` `9`-mer
is not unique. So no unique `9`-mer has `W <= 1/20` (each unique one has
`W >= (M-1)/60 > 1/20`), and `S_a notin A_dag`. `[]`

**Lemma 3.2 (equal order-16 spectra for the pair `S_0`, `S_18`; proved
here).** *`D_16(S_0) = D_16(S_18)`.*

*Proof.* Let `rho(x) = 18 - x`. Since `rho(Y) = Y` (`18 - (19+20j) =
-1-20j`, and `-1 == 19 mod 20`) and `rho(0) = 18`, `rho` maps the `C`-set of
`S_0` onto that of `S_18`, so `S_18(y) = S_0(rho(y))` for all `y`. The
`16`-mer at `y` in `S_18` is `S_0(18-y) S_0(17-y) ... S_0(3-y)`, the reverse
of the `16`-mer at `x = 3-y` in `S_0`. Hence `D_16(S_18)` is the multiset of
reversals of `D_16(S_0)`, and it suffices to show that `D_16(S_0)` is closed
under reversal.

The `C`-gaps of `S_0` are `1, 19, 20, ..., 20`. A `16`-window contains at
most two `C`s, and two only for the adjacent pair (gap `1`).

* One-`C` windows are `A^j C A^{15-j}`. A `C` with left `A`-run `l` and
  right `A`-run `r` contributes such a window for every `j` with
  `15-r <= j <= l`. The `(l,r)` of the `C`s of `S_0` are `(0,18)` (at `0`),
  `(18,19)` (at `19`), `(19,0)` (at `3999`) and `(19,19)` (the other
  `M-2`). So the multiplicity of `A^j C A^{15-j}` is
  `(M-2) + 1 + 1[j=0] + 1[j=15]`, symmetric in `j <-> 15-j`.
* Two-`C` windows are `A^j C C A^{14-j}` for `0 <= j <= 14`, symmetric in
  `j <-> 14-j`.
* `A^16` is self-reversing.

So `D_16(S_0)` is reversal-closed. `[]`

**Theorem A (exact order-16 collision in `P \ E_16`; proved here).** *For
every `L` a multiple of `20` with `4000 <= L <= 4^9`, the words `S_0` and
`S_18` are distinct rotation classes, both lie in `P \ E_16`, and
`D_16(S_0) = D_16(S_18)`. Hence no branch of exact-estimate form at any
order `k <= 16` is `(P-complete)` on `P \ E_16`.*

*Proof.* Lemma 3.1 gives `S_0, S_18 in P`; Lemma 3.2 gives equal `D_16`,
hence equal `D_k` for every `k <= 16` by summing over extensions. The
classes differ: a rotation preserving the `20`-periodic `C`-set `Y` shifts
by a multiple of `20`, and `0 != 18 mod 20`. Since `D_16(S_0) = D_16(S_18)`
and the classes differ, each of the two words has an Eulerian circuit of
`G_16(D_16(S))` outside its own class, so neither is in `E_16`. Lemma 2.1
then excludes `(P-complete)` on the piece (`u >= 3`, `v >= 2`). `[]`

At `L = 4000` the verifier also checks the other pairs `(S_a, S_{18-a})`,
`a = 1..8`: their `D_16` coincide as well (verified finite, not proved
here). The `C`-sets `Y u {a}` and `Y u {18-a}` are homometric for every `a`
(`{a - Y} = (a+1) + 20Z` and `{Y - a} = (19-a) + 20Z` are exchanged by
`18-a`), which for two-letter words forces the ordered pair matrices to
coincide at every lag (Lemma 5.1); the `D_16` coincidence is stronger and is
what the verifier checks for all `a`.

## 4. The `U` piece

**Lemma 4.1 (isolated-marker lemma; proved here).** *Let `S` be a length-`L`
word over `{A}` plus a set `X` of `r` marker positions carrying distinct
letters, such that every `A`-run has length at least `16` (equivalently the
markers are pairwise more than `16` apart). Then*

```
D_16(S) = (L - 16r) . A^16  +  sum_{x in X} sum_{j=0}^{15} A^j S_x A^{15-j}.
```

*In particular `D_16(S)` depends only on the multiset of marker letters and
on `(L,r)`, not on the marker positions.*

*Proof.* A `16`-window contains at most one marker. If it contains none it is
`A^16`, and there are `L - 16r` such windows (each marker is in exactly `16`
windows, and no window has two). If it contains the marker `X` at offset
`j`, the window is `A^j X A^{15-j}` because the two neighbouring `A`-runs
have length at least `15`; for each marker and each `j` there is exactly one
such window. `[]`

Let `L >= 2000` and

```
S_U  = T at 0, C at 100, G at 300, A elsewhere;
S_U' = T at 0, C at 100, G at 500, A elsewhere.
```

**Proposition 4.2 (`U`-membership; proved here, finite parts verified at
`L = 2000`).** *Both words are primitive, lie in `SING subset SUPERLIN`,
satisfy `k* >= 16`, are not in `NP1-home`, `A_dag`, `H_V`, `H_ACAG^bal` or
`H_R1`, and are not in `E_16`. Hence `S_U, S_U' in U \ E_16`. They are
distinct rotation classes.*

*Proof.* Each marker letter occurs once, so `SING` holds, and a word with a
letter of multiplicity one is primitive. The `A`-runs are at least `99`,
so `A^15` occurs and `k* >= 16`.

*Not `NP1-home`.* Let `p | L`, `2p <= L`, `q = L/p >= 2`. In the fold at `p`,
a class of size `q` containing `j >= 1` markers has `q-j` letters `A` and
`j` distinct marker letters, so its defect count is
`q - max(q-j, 1) >= min(j, q-1)`. Distributing three markers over classes
gives at least `3` (`1+1+1`), at least `1+1 = 2` (`2+1`, since
`min(2,q-1) >= 1`), or at least `min(3,q-1) >= 2` (`3`, as three distinct
positions in one class force `q >= 3`). So the total is at least `2` for
every `p`, and the word is not one defect from any periodic word.

*Not in `A`.* `A^8` has the three distinct non-loop out-edges `A^8 T`,
`A^8 C`, `A^8 G`: `R1mult` fails (`notin H_R1`) and distinct-edge `R1`
fails (`notin H_V`, `L >= 100`). The `C`-run has length `1 < ceil(L/8)`, so
`notin H_ACAG^bal`. For `A_dag`, the markers are more than `18` apart, so
each has its full `9` neighbourhoods and there are `27` unique `9`-mers; for
`a = A^j T A^{8-j}` both `A^j C A^{8-j}` and `A^j G A^{8-j}` occur, at
Hamming distance `1`, so `W(a) >= 2/60 = 1/30 > 1/20`. So `notin A_dag`.

*Not in `E_16`.* Lemma 4.1 gives `D_16(S_U) = D_16(S_U')` while
`[S_U] != [S_U']`, so each has a circuit outside its own class: `notin E_16`.
(Independently, the explicit `A^15` loop/marker excursion swap of the
verifier gives a non-rotation circuit, since the `A`-run multiset
`{99,199,L-301}` changes to `{98,200,L-301}`.) `[]`

**Theorem B (exact order-16 collision in `U \ E_16`; proved here).** *For
every `L >= 2000`, `S_U` and `S_U'` are distinct classes in `U \ E_16` with
`D_16(S_U) = D_16(S_U')`. Hence no branch of exact-estimate form at any
order `k <= 16` is `(P-complete)` on `U \ E_16`.*

*Proof.* Lemma 4.1 gives the spectrum equality (`L >= 2000`, three markers,
all `A`-runs at least `99 >= 16`), Proposition 4.2 the memberships, and
Lemma 2.1 the exclusion. `[]`

**Remark 4.3 (why this is not vacuous).** `D_16` is not the whole read law:
at `h = L` the read law determines the rotation class by invertibility of
`K^{tensor L}`, so the pair is separated by some statistic (e.g. an exact
long `k`-mer count). Since the two classes differ, their read laws differ,
and the truth class at `B = L` is finite, so `N*` is finite (repair R-A6).
The theorem says only that the order-`16` estimate family cannot do it, and
that no gate helps; a decoder using more than `D_16` is not excluded.

## 5. Pair-correlation consequences and census

**Lemma 5.1 (two-letter pair correlation from the `C`-set; proved here).**
*Let `S` be a length-`L` word over `{A,C}` with `C`-set `X`, and
`D_X(t) = #{x in X : x+t in X}`. Then for every `t in Z_L`*

```
M_{C,C}(t) = D_X(t),        M_{C,A}(t) = |X| - D_X(t),
M_{A,C}(t) = |X| - D_X(t),   M_{A,A}(t) = L - 2|X| + D_X(t),
```

*where `M_{a,b}(t) = #{x : S_x = a, S_{x+t} = b}`; hence the ordered pair
matrix at every lag is a function of `(L, |X|, D_X)`.*

*Proof.* `M_{C,C}(t) = D_X(t)`. For `x in X`, `S_x = C` and `S_{x+t}` is `C`
for exactly `D_X(t)` values of `x`, giving `M_{C,A}(t)`. Next
`M_{A,C}(t) = #{y in X : y-t notin X} = |X| - D_X(-t) = |X| - D_X(t)`,
because the involution `(x,y) -> (y,x)` identifies the pairs counted by
`D_X(-t)` and `D_X(t)`. Finally `M_{A,A}(t)` is the remainder of `L`. `[]`

Theorem A's pair therefore also has equal ordered pair matrices at every
lag (Lemma 5.1 explains it directly for two-letter words: the `C`-sets
`Y u {0}` and `Y u {18}` have equal difference histograms; repair R-A5:
`D_16` equality alone implies this only for lags at most `15`, and it is
false for larger lags in general, e.g. `C A^18 C A^20` and `C A^21 C A^17`
at `L = 40` have equal `D_16` but `C`-`C` pair counts `1` vs `0` at lag
`19`). This is an *oracle*
statement about exact pair data, not about the laws of the noisy pairwise
data; the law statement for the reversal pair `S, rev S` is the imported
reversal symmetry (in [x10-wholeread-decoder-506.md](x10-wholeread-decoder-506.md)
Theorem A as context), not a new result of this note.

**Census (verified finite).** The verifier computes, among primitive binary
words: `L=8: 7` pair-correlation collision groups, `L=9: 14`, `L=10: 29`,
`L=11: 62`, `L=12: 124`, `L=13: 250` (a group is a set of words with equal
ordered pair matrix and more than one rotation class). Restricting to
primitive words that are one defect from a periodic `A/C` word at some
period `p | L`, `p < L`: `L=8: 64` words, `2` groups; `L=9: 72, 2`;
`L=10: 180, 7`; `L=11: 22, 0`; `L=12: 528, 16`; `L=13: 26, 0`. The exact
`L = 8` instance is `AAACCAAC` vs `AAACAACC` (both one defect from
`V = AAAC`, at `0` resp. `2`; distinct classes; equal pair matrix): the same
reflected-defect mechanism as Theorem A. None of this is a proof for
general `L`.

## 6. What is not ruled out, and the remaining goals

* **The exact-estimate family is one family.** Theorems A and B do not rule
  out decoders using the actual read strings, whole-read likelihoods,
  read-guided searches, pair or triple statistics beyond the spectrum, or
  graph estimators that are not tensor inversion. They are not word-RAM
  lower bounds.
* **`P \ E_16`**: the `(P-complete)` half on `NP1-home` is imported (I-NP1);
  the slice `(P-sound)` remains open (`(ALIGN)`/`(NOBIAS)` in (I-NP1)). No
  new certificate is proved here. Since `D_16` is blind on the piece, a
  decoder must use information beyond the order-16 spectrum.
* **`U \ E_16`**: no `O(nL)` verified certificate exists on record for
  `SUPERLIN`; the pair-list rows are `O(nL log L)`, `h`-correct and carry no
  verified output. An oriented or anchor-based decoder is not excluded.
* **`T_16 \ E_16` (packet goal 3)**: not attempted. Theorem CL obstructs the
  named circuit-list family; non-tensor graph estimation, read-guided
  circuit search and implicit circuit scoring remain open. A concrete
  unproved route is recorded in the ledger.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_pu.py` (standard library and
`fractions.Fraction`; exact arithmetic; no randomness; about two seconds;
`102` recorded checks).

* [A] `L = 4000` `P` family, for `S1 = S_0`, `S2 = S_18`, `rev S1`,
  `rev S2`: primitivity, `15`-window repeat, one defect from a
  minimal-period-`20` majority word, `R1mult` and distinct-edge `R1`
  failure, non-`H_ACAG^bal`, exact minimum anchor weight over unique
  `9`-mers `> 1/20`, an explicit non-rotation excursion swap at `A^15`,
  chirality; `[S1] != [S2]`; equal `C`-set difference histograms; and a
  direct validation of Lemma 5.1 on all binary words of length `4..10`.
* [B] `L = 2000` `U` family, for `S_U`, `rev S_U`, `S_U'`, `rev S_U'`:
  the same list (`27` unique `9`-mers, three singleton letters, every
  divisor fold at least `3` defects, `E_16` failed by a swap).
* [F] the exact `D_16` collisions: `S_a` vs `S_{18-a}` for all
  `a = 0..8`, and `S_U` vs `S_U'`, each with distinct classes.
* [C] the census of Section 5.
* [D] the swap test against the exact BEST count `Phi` on `2898` primitive
  binary cases (`L = 4..9`, orders `2..4`): `Phi == 1` implies no
  excursion-swap witness, and every witness has `Phi > 1` (`302` cases with
  `Phi > 1` need an adjacent pair swap instead, which Theorem U also allows
  and which the verifier does not implement).
* [E] `ln 2` bracket, `H_max(4000) >= 20`, and `K M = I` exactly.

Recorded output 2026-12-13 (long repeated lines are elided):

```
[ok] [E] ln2 in (69/100,7/10) by atanh(1/3) series with geometric tail
[ok] [E] ln(4000) < 12 ln 2 < 42/5 = 8.4
[ok] [E] H_max(L=4000) >= 20 because 20^2 ln 4000 <= 400*8.4 <= 4000
[ok] [E] K M = I exactly at eps=1/20
[A] S1, S2, rev S1, rev S2: primitive; 15-windows repeat; one defect from a
    minimal-period-20 majority word; R1mult fails (max non-loop
    out-multiplicity 200); distinct-edge R1 fails; not H_ACAG^bal; min W over
    8 unique 9-mers > 1/20 (scaled 83152893168000000); E_16 fails by an
    explicit excursion swap at A^15; chiral
[ok] [A] [S1] != [S2]
[ok] [A] C-sets of S1 and S2 have equal difference histograms (homometric)
[ok] [A] on every binary length 4..10, equal C-set difference histograms
         imply equal ordered pair-correlation matrices (181 collision groups)
[B] S_U, rev S_U, S_U', rev S_U': primitive; three letters of multiplicity 1;
    15-windows repeat; every divisor fold has >= 2 defects (min 3); R1mult
    fails; distinct-edge R1 fails; not H_ACAG^bal; min W over 27 unique
    9-mers > 1/20; E_16 fails by an explicit excursion swap at A^15; chiral
[ok] [F] P: defect at a and at 18-a share D_16 but are distinct classes
         (a = 0..8, nine checks)
[ok] [F] P: S1 and S2 share the full order-16 spectrum D_16
[ok] [F] U: S_U and S_U' (same isolated marker letters, different positions)
         share D_16 but are distinct classes
[ok] [C] L=8: primitive=240, chiral=96, pair-collision groups=7,
         one-defect words=64, one-defect pair-collision groups=2
[ok] [C] L=8 exact instance: AAACCAAC and AAACAACC collide but are distinct classes
[ok] [C] L=9: ... pair-collision groups=14 ... one-defect pair-collision groups=2
[ok] [C] L=10: ... pair-collision groups=29 ... one-defect pair-collision groups=7
[ok] [C] L=11: ... pair-collision groups=62 ... one-defect pair-collision groups=0
[ok] [C] L=12: ... pair-collision groups=124 ... one-defect pair-collision groups=16
[ok] [C] L=13: ... pair-collision groups=250 ... one-defect pair-collision groups=0
[ok] [D] on 2898 primitive binary cases (L=4..9, orders 2..4): Phi == 1
         implies no excursion-swap witness, and every witness has Phi > 1
         (302 cases with Phi > 1 need a pair swap instead)

all checks passed (102 recorded checks)
```

## 8. Limitations and failed approaches

* **A first attempt used a defect shift by one period.** Shifting a defect
  by `p` gives a word with the same `k`-spectrum for every `k`, but it is a
  rotation of the original (the background is `p`-periodic), so it is not a
  second class. The construction above uses the reflected defect
  `18-a = -2-a mod 20` instead.
* **A law-equality obstruction is impossible at `h = L`**: the read law
  determines the rotation class by invertibility of the channel. Only
  statistic-level obstructions are available, and they are stated for named
  families.
* **No `(P-sound)` certificate was added** for either piece; the folding
  branch on `NP1-home` is still reduced to `(ALIGN)`/`(NOBIAS)`.
* **Verified, not proved, finite parts.** The anchor weights, swap
  witnesses, census and the `L = 4000` / `L = 2000` membership computations
  are exact finite checks; the general-`L` arguments are the proofs of
  Sections 3-4, and the verifier checks their instances.
* **`REFL`/`C2odd`/`C3neq` readings.** This note uses only `SING` for the
  `U` witnesses, so no recorded reading is needed.
* Exactly `eps = 1/20`; no Lean, no manuscript change, no milestone
  completion, no general lower bound.

## 9. Repairs after independent audit

The independent audit
[x10-pu-remainder-audit-506.md](x10-pu-remainder-audit-506.md) (verdict
PASS with repairs) recomputed every finite claim with its own exact
verifier ([verify_506_x10_pu_audit.py](verify_506_x10_pu_audit.py)) and
checked the proofs. No theorem statement changes; the following
proof/prose repairs are applied above.

- **R-A1 (Lemma 3.1, primitivity).** The sentence "the `gcd` of their
  differences with `L` is `gcd(20,19)=1`" is not a proof:
  `gcd(a-19, 20)` can exceed `1` (`a = 9` gives `10`). Replaced by the
  coset argument: if `p` is a period and `20` does not divide `p`, the
  disjoint coset `Y+p` of size `M >= 200` would be contained in
  `Y u {a}`; hence `20 | p`, and then `a+p = a (mod L)`. The audit
  verifies the minimal period is `L` at `L = 4000` for `a = 0, 9, 18`.
- **R-A2 (`k*`).** "The 15-windows at `i` and `i+20` are equal" is false
  when one of them contains the defect; it is true for any `i` with
  neither window meeting the defect, which exists for `L >= 4000`.
- **R-A3 (`R1mult` count).** "at each of the `M+1` letters `C`" is false;
  the multiplicity of the non-loop out-edge `A^8 C` is `M` for
  `a in {0,18}` and `M+1` for `a = 9` at `L = 4000`, and at least
  `M-1 >= 199` in general.
- **R-A4 (distinct-edge `R1`).** The merged named reading is the
  multiplicity one (`R1 = R1mult`), which fails for every `a`; the
  distinct-edge reading fails for `a = 0, 18` (value `2`) but not for
  `a = 9` (value `1`) at `L = 4000`. Only the named reading is used.
- **R-A5 (Section 5).** `D_16` equality implies equal ordered pair
  matrices only at lags `t <= 15`. The explicit counterexample
  `C A^18 C A^20` vs `C A^21 C A^17` (`L = 40`, equal `D_16`, `C`-`C`
  pair count `1` vs `0` at lag `19`) is checked by the audit verifier.
  For the `P` pair the all-lag statement follows from Lemma 5.1, not
  from `D_16`.
- **R-A6 (Remark 4.3).** Added: distinct classes give distinct read laws
  (`K` invertible), the class at `B = L` is finite, hence `N*` is
  finite; the obstruction is only against exact-estimate branches.
- **R-A7 (Section 2).** Restricted the "audited branches" sentence to
  the spectrum branches (`out12` order `9`, `out_inv16`/`out_eu16`
  order `16`); the alignment, `ACAG` and anchor branches are not of
  exact-estimate form.

## Ledger

- **Question.** For #506 milestone 2 at exactly `eps = 1/20`, gap-map leaves
  O4/O5: on the exact remainder pieces `P \ E_16` and `U \ E_16`
  (`P = {k* >= 16} cap (NP1-home \ A)`,
  `U = {k* >= 16} cap (SUPERLIN \ [NP1-home u A])`), can an input-linear
  decoder with a slice `(P-sound)` certificate and `(P-complete)` be given at
  `O(nL)` and `N_A <= C N*`, or is there an exact obstruction for the
  natural method family?
- **Result.** Exact obstructions for the exact-spectrum family, no decoder.
  Lemma 2.1: equal order-`k` spectra force
  `min(Pr[correct]) <= 1/2 + 2^-v`. Theorem A: for every `L` multiple of
  `20`, `4000 <= L <= 4^9`, the words `S_0 = A^19 C with a C-defect at 0`
  and `S_18` (defect at `18`) are distinct classes in `P \ E_16` with
  `D_16(S_0) = D_16(S_18)` (and at `L = 4000` the same holds for all
  `S_a, S_{18-a}`). Theorem B: isolated-marker
  words have position-independent `D_16`; `S_U` and `S_U'` (`L = 2000`) are
  distinct classes in `U \ E_16` with equal `D_16`. Consequences: the exact
  order-`16` (and lower) spectrum family is not `(P-complete)` on either
  piece. Pair-correlation collisions follow (Lemma 5.1, census `L = 8..13`).
- **Epistemic class.** Analytical research note: Lemmas 2.1, 3.1, 3.2, 4.1,
  5.1 and Theorems A, B and Proposition 4.2 are proved here modulo the
  labelled audited imports of Section 1; the census, literal memberships,
  anchor weights, swap witnesses and the `L = 4000`/`L = 2000` instances are
  verified finite evidence (exact verifier, `102` recorded checks); the
  BEST validation is finite. Not Lean-checked. No milestone completion, no
  general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the packet's read model and scope
  lock; `h = L` for soundness (slice); the audited imports of Section 1.
- **Evidence.** Sections 2-5 and the exact verifier output of Section 7.
- **Failed approaches.** Defect shift by a period (a rotation); law-equality
  for a homometric pair (impossible at `h = L`); a complete `(P-sound)` for
  the folding branch (unchanged, `(ALIGN)`/`(NOBIAS)` open).
- **Recommended next packet.** (a) Independent audit of this note (Lemmas
  2.1, 3.1, 3.2, 4.1, 5.1, the window-form argument, the verifier). (b)
  `P \ E_16`: attack `(P-sound)` of the folding branch on `NP1-home` under
  `E_16^c`, or prove `(ALIGN)`/`(NOBIAS)` on a sub-slice. (c) `U \ E_16`: an
  oriented or anchor-based `O(nL)` decoder for `SING`, with a certificate
  tied to the unique-letter anchor. (d) `T_16 \ E_16` outside `CL`: implicit
  circuit scoring with a scoring rule whose cost is `O(nL)` (conjecture: the
  circuit-list count as a word list is small for near-periodic words even
  when the BEST count is large).
- **Branch and commit.** `research/506-s50-x10pu-20261213`, based on
  `origin/optimal-noisy` at `e10489f6`; commit `aa239803` (signed) adds this
  note and the verifier - see `git log` on the branch.
