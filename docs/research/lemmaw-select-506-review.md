# Independent audit of the order-4-blind pair, the `F_A` impossibility and the oracle-query lower bound: PASS with repairs R1-R4 (#506, milestone 2, leaf O7)

Status: **independent audit, PASS with repairs R1-R4; not a new result.**
Session 50, 2026-12-15, branch `research/506-s50-o7selectaudit-20261215`,
based on `origin/research/506-s50-o7select-20261215` at `4b104442` with
`origin/optimal-noisy` merged in (the audited note's own base is
`origin/optimal-noisy` at `cd2c8741` plus the audited `o7adaptaudit`
branch `2d91e0d7`). The audited packet is
[lemmaw-select-506.md](lemmaw-select-506.md), its finite verifier
[verify_506_lemmaw_select.py](verify_506_lemmaw_select.py) and the O7
progress entry of [m2-gap-map-506.md](m2-gap-map-506.md). I wrote none of
it and did not reuse its code: my independent verifier is
[verify_506_lemmaw_select_audit.py](verify_506_lemmaw_select_audit.py)
(28,020 exact checks, standard library and `fractions.Fraction` only, no
randomness, no floating point in any decision).

Scope lock and benchmark:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and issue
#506, milestone 2 - exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`, branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`. No other
noise rate is considered. This audit does not prove Lemma W, does not
close O7 and proves no general lower bound; nothing here is Lean.

Labels: **PASS**, **PASS with repair**, **FAIL**; repairs are R1-R4.

## 0. Verdict

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem Blind and Lemma Simple: explicit blind pairs, class membership, counting argument, injectivity range versus Theorem L4D | **PASS** |
| 2 | Theorem Imp-F: precise `F_A(q)`, containment of the Theorems A/B checks, stated exclusion of threshold-varying tests, proof | **PASS with repair R2** |
| 3 | Theorem QL: model definition, adversary/counting proof, Bertrand use, word-RAM scope | **PASS with repairs R1, R3** |
| 4 | Scope: Lemma W/O7/E27 and no other leaf upgraded; imports at their audited scopes | **PASS with repair R4** |
| 5 | The finite verifier: rerun, 2,917 checks, relevance and non-vacuity | **PASS** |

AUDIT-STATUS: <<item 1 **PASS**; item 2 **PASS with repairs** (R2: `F_A` contains Theorem B exactly, but Theorem A's truth-dependent threshold `< gamma/4` is only a fixed threshold of clause (iii) when it is a function of `(g,x,n2,ti)` satisfying the per-coordinate bound, e.g. `tau_2` when `tau_2 < gamma/4`; the theorem is unaffected); item 3 **PASS with repairs** (R1: the correctness clause must exclude `S = [g]`, since no shape separates a truth from its own class; R3: the step from "the zero path has `> Q(L)` queries" to a realised input is now explicit); item 4 **PASS with repairs** (R4: the imported width-`L` variance base is `V = 3307/3136`, not `alpha^2 = (59/56)^2`, and the obstruction is the audited Theorem P3 item 4 for `Psi_W`/`Psi_N`); item 5 **PASS** (2,917 exact checks reproduce; independent verifier 28,020 exact checks, no shared code)>>.
Lemma W and O7 stay **OPEN**; E27 keeps its label.

## 1. What was audited, and how

I read the packet note, its verifier, the O7 gap-map entry, and the
imported notes at the scopes it cites: Lemma W, `C_506`, `N*`, `U` and
the width-`L` variance obstruction in
[b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0/§1 and
[b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §5 (audited in
[b-gt-l-lemmaw-audit-506.md](b-gt-l-lemmaw-audit-506.md), PASS with
R1-R4); Theorem A, Theorem B and Theorem L4D in
[lemmaw-adaptive-506.md](lemmaw-adaptive-506.md) (audited PASS with
R-A1 in [lemmaw-adaptive-506-review.md](lemmaw-adaptive-506-review.md));
Lemma S and the simple-pool count in
[lemmaw-shapes-506.md](lemmaw-shapes-506.md) §1-§2 (audited with repairs,
re-audited); Theorem R and Theorem E in
[psound-noncentral-506.md](psound-noncentral-506.md) §3 (audited PASS
with R-1-R-4). I re-derived each proof and wrote an independent exact
verifier.

## 2. Item 1 - Theorem Blind and Lemma Simple: PASS

**Lemma Simple (DNA).** If the `h` cyclic length-`(L-1)` windows of `w`
are pairwise distinct, the de Bruijn support is a single directed cycle
with in-degree = out-degree = 1 at each vertex, so any `x` with the same
`D_L` multiset traverses each edge once, i.e. is a rotation of `w`; a
nontrivial rotational symmetry would repeat a window, so `w` is
primitive. The argument is correct, including the small cases (`L = 2`
vertices are letters) the note mentions. My verifier exhausts the
`D_L` fibre at `(h,L) = (4,2),(5,3),(6,3),(7,3),(7,4)` over DNA and
finds exactly the rotation set.

**Prime-length collisions.** For prime `h > L-1` and `i != j`, step
`d = j-i` generates `Z_h`; the `L-1` equations are distinct edges of one
`h`-cycle, hence a rank-`L-1` forest, so exactly `4^{h-(L-1)}` words
satisfy `W_i = W_j`. I checked this exhaustively (binary for
`h = 5,7,11`; DNA at `h = 5`) for every pair. Primality is not vacuous:
at composite `h = 6`, `L = 6`, `d = 3` the rank is `3`, not `L-1 = 5`
(my verifier records the exact count). The union bound
`C(h,2) 4^{-(L-1)} < 1/2` for `h < 2^{L-1}`, the `> 4^h/2` simple linear
words and the `> 4^h/(2h)` favourable classes all follow.

**Profile pigeonhole.** `N_tot(L) <= 45 L^3` for `L >= 32` is exact
termwise (`(128/3)L^3 + L^3 + L^3 <= 45L^3`); I reproduced
`N_sh(32) = 4992`, `N_tot(32) = 1180980`, `N_coord_bin(32) = 75766` and
the term decomposition for `L = 32..400`. The threshold chain
`4^h > 2h(h+1)^{N_tot}` from `2^{L-1} > 45L^4` (base `L = 32`, step
`2L^4 > (L+1)^4`, exact expansion
`t^4+20t^3+138t^2+356t+191`, `t = L-6`) is correct, and Bertrand with
`n = 2^{L-2}` supplies the prime. The exponent inequality used is
`2^{L-1} >= L+(L-1)N_tot(L)`; the note's remark that it fails at `L = 24`
and holds at `L = 25..60` reproduces exactly. So for every `L >= 32`
there are same-length distinct-class DNA truths, both in `C_506(L)`,
with identical order-`<=4` clean (hence noisy) profiles.

**Injectivity range.** `L <= 4`: for `L <= 4` the contiguous full shape
`[0,L-1]` is an order-`<=4` shape, so equal order-`<=4` profiles force
equal normalised `D_L` laws, and the imported audited Theorem L4D gives
class equality. My verifier re-checks the finite instances (`h = 2..6`,
`L = 2..4`: distinct classes of `C_506(L)` have distinct normalised
`D_L` profiles). `L >= 32` is non-injective by Theorem Blind; `5 <= L
<= 31` at general `h` is correctly stated as open (the audited census is
only `h <= 20`). No contradiction with L4D.

## 3. Item 2 - Theorem Imp-F: PASS with repair R2

**Definition.** `F_A(q)` is precise: independent batches, an arbitrary
deterministic selector from `(g,R1,L,ti,n)` with at most `q` coordinates
of size `<= 4`, the header `L <= |g| <= U`, and a conjunctive batch-2
test with thresholds fixed given `(g,x,n2,ti)` and the per-coordinate
bound `Pr_{Bernoulli(pred_x)}[|empirical_x - pred_x| > tau_x]
<= 2^{-ti-1}/q`.

**Containment.** Theorem B's check is in `F_A(1)` exactly: at
`tau_2 = sqrt(10(ti+6)/n2)`, Bernstein gives
`2 exp(-3(ti+6)) <= 2^{-ti-1}`, which I re-derived from
`ln 2 < 7/10` (`65^7 > 2^{10} 24^7`) and `30(ti+6) >= 7(ti+2)`. Theorem A's
batch-2 test has the same per-coordinate form, but its threshold
`< gamma/4` depends on the unknown truth through `gamma`; it is a check
of `F_A` only when the threshold is fixed given `(g,x,n2,ti)` and meets
the bound (for instance `tau_2` whenever `tau_2 < gamma/4`). R2 narrows
the note's sentence to exactly that; the blind-pair theorem is
unaffected.

**Exclusion of threshold-varying tests.** The loophole paragraph states
honestly that a selector encoding its batch-1 decision in lenient vs.
strict thresholds is outside `F_A` and not ruled out.

**Proof.** Fix a blind pair `S, g` of length `h`, `B = h`, and large `n`
with `n >= C N*(B,L,2^{-ti})` and `U >= B` (possible since `N*` is finite
and `G B^4 ti <= nL`, `B <= n+L+1` put `B` in the defining set of `U`).
The header passes. Conditional on `R1`, for every selected coordinate
the clean profiles agree, so the batch-2 empirical mean is
Bernoulli`(pred_x(g))` under `S`; the union bound over at most `q`
coordinates gives rejection `<= 2^{-ti-1}` and acceptance
`>= 1-2^{-ti-1} > 2^{-ti}` (`ti >= 3`), contradicting Lemma W soundness.
Correct, and it uses no runtime property of the selector.

## 4. Item 3 - Theorem QL: PASS with repairs R1, R3

**Model.** Model Q is precise: binary simple necklaces of length
`m = L^2`, exact integer coordinate answers, deterministic decision
tree, cost `n1` per query, one output shape, randomised/aggregate/direct
access excluded. The pool count (J3) applies since condition (i)
`L^8 <= 2^{L-3}` holds for `L >= 4096` (I checked it exactly at the
grid and 4096). Correctness must exclude `S = [g]` (no shape separates a
class from itself); R1 adds that, consistent with the counting lemma,
which already says `S != [g]`.

**Counting.** `Bad_X` (unique `X`-profile) has `|Bad_X| <= (m+1)^{|X|}`;
there are at most `(Q'+1) N_c^{Q'}` sets, and the sufficient condition
`(Q'+1)(2m)[N_c(m+1)]^{Q'} < 2^m` against `|G| >= 2^m/(2m)` is correct.
The exponent chain uses `N_c(m+1) < 2^{5ell+12}`, `2m < 2^{2ell+3}`,
`Q'+1 <= 2^{2ell+3}`, `Q' <= L(ell+1)`, `4ell+6 < L` and
`P(ell) = 5ell^2+17ell+13 <= 2^ell` (`ell >= 12`, base 937 and the
positive difference `5ell^2+7ell-9`), giving exponent `< L*2^ell <= m`.
I verified the full integer inequality
`(Q'+1)(2m)[N_c(m+1)]^{Q'} < 2^m` at `L = 4096` exactly (no logarithms).

**Adversary and scope.** The zero-answer path queries `X_0`, outputs
`J_out`; with `X = X_0 union cells(J_out)`, `|X| <= Q'`, a matching
`S != [g]` follows the zero path and is not separated. R3 makes explicit
that an input consistent with the first `Q(L)+1` zero answers exists, so
the lower bound really is attained on an input. Bertrand is not used in
Theorem QL (it is used in Theorem Blind, where I checked it); the note
correctly presents QL as a lower bound in Model Q only, with no
word-RAM transfer.

## 5. Item 4 - Scope and imports: PASS with repair R4

Lemma W remains **OPEN**, O7 remains **OPEN**, E27 keeps its label, and no
other leaf is upgraded. The imports are used at their audited scopes:
Bernstein (J1) in the `tau_2` bound, L4D (J2) only in the `L <= 4` range,
the simple-pool count (J3) only in Model Q with condition (i), `N*`
finiteness (J4) in Theorem Imp-F. The one inaccuracy is the width-`L`
variance remark: the audited pinning is `Var(T_w) = Theta(V^L)` with
`V = 3307/3136`, while `alpha^2 = (59/56)^2` is only the crude upper-bound
base; and the obstruction is the audited Theorem P3 item 4 for the
studentised `Psi_W`/`Psi_N` forms, not a blanket noncentrality failure.
R4 corrects this in §6; it changes no theorem.

## 6. Item 5 - The finite verifier: PASS

`python3 docs/research/verify_506_lemmaw_select.py` prints
`OK (2917 exact checks)` in under 0.1 s. I read every block: [A]
coordinate counts and the `45L^3`/`64L^3`/`4L^3` bounds, [B] the threshold
induction and expansion, [C] prime instances and the union bound, [D] the
`h = 5, L = 3` fibre instance, [E] the Bernstein/threshold algebra, [F]
the query-counting grid and [G] dispatch instances. Each check is a real
exact integer/Fraction assertion on a stated finite claim; [G]'s
`not cond or U >= B` is paired with `cond`, so it is not vacuous. The
checks test the note's finite claims, not the general theorems (which are
proved in the note); that is the stated division of labour.

## 7. Repairs applied (this review branch, 2026-12-15)

- **R1 (Theorem QL correctness).** `counts_J(S) != counts_J(g)` is
  required for `S in G` with `S != [g]` (§0 and §4): no shape separates a
  truth from its own rotation class, and the counting proof already uses
  `S != [g]`.
- **R2 (`F_A` containment).** The Theorem A sentence now says that the
  test is in `F_A` when its threshold is fixed given `(g,x,n2,ti)` and
  satisfies the per-coordinate bound (e.g. `tau_2 < gamma/4`), not merely
  that it is below `gamma/4`.
- **R3 (Theorem QL adversary).** The bridge from "the zero path has
  `> Q(L)` queries" to "some input has `> Q(L)` queries" is made explicit
  via the counting lemma.
- **R4 (width-`L` import scope).** The variance base is corrected to
  `V = 3307/3136`, and the obstruction is attributed to the audited
  Theorem P3 item 4 for `Psi_W`/`Psi_N`.

## 8. Independent verifier

`python3 docs/research/verify_506_lemmaw_select_audit.py` prints
`OK (28020 exact checks)` in about 3 s. It shares no code with the
packet's verifier: exhaustive prime-window rank counts (and a composite
counterexample), exhaustive `D_L`-fibre checks, shape/coordinate
enumeration, the termwise polynomial bound and threshold induction,
Bertrand-interval prime instances with exact union bounds, the batch-2
threshold algebra with the `q`-union bound, the full integer
`(Q'+1)(2m)[N_c(m+1)]^{Q'} < 2^m` at `L = 4096`, an exhaustive small
analogue of the dispatch maximum plus exact fourth-root instances, and
the finite L4D instances at `L <= 4`. Its finite checks are instances;
the general statements remain the note's proofs.

Overall for merge into `optimal-noisy`: **PASS with repairs R1-R4**.
