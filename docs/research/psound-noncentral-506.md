# Psi_Z noncentrality without spread at 5% noise: an exact identical-9-spectrum counterexample at L = 10, general identical-read-law pairs, and the fibre-gate obstruction (#506, milestone 2, leaf O7)

Status: **research note, no Lean, no milestone completion, not independently
audited** (audit repairs R-1..R-4 of
[psound-noncentral-audit-506.md](psound-noncentral-audit-506.md) applied).
Session 50, 2026-12-13, branch
`research/506-s50-psound4-20261213`, based on `origin/optimal-noisy` at
`a7cd43ee`. It continues leaf O7 of
[m2-gap-map-506.md](m2-gap-map-506.md) §O7 after the cross-length note
[psound-crosslength-506.md](psound-crosslength-506.md), its audit
[psound-crosslength-audit-506.md](psound-crosslength-audit-506.md) and its
re-audit [psound-crosslength-reaudit-506.md](psound-crosslength-reaudit-506.md)
(R-8), and the non-spread note
[psound-nonspread-506.md](psound-nonspread-506.md) with its audit
[psound-nonspread-audit-506.md](psound-nonspread-audit-506.md) (Theorems Z,
Z2, N, repairs R-Z1..R-Z3, R-N1..R-N2, R-S1..R-S2). It answers that audit's
recommended items (ii) and (iii) and the packet goals (1)--(3) below; it
does not repeat the ruled-out routes (fixed-`tau` without spread,
raw-frequency checks, KEY-L positivity at `|g| > L`).

Exactly `epsilon = 1/20` symmetric substitution; no other noise rate.
Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion finite verifier:
[`verify_506_psound_noncentral.py`](verify_506_psound_noncentral.py)
(standard library only; integers and `Fraction` only; no randomness; no
floating point in any decision; 27 exact checks, under a second). It checks
the finite instances and constant arithmetic of §§2--4; it checks no
analytical proof.

Labels: **PROVED here** (argument in this note from the imports of §1.2),
**imported audited** (named note with an independent PASS audit, at that
scope), **VERIFIED FINITE** (exact bounded computation; for a concrete word
an exhaustive finite check is a proof for that instance), **OPEN**,
**REFUTED**, **OBSTRUCTED** (a named statistic or factored check family is
shown not to close, with an exact reason; not a refutation of the goal or
of the benchmark).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Noncentrality of `Psi_Z` at `C·N*` for every non-spread truth, every wrong candidate length, except identical-read-law pairs | **REFUTED as stated** (§2): at `L = 10`, `S = A^15 C` (`h = 16`, non-spread, in `C_506(10)`) and primitive `g = A^22 C A^8 C` (`m = 32`, also in `C_506(10)`) have identical normalised 9-spectra but different read laws. The gap is `0` at every width-9 coordinate, so the condition of Theorem Z(b) fails, and for every fixed `C > 0` (choosing the yardstick bound `B` large, §2.2) `Psi_Z` accepts `g` under `S` with probability `>= 7/8` at `n >= C N*(B,10,1/8)` |
| 2 | Identical-read-law pairs of different lengths, general `L` | **CHARACTERISED** (§3, Theorem R): if the shorter word is in `C_506(L)` then `m = b h`, `D(g) = b D(S) = D(S^b)`, and the longer word is never in `C_506(L)` (indeed a longer class member is impossible with any shorter partner). Such pairs exist for every `L >= 2` (Theorem E, two-run scaled blocks). No pair inside `C_506(L)` makes `N*` infinite or breaks a merged claim |
| 3 | Exact census, small `L` | **VERIFIED FINITE** (§3.3, verifier [C]): binary primitive necklaces `h <= 12`, `L = 2..5`; longer-in-class and both-in-class counts are `0` throughout, shorter-in-class examples exist at every `L` |
| 4 | Candidate-side O7 gate complete on all truths (goal (3), conditional on (1) and (2)) | **Premise (1) is false, so no such gate is stated.** Instead (§4): the natural candidate `Psi_Z ∧ fibre_L` is **REFUTED** (it accepts the §2 pair), and every factored check of the form *(candidate-only complete predicate) ∧ (Psi_Z width-9 event)* is **OBSTRUCTED** by the same pair. A separating check must use read information beyond the width-9 marginals; its uniform `C·N*` noncentrality is **OPEN** |

The honest summary: `Psi_Z`'s width-9 truncation, not only its variance, is
load-bearing. Studentisation removed the `L`-factor on the completeness
side (Theorem Z(a)), but at `L = 10` there are two distinct class words of
different lengths with the same normalised 9-spectrum and different read
laws, so no width-9 statistic can separate them and the noncentrality
condition fails identically. O7 stays **OPEN**.

## 1. Setting and imports

### 1.1 Benchmark and the check (source facts)

As in [psound-nonspread-506.md](psound-nonspread-506.md) §1.1/§2.1:
`C_506 = C_506(L)` is the class of primitive circular DNA words `S` of
length `h = |S| >= L` whose own-length `L`-spectrum fibre is a singleton
rotation class; reads are `n` iid oriented uniform-start length-`L`
windows of `S`, each coordinate independently substituted with probability
`1/20`: `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `lambda = 14/15`;
`q_S(y) = (1/h) sum_p prod_i K(S_{p+i}, y_i)`; `N*(B,L,delta)` is the
minimax requirement with a comparator that knows `B` but not `h`
([composition3-promise-506.md](composition3-promise-506.md) §1.2).
For a word `W` write `D_k(W)` for its cyclic `k`-mer count vector,
`P_W^{(k)} = D_k(W)/|W|`, and `p_W = P_W^{(L)}`, so `q_W = K^{⊗L} p_W`.

The studentised check `Psi_Z` of [psound-nonspread-506.md](psound-nonspread-506.md)
§2.1 is used verbatim: `k = min(9,L)`, `b = (31/28)^k < 3`,
`G' = 2^23`, `C_0 = 2^60`,
`U = max {v in [0, n+L+1] : G' v^4 u <= nL}` (for `delta = 2^-u`),
`z = ln(4·2^18/eps)`, `tau_w` the studentised threshold from the empirical
per-read variances `s_w^2`, and `Psi_Z` accepts `g` iff `m <= U` and
`|P_dec(w) - D_w(g)/m| <= tau_w` for every `w in Sigma^k`, where `P_dec`
is the deconvolved empirical `k`-mer frequency. Theorem Z(b) there states
soundness under the noncentrality condition: some `w` with
`|P_S(w) - P_g(w)| > 14 sqrt(sigma_w^2 z/n) + 26 b z/n`, where
`sigma_w^2 = Var(X_1(w))` is the per-read variance. Goal (1) of this packet
is whether that condition holds at `n >= C N*` for every non-spread truth
and every wrong candidate the check must reject, except identical-read-law
pairs (`q_S = q_g`, equivalently `p_S = p_g`).

### 1.2 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| (Z-a) | `Psi_Z` completeness: if `h <= U` then `Pr[accept a rotation of S] >= 1 - 2^-u` for every `n >= 1`, no spread hypothesis | [psound-nonspread-506.md](psound-nonspread-506.md) Theorem Z(a) as repaired R-Z1, audited PASS |
| (Z-b) | `Psi_Z` soundness under the displayed noncentrality condition | ibid. Theorem Z(b) as repaired R-Z2 |
| (X5-2) | `N*(B,L,2^-u) >= B^4 u/(52500 L)` for `B > L` | [composition3-promise-506.md](composition3-promise-506.md) §X5 item 2 (audited) |
| (OB) | `S = A^t C^{t+1}` (`t >= L`) is primitive and in `C_506(L)` | [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) §2 (OB) via its repair note Theorem OB (audited) |
| (LA-L) | a singleton-`L`-fibre truth has an `L`-mer occurring exactly once | [nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) §3 Lemma A item 3 (audited) |
| (Kinv) | `K` is invertible; `K^{-1} = (15/14) I - (1/56) J`, row absolute sum `31/28` | [psound-crosslength-506.md](psound-crosslength-506.md) §3.1 as repaired (audit R-1, re-audit R-8); verifier [A10] rechecks `K K^{-1} = I` |

No import is used outside its audited scope. In particular `X5(5)` (the
uniform upper bound, gap map O8) is not used, and no lower bound for the
benchmark is claimed. The counterexample of §2 is at the *true* scale
`n >= C N*(B,L,delta)` in the sense that only the lower bound (X5-2) on
`N*` is used to force the header `U >= 32`; no upper bound on `N*` is
assumed. Theorem Z(a) is imported, not re-proved.

## 2. Goal (1) refuted for Psi_Z: the identical-9-spectrum pair at L = 10

### 2.1 The pair and its exact properties

Fix `L = 10` (so `k = min(9,L) = 9 < L`) and

```
S = A^15 C                    (h = 16)
g = A^22 C A^8 C              (m = 32)
```

All of the following are exact; finite premises are **VERIFIED FINITE**
(verifier [A][D]; for these concrete words the exhaustive computations are
decisions, hence proofs for the instances).

* `S` and `g` are primitive, of distinct lengths `16 != 32` (verifier [A1]).
* `S, g in C_506(10)`. For `S` this is immediate once the Parikh vector is
  fixed: every binary word with 15 `A`s and one `C` is a rotation of `S`.
  For `g`, the 10-spectrum determines the Parikh vector (summing letter
  counts over all 10-windows gives 10 times the word letter counts:
  `A:300, C:20`, verifier [A5]), leaving 496 binary words; exhaustive
  comparison of their 10-spectra gives exactly the rotation class `[g]`
  (verifier [A7]; [A6] for `S`, 16 words).
* `S` is non-spread at `k = 9`: the exact noisy probability
  `Q_S(A^9) = 288720571697/1024000000000 > 1/10`
  (verifier [A8]; already the clean term
  `(7/16)(19/20)^9 <= Q_S(A^9)` exceeds `1/10`, [A9], since all other
  clean 9-mer contributions are nonnegative). The spread hypothesis of
  Corollary Z2 is `max_w Q_S(w) <= 1/L = 1/10`, so it fails at `S`.
* The normalised 9-spectra agree: `D_9(g) = 2 D_9(S)`, i.e.
  `P_g^{(9)} = P_S^{(9)}` (verifier [A2]). Directly: `S` has `A^9` count
  `7` and each of the nine single-`C` 9-mers
  `A^{8-j} C A^j` (`j = 0..8`) count `1`; `g` has `A^9` count `14`
  (from the `A^22` run; the `A^8` run contributes none) and each
  single-`C` 9-mer count `2` (once at each `C`, the neighbouring `A`-runs
  of lengths 22 and 8 both having length `>= 8`); there are no other
  9-mers. Normalised: `7/16` and `1/16` on both sides.
* The read laws differ: already at width 10,
  `P_S^{(10)}(A^10) = 6/16 != 13/32 = P_g^{(10)}(A^10)`
  (`S`: starts `0..5` in the `A^15` run; `g`: starts `0..12` in the
  `A^22` run, verifier [A3][A4]). Since `K^{⊗10}` is invertible (import
  (Kinv), verifier [A10]), `p_S != p_g` implies `q_S != q_g`. So the pair
  is **not** an identical-read-law pair: it is not covered by the
  exception in goal (1).

The same two-run scaling pattern works at width 9 for every
`a >= 15` (`S_a = A^a C`, `g_a = A^{a+7} C A^{a-7} C` have identical
normalised 9-spectra and `Q_{S_a}(A^9) > 1/10`; verifier [D1]), but only
`a = 15` has a short run of length `8 < 9`, which is what makes the
10-spectra differ ([D2]; for `a >= 16` both `A`-runs of `g_a` have length
`>= 9`, so every one-`C` 10-mer occurs at each `C` and the normalised
10-spectra also agree). Only
the concrete `a = 15` instance is used below, where class membership is
verified finitely.

### 2.2 Failure at every fixed C

**Proposition 2.1 (PROVED here modulo (Z-a) and (X5-2); finite premises
VERIFIED FINITE).** *For every fixed `C > 0` there are `B >= L = 10`,
`u = 3` and `n >= C N*(B,10,2^-3)` such that the noncentrality condition
of Theorem Z(b) fails for the truth `S` and the wrong candidate `g` of
§2.1, and `Pr_S[Psi_Z accepts g] >= 7/8`.*

*Proof.* Let `u = 3`, so `delta = 1/8`, `z = ln(4·2^18·8) > 0`. By (X5-2),
for `B > 10`, `N*(B,10,1/8) >= B^4·3/(52500·10) = B^4/175000`. Choose an
integer `B >= 32` large enough that, for every integer
`n >= C N*(B,10,1/8)`,

```
n >= 32   and   G'·32^4·3 <= n·10
```

(possible since both left requirements hold once
`C B^4/175000` exceeds two fixed thresholds, and `B^4` is unbounded;
verifier [A12] exhibits the thresholds for the sample values
`C = 1, 10^-6`). Then `v = 32` lies in `[0, n+L+1]` and satisfies the
defining inequality of `U`, so `U >= 32 >= m > h` by maximality of `U`.

Acceptance: on this branch both length headers pass, `P_dec` and `tau_w`
are the same functions of the reads for the two candidates, and
`D_w(g)/m = D_w(S)/h` for every `w in Sigma^9` by §2.1. Hence the events
`{Psi_Z accepts g}` and `{Psi_Z accepts S}` are the *same event* (as sets
of read tuples). By (Z-a) with `h = 16 <= U`,
`Pr_S[Psi_Z accepts g] = Pr_S[Psi_Z accepts S] >= 1 - 2^-3 = 7/8`.

Noncentrality: for every `w`, `|P_S(w) - P_g(w)| = 0`, while
`14 sqrt(sigma_w^2 z/n) + 26 b z/n > 0` (first term `>= 0`, second
`> 0` since `b, z, n > 0`; verifier [A11]). So no `w` satisfies the
condition of Theorem Z(b), at this `n`, for every `C > 0` (with `B`
depending on `C`). `[]`

Quantifier order (audit repair R-2): a gate at the target scale must work
for *every* `B >= L`, so the claim being refuted has the form "there is a
constant `C` such that for all `B >= L` the condition holds at
`n >= C N*(B,L,delta)`"; Proposition 2.1 proves exactly its negation
("for every `C` there is a `B` and an `n >= C N*` where it fails"). It does
not assert failure at one fixed `B` independent of `C`, and none is needed.

Consequences, stated exactly:

* The universal claim in goal (1) --- "the noncentrality condition holds
  at `C·N*` for every non-spread truth and every wrong candidate length,
  except identical-read-law pairs" --- is **false for `Psi_Z` as
  defined**, because the pair is non-spread, cross-length, both members
  are in `C_506(10)`, the read laws differ, and the condition fails at
  every fixed `C`. This does not contradict Theorem Z(b) (an implication
  whose hypothesis fails here) or Corollary Z2 (which assumes
  spectrum-separated candidates at width `k`).
* This is not a lower bound for the benchmark and does not rule out a
  different check: the read laws at `L = 10` do differ, so a statistic
  using width-10 (full-read joint) information can in principle separate
  this fixed pair at large `n`. What is ruled out is every check whose
  candidate comparison is through the width-9 spectrum only (§4).
* The obstruction is the truncation `k = min(9,L) < L`, already visible
  in the merged note's remark that the `L = 9` pair is also width-9-blind
  at `L = 10, 11, 12` ([psound-nonspread-506.md](psound-nonspread-506.md)
  §3.2). The new content here is that both members can be taken in
  `C_506(10)` (so a candidate-side fibre gate does not rescue `Psi_Z`,
  §4) and that the failure is at the true `C·N*` scale for every fixed
  `C`, with `B` (not `L`) sent large.

## 3. Goal (2): identical-read-law pairs in general

### 3.1 Characterisation

Two primitive circular words `S, g` of lengths `h < m` have identical read
laws at read length `L` iff `p_S = p_g`, i.e.
`D_L(g)/m = D_L(S)/h`, since `q = K^{⊗L} p` and `K^{⊗L}` is invertible
(import (Kinv)).

**Theorem R (PROVED here modulo (LA-L)).** *Let `L >= 2` and let `S, g` be
primitive circular words of lengths `h < m` with `q_S = q_g`.*

1. *(the longer word is never in the class)* `g notin C_506(L)`, with no
   hypothesis on `S` beyond primitivity (in fact irrelevantly).
2. *(shorter in the class forces integer scaling)* if moreover
   `S in C_506(L)`, then `h | m`, say `m = b h` with `b >= 2` an integer,
   `D_L(g) = b D_L(S) = D_L(S^b)`, and `[S^b] != [g]` lies in the
   width-`L` fibre of `g`; in particular that fibre is not a singleton.
3. *(no class pair)* consequently no two distinct-length words both in
   `C_506(L)` have identical read laws. (This is Proposition 4.1 of
   [nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md),
   recovered here from (LA-L) by the same unique-mer argument.)

*Proof.* (1) Suppose `g in C_506(L)`. By (LA-L) some `L`-mer `beta` occurs
exactly once in `g`. Equality of the normalised laws at `beta` gives
`D_L(S)(beta)/h = 1/m`, so `D_L(S)(beta) = h/m`. This is an integer in
`[0,1)`, impossible. (2) Suppose `S in C_506(L)`. By (LA-L) some `alpha`
occurs exactly once in `S`; equality gives `D_L(g)(alpha) = m/h`, an
integer, so `h | m`; write `b = m/h >= 2`. Proportionality at every `w`
gives `D_L(g) = b D_L(S)`. The `b`-fold repetition `S^b` (length `bh = m`)
has each of its `L`-windows repeated exactly `b` times, so
`D_L(S^b) = b D_L(S) = D_L(g)`. `S^b` is imprimitive (period `h`) and
every rotation of an imprimitive word is imprimitive, while `g` is
primitive; hence `[S^b] != [g]` are two rotation classes in the fibre of
`g`. (3) is (1) (or (2) applied to the shorter member). `[]`

In scaled-graph terms: such a pair is exactly a primitive Eulerian circuit
`g` in the rationally scaled spectrum multigraph `(m/h)·G_S` (which
requires `h/gcd(h,m)` to divide every `L`-mer count of `S`); if
`S in C_506(L)` the scale is a positive integer `b` and `S^b` is the
imprimitive circuit that witnesses non-singletonness. Conversely any
primitive Eulerian circuit `g != S^b` in `b·G_S` gives an
identical-read-law pair with `S`. So the longer word is in `C_506(L)` in
no case covered by the theorem: with a class shorter word it fails
singletonness (witness `S^b`); with a class longer word it fails
primitivity-compatible proportionality altogether (part 1 needs no
hypothesis on the shorter word).

### 3.2 Existence for every L

**Theorem E (PROVED here modulo (OB); finite instances VERIFIED FINITE).**
*For every `L >= 2` there is an identical-read-law pair `S, g` of distinct
lengths with `S in C_506(L)`, `g` primitive, `g notin C_506(L)`. Explicitly,
for any `t >= L+1`, `S = A^t C^{t+1}` (`h = 2t+1`) and
`g = A^{t+1} C^t A^{t-1} C^{t+2}` (`m = 2h`) satisfy `p_S = p_g`, hence
`q_S = q_g`; moreover `D_L(g) = 2 D_L(S) = D_L(S^2)`.*

*Proof.* `S in C_506(L)` is import (OB) (`t >= L`). All runs of both words
have length `>= t-1 >= L`. A cyclic length-`L` window in a word whose runs
all have length `>= L` contains at most one letter transition (spanning
three runs would contain a whole run of length `>= L` plus a letter on
each side). Hence every `L`-window is constant or has exactly one
transition, and the counts are: constant `A^L`: `S` has `t-L+1`, `g` has
`(t+1-L+1) + (t-1-L+1) = 2(t-L+1)`; constant `C^L`: `t-L+2` vs
`t-L+1 + t-L+3 = 2(t-L+2)`; each one-transition pattern `A^j C^{L-j}`
resp. `C^j A^{L-j}` (`1 <= j < L`): one per boundary of the relevant
direction, i.e. `1` in `S` and `2` in `g`. Thus `D_L(g) = 2 D_L(S)` and
the normalised laws agree; `D_L(S^2) = 2 D_L(S)` since `S^2` repeats each
window twice. Primitivity of `g`: its cyclic run lengths are
`(t+1, t, t-1, t+2)`. If `g = T^r` with `r >= 2` and `T` non-monochromatic
with `2s` circular runs, `g` would have `2sr = 4` runs, forcing
`(s, r) = (1, 2)` and run lengths `(x, y, x, y)`, contradicting
`t+1 != t-1`. Verifier [B1] checks primitivity, the doubled spectrum,
`[S^2] != [g]`, the unique `A^{L-1}C` in `S`, and (for `L <= 4`, [B2]) the
equality `q_S = q_g` directly over all `4^L` reads in integer arithmetic.
`[]`

This generalises the merged `L = 9` pair of Theorem N (which remains
correct as stated there) to every `L`, with the shorter word supplied by
the audited two-run import rather than by fibre enumeration. By Theorem R
the longer word is outside `C_506(L)`, as in Theorem N.

### 3.3 Effect on N* and on merged claims; census

*`N*` stays finite; no merged claim is broken (PROVED here modulo the
imports).* For fixed `B, L`, the class in the supremum defining
`N*(B,L,delta)` is finite (lengths `L..B` over a 4-letter alphabet), and
its members have pairwise distinct read laws: at equal lengths, equal
window laws would give equal `L`-spectra, hence (singleton fibre) the same
rotation class, and distinct classes then have distinct laws by
invertibility of `K^{⊗L}` ([nstar6-same-length-support-506.md](nstar6-same-length-support-506.md)
quantifies the separation once the window laws differ); at distinct
lengths by Theorem R(3) plus invertibility of `K^{⊗L}`. Every `q_S(y)` is
positive (`K` has all entries positive), so distinct laws have positive
Chernoff exponents in both directions; with finitely many rotation
classes, the maximum-likelihood estimator over the class errs with
probability at most the sum over pairs of `exp(-n c_{ST})`, which is
`<= delta` for some finite `n` (depending on `B, L, delta`). Hence
`N*(B,L,delta)` is finite for `delta <= 1/8`; no uniform upper
bound is claimed (that is `X5(5)`, still open). The pairs of Theorems R/E
do not touch `N*` because the longer member is outside `C_506(L)`. (If
the class were enlarged to all primitive words, the Theorem E pair would
force supremum error `>= 1/2`, i.e. `N* = ∞` for `delta < 1/2`; that
enlarged class is outside the scope lock and is not claimed anywhere
merged.) Merged statements checked, none broken: nstar8 Proposition 4.1
and `(US)` (class pairs only -- Theorem R is its proof), nstar6 (same
length), `X5` items 1--4 (minimax over `C_506(B)`), Theorem D of
[psound-crosslength-506.md](psound-crosslength-506.md) (sound only against
spectrum-separated candidates -- the §2 pair is the excluded case),
`Psi^sharp` (candidate header `|g| = L`), and the `L = 2` Proposition B3
(same phenomenon, already merged).

*Census (VERIFIED FINITE, verifier [C]).* Over the binary subalphabet
`{A,C}` (a DNA word's width-`L` fibre has its Parikh vector, so binary
words are tested in the full DNA class), all primitive necklaces of
lengths `2 <= h <= 12` (745 rotation classes) were grouped by normalised
width-`L` spectrum, and class membership was tested by exhaustive Euler
enumeration of the width-`L` spectrum graph:

| `L` | cross-length identical-`L`-spectrum pairs | shorter in `C_506(L)` | longer in `C_506(L)` | both in |
|---|---|---|---|---|
| 2 | 433 | 147 | 0 | 0 |
| 3 | 60 | 38 | 0 | 0 |
| 4 | 12 | 12 | 0 | 0 |
| 5 | 2 | 2 | 0 | 0 |

The vanishing longer/both columns are Theorem R in finite form;
shorter-in-class examples exist at every listed `L`, e.g.
(`AAC`, `AAACAC`) at `L = 2`, (`AAAC`, `AAAACAAC`) at `L = 3`,
(`AAAAC`, `AAAAACAAAC`) at `L = 4`, (`AAAAAC`, `AAAAAACAAAAC`) at `L = 5`
(verifier [C6]). The census is evidence for the listed finite range only;
the all-`L` statements are Theorems R and E.

## 4. Goal (3): the fibre gate does not rescue Psi_Z; factored checks obstructed

Goal (3) asks for a candidate-side O7 gate complete on all truths
including non-`R1` ones, conditional on (1) and (2) holding. Since (1) is
false for `Psi_Z`, no such gate is stated. The natural candidate extending
`Psi_Z` is nevertheless exactly analysable, and it fails:

**Definition (fibre gate).** `Phi_L(g)` accepts iff `g` is primitive,
`|g| >= L`, and the width-`L` fibre of `g` (words of length `|g|` with the
same cyclic `L`-spectrum) is a singleton rotation class -- i.e. iff
`g in C_506(L)` as a candidate word. `Phi_L` is complete on truths by
definition of the class (a rotation of a truth passes), including
non-`R1` truths such as the block word at `h = L = 30`
(`A^9 C A^9 G A^9 T`, in `C_506(30)` since `h = L`, but not `R1` at width
9; [psound-nonspread-506.md](psound-nonspread-506.md) §3.1). No `O(nL)`
decision procedure for `Phi_L` is claimed here (exhaustive Euler
enumeration is exponential in the worst case; a structural test from
Lemma A of [nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md)
is not proved sufficient in this note).

**Proposition 4.1 (PROVED here modulo (Z-a); finite premises VERIFIED
FINITE).** *The check `Psi_Z ∧ Phi_L` is complete for every truth with
`h <= U` but is not sound at any fixed `C·N*` scale: at `L = 10` it
accepts the wrong candidate `g` of §2 under the truth `S` with
probability `>= 7/8` whenever `n >= C N*(B,10,1/8)` with `B` as in
Proposition 2.1.*

*Proof.* Completeness: a rotation of a truth `S in C_506(L)` passes
`Phi_L` by definition and passes `Psi_Z` by (Z-a) when `h <= U`.
Failure: by §2.1 both `S` and `g` are in `C_506(10)`, so
`Phi_L(S) = Phi_L(g) = true` (the second by the 496-word Parikh
enumeration, verifier [A7]); the `Psi_Z` acceptance events for `S` and
`g` coincide, and Proposition 2.1 applies verbatim. `[]`

More generally the same argument obstructs every *factored* check of the
form `Phi(g) ∧ E(Y, P_g^{(9)})`, where `Phi` is any candidate-only
predicate complete on `C_506(L)` words (hence true on both `S` and `g`,
themselves class truths at lengths 16 and 32) and `E` is any acceptance
event depending on the candidate only through `m <= U` and the normalised
width-9 spectrum -- in particular any statistic built from the width-9
mer counts of the reads, studentised or not. On the §2 pair such a check
accepts `g` under `S` exactly when it accepts `S`. (The width-9 rigidity
gate `R1` does reject this `g` -- its width-9 fibre contains `[S^2]` --
but `R1` is incomplete on non-`R1` truths, as recorded in
[psound-nonspread-506.md](psound-nonspread-506.md) §3.3; the width-`L`
fibre gate is complete but accepts `g`. The two gates fail on opposite
sides of the completeness/soundness trade-off.)

Consequently a separating O7 check must use read information beyond the
width-9 marginals (for the §2 pair the width-10 laws already differ).
Whether such a check has uniform noncentrality at `C·N*` is **OPEN**: at
width `L` the per-read variance of a frequent coordinate is `Theta(1)`
rather than `O(1/L)`, the gap quantum is `1/(hm)`, and the support has
`4^L` patterns, so neither the spread argument (Corollary Z2) nor the
`|g|=L` guards apply; this is the same `L`-factor obstruction as in
[psound-crosslength-506.md](psound-crosslength-506.md) §5.3, now with the
additional exact blindness at every width `< L` exhibited in §2 for
class--class pairs.

## 5. What of O7 remains

O7/E27 stays **OPEN**. After this packet the open content is exactly:

1. **Beyond-width-9 soundness.** A check complete for every truth with
   `h <= U` (in particular at `C·N*` with `U >= L`) and sound against
   class candidates with `P_S^{(9)} = P_g^{(9)}` but `p_S != p_g`, such
   as §2 -- equivalently, uniform noncentrality for a width-`L` (or
   full-read) statistic at `C·N*`. Theorem Z(b)'s condition outside the
   identical-9-spectrum class is also still open in general (this packet
   refutes it *inside* that class at `L = 10`; the spread slice is
   Corollary Z2).
2. **Efficient fibre decision.** Whether `Phi_L` (or an equivalent
   completeness-preserving candidate predicate that rejects the §2 `g`
   only in conjunction with width-10 read evidence, which no
   candidate-only complete predicate can do, §4) is decidable in
   worst-case `O(nL)`.
3. The previously recorded items, unchanged: `U < L` completeness beyond
   the rigid `R1` slice; KEY-L positivity at `|g| > L`; the general
   Chernoff conversion; same-length non-`R1` completeness (gap map O4).

## 6. Finite verifier

`python3 docs/research/verify_506_psound_noncentral.py` (standard library
and `Fraction`; exact; no randomness; no floating point in any decision;
under a second) checks 27 items:

* **[A]** the §2 pair: lengths/primitivity; identical normalised
  9-spectra; different normalised 10-spectra at `A^10` (`6/16 != 13/32`);
  Parikh letter totals; `S, g in C_506(10)` by exhaustive Parikh-fibre
  enumeration (16 and 496 words); exact `Q_S(A^9) > 1/10` (non-spread);
  `K K^{-1} = I`; positivity of the Theorem Z(b) threshold at gap `0`;
  sample `U >= 32` thresholds at `C = 1, 10^-6` from (X5-2);
* **[B]** the Theorem E family on the grid `t = 3..10`, `2 <= L <= t-1`:
  primitivity, `D_L(g) = 2 D_L(S) = D_L(S^2)`, normalised equality,
  `[S^2] != [g]`, unique `A^{L-1}C` in `S`; direct `q_S = q_g` over all
  `4^L` reads for sample `(t, L)` with `L <= 4`; `S in C_506(t-1)` for
  `t = 3..7` by Parikh enumeration (the general case is import (OB));
* **[C]** the census of §3.3: 745 binary primitive necklaces `h <= 12`;
  identical-`L`-spectrum cross-length pair counts for `L = 2..5`
  (`433/147/0/0`, `60/38/0/0`, `12/12/0/0`, `2/2/0/0` =
  total/shorter-in/longer-in/both-in); one shorter-in-class example per
  `L`;
* **[D]** the identical-9 scaling family `A^a C` vs
  `A^{a+7} C A^{a-7} C` for `a in {15,16,20,30}` (primitive, identical
  normalised 9-spectra, `Q_S(A^9) > 1/10`; 10-spectra differ only at
  `a = 15`);
* **[E]** the `L = 2` regression pair `AACC` / `AAACCCAC`.

Recorded output (2026-12-13): `OK: all 27 psound-noncentral checks passed`.

The computations are evidence for the finite instances listed (and, for
the concrete words of §2, exhaustive decisions); the all-parameter
statements are Proposition 2.1, Theorems R and E, and Proposition 4.1
above, modulo the audited imports of §1.2.

## 7. Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock
(leaf O7): (1) does `Psi_Z`'s noncentrality condition hold at `C·N*`
uniformly for every non-spread truth and every wrong candidate length,
except identical-read-law pairs -- or is there an exact counterexample at
every fixed `C`? (2) When do different-length words have identical read
laws, when is the longer one in `C_506(L)`, and does any such pair inside
`C_506(L)` affect `N*` or merged claims? (3) If so, what is the
candidate-side O7 gate, complete on non-`R1` truths, with `O(nL)` time?

**Result.** (1) **Refuted for `Psi_Z`**: at `L = 10`,
`S = A^15 C` (non-spread, `C_506(10)`) and `g = A^22 C A^8 C` (primitive,
`C_506(10)`, different read laws) have identical normalised 9-spectra;
the gap is `0` at every coordinate, so the condition fails, and for every
fixed `C > 0` (with `B` chosen large via `X5(2)`) `Psi_Z` accepts `g`
under `S` with probability `>= 7/8` at `n >= C N*(B,10,1/8)`.
(2) Identical read laws (`p_S = p_g`) with `h < m` force: longer word
never in `C_506(L)`; if the shorter is in `C_506(L)` then `m = b h`,
`D(g) = b D(S)`, fibre contains `[S^b]`. Such pairs exist for every
`L >= 2` (two-run scaled blocks, Theorem E). No class-internal pair
exists, `N*` is unaffected (finite), and no merged statement is broken;
exact small-`L` census (binary, `h <= 12`) confirms longer/both counts
`0`. (3) The conditional gate is not stated because (1) fails:
`Psi_Z ∧ Phi_L` (width-`L` fibre gate) is complete but unsound on the §2
pair (both words are in `C_506(10)`), and every factored check
(candidate-only complete predicate ∧ width-9 event) is obstructed by the
same pair. O7 remains **OPEN**; a separating check must use beyond-width-9
read information with uniform `C·N*` noncentrality, which is open.

**Epistemic class.** New proof (Proposition 2.1 modulo audited
Theorem Z(a) and `X5(2)`; Theorem R modulo audited Lemma A unique-mer;
Theorem E modulo import (OB); Proposition 4.1) plus exact finite
constructions, exhaustive fibre decisions and census (`VERIFIED FINITE`).
Not Lean, no audit of this note, no benchmark lower bound, no milestone
completion.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented uniform-start common-length
reads; `N*` with a `B`-knowing comparator; `Psi_Z` as defined in
[psound-nonspread-506.md](psound-nonspread-506.md) §2.1 (`G' = 2^23`);
`u = 3` in §2; the imports of §1.2 at their audited scopes.

**Evidence.** §§2--4; `verify_506_psound_noncentral.py` (27 exact checks);
the audited notes of §1.2; the §3.3 census table.

**Failed approaches.** Proving the noncentrality condition from the
spread bound `sigma_w^2 <= 7/L` outside the spread slice (the bound is
false at the gap coordinate in general, and §2 shows the condition itself
fails identically at width 9). Rescuing `Psi_Z` with the width-`L` fibre
gate (complete, but both §2 words pass it). Rescuing with width-9
rigidity `R1` (rejects §2 `g`, but incomplete on non-`R1` truths).
Treating identical-9-spectrum pairs as identical-read-law pairs (at
`L > 9` they need not be: §2 read laws differ). Expecting a
candidate-only complete predicate to separate two class words (impossible
by completeness applied to the longer word as a truth).

**Recommended next packet.** (i) A beyond-width-9 studentised check
(width-`L` support-restricted or full-read) with uniform `C·N*`
noncentrality against class candidates identical at width 9 -- or an
exact obstruction showing the `L`-factor at width `L` cannot be closed at
`C·N*` uniformly. (ii) `Psi_Z` noncentrality outside the identical-9
class for non-spread truths (the remaining case split after §2).
(iii) An `O(nL)` decision procedure for the width-`L` fibre predicate
`Phi_L`, or proof that the Lemma A structural conditions decide it.
(iv) `U < L` completeness (Remark D3 of the cross-length note).

**Branch and commit.** `research/506-s50-psound4-20261213`, based on
`origin/optimal-noisy` at `a7cd43ee`; this note and
`verify_506_psound_noncentral.py` are committed on it (signed; see branch
history).
