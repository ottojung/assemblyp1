# Independent audit of `x10-remainder-506.md`: exact `NP1-home`/`SUPERLIN` members of `E_16`, a witnessed `E_16 cap T_16 \ E_15`, the sparse-inversion and alignment obstructions, and the exact remainder (#506 milestone 2, exactly `eps = 1/20`, gap-map leaves O4 and O5)

Status: **independent audit; PASS with repairs R-1--R-4, applied to the
audited note on this branch; not Lean-checked; no milestone completion; no
general lower bound.** Session 50, 2026-12-13, branch
`research/506-s50-x10remaudit-20261213`, based on
`origin/research/506-s50-x10rem-20261213` with `origin/optimal-noisy`
merged first (signed merge `32ab5bed`). The audited note is
[x10-remainder-506.md](x10-remainder-506.md) (branch
`research/506-s50-x10rem-20261213` at `1863b2db`): I did not write it and
I did not reuse its verifier code. Exactly `eps = 1/20` symmetric
substitution; the slice is `B = L`; no other noise rate is considered.

Companion finite verifier:
[`verify_506_x10_remainder_audit.py`](verify_506_x10_remainder_audit.py)
(standard library only; integers and `Fraction`s; no randomness; no
floating point in any decision or printed value; about 70 seconds; 29
recorded checks). Recorded output is in Section 9.

Labels as in the audited note: **proved** (argument from imported
statements), **imported audited**, **verified finite** (exact bounded
computation; evidence only), **reading** (an interpretation of a name that
has no proved definition in the repository), **open**.

## 0. Verdicts

| Item | Verdict |
|---|---|
| (a) `S_NP in P cap E_16` (`L = 2000`) and `S_SING in U cap E_16` (`L = 400`) | **PASS** |
| (b) `S400 in E_16 cap T_16 \ E_15`, `k* = 200`, `Phi_16 = 1`, `Phi_15 > 1` | **PASS** |
| Theorem C1 (exact-recovery spectrum branches of order `k(L)`) | **PASS with repair R-1** |
| Theorem C2 (alignment fails `(H)` on the marker family) | **PASS with repair R-2** |
| Census `L = 17, 18` and the imported `L = 19, 20` rows | **PASS** (all four rows recomputed) |
| Remainder display exact and disjoint | **PASS** |
| Epistemic labels | **PASS with repair R-3** |
| Prose count in Theorem A1's `E_16` paragraph | **repair R-4** |
| Gap-map leaves changing status | **none**: O4 and O5 stay **OPEN** (Section 8) |

## 1. Method and scope

I recomputed every membership, count, `Phi` value, anchor weight and
constant in the audited note from the definitions with my own code
([`verify_506_x10_remainder_audit.py`](verify_506_x10_remainder_audit.py)),
using exact integers and `Fraction`s only. My BEST count is an
independent matrix-tree determinant; I validated it against brute-force
Eulerian-circuit enumeration, and my adjacent-swap test against it, on all
primitive binary words `L = 4..9`, orders `2..4` (2,898 cases). No floating
point appears in any decision.

Taken as imported (not re-verified here): the audited definitions (I-DEF),
(I-P), (I-YARD), (I-FE), (I-H), (I-EUL), (I-T16); the `T_16` membership
of the four-marker family `S_m` for `m >= 182` modulo the recorded `REFL`
reading and its `k*(S_m) >= 6m-1` (I-K16, from the audited
[x10-k16-506.md](x10-k16-506.md)); and the recorded readings of `REFL`,
`C2odd`, `C3neq` (Section 7). The `E_16` branch's own correctness and
slice soundness are the audited t16 result, not re-proved here.

The audited note's claims are all at the slice `h = L`, in the scope lock
of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2). Nothing here is a general lower bound.

## 2. Item (a): the exact members of the two `E_16` intersections

### 2.1 `S_NP in P cap E_16` at `L = 2000`

I recomputed on the literal formula `S_NP(x) = G` at `x = 0`, `A` at even
nonzero `x`, `C` at odd `x`:

* `S_NP` is primitive (one `G`), has one defect from the `AC`-periodic word
  `V` (`p = 2`, minimal period), `2 | 2000`, `2p = 4 <= 2000`, and
  `4 ln 2000 < 4 * 77/10 < 2000` (I checked `2000 < 2^11` and
  `ln 2 < 7/10` by my own `atanh(1/3)` series with an exact tail), so
  `p <= H_max = sqrt(L/ln L)`: `NP1-home`.
* Not in `A`: `R1mult` fails at the 8-mers `CACACACA` and `ACACACAC`,
  each with total non-loop out-multiplicity `996` (so not `H_R1` and not
  `H_V`, whose `R1` conjunct holds at `L >= 100`); the `G` count is
  `1 < ceil(L/8) = 250` (not `H_ACAG^bal`); and the minimum anchor weight
  over the 9 unique 9-mers is exactly
  `167132989440001/10077696000000 > 1/20` (not `A_dag`).
* `k* >= 16`: the 15-windows repeat.
* `E_16`: `G_16(D_16(S_NP))` has 17 vertices (2 periodic plus the 15 defect
  15-mers containing `G`) and 18 edge types; the unique branch vertex is
  `(CA)^7 C`, and its 993 occurrences split into `992` copies of the
  2-edge block and one 16-edge block. Lemma 2.2 applies, and I also
  confirmed `Phi_16 = 1` directly by the exact BEST determinant on the
  17-vertex graph. So `S_NP in P cap E_16`.

**Repair R-4.** The note says the vertices are the two periodic ones "and
the 16 defect vertices containing `G`". There are 15 defect *vertices*
(15-mers containing `G`) and 16 defect *edges* (16-mers containing `G`);
the vertex count is 17. The count is not used in the proof, but the
sentence as written is wrong by one.

### 2.2 `S_SING in U cap E_16` at `L = 400`

On the literal word (400 letters, counts `A:30, C:165, G:204, T:1`):
primitive, `A^15 X' A^15 Y` with `X', Y` of length 185 differing only at
block position 46, where `X'` carries the unique `T`. The `T` has
multiplicity 1, so `S_SING in SING subset SUPERLIN` (no reading needed).
`L = 400 < 2000`, so `NP1-home` is empty by scope; `H_ACAG^bal` is empty at
`L < 1600`; `R1mult` fails at 131 vertices (not `H_R1`, not `H_V`); and
the minimum anchor weight over the 11 unique 9-mers is exactly
`43484882615767/839808000000000 > 1/20` (not `A_dag`). The 15-windows
repeat, so `k* >= 16`. `G_16` has the two-detour shape (`|Q| = 184` edges
of multiplicity 2, two 16-edge detours of multiplicity 1, all other
vertices forced, internally disjoint), so Lemma 2.1 gives `Phi_16 = 1`; my
adjacent-swap test independently finds no non-rotation swap at order 16.
So `S_SING in U cap E_16`.

## 3. Item (b): `S400 in E_16 cap T_16 \ E_15`

On the literal `S400` (400 letters, counts `A:30, C:179, G:191`): primitive,
`A^15 X A^15 Y` with `X, Y` of length 185 over `{C,G}` differing only at
block position 62. I recomputed `k*(S400) = 200` by checking every
`k = 9..200` (15-windows repeat; the 200-windows are the first pairwise
distinct).

* `E_16`: `G_16` has exactly the Lemma 2.1 shape with
  `u = CGGCCCGGGGCCCGC`, `w = GCGGGCGCCCGCCGC`, `|Q| = 184` (mult 2) and
  detours `[16, 16]` (mult 1), internally disjoint. So `Phi_16 = 1` by
  Lemma 2.1; my adjacent-swap test also finds no non-rotation swap.
* Not `E_15`: in `G_15` the vertex `A^14` occurs at positions
  `0, 1, 200, 201`; the adjacent excursion swap of the blocks at `0` and
  `1` is an Eulerian circuit (same 15-mer multiset) spelling a word that
  is not a rotation of `S400`. Hence `Phi_15 > 1` and `S400 notin E_15`.
  This is a direct finite proof, not a search.
* `RES \ H_R1` modulo the recorded readings: `R1mult` fails at `A^8` with
  non-loop out-multiplicity 2; `H_ACAG^bal` and `NP1-home` are empty at
  `L = 400` by scope; `S400` is not in `A_dag` (9 unique 9-mers, minimum
  anchor weight `150697253324563/1679616000000000 > 1/20`, argmin
  `GGCCCGCGG`); its counts `30, 179, 191, 0` exclude `SING`, and exclude
  `C2odd`, `C3neq`, `REFL` under the recorded readings (Section 7).
* Hence `S400 in T_16` (since `k* = 200 >= 16`).

This is a genuine strictness witness: `E_16 cap T_16 \ E_15` was empty in
every recorded census row before it, and it is nonempty at `L = 400`.

## 4. Item (c): Theorems C1 and C2

### 4.1 Theorem C1

**What is proved.** Fix a function `k(L)` with `16 <= k(L) <= L` and let
`F` be the branches that (i) compute `Dhat` at order `k(L)` by tensor
inversion of the empirical `k`-mer frequencies with rounding, (ii) output a
word determined by `Dhat` and coins independent of the reads and truth,
and (iii) certify completeness by the exact-recovery event
`E = {Dhat = D_{k(L)}(S)}`. Then no branch in `F` is `(P-complete)` on
`T_16` with a gate `<= C N*(B,L,2^-u)` uniformly in `B >= L`, `L`, `u >= 3`,
for any fixed `C`.

**The proof is correct.** For `L = 11m`, `m >= 182`, the four-marker pair
`S_m, rev S_m in T_16` (I-K16) has equal `D_j` for `j <= m`:

* If `k(L) <= m`, then on `E` (probability `>= 15/16` at `u = 3` under each
  truth) `Dhat` is the same `D`, so the output is `f(D, coins)` with the
  same coin distribution. Correctness `>= 7/8` for `S_m` forces
  `Pr_coins[f(D,.) = [S_m]] >= 13/16`; then under `rev S_m` the output is
  the wrong class with probability `>= 195/256`, contradicting `>= 7/8`
  (as `[S_m] != [rev S_m]`).
* If `k(L) > m`, the gate is at least
  `8 k^2 alpha^{2k} L (69/100) 4` and `N*(L,L,2^-3) <= 15000 L (3 + ln L)`;
  with `k >= m+1`, `alpha^{2k} >= (11/10)^m >= 1 + m/10`, the ratio grows
  like `m^3 / O(sqrt(m))` and exceeds any fixed `C` for large `m`. I
  recomputed the `m = 182` lower bound exactly (it exceeds `10^6`; the
  fraction has a 655-digit numerator).

**Repair R-1 (the definition of `F`).** As written, condition (iii) says
the certificate holds "at every gate `n >= C_B(k) L (ln 2)(u+1)`". The
actual dense inversion branch certifies exact recovery only at its own,
larger gate `C_B(k) L (ln 2)(u + 2k + 2)` (the t16 Lemma 3.1 union bound
at `v = u+1`), and a sparse branch at a larger gate still. So with (iii)
as written, `F` need not contain the very branches the theorem is meant
to rule out, and the theorem would not have the scope claimed in the
headline. Repair: (iii) should say that the branch's gate `n_q` satisfies
`n_q >= C_B(k) L (ln 2)(u+1)` and that `Pr[E] >= 1 - 2^{-(u+1)}` holds at
`n >= n_q`. With that, `F` contains the dense and sparse exact-recovery
branches, and the same proof goes through (case `k <= m` uses the
certificate at `n_q`, case `k > m` uses only the gate lower bound). This
is a formalisation repair, not a mathematical error in the case analysis.

**Scope.** After R-1 the theorem is stated no broader than proved: it
rules out exactly the exact-recovery tensor-inversion branches with order a
function of `L`, dense or sparse. It does not rule out read-dependent
order, approximate use of `Dhat`, whole-read likelihoods, or other
statistics; the note says so explicitly, and the coupling in case
`k <= m` indeed breaks for read-dependent `k` (the read law beyond `D_k`
separates the pair).

### 4.2 Theorem C2

**What is proved.** For every `m >= 182`, `S_m` (C at `{0,m,4m,10m}`, A
elsewhere, `L = 11m`) fails `(H)`: `W_1(S_m) > L/10`. The A-runs are
`m-1, 3m-1, 6m-1, m-1`, so the longest is `6m-1`; positions whose
`(k_a+1)`-letter window lies in it have `H_{k_a}(x,1) = 0` and contribute
`1`, so `W_1 >= 6m-1-k_a`.

**Repair R-2 (the `ceil` step).** The note writes "`k_a <= 11m/10`:
indeed `ln y <= y/10`". But `k_a = ceil(ln L) <= ln L + 1`, so
`ln L <= 11m/10` only gives `k_a <= 11m/10 + 1`. The conclusion survives
(the weaker bound still gives `W_1 >= 49m/10 - 2 > 11m/10`), and the exact
statement is true: `ln y <= y/10 - 1` for `y >= 2002` (the function
`y/10 - 1 - ln y` is increasing for `y > 10` and at `y = 2002` it is
`> 200 - 1 - 77/10 > 0` since `ln 2002 < 77/10`), so
`k_a <= ln L + 1 <= 11m/10`. I applied this repair in the note.

At `m = 182` I recomputed the exact sum `W_1 = 1299677218/660969` (with
`k_a = 8`) `> 2002/10`.

**Scope.** The alignment branch is `(P-complete)` only on
`(H) cap {L >= 100}` (I-H), so failing `(H)` excludes it. The theorem does
not claim anything about statistics other than alignment's `(H)` promise.

## 5. Census and independent recomputation

* Binary census, all primitive words: `L = 17`: 272 words with repeating
  15-windows, all with `Phi_15 = Phi_16 = 1`; `L = 18`: 396, same;
  `L = 19`: 1,216, same; `L = 20`: 2,200, same. The first two are the
  audited note's own rows; `L = 19, 20` are the rows it imports from the
  t16 verifier, and I recomputed them from scratch (same counts, same
  conclusion). This is exact finite evidence only, and all lengths are
  below 400.
* `w40` (imported row): `k* = 16`, `Phi_15 = 2`, `Phi_16 = 1`,
  independently recomputed.
* Marker `m = 16` (`L = 176`): primitive in both orientations,
  `k* = 95 = 6m-1`, `D_15 = D_16 = D_17` equal to the reversal's, exact
  `Phi_15 = 273819/4`, `Phi_16 = 246905/4`, `Phi_17 = 333/2`, and the
  adjacent-swap witnesses are exactly the excursion swaps at
  `C A^(k-2)` positions `0, 16` for `k = 15, 16, 17`.
* Marker `m = 182`: `k* = 1091 = 6m-1`, `D_16` equal to the reversal's,
  an order-16 non-rotation swap witness, and the exact `W_1` above.
* `E_k subset E_{k+1}` (Proposition 2.1) checked on all primitive binary
  words `L = 4..13`: no counterexample.
* Stress tests of the two structural lemmas used: on all primitive binary
  words `L <= 12`, orders `k <= 8`, every instance satisfying Lemma 2.1's
  two-detour hypotheses (4,318 instances) and every instance satisfying
  Lemma 2.2's single-branch hypotheses (14,324 instances) has
  `Phi_k = 1`. No counterexample; this is evidence for the lemmas'
  statements on top of their proofs, not a proof.

## 6. The remainder display

On `{k* >= 16}` the merged cover gives
`H_10 = A u H^(15) u T_16 u P u U`, where `T_16, P, U` are pairwise
disjoint, `P subset NP1-home`, `U subset SUPERLIN`, `T_16 subset RES \
H_R1`, and `H^(15) subset E_16` (Proposition 2.1). Hence
`H_10 \ (A u H^(15) u E_16) = (T_16 \ E_16) u (P \ E_16) u (U \ E_16)`,
and the three pieces are disjoint. I checked the identity and disjointness
on the admissible boolean assignments (with `T_16, P, U` pairwise disjoint
and `H^(15) subset E_16`), and that the display without the
`E_16` subtraction from `P` and `U` differs exactly when `E_16` meets `P`
or `U`. Both intersections are now realized (`S_NP`, `S_SING`), so the
t16 audit's repair R1 cannot be simplified. The three pieces are
genuinely shrunk: `S400` is in `T_16 cap E_16`, `S_NP` in `P cap E_16`,
`S_SING` in `U cap E_16`.

## 7. Epistemic labels

The note's labels are correct in kind: Theorems A1, A2, B, C1, C2 and
Lemmas 2.1, 2.2 are analytic arguments from the labelled imports; the
census, literal memberships, W1-shape checks, swap witnesses and anchor
weights are exact finite computations (evidence); the `L = 19, 20`
census rows and the marker `Phi` values are imported finite evidence
(which I independently recomputed, so their values are now confirmed,
though the audit of their source remains the t16 audit's); and
`T_16 \ E_16` is open.

**Repair R-3 (readings).** `SUPERLIN = SING u C2odd u C3neq u REFL`, and
the repository has no proved definition of `C2odd`, `C3neq` or `REFL`.
The note recorded the `REFL` reading but not the `C2odd`/`C3neq` ones. Its
exclusion of `S400` from them uses the recorded count-2 and count-3
readings, which the letter counts `30, 179, 191, 0` also exclude. I added
this to Section 1.1 and to the Theorem B sentences. Theorems A1 and A2 do
not depend on any of these readings (`S_SING` is in `SING` outright, and
`S_NP` is in `NP1-home`).

## 8. Repairs applied to `x10-remainder-506.md`

| Repair | Where | Change |
|---|---|---|
| R-1 | Section 5.2, definition of `F` (iii) | The gate `n_q` is at least `C_B(k) L (ln2)(u+1)`, and the exact-recovery certificate holds at `n >= n_q`; so `F` contains the real dense and sparse branches. |
| R-2 | Section 5.3, Theorem C2 proof | `ln y <= y/10 - 1` for `y >= 2002` (from `ln 2002 < 77/10`), hence `k_a = ceil(ln L) <= ln L + 1 <= 11m/10`. |
| R-3 | Status, Section 1.1, Theorem B (three places), ledger | Record that `C2odd` and `C3neq`, like `REFL`, are readings with no proved definition, and that Theorem B's `RES` membership uses them. |
| R-4 | Section 3.1, `E_16` paragraph | 17 vertices (2 periodic + 15 defect 15-mers) and 18 edge types, not "16 defect vertices". |

The note's status line and ledger now also record this audit and the
repairs. No repair changes a theorem's conclusion or a verifier assertion.

## 9. My finite verifier

`python3 docs/research/verify_506_x10_remainder_audit.py` (standard
library; integers and `Fraction`s only; no randomness; no floating point;
about 70 seconds; 29 recorded checks). It implements its own cyclic-window
utilities, BEST determinant (Bareiss over the integers), brute-force
Eulerian-circuit enumeration, adjacent-swap test, two-detour shape
decomposition, anchor weight, `R1mult` and census, and asserts every
number quoted above. Recorded output 2026-12-13 (the 130-digit `C_B(16)`
fraction is elided):

```
[H] ln 2 in (69/100, 7/10) by my own atanh(1/3) series (N=60, exact tail)
[H] ln 2000 < 11 ln 2 < 77/10 since 2000 < 2^11 and ln 2 < 7/10 (exact)
[A] K M = I exactly at eps = 1/20
[A] C_B(16) = <elided> reproduced; C_B(17) > C_B(16); C_B(20) > 2 C_B(16); alpha^2 > 11/10; alpha^366 > 10^8
[A] Theorem C1 case k > m: gate/N* lower bound at m = 182 exceeds 10^6 (exact Fraction, numerator has 655 digits)
[A] Theorem C2 repair: ln y <= y/10 - 1 at y = 2002 follows from ln 2002 < 77/10, so k_a = ceil(ln L) <= ln L + 1 <= 11m/10
[B] BEST = brute-force circuit enumeration and Phi==1 iff swap-unique on 2898 primitive binary cases L=4..9, orders 2..4
[B] Lemmas 2.1/2.2: on all primitive binary words L<=12, orders k<=8, 4318 two-detour instances and 14324 single-branch instances all have Phi = 1 (no counterexample)
[B] E_k subset E_{k+1} checked on all primitive binary words L=4..13 (no counterexample)
[C] binary L=17: 272 words with k*>=16, all in E_15 cap E_16 (recomputed here)
[C] binary L=18: 396 words with k*>=16, all in E_15 cap E_16 (recomputed here)
[C] binary L=19: 1216 words with k*>=16, all in E_15 cap E_16 (imported row, independently recomputed)
[C] binary L=20: 2200 words with k*>=16, all in E_15 cap E_16 (imported row, independently recomputed)
[D] S400 literal: L=400, primitive, A^15 X A^15 Y, X/Y differ only at block position 62, counts A:30 C:179 G:191
[D] k*(S400) = 200 exactly (15-windows repeat; first k with 400 distinct windows is 200)
[D] G_16 W1 shape: u=CGGCCCGGGGCCCGC, w=GCGGGCGCCCGCCGC, |Q|=184 mult 2, detours [16,16] mult 1, internal disjoint => Phi_16 = 1 by Lemma 2.1; my adjacent-swap test finds no non-rotation swap
[D] order-15 witness: adjacent excursion swap at A^14 occurrences 0,1 is an Eulerian circuit of G_15 spelling a non-rotation => Phi_15 > 1, S400 not in E_15
[D] R1mult fails at A^8 with non-loop out-multiplicity 2; exactly 9 unique 9-mers; min anchor weight 150697253324563/1679616000000000 > 1/20 (argmin GGCCCGCGG)
[E] S_NP(L=2000): primitive, one defect from the AC-periodic word (p=2, p|L, 2p<=L), and 4 ln L < 4*77/10 <= L gives p <= H_max = sqrt(L/ln L); hence NP1-home
[E] G_16(S_NP): unique branch vertex (CA)^7C, 18 edge types, excursions 992 x 2-edge block + 1 x 16-edge block => Phi_16 = 1 (Lemma 2.2; confirmed by exact BEST determinant)
[E] not A_dag (9 unique 9-mers, min weight 167132989440001/10077696000000 > 1/20); R1mult fails at CACACACA/ACACACAC with 996 (not H_R1, not H_V); G-count 1 < 250 (not H_ACAG^bal); 15-windows repeat (k* >= 16)
[F] S_SING literal: L=400, primitive, A^15 X' A^15 Y, X'/Y differ only at 46 with X'[46]=T, counts A:30 C:165 G:204 T:1 (T has multiplicity 1, so in SING)
[F] G_16 W1 shape (184 edges mult 2, detours [16, 16] mult 1) => Phi_16 = 1; my adjacent-swap test finds no non-rotation swap
[F] R1mult fails (131 vertices); 11 unique 9-mers, min anchor weight 43484882615767/839808000000000 > 1/20 (argmin GCGCCCTCG); 15-windows repeat (k*>=16); L=400<2000 so not NP1-home
[G] m=16 marker: primitive both orientations, k*=95=6m-1, D_15=D_16=D_17 equal to the reversal; exact Phi_15=273819/4, Phi_16=246905/4, Phi_17=333/2 > 1 (swap witnesses reproduced), so not in E_15, E_16, E_17
[G] m=182 marker: k*=1091=6m-1, D_16 equal to reversal, order-16 swap witness is a non-rotation (not E_16); exact W_1 = 1299677218/660969 > L/10 with k_a = 8
[X] t16 strictness witness w40 (L=40, imported row): k*=16, Phi_15=2, Phi_16=1 (independently recomputed)
[X] S400-seed SING variant lies in A_dag (min anchor weight 9889843736389/503884800000000 < 1/20, argmin GGGCCCGCT, 14 unique 9-mers): the note's recorded failed approach
[R] remainder identity H_10 \ (A u H^(15) u E_16) = (T_16\E_16) u (P\E_16) u (U\E_16) and disjointness checked on all 9 admissible assignments; the unsubtracted display differs on exactly the 2 assignments with E meeting P or U, both realized (S_NP in P cap E_16, S_SING in U cap E_16)

all checks passed (29 recorded checks)
```

## 10. Gap-map status

No gap-map leaf changes status. O4 (`X10'` decoder remainder at `B = L`)
and O5 (`X10'` slice `(P-sound)` at `B = L`) both stay **OPEN**: the note
closes none of `T_16 \ E_16`, `P \ E_16`, `U \ E_16`, or the full
`(P-sound)` for `B > L`. What it adds is recorded in
[m2-gap-map-506.md](m2-gap-map-506.md) Sections O4 and O5: the three `E_16`
intersections are nonempty (so the remainder display's subtractions are
not vacuous), `T_16 cap E_16 \ E_15` is nonempty at `L = 400`, and two
method obstructions delimit the frontier. The `T_16 \ E_16` leaf remains
open for read-dependent order, non-exact-recovery statistics and
non-spectrum statistics.

## Ledger

- **Question.** Is the unmerged #506 milestone-2 note
  [x10-remainder-506.md](x10-remainder-506.md) correct at exactly
  `eps = 1/20`, in the `X10'` slice `B = L`: the exact members of
  `NP1-home cap E_16` and `SUPERLIN cap E_16`, the `L = 400` witness of
  `E_16 cap T_16 \ E_15`, the two frontier obstructions, the census, the
  remainder display and the epistemic labels?
- **Result.** PASS with repairs R-1--R-4. Independently recomputed: all
  three witnesses' memberships (`S_NP`, `S_SING`, `S400`), `k*` values,
  `Phi` values, `R1mult` witnesses, anchor weights, the binary census at
  `L = 17..20`, the marker values, `W_1` at `m = 182`, and the constants in
  Theorems C1/C2. R-1 fixes the definition of the family in Theorem C1 so
  that it contains the real dense/sparse exact-recovery branches; R-2
  fixes the `ceil` step in Theorem C2; R-3 records the `C2odd`/`C3neq`
  readings; R-4 fixes a vertex count. No theorem's conclusion is changed.
- **Epistemic class.** Independent audit of a research note: proofs by
  review plus exact finite computations; not Lean-checked; the imported
  audited statements are not re-proved. Evidence only for the census; the
  readings are assumptions. No milestone completion and no general lower
  bound.
- **Assumptions.** Exactly `eps = 1/20`; the packet's read model, scope
  lock and `h = L` slice; the audited imports of the note's Section 1.1;
  the recorded `REFL`/`C2odd`/`C3neq` readings where `RES` membership is
  asserted; (I-K16) for the marker family's `T_16` membership.
- **Evidence.** Sections 2-7 and the 29 exact checks of
  [`verify_506_x10_remainder_audit.py`](verify_506_x10_remainder_audit.py).
- **Failed approaches.** Exhaustive small-word search for a counterexample
  to Lemmas 2.1/2.2 (none over 4,318 + 14,324 instances); a search for an
  `E_k` monotonicity counterexample (none for `L <= 13`); extending the
  census to `L = 19, 20` to break the imported rows (they reproduce); the
  unsubtracted remainder display (it fails exactly when `E_16` meets `P`
  or `U`, both now realized).
- **Recommended next packet.** Attack `T_16 \ E_16` with a read-dependent
  order or a non-exact-recovery statistic (e.g. circuit-list likelihood on
  a sparse `G_k` estimate) with a slice `(P-sound)` certificate at `O(nL)`;
  `P \ E_16` slice soundness (NP1-home) and `U \ E_16` at `O(nL)`.
- **Branch and commit.** `research/506-s50-x10remaudit-20261213`, based on
  `origin/research/506-s50-x10rem-20261213` with `origin/optimal-noisy`
  merged first; signed commits on the branch; see `git log`.
