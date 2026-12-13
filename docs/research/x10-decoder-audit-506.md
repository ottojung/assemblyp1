# Independent audit of the `X10'` decoder note: `H_R1`, the tag-12 `R1mult` Euler branch, slice `(P-sound)` at `3x10^12`, `O(nL)` and the conditional composite F12 (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, not the author's note. Overall verdict: PASS with
repairs (R-1 to R-4); no FAIL and no exact counterexample to any load-bearing
mathematical claim.** **Update 2026-12-13:** the imported strong guard
`Theorem SG` cited by Theorem F12 is now **OPEN** (Lemma CV refuted,
[lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)); the
conditional Theorem F12 remains a correct composition, but its `Psi_U` half is
conditional on an open statement. The audited note's Theorems A12, R12-C, R12-S and V12 are
correct arguments, and the conditional Theorem F12 is a correct composition
once the strong guard it cites is replaced by its audited form (the audit of
that guard is PASS with repairs R-1..R-6, none of which changes `Theorem SG`).
The two finite instances I could check independently -- the `RES cap H_R1`
word and the `h = L+1` witness facts -- are exact, the Section 6.2 set identity
is an exact Boolean identity (verified on all 32 membership patterns, a
complete test), and the shipped verifier's 60-line output reproduces
byte-for-byte. No Lean, no milestone completion, no general lower bound.
Exactly `eps = 1/20`; no other noise rate is considered.

Audited material (not on this branch, cited by branch and commit in plain
text): `docs/research/x10-decoder-506.md` (817 lines) and
`docs/research/verify_506_x10_decoder.py` (380 lines) at `7c204762` on
`origin/research/506-s50-x10dec-20261212`, based on `origin/optimal-noisy` at
`54056275`. Also audited by reference: `docs/research/full-read-bl-guard-strong-506.md`
at `cdcef49d` on `origin/research/506-s50-gstrong-20261212`, independently
audited (PASS with repairs R-1..R-6) by
`docs/research/full-read-bl-guard-strong-audit-506.md` at `668e40c5` on
`origin/research/506-s50-gsaudit-20261212`. My own tree is
`research/506-s50-x10audit-20261212` from `origin/optimal-noisy` at
`54056275`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).

Companion verifier for this audit:
[`verify_506_x10_decoder_audit.py`](verify_506_x10_decoder_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision; about 20 s).
It was written independently of the audited note's verifier and shares no
code with it. Recorded output is in Section 9.

Labels: **PASS**, **PASS with repair**, **FAIL** are verdicts on the audited
note's claims; **proved here** means re-derived in this audit; **imported
audited** means a named note with an independent audit at that scope;
**verified finite** means exact bounded computation, evidence for the listed
instances only; **open** is unchanged from the source notes.

## 0. Verdict table

| # | Packet item | Verdict |
|---|---|---|
| 1 | `H_R1` and the `R1mult` Euler decoder; `(P-complete)` at `c_R1 = 3x10^12`; true `N*` lower bound; uniform in `B >= L`, `delta` | **PASS** |
| 2 | Slice `(P-sound)` at `C0 = 3x10^12` for every length-`L` truth, including outside `H_R1`; exact search for a wrongly accepted certificate | **PASS** |
| 3 | Worst-case `O(nL)` on every input; length-blindness and `B`-blindness | **PASS** |
| 4 | Theorem F12: composition with `Psi_U`; `C0 <= 2^208`, `c <= 2^56`; only the audited form of the strong guard | **PASS with repair R-1** |
| 5 | The nonempty `RES cap H_R1` instance; the set identities; the open remainder | **PASS** |
| 6 | Imports inside their audited scope; status labels; finite checks as evidence only; shipped verifier output reproduced | **PASS with repairs R-1 to R-4** |

Overall: **PASS with repairs.** R-1 is a status label (the strong guard has
since been audited), R-2 and R-3 are a missing `N* >= 1` step and a sentence
outside the corollary's constant, R-4 is a definitional reading of `R1` that
should be named. No repair changes a theorem, a constant, a class or an
open/proved label of the audited note.

## 1. `H_R1`, the `R1mult` Euler branch, `(P-complete)` and `c_R1` (item 1) -- PASS

### 1.1 Definitions

`H_10 = {S in C_506 : |S| = L}`; `G9(D)` has 8-mer vertices and a 9-mer `c`
as an edge of multiplicity `D_c` from `c[0:8]` to `c[1:9]`; `R1mult(D)` says
that for every vertex the total multiplicity of its non-loop out-edges is at
most `1`; `H_R1(L) = {S in H_10 : L >= 10 and R1mult(G9(D(S)))}`. These are the
definitions of the audited note's Section 2, and they agree with the
multiplicity reading of `R1` recorded in the dispatch audit
([full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md) Section 2)
and in [full-read-bl-decoder-506.md](full-read-bl-decoder-506.md) Section 2.1.
See R-4 for the one definitional tension.

### 1.2 Theorem A12 re-derived

I re-proved the audited note's Theorem A12 independently. Let `D = D(S)` for a
primitive circular `S` of length `L >= 10` with `R1mult`. The support graph of
`G9(D)` is strongly connected (the cyclic word is a closed walk using every
edge) and balanced. With one vertex, all edges are loops at `a^8`, hence
`S = a^L`, contradicting primitivity; so there are at least two vertices. A
vertex with no non-loop out-edge has only loops leaving it, contradicting
strong connectivity. `R1mult` then gives exactly one non-loop out-edge
counting multiplicity at every vertex, and balance gives exactly one non-loop
in-edge. The non-loop edges are therefore a permutation of the vertices, and
strong connectivity forces a single cycle through all of them.

For any Euler circuit: it uses the non-loop cycle once, and at each vertex it
must traverse every loop before the unique non-loop exit, because after the
exit the unique non-loop in-edge is already used and the circuit never
returns. Loops at a vertex are all the same label `a^9` (a loop `c` satisfies
`c[0:8] = c[1:9]`, so `c` is constant). Hence the cyclic edge-label sequence
is forced by `D`: in cycle order, the loops with their multiplicities then
the non-loop edge. Every realization is an Euler circuit, so every word with
spectrum `D` is a rotation of `S`. Decidability: the support has at most `L`
entries (their multiplicities sum to `L`), so scanning it computes the
non-loop out-multiplicities in `O(L)` word operations. The greedy traversal of
Section 4.1 (loops first, then the unique non-loop exit, until `L` edges
return to the start) constructs such an Euler circuit whenever the checks
pass.

I found no gap in this argument. In particular the multiplicity reading is
essential: with only "at most one distinct non-loop out-edge", the reflection
mates of [full-read-bl-decoder-506.md](full-read-bl-decoder-506.md) Theorem R
pass `R1` but have two rotation-class realizations (the audited note's own
Remark after Theorem A12 says this), so the distinct-edge form would not be a
rigidity certificate.

### 1.3 `(P-complete)` and the true `N*` lower bound

Definition P ([composition3-promise-506.md](composition3-promise-506.md)
Section 3.2) asks for every `S in H_R1`, every `B >= |S|`, every integer
`u >= 3` and every `n >= N_R1(B,L,u)` with
`N_R1(B,L,u) <= c_R1 N*(B,L,2^-u)` that the branch returns a verified rotation
with probability `>= 1 - 2^-u`. Since `H_R1 subset H_10` has `|S| = L`, the
quantifier `B >= |S|` is `B >= L`, as the note states.

- Front end: `T_R1(u,L) = 14000 L(u+2) + 9800 L b`, `b = ceil(log2 L)`.
  Lemma T(iii) (`T_R1 >= 14000 L(u+1+ln L)`) is exactly (I-FE) at exponent
  `u+1`, because `u+2+(7/10)b >= u+1+ln L` follows from `ln L <= (7/10)b`.
  `ln L <= (7/10)b` follows from `b >= log2 L` and `ln 2 < 7/10`, which the
  verifier brackets exactly.
- Scale: `N*(B,L,2^-u) >= N*(L,L,2^-u) >= 10^-8 L(u+ln L)` by `X5(1)`
  (monotone in `B`) and `X5(3)`; this is the true lower bound, used in the
  correct direction. Lemma T(iv) gives
  `T_R1 <= 28000 L(u+ln L)`, so `T_R1 <= 2.8x10^12 N*`, and
  `c_R1 = 3x10^12` is valid. At the boundary `u = 3`, `L = 10`,
  `T_R1 = 1092000`, while `3x10^12 * 10^-8 * 10 * (3+ln 10) >= 3x10^4*10*5 =
  1.5x10^6` (using `ln 10 > 2`), so even the smallest case has margin.
- Probability: on the front-end good event (probability `>= 1-2^{-(u+1)}`),
  `Dhat = D(S)`, all checks pass, and Theorem A12 gives the rotation.
  `1-2^{-(u+1)} >= 1-2^-u`.

`B`-uniformity is immediate because `N_R1` does not depend on `B` and `N*` is
nondecreasing in `B`. `delta` is Definition P's `2^-u` form; the goal's
general `0 < delta <= 1/8` enters through `X2'(c)` at the composition level
(shift `s' = u - t in [3,4)`, factor `25`), which the note's Section 6.1 does.
No step uses `h` or `B`.

### 1.4 Finite evidence

My verifier exhaustively groups every binary word of length `10..16` and every
ternary word of length `10,11` by cyclic 9-mer spectrum and checks that every
`R1mult` spectrum with a primitive member has exactly one rotation class and
that the greedy reconstruction returns it: 97, 172, 317, 568, 1041, 1888,
3490 binary classes and 5874, 16038 ternary classes, zero failures. This is
finite evidence only; the all-`L` statement is Theorem A12.

## 2. Slice `(P-sound)` at `C0 = 3x10^12` (item 2) -- PASS

### 2.1 The argument

For `B = L`, `S in C_506` and `|S| <= B` force `|S| = L`. Fix `u >= 3` and
`n >= 3x10^12 N*(L,L,2^-u)`. Then
`n >= 3x10^12 * 10^-8 L(u+ln L) = 30000 L(u+ln L) >= T_R1(u,L)` by Lemma
T(iv), so the branch does not abstain for size (and `L >= 10` or it abstains).

Let `G` be the front-end good event at exponent `u+1`,
`Pr[G^c] <= 2^{-(u+1)}`. On `G`, `Dhat = D(S)`. If `R1mult(D(S))` fails, step 3
abstains. If it holds, then `S in H_R1` by definition (this is the key point
for truths outside `H_R1`: the branch can only emit when the truth itself
satisfies the home-class condition), and Theorem A12 says the forced traversal
output is the unique realization, a rotation of `S`; steps 4-5 emit only that
rotation class. Hence a verified wrong output is contained in `G^c`, of
probability `<= 2^{-(u+1)} <= 2^-u`. This is correct and covers every
length-`L` truth, inside or outside `H_R1`.

### 2.2 What "sound" can and cannot mean; exact search

`check_12` alone is deliberately not sound: Definition V assumes no
soundness of `VERIFY_u`, and `check_12` compares the payload only with the
recomputed front end and with `g`, never with the truth `S`. Concretely, for
any primitive `g` with `R1mult(D(g))` and any read multiset whose front end
returns `D(g)`, `check_12` accepts `(g, D(g))` even if the truth is a
different length-`L` word. The guarantee is the branch's probabilistic
`(P-sound)` above, not pointwise acceptance; no deterministic read multiset
can refute a probability bound.

For a deterministic counterexample to the branch one would need two primitive
length-`L` words `S != g` with `D(S) = D(g)` and `R1mult(D(S))`; Theorem A12
(and my exhaustive small-alphabet census) says none exists. I also checked
the exact search on the certificate side: no `R1mult` spectrum in the binary
`L=10..16` or ternary `L=10,11` censuses has two rotation classes. I could not
build a wrongly accepted certificate on the slice.

One residual observation, not a defect: the bound is `2^{-(u+1)}` for the
front-end failure but the theorem states `2^-u`, which is weaker and correct.

## 3. Worst-case `O(nL)`, length-blindness, `B`-blindness (item 3) -- PASS

The branch input is `(n, L, reads, u)`; neither `h` nor `B` appears anywhere.
Steps 2-6 use only `L`, the reads and `u`. Work:

- step 1: `O(1)` plus the empty default output; below the gate nothing else runs;
- step 2: (I-FE) is `O(nL)` by Theorem A1 of
  [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
  (deterministic, `O(nL)` word-RAM, `O(L)` words), plus `O(4^9)` for the vector,
  an absolute constant absorbed in the `O(nL)` constant for `nL >= 2` and
  `O(L)` at `n = 0`;
- step 3: scanning `4^9` entries and the support, `O(4^9 + L)`;
- step 4: at most `L` edge emissions, `O(L)`;
- step 5: primitivity by a prefix-function period test and the 9-mer spectrum of
  `g`, both `O(L)`;
- step 6: the sparse payload, `O(L)`.

Total `O(nL)` with an absolute constant for `n >= 1`, and `O(1)` at `n = 0`
(the scope allows `O(nL + L)` there). The verifier `check_12`: shared envelope
rejects in `O(1)` when `n < L`; otherwise `|g| L <= 3nL` (shared-verify Theorem
2.2), the core is `O(nL)`, caps are `O(L)` fields, the (I-FE) recomputation is
`O(nL)`, and the traversal is `O(L)`. No enumeration and no work guard. I
checked the `4^9 <= 4^9 nL` absorption and the `L^2 <= nL` envelope on a grid;
both hold.

## 4. Theorem F12 and the strong guard (item 4) -- PASS with repair R-1

### 4.1 The composition

`out12^SG` at exponent `u` runs `out12` at `u+1` and `Psi_U` at `u+1`, and
emits only if both succeed. Work `O(nL)`.

`(P-complete)`: `N = max(T_R1(u+1,L), 2^29 L(u+1+ln L))`. The branch term is
`T_R1(u+1,L) <= 28000 L(u+1+ln L) <= 28000*(4/3) L(u+ln L)` and the guard
term is `2^29 L(u+1+ln L) <= 2^29*(4/3)L(u+ln L)`, using
`u+1+ln L <= (4/3)(u+ln L)` for `u >= 3` (exact linear check). Since
`N* >= 10^-8 L(u+ln L)`, the larger coefficient is
`(4/3)*2^29*10^8 = 7.158...x10^16 <= 2^56 = 7.205...x10^16` (margin about
0.7%), so `N <= 2^56 N*`. Failure `2^{-(u+1)} + 2^{-(u+1)} = 2^-u`.

`(P-sound)`: let `n >= 2^208 N*(B,L,2^-u)`. If `|S| = L`, a wrong verified
composite output requires a wrong `out12` output at exponent `u+1`; the slice
argument needs only `n >= T_R1(u+1,L)`, and
`n >= 2^208*10^-8 L(u+ln L) >= 37334 L(u+ln L) >= T_R1(u+1,L)` (since
`(4/3)*28000 = 37333.33... <= 37334`). If `|S| > L`, it requires some
length-`L` `g` accepted by `Psi_U` at exponent `u+1`; strong soundness needs
`n >= 2^200 N*(B,L,2^{-(u+1)}) <= 5*2^200 N*(B,L,2^-u) <= 2^208 N*(B,L,2^-u)`.
Union `2^-u`. Neither `C0 <= 2^208` nor `c <= 2^56` is tight, but both are
correct.

I also checked that the mechanism needs the strong form: `Psi_U` accepts a
homometric wrong candidate under a length-`L` truth (Section 8 of the strong
note), so the `|S| = L` bullet genuinely needs the branch's own slice
certificate, and the `|S| > L` bullet genuinely needs `Pr[exists g accepted]`,
which the weak form (fixed `g`) does not give. The audited note's statement of
this is correct.

### 4.2 The strong guard's audited form and R-1

The audited note cites the strong guard at `cdcef49d`, before its audit, and
labels it UNAUDITED. The independent audit at `668e40c5` gives **PASS with
repairs R-1..R-6**. None of the six repairs changes `Theorem SG`:

- R-1 rewrites the proof of Lemma SPLIT (no statement changes);
- R-2, R-3 and R-5 concern the strong note's Section 8 (`X10'` "iff",
  `U_aud'''` justification, `(O3)` conflation), not `Theorem SG`;
- R-4 is a scope label on the import `(I-LET1)` inside the strong note's proof
  (the general-centre identity was re-derived and checked in the audit);
- R-6 is one verifier line (`*3` should be `*6`).

So Theorem F12 uses `Theorem SG` at the same scope as the audited form; only
the status label is stale. I verified that no use in F12 depends on the
repaired sentences: F12 uses completeness at `|S| = L` and strong soundness
for `|S| > L`, both of which are exactly `Theorem SG`'s clauses. The strong
note's own Section 8 status lines are not used by the audited note.

## 5. The `RES cap H_R1` instance and the set identities (item 5) -- PASS

### 5.1 `S = A^700000 C^800000`, `L = 1500000`, lies in `RES cap H_R1`

`H_R1`: the cyclic 9-mer types are `A^9` (699992), `C^9` (799992) and the 16
junction types `A^j C^{9-j}`, `C^j A^{9-j}` (`1 <= j <= 8`, one each); the 8-mer
types are `A^8`, `C^8` and 14 junction types. At `A^8` the only non-loop exit
is `A^8 C`, at `C^8` it is `C^8 A`, and every junction vertex has a unique
successor, so `R1mult` holds. Primitivity: the cyclic word has exactly two
letter transitions, and a `d`-periodic word with `d < L` has `0` or at least
`2L/d > 2` cyclic transitions. So `S in H_R1`.

`RES = H_10 \ (COVER_anchor u SUPERLIN u A_dag)`:

- not `H_V`: exact `W_1 = (L-30) + 30 beta > L/10` with `beta = 29/813` and
  `k_a = 15 = ceil(ln L)` (the two boundaries are at distance `> 14`, so no
  window contains both). Hence `max_{d != 0} W_d > L/10` and `(H)` fails;
  with `L >= 100` and `R1` this excludes `H_V` (`{L <= 9}` is impossible);
- not `H_ACAG^bal`: `G`-count `0 < ceil(L/8)`;
- not `NP1-home`: `L >= 2000`, and a total-1 representation with period `q|L`
  would differ from a `q`-periodic word at one position, forcing
  `D_q(S) <= 2`; but `D_q(S) = 2q >= 4` for `2 <= q <= min(x,m)` (the fold
  period is `< 1000 < min(x,m)`), and `q = 1` would force letter counts
  `(L-1,1,0,0)` up to permutation against `(x,m,0,0)`. My verifier checks the
  majority-fold defect is `> 1` for all 41 divisors `q <= 1000` of `L`, which
  covers `q <= sqrt(L/ln L) < 1000`;
- not `SUPERLIN`: no letter count is `1`, `2` or `3`; the reflection mates have
  a three-marker letter (Proposition R of the anchor note), so `(x,m,0,0)`
  excludes them too;
- not `A_dag`: `L > 4^9` and `A_dag` is defined only for `L <= 4^9` (also
  every unique 9-mer has exact `W > 1/20`, margin `(s-8)(60^-4+60^-5)` with
  `s = 700000`).

All of this is checked exactly in my verifier (type formulas against brute
force, `R1mult`, `W_1`, the fold defects, the anchor weights, and the forced
traversal returning a rotation of `S`). The note's "first `O(nL)` verified
slice decoder on a `RES` word beyond `4^9`" is a priority claim I cannot
verify; it is not used by any proof.

### 5.2 The identity

With `U = H_10`, `V = H_V u H_ACAG^bal`, `C = COVER_anchor = V u NP1-home`,
`VC = V u A_dag u H_R1` and `RES = U \ (C u SUPERLIN u A_dag)`,

```
U \ VC = (RES \ H_R1)
        u ((SUPERLIN \ C) \ (A_dag u H_R1))
        u (NP1-home \ VC).
```

I checked this directly: an element of `U` is in `U \ VC` iff it is outside
`V`, `A_dag` and `H_R1`; if it is in `NP1-home` it is in the third piece, else
if it is in `SUPERLIN` it is in the second (it is outside `C`), else it is in
`RES` and in the first. Conversely each of the three pieces lies in `U \ VC`.
The three pieces are pairwise disjoint (`RES` is outside `SUPERLIN` and
`NP1-home`; the second is inside `SUPERLIN` and outside `C`, the third inside
`NP1-home subset C`). This is an exact Boolean identity; my verifier checks it
on all 32 membership patterns of the five sets, which is a complete test for a
set identity (not merely finite evidence). It also reproduces the anchor
identity `OPEN = RES u (A_dag \ C) u (SUPERLIN \ C)`.

The description of the remainder in Section 6.2/7 matches the packet's:
`(RES \ H_R1)`, `((SUPERLIN \ COVER) \ (A_dag u H_R1))`, `(NP1-home \ VC)`.
Each is plausibly still open (no `O(nL)` verified slice decoder on the first,
only superlinear pair decoders on the second, only a partial folding
certificate on the third); these are status statements inherited from the
anchor and near-periodic audits, not re-proved here. The remainder statement
is conservative: any part that were later closed would only shrink it.

## 6. Imports, labels, finite evidence, shipped verifier (item 6) -- PASS with repairs

### 6.1 Imports used and spot-checked

| Import | Checked against | Verdict |
|---|---|---|
| (I-YARD) `X5(1)`, `X5(3)`, `X2'(c)` | [composition3-promise-506.md](composition3-promise-506.md) Section 4 | in scope: `N*` monotone in `B`, `N*(L,L,delta) >= 10^-8 L(t+lnL)`, `N*(t+s') <= 5^{ceil(s'/2)} N*(t)` |
| (I-FE) | [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) Theorem A1: deterministic, `O(nL)`, `n >= 14000 L(t+lnL)` | in scope |
| (I-R1) | [full-read-dispatch-506.md](full-read-dispatch-506.md) Theorem A plus its audit Section 2 (PASS with proof repairs; multiplicity reading) | in scope; multiplicity form re-derived here |
| (I-ANCH) | [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Theorems A, V, Corollary V.1 and [full-read-bl-anchor-reaudit-506.md](full-read-bl-anchor-reaudit-506.md) | in scope (`C0 = 3x10^13`, tag 11) |
| (I-SHORT) | [short-read-shared-verify-506.md](short-read-shared-verify-506.md) Theorems 2.4-2.6: `C0 = 2^4096`, `c_q = 2^4140` | in scope |
| (I-VACAG) | [shared-verify-composition-506.md](shared-verify-composition-506.md) Sections 3.1, 4.5 and its audit (PASS; `C_BL = 3x10^14`) | in scope |
| (I-REF) | [full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md) Sections 3-5 plus [full-read-bl-anchor-soundness-audit-506.md](full-read-bl-anchor-soundness-audit-506.md) Section 5 | in scope; the tag-12 application re-derives the extra checks |
| (I-DECOMP) | anchor Section 5.2 as corrected plus the re-audit Section 3 | in scope (inclusion, identity as displayed) |
| (I-SG) | strong guard at `cdcef49d`, now audited at `668e40c5` | **label stale, R-1**; `Theorem SG` itself unchanged |

`(I-REF)` deserves one more word. Its Theorem 1 is stated for tag 11, and its
mechanism is the cyclic front end on a length-`401` truth. The audited note
re-applies it to tag 12. I checked that on the event `Dhat = D(S')`
(probability `>= 1-1/32` at `n >= 10^14`), `out12` accepts `S'`: `S'` is
primitive, `R1mult(D(S'))` holds, and `D(S')` has the unique realization
`[S']` by Theorem A12. My verifier rechecks the finite facts (`A^9` unique,
`R1mult`, `W(A^9) <= 1/20`) and the mixture rounding: I recomputed
`E[Dhat] = (392 D(S') + 9 D(A^8 C^{392}))/401` from the exact clean read
spectra and confirmed every coordinate rounds to `D(S')` with distance at
least `383/802` from a half-integer. The concentration itself is the imported
audited Chebyshev argument (soundness note Lemma 3.3), not re-proved here.

### 6.2 Status labels and evidence classes

- **R-1:** `(I-SG)` is labelled UNAUDITED in Section 1.2 and "unaudited" in
  the title and Section 5; the audit now exists (PASS with repairs R-1..R-6).
  The word "conditional" remains correct -- a theorem imported from another
  note is still an import -- but "unaudited" should be "audited".
- The note's own status "not independently audited" is honest for the note as
  written; this audit supersedes it only for the items above.
- Every finite computation is labelled evidence, not proof: Section 9 says so
  explicitly, and Section 0's theorems are the all-parameter statements. My
  verifier's computations are likewise finite evidence.
- No import is used outside its audited scope in a proof, with the one
  labelling caveat R-1.

### 6.3 Shipped verifier reproduction

I extracted `verify_506_x10_decoder.py` at `7c204762` from the object store
and ran it: 60 `[ok]` blocks, `OK: all x10-decoder checks passed (60 blocks)`,
and `diff` against the note's recorded Section 9 block is empty
(EXACT-MATCH), including `W(A^9) for S' =
341616813559703/10077696000000000 (~0.0339)`.

## 7. Exact repairs

- **R-1 (status label; item 4 and item 6).** Section 1.2, the title/status
  phrase "conditional on the unaudited strong guard" and Section 5's
  "(Section 1.2, **unaudited**, audit running)": replace "unaudited" by
  "independently audited (PASS with repairs R-1..R-6; `Theorem SG` unchanged)"
  and cite `docs/research/full-read-bl-guard-strong-audit-506.md` at
  `668e40c5` on `origin/research/506-s50-gsaudit-20261212` alongside the strong
  note at `cdcef49d`. No statement changes.
- **R-2 (missing step; item 6).** Section 6.1: "7.5x10^14 <= 4x10^15 <= n"
  uses `N* >= 1`, which is not displayed. Either add the one-line proof (zero
  reads cannot separate `A^{L-1}C` from `A^{L-1}G`, both in `C_506`, so the
  minimax error at `n = 0` exceeds `1/8`), or write the intended chain
  `N_q(u) <= 25 c_q N*(delta) <= 4x10^15 N*(delta) <= n`.
- **R-3 (sentence outside its constant; item 6).** Section 6.1 ends "For
  `L<400`, (I-SHORT) alone covers every slice truth (no new constant is
  introduced here)". At the corollary's hypothesis `n >= 4x10^15 N*` this is
  not implied: `SHORT` needs `2^4096 N*`. Either drop the sentence (the
  corollary is stated for `L >= 400`) or say that `SHORT` covers at its own
  `C0 = 2^4096`, and that for `L < 400` the four-branch selector already
  covers `VC` via `V` and `out12` at `4x10^15 N*`.
- **R-4 (definition to name; item 1 and item 5).** The note says "`R1mult` is
  the multiplicity form of `R1`", while the dispatch note's literal definition
  of `R1` is "at most one non-loop out-edge" (distinct) and its audit Section
  2 reads it with multiplicity (as does the decoder note Section 2.1). Under
  the audited multiplicity reading, `H_R1 = R1 cap H_10` and the ledger's
  "hence `R1 cap RES`, `R1 cap SUPERLIN`, `R1 cap NP1-home`" is correct. Under
  the literal distinct-edge reading, `R1` strictly contains `H_R1` (the
  reflection mates) and the ledger must say `H_R1 cap ...`. Name the reading
  explicitly in Section 0.

## 8. Attempts to break the claims (all failed)

- *Find a second rotation class with an `R1mult` spectrum.* Exhaustive for
  binary `L = 10..16` and ternary `L = 10,11`: none. The proof of Theorem A12
  shows none can exist.
- *Defeat the slice-soundness proof at a truth outside `H_R1`.* If
  `R1mult(D(S))` holds the truth is in `H_R1` by definition; if it fails the
  branch abstains on the good event. The only escape is the front-end bad
  event, which is the bounded one.
- *Make the certificate accept a wrong word on the slice deterministically.*
  `check_12` does accept wrong certificates in isolation (it never sees the
  truth), but that is Definition V's design; a branch counterexample would
  need two genomes with one `R1mult` spectrum, which does not exist.
- *Break the `RES` membership of the instance.* Tried `H_V` (exact `W_1`),
  `H_ACAG^bal` (`G`-count), `NP1-home` (all 41 fold divisors and `q = 1`
  counts), `SUPERLIN` (letter counts, reflection three-marker), `A_dag`
  (`L > 4^9` and all 16 anchor weights). All fail; the word is in `RES`.
- *Make the set identity fail.* It is a Boolean identity; all 32 membership
  patterns pass.
- *Find a constant that fails.* `2^208 >= 5*2^200`, `(4/3)*2^29*10^8 <= 2^56`,
  `125*3e13 <= 4e15` and the linear implications all hold with margin; the
  tightest is the `2^56` one at about 0.7%.
- *Break F12's case split.* `|S| < L` is impossible in `C_506`; `|S| = L` and
  `|S| > L` are exhaustive; the guard soundness clause is only used for
  `|S| > L`, where it is stated.

## 9. Finite verifier

`python3 docs/research/verify_506_x10_decoder_audit.py` (standard library and
`fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness;
no floating point in any decision; about 20 s). It checks: `[A]` the `ln 2`
bracket by the alternating harmonic series (a different series from the
shipped verifier) and the `e` bracket by the factorial sum; `[B]` every
constant of Theorems R12-C/R12-S/F12 and of the Section 6.1 selector with
exact integers; `[C]` the two linear threshold implications and the
`b = ceil(log2 L)` grid; `[D]` the two-run 9-mer and 8-mer type formulas
against brute force on `9 <= x,m <= 17`; `[E]` the `RES cap H_R1` instance
(`R1mult`, primitivity by transition count, letter counts, exact `W_1 > L/10`,
`G`-count, all 41 fold divisors, `L > 4^9`, all 16 anchor weights `> 1/20`,
forced traversal returns a rotation); `[F]` the exhaustive `R1mult` spectrum
census for binary `L = 10..16` and ternary `L = 10,11` (single rotation class
and greedy reconstruction); `[G]` the two set identities on all 32 membership
patterns; `[H]` the witness `S' = A^9 C^391` facts and the exact mixture
rounding with the `383/802` margin; `[J]` the singleton own-length fibre for
binary primitive words `L = 2..8` and `A^{L-1}C in R1mult` for `L = 10..30`.

Recorded output 2026-12-13:

```
[ok] [A] ln2 > 69/100 (alternating harmonic)
[ok] [A] ln2 < 7/10 (alternating harmonic)
[ok] [A] e > 27/10 (factorial sum)
[ok] [A] e < 68/25 (factorial sum + tail)
[ok] [A] e^2 < 10 hence ln 10 > 2
[ok] [A] e^15 > 1500000 hence ln L < 15
[ok] [B] 28000*10^8 <= 3e12 (c_R1)
[ok] [B] 3e12*10^-8 >= 28000 (slice)
[ok] [B] 2^208*10^-8 >= 37334 >= (4/3)*28000 (F12 slice threshold)
[ok] [B] (4/3)*28000 <= 37334
[ok] [B] 2^208 >= 5*2^200 (guard exponent shift)
[ok] [B] (4/3)*2^29*10^8 <= 2^56 (guard completeness)
[ok] [B] 28000*(4/3)*10^8 <= 2^56 (branch completeness)
[ok] [B] 125*3e13 <= 4e15 (slice selector soundness)
[ok] [B] 4*10^5*10^8 <= 4e15 (slice selector gate)
[ok] [B] 5 <= 2^3 so 5*2^{-(ti+3)} <= 2^-ti
[ok] [C] 3(u+1+lnL) <= 4(u+lnL) for u>=3, lnL>=0
[ok] [C] u+2+(7/10)b <= 2(u+lnL) given b<=2lnL, u>=3, lnL>=2
[ok] [C] b=ceil(log2 L) grid sanity L=2..19999
[ok] [D] two-run 9-mer and 8-mer formulas match brute force on 9<=x,m<=17
[ok] [E] A^700000 C^800000 satisfies R1mult
[ok] [E] instance has exactly two cyclic transitions, hence is primitive
[ok] [E] letter counts (700000,800000,0,0): none in {1,2,3}
[ok] [E] exact W_1 > L/10 with beta=29/813, k_a=15, so not (H)
[ok] [E] G-count 0 < ceil(L/8), so not H_ACAG^bal
[ok] [E] majority-fold defect > 1 for all 41 divisors q<=1000 of L
[ok] [E] L=1500000 > 4^9, so A_dag(L) is empty by definition
[ok] [E] exactly 16 unique junction 9-mers
[ok] [E] every unique 9-mer anchor has W > 1/20 (exact)
[ok] [E] forced Euler traversal on D(S) returns a rotation of S
[ok] [F] binary L=10: 97 R1mult spectra, single class, greedy ok
[ok] [F] binary L=11: 172 R1mult spectra, single class, greedy ok
[ok] [F] binary L=12: 317 R1mult spectra, single class, greedy ok
[ok] [F] binary L=13: 568 R1mult spectra, single class, greedy ok
[ok] [F] binary L=14: 1041 R1mult spectra, single class, greedy ok
[ok] [F] binary L=15: 1888 R1mult spectra, single class, greedy ok
[ok] [F] binary L=16: 3490 R1mult spectra, single class, greedy ok
[ok] [F] ternary L=10: 5874 R1mult spectra, single class, greedy ok
[ok] [F] ternary L=11: 16038 R1mult spectra, single class, greedy ok
[ok] [G] both set identities hold on all 32 membership patterns (complete Boolean test)
[ok] [H] witness S': A^9 occurs exactly once
[ok] [H] witness S': R1mult holds
[ok] [H] witness S': W(A^9) <= 1/20
[ok] [H] every coordinate of E[Dhat] is >= 383/802 from a half-integer
[ok] [J] binary L=2..8: primitive words have a singleton own-length fibre
[ok] [J] A^{L-1}C satisfies R1mult for L=10..30
OK: all x10-decoder audit checks passed (46 checks)
```

The computations are evidence for the finite instances and exact constant
identities in the listed ranges; the all-parameter statements are the proofs
re-derived in Sections 1-6.

## Ledger

- **Question.** Independent audit of the `X10'` decoder note (#506 milestone 2,
  exactly `eps = 1/20`, scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): estimator
  blind to `h` and `B`, worst-case `O(nL)`, `N_A <= C N*` uniformly in
  `B >= L` and `0 < delta <= 1/8`): are `H_R1` and the tag-12 `R1mult` Euler
  branch `(P-complete)` at `c_R1 = 3x10^12` and slice `(P-sound)` at
  `C0 = 3x10^12`, is the branch `O(nL)`, length- and `B`-blind, is Theorem F12
  a correct composition with the strong guard at `C0 <= 2^208`, `c <= 2^56`, is
  the `RES cap H_R1` instance real and the remainder identity exact, and are
  the imports and labels honest?
- **Result.** **PASS with repairs R-1 to R-4; no FAIL, no exact
  counterexample.** Theorem A12 is correct and re-proved (including the
  multiplicity reading and the forced Euler label sequence); `T_R1` meets the
  front end at `u+1`, the true `N*` lower bound `10^-8 L(u+lnL)` is used in the
  correct direction, and `c_R1 = 3x10^12` holds uniformly in `B`. Slice
  soundness holds for every length-`L` truth, including outside `H_R1`, and the
  exact small-alphabet census found no `R1mult` spectrum with two rotation
  classes. The branch is `O(nL)` on every input and uses neither `h` nor `B`.
  F12's composition and both constants check; its only defect is the stale
  UNAUDITED label for the strong guard, which is now audited (PASS with
  repairs R-1..R-6, none changing `Theorem SG`). The instance
  `A^700000 C^800000` is in `RES cap H_R1`, the remainder identity is exact and
  disjoint, and the shipped verifier reproduces byte-for-byte.
- **Epistemic class.** Independent audit: all-parameter arguments re-derived
  here from the audited imports at their labelled scopes; exact finite
  computations as evidence for the listed instances only. No Lean, no
  milestone-completion claim, no general lower bound.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the imported
  audited statements of Section 6.1 at their stated scopes; `N*` as in
  composition3; `B >= |S|` in soundness; Definition P's `2^-u` exponent form.
- **Evidence.** Sections 1-6; `verify_506_x10_decoder_audit.py` output in
  Section 9 (exact brackets and constants, the `RES cap H_R1` instance, the
  exhaustive small-alphabet Euler census, the complete Boolean set-identity
  test, the witness mixture rounding); the shipped verifier rerun at
  `7c204762` and reproduced exactly.
- **Failed approaches.** A second rotation class for an `R1mult` spectrum;
  breaching the slice proof at a truth outside `H_R1`; a deterministic
  wrongly accepted certificate on the slice; pulling the instance into
  `H_V`, `H_ACAG^bal`, `NP1-home`, `SUPERLIN` or `A_dag`; a failing set
  identity; a failing constant; a gap in F12's case split.
- **Recommended next packet.** Apply R-1 to R-4 (all labelling/one-line
  repairs) in a reconciliation packet, and update the strong-guard status lines
  of the notes listed in that note's Section 8 now that its audit exists. The
  mathematical frontier is unchanged: slice certificates for
  `NP1-home \ VC`, an `O(nL)` all-lag or non-lag statistic for
  `SUPERLIN \ COVER`, and candidate generation on `RES \ H_R1`.
- **Branch and commit.** Branch `research/506-s50-x10audit-20261212`, based on
  `origin/optimal-noisy` at `54056275`; this note and
  `verify_506_x10_decoder_audit.py` are the only files added by the packet
  (signed commits, no merge into `main`, no GitHub post).
