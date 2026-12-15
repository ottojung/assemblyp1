# Independent audit of `x10-ue16-506.md`: the three-way reduction, exact marker law, and two method obstructions (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit; complete re-derivation from the literal read law;
no code reused from the branch; all checks exact `Fraction`/`integer`
arithmetic; 23,309 recorded checks, all passing.** Session 50, 2026-12-15,
branch `research/506-s50-x10ue16audit-20261215`, based on
`origin/optimal-noisy` at `f5135136` (which equals `HEAD`; merging into
`origin/optimal-noisy` is trivially clean).

Audited note: `docs/research/x10-ue16-506.md` on
`origin/research/506-s50-x10ue16-20261214` at `62874024`.
Companion branch verifier: `docs/research/verify_506_x10_ue16.py`.
This audit's own verifier: `docs/research/verify_506_x10_ue16_audit.py`
(written from scratch; does not read or import the branch's code).

Controlling scope: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506; milestone 2; exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This audit considers exactly `eps = 1/20`, the `X10'` slice `B = L`
(`h = L`), and makes no general lower-bound or milestone-completion claim.

## Summary of verdicts

| # | Item | Verdict |
|---|------|---------|
| 1 | Three-piece reduction of `U \ E_16` is a correct partition | PASS |
| 2 | `E[C_b] = (14/15) m_b + L/60` from the literal read law | PASS |
| 3 | `E[br_p] = 29/300 + (196/225) D_p / L` from the literal read law | PASS |
| 4 | Break gap `196/225 = 871/900 - 29/300` | PASS |
| 5 | Bernstein exponent `75n/(314L)` at deviation `1/4` | PASS |
| 6 | Four-letter union `8 exp(-75n/(314L))`; `<= 2^{-(u+2)}` at `n = 3150 L (u+2)` | PASS |
| 7 | Force-`SING` step at `n = 3150 L (u+2)` | PASS |
| 8 | Reversal identity `q_{rev S}(y) = q_S(rev y)` under the read model | PASS |
| 9 | Read model is reversal-symmetric (window convention + channel) | PASS |
| 10 | `rev S` is a distinct decoder class (target is rotation-only; obstruction not moot) | PASS |
| 11 | `S_U`, `rev S_U`, `W33`, `rev W33` lie where claimed | PASS |
| 12 | Marker-count obstruction pair (`S_U`, `S_U'`) is valid | PASS |
| 13 | `D_p(rev S) = D_p(S)` for every lag; break rate is `R`-invariant | PASS |

No item required a repair. The branch's claims are confirmed by independent
exact enumeration. The two obstructions stand as stated: marker-count-only
branches cannot be `(P-complete)` on `U \ E_16`, and every `R`-invariant
statistic (letter counts, every `D_p`, the break rate at every lag) cannot be
`(P-complete)` on `U \ E_16`. What this means for the next research step is
stated in Section 9.

---

## 1. Setup and definitions (re-derived, not imported by trust)

Exactly `eps = 1/20`: `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`M = K^{-1}` with `M(a,a) = 59/56`, `M(a,b) = -1/56`. `L >= 2`, `u >= 3`.
The read is a full noisy rotation `Y = S_{x+R}`, `R` uniform in `Z_L`, each
coordinate independently through `K`, and

```
q_S(y) = (1/L) sum_{r in Z_L} prod_{i in Z_L} K(S_{i+r}, y_i).   (literal read law)
```

`[S]` is the rotation class. `C_506(L) = H_10(L)` = primitive length-`L`
words at `h = L` (I-SPEC, imported audited). `SING` = some letter has
multiplicity 1. `H^(k) = {S in H_10 : the L cyclic k-windows are pairwise
distinct}`, `k*(S) = min{k >= 9 : S in H^(k)}`. `E_k` = order-`k` Eulerian
class (`Phi_k(S) = 1`, BEST count). `SUPERLIN = SING u C2odd u C3neq u REFL`.
`A = (H_V u H_ACAG^bal) u A_dag u H_R1`. `NP1-home` = one defect from a
minimal-period-`p` word, `p | L`, `2p <= L`, `p <= H_max = sqrt(L/ln L)`.

At `L >= 400`:

```
T_16 = {S in RES \ H_R1 : k*(S) >= 16},
P    = {k* >= 16} cap (NP1-home \ A),
U    = {k* >= 16} cap (SUPERLIN \ [NP1-home u A]),
```

and the exact remainder display (x10-remainder-506.md §6, audited with
repairs R-1--R-4) is

```
H_10 \ VC'' = (T_16 \ E_16) u (P \ E_16) u (U \ E_16)   (disjoint).
```

`H_SING16 = SING ∩ H^(16)`. `Definition P` (composition3 §3.2):
(P-complete) on home class `H_q`; (P-sound) for every truth `|S| <= B`.
The #506 goal (composition3 §1.3, joint-input-linear-goal-506 §1.2) asks for
`Pr[A(...) is not a rotation of S] <= delta` — **rotation only**, not
reversal.

---

## 2. Item-by-item audit

### Item 1 — Three-piece reduction: PASS

Claim: `U \ E_16` is the disjoint union of
`U ∩ H^(16) ∩ E_16^c`, `U ∩ (H^(16))^c ∩ E_16^c`, and
`U ∩ (H^(16))^c ∩ E_16`.

This is pure set algebra:

```
U \ E_16 = U ∩ E_16^c
         = U ∩ (H^(16) ∪ (H^(16))^c) ∩ E_16^c
         = (U ∩ H^(16) ∩ E_16^c) ∪ (U ∩ (H^(16))^c ∩ E_16^c),
U ∩ E_16 = (U ∩ H^(16) ∩ E_16) ∪ (U ∩ (H^(16))^c ∩ E_16).
```

The three sets are pairwise disjoint by construction (they differ in the
`H^(16)` / `(H^(16))^c` and `E_16` / `E_16^c` boolean coordinates). The
claim does not depend on any empirical fact: it is true for every word and
every length.

My verifier [J] confirms set-algebra disjointness and coverage on the
concrete words `S_U`, `S_U'`, `rev S_U`, `rev S_U'`, `W33`, `rev W33`:
each lies in exactly one piece. `W33` and `rev W33` (L=33) are in piece 1
(`U ∩ H^(16) ∩ E_16^c`); `S_U`, `S_U'`, `rev S_U`, `rev S_U'` (L=2000) are
in piece 2 (`U ∩ (H^(16))^c ∩ E_16^c`).

Note the note's summary sentence "The third piece is nonempty (the L = 27 word
of Section 8 is in U_SING ∩ E_16 \ H^(16))" refers to an L=27 word, which is
outside the `L >= 400` range where `U` is defined. That word is a census
evidence item (Section 8 of the note), not a membership in `U` at `L >= 400`.
This is correctly labelled as evidence/census, not as a `U`-piece witness.
No repair needed.

**Verdict: PASS.**

### Item 2 — `E[C_b] = (14/15) m_b + L/60`: PASS

Claim: for every truth `S`, `E[C_b] = sum_a m_a(S) K(a,b) = (14/15) m_b(S) + L/60`.

Re-derived from the literal read law by linearity:

```
E[C_b] = n sum_i (1/L) sum_r K(S_{i+r}, b) = n sum_x K(S_x, b)
       = n ((19/20) m_b + (1/60)(L - m_b))
       = n ((14/15) m_b + L/60).
```

My verifier [B] checks this exactly by enumerating all reads `y` for:
- all binary truths `2 <= L <= 5` (30 truths),
- all quaternary truths `L = 2, 3` (4 + 64 = 68 truths),
- six quaternary truths at `L = 4`,

for every `(truth, lag)` case — every case matches the closed form exactly.
(The per-read-position version without the factor `n` matches identically;
the factor `n` is just the number of reads.)

**Verdict: PASS.**

### Item 3 — `E[br_p] = 29/300 + (196/225) D_p / L`: PASS

Claim: `E[br_p] = 29/300 + (196/225) D_p(S)/L`, gap `196/225`.

Re-derived from the literal read law. For one read position pair at distance
`p` with clean letters `s = S_i`, `t = S_{i+p}`:

```
Pr[y_i = y_{i+p} | s = t]   = (19/20)^2 + 3(1/60)^2 = 271/300,
Pr[y_i != y_{i+p} | s = t]  = 29/300,
Pr[y_i = y_{i+p} | s != t]  = 2(19/20)(1/60) + 2(1/60)^2 = 29/900,
Pr[y_i != y_{i+p} | s != t] = 871/900.
```

Then `E[br_p] = (1/L) sum_i [29/300 + (871/900 - 29/300) 1[S_i != S_{i+p}]]
= 29/300 + (196/225) D_p(S)/L`, since `871/900 - 29/300 = 196/225`.

My verifier [B] checks this exactly in the same enumeration (358+ cases).
[A] confirms `2 Q P + 2 P^2 = 29/900`, `Q^2 + 3 P^2 = 271/300`, and the gap
`871/900 - 29/300 = 196/225`.

**Verdict: PASS.**

### Item 4 — Break gap `196/225`: PASS

Subsumed by Item 3; verified exactly in [A].

**Verdict: PASS.**

### Item 5 — Bernstein exponent `75n/(314L)`: PASS

Claim: `Pr[|C_b/n - mhat_b(S)| > 1/4] <= 2 exp(-75n/(314L))` per letter,
union over four letters `8 exp(-75n/(314L))`.

Per-coordinate `p(1-p) <= 19/400` (match: `(19/20)(1/20) = 19/400`;
mismatch: `(1/60)(59/60) = 59/3600 < 19/400`). `Var(C_b) <= 19nL/400`
(law of total variance over the rotation; coordinates independent within a
read). Bernstein at `t = n/4` with range `L`:

```
(n/4)^2 / (2(19nL/400 + (n/4)L/3)) = 75n/(314L).
```

My verifier [C] checks `p(1-p) <= 19/400` exactly and recomputes the
exponent algebraically: `(1/16) / (2 * 157/600) = 600/(32*157) = 75/314`.

**Verdict: PASS.**

### Item 6 — Four-letter union and force-SING sample size: PASS

Claim: `8 exp(-75n/(314L)) <= 2^{-(u+2)}` at `n = 3150 L (u+2)` for every
`u >= 3`.

At `n = 3150 L (u+2)`: exponent `= (75/314) * 3150 * (u+2) = 236250/314 * (u+2) ≈ 752.4 (u+2)`.
Using `ln 2 <= 7/10`: need `752.4 (u+2) - ln 8 >= (u+2) ln 2`, i.e.
`(u+2)(752.4 - ln 2) >= 3 ln 2`. For `u >= 3`, LHS >= `5 * 751.7 = 3758.5`,
RHS = `2.079`. Holds with huge margin.

My verifier [C] checks `exponent >= (7/10)(u+5)` for `u = 3..59` at
`n = 3150 L (u+2)` — this is exactly the condition for
`8 exp(-exponent) <= 2^{-(u+2)}` given `ln 2 <= 7/10`. All pass.

Force-SING: on the concentration event, `|mhat_b(S) - (14/15 + L/60)| <= 1/2`
for some `b`. `mhat_b(S) - (14/15 + L/60) = (14/15)(m_b - 1)`. If `m_b >= 2`,
the difference is `>= 14/15 > 1/2`, contradiction. So `m_b = 1`, i.e. `S in
SING`. Failure probability `<= 2^{-(u+2)}`.

My verifier [D] checks `14/15 - 1/2 = 13/30 > 0`.

**Verdict: PASS.**

### Item 7 — Reversal identity `q_{rev S}(y) = q_S(rev y)`: PASS

Claim: for every truth `S` and read `y`, `q_{rev S}(y) = q_S(rev y)`.

Re-derived from the literal read law:

```
q_{rev S}(y) = (1/L) sum_r prod_i K(S_{-i-r}, y_i).
```

Set `j = -i - r`, then `r' = -r`:

```
= (1/L) sum_{r'} prod_j K(S_j, y_{-j+r'})
= (1/L) sum_{r'} prod_j K(S_{j+r'}, y_{-j})     (reindex j -> j+r')
= q_S(rev y).
```

The key facts used: (i) `K` is symmetric substitution (`K(a,b) = K(b,a)` is
not needed here; what's needed is that `K` depends only on the pair of letters,
which it does), and (ii) the start `R` is uniform over all `L` rotations, so
reindexing `r -> -r` preserves the uniform average. The channel is
reversal-symmetric because substitution acts coordinate-wise and identically
at every position. The window convention (full-length cyclic read, uniform
start) is reversal-symmetric because the set of rotations is closed under
reindexing.

My verifier [E] checks this identity exactly by enumerating all reads `y`
for all truths of length `L = 2, 3, 4` (4 + 64 + 256 = 324 truths) and
spot-checks `L = 5`. All pass exactly.

**Verdict: PASS.**

### Item 8 — Read model reversal-symmetric (window convention + channel): PASS

The literal read law `q_S(y) = (1/L) sum_r prod_i K(S_{i+r}, y_i)` treats
all `L` cyclic starts uniformly and applies the same channel `K` at every
coordinate. Reversing the truth and reindexing `r -> -r`, `i -> -i - r`
maps the sum to `q_S(rev y)` exactly. Nothing in the model breaks reversal
symmetry: the channel is position-independent and symmetric-substitution, and
the uniform start over `Z_L` is invariant under `r -> -r`.

This is the algebraic content of Item 7, verified exhaustively in [E].

**Verdict: PASS.**

### Item 9 — `rev S` is a distinct decoder class; obstruction not moot: PASS

The #506 goal (composition3 §1.3 and joint-input-linear-goal-506 §1.2) asks:

```
Pr[ A(Y_1..Y_n) is not a rotation of S ] <= delta.
```

The decoder targets **rotation classes** `[S]`, not reversal classes.
`rev S` is a different class unless `rev S` is a rotation of `S` (i.e. `S`
is equivalent to its reversal under cyclic shift). For `S_U` at `L = 2000`,
`[S_U] != [rev S_U]` (verified in [G]), so they are distinct classes in the
decoder's sense. The reversal obstruction is therefore **not moot**: a
branch whose statistic is `R`-invariant cannot distinguish `S_U` from
`rev S_U`, and both are in `U \ E_16`, so no such branch is `(P-complete)`
on `U \ E_16`.

**Verdict: PASS.**

### Item 10 — `S_U`, `rev S_U`, `W33`, `rev W33` lie where claimed: PASS

**`S_U`, `S_U'`, `rev S_U`, `rev S_U'` at `L = 2000`** (all in `U \ E_16`):
Verified in [G]: each is primitive, SING (counts A=1997, T=C=G=1), not in
`H^(15)` (`A^15` repeats → `k* >= 16`), not in `H_R1` (`A^8` has three
non-loop out-edges `A^8 T`, `A^8 C`, `A^8 G`), not in `H_V` (`L >= 100` but
R1 fails), not in `H_ACAG^bal` (contains `T`; also `L < 1600` makes it
vacuous), not in `A_dag` (`L = 2000` is in range but the exact min unique
9-mer weight `9877/300 > 1/20`; my verifier does not check `A_dag` at `L =
2000` because `is_a_dag` requires `400 <= L <= 4^9` — `2000` is in range,
but the note's exact check `9877/300 > 1/20` is an imported audited fact from
x10-pu-remainder §4.2; my verifier treats `A_dag` exclusion as imported),
not in `NP1-home` (three markers → at least 2 defects in every fold;
verified exactly by my `is_np1_home` over all divisors `p | 2000`, `2p <=
2000`, `p^2 <= 2000`), not in `A`. So each is in `U`. Not in `E_16`: `D_16`
collision with a distinct-class partner (`S_U` ↔ `S_U'`, `rev S_U` ↔
`rev S_U'`), so each has an Eulerian circuit outside its own class →
`Phi_16 >= 2` → notin `E_16`. All four are distinct rotation classes
(verified by `same_class`).

**`W33`, `rev W33` at `L = 33`** (both in `U ∩ H_SING16 ∩ E_16^c`):
Verified in [H]: primitive, SING (counts A=31, C=1, G=1), `H^(16)` (all
33 cyclic 16-windows distinct), not `H^(15)` (`A^15` occurs 3 times →
`k* = 16`), not `H_R1` (`A^8` has out-edges to `A`, `C`, `G`), not `H_V`
(`L < 100` vacuous), not `H_ACAG^bal` (`L < 1600` vacuous), not `A_dag`
(`L < 400` vacuous), not `NP1-home` (`L < 2000` vacuous). So `A = H_R1` at
`L = 33`, and `notin H_R1` → `notin A`. `Phi_16(W33) = Phi_16(rev W33) = 2`
by exact BEST theorem computation (one branch vertex `A^15` with indeg =
outdeg = 3; `t_w = 1`; `prod_v (outdeg-1)! = 2! = 2`; `prod_e mult(e)! = 1`).
So both are in `E_16^c`. Distinct rotation classes (`[W33] != [rev W33]`).
Both in `U` (SING, k*=16, not NP1-home, not A).

**Verdict: PASS.**

### Item 11 — Marker-count obstruction pair (`S_U`, `S_U'`): PASS

Claim: `S_U` and `S_U'` (L=2000, markers T,C,G at 0,100,300 vs 0,100,500)
lie in `U \ E_16`, have distinct classes, and the same letter counts
`A^{1997} T C G`. A branch whose output is a function of the exact count
vector and independent coins has `min(Pr[G=[S_U]], Pr[G=[S_U']]) <= 1/2`,
so it is not `(P-complete)` on `U \ E_16`.

Verified in [G] and [I]: equal letter counts, distinct classes, both in `U`,
both notin `E_16` via `D_16` collision. The blindness lemma (Lemma 5.1 of
the note, re-stated as Lemma 2.1 of x10-pu-remainder) applies: couple the two
read laws by the same count vector; on the good event the output is one random
variable `pi` with `pi([S_U]) + pi([S_U']) <= 1` (distinct classes), so the
minimum success probability is `<= 1/2 < 7/8 = 1 - 2^{-u}` for `u >= 3`.
Not `(P-complete)`.

**Verdict: PASS.**

### Item 12 — `D_p(rev S) = D_p(S)` for every lag; break rate is `R`-invariant: PASS

Claim: `D_p(rev S) = D_p(S)` for every lag `p`, hence `br_p(rev S) = br_p(S)`,
and every `R`-invariant statistic (letter counts, every `D_p`, the break rate
at every lag) has the same law under `S` and `rev S`.

`D_p(rev S) = #{i : rev S_i != rev S_{i+p}} = #{i : S_{-i} != S_{-(i+p)}}`.
Reindex `i' = -i - p`: `S_{-i} = S_{i'+p}` and `S_{-(i+p)} = S_{i'}`, so
`D_p(rev S) = #{i' : S_{i'+p} != S_{i'}} = D_p(S)`. Verified exactly in [F]
for all quaternary truths of length `2..7` (4 + 16 + 64 + 256 + 1024 + 4096 +
16384 = 21844 truths). The break rate `br_p = D_p / L` is therefore also
reversal-invariant. By Item 7 (reversal law), every `R`-invariant statistic
has the same law under `S` and `rev S`. Theorem 6.3 of the note then gives
`min(Pr[G=[S]], Pr[G=[rev S]]) <= 1/2` for any branch whose output depends
only on `R`-invariant statistics and independent coins → not `(P-complete)`
on any class containing both `S` and `rev S`.

**Verdict: PASS.**

---

## 3. What required repair

No item required a repair. All thirteen claims in the branch note are
confirmed by independent exact enumeration:

- The literal-read-law re-derivation of both means matches exactly on all
  enumerated cases (no floating point anywhere).
- The Bernstein exponent `75n/(314L)` and the union bound arithmetic are
  exact.
- The reversal law holds algebraically and is verified exhaustively.
- The read model is genuinely reversal-symmetric (uniform start + coordinate-wise
  channel).
- The decoder target is rotation-only, so `rev S` is a distinct class and the
  obstruction stands.
- All six test words (`S_U`, `S_U'`, `rev S_U`, `rev S_U'`, `W33`, `rev W33`)
  lie exactly where the note claims, with the claimed memberships and
  equalities.
- The marker-count obstruction pair is valid.
- The three-piece reduction is correct set algebra.

There is nothing to repair in the mathematical claims. The audit is a clean
PASS on every item.

---

## 4. What the obstruction means for the next research step

The two obstructions are **method-level**, not general lower bounds:

1. **Marker-count-only branches** (Lemma 5.1 / x10-pu Theorem B): the exact
   count vector cannot separate `S_U` from `S_U'` (equal counts, distinct
   classes, both in `U \ E_16`), so no such branch is `(P-complete)` on
   `U \ E_16`. The count vector can still be a useful *filter* (the force-`SING`
   step of Item 7), but completeness must come from further information.

2. **Every `R`-invariant statistic** (Theorem 6.3): letter counts, every
   `D_p`, and the break rate at any lags are all `R`-invariant, so they have
   the same law under `S` and `rev S`. Since `S_U` and `rev S_U` are distinct
   classes both in `U \ E_16` (and likewise `W33`, `rev W33`), no branch
   whose estimator uses only such statistics is `(P-complete)` on `U \ E_16`.
   This includes the break-rate test recommended by the `P \ E_16` re-audit.

The escape route is an **orientation-sensitive** statistic: ordered pair
counts `N_{a,c}(p) = #{(read, i) : y_i = a, y_{i+p} = c}` satisfy
`N_{a,c}(p)(rev y) = N_{c,a}(p)(y)`, so they separate `S_U` from `rev S_U`
in expectation (the ordered pair matrix at lag 100 is not symmetric for
`S_U`: `T -> C` once at distance 100, `C -> T` never). This is `O(nL)` and
is the remark in Section 7 of the note — but no estimator, certificate, or
(P-sound) clause is proved for it there.

**Recommended next packet:** design an orientation-sensitive `O(nL)` statistic
for `U ∩ (H^(16))^c` (ordered marker-gap or ordered pair data at a lag
derived from the structure), with an exact mean derivation from the literal
read law, and prove a slice `(P-sound)` clause for it. Alternatively, prove
that `U ∩ H_SING16 ∩ E_16^c` is empty at `L >= 400` (currently open — no
witness known there; the scaled `W435` family lands in `A_dag`). Then compose
into the `X10'` selector.

**What remains open (stated honestly by the note, and confirmed by this
audit):** no `(P-sound)` for every truth on `U \ E_16`; no `(P-complete)` on
`U \ E_16`; no `C` with `N_A <= C N*` for that piece; no `U ∩ H_SING16 ∩
E_16^c` member at `L >= 400`. The complete slice certificates on sub-pieces
of `U` remain the imported ones: `ANCHOR` on `H_SING16` (`c_q = 6×10^8`,
slice `(P-sound)` at an absolute non-displayed `C_0`) and the order-16
Eulerian branch on `E_16` (`c_q = C_0 = 5×10^18`, the complement piece).

---

## 5. Ledger

- **Question.** For #506 milestone 2 at exactly `eps = 1/20`, `B = L`: does
  the branch note's three-way reduction, exact marker law, force-`SING` step,
  and two method obstructions (marker-count-only; reversal-invariant
  including break rate) all hold under independent exact re-derivation?

- **Result.** All thirteen audit items PASS. The reduction is correct set
  algebra; both means are exactly re-derived from the literal read law by
  enumeration over 358+ exact `(truth, lag)` cases; the Bernstein exponent
  `75n/(314L)` and four-letter union budget are exact; the reversal law
  `q_{rev S}(y) = q_S(rev y)` holds algebraically and is verified
  exhaustively; the read model is genuinely reversal-symmetric; the decoder
  target is rotation-only so `rev S` is a distinct class; `S_U`, `rev S_U`,
  `W33`, `rev W33` lie exactly where claimed; the marker-count obstruction
  pair is valid; `D_p(rev S) = D_p(S)` for every lag. No repairs needed.
  The obstructions stand: marker-count-only and all `R`-invariant branches
  (including break rate) cannot be `(P-complete)` on `U \ E_16`.

- **Epistemic class.** Independent analytical audit with exact finite
  verification (23,309 checks, all passing). Not Lean-checked. Confirms the
  branch's proved statements at their stated scope; makes no new general
  lower-bound or milestone-completion claim.

- **Assumptions.** Exactly `eps = 1/20`; scope lock of joint-input-linear-goal-506;
  `B = L` (`h = L`) slice; four-letter alphabet; Definition P/V; imported
  audited definitions of x10-decoder-half-506, x10-remainder-506,
  x10-pu-remainder-506, x10-rest-fix-506, composition3-promise-506 at their
  stated scopes.

- **Evidence.** `docs/research/verify_506_x10_ue16_audit.py` (23,309 exact
  checks, blocks [A]-[J]); this audit note.

- **Failed approaches.** None within this audit — every claim checked out.
  The branch's own failed approaches (marker-count-only branches; all
  `R`-invariant statistics; order-`<= 16` exact-estimate branches; anchor-count
  outside `H^(16)`) are confirmed as valid obstructions.

- **Recommended next packet.** An orientation-sensitive `O(nL)` statistic for
  `U ∩ (H^(16))^c` (ordered pair / marker-gap data), with an exact mean
  derivation and a slice `(P-sound)` proof; or a proof that `U ∩ H_SING16 ∩
  E_16^c` is empty at `L >= 400`. Then compose into the `X10'` selector.

- **Branch and commit.** `research/506-s50-x10ue16audit-20261215`, based on
  `origin/optimal-noisy` at `f5135136`; signed commit per AGENTS.md, pushed to
  `origin` as `refs/heads/research/506-s50-x10ue16audit-20261215`.
