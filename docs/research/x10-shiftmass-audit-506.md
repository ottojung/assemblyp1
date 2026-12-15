# Independent audit of the shift-mass `ANCHOR` note at `B = L` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit note with an exact finite checker.** It audits
[x10-shiftmass-506.md](x10-shiftmass-506.md) (branch
`research/506-s50-shiftmass-20261215` at `e5cf37b9`) and uses neither its
verifier nor its prose as evidence for the mathematics. It proves no new
decoder, no lower bound and no milestone completion, and O4 stays **OPEN**.
Not Lean-checked.

Companion exact checker:
[verify_506_x10_shiftmass_audit.py](verify_506_x10_shiftmass_audit.py)
(standard library and `fractions.Fraction` only; exact integer/`Fraction`
arithmetic; rational `atanh` series bounds with explicit remainders for every
log comparison; no floating point in any decision; no randomness; 108
recorded checks).

Branch: `research/506-s50-shiftmassaudit-20261215`, based on
`origin/research/506-s50-shiftmass-20261215` (`e5cf37b9`) with
`origin/optimal-noisy` merged in first.

## 0. Scope and method

The packet asks for an independent audit of the shift-mass note at the slice
`B = L` (`h = L`), `L >= 400`, exactly `eps = 1/20`, gap-map leaf O4. The
scope lock is [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
The audited note claims:

1. the exact shift-mass identity `R(S) = sum_{d != 0} r_d`,
   `r_d = sum_j K(W_j^(d), W_j)`, and `P[located at d] <= r_d`;
2. the vote margin `E[G_r] - E[V_r] >= n(R_0 - R)` with
   `R_0 = 0.440443...`;
3. Theorem S: the decoder `ANCHOR-SM` on
   `H_SM = {S in U cap SING cap E_16^c : R(S) <= 1/4, mean_S(w) <= 3/16 for
   every competing c-word}` with `N_q = 32L(u+2) <= 4.4 x 10^9 N*`, failure
   `2^-u`, worst-case `O(nL)`, certificate `g`;
4. the explicit `L = 451` word `S451` in `H_SM` outside `H^(16)`
   (`k* = 19`, `Phi_16 = 2`, `R = 0.026337...`, competing means
   `<= 0.076537...`);
5. status honesty, imports at audited scopes and the gap-map entry.

Every item was re-derived from the definitions of the read law
`q_S(y) = (1/L) sum_x prod_i K(S_{x+i}, y_i)` with `K(a,a) = 19/20`,
`K(a,b) = 1/60` for `a != b`. The author's verifier was run once for context
(it prints `all checks passed (75 recorded checks)`) and is not used as
evidence; the independent values below come from
[verify_506_x10_shiftmass_audit.py](verify_506_x10_shiftmass_audit.py).

## 1. Verdicts

| # | Claim audited | Verdict | Where |
|---|---|---|---|
| 1 | `R(S) = sum_{d != 0} r_d` and `P[located at d] <= r_d`, `E[M] <= nR` | **PASS** | §2, [B] |
| 2 | `E[G_r] - E[V_r] >= n(R_0 - R)`, `R_0 = 0.440443...`; any FKG step | **PASS** | §3, [B,C] |
| 3a | Interface: `(P-complete)` on `H_SM`; `(P-sound)` for every truth; certificate | **PASS with repair** (not "promise-certified"; `(P-sound)` only partial) | §4.1 |
| 3b | `N_q = 32L(u+2) <= 4.4 x 10^9 N*` | **PASS** | §4.2, [D] |
| 3c | Failure `<= 2^-u` | **FAIL** (proof gap, no counterexample) | §4.3, [D] |
| 3d | Worst-case `O(nL)` accounting; no `H_SM` membership test | **PASS** | §4.4 |
| 4 | `S451` memberships, `k* = 19`, `Phi_16 = 2`, `R`, competing means | **PASS with repair** (one decimal) | §5, [E] |
| 5 | Status honesty, imports at audited scopes, gap-map entry, gap-map verifier | **PASS** | §6, [F] |

The FAIL is a gap in a proof, not a refutation: no counterexample to Theorem S
is claimed or found.

## 2. Item 1: the shift-mass identity and the located-mass bound

**Re-derivation.** Let `S` be a primitive circular word of length `L` with a
unique least singleton letter `c*` at position `p`, `W_j = S[p-j .. p-j+15]`,
`W_j^(d) = S[p-j-d .. p-j-d+15]` and
`r_d = sum_{j=0}^{15} K(W_j^(d), W_j)`.

For fixed `j`, `d -> p-j-d` is a bijection of `Z_L`, so
`sum_d K(W_j^(d), W_j) = sum_{e in windows(S)} K(e, W_j) = mean_S(W_j)`.
The `d = 0` term is `K(W_j, W_j) = q16`. Summing over `j` gives
`R(S) = sum_j (mean_S(W_j) - q16) = sum_{d != 0} r_d`. Every `r_d >= 0`.

A read located at a nonzero shift `d` has a hit at some offset `j`; the hit
position `t` is determined by `t + j = i0 - d`, and the truth window there is
`W_j^(d)`. Hence its probability is `K(W_j^(d), W_j)`, and the union over the
16 offsets gives `P[located at d] <= r_d`. Summing over `d != 0` and over the
`n` reads gives `E[M] <= nR(S)`.

**Exact checks.** The checker recomputes both sides exactly on `S451`
(`R = 0.026337...`), on `S_U` at `L = 2000` (`R = 241.503151...`, matching the
imported value used in the note) and on `A^16 C`, and confirms
`sum_d r_d = R = sum_j mean(W_j) - 16 q16` with all `r_d >= 0`. It also
enumerates all reads of a literal DNA toy (`L = 4`, window `k = 2`, truths
`ACGT`, `AACG`, `ACGTAC`) and checks `P[located at d] <= r_d` for every
`d != 0` under the same channel kernel. **PASS.**

## 3. Item 2: the vote margin, and the FKG question

**Re-derivation.** Assume `Ahat = {W_j}`. For a counter `r`, let `G_r`/`V_r`
count located reads voting `S[p+r]`/something else, `C` the reads located at
shift `0`, and `M_d` those at shift `d != 0`. A read located at `d` votes the
corrupted copy of `S[p-d+r]` at counter `r`. Hence

* `E[V_r] <= sum_{d in bad(r)} E[M_d] + n/20`, where
  `bad(r) = {d != 0 : S[p-d+r] != S[p+r]}`: a bad-shift vote is wrong unless
  a corruption flips it, and a good-shift vote is wrong only if corrupted;
* `E[G_r] >= E[C] - n/20`: an aligned vote is correct unless corrupted (the
  expected number of corrupted positions is exactly `n/20`);
* `E[C] >= n(p_loc - R)`: a clean hit with no spurious hit is located at
  `0`; `P(clean) = p_loc` and `P(spurious) <= R` by Markov and the
  spurious-hit identity;
* `sum_{d in bad(r)} E[M_d] <= E[M] <= n(1 - p_loc)` (anchor-off Lemma 3.3).

Therefore `E[G_r] - E[V_r] >= n(2 p_loc - 1 - R - 1/10) = n(R_0 - R)` with
`R_0 = 2 p_loc - 11/10`.

**No FKG step is used.** The earlier audit
([x10-anchor-off-audit-506.md](x10-anchor-off-audit-506.md) R-AO1) found the
FKG step `P[C and not corrupted at r] >= (19/20) P[C]` unproved because the
located event is not decreasing in the corruption set. The audited note uses
the FKG-free `E[G] >= E[C] - n/20` instead (the repair of
[x10-anchor-off-reaudit-506.md](x10-anchor-off-reaudit-506.md) §3.2), and this
audit confirms that this is what the proof actually needs. The only
independence used is the independence of the reads (linearity of expectation
in the vote lemma; Hoeffding in Theorem S).

**Exact checks.** `p_loc` is recomputed by the exact inclusion-exclusion
`sum_{J nonempty} (-1)^{|J|+1} q^{16+span(J)}` over all `2^16` subsets (not by
the `a+b >= 17` formula),
`p_loc = 2019089894973348173767/2621440000000000000000 = 0.770221... >= 3/4`,
`R_0 = 577297894973348173767/1310720000000000000000 = 0.440443... > 1/4`, and
the margin at `R = 1/4` is
`249617894973348173767/1310720000000000000000 = 0.190443... > 19/100`. The
literal toy checks each link of the chain exactly (`E[C] >= p_loc - R`,
`E[M] <= 1 - p_loc`, `E[V_r] <= E[M] + 1/20`, `E[G_r] >= E[C] - 1/20` and the
final margin), with every read of the toy enumerated. **PASS.**

*Minor rigor gap (not FKG).* In Theorem S step `(4.4)` the Hoeffding bound is
applied to `G_r - V_r` as if `E[G_r - V_r] >= n(R_0 - 1/4)` held
unconditionally, but Lemma 2.4 is proved on the chain-passing event. The
per-read terms are independent and bounded, so the concentration itself is
fine; the expectation bound needs an unconditional version or a careful
split. The note's repair records this; it does not affect the FKG verdict.

## 4. Item 3: Theorem S

### 4.1 Interface and what the certificate does

Theorem S as stated claims only: for `S in H_SM` and `n >= N_q`, the decoder
returns a verified rotation of `S` with probability `>= 1 - 2^-u`. That is the
`(P-complete)` half of Definition P, restricted to the slice `B = L` and to
the subclass `H_SM` of `H_10` (full `(P-complete)` would also quantify over
every `B >= |S|`, which is not proved). The note does **not** claim `(P-sound)` in
Theorem S, and Section 6 says the full slice `(P-sound)` is open.

The status line, the result bullet and the ledger of the submitted note
nevertheless called the branch "promise-certified" (they have been repaired).
In Definition P (composition3 §3.2) a branch is
promise-certified only if both `(P-complete)` and `(P-sound)` hold, and
`(P-sound)` quantifies over **every** `S in C_506` with `|S| <= B`, not only
over `H_SM`. That word is therefore an overclaim, and it is repaired in the
note (see §8).

The certificate check is not a soundness proof. Definition V says explicitly
that no soundness is assumed of `VERIFY_u`: acceptance means only that `g`
satisfies the chain check and the three structural conditions of step 5. A
wrong `g` can pass them on truths outside the proved classes. What is
available by import is:

* [x10-anchor-off-506.md](x10-anchor-off-506.md) Theorem 3 (audited PASS with
  repairs R-AO1-R-AO5, re-audited in
  [x10-anchor-off-reaudit-506.md](x10-anchor-off-reaudit-506.md)): `(P-sound)`
  for `ANCHOR` at the slice `L >= 400` on the class
  `{S notin SING} u {R(S) <= 1/4}`, with `C_0 <= 6 x 10^8`. Since `ANCHOR-SM`
  can only return outputs `ANCHOR` would also return (it adds one abstain
  test), this transfers to `ANCHOR-SM`. It covers `H_SM` (which lies in
  `R <= 1/4`) but not every truth;
* [x10-anchor-506.md](x10-anchor-506.md) Theorem A': slice `(P-sound)` on
  `H^(16)` for `ANCHOR`.

The uncovered part is `SING` with `R > 1/4` (and, for the full guard, `B > L`).
So the certificate check alone is not enough for soundness against every
truth `|S| <= L`; the note is right that this is open, and wrong only in the
word "promise-certified". **PASS with repair.**

### 4.2 The constant `N_q` and the comparison

`N_q = 32L(u+2)`. The imported lower bound is `(I-YARD)` = composition3
`X5(3)`, proved at `B = L` for every `L >= 2`:
`10^-8 L(t + ln L) <= N*(L,L,delta)`, `t = log2(1/delta)`. At
`delta = 2^-u`, `t = u`, so `N_q <= 4.4 x 10^9 N*` follows from
`32(u+2) <= 44(u+ln L)`. Since `ln L >= ln 2 > 2/3` it suffices that
`32(u+2) <= 44(u+2/3)`, which at `u = 3` is `160 <= 484/3 = 161.33...` and is
monotone in `u` (slope `32 < 44`). The note prints `162.67` for `44(3+2/3)`;
that is an arithmetic error, repaired to `484/3` (the inequality itself is
unaffected). This is the right lower bound, at the right scope (`B = L`,
`delta = 2^-u`); for `B > L` only monotonicity `X5(1)` is available and
Theorem S does not treat it. **PASS.**

### 4.3 Failure `<= 2^-u`

The failure budget arithmetic is `(1/2 + 3/8 + 1/16) 2^-u = (15/16) 2^-u`,
which is `<= 2^-u`. (The author's verifier checks a different sum, with
`2 * 2^{-(u+4)}` instead of `2^{-(u+4)}`; that equality is `2^-u` exactly.
See §7.) The individual terms `E1`, `E2`, `E4` check out; `E5` checks out
modulo the conditioning caveat of §3. `E3` does not.

**The Bernstein variance term is wrong.** For one read, `X` is the position
count of `w`, `0 <= X <= M = L/h`, `E X = mu`, and the note's own bound is
`Var X <= E[X^2] <= M mu`. Bernstein then gives

```
P[count(w) >= n/4] <= exp(-n (1/4 - mu)^2 / (2 (M mu + M (1/4 - mu)/3)))
                  <= exp(-n (1/4 - B)^2 / (2 M (B + (1/4 - B)/3)))
```

for `mu <= B`. The note displays the denominator `2(B + M(1/4-B)/3)`, i.e. it
drops the factor `M` on `B`. That form would follow from `Var X <= B`, which
is not what is proved.

*Consequences, exact:*

* `m = 1` (`B = 3/16`, `M = L/8 = 50`, `L = 400`, `u = 3`, `n = 64000`): the
  justified exponent is exactly `12`, while the displayed formula gives
  `6000/59 = 101.694...`. The target is
  `(u+3) ln 2 + ln(16 * 3^15) = 23.4106...`, so the `m = 1` union bound is
  **not proved** at `u = 3`. (`2.4(u+2) < 0.7(u+3) + ln(16*3^15)` for
  `u <= 9`, so the gap persists over that range.)
* `m >= 2` at `L = 400`: the displayed formula gives `244.108...`, above the
  target `27.7124...`; it still passes at `L = 400` in the justified form
  (`106.537...`).
* `m >= 2` at `L = 1600`, `u = 3`: even the displayed formula gives only
  `11.840... < 27.7124...`. The first `L` where the displayed formula drops
  below its target is `L = 1517`. The claim that the exponent is increasing
  in `L` is false because `B_m(L)` grows with `L`.
* `B_2(L) = 3 q^15 p + (L-2) q^14 p^2`; `B_2(1676) = 0.249933... <= 1/4` and
  `B_2(1677) = 0.250068... > 1/4`. The note's unqualified
  "`B_2 = 0.0770... < 1/4`" holds only at `L = 400`.

The statement of Theorem S is not refuted by this: at the true means the
concentration is much better than the crude `M mu` variance bound. It is
simply not proved as displayed.

*A repair sketch (new mathematics, not part of this audit's verdict).* For a
window `w` with least partial period `h`, occurrences in one read are
`h`-separated. Writing `X = sum_s I_s`, the diagonal contributes `mu`, close
pairs (`0 < |s-t| < 16`, hence `|s-t| >= h`) at most `2(16-h) mu`, and far
pairs at most `mu^2` (given the read start, disjoint windows are
independent). Hence `E[X^2] <= (33-2h) mu + mu^2`, which is `17 mu + mu^2`
for `m = 1` (`h >= 8`) and `21 mu + mu^2` for `m >= 2` (`h >= 6`). The exact
checker verifies that with this second moment the `m = 1` exponent at
`L = 400, u = 3` is `29.312... >= 23.4106...`, and the `m >= 2` exponent at
`L = 1600` (with the `(S3)` cap `3/16`) is `52.475... >= 27.7124...`. This is
a suggested repair, not an audited proof.

**Verdict: FAIL** for the failure bound `<= 2^-u`; PASS for the budget
arithmetic.

### 4.4 `O(nL)` accounting and the role of the promises

Counting and radix sorting the `nL` 16-mers, the letter counts, the anchor
set, the chain check over at most 16 values, localisation by binary search in
the 16 sorted anchor values (deterministic, the R-A8 repair), the consensus
counters, the per-counter margin test and the certificate check are all
`O(nL)` word-RAM. The algorithm never enumerates the `4^15` competing
`c`-words: `(S2)` and `(S3)` are promises used only in the analysis, and
`ANCHOR-SM` does not test membership in `H_SM` at all. The chain check tests
the structural outcome (`Ahat` has one word per `c`-offset and is a chain),
and on `E1 cap E2 cap E3` it passes by chain rigidity. `H_SM` itself is *not*
exactly `O(nL)`-testable (`R` and the supremum over `4^15` words are not
computed); the note says this explicitly ("in the following honest sense").
**PASS.**

## 5. Item 4: the witness `S451`

Recomputed from the literal word, independently of the author's verifier:

* `L = 451`, DNA letters, counts `A:334 C:33 G:83 T:1`, primitive (`451 = 11 *
  41`, no cyclic period), `SING` with unique singleton `T`, `c* = T` at
  `p = 287`.
* `k* = 19`: the `16`-, `17`- and `18`-windows have `448`, `449`, `450`
  distinct values among `451`, and the `19`-windows are all distinct. Hence
  `S451 not in H^(16)`, i.e. outside `H_SING16 = SING cap H^(16)`.
* `R1mult` fails: 102 distinct 8-mer vertices have non-loop out-multiplicity
  above 1 (maximum 8), so `S451 not in H_R1`. At `B = L` the class `H_V` is
  empty anyway (`R1` requires `h > L`), and `H_ACAG^bal`, `NP1-home` are
  vacuous at `L = 451`.
* `A_dag`: 155 distinct 9-mers occur exactly once, and every one of them has
  exact false-match weight `W(a) = sum_{w != a} 60^{-d(w,a)} > 1/20`; the
  minimum is `51023908327/933120000000 = 0.054680...`. So `S451 not in
  A_dag`.
* `Phi_16 = 2`: the de Bruijn graph has 444 vertices and 448 distinct
  16-mers, `prod_e mult(e)! = 8` and `prod_v (outdeg(v)-1)! = 1`. The
  arborescence count computed by condensing the degree-1 chains and taking an
  exact 7x7 Matrix-Tree determinant is `t_w = 16`, so
  `Phi_16 = 16 * 1 / 8 = 2` and `S451 not in E_16`. (This is a different
  method from the author's enumeration of the 128 transition systems, which
  agrees.)
* `U`: `k* >= 16`, `SUPERLIN` via `SING`, not `NP1-home`, not
  `H_V u H_ACAG^bal`, not `A_dag`, not `H_R1`.
* `R(S451) = 191106613061356235145671/7255941120000000000000000 =
  0.026337... <= 1/4`, and the identity `R = sum_{d != 0} r_d` holds on it
  (all `r_d >= 0`).
* Competing `c`-words: the exact distance-0/1 sum is at most
  `15181127029874798299/983040000000000000000 = 0.015443...`, and a window at
  distance `>= 2` contributes at most `q^14 p^2`, so the tail is
  `451 (19/20)^14 (1/60)^2 = 0.061094...`; the total
  `0.076537... <= 3/16`.

So `S451 in H_SM` and it is outside `H^(16)`: `H_SM` is nonempty outside
`H_SING16`. One decimal in the note is wrong: the minimum `A_dag` weight is
`0.054680...`, not `0.054671...` (repaired). **PASS with repair.**

## 6. Item 5: status honesty, imports and the gap map

* **Status.** The note says partial, O4 stays OPEN as a leaf, no milestone
  completion, no general lower bound, not Lean, not audited before this
  audit. All accurate; the closure-free status is correct.
* **Imports.** Each row of the import table was checked against the merged
  source at its scope: `(I-PV)`, `(I-SPEC)` (composition3 §1.1), `(I-YARD)`
  (`X5(3)`, proved for `B = L`, `L >= 2`), `(I-DEF)` (x10-decoder-half §2,
  x10-t16 §2), `(I-ANCHOR-DEF)` (x10-anchor Definition 2.1),
  `(I-ANCHOR-M)` (x10-anchor Lemma 3.4 at `N_q = 4L(u+2)`), `(I-PLOC)`
  (x10-anchor Lemma 3.5 with audit repair R-A11),
  `(I-AO-SPAN)`, `(I-AO-LOC)`, `(I-CHAIN)` (x10-anchor-off Lemmas 2.4, 3.3 and
  Theorem 1, audited PASS with repairs). The uses are at `L >= 400`, inside
  those scopes. The repaired statements of x10-anchor are recorded but not
  re-audited as a whole; the specific constants used here are the audited
  ones.
* **Gap map.** The O4 entry's shiftmass paragraph is labelled unaudited and
  keeps O4 OPEN, which was accurate before this audit. A dated audit
  paragraph has been added under O4 with the verdicts; the O4 label is
  unchanged.
* **Gap-map verifier.** On the tree merged with `origin/optimal-noisy`,
  `python3 docs/research/verify_506_m2_gap_map.py` prints
  `OK: 702 gap-map checks passed`.

**PASS.**

## 7. Defects found in the author's verifier (context, not evidence)

These do not change the verdicts above but should not be repeated:

* `math.log` is used in decisions in `[B]`
  (`exp2 >= ... + math.log(N2)`, and the same for `N1`, the margin test and
  the majority), contradicting the docstring's "no floating point in any
  decision". The margins are wide; the claim is still false as stated.
* The `[E]` toy builds a wrapping window as `Y[t:] + Y[:t]`, whose length is
  `L`, not 16, so wrapping hits are never recognised. The toy checks only
  non-wrapping hits. The audit's corrected version (using `Y[:t+16-L]`)
  finds 17 located reads on `A^16 C` over `{A,C}` and verifies the span
  identity on all of them.
* The failure-budget check uses `2 * 2^{-(u+4)}` while the note's displayed
  sum has `2^{-(u+4)}`; the checked equality is for a different expression.
  The note's sum is `(15/16) 2^-u <= 2^-u`.
* Apart from the three defects above, the `p_loc`, `Phi_16`, `A_dag` and `R`
  computations of the author's verifier reproduce exactly.

## 8. Repairs applied to the audited note

| ID | Location | Repair | False as written? |
|---|---|---|---|
| R-1 | status, Section 0 bullet, ledger | "promise-certified located `ANCHOR`" -> "located `ANCHOR` that is `(P-complete)` on `H_SM`", with the explicit statement that `(P-sound)` is not proved | **Yes**: Definition P requires `(P-sound)` for every truth, and the note itself says it is open |
| R-2 | Theorem S statement | audit parenthetical: the `m = 1` concentration step is open, the `N_q` comparison is exact | No (qualification of an unproved claim) |
| R-3 | Section 4.2, `E2` | cite the Bernoulli reduction (anchor-off audit R-AO5) for the position count | No: the conclusion is valid via R-AO5, the display skipped the reduction |
| R-4 | Section 4.2, `B_2` | "`B_2 = 0.0770... < 1/4` at `L = 400`; `B_2(L) > 1/4` for `L >= 1677`" | **Yes**: the unqualified inequality is false for `L >= 1677` |
| R-5 | Section 4.2, Bernstein display | denominator corrected to `2 M (B_m + (1/4-B_m)/3)`, `M = L/h`; audit paragraph recording that `m = 1` is not established (`12 < 23.4106...` at `L = 400, u = 3`) and that the displayed `m >= 2` exponent falls below its target at `L = 1517` | **Yes as a proof**: the displayed exponent does not follow from the stated variance bound |
| R-6 | Section 4.2, union sentence | "would give `P[E3^c] <= 2^{-(u+3)}`", marked open after R-5 | No (qualification) |
| R-7 | Section 4.4 | independence restated over the `n` reads (no conditioning on the located set) and the missing unconditional expectation bound recorded | No: independence is immediate; the expectation step is a rigor gap |
| R-8 | Section 4.6 | `44(3+2/3) = 162.67` -> `161.33 = 484/3` | **Yes**: arithmetic error |
| R-9 | Section 5 item 4 | `0.054671...` -> `0.054680...` | **Yes**: wrong truncation |

The gap-map O4 entry gained a dated audit paragraph; O4 remains OPEN.

## 9. What this audit does and does not establish

* It re-derives and exactly checks the identity, the located bound, the vote
  margin (FKG-free), the `N_q` comparison, the `O(nL)` accounting and the
  `S451` memberships.
* It finds that Theorem S's failure bound is not proved: the `m = 1` case at
  `u = 3` fails with the stated variance bound, and the `m >= 2` argument is
  not uniform in `L`. No counterexample to Theorem S is claimed.
* It does not audit `B > L`, the `R > 1/4` part of `U \ E_16`, the `U \ SING`
  parts, the full slice `(P-sound)`, or any lower bound. O4 stays OPEN.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O4: is the shift-mass note's identity, located-mass bound, vote margin,
  Theorem S (interface, `N_q`, failure `2^-u`, `O(nL)`), `S451` witness and
  status record correct and honestly labelled?
- **Result.** Identity and located bound PASS; vote margin PASS (no FKG
  step); Theorem S interface PASS with repair, `N_q` PASS, `O(nL)` PASS,
  failure bound **FAIL** (proof gap: `m = 1` at `L = 400, u = 3` has justified
  exponent `12 < 23.4106...`; the displayed `m = 2` formula fails at
  `L = 1517`; `B_2(L) > 1/4` for `L >= 1677`); `S451` PASS with one decimal
  repair; status/imports/gap map PASS. O4 stays OPEN.
- **Epistemic class.** Independent audit with exact finite verification of the
  finite and arithmetic parts; the FAIL is a proof gap, not a refutation. Not
  Lean-checked, no milestone completion, no lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the slice
  `B = L`; `L >= 400`; `u >= 3`; Definitions P and V; the audited imports of
  the note's Section 1 at their scopes.
- **Evidence.** Sections 2-6;
  [verify_506_x10_shiftmass_audit.py](verify_506_x10_shiftmass_audit.py)
  (108 exact checks); `python3 docs/research/verify_506_m2_gap_map.py` ->
  `OK: 702 gap-map checks passed` on the merged tree.
- **Failed approaches.** Trying to derive the displayed Bernstein exponent
  from `Var X <= (L/h) E X` (it needs the factor `M` on `B_m`); trying to keep
  the `m = 1` union at `3/16` with `M = L/8` under that variance bound (the
  exponent is `12` at `L = 400, u = 3`); trying to extend the displayed
  `m = 2` exponent uniformly in `L` (it crosses at `L = 1517`). The FKG route
  of the earlier vote lemma was not attempted, because the FKG-free bound is
  what is used.
- **Recommended next packet.** Prove the sharper second moment
  `E[X^2] <= (33-2h) E X + (E X)^2` (sketched here) and redo `E3` with it, or
  weaken `(S3)` / raise `N_q` enough that the stated variance bound closes;
  make the `(4.4)` Hoeffding expectation unconditional; then the `R > 1/4`
  part of `U \ E_16`, the `U \ SING` parts and the full slice `(P-sound)`.
- **Branch and commit.**
  `research/506-s50-shiftmassaudit-20261215`, based on
  `origin/research/506-s50-shiftmass-20261215` merged with
  `origin/optimal-noisy`; signed commits per `AGENTS.md`, pushed to `origin`
  by the ssh URL.
