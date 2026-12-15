# Independent audit of the anchor-off packet: chain rigidity, hit spans and the spurious-hit `(P-sound)` budget (#506 milestone 2, exactly `eps = 1/20`, gap-map leaves O4/O5)

Status: **independent audit research note, PASS / PASS with repair / FAIL
per item; repairs R-AO1--R-AO5 applied to
[x10-anchor-off-506.md](x10-anchor-off-506.md) on the audit branch; no
closure is claimed and no general lower bound is proved.**

Session 50, 2026-12-15, branch
`research/506-s50-anchoroffaudit-20261215`, based on
`origin/research/506-s50-anchoroff-20261215` (commit `f34584b8`) with
`origin/optimal-noisy` merged in. The audited packet is
[x10-anchor-off-506.md](x10-anchor-off-506.md) and its verifier
[verify_506_x10_anchor_off.py](verify_506_x10_anchor_off.py); I wrote none of
it. Exactly `eps = 1/20`; no other noise rate is considered. No Lean, no
manuscript or slide change, no edit of a merged note other than the audited
packet and its gap-map entries.

Independent exact checker:
[verify_506_x10_anchor_off_audit.py](verify_506_x10_anchor_off_audit.py)
(written from scratch for this audit; standard library and
`fractions.Fraction` only; rational `atanh` bounds for every logarithm; 282
recorded checks; block [G] seeded Monte Carlo, evidence only and no decision
depends on it). It does not import or copy the branch's verifier.

Labels: **proved** (my own argument below), **verified finite** (exact
bounded computation; evidence for the displayed instances), **MC**
(labelled Monte Carlo, evidence only), **open**.

## 0. Verdicts

| Item | Verdict | Repair |
|---|---|---|
| definitions and imports at their audited scopes | **PASS with repair** | R-AO4: `[I-ANCHOR-C]` is audited only for `L >= 400`, and it does not combine with a per-class `(P-sound)` into `N_A <= 6 x 10^8 N*` |
| chain rigidity (Theorem 1) | **PASS** | none |
| hit spans (Lemma 2.4, Corollary 2.5) | **PASS** | none |
| multiplicity and anchor-count events (Lemmas 2.1--2.3) | **PASS with repair** | R-AO5: the Chernoff bound in Lemma 2.2 is applied to a position count; the valid read-level Bernoulli reduction gives the same exponent |
| spurious-hit mass `R` and Lemma 3.2 | **PASS** | none; the equality of Definition 3.1 uses `W_j` unique in `S`, which follows from the singleton `c` and should be said |
| located-read bound (Lemma 3.3) | **PASS** | none |
| majority margin (Lemma 3.4) | **PASS with repair** | R-AO1: the FKG step is not established (`C` is not decreasing); an FKG-free bound keeps Theorem 3 at `L >= 20`, hence at `L >= 400` |
| `(P-sound)` budget (Theorem 3) | **PASS with repair** | R-AO1, R-AO3 (the Hoeffding-union monotonicity sentence is wrong; the ratio argument proves it) |
| `C_0 <= 6 x 10^8` on the class | **PASS** | none; exact yardstick arithmetic |
| "promise-certified" / `N_A <= 6 x 10^8 N*` | **FAIL as stated** | R-AO4: on `{S in SING \ H^(16) : R(S) > 1/4}` neither clause applies |
| exact values of `R`, means and counts | **PASS** | none; all reproduced exactly |
| `R` unbounded | **PASS with repair** | the two displayed values do not prove unboundedness; the family `A^{L-1}C` does |
| abstention on the large-`R` words | **PASS for `L = 600`; FAIL as proved for `S_U`** | R-AO2: the displayed Chernoff exponent is invalid for a position count; the `S_U` second-word threshold step is not proved |
| located-step repair | **PASS** | none; `ANCHOR`'s steps are unchanged and no merged ANCHOR theorem is altered |
| claims of a universal statement or a closure | **PASS except the `N_A` sentence** | R-AO4 |

## 1. Definitions and imports at their scopes

**The objects.** From [x10-anchor-506.md](x10-anchor-506.md) Section 0 and
Section 2 (imported audited; the definition is (I-ANCHOR-DEF)):

* `SING = {S : some letter has multiplicity 1}`; at the slice `B = L`,
  `C_506(L) = H_10(L)` is the set of primitive length-`L` words
  (I-SPEC); `H^(k) = {S in H_10 : the L cyclic k-windows are pairwise
  distinct}`, and `H_SING16 = SING cap H^(16)`.
* `ANCHOR` (Definition 2.1), steps: (1) letter counts,
  `mhat_a = round((N_a/n - L/60)/(14/15))`, `c` the least letter with
  `mhat_c = 1`, else abstain; (2) `Ahat = {w : w contains c,
  count(w) >= n/4}` with `count` the `(read, cyclic position)` 16-mer count;
  (3) the offset map `j(w)` must be a bijection onto `0..15` and consecutive
  anchor windows must overlap, else abstain; (4) localisation and consensus:
  for a hit of `W_j` at read position `t`, locate at `i = t + j`, all hits
  must agree or the read is skipped, rotate the located read to put `i` at
  `0`, add to the counters, abstain if fewer than `n/2` reads are located;
  (5) majority word `g`, accept only if `g[0] = c` is unique, if `g`'s 16
  anchor windows equal `Ahat`, and if the majority recomputed from them
  equals `g`.
* The audited ANCHOR theorems: **Theorem A** (`(P-complete)` on
  `H_SING16`, `N_q = 4L(u+2)`, `c_q = 6 x 10^8`; the independent audit
  [x10-anchor-audit-506.md](x10-anchor-audit-506.md) gives **PASS with
  repair on `L >= 400`**, with the re-audit of the repaired statement still
  open) and **Theorem A'** (slice `(P-sound)` on `H^(16)`, absolute
  undisplayed `C_0`; audited PASS with repair R-A5).
* Definition P / V: [composition3-promise-506.md](composition3-promise-506.md)
  Section 3.2. `(P-complete)` is on a home class `H_q`; `(P-sound)` is for
  *every* `S in C_506` with `|S| <= B`; both at `n >= N_q` resp.
  `n >= C_0 N*(B,L,2^-u)`, `u >= 3`.

**What the packet imports, and whether at scope.**

| Import | Used where | Verdict |
|---|---|---|
| (I-PV), (I-SPEC), (I-DEF) | throughout | at scope; definitions agree with the merged notes |
| (I-YARD) `N* >= 10^-8 L(t+ln L)` | Corollary 3.5 | at scope, `delta = 2^-u`, `t = u`, `B = L`. The packet does not import `N*` monotone in `B` (composition3 `X5(1)`); it is not needed at `B = L` and is used only when the display is extended to `B >= L`. |
| (I-ANCHOR-DEF) | Sections 2--3 | at scope (definition) |
| (I-ANCHOR-M) `|mhat_a - m_a| < 1/2` at `n >= 4L(u+2)` | Lemma 2.1 | at scope: this is the repaired multiplicity constant of the anchor audit (`N_q = 4L(u+2)`), not the failed `3L(u+2)` one |
| (I-ANCHOR-C) Theorem A on `H_SING16` | Corollary 3.5 | **only audited for `L >= 400`**; Corollary 3.5 does not say so (R-AO4) |
| (I-ANCHOR-S) Theorem A' on `H^(16)` | `W33` example | at scope (`W33 in H^(16)`, `L = 33 >= 16`); only the existence of an absolute `C_0` is used |

The import table's claim "No unaudited statement is used as a premise" is
correct for the table as such. The combination in Corollary 3.5 is what goes
beyond the audited scopes.

## 2. Chain rigidity (Theorem 1)

**Verdict: PASS.** My re-proof at `B = L`, `S in SING`, `L >= 17`,
`u >= 3`, `n >= 4L(u+2)`:

Let `c*` be the least singleton letter of `S`, at `p`, and
`W_j = S[p-j .. p-j+15]` (`j = 0..15`, cyclic). Let
`E1 = {mhat_a = m_a for all a}` and `E2 = {count(W_j) >= n/4 for j = 0..15}`.

1. **`W_j` are pairwise distinct.** If `W_j = W_{j'}`, the unique `c*` of
   `S` occurs in the common word at offsets `j` and `j'`; hence `c*` occurs
   in `S` at two positions congruent to `p-j+j = p` and `p-j+j'`, so
   `j = j' mod L`; with `|j-j'| <= 15 < L`, `j = j'`.
2. On `E2`, every `W_j` lies in `Ahat` (it contains `c` at offset `j`), and
   there are 16 of them.
3. The chain check requires `j(w)` to be a bijection `Ahat -> {0..15}`.
   Suppose `w in Ahat` has `c` at two offsets `q != q'`. Whichever offset is
   assigned to `w`, the word `W_q` (which is in `Ahat` and has `c` exactly at
   offset `q`) must also be assigned `q`, so two words share `q`: not
   injective. Hence every `w in Ahat` has `c` exactly once.
4. Then `w -> j(w)` is injective on `Ahat`, `W_j -> j`, and the 16 distinct
   `W_j` already fill `0..15`; a bijection forces `|Ahat| = 16` and
   `Ahat = {W_0,...,W_15}`.
5. If the check fails, step 3 abstains by definition.

Nothing uses `H^(16)`: step 1 uses only the singleton, and steps 2--4 only
the threshold. On `E1`, `c` is the least singleton of `S` (or step 1
abstains when `S notin SING`). Correct.

The independent checker re-checks the combinatorial core on small analogues
(`[D]`: `k = 2,3`, binary, exhaustive over `V` chains).

## 3. Hit spans (Lemma 2.4, Corollary 2.5)

**Verdict: PASS.** The coordinate convention is the one of `ANCHOR` step 4:
`i = t + j`, so a read starting at `x` with a true hit has
`i = p - x` (`x + t = p - j`). For a located read all hits give the same
`i`; a hit at offset `j` starts at `t = i - j` and reads
`read[t+s] = W_j[s] = S[p-j+s]` for `s = 0..15`. With `r = s - j`,
`read[i+r] = S[p+r]` for `r in [-j, 15-j]`; intersecting over the hit
offsets `J` gives the claimed span `[-max J, 15 - min J]`. Since
`max J >= 0` and `min J <= 15`, `0` lies in it, so the counter at offset `0`
sees `S[p]`. If `i = p - x`, the window at `t = i-j` is the truth window
`W_j`, hence uncorrupted.

Corollary 2.5 also checks: step 5 forces `g[-j..15-j] = W_j` for every `j`
(16 distinct windows against a 16-element `Ahat`), so
`g[q] = S[p+q]` for `q in [-15,15]`; the union of the intervals is
`[-15,15]`. This is only 31 positions and is not used to identify `g`; the
consensus is. PASS.

## 4. Multiplicity and anchor-count events

**Lemma 2.1** is the imported (I-ANCHOR-M) at `n >= 4L(u+2)`: PASS (the
anchor audit's multiplicity repair is exactly this constant).

**Lemma 2.3** (distinctness) is step 1 above: PASS.

**Lemma 2.2: PASS with repair R-AO5.** The note writes the mean read count
as `n sum_e K(e,W_j) >= n (19/20)^16` and applies Chernoff with exponent
`D(1/4 || 43/100)`. But `count(W_j)` is a sum over reads of
`X = #positions whose window is W_j`, and `X` can be as large as `L`, not
`1`; the Bernoulli exponent `D(1/4||43/100)` is not directly the exponent
of that position count. The valid reduction is: `count(W_j)` is at least
the number of reads containing `W_j` at least once; these indicators are
independent Bernoulli with parameter at least `(19/20)^16 > 43/100` (the
window at the true position `p-j` is `W_j` unless corrupted). Chernoff for
this sum gives exactly `exp(-n D(1/4||43/100))`, and the rest of the proof
(the union over 16 windows at `n >= 4L(u+2)`, `L >= 17`) is unchanged. The
conclusion `P[E2] >= 1 - 2^{-(u+3)}` stands. Applied to the note.

## 5. `R(S)`, located reads and the vote budget

**Definition 3.1: PASS, with an implicit point.** For `S in SING` the two
expressions agree because `W_j` contains `c` exactly once, so `W_j` occurs
exactly once among the windows of `S` (any occurrence contains `c` at offset
`j` and must start at `p-j`). The note should say this; the exact checker
confirms it on every named word. `R(S)` is then exactly the expected number
of spurious hits of one read.

**Lemma 3.2: PASS.** A hit at `(j,t)` with underlying truth window
`e = S[x+t..]` has `i = t+j`; if `e = W_j` then `x+t = p-j`, so
`i = p-x`; conversely `i = p-x` gives `e = W_j`. Summing `K(e,W_j)` over the
`L` positions (each window once, `S` primitive) gives `R(S)`.

**Lemma 3.3: PASS.** `M` (located at `i != p-x`) implies no clean hit, so
`E[M] <= n(1-p_loc)`. `C` (located at `p-x`) is at least the indicator of
"clean and no spurious hit": `E[C] >= n(p_loc - R)` by the union bound and
Markov. Correct.

**Lemma 3.4: PASS with repair R-AO1.**
`V <= M + 1[the aligned read position is corrupted]` gives
`E[V] <= E[M] + n/20`: correct. For `G` the note asserts that
`C = {located at p-x}` is decreasing in the corruption set and applies FKG
to get `P[C and not corrupted at r] >= (19/20) P[C]`. The monotonicity is
not established: removing a corruption can destroy `C` by *creating* a hit
at a wrong `i`. An exact small analogue (`k = 3`, binary, `S = AAACAAA`,
`x = 0`, corruption set `{0,1,5,6}`) has the read located at `p-x` before
removing the corruption at `0` and skipped after; the checker records the
construction. The inequality itself survived every exact toy enumeration I
ran (the minimum of `P[not corrupted at r | C]` was `361/363`, well above
`19/20`), but it is not proved.

What is immediate is the FKG-free bound `E[G] >= E[C] - n/20` (the expected
number of corrupted positions is `n/20`, with no conditioning). It gives the
margin `2 p_loc - 1 - R - 1/10 = 0.19044...` at `R = 1/4` and the Hoeffding
union for `L >= 20` (checked exactly at `L = 400, 10^4` in `[F]`), hence for
the packet's `L >= 400`. The FKG inequality is needed only for
`17 <= L <= 19` at `u = 3,4`. Repair applied to the note (the theorem keeps
its statement; the audit records the restriction).

## 6. `(P-sound)` error budget and `C_0`

**Theorem 3 as a per-truth statement on the class: PASS with repairs
R-AO1/R-AO3.** With `R(S) <= 1/4`:
`E[G]-E[V] >= (19/20)(p_loc - R) - (1-p_loc) - 1/20 = margin`, exactly
`11242425903960578776913/52428800000000000000000 = 0.214432...` at
`R = 1/4`; `margin(R)` vanishes exactly at `R0 = 0.475718...`. Hoeffding for
`X_t = G_t - V_t in [-1,1]` gives `exp(-n margin^2/2)`; the union over `L`
positions is `L exp(-n margin^2/2)`. The note says "both sides increase in
`L` and `u`", which is false as a monotonicity statement (both decrease).
What is true (R-AO3) is that the ratio to `2^{-(u+3)}` is decreasing in
`L >= 17` and in `u >= 3` (log-derivatives `1/L - 2(u+2) margin^2` and
`ln 2 - 2L margin^2`, both negative), and it is `< 1` at `L = 17, u = 3`;
the checker verifies the rational comparisons. The total
`2^{-(u+1)} + 2^{-(u+3)} + 2^{-(u+3)} = (3/4) 2^-u` is correct and is
`<= 2^-u`.

**`C_0`: PASS.** `N* >= 10^-8 L(u+ln L)`, so
`6 x 10^8 N* >= 6L(u+ln L)` and `4L(u+2) <= 6L(u+ln L)` for `u >= 3`,
`L >= 2` (`4(u+2) <= 6(u+ln L)` iff `8 <= 2u + 6 ln L`, true since
`ln L >= ln 2 > 1/3`). Hence `N_q = 4L(u+2) <= 6 x 10^8 N*(L,L,2^-u)`,
and with `N*` monotone in `B` (`X5(1)`) the same holds for
`N*(B,L,2^-u)`, `B >= L`: **yes, `n = O(N*)` uniformly in `B >= L`**, with
constant `6 x 10^8`, against the minimax requirement `N*` of composition3
Section 1.2. Since the error bounds only improve with `n`, `(P-sound)` on
the class holds at every `n >= C_0 N*` with `C_0 = 6 x 10^8`.

**`N_A <= 6 x 10^8 N*`: FAIL as stated (repair R-AO4).** `N_A` is the least
`n` at which the length-blind `A` achieves supremum error `<= delta`
(composition3 Section 1.2). The note has `(P-sound)` only on
`{S notin SING} u {R(S) <= 1/4}` and `(P-complete)` only on `H_SING16`
(audited at `L >= 400`). On `{S in SING \ H^(16) : R(S) > 1/4}` neither
applies; that set is nonempty (`S_U`, the `L = 600` witness and `A^399 C`
all have `R > 1/4` and are not in `H^(16)`), and no wrong-output bound is
known there.
So the branch is not promise-certified in the sense of Definition P and no
bound on `N_A` follows. The `C_0` part is unaffected. Repair applied.

## 7. Exact values

**Verdict: PASS.** My checker recomputes every value from the definition
(no branch code) and all agree with the note:

| word | `L` | exact `R` | decimal |
|---|---|---|---|
| `A^16 C` | 17 | `799006685782884121/5120000000000000000` | `0.156055993` |
| `S*` | 33 | `69423884163759289897/1244160000000000000000` | `0.055799804` |
| `S40` | 40 | `63506497827175170349/29859840000000000000000` | `0.002126820` |
| `S400T` | 400 | `882273293768861099/220399211520000000000000000` | `4.00307e-9` |
| `W33` | 33 | `799006685782884121/2560000000000000000` | `0.312111987` |
| `S_U` | 2000 | `29675907316662099138061/122880000000000000000` | `241.503152` |
| `L = 600` witness | 600 | `37736242496541452827489/6635520000000000000000` | `5.687006067` |
| `A^399 C` | 400 | `5833547812900836967421/122880000000000000000` | `47.473534` |

`A^16 C`, `S*`, `S40` and `S400T` are primitive, `SING`, and (except
`A^16 C`) not in `H^(16)`; each has `R <= 1/4`, so the class is nonempty at
the packet's scope. `W33` (which is in `H^(16)`) and `A^399 C` both have
`R > 1/4`, so the `1/4` condition is sufficient, not necessary. The exact means also agree:
`S_U`: `C A^15` `1908826972335310165069/122880000000000000000 = 15.534074`,
`C G A^14` `103408286333690108081/368640000000000000000 = 0.280513`;
`L = 600`: `C A^15` `1248931555845572395241/276480000000000000000 = 4.517258`,
`C G A^14` `3445451841305859365573/6635520000000000000000 = 0.519244`. The
counts `A^16`: `1952` in `S_U`, `583` in `L = 600`, `384` in `A^399 C` all
agree.

**`R` unbounded: PASS with repair.** The two displayed values do not prove
unboundedness. The family `A^{L-1}C` does: the `A^16` window occurs `L-16`
times and, for `j >= 1`, `W_j` differs from it at one position, so
`R(A^{L-1}C) >= 15(L-16)(19/20)^15/60 -> infinity` (checked exactly at
`L = 100, 1000`). The note's Section 5 now records this.

## 8. Abstention on the large-`R` words

**`L = 600` witness: PASS (with the corrected exponents R-AO2).** `c = C`
at `p = 300`, and `C G A^14 = W_0` is a truth window, so
`count(C G A^14) >= Bin(n, (19/20)^16)` and it lies in `Ahat` except with
probability `<= 2^{-(u+2)}`. `C A^15` has exact mean `4.517258...`; as a
`[0,L]`-valued position count its exponent is
`n D(1/(4L) || mean/L) = 14.24 (u+2) >= (u+2) ln 2` at `L = 600`, so it too
is in `Ahat` except with probability `2^{-(u+2)}`. Both have `c` at offset `0` and
are distinct, so the offset map is not injective and `ANCHOR` abstains with
probability `>= 1 - 2^{-(u+1)}`. (The note's `exp(-n/10)` was not justified;
the repaired exponent is.)

**`S_U`: FAIL as proved (R-AO2), exact mean PASS.** `C A^15 = W_0` is a
truth window, so it is in `Ahat` w.h.p. The exact mean of `C G A^14` is
`0.280513... > 1/4`, but the displayed exponent `n D(1/4||mean)` treats a
read as contributing a Bernoulli variable, whereas it can contribute up to
`L` positions. The correct `[0,L]` exponent is
`n D(1/(4L) || mean/L)`, about `0.034` at `L = 2000`, `u = 3`
(`n = 40000`), far below `(u+2) ln 2`; so that route does not prove
`C G A^14 in Ahat`. A concentration argument for the position count (which
has mean `0.28n` and is a sum of many strongly correlated window
indicators) is missing. The conclusion (a clash at offset `0`) is plausible
but **open**; the audit does not claim it.

**`A^399 C`: PASS (no contradiction).** Its exact `R = 47.47 > 1/4`, so
Theorem 3 does not cover it; the abstention at the located gate is MC only.
My own seeded MC (`n = 2000`, `[G]`) gives `|Ahat| = 16` and a located
fraction `0.0025`, corroborating the note's MC (evidence only). This is
consistent with the analysis: spurious `C`s make the hits disagree, while
`R > 1/4` makes Lemma 3.3 vacuous.

## 9. The located-step repair

From the merged history: `a8c32a2b` repaired the located-read probability of
[x10-anchor-506.md](x10-anchor-506.md) (the earlier bound allowed a
corruption at the marker `p` itself, which kills all 16 windows), and the
anchor audit's R-A11 replaced it by the exact `p_loc` for `L >= 17` (the
audit's value at `L = 16` was too high; `L = 16` is excluded).

**What it changes in `ANCHOR`: nothing.** The repair touches only the error
analysis of Theorem A (Lemma 3.5 and the located tail). The five steps of
Definition 2.1 are unchanged, and the anchor-off packet does not edit
[x10-anchor-506.md](x10-anchor-506.md) (it edits only the gap-map progress
entries).

**Does it alter a merged ANCHOR theorem, and do they still hold?** The
merged Theorem A is stated with the exact
`p_loc = 2019089894973348173767/2621440000000000000000 = 0.770221...` and
`N_q = 4L(u+2)`. With `p_loc >= 3/4`,
`D(1/2||p_loc) >= D(1/2||3/4) >= 1/7` and `n/7 >= (u+3) ln 2` at
`n = 4L(u+2)`, `L >= 17`, so the located-tail Chernoff is valid and Theorem
A holds at its repaired scope for `L >= 400` (the range the independent audit
accepted). The anchor audit's Section 9 says the independent re-audit of the
repaired statement is still open; this audit re-verifies the exact `p_loc`
(sentinel sum, inclusion-exclusion for `17 <= L <= 30`, a transfer DP for
`L >= 31`) but does not re-audit Theorem A. The anchor-off note uses `p_loc`
at `L >= 17`, the corrected scope. PASS.

## 10. What remains

* **The universal `(P-sound)` on `SING \ H^(16)` is open.** The only
  uncontrolled quantity is the mislocated located reads: a mislocated read
  needs every hit at one shift `d != 0` and no clean hit, so its votes are
  `S[p+r+d]`. A bound on the shift mass `sum_{d != 0} P[all hits at d]`
  would replace `1 - p_loc` and settle the class `R > 1/4`. (The FKG step
  would also need a proof, or `L >= 20`.)
* **`S_U`'s second-word threshold step** needs a concentration argument for
  the 16-mer position count.
* **A decoder for `U cap (H^(16))^c`**: no `(P-complete)` on `U \ E_16` is
  proved; `ANCHOR` is not `(P-complete)` on `SING \ H^(16)` (the `L = 600`
  abstention is exact), and no wrong accepted output is known, so there is
  no exact obstruction to `(P-sound)` either.
* **No closure**: O4 and O5 stay OPEN; `B > L`, composition into `X10'`,
  and the universal clause are untouched.

## 11. Checker and repairs

`python3 docs/research/verify_506_x10_anchor_off_audit.py`: 282 exact checks
(`Fraction`/integer decisions, rational `atanh` log bounds): `p_loc` three
ways, `C_0` arithmetic, the read law for `k < L` exhaustively at `L = 3,4`,
window distinctness, a chain-rigidity analogue, every `R` and mean value,
the class memberships, the unboundedness family, the margin and Hoeffding
comparisons, the FKG-free margin, and one labelled MC block [G].

Repairs applied to [x10-anchor-off-506.md](x10-anchor-off-506.md):

* **R-AO1** (Lemma 3.4): the FKG monotonicity of `C` is not established;
  recorded, with the FKG-free bound that keeps Theorem 3 at `L >= 400`.
* **R-AO2** (Section 4): the `[0,L]` Chernoff exponents; the `L = 600`
  clash is proved, the `S_U` second-word threshold step is recorded as open.
* **R-AO3** (Theorem 3): the Hoeffding-union monotonicity replaced by the
  correct ratio argument.
* **R-AO4** (Corollary 3.5): `C_0` only on the class; `[I-ANCHOR-C]` only at
  `L >= 400`; the `N_A <= 6 x 10^8 N*` sentence removed.
* **R-AO5** (Lemma 2.2): the position count reduced to the read-level
  Bernoulli sum before applying Chernoff.

## Ledger

- **Question.** Independent audit of the anchor-off packet at exactly
  `eps = 1/20`, slice `B = L`, `L >= 400`: are the merged `ANCHOR`
  definitions and imports used at their audited scopes, do chain rigidity,
  hit spans, the `R(S)` values, the `(P-sound)` budget with
  `C_0 <= 6 x 10^8`, the large-`R` abstentions and the located-step repair
  hold, and is anything claimed beyond them?
- **Result.** Mostly PASS with repairs. Re-proved: chain rigidity, hit
  spans, the `R`/`mean`/`count` values, the margin and the `C_0` arithmetic
  (`n = 4L(u+2) <= 6 x 10^8 N*` uniformly in `B >= L`). Repaired: the
  Lemma 2.2 Chernoff reduction, the Hoeffding-union monotonicity, the
  Section 4 exponents and the Corollary 3.5 scope. Found open: the FKG step
  of Lemma 3.4 (recovered at `L >= 400` by an FKG-free bound) and the
  `S_U` second-word threshold step. FAIL as stated: `N_A <= 6 x 10^8 N*`.
  No universal `(P-sound)`, no closure.
- **Epistemic class.** Independent audit (exact mathematics + exact finite
  verification + labelled MC evidence); no Lean, no milestone completion,
  no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; `B = L`;
  `L >= 400` for the slice statements; Definition P/V; the Section 1
  imports at their audited scopes.
- **Evidence.** `verify_506_x10_anchor_off_audit.py` (282 exact checks;
  `[G]` evidence only); the argument of Sections 2--6, 8--9.
- **Failed approaches.** Trying to read `D(1/4||mean)` as the Chernoff
  exponent of a position count; trying to use the monotonicity of `C` for
  FKG (an exact analogue counterexample); trying to derive `N_A` from
  `(P-complete)` on `H_SING16` plus `(P-sound)` on a subclass.
- **Recommended next packet.** A bound on the mislocated-read shift mass
  (or a decoder for `U cap (H^(16))^c`); a concentration proof for the
  `S_U` position count; and the re-audit of the repaired `ANCHOR` Theorem A.
- **Branch and commit.** `research/506-s50-anchoroffaudit-20261215`, based
  on `origin/research/506-s50-anchoroff-20261215` (`f34584b8`) with
  `origin/optimal-noisy` merged; signed commits per `AGENTS.md`.
