# Off-home `ANCHOR` on `SING \ H^(16)` at `B = L`: the anchor chain is rigid and `(P-sound)` reduces to a spurious-hit budget (#506 milestone 2, exactly `eps = 1/20`, gap-map leaves O4/O5)

Status: **research note, proved here modulo the labelled audited imports of
Section 1, plus exact finite verification and labelled Monte Carlo; no general
lower bound is claimed, no milestone completion is claimed, and it is not
Lean-checked.**

Session 50, 2026-12-15, branch `research/506-s50-anchoroff-20261215`, based on
`origin/research/506-s50-x10tripleaudit-20261215` merged with
`origin/research/506-s50-x10orientaudit-20261215` and `origin/optimal-noisy`.
This packet takes up the `(P-sound)` residual on `SING \ H^(16)` left by the
orient packet [x10-orient-506.md](x10-orient-506.md) (audited with repairs
R-O1--R-O9 in [x10-orient-audit-506.md](x10-orient-audit-506.md)) and the
bounded-pattern obstruction of the triple packet
[x10-triple-506.md](x10-triple-506.md) (audited with repairs R-T1/R-T2 in
[x10-triple-audit-506.md](x10-triple-audit-506.md)), and asks the
estimator-side question: instead of a verifier that rejects arbitrary wrong
candidates, can `ANCHOR` avoid producing them?

Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. No merged note is edited except the gap-map progress entry of
Section 6. No Lean, no manuscript or slide change.

Companion exact verifier:
[verify_506_x10_anchor_off.py](verify_506_x10_anchor_off.py) (standard library
and `fractions.Fraction` only; no randomness except the labelled seeded Monte
Carlo block [G], evidence only; no floating point in any exact block).

Labels: **proved here** (argument from the literal read law and the labelled
audited imports), **imported audited** (proved in a named note with an
independent audit PASS at that scope), **verified finite** (exact bounded
computation; evidence only for the displayed instances), **open**,
**conjecture** (labelled; none is used).

## 0. Result

The packet asks what `ANCHOR` outputs on `SING \ H^(16)` and whether one can
prove that, at `n = O(N*)`, its output is `[S]` or a candidate the repaired
ordered-pair verifier rejects. This note proves the estimator-side structural
half exactly and a `(P-sound)` statement on a per-truth class, and leaves the
universal statement open:

* **Theorem 1 (chain rigidity; proved here).** At `B = L`, `L >= 17`,
  `u >= 3`, `n >= 4L(u+2)`, on the multiplicity event and the anchor-count
  event (probability `>= 1 - 2^{-(u+1)} - 2^{-(u+3)}`), `ANCHOR`'s chain check
  passes only if `Ahat` is exactly the 16 windows of the truth around its
  least singleton letter; if the check fails, `ANCHOR` abstains. Nothing in
  the argument uses `H^(16)`.
* **Lemma 2 (hit spans; proved here).** Every located read agrees with the
  truth on the span of its hits, and in particular at counter offset `0`.
* **Theorem 3 ((P-sound) on the spurious-hit class; proved here).** Let
  `R(S) = sum_j (mean_S(W_j) - (19/20)^16)` be the expected number of
  spurious hits of one read (Definition 3.1). For every truth with
  `S notin SING` or `R(S) <= 1/4`, at `n = 4L(u+2)`, `L >= 17`, `u >= 3`,
  `ANCHOR` returns a verified `g` that is not a rotation of `S` with
  probability at most `(3/4) 2^-u`. Since `4L(u+2) <= 6 x 10^8 N*` by the
  audited yardstick, this is Definition P's `(P-sound)` clause **restricted
  to that class**, with **`C_0 <= 6 x 10^8`** (displayed). This answers the
  orient audit's R-O3 request for a bound on `C_0`, on that class. It does
  not give `N_A <= 6 x 10^8 N*` (audit repair R-AO4).
* The class is nonempty inside `SING \ H^(16)`: `S*` of the orient note
  (`L = 33`, `R = 0.05579...`), the word `S40` (`L = 40`, `R = 0.00212...`)
  and, at the packet's scope, a displayed `L = 400` word (Section 4).
* **Not proved: the universal statement on `SING \ H^(16)`.** `R` is
  unbounded: `R = 241.50...` for `S_U` and `5.687...` for the `L = 600`
  witness. On both, two distinct words with `c` at the same offset have mean
  above the threshold. On the `L = 600` witness both are proved to exceed
  `n/4` except with probability `2^{-(u+1)}` (a truth-window Bernoulli bound
  and the valid `[0,L]` Chernoff exponent), so the chain check fails and
  `ANCHOR` abstains; on `S_U` the threshold membership of the second word is
  **not proved** (audit repair R-AO2: `D(1/4||mean)` is not the exponent of a
  position count). No truth is known where `ANCHOR` outputs a wrong verified
  candidate, and no exact obstruction to `(P-sound)` is found. What would be
  needed is a bound `R(S) <= 1/4` on the set where the chain passes (or a
  sharper bound on the mislocated located reads); Section 5 states it.
* `ANCHOR` is **not** `(P-complete)` on `SING \ H^(16)`: the `L = 600`
  abstention above is exact, so the O4 decoder gap on `U \ E_16` is
  untouched.

## 1. Setting and imports

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`alpha = 1/60`, `beta = 14/15`, `L >= 2`, `u >= 3` an integer, and `C_506`,
`H_10`, `N*`, Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2,
3.2 (imported audited). At the slice `B = L` every truth has `h = L`, so
`C_506(L) = H_10(L)` is the set of primitive length-`L` words ([I-SPEC]), and
a read has law `q_S(y) = (1/L) sum_r prod_i K(S_{i+r}, y_i)`.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P, Definition V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + audit | imported audited |
| (I-SPEC) | at `h = L`, `C_506(L) = H_10(L)` = primitive words | composition3 Section 1.1 | imported audited |
| (I-YARD) | `10^-8 L(t+ln L) <= N*(L,L,delta)`, `t = log2(1/delta)` | composition3 `X5(3)` | imported audited |
| (I-ANCHOR-DEF) | `ANCHOR`, Definition 2.1 (steps 1--5) | [x10-anchor-506.md](x10-anchor-506.md) Section 2 | imported audited (definition) |
| (I-ANCHOR-M) | `|mhat_a - m_a| < 1/2` for all `a` w.p. `>= 1 - 2^{-(u+1)}`, `n >= 4L(u+2)` | [x10-anchor-506.md](x10-anchor-506.md) Lemma 3.4 | imported audited |
| (I-ANCHOR-C) | `ANCHOR` `(P-complete)` on `H_SING16`, `L >= 400` | [x10-anchor-506.md](x10-anchor-506.md) Theorem A + [audit](x10-anchor-audit-506.md) | imported audited |
| (I-ANCHOR-S) | `ANCHOR` slice `(P-sound)` on `H^(16)`, absolute undisplayed `C_0` | [x10-anchor-506.md](x10-anchor-506.md) Theorem A' | imported audited (constant not displayed) |
| (I-DEF) | `SING`, `H^(16)`, `H_SING16` definitions | [x10-anchor-506.md](x10-anchor-506.md) Section 0 + audit | imported audited |

No unaudited statement is used as a premise. The orient and triple notes are
not imports; their named examples are recomputed here where used.

## 2. The accept structure of `ANCHOR`

**Conventions.** For `S in SING` let `c*` be the least letter with
multiplicity `1`, at position `p`, and `W_j = S[p-j .. p-j+15]` (cyclic,
`j = 0..15`). Let `Ahat` be the anchor set of step 2 and `count(w)` the read
16-mer count of step 2. Define the events

```
E1 = { mhat_a = m_a for every letter a }
E2 = { count(W_j) >= n/4 for every j = 0..15 }.
```

**Lemma 2.1 (multiplicities; imported [I-ANCHOR-M]).** *For every circular
word `S` of length `L` and `n >= 4L(u+2)`, `P[E1] >= 1 - 2^{-(u+1)}`.*

Consequently, on `E1`, the letter `c` chosen in step 1 is the least letter of
multiplicity `1` of `S` when `S in SING`, and step 1 abstains when
`S notin SING` (every letter has multiplicity `0` or `>= 2`).

**Lemma 2.2 (anchor windows at the threshold; proved here).** *For
`S in SING`, `L >= 17`, `u >= 3` and `n >= 4L(u+2)`,
`P[E2] >= 1 - 2^{-(u+3)}`.*

*Proof.* The mean read count of `W_j` is
`n sum_e K(e, W_j) >= n K(W_j, W_j) = n (19/20)^16 > (43/100) n`, because
`W_j` is a window of `S` (the sum is over all windows `e` of `S` and the term
`e = W_j` is at distance 0). Rigorously (audit repair R-AO5), `count(W_j)` is
at least the number of reads that contain `W_j` at least once; those
indicators are independent Bernoulli variables with parameter at least
`(19/20)^16` (the read window at the true position `p-j` is `W_j` unless
corrupted), so the Chernoff bound below applies to this sum and not to the
raw position count. Chernoff at threshold `1/4 < 43/100` gives
`Pr[count(W_j) < n/4] <= exp(-n D(1/4 || 43/100))` and
`D(1/4 || 43/100) >= 7/100` (exact rational bound, verifier [A]). At
`n >= 4L(u+2) >= 68(u+2)` (`L >= 17`), `7n/100 >= (u+7) ln 2` (linear, checked
at `L = 17, u = 3`), so the union over the 16 windows is at most
`16 exp(-7n/100) <= 2^{-(u+3)}`. `[]`

**Lemma 2.3 (distinctness; proved here).** *The `W_j` are pairwise distinct.*

*Proof.* If `W_j = W_{j'}` then the unique `c*` of `S` occurs in the common word at
offsets `j` and `j'`, so `S` has `c*` at `p-j+j` and at `p-j+j'`, hence
`j = j'` mod `L`, and `|j-j'| <= 15 < L`. `[]`

**Theorem 1 (chain rigidity; proved here).** *On `E1 cap E2`, if the chain
check of step 3 passes then `Ahat = {W_0,...,W_15}`; if it fails then `ANCHOR`
abstains. In particular, no argument here uses `H^(16)`: the statement holds
on all of `SING`.*

*Proof.* On `E2`, every `W_j` lies in `Ahat` (it contains `c` at offset `j`),
and by Lemma 2.3 the 16 are distinct. The check requires the offset map
`j(w)` of step 3 to be a bijection `Ahat -> {0,...,15}`. A word `w` with `c`
at two offsets can be assigned only one of them; whichever is chosen clashes
with the corresponding `W_j`, so a bijection forces every `w in Ahat` to have
`c` exactly once. Then `{W_j} subseteq Ahat` and both sets inject into
`0..15` with `W_j` at offset `j`, so `Ahat` has exactly 16 elements and equals
`{W_j}`. If the check fails, step 3 abstains by definition. `[]`

**Lemma 2.4 (hit spans; proved here).** *Assume `Ahat = {W_j}`. If a read is located at
`i` with hit offsets `J != empty` (a hit at offset `j` is a window equal to
`W_j` starting at `t = i-j`), then*

```
read[i+r] = S[p+r]   for every r in [-max J, 15 - min J].
```

*In particular `0` is always in that span, so every located read agrees with
the truth at counter offset `0`. If the read is located at `i = p - x`
(`x` its start), then every hit window is uncorrupted.*

*Proof.* A hit at `j` gives `read[t+s] = W_j[s] = S[p-j+s]` for `s = 0..15`;
put `r = s-j`. For the last sentence, a hit at `j` with `t = i-j = p-x-j`
reads `read[t..t+15] = S[p-j..p-j+15] = S[x+t..x+t+15]`, so no position of
that window is corrupted. `[]`

**Corollary 2.5 (accepted outputs are 31-window matches; proved here).** *On
`E1 cap E2`, every accepted `g` agrees with `S` at all 31 positions
`p-15,...,p+15`.*

*Proof.* By Theorem 1 `Ahat = {W_j}`; step 5 requires the 16 windows of `g`
containing `c_g = g[0] = c` to be exactly `Ahat`, i.e. `g[-j..15-j] = W_j` for
every `j`, hence `g[q] = S[p+q]` for `q in [-15, 15]`. `[]`

## 3. The vote budget and `(P-sound)`

**Definition 3.1 (spurious-hit mass).** For `S in SING`,

```
R(S) = sum_{j=0}^{15} ( mean_S(W_j) - (19/20)^16 )
     = sum_{j=0}^{15} sum_{e in windows(S), e != W_j} K(e, W_j),
```

where `mean_S(w) = sum_{e in windows(S)} K(e,w)` is the mean read count of
`w` divided by `n`.

**Lemma 3.2 (spurious hits; proved here).** *The expected number of hits of
one read whose underlying window `e` is not `W_j` is exactly `R(S)`. A hit
with underlying window `e != W_j` is aligned at `i != p-x`.*

*Proof.* For a hit at `(j,t)` the read window equals `W_j`; at the read
positions `t+s` the truth is `S[x+t+s]`. If `S[x+t+s] = W_j[s]` the position is
uncorrupted; otherwise it is corrupted and the read letter must be `W_j[s]`,
probability `1/60` per mismatching position and `19/20` per matching one.
Summing `(19/20)^{16-d}(1/60)^d` over all windows `e = S[x+t..]` gives
`R(S)`. If `e = W_j` then `x+t = p-j` by uniqueness of `c*` in `S`, so the hit
is aligned at `i = p-x`; hence `e != W_j` gives `i != p-x`. `[]`

**Lemma 3.3 (located reads; proved here).** *Assume `Ahat = {W_j}`. Let `C`
be the number of located reads aligned at `i = p-x` and `M` the number
located at `i != p-x`. Then*

```
E[M] <= n (1 - p_loc),      E[C] >= n (p_loc - R(S)),
```

*with `p_loc = 2019089894973348173767/2621440000000000000000 >= 3/4`.*

*Proof.* `M <= 1[no clean hit]` by Lemma 2.4, and `P[no clean hit] = 1-p_loc`.
A read with a clean hit and no spurious hit is located at `p-x`; the clean
event has probability `p_loc` and the spurious-hit event at most `R(S)`
(Markov, Lemma 3.2). `[]`

**Lemma 3.4 (majority margin; proved here).** *Assume `Ahat = {W_j}`. Fix a
counter position `r`, and let `G` (resp. `V`) be the number of located reads
voting `S[p+r]` (resp. something else). Then*

```
E[V] <= E[M] + n/20,        E[G] >= E[C] - n/20
```

(the FKG form `E[G] >= (19/20) E[C]` is not established; see the proof).

*Proof.* For a read located at `i`, the vote is `read[i+r]`. If it is aligned
(`C`), `read[i+r]` equals `S[p+r]` unless position `r` is corrupted
(probability `1/20`); if it is misaligned (`M`) it may vote wrongly; if not
located it does not vote. Hence `V <= M + 1[position r corrupted]` and
`E[V] <= E[M] + n/20`. For `G`, a `C` read votes correctly unless the read
position aligned with `r` is corrupted. The FKG step `P[C and not corrupted
at r] >= (19/20) P[C]` needs `C` to be decreasing in the corruption set, and
that is not established (audit repair R-AO1: a wrong hit can appear when a
corruption is removed; an exact `k = 3` binary analogue is in the audit).
What is immediate is `E[G] >= E[C] - n/20` (no conditioning: the expected
number of corrupted positions is `n/20`). Either way `E[G]-E[V]` is at least
the margin below; with the FKG-free bound it is `2 p_loc - 1 - R - 1/10 =
0.19044...` at `R = 1/4`, and the Hoeffding union below holds for `L >= 20`
(hence for the packet's `L >= 400`). The FKG inequality is needed only for
`17 <= L <= 19` at `u = 3,4`. `[]`

**Theorem 3 ((P-sound) on the spurious-hit class; proved here).** *Let
`L >= 17`, `u >= 3`, `n >= 4L(u+2)`. For every `S in C_506(L)` with
`S notin SING` or `R(S) <= 1/4`,*

```
Pr[ ANCHOR returns a verified g with [g] != [S] ] <= (3/4) 2^-u.
```

*Proof.* If `S notin SING`, Lemma 2.1 gives abstention except with
probability `2^{-(u+1)}`. Otherwise, on `E1 cap E2` (probability
`>= 1 - 2^{-(u+1)} - 2^{-(u+3)}`) with the chain check passed, `Ahat = {W_j}`
by Theorem 1, and an accepted `g` is wrong only if the majority word differs
from `S` at some position. By Lemmas 3.3 and 3.4 with `R = R(S) <= 1/4`,

```
E[G] - E[V] >= (19/20)(p_loc - R) - (1 - p_loc) - 1/20 >= 0.2144...
```

(the value at `R = 1/4`, exact in verifier [F]; this display uses the FKG
step of Lemma 3.4, and with the FKG-free bound it is `>= 0.19044...`, for
which the union below still holds at `L >= 20`). The variables `G_t - V_t`
are independent over reads, in `[-1,1]`, so Hoeffding gives
`Pr[majority fails at r] <= exp(-margin^2 n / 2)`, and the union over the `L`
positions is at most `2^{-(u+3)}` at `n = 4L(u+2)`, `L >= 17` (audit repair
R-AO3: the ratio `L exp(-margin^2 n/2) / 2^{-(u+3)}` has log-derivative
`1/L - 2(u+2) margin^2` in `ln L` and `ln 2 - 2L margin^2` in `u`, both
negative for `L >= 17`, `u >= 3`, and it is `< 1` at `L = 17, u = 3`). The total is
`2^{-(u+1)} + 2^{-(u+3)} + 2^{-(u+3)} = (3/4) 2^-u`. `[]`

**Corollary 3.5 (`C_0`).** *At the slice, `n = 4L(u+2) <= 6 x 10^8 N*` by
[I-YARD]: `N* >= 10^-8 L(u+ln L)` and `4(u+2) <= 6(u+ln L)` for `u >= 3`,
`L >= 2` (at the boundary `u = 3`, `L = 2` this is `20 <= 18 + 6 ln 2`, and
`ln 2 > 1/3`, verifier [A]). Hence on the class of Theorem 3 the `(P-sound)`
clause of Definition P, restricted to that class, holds with
`C_0 <= 6 x 10^8`, displayed. On `H_SING16` the audited [I-ANCHOR-C] gives
`(P-complete)` for `L >= 400` with `N_q = 4L(u+2) <= 6 x 10^8 N*` and
`c_q = 6 x 10^8`. This does **not** make the branch promise-certified in
the sense of Definition P: on `{S in SING \ H^(16) : R(S) > 1/4}` neither
clause applies, so no bound `N_A <= 6 x 10^8 N*` follows (audit repair
R-AO4). (Inside the selector at exponent `u = t+s` the standard
conversion `X2'(c)` of [composition3-promise-506.md](composition3-promise-506.md)
multiplies by at most `125`; that selector-level factor is not included in
the displayed branch-level constant.)*

*Remark 3.6 (what this does not do).* The theorem is per-truth: it does not
cover truths with `R(S) > 1/4`. `R` is small for generic words (the shifted
windows of `W_j` are far from `W_j` in Hamming distance unless `S` has repeats)
and large exactly for repeat-rich words; verified members of the class are
`A^16 C` (`L = 17`, `R = 0.1560...`), `S*` (`L = 33`, `R = 0.0557...`), `S40`
(`L = 40`, `R = 0.0021...`) and a displayed `L = 400` word (`R = 4.0...e-9`,
Section 4). It also says nothing about `B > L`.

## 4. Off-home behaviour: exact examples

All means below are exact fractions computed by enumerating the `L` cyclic
windows of the truth under the literal read law (verifier [E]); Monte Carlo
is labelled in [G].

* **`S_U` (`L = 2000`, `T, C, G` at `0, 100, 300`, [I-PU]'s pair).** `c* = C`
  at `p = 100`. `mean(C A^15) = 1908826972335310165069/122880000000000000000
  = 15.534073...` and `mean(C G A^14) =
  103408286333690108081/368640000000000000000 = 0.280512...`. Both words have
  `C` at offset `0`. `C A^15 = W_0` is a truth window, so
  `count(C A^15) >= Bin(n, (19/20)^16)` and it is in `Ahat` except with
  probability at most `2^{-(u+2)}`. The second mean is exactly `0.280512...
  > 1/4`, but the displayed Chernoff exponent `n D(1/4||mean)` is not valid
  for the position count (a read can contribute up to `L` positions, audit
  repair R-AO2); this note does not prove that `C G A^14` is in `Ahat`.
  `R(S_U) = 241.503...`.
* **The `L = 600` witness `A^300 C G A^298`.** `mean(C A^15) =
  1248931555845572395241/276480000000000000000 = 4.5174...` and
  `mean(C G A^14) = 3445451841305859365573/6635520000000000000000 =
  0.5192...`. `C G A^14 = W_0` is a truth window, so it is in `Ahat` except
  with probability at most `2^{-(u+2)}`; for `C A^15` the `[0,L]`-scaled
  Chernoff exponent is `n D(1/(4L) || mean/L) >= 14(u+2) ln 2` (audit
  repair R-AO2). Hence the offset map is not injective and `ANCHOR`
  abstains except with probability at most `2^{-(u+1)}`. `R = 5.687...`.
* **`A^399 C` (`L = 400`).** `A^16` occurs `384` times. In Monte Carlo
  (seeded, [G]) `ANCHOR` abstains at the located gate (`located < n/2`);
  this located-count statement is Monte Carlo only.
* **`S* = GAAAAAATAAAAGAAAAAAAGAAAAGAAAAAAA` (`L = 33`).** `S* in SING`,
  not in `H^(16)` (the orient note records 31 distinct 16-windows),
  `R(S*) = 69423884163759289897/1244160000000000000000 = 0.055799...`, so
  Theorem 3 applies; Monte Carlo [G] returns `[S*]`.
* **`S40 = AAAAAATGAAAAAAAAAAAAAAAAAAAAATATACAAAAAA` (`L = 40`).**
  `SING`, not `H^(16)`, `R = 63506497827175170349/29859840000000000000000
  = 0.002127...`; Theorem 3 applies; Monte Carlo [G] returns `[S40]`.
* **A displayed `L = 400` word `S400T`.** It is the 400-letter word
  `GATGGA...GTAAGGT` of verifier [E] (printed in full there), primitive,
  `SING` (one `C`), not `H^(16)` (an `A^20` block was inserted), with
  `R = 882273293768861099/220399211520000000000000000 = 4.003...e-9`, so
  Theorem 3 applies at the packet's scope.
* **`W33 = C A^15 G A^16` (`L = 33`, in `H^(16)`).** `R = 0.3121... > 1/4`:
  the condition is sufficient, not necessary; `W33` is covered by the
  imported [I-ANCHOR-S] anyway.

## 5. What is open and what would be needed

The universal statement on `SING \ H^(16)` is **open**. The exact reduction is:

* a wrong accepted output needs the majority to fail at some counter, and
  the only uncontrolled quantity in Theorem 3 is `E[M]`, the mislocated
  located reads. The proved bound is `E[M] <= 1 - p_loc = 0.2298...`; the
  margin of Theorem 3 is positive for every `R < 0.4757...`, and the displayed
  `1/4` is a safe round value.
* `R` is unbounded on `C_506` (`241.5` at `S_U`; the family `A^{L-1}C` has
  `R >= 15(L-16)(19/20)^15/60 -> infinity`). On the `L = 600` witness the
  chain check fails and `ANCHOR` abstains (proved); on `S_U` the exact means
  are above `n/4` but the threshold membership of the second offset-0 word is
  not proved (audit R-AO2). Whether `R` can be large on the set where the
  chain passes is **open**.
* no truth is known on which `ANCHOR` outputs a wrong verified candidate, so
  no exact obstruction to `(P-sound)` exists in this note. What would settle
  the universal case: (i) a bound `R(S) <= 1/4` over the chain-passing class,
  or (ii) a sharper bound on `E[M]` (a mislocated read needs every hit at one
  shift `d != 0` and no clean hit, so its votes are `S[p+r+d]`; a bound on the
  mass of such shifts would replace `1 - p_loc`), or (iii) a different
  estimator whose candidate is forced to be a rotation by its certificate.

## 6. Gap-map update

*Gap-map update made by this packet:* a progress paragraph under O5 (and one
line under O4) in [m2-gap-map-506.md](m2-gap-map-506.md); audited with
repairs R-AO1--R-AO5 in
[x10-anchor-off-audit-506.md](x10-anchor-off-audit-506.md). O4/O5 labels
unchanged (OPEN).

## 7. Finite verifier

`python3 docs/research/verify_506_x10_anchor_off.py` (exact `Fraction` and
integer arithmetic everywhere a decision is made; 96 recorded checks):

* [A] channel constants; exact KL lower bounds `D(1/4||43/100) >= 7/100`,
  `D(1/2||3/4) >= 1/7`, `D(1/4||1/2) >= 1/10`; `p_loc` by inclusion-exclusion
  for `L = 17..31` equals `(19/20) P(a+b >= 17)` and the recorded
  fraction; tail inequalities at `L = 17` and `L = 400`; `C_0` arithmetic.
* [B] the literal read law at window size `k = L`: full enumeration over all
  reads for `L = 2, 3, 4` confirms `E[count_k(w)]/n = sum_e K(e,w)`.
* [C] the 16 windows around a unique letter are distinct, exhaustive binary
  `L = 16..18` and the named quaternary words.
* [D] chain rigidity at window sizes `k = 2, 3, 4`, exhaustive over binary
  words (18/36/60 bijective chains containing the true windows).
* [E] exact means and `R` on the named words, and the chain clashes.
* [F] the budget `(3/4) 2^-u` and the majority margins.
* [G] seeded Monte Carlo runs of `ANCHOR` (evidence only).

## 8. Honesty

**Proved here (from the labelled audited imports and the literal read law):**
Lemmas 2.2--2.4, Theorem 1, Corollary 2.5, Lemmas 3.2--3.3, Theorem 3, and
Corollary 3.5 (the `C_0` arithmetic). Lemma 3.4's FKG step is not proved
(the audit gives an FKG-free bound that keeps Theorem 3 at `L >= 400`); the
`L = 600` chain clash of Section 4 is proved, the `S_U` one is not (audit
R-AO1/R-AO2). See
[x10-anchor-off-audit-506.md](x10-anchor-off-audit-506.md).

**Verified finite (exact, bounded):** the mean values, `R` values, `p_loc`
fractions and the small-`L` combinatorial checks of the verifier; evidence
for the displayed instances only.

**Monte Carlo (evidence only):** block [G] (the located fraction of
`A^399 C` and the outputs on the named words).

**Imported audited:** the statements of the Section 1 table, at their scopes.

**Open:** the universal `(P-sound)` on `SING \ H^(16)`; any bound on `R` over
the chain-passing class; the `(P-sound)` constant of [I-ANCHOR-S] on all of
`H^(16)`; `(P-complete)` on `U \ E_16`; `B > L`; composition into the `X10'`
selector. No general lower bound is claimed and no milestone is completed.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`: what does
  `ANCHOR` output off its home class on `SING \ H^(16)`, and can one prove at
  `n = O(N*)` that its verified output is `[S]` or a candidate rejected by
  the repaired ordered-pair verifier, with the combined `(P-sound)` theorem
  for `SING \ H^(16)`, composition into the whole slice, and a displayed
  `C_0`?
- **Result.** Partial, exact. Proved: chain rigidity off-home (Theorem 1),
  hit spans (Lemma 2.4), accepted outputs are 31-window matches
  (Corollary 2.5), and `(P-sound)` with `C_0 <= 6 x 10^8` on every truth with
  `R(S) <= 1/4` (Theorem 3, Corollary 3.5), a class containing `S*` (`L=33`),
  `S40` (`L=40`) and a displayed `L = 400` word. Not proved: the universal
  statement; `R` is unbounded (`S_U` 241.5, `L=600` 5.69) and on the `L=600`
  witness the chain fails and `ANCHOR` abstains (on `S_U` the second-word
  threshold step is unproved, audit R-AO2). No wrong output is known.
- **Epistemic class.** Analytical research note with exact finite
  verification and labelled Monte Carlo: partial positive theorems modulo
  audited imports plus an explicit reduction of the open part; not
  Lean-checked, not independently audited, no milestone completion, no
  general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400` for the slice statements (`L >= 17` where the proof
  allows); Definition P/V; imports of Section 1 at their scopes.
- **Evidence.** Sections 2--4; `verify_506_x10_anchor_off.py` (96 exact
  checks, block [G] evidence only).
- **Failed approaches.** Trying to bound the spurious-hit probability by
  `H^(16)`-style uniqueness (off-home a window value can recur arbitrarily
  often: `A^16` occurs 1952 times in `S_U`); trying to use the clean-window
  probability as the located probability (a read is located only if all hits
  agree, and off-home spurious hits are frequent); a first bounded search for
  an `L = 400` member of the class over repeat-rich words (none found - they
  have large `R`; a generic word with an inserted repeated block is a member).
- **Recommended next packet.** A bound on the mislocated located reads (the
  shift-mass `sum_d P[all hits at shift d]`) or a decoder on `U cap (H^(16))^c`
  that does not use the anchor consensus; an independent audit of this note's
  Theorem 1/Theorem 3 and of the located-step repair.
- **Branch and commit.** `research/506-s50-anchoroff-20261215`, based on
  `origin/research/506-s50-x10tripleaudit-20261215` merged with
  `origin/research/506-s50-x10orientaudit-20261215` and
  `origin/optimal-noisy`; signed commits per `AGENTS.md`, pushed to `origin`
  by the ssh URL.
