# The exact shift mass `R` and a located `ANCHOR` decoder on a shift-mass-small subclass of `U \ E_16` at `B = L` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **research note; partial. It proves the exact shift-mass reduction, a
located `ANCHOR` decoder that is `(P-complete)` on an explicitly defined
subclass `H_SM` of `U cap SING cap E_16^c` with `R(S) <= 1/4`, and an explicit
`L = 451` member of `H_SM` outside `H^(16)`. It does not close O4: the
`R > 1/4` part of `U \ E_16`, the non-`SING` parts and `B > L` stay open. No
general lower bound is claimed, no milestone completion is claimed, and it is
not Lean-checked.** Session 50, 2026-12-15, branch
`research/506-s50-shiftmassfix-20261215`, based on
`origin/research/506-s50-shiftmassaudit-20261215` (tip `38c5b932`) with
`origin/optimal-noisy` merged in. This is the repaired version: the
definition of `H_SM`, the value `N_q = 32L(u+2)`, the constant
`C_0 = 4.4 x 10^9` and the failure bound `2^-u` of Theorem S are unchanged;
what changed is the proof of the `E3` concentration step (sharper second
moment, Section 4.2) and the unconditional form of the margin step
(Section 4.4), answering the FAIL verdict of
[x10-shiftmass-audit-506.md](x10-shiftmass-audit-506.md) Section 4.3.
See [x10-shiftmass-repair-506.md](x10-shiftmass-repair-506.md) for the
item-by-item repair record.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output). This packet works in the `X10'` slice `B = L` (`h = L`), `L >= 400`,
exactly `eps = 1/20`. No other noise rate is considered. No merged note is
edited except the gap-map progress entry of Section 9.

Companion exact verifier (repair):
[verify_506_x10_shiftmass_repair.py](verify_506_x10_shiftmass_repair.py)
(standard library and `fractions.Fraction` only; exact integer/`Fraction`
arithmetic; rational series bounds with explicit remainders for every log
comparison; no randomness; no floating point in any decision). It supersedes
[verify_506_x10_shiftmass.py](verify_506_x10_shiftmass.py) for the
concentration claims of Theorem S (whose three defects are recorded in
[x10-shiftmass-audit-506.md](x10-shiftmass-audit-506.md) Section 7); the
witness checks of Section 5 are redone by the repair verifier from the
literal word.

Labels: **proved here** (argument from the literal read law and the labelled
audited imports), **imported audited** (proved in a named merged note with an
independent audit PASS at that scope), **verified finite** (exact bounded
computation; evidence only for the displayed instances), **open**,
**conjecture** (labelled; none is used).

## 0. Result

The packet asks for either (a) an upper bound on the bad-vote shift mass `R`
on an `O(nL)`-testable subclass of `U \ E_16` strong enough for a located
`ANCHOR`-type decoder, or (b) explicit truths with `R` above the threshold and
a failure proof for every vote-based located decoder. This note proves (a) on
an explicitly defined subclass; it does **not** prove (b) and does not close
O4.

* **The shift mass is exact (Section 2).** With
  `r_d = sum_j K(W_j^(d), W_j)` and `R(S) = sum_j (mean_S(W_j) - q16)`,
  `R(S) = sum_{d != 0} r_d` and `P[located at shift d] <= r_d`; hence the
  bad-vote mass of a located read is at most `R(S)`. This re-proves (and
  re-uses) the reduction of [x10-anchor-su-506.md](x10-anchor-su-506.md)
  Section 3.
* **Theorem S (Section 4): a located `ANCHOR` that is `(P-complete)` on `H_SM`.**
  It is not a promise-certified branch of Definition P: `(P-sound)` for every
  truth is not proved (Section 6).
  Let `H_SM` be the set of primitive length-`L` words `S` with
  `S in U cap SING cap E_16^c`, `R(S) <= 1/4`, and
  `mean_S(w) <= 3/16` for every 16-mer `w` containing the least singleton
  letter `c*` with `w not in {W_0,...,W_15}`. Then for `L >= 400`, `u >= 3`
  and `n >= N_q = 32 L (u+2)`, the decoder `ANCHOR-SM` (the `ANCHOR` of
  [x10-anchor-506.md](x10-anchor-506.md) Definition 2.1 with an explicit
  per-counter margin test) returns a verified rotation of `S` with
  probability at least `1 - 2^-u`, in worst-case `O(nL)` word-RAM work, with
  `N_q <= C_0 N*(L,L,2^-u)` and `C_0 = 4.4 x 10^9`. The certificate is the
  majority word `g` (Section 3.2). The estimator is blind to `h` and `B`.
* **Nonempty outside `H^(16)` (Section 5).** The literal DNA word `S451`
  (`L = 451`) is checked exactly to lie in
  `U cap SING cap E_16^c` with `k* = 19`, `Phi_16 = 2`,
  `R(S451) = 0.026337... <= 1/4` and `sup over competing c-words of mean <=
  0.076537... <= 3/16`. Hence `H_SM` is nonempty and meets `U \ E_16` outside
  `H_SING16 = SING cap H^(16)`.
* **What is covered (Section 6).** `H_SM` is a proper subclass of
  `U cap SING cap E_16^c`: it contains no truth with `R > 1/4` (`S_U` has
  `R = 241.503...`), and it says nothing about `U` outside `SING` or about
  `B > L`. O4 stays **OPEN** as a leaf.
* **Not claimed.** No bound below `1/4` on all of `U \ E_16`, no impossibility
  for vote-based decoders, no full `(P-sound)` at the slice and no closure of
  O4.

## 1. Setting and imports

Throughout `eps = 1/20`, `K(a,a) = 19/20` and `K(a,b) = 1/60` for `a != b`,
`L >= 2`, `u >= 3` an integer, and `C_506`, `H_10`, `N*`, Definition P and
Definition V are as in [composition3-promise-506.md](composition3-promise-506.md)
Sections 1, 1.2, 3.2 (imported audited). At `B = L` every truth has `h = L`,
so `C_506(L) = H_10(L)` is the set of primitive length-`L` words [I-SPEC],
and a read has law
`q_S(y) = (1/L) sum_{x in Z_L} prod_i K(S_{x+i}, y_i)` (uniform start `x`,
independent substitutions given `x`).

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P, Definition V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + audit | imported audited |
| (I-SPEC) | at `h = L`, `C_506(L) = H_10(L)` = primitive words | composition3 Section 1.1 | imported audited |
| (I-YARD) | `10^-8 L(t+ln L) <= N*(L,L,delta)`, `t = log2(1/delta)` | composition3 `X5(3)` | imported audited |
| (I-DEF) | `SING`, `SUPERLIN`, `U`, `E_k`, `H^(k)`, `k*`, `A_dag`, `H_R1`, `H_V`, `NP1-home` | [x10-decoder-half-506.md](x10-decoder-half-506.md) Section 2; [x10-t16-506.md](x10-t16-506.md) Section 2 | imported audited definitions |
| (I-ANCHOR-DEF) | `ANCHOR`, Definition 2.1 (steps 1--5) | [x10-anchor-506.md](x10-anchor-506.md) Section 2 | imported audited (definition) |
| (I-ANCHOR-M) | `|mhat_a - m_a| < 1/2` for all `a` w.p. `>= 1 - 2^{-(u+1)}`, `n >= 4L(u+2)` | [x10-anchor-506.md](x10-anchor-506.md) Lemma 3.4 | imported audited |
| (I-PLOC) | `p_loc = 2019089894973348173767/2621440000000000000000 = 0.770221...`, `P(some W_j clean) = p_loc` for `L >= 17` | [x10-anchor-506.md](x10-anchor-506.md) Lemma 3.5 + audit R-A11 | imported audited |
| (I-AO-SPAN) | hit spans: a located read agrees with `S` on `[-max J, 15-min J]` | [x10-anchor-off-506.md](x10-anchor-off-506.md) Lemma 2.4 + audit | imported audited |
| (I-AO-SPUR) | expected number of spurious hits of one read is exactly `R(S)`; a hit with underlying window `!= W_j` is misaligned | [x10-anchor-off-506.md](x10-anchor-off-506.md) Lemma 3.2 + audit | imported audited |
| (I-AO-LOC) | `E[M] <= n(1-p_loc)` for the mislocated (“oracle-located”, Lemma 2.4) reads | [x10-anchor-off-506.md](x10-anchor-off-506.md) Lemma 3.3 + audit; the oracle form is re-proved in Lemma 2.4 below | imported audited |
| (I-BERN) | one-sided Bernstein: for iid `X_t` with mean `mu`, variance `sigma^2` and `X_t - mu <= b`, `P[sum (X_t-mu) >= n delta] <= exp(-n delta^2 / (2(sigma^2 + b delta/3)))` for `delta > 0` | standard Bernstein inequality, in the form used in [x10-anchor-su-506.md](x10-anchor-su-506.md) Theorem 2.1 + audit | imported audited (form) |
| (I-CHAIN) | chain rigidity: on `E1 cap E2`, chain pass forces `Ahat = {W_j}` | [x10-anchor-off-506.md](x10-anchor-off-506.md) Theorem 1 + audit | imported audited |

No unaudited statement is used as a premise. The evidence of the `R > 1/4`
witnesses (`S_U`, `R = 241.503...`) is imported from
[x10-anchor-off-506.md](x10-anchor-off-506.md) Section 4, where the exact value
is computed (verifier [E]); this note does not re-derive it.

**Notation.** For `S in SING`, `c*` is the least letter of multiplicity `1`,
at position `p`; `W_j = S[p-j .. p-j+15]` (`j = 0..15`, cyclic); for a shift
`d in Z_L`, `W_j^(d) = S[p-j-d .. p-j-d+15]`; `q16 = (19/20)^16 =
288441413567621167681/655360000000000000000 = 0.440126...`. A read `Y` starts
at `x` and `i0 = p - x` is its true alignment. A hit of `Y` is a pair `(j,t)`
with `Y[t..t+15] = W_j`; it is at shift `d = i0 - (t+j)`, and `Y` is *located
at `d`* if it has a hit and every hit has the same `t+j`, equal to `i0 - d`.
For a 16-mer `w`, `mean_S(w) = sum_{e in windows(S)} K(e,w)` is the expected
read count of `w` divided by `n`, where `windows(S)` is the multiset of the
`L` cyclic 16-windows of `S`.

## 2. The shift mass and the vote

**Lemma 2.1 (shift profile sums to `R`; proved here).** *With
`r_d = sum_{j=0}^{15} K(W_j^(d), W_j)` (so `r_0 = 16 q16`) and
`R(S) = sum_{j=0}^{15} (mean_S(W_j) - q16)`, one has `R(S) = sum_{d != 0} r_d`.*

*Proof.* For fixed `j`, `d -> p-j-d` is a bijection of `Z_L`, so `W_j^(d)` runs
over all `L` cyclic windows of `S` exactly once and
`sum_d K(W_j^(d), W_j) = mean_S(W_j)`. Subtract the `d = 0` term
`K(W_j,W_j) = q16` and sum over `j`. `[]`

**Lemma 2.2 (located shift mass; proved here).** *For `d != 0`,
`P[read located at shift d] <= r_d`. Hence `E[M] <= n R(S)`, where `M` is the
number of located reads at nonzero shift.*

*Proof.* A read located at `d` has at least one hit at some offset `j`, and
the read window there equals `W_j` while the truth window is `W_j^(d)`, which
has probability `K(W_j^(d), W_j)`; union over `j`, sum over `d != 0`, use
Lemma 2.1. `[]`

**Lemma 2.3 (votes inside a hit span; imported audited (I-AO-SPAN)).** *Assume
the chain check passed, so `Ahat = {W_j}`. Let `Y` be located at shift `d` with
hit offsets `J`, an interval `[a,b]`, and origin `i = t+j = i0 - d`. Then
`Y[i+r] = S[p+r]` for every `r in [-b, 15-a]`. In particular, at counter `r`
inside the span the vote is correct, and outside the span the vote is the
(corrupted) copy of `S[p-d+r]`.*

The first sentence is Lemma 2.4 of [x10-anchor-off-506.md](x10-anchor-off-506.md)
(audited); the vote reading is the convention of its Section 3.

**Lemma 2.4 (unconditional oracle vote margin with `R`; proved here).**
*Localise reads with the true anchor set `{W_j}` (the oracle localisation,
independent of the reads): a read is oracle-located if it has a hit and
every hit has the same origin `t+j`. Fix a counter `r`, let `G°` (resp.
`V°`) be the number of oracle-located reads voting `S[p+r]` (resp.
something else), let `C°` be the number oracle-located at shift `0` and
`M°_d` the number oracle-located at shift `d != 0`. Then, unconditionally
(no assumption on `Ahat`)*

```
E[V°]      <= E[M°] + n/20,
E[G°]      >= E[C°] - n/20,
E[C°]      >= n(p_loc - R),
E[M°]      <= n(1 - p_loc),
E[G°]-E[V°] >= n(2 p_loc - 1 - R - 1/10) = n(R_0 - R),
R_0        = 2 p_loc - 11/10 = 577297894973348173767/1310720000000000000000
           = 0.440443...
```

*where `M° = sum_{d != 0} M°_d`. On the event `Ahat = {W_j}` the decoder's
located reads and votes coincide with the oracle ones, so the same
displays hold for them there; the unconditional form is what Section 4.4
uses.*

*Proof.* Each read is handled with the true hits `W_j`, so no property of
`Ahat` is used. For a read with start `x`, call its read position
`(p+r-x) mod L` the `p+r`-position (it carries truth position `p+r`);
it is corrupted with probability `1/20` for every `x`, so the expected
number of reads corrupted at their `p+r`-position is exactly `n/20`.
An oracle-located read at `d = 0` votes `Y[i+r]` at that position, so it
votes wrongly only if that position is corrupted; every other wrong
vote comes from a mislocated read (`d != 0`), at most `M°` of them.
Hence `V° <= M° + #{corrupted at the p+r-position}` pointwise, and
`E[V°] <= E[M°] + n/20`; likewise `E[G°] >= E[C°] - n/20`, since a `C°`
read votes correctly unless its `p+r`-position is corrupted (the
FKG-free bound; no conditioning on the located set). A read with a
clean hit and no spurious hit is oracle-located at `0`;
`P(clean hit) = p_loc` (I-PLOC) and `P(spurious hit) <= R` (I-AO-SPUR,
Markov), so `E[C°] >= n(p_loc - R)`. An oracle-located read at
`d != 0` has no clean hit: a clean hit would be a hit at origin
`i0 = p-x`, while location at `d != 0` puts every hit at origin
`i0-d != i0` (Lemma 2.3). Hence `E[M°] <= n(1-p_loc)` (the content of
I-AO-LOC, for oracle localisation). The three displays give
`E[G°]-E[V°] >= n[(p_loc - R) - (1 - p_loc) - 1/10] = n(2 p_loc - 1 - R - 1/10)`.
`[]`

Using `E[M°] <= nR` (Lemma 2.2) instead of `E[M°] <= n(1-p_loc)` would
give the weaker `n(p_loc - 1/10 - 2R)`; at `R = 1/4` the displayed bound
`R_0 - 1/4 = 0.190443...` is the better of the two and the one used.

## 3. The subclass `H_SM` and the decoder `ANCHOR-SM`

**Definition 3.1 (`H_SM`).** For `L >= 400` let `H_SM` be the set of
`S in C_506(L)` such that

```
(S1)  S in U cap SING cap E_16^c,
(S2)  R(S) <= 1/4,
(S3)  mean_S(w) <= 3/16 for every 16-mer w with c* in w and w not in {W_0..W_15}.
```

Here `U`, `SING`, `E_16` are the imported classes of Section 1 (`U` requires
`k* >= 16` and `SUPERLIN \ [NP1-home u A]`; `E_16` is `Phi_16 = 1`). `(S2)` is
the bound on the bad-vote shift mass of the title; `(S3)` is the condition
that no competing `c*`-word reaches the `n/4` anchor threshold.

**Every condition of Definition 3.1 is a function of the order-16 spectrum
and of the anchor profile.** `R(S)`, `mean_S(w)` and `Phi_16` depend only on
the multiset `D_16(S)` of 16-windows (and `c*`, `p` on `S`); the branch computes
`D_16` from the reads by radix counting in `O(nL)`. `H_SM` is therefore
`O(nL)`-testable in the following honest sense: `ANCHOR-SM` decides, in
`O(nL)`, every read-side condition it uses -- the anchor set and chain check,
the located count and the per-counter margin -- and Theorem S proves that
every member of `H_SM` passes those tests with probability at least
`1 - 2^-u`. The two spectrum-side inequalities `(S2)` and `(S3)` are promises
which the tests do not decide exactly; `(S3)` is tested by the chain check at
the threshold `n/4` (Section 4.2) and `(S2)` enters only through the margin,
which is tested directly (step 3 of Definition 3.2).

**Definition 3.2 (`ANCHOR-SM`, a branch at exponent `u`).** On input
`(n, L, Y_1..Y_n)`:

1. Run steps 1--3 of `ANCHOR` ([x10-anchor-506.md](x10-anchor-506.md)
   Definition 2.1): letter counts, anchor set `Ahat`, chain check. If any step
   abstains, abstain.
2. Localisation and consensus: as `ANCHOR` step 4, but abstain if fewer than
   `n/2` reads are located.
3. Margin test: with `G_r`, `V_r` the correct / wrong votes at counter `r`,
   abstain unless `G_r - V_r >= n/100` for every `r in Z_L`.
4. Output `g`, the per-position majority word, with the certificate
   conditions of `ANCHOR` step 5.

Every step is `O(nL)` worst-case word-RAM (the counts and the radix sort of
`nL` 16-mers, the localisation with binary search in the 16 anchor values,
the consensus and the margin test); the decoder uses only `n`, `L` and the
reads, so it is blind to `h` and `B`. The certificate is `g` itself: `VERIFY_u`
checks the chain check and the three conditions of step 5 (unique letter at
position `0`, `g`'s 16 anchor windows equal `Ahat`, the majority recomputed
from `g`'s anchor set equals `g`), all in `O(nL)`.

## 4. Theorem S

**Theorem S.** *At the slice `B = L`, let `L >= 400`, `u >= 3`,
`N_q = 32 L (u+2)` and `S in H_SM`. Then at every `n >= N_q` the decoder
`ANCHOR-SM` at exponent `u` returns a verified rotation of `S` with
probability at least `1 - 2^-u`, in worst-case `O(nL)` word-RAM work.
Moreover `N_q <= C_0 N*(L,L,2^-u)` with `C_0 = 4.4 x 10^9`.*

*Proof (repaired 2026-12-15; see the repair record
[x10-shiftmass-repair-506.md](x10-shiftmass-repair-506.md)).* Fix
`S in H_SM`, `n >= N_q`, `u >= 3`, and write `nu = n/(32L) >= u+2` for the
estimates (every exponent below is proportional to `n` with the stated
`nu`, and the `E1` import applies at every `n >= 4L(u+2)`, so larger `n`
only improves each term). Let `c = c*`. Define the unconditional events
`E1`, `E2`, `E3` below and the oracle events `E4°`, `E5°` of (4.3)-(4.4)
(oracle localisation with the true `{W_j}`). On `E1 cap E2 cap E3` the
decoder's anchor set is `{W_j}`, so its located reads, located count and
votes coincide with the oracle ones. The failure probability is at most
the sum of the five complementary probabilities below.

**(4.1) Multiplicity event `E1`.** By (I-ANCHOR-M), with probability at least
`1 - 2^{-(u+1)}`, `|mhat_a - m_a| < 1/2` for all letters; then step 1 selects
`c = c*` (`S in SING`).

**(4.2) Anchor set `E2 cap E3`.** For `w = W_j`: `mean_S(W_j) >= q16 >
43/100`. `count(W_j)` is at least the number of reads containing `W_j`, a
`Bin(n, q16)` variable, so the Bernoulli Chernoff applies (the reduction of
[x10-anchor-off-506.md](x10-anchor-off-506.md) audit R-AO5):
`P[count(W_j) < n/4] <= exp(-n D(1/4||43/100))` and
`D(1/4||43/100) >= 7/100` (exact rational bound, verifier [C]). Since
`n >= 32L(u+2) >= 12800(u+2)`, `7n/100 >= 896(u+2) >= (7/10)(u+7) >=
(u+7) ln 2` (value at `u = 3` and slope, both exact; verifier [C]), so the
union over the 16 windows is at most `2^{-(u+3)}`.

For a competing word `w` (containing `c`, `w not in {W_j}`) let `m` be the
number of occurrences of `c` in `w` and `Q` their positions. Write
`q = 19/20`, `p = 1/60`. Split the windows `e` of `S` (each start once):

* the 16 windows containing `c` are exactly the `W_j`, once each (unique
  `c*`); `d(W_j,w) >= m - [j in Q]` (differ at every offset of `Q` except
  possibly `j`), and `d(W_j,w) >= 1`;
* a window `e` not containing `c` has `d(e,w) >= m` (at the `m` positions
  of `c` in `w` the letter of `e` is not `c`), so
  `K(e,w) <= q^{16-m} p^m`.

Hence for `m >= 2` (where `m-1 >= 1`),

```
mean_S(w) <= m q^{17-m} p^{m-1} + (L-16) q^{16-m} p^m
           <= B_m(L) := (m+1) q^{17-m} p^{m-1} + (L-m) q^{16-m} p^m,
```

the displayed sum in the pre-repair note (the second inequality is
`q >= (16-m) p`; the sharper first bound would only improve the exponents
below, and the table is kept as displayed). `B_m(L)` grows linearly in `L`
(e.g. `B_2(L) > 1/4` for `L >= 1677`), so it is **not** used beyond
`3/16`: condition `(S3)` gives `mean_S(w) <= 3/16` for every competing
`w`, hence with

```
B_eff(m,L) := 3/16                       (m = 1),
B_eff(m,L) := min(B_m(L), 3/16)          (m >= 2),
```

every competing word of class `m` has `mu := mean_S(w) <= B_eff(m,L)`.

**Lemma 4.2a (sharper second moment; proved here).** *Let `L >= 32` and
`w` a 16-mer, `h = h(w)` its least partial period: the least `h in [1,15]` with
`w[s] = w[s+h]` for all `s <= 15-h`, and `h = 16` if there is none. Let
`Y` be one read, `X = #{q in Z_L : Y[q..q+15] = w}` (cyclic positions in
the read), `mu = E X = mean_S(w)`. Then `X <= L/h` and*

```
E[X^2] <= (33 - 2h) mu + mu^2,   Var X <= (33 - 2h) mu.
```

*Here `h` is a property of `w` alone (not of `S` or `L`).*

*Proof.* Condition on the read start `x in Z_L`. Given `x`, the read
letters are independent; write `I_q = 1[Y[q..q+15]=w]` and
`f_x(q) = P[I_q | x] = prod_s K(S[x+q+s], w[s])`. As `q` runs over `Z_L`,
`x+q` runs over `Z_L`, so `E[X|x] = sum_q f_x(q) = mean_S(w) = mu`,
independent of `x`. Two occurrences at forward cyclic distance
`d in [1,15]` force the partial period `d`: at the overlapping read
positions `q+s` (`s = d..15`) the two windows read `w[s]` and `w[s-d]`,
so `w[s] = w[s-d]` for all `s >= d`. Hence, given any `x`, the joint
probability of two occurrences at forward distance `d < h` (or backward
distance `< h`, symmetrically) is `0`. Now

```
E[X^2|x] = sum_q f_x(q) + sum_{q != q'} P[I_q I_{q'} | x].
```

Split the ordered pairs `q != q'`: if the two length-16 arcs on `Z_L`
(read positions, modulo `L`) are disjoint (cyclic distance in
`[16, L-16]`), the events are independent given `x` and the term is
`f_x(q) f_x(q')`; their sum is at most `(sum_q f_x(q))^2 = mu^2`. If the
arcs intersect, the term is at most `f_x(q)`, and it is `0` unless the
forward distance lies in `[h,15]` or the backward distance in `[h,15]`
(at most `2(16-h)` partners per `q`, and `0` if `h = 16`). The
intersecting sum is therefore at most `2(16-h) mu`. With the diagonal
this gives `E[X^2|x] <= (33 - 2h) mu + mu^2`, and
`Var X = E[Var(X|x)] + Var(E[X|x]) <= (33 - 2h) mu` since `E[X|x] = mu`
is constant. Finally the occurrence starts in cyclic order have
consecutive gaps summing to `L`, each gap `>= h` (a gap `< h` is `<= 15`
and would force that partial period), so `Xh <= L`. `[]`

**Lemma 4.2b (least period per class; proved here, table exact).** *If
`w` has least partial period `h <= 15` and exactly `m` occurrences of a
letter `c`, then `m` is a sum of whole chain lengths
`ell_r(h) = #{s in [0,15] : s = r mod h}` (`r = 0..h-1`). Consequently
`h >= h_min(m)` with*

```
m:       1  2  3  4  5  6  7  8  9 10 11 12 13 14 15 16
h_min(m):9  6  5  4  3  3  5  2  5  3  3  4  5  6  9  1
```

*(and trivially if `h = 16`).*

*Proof.* Period `h` makes `w` constant on each class `r mod h`; a class
containing `c` is entirely `c`, so `m` is a subset sum of the chain
lengths. For every `m` and every `h < h_min(m)` in the table `m` is not
such a subset sum (finite exact check over the 15 chain-length lists;
verifier [B]). `[]`

Now apply (I-BERN) to `count(w) = sum_t X_t` (`n` iid copies). Put
`C_m = 33 - 2 h_min(m)`, `t_B = 1/4 - B_eff(m,L) >= 1/16`,
`delta = 1/4 - mu >= t_B`. By Lemma 4.2a and `h >= h_min(m)`,
`Var X <= C_m mu <= C_m B_eff`, and `X - mu <= L/h <= L/h_min(m)`. The
function `delta |-> delta^2/(sigma^2 + b delta/3)` is increasing in
`delta > 0` (derivative `delta(2 sigma^2 + b delta/3)/(sigma^2 + b
delta/3)^2 >= 0`) and decreasing in `sigma^2` and in `b`; replacing
`(delta, sigma^2, b)` by the larger/smaller bounds (`t_B`, `C_m B_eff`,
`L/h_min(m)`) therefore gives, with `nu = n/(32L)`,

```
P[count(w) >= n/4] <= exp(-nu K_{m,L}),
K_{m,L} := 32L t_B^2 / (2 (C_m B_eff + (L/h_min(m)) t_B/3))
        = 16L t_B^2 / (C_m B_eff + (L/h_min(m)) t_B/3).
```

(The case `mu = 0` is trivial: `X = 0` a.s.) This is the repaired
Bernstein step: the variance bound is Lemma 4.2a's `(33-2h) mu`, not
`(L/h) mu`, and the factor `M = L/h_min(m)` appears only on the
`t_B/3` term, as Bernstein requires.

**Uniform exponent (proved here modulo the finite table).** Let
`N_m = C(16,m) 3^{16-m}` (an upper bound on the number of competing
words of class `m`). We show

```
(u+2) K_{m,L} >= (u+7) ln 2 + ln N_m   for all L >= 400, u >= 3, m.
```

For fixed `m, L`, `K_{m,L}` as a function of `B = 1/4 - t` is increasing
in `t`: with `D(t) = C_m/4 + t(L/(3 h_min(m)) - C_m)`, the derivative of
`t^2/D(t)` is `t(C_m/2 + t(L/(3h_min(m)) - C_m))/D(t)^2 >=
t(C_m/4)/D(t)^2 > 0` for `t in (0,1/4]`. Since `B_eff <= 3/16`,
`K_{m,L} >= Kcap_m(L) := L/(3 C_m + L/(3 h_min(m)))`, the value at
`B = 3/16`; `1/Kcap_m(L) = 3C_m/L + 1/(3 h_min(m))` is decreasing in
`L`, so `Kcap_m` is increasing with limit `3 h_min(m)`. Let `L1(m)` be
given by the table

```
m:       1   2   3   4    5    6    7   8    9   10  11  12   13  14  15  16
L1(m): 400 489 601 768 1135 1085 555 2730 487 730 627 412 400 400 400 400
```

namely the least integer `>= 400` satisfying the two displayed
inequalities below with the verifier's rational upper bounds in place
of `ln 2` and `ln N_m`: `Kcap_m(L1(m)) >= ln 2` and
`5 Kcap_m(L1(m)) >= 10 ln 2 + ln N_m`. Existence (for the true logs) is
from `15 h_min(m) > 10 ln 2 + ln N_m` for every `m` (tightest at
`m = 8`: `30 > 25.18...`), and the verifier checks
`15 h_min(m) >= 10 ln2^+ + ln^+ N_m` with those upper bounds, hence
strictly above the true target; it also recomputes each `L1(m)` by
search with the upper bounds and confirms the table. The inequalities
at the table values therefore hold for the true logs a fortiori
(verifier [B]). For `L >= L1(m)`, `(u+2)K - (u+7) ln 2 - ln N_m`
is affine in `u` with slope `K - ln 2 >= 0` and nonnegative value at
`u = 3`, hence nonnegative for all `u >= 3`. For the remaining integers
`400 <= L < L1(m)` (only `m = 2..12`), the verifier evaluates
`K_{m,L}` exactly (with `B_eff(m,L)`) and confirms
`K_{m,L} >= ln 2` and `5 K_{m,L} >= 10 ln 2 + ln N_m` at every such
`L`, again with rational log upper bounds; the same affine argument
closes those `L`. Since `nu >= u+2`, `nu K_{m,L}` satisfies the same
bound. A union bound over the class gives
`P[count(w) >= n/4 for some competing w of class m] <= N_m
exp(-nu K_{m,L}) <= 2^{-(u+7)}`, and summing over `m = 1..16`,

```
P[E3^c] <= 16 * 2^{-(u+7)} = 2^{-(u+3)},
E3 = {count(w) < n/4 for every competing c-word w not in {W_j}}.
```

On `E1 cap E2 cap E3`: `E2` puts every `W_j` in `Ahat` (16 distinct
words, one per `c`-offset) and `E3` excludes every other `c`-word, so
`Ahat = {W_j}` (I-CHAIN) and the chain check passes.

**(4.3) Oracle located count `E4°`.** A read with a clean hit and no
spurious hit is oracle-located at `0`, so unconditionally
`P[oracle-located] >= p_loc - R >= 0.7702 - 0.25 > 1/2`; in fact
`P[oracle-located] >= p_loc - R >= 0.52` (Lemma 2.4's proof, per read).
The oracle-located count is `Bin(n, p°)` with `p° >= 0.52`; by the
binomial tail (`D(1/2||p)` is increasing in `p >= 1/2`, and Pinsker gives
`D(1/2||0.52) >= 2(0.02)^2 = 1/1250`),
`P[E4°^c] = P[fewer than n/2 oracle-located] <= exp(-n/1250)`. Since
`n >= 12800(u+2)`, `n/1250 >= (256/25)(u+2) >= (7/10)(u+3) >= (u+3) ln 2`
(value at `u = 3` and slope, verifier [C]), so `P[E4°^c] <= 2^{-(u+3)}`.

**(4.4) Oracle margin test `E5°` (unconditional).** Lemma 2.4 is proved
for the oracle localisation, unconditionally: for every counter `r`,
`E[G°_r - V°_r] >= n(R_0 - 1/4) > (19/100) n` on `H_SM`. Each
`G°_r - V°_r` is a sum over the `n` reads of independent per-read terms
in `[-1,1]` (`+1` correct oracle vote, `-1` wrong oracle vote, `0`
unlocated) — functions of the independent reads, so Hoeffding applies
unconditionally, with no conditioning on the located set and no
chain-passing assumption. Hoeffding at threshold `n/100` gives

```
P[G°_r - V°_r < n/100] <= exp(-n (19/100 - 1/100)^2 / 2)
                       = exp(-(324/625) L nu),   nu = n/(32L) >= u+2.
```

The exponent `(324/625)L(u+2)` exceeds `(u+4) ln 2 + ln L` for all
`L >= 400`, `u >= 3`: as a function of `L` its excess over
`(u+4) ln 2 + ln L` has derivative `(324/625)(u+2) - 1/L > 0`, and at
`L = 400` it is affine in `u` with slope `400*324/625 - ln 2 > 0`, so
the minimum is at `L = 400, u = 3`, where the inequality holds by a wide
exact margin (verifier [C], rational log upper bounds). Union over
`r in Z_L`: `P[E5°^c] <= 2^{-(u+4)}`, where
`E5° = {G°_r - V°_r >= n/100 for every r}`. On `E1 cap E2 cap E3` the
decoder's votes equal the oracle votes, so `E5°` is exactly the margin
condition the decoder tests there.

**(4.5) Output.** On `E1 cap E2 cap E3 cap E4° cap E5°`, `Ahat = {W_j}`,
the chain passed, at least `n/2` reads are (oracle-, hence
decoder-) located, and `G_r - V_r = G°_r - V°_r >= n/100 > 0` at every
counter, so the majority word is `g = S[p+.]` (the rotation of `S` with
`c` at position 0) and the certificate conditions of step 5 hold: `g`
has the unique letter `c` at `0`, its 16 anchor windows are
`W_j = Ahat`, and the majority recomputed from them is `g`. The failure
probability is at most the sum of the five complementary probabilities
(`E1` by (I-ANCHOR-M); `E2`, `E3`, `E4°`, `E5°` above):

```
2^{-(u+1)} + 3 * 2^{-(u+3)} + 2^{-(u+4)}
   = (1/2 + 3/8 + 1/16) 2^-u = (15/16) 2^-u <= 2^-u.
```

**(4.6) The `N*` comparison.** `N_q = 32L(u+2) <= 4.4 x 10^9 N*` because
`N* >= 10^-8 L(u+ln L)` (I-YARD) and `32(u+2) <= 44(u+ln L)`: `ln L >= ln 2 >
2/3` gives the boundary `32(u+2) <= 44(u+2/3)` at `u = 3`
(`160 <= 161.33 = 484/3`) and the inequality is monotone in `u` (the coefficient
`32` is below `44`) and in `L`. `[]`

**Remark 4.7 (what is exact and what is loose).** `R_0`, `p_loc`, `q16` and
`N_q` are exact; `C_0` is the rounded comparison constant of (4.6). The
`E3` exponent is proved uniformly in `L` by the cap/finite split of
Section 4.2 (analytic monotonicity plus exact evaluation on the bounded
ranges `400 <= L < L1(m) <= 2730`); the other exponents are reduced to
explicit boundary/slope checks. No step uses `E_16`; the class `H_SM` is
simply declared inside `E_16^c`. The repaired statement is neither weaker
nor stronger than the pre-repair statement: `H_SM`, `N_q`, `C_0` and the
failure bound are identical; only the proof changed.

## 5. An explicit witness outside `H^(16)` at `L = 451`

```
L = 451, counts A:334 C:33 G:83 T:1

AAAAAAACAAAAAAAACGAAAAAAACAAACAAGAAAGAGAAAAGAAGAGAAAAAAGGAAAGAAG
CAAAAAAGAAGCGAAAAAAACAAGAAGAAAGAGAAACAAAGAAGAAAGAGAAACAAGAAGAGAA
GAGAAAGAAGAAACAAGAAAAAACAAAAAAAGAACAAAAAAAGAGAAGACAAAAGAAAGAAAAA
GCAAGAAAACAAAGAGAAAAAACAAAAAAGCAAGAGAAGAAAAAAAGAAACAAAAAAAGAAGAG
ACAAAAAGAGAGAGAAAAAGAAAAACAAGAATAAAAAGAGCAAAAAAAAAAAACAAAGAAAAAG
AGCAAAAAAGAAGACAAAAGAAAAAAGCAACAAAAGAAGCAAAAGAGAAAACAACAAGAAAAAA
AGGAAACAAAAAGAGCAAGAAAGAAAACAAAGGAAAGAAAGAAGGAAAAAAGAAGAAAAAAAAG
CAA
```

**Theorem W (exact finite verification).** *The word `S451` above lies in
`H_SM` at `L = 451`, and `k* = 19`, so it lies in `U \ E_16` outside
`H_SING16 = SING cap H^(16)`. Its exact values are
`R(S451) = 191106613061356235145671/7255941120000000000000000 =
0.026337...`, `Phi_16(S451) = 2`, `k* = 19`, and
`sup_{c-words w not in W(S)} mean_S(w) <= 15181127029874798299/983040000000000000000
+ 451 (19/20)^14 (1/60)^2 = 0.015443... + 0.061094... = 0.076537... <= 3/16`.*

*Proof (each item an exact computation of the repair verifier, block
[E]; the definition of `H_SM` is unchanged by the repair, and `S451` is
rechecked under it).*

1. `L = 451`, DNA letters, counts as displayed, primitive (451 = 11 * 41;
   no period 1, 11, 41), `SING` with the unique singleton `T`, so
   `c* = T` at `p = 287`.
2. `k* = 19`: `H^(16)`, `H^(17)`, `H^(18)` fail (448, 449, 450 distinct
   windows of 451) and `H^(19)` holds (451 distinct). Hence `S451` is not in
   `H_SING16`.
3. `R1mult` fails (102 distinct 8-mer vertices with non-loop
   out-multiplicity above 1), so `S451 not in H_R1` and, since
   `H_V subset H_R1` under the audited reading, `not in H_V`.
4. `S451 not in A_dag`: 155 distinct 9-mers occur exactly once and every one
   of them has exact total false-match weight
   `W(a) > 1/20`; the minimum is `51023908327/933120000000 = 0.054680...`.
   `H_ACAG^bal` (`L >= 1600`) and `NP1-home` (`L >= 2000`) are vacuous at
   `L = 451`.
5. `Phi_16(S451) = 2`: the 451 16-windows have `prod_e mult(e)! = 8` and the
   graph has 7 branch vertices, each of indegree = outdegree = 2, with
   `prod_v (outdeg(v)-1)! = 1`; of the `2^7 = 128` transition systems exactly
   16 are single cycles, so the BEST count is 16 and `Phi_16 = 16/8 = 2`.
   Hence `S451 not in E_16`.
6. `R(S451)` is the displayed fraction `<= 1/4`; the identity
   `R = sum_{d != 0} r_d` is checked for it (block [E]).
7. `(S3)`: for any 16-mer `w` containing `c*`, `mean_S(w)` is at most the
   exact sum over windows at Hamming distance 0 or 1, plus the tail
   `451 (19/20)^14 (1/60)^2`; the maximum at distance `<= 1` over
   `w not in {W_j}` is `15181127029874798299/983040000000000000000 =
   0.015443...`, giving `0.076537... <= 3/16`.

Items 1--5 give `S451 in U cap SING cap E_16^c` (with `SUPERLIN` via `SING`
and `k* >= 16`), items 6--7 give `(S2)` and `(S3)`, and item 2 gives the
stated location. `[]`

The word was obtained by inserting the 16-mer `AAGAAGAAAGAGAAAC` into the
audited `L = 435` witness of
[x10-big-e16-506.md](x10-big-e16-506.md) at position 102 (so the insertion
duplicates an existing 16-window and `H^(16)` fails); the insertions that
keep `A_dag` exclusion and `R` small were selected by a finite search. This
provenance is evidence, not a proof method; the verifier re-checks every
property of the literal from scratch.

**Remark 5.1 (what the witness does and does not show).** It shows that the
`R <= 1/4` branch of `U \ E_16` is nonempty outside `H^(16)`, which the
`H_SING16` route cannot see. It does not show that `H_SM` contains every
member of `U \ E_16`; `S_U` has `R = 241.503...` and is not in `H_SM`.

## 6. What is covered and what remains

The covered part is `H_SM` of Definition 3.1 at the slice `B = L`,
`L >= 400`: truths in `U cap SING cap E_16^c` with `R <= 1/4` and the
c-word condition `(S3)`. By Theorem S they are decoded by `ANCHOR-SM` with
`N_q = 32L(u+2) <= 4.4 x 10^9 N*`, failure `2^-u`, worst-case `O(nL)`.

What remains open on `U \ E_16` (and is not claimed):

* the `R > 1/4` part, which is nonempty: `S_U` (`L = 2000`) has
  `R = 241.503...`; on it the crude margin `R_0 - R` is negative and no vote
  bound is proved. Whether any vote-based located decoder can decode it is
  **open**; this note proves no obstruction;
* `S in U \ SING` (the `C2odd`, `C3neq`, `REFL` parts of `SUPERLIN`), where
  `ANCHOR` has no `c*` at all;
* the full `(P-sound)` at the slice (only the per-truth-class bounds of
  [x10-anchor-off-506.md](x10-anchor-off-506.md) Theorem 3 and
  [x10-anchor-506.md](x10-anchor-506.md) Theorem A' exist) and every
  `B > L` statement;
* any lower bound: none is proved here.

Hence O4 stays **OPEN** as a leaf: this packet covers a proper subclass of one
of its pieces and proves no closure.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_shiftmass_repair.py` (standard library
and `fractions.Fraction`; exact integer/`Fraction` arithmetic; rational
series bounds with explicit remainders for every log comparison; no
randomness; no floating point in any decision; 181 recorded checks):

* [A] `q16` exact and `> 43/100`; `p_loc` by the exact inclusion-exclusion
  sum over the 16 anchor windows (equals the recorded fraction and
  `>= 3/4`); `R_0` and the margin at `R = 1/4`
  (`249617894973348173767/1310720000000000000000 > 19/100`); rational
  `ln 2` bounds `2/3 < ln 2 < 7/10`.
* [B] the uniform `E3` exponent: the `h_min(m)` table from exact
  chain-length subset sums; for each `m` the limit check
  `15 h_min(m) >= 10 ln2 + ln N_m`, the threshold `L1(m)` (least
  `>= 400` with the capped exponent sufficient, values as in Section
  4.2), the identity `Kcap = kappa(3/16)`, and the exact exponent
  `K_{m,L}` at every integer `L` in `[400, L1(m))` (all comparisons
  against rational log upper bounds).
* [C] the other boundaries: `D(1/4||43/100) >= 7/100` and the `E2`
  coefficient check; `D(1/2||13/25) >= 1/1250` and the `E4°` coefficient
  check; the `E5°` boundary at `L = 400, u = 3`, `L`-derivative and
  `u`-slope checks; the failure budget `(15/16) 2^-u <= 2^-u`; the `N_q`
  comparison (`160 <= 484/3` and slope).
* [D] finite toy instances (evidence for the displayed instances): the
  literal DNA vote chain (`P[located at d] <= r_d`, `E[C]`, `E[M]`, the
  FKG-free margin chain), the corrected hit-span toy on `A^16 C` over
  `{A,C}` exhaustively, and the sharper second-moment bound
  `E[X^2] <= (2(k-h)+1)mu + mu^2` with `X <= L/h` on binary toys at
  `k = 4`, by exact enumeration.
* [E] the witness `S451` rechecked from the literal word: length,
  letters, counts, primitivity, `SING`, `c* = T` at `p = 287`,
  `k* = 19`, the `H^(16..19)` pattern, `R1mult` failure, exact `A_dag`
  weights (155 unique 9-mers, minimum `51023908327/933120000000 =
  0.054680...`), `Phi_16 = 2` (BEST plus Matrix-Tree determinant:
  `t_w = 16`, `prod (outdeg-1)! = 1`, `prod mult! = 8`), `R(S451)`
  exact, `R = sum_{d != 0} r_d` with every `r_d >= 0`, and the `(S3)`
  bound `0.076537... <= 3/16`.
* [F] note-text, repair-record and gap-map status checks (including the
  `L1(m)` table values and the absence of the pre-repair open-step
  wording).

## 8. Honesty

**Proved here (from the literal read law and the labelled audited imports):**
Lemmas 2.1, 2.2, 2.4 (unconditional oracle form), 4.2a (sharper second
moment), 4.2b (least-period table) and Theorem S. The uniform-exponent
step of Theorem S combines proved monotonicity with the exact finite
evaluations of verifier block [B] over the bounded ranges
`400 <= L < L1(m)`; those evaluations are part of the proof, not
sampling evidence.

**Imported audited:** the statements of the Section 1 table at their scopes
(`ANCHOR` and its definition, `p_loc`, the oracle mislocated bound, the
spurious-hit identity, the hit-span lemma, chain rigidity, the
multiplicity estimate, the class definitions, the yardstick, and the
Bernstein form (I-BERN)). The displayed `R(S_U) = 241.503...` is the exact
value of the anchor-off verifier (exact finite arithmetic); it is not
re-derived here.

**Verified finite (exact, bounded; evidence only for the displayed
instances):** the toy instances of verifier block [D] (vote chain, hit
span, second moment on binary toys). The `S451` memberships are exact
finite computations used as a theorem hypothesis instance (Theorem W),
not merely evidence.

**Open:** any bound on `R` below `1/4` uniformly on `U \ E_16`; any decoder
for the `R > 1/4` part or for `U \ SING`; an impossibility for vote-based
decoders (part (b) of the packet) -- not attempted; the full `(P-sound)` at
the slice; `B > L`; the selector composition.

**Not Lean-checked. The repair itself has not been independently audited
(the pre-repair note was audited in
[x10-shiftmass-audit-506.md](x10-shiftmass-audit-506.md)); no milestone
completion, no general lower bound.**

## 9. Gap-map update

*Gap-map update made by this packet:* one repair progress paragraph under
O4 in [m2-gap-map-506.md](m2-gap-map-506.md), after the audit paragraph.
The O4 label is unchanged (OPEN).

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O4 (`X10'` remainder at `B = L`, decoder gap on `U \ E_16`): either
  (a) an upper bound on the bad-vote shift mass `R` on an explicitly defined,
  `O(nL)`-testable subclass of `U \ E_16` strong enough for a located
  `ANCHOR`-type decoder with exact constants, or (b) explicit truths with
  exact `R` above the threshold and a failure proof for every vote-based
  located decoder.
- **Result.** Partial, exact, option (a), repaired. Proved: `R = sum_{d != 0} r_d`
  and the located-shift bound; Theorem S, a located `ANCHOR` that is
  `(P-complete)` on `H_SM` (not a promise-certified branch: `(P-sound)` for
  every truth is not proved) on
  `H_SM = {S in U cap SING cap E_16^c : R(S) <= 1/4, mean_S(w) <= 3/16 for
  every competing c-word}` with `N_q = 32L(u+2) <= 4.4 x 10^9 N*`, proved
  failure `<= 2^-u` for every `L >= 400`, `u >= 3` (sharper second moment
  Lemma 4.2a, per-class least-period Lemma 4.2b, cap/finite uniform
  exponent, unconditional oracle margin Lemma 2.4), worst-case `O(nL)`,
  certificate `g`. The statement is unchanged from the pre-repair note (same
  `H_SM`, `N_q`, `C_0`, failure bound); the repair is in the proof only.
  Nonempty at `L = 451` with `k* = 19` (`S451`, `Phi_16 = 2`,
  `R = 0.026337...`), i.e. outside `H_SING16`; membership rechecked under
  the unchanged definition. Not proved: any bound on the `R > 1/4` part
  (`S_U`, `R = 241.503...`), the `U \ SING` parts, `B > L`, full
  `(P-sound)`, or any impossibility for vote-based decoders (option (b)).
  O4 stays **OPEN**.
- **Epistemic class.** Analytical research note with exact finite
  verification (including exact finite evaluations inside the uniform
  exponent proof over bounded `L` ranges): a partial positive theorem on an
  explicitly defined subclass, modulo audited imports; not Lean-checked, the
  repair not yet independently audited, no milestone completion, no general
  lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; `u >= 3`; Definition P/V; the imports of Section 1 at their
  scopes.
- **Evidence.** Sections 2--5; `verify_506_x10_shiftmass_repair.py` (exact
  checks in blocks [A]--[F], including every integer `L` in the bounded
  ranges `[400, L1(m))` for the `E3` exponent).
- **Failed approaches.** The pre-repair Bernstein step: with only
  `Var X <= (L/h) E X` the `m = 1` exponent at `L = 400, u = 3` is exactly
  `12`, below its target, and the displayed (factor-`M`-dropping) formula
  fails at `L = 1517` (audit Section 4.3; no counterexample to Theorem S was
  claimed or found). The capped bound `B <= 3/16` alone is also insufficient
  at `L = 400` for most `m >= 2`; the repair therefore uses `B_m(L)` only on
  the finite ranges where it is below the cap and the capped exponent
  beyond `L1(m)`. Raising `N_q` or weakening `(S3)` was not needed: the
  statement is unchanged. Trying to certify `R <= 1/4` from the read counts of
  the anchor windows alone: the per-window fluctuation at `n = 4L(u+2)` is of
  the same order as the excess `mean(W_j) - q16` (up to `0.027` on the A-rich
  witnesses), so a count test at threshold `q16 + delta` either fails to pass
  for the witnesses or certifies only `R` above `0.4`; the count test is not
  used in Theorem S for this reason. The branch-and-bound search for the exact
  maximum over all `c`-words was replaced by the distance-1 plus tail bound
  (the exact search does not terminate in reasonable time). Inserting a
  16-mer without keeping the `A_dag` exclusion (a first substitution-created
  repeat at `L = 435` fell into `A_dag`, `W_min = 0.0406... < 1/20`; scratch
  computation, not in the verifier).
- **Recommended next packet.** An independent audit of this repair (in
  particular Lemma 4.2a, Lemma 4.2b, the cap/finite uniform exponent and
  the unconditional oracle margin) and of the `S451` memberships; then the
  `R > 1/4` part of `U \ E_16` (`S_U`, `S_U'`, `A^{L-1}C`-type truths): a
  proof that every vote-based located decoder fails, or a sharper bound
  exploiting the joint law of the hit interval and the shift (the
  `1/57`-per-mismatch factor inside the span); the `U \ SING` parts; the
  `R <= 1/4` count test at a larger sample size.
- **Branch and commit.** `research/506-s50-shiftmassfix-20261215`, based on
  `origin/research/506-s50-shiftmassaudit-20261215` with
  `origin/optimal-noisy` merged in; signed commits per `AGENTS.md`, pushed
  to `origin` by the ssh URL.
