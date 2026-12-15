# The exact shift mass `R` and a located `ANCHOR` decoder on a shift-mass-small subclass of `U \ E_16` at `B = L` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **research note; partial. It proves the exact shift-mass reduction, a
located `ANCHOR` decoder that is `(P-complete)` on an explicitly defined
subclass `H_SM` of `U cap SING cap E_16^c` with `R(S) <= 1/4`, and an explicit
`L = 451` member of `H_SM` outside `H^(16)`. It does not close O4: the
`R > 1/4` part of `U \ E_16`, the non-`SING` parts and `B > L` stay open. No
general lower bound is claimed, no milestone completion is claimed, and it is
not Lean-checked.** Session 50, 2026-12-15, branch
`research/506-s50-shiftmass-20261215`, based on `origin/optimal-noisy`.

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

Companion exact verifier:
[verify_506_x10_shiftmass.py](verify_506_x10_shiftmass.py) (standard library
and `fractions.Fraction` only; exact integer/`Fraction` arithmetic; rational
series bounds for `ln 2`; no randomness; no floating point in any decision;
66 recorded checks plus note-text checks).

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
| (I-AO-LOC) | `E[M] <= n(1-p_loc)` for the mislocated located reads | [x10-anchor-off-506.md](x10-anchor-off-506.md) Lemma 3.3 + audit | imported audited |
| (I-CHAIN) | chain rigidity: on `E1 cap E2`, chain pass forces `Ahat = {W_j}` | [x10-anchor-off-506.md](x10-anchor-off-506.md) Theorem 1 + audit | imported audited |

No unaudited statement is used as a premise. The evidence of the `R > 1/4`
witnesses (`S_U`, `R = 241.503...`) is imported from
[x10-anchor-off-506.md](x10-anchor-off-506.md) Section 4, where the exact value
is computed (verifier [E]); this note does not re-derive it.

**Notation.** For `S in SING`, `c*` is the least letter of multiplicity `1`,
at position `p`; `W_j = S[p-j .. p-j+15]` (`j = 0..15`, cyclic); for a shift
`d in Z_L`, `W_j^(d) = S[p-j-d .. p-j-d+15]`; `q16 = (19/20)^16 =
288441413567621167681/655360000000000000000 = 0.440215...`. A read `Y` starts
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

**Lemma 2.4 (vote margin with `R`; proved here).** *Assume `Ahat = {W_j}`. Fix
a counter `r`, let `G` (resp. `V`) be the number of located reads voting
`S[p+r]` (resp. something else), let `C` be the number located at shift `0`
and `M_d` the number located at shift `d != 0`. Then*

```
E[V]      <= sum_{d in bad(r)} E[M_d] + n/20,
E[G]      >= E[C] - n/20,
E[C]      >= n(p_loc - R),
E[G]-E[V] >= n(2 p_loc - 1 - R - 1/10) = n(R_0 - R),
R_0       = 2 p_loc - 11/10 = 577297894973348173767/1310720000000000000000
          = 0.440443...
```

*where `bad(r) = {d != 0 : S[p-d+r] != S[p+r]}`.*

*Proof.* For a located read at `d`, the vote at `r` is `Y[i+r]`, the corrupted
copy of `S[p-d+r]` (Lemma 2.3: the read position `i+r` corresponds to truth
position `p-d+r`). It is wrong only if it is corrupted (probability `1/20`
over the read and the channel) or `d in bad(r)`; hence
`E[V] <= sum_bad E[M_d] + n/20`. A read counted in `C` votes correctly unless
position `r` is corrupted, so `E[G] >= E[C] - n/20`. A read with a clean hit
and no spurious hit is located at `0`; `P(clean hit) = p_loc` (I-PLOC) and
`P(spurious hit) <= R` (Lemma 2.1 and the spurious-hit identity of
[x10-anchor-off-506.md](x10-anchor-off-506.md) Lemma 3.2), so
`E[C] >= n(p_loc - R)`. Finally `sum_bad E[M_d] <= E[M] <= n(1-p_loc)`
(I-AO-LOC), and the three displays give
`E[G]-E[V] >= n[(p_loc - R) - (1 - p_loc) - 1/10] = n(2 p_loc - 1 - R - 1/10)`.
`[]`

The cruder alternative `sum_bad E[M_d] <= nR` (Lemma 2.2) gives
`n(p_loc - 1/10 - 2R)`; at `R = 1/4` the displayed bound `R_0 - 1/4 =
0.190443...` is the better of the two and the one used.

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

*Audit (2026-12-15): the `m = 1` concentration step of the proof is open, so
the first sentence is not established as stated; the `N_q` comparison is
exact. See [x10-shiftmass-audit-506.md](x10-shiftmass-audit-506.md).*

*Proof.* Fix `S in H_SM`, `n >= N_q`, `u >= 3`, and write `n = 32 L (u+2)` for
the estimates (larger `n` only improves every concentration). Let `c = c*`.
The failure probability is the sum of the five terms below.

**(4.1) Multiplicity event `E1`.** By (I-ANCHOR-M), with probability at least
`1 - 2^{-(u+1)}`, `|mhat_a - m_a| < 1/2` for all letters; then step 1 selects
`c = c*` (`S in SING`).

**(4.2) Anchor set `E2 cap E3`.** For `w = W_j`: `mean_S(W_j) >= q16 >
43/100`. `count(W_j)` is at least the number of reads containing `W_j`, a
`Bin(n, q16)` variable, so the Bernoulli Chernoff applies (the reduction of
[x10-anchor-off-506.md](x10-anchor-off-506.md) audit R-AO5):
`P[count(W_j) < n/4] <= exp(-n D(1/4||43/100))` and
`D(1/4||43/100) >= 7/100` (exact rational bound). At `n = 32L(u+2)`,
`7n/100 >= (u+7) ln 2`, so the union over the 16 windows is at most
`2^{-(u+3)}`.

For a 16-mer `w` containing `c` with `w not in {W_j}` let `m` be the number of
occurrences of `c` in `w`. Split the windows `e` of `S` (each once):

* the 16 windows containing `c` are exactly the `W_j` and they are pairwise
  distinct ([x10-anchor-off-506.md](x10-anchor-off-506.md) Lemma 2.3);
  `d(W_j,w) >= m - [j in Q]` and
  `>= 1` where `Q` is the set of `c`-positions of `w` (Lemma 3.2(a) of
  [x10-anchor-506.md](x10-anchor-506.md));
* a window `e` not containing `c` has `K(e,w) <= (19/20)^{16-m}(1/60)^m`
  (at the `m` positions of `c` in `w` the letter of `e` is not `c`).

Hence, for `m >= 2`,

```
mean_S(w) <= B_m := m q^(17-m) 60^{-(m-1)} + (16-m) q^(16-m) 60^{-m}
                   + (L-16) q^(16-m) 60^{-m} + q^(17-m) 60^{-(m-1)},
```

and at `L = 400` `max_{m>=2} B_m = B_2 = 0.0770... < 1/4` (exact check).
`B_2 = B_2(L)` is increasing in `L` and `B_2(L) > 1/4` for `L >= 1677`, so
this is not uniform in `L` (audit repair, 2026-12-15).
For `m = 1`, `(S3)` gives `mean_S(w) <= 3/16`.

Now `count(w)` is a sum over reads of a position count `X` with
`E X = mean_S(w)`, range `X <= L/h(w)` and `Var X <= E[X^2] <= (L/h(w)) E X`,
where `h(w)` is the least partial period of `w` (`h = 16` if none): two
occurrences at cyclic distance `d < h` would force the partial period `d`
(Definition 2.0 of [x10-anchor-su-506.md](x10-anchor-su-506.md)), so the starts
are `h`-separated on the cycle of length `L`. A word with `m` occurrences of
`c` and partial period `h` satisfies `m >= floor(15/h)` (the `c`-class modulo
`h` inside `[0,15]` has at least `floor(15/h)` elements). With
`Var X <= (L/h) E X` and `E X <= B_m`, Bernstein at threshold `1/4` gives

```
P[count(w) >= n/4] <= exp(-n (1/4 - B_m)^2 / (2 M (B_m + (1/4 - B_m)/3))),
M = L/h.
```

*Audit repair (2026-12-15).* The previously displayed denominator
`2(B_m + (L/h)(1/4 - B_m)/3)` is missing the factor `M = L/h` on `B_m` and
does not follow from the stated variance bound `Var X <= (L/h) E X`. With the
justified form above, `m >= 2` still passes at `L = 400, u = 3`, but the
displayed exponent falls below `(u+3) ln 2 + ln(16(4^15 - 3^15))` at
`L = 1517`. For `m = 1` (a word with a single `c` has
`h > max(o,15-o) >= 15/2`, so `h >= 8`; use `3/16` and `L/8`, with the union
over the `16 * 3^15` single-`c` words) the justified exponent at
`L = 400, u = 3` is exactly `12 < 23.4106...`, so the `m = 1` case is **not
established**. See [x10-shiftmass-audit-506.md](x10-shiftmass-audit-506.md).

A union over the at most `16 * 4^15` words would give
`P[E3^c] <= 2^{-(u+3)}`, where
`E3 = {count(w) < n/4 for every c-word w not in {W_j}}`; the preceding repair
leaves that step open for `m = 1` and not uniform in `L` for `m >= 2`.

On `E1 cap E2 cap E3` we have `Ahat = {W_j}` by (I-CHAIN), and the chain
check passes.

**(4.3) Located count `E4`.** A read with a clean hit and no spurious hit is
located at `0`, so `P[located] >= p_loc - R >= 0.7702 - 0.25 > 1/2`; in fact
`P[located] >= p_loc - R >= 0.52`. By the binomial tail (Pinsker,
`D(1/2||0.52) >= 2(0.02)^2 = 1/1250`),
`P[fewer than n/2 located] <= exp(-n/1250) <= 2^{-(u+3)}`.

**(4.4) Margin test `E5`.** On `H_SM`, Lemma 2.4 gives
`E[G_r - V_r] >= n(R_0 - 1/4) = 0.190443... n` for every `r`. The variables
`G_r - V_r` are sums over the `n` reads of independent `[-1,1]` per-read
terms (each read contributes `1`, `-1` or `0`); no conditioning on the
located set is needed for independence. (Audit note: Lemma 2.4 is proved on
the chain-passing event, so this display still needs an unconditional
expectation bound; the independence itself is immediate.) Hoeffding gives
`P[G_r - V_r < n/100] <= exp(-n (0.190443 - 0.01)^2/2) <= 2^{-(u+4)}/L`
(exact boundary check at `L = 400`, `u = 3`). Union over `r`:
`P[E5^c] <= 2^{-(u+4)}`.

**(4.5) Output.** On `E1 cap E2 cap E3 cap E4 cap E5`, `Ahat = {W_j}`, the
chain passed, at least `n/2` reads are located, and `G_r - V_r >= n/100 > 0`
at every counter, so the majority word is `g = S[p+.]` (the rotation of `S`
with `c` at position 0) and the certificate conditions of step 5 hold: `g`
has the unique letter `c` at `0`, its 16 anchor windows are `W_j = Ahat`, and
the majority recomputed from them is `g`. The failure probability is at most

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
exponent estimates are verified exactly at the boundary `L = 400, u = 3` and
extended by explicit monotonicity; the verifier checks every one of them.
No step uses `E_16`; the class `H_SM` is simply declared inside `E_16^c`.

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

*Proof (each item an exact computation of the verifier, block [C]).*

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
   `R = sum_{d != 0} r_d` is checked for it (block [D]).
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

`python3 docs/research/verify_506_x10_shiftmass.py` (standard library and
`fractions.Fraction`; exact integer/`Fraction` arithmetic; rational series
bounds for `ln 2`; no randomness; no floating point in any decision; 66
recorded checks plus note-text checks):

* [A] `K M = I`; `q16` exact and `> 43/100`; `p_loc` by the exact
  nearest-corruption sum (equals the recorded fraction and `>= 3/4`); the
  margin at `R = 1/4` (`249617894973348173767/1310720000000000000000`) and the
  threshold `R_0` (`577297894973348173767/1310720000000000000000`); rational
  `ln 2` bounds `2/3 < ln 2 < 7/10`.
* [B] every concentration inequality of Theorem S at `L = 400`, `u = 3`,
  `n = 64000`: E2, the `m = 1` and `m >= 2` extra-word exponents, the located
  tail, the margin test and the failure budget `(15/16) 2^-u <= 2^-u`, plus
  the `N_q` comparison `32(u+2) <= 44(u+ln L)`.
* [C] the witness `S451`: length, letters, counts, primitivity, `SING`,
  `c* = T` at `p = 287`, `k* = 19`, the `H^(16..19)` pattern, `R1mult`
  failure, exact `A_dag` weights (155 unique 9-mers, minimum
  `51023908327/933120000000`), `Phi_16 = 2` (7 branch vertices, 128 systems,
  16 single cycles, `prod mult! = 8`), `R(S451)` exact, the `(S3)` bound, and
  the vacuity of `H_ACAG^bal`/`NP1-home`.
* [D] `R = sum_{d != 0} r_d` and `R = sum_j mean(W_j) - 16 q16` on `S451`,
  with every `r_d >= 0`.
* [E] the span identity exhaustively over all `2^17` reads of `S = A^16 C`
  (alphabet `{A,C}`): every located read agrees with `S` on its hit span.
* [F] note-text checks.

## 8. Honesty

**Proved here (from the literal read law and the labelled audited imports):**
Lemmas 2.1, 2.2, 2.4 and Theorem S.

**Imported audited:** the statements of the Section 1 table at their scopes
(`ANCHOR` and its definition, `p_loc`, `E[M] <= n(1-p_loc)`, the hit-span
lemma, chain rigidity, the multiplicity estimate, the class definitions and
the yardstick). The displayed `R(S_U) = 241.503...` is the exact value of the
anchor-off verifier (exact finite arithmetic); it is not re-derived here.

**Verified finite (exact, bounded; evidence only for the displayed
instances):** the witness `S451` and its memberships, `Phi_16 = 2`, the exact
`A_dag` minimum, the exact `R` and `(S3)` values; the toy span check.

**Open:** any bound on `R` below `1/4` uniformly on `U \ E_16`; any decoder
for the `R > 1/4` part or for `U \ SING`; an impossibility for vote-based
decoders (part (b) of the packet) -- not attempted; the full `(P-sound)` at
the slice; `B > L`; the selector composition.

**Not Lean-checked, not independently audited, no milestone completion, no
general lower bound.**

## 9. Gap-map update

*Gap-map update made by this packet:* one progress paragraph under O4 in
[m2-gap-map-506.md](m2-gap-map-506.md). The O4 label is unchanged (OPEN).

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O4 (`X10'` remainder at `B = L`, decoder gap on `U \ E_16`): either
  (a) an upper bound on the bad-vote shift mass `R` on an explicitly defined,
  `O(nL)`-testable subclass of `U \ E_16` strong enough for a located
  `ANCHOR`-type decoder with exact constants, or (b) explicit truths with
  exact `R` above the threshold and a failure proof for every vote-based
  located decoder.
- **Result.** Partial, exact, option (a). Proved: `R = sum_{d != 0} r_d` and
  the located-shift bound; Theorem S, a located `ANCHOR` that is
  `(P-complete)` on `H_SM` (not promise-certified: `(P-sound)` is not proved)
  on `H_SM = {S in U cap SING cap E_16^c : R(S) <= 1/4, mean_S(w) <= 3/16 for
  every competing c-word}` with `N_q = 32L(u+2) <= 4.4 x 10^9 N*`, claimed
  failure `2^-u` (the `m = 1` step is open; audit), worst-case `O(nL)`,
  certificate `g`. Nonempty at `L = 451` with
  `k* = 19` (`S451`, `Phi_16 = 2`, `R = 0.026337...`), i.e. outside
  `H_SING16`. Not proved: any bound on the `R > 1/4` part (`S_U`,
  `R = 241.503...`), the `U \ SING` parts, `B > L`, or any impossibility for
  vote-based decoders (option (b)).
- **Epistemic class.** Analytical research note with exact finite
  verification: a partial positive theorem on an explicitly defined subclass,
  modulo audited imports; not Lean-checked, not independently audited, no
  milestone completion, no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; `u >= 3`; Definition P/V; the imports of Section 1 at their
  scopes.
- **Evidence.** Sections 2--5; `verify_506_x10_shiftmass.py` (66 exact checks
  plus note-text checks).
- **Failed approaches.** Trying to certify `R <= 1/4` from the read counts of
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
- **Recommended next packet.** The `R > 1/4` part of `U \ E_16` (`S_U`,
  `S_U'`, `A^{L-1}C`-type truths): a proof that every vote-based located
  decoder fails, or a sharper bound exploiting the joint law of the hit
  interval and the shift (the `1/57`-per-mismatch factor inside the span); the
  `U \ SING` parts; an independent audit of Theorem S and of the `S451`
  memberships; the `R <= 1/4` count test at a larger sample size.
- **Branch and commit.** `research/506-s50-shiftmass-20261215`, based on
  `origin/optimal-noisy`; signed commits per `AGENTS.md`, pushed to `origin`
  by the ssh URL.
