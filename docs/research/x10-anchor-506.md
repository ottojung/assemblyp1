# Anchor consensus on `SING` at `B = L`: an `O(nL)` decoder on `SING ∩ H^(16)` and exact A-rich obstructions on the audited pair `S_U` / `S_U'` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaves O4/O5)

Status: **research note, proved here modulo the labelled audited imports of
Section 1, plus exact finite verification; no decoder for `U \ E_16` as a
whole is proved, no general lower bound is claimed, and it is not
Lean-checked.** Session 50, 2026-12-13, branch
`research/506-s50-x10anchor-20261213`, based on `origin/optimal-noisy` at
`b2a1c86c` (merge 151: [x10-pu-remainder-506.md](x10-pu-remainder-506.md)
and its audit, PASS with repairs R-A1--R-A7). This packet takes up gap-map
leaves O4/O5 ([m2-gap-map-506.md](m2-gap-map-506.md) Sections O4, O5) on the
`SING` part of `U \ E_16` (the remainder piece `U \ E_16` of the exact
display of [x10-remainder-506.md](x10-remainder-506.md) Section 6, after the
audit repair R1) with the packet's goal (1): an oriented/anchor-based
`O(nL)` decoder for isolated markers.

Repaired 2026-12-14 on branch `research/506-s50-x10anchorfix-20261213`
(based on the audit branch at `980ed78e` with `origin/optimal-noisy`
merged): R-A8 and R-A10--R-A12 are applied, Theorem A now holds for
`L >= 17` with `N_q = 4L(u+2)`, and the independent audit
[x10-anchor-audit-506.md](x10-anchor-audit-506.md) Section 9 records the
repair without editing its original verdicts.

* **Theorem A (decoder on `SING ∩ H^(16)`; proved here).** The anchor
  windows around a multiplicity-one letter `c` of a `SING` truth are exactly
  the 16 windows containing `c`; on `H^(16)` (16-windows pairwise distinct)
  they occur nowhere else. A 16-mer `w` containing `c` has mean read count at
  most `p0 n`, `p0 = 4895006685782884121/81920000000000000000 = 0.0597535`
  (per-distance counts, Lemma 3.2; the audit's 16-window overcount gave only
  `0.175750`), below the threshold `n/4`, while a true anchor has mean at
  least `(19/20)^16 n > 43n/100`. Hence the `n/4`-threshold anchor set is
  exactly those 16 windows, each read is located consistently, and
  rotation-consensus recovers `[S]`. This is `(P-complete)` on
  `H_SING16 = SING ∩ H^(16)` at the slice `B = L` for `L >= 17`, with
  `N_q = 4L(u+2)` and `N_q <= c_q N*` (`c_q = 6 x 10^8`), worst-case `O(nL)`
  word-RAM, error `<= 2^-u`. The chain check needs `L >= 16` (for
  `2 <= L <= 15` it cannot pass, audit repair R-A1); `L = 16` is excluded
  because the located probability is below `1/2` there (Remark 3.7). The
  branch's `(P-sound)` is proved at the slice on `H^(16)` (not on all of
  `H_10`).
* **`U` relevance is not established.** `U ∩ H^(16) = U ∩ {k* = 16}`, and
  no witness of `U ∩ H_SING16` is known; the A-rich words that populate `U`
  are the ones `A_dag` excludes, and a packet search at `L = 400` found only
  `A_dag` members, so Theorem A is not known to decode any `U \ E_16` word.
* **Theorem B (exact A-rich obstruction on the audited pair; proved here).**
  For `S_U` (`L = 2000`, `T, C, G` at `0, 100, 300`) and `S_U'`
  (at `0, 100, 500`), both in `SING \ H^(16)` (`A^16` occurs `1952` times):
  the true anchor windows have expected read count `15.534n`, while a
  non-anchor 16-mer containing `T` at Hamming distance `2` from `A^16` has
  expected count `0.281n > n/4`; and even with the 16 true anchor windows
  isolated (e.g. by a top-16 or high-threshold rule), the max-match locator
  errs with probability `> 7/20` because a spurious `T` inside an `A`-run
  matches many anchor windows while the true `T` matches a random subset.
  So the anchor-count heuristic is obstructed on the audited pair; this is
  method-level and does not prove that the `ANCHOR` branch itself fails
  `(P-complete)` there.
* **Marker-gap routes are quantitatively obstructed (proved here).** For
  two singleton marker letters the gap vote of the true pair is `O(n)` while
  the spurious pairs fill `L` bins with `Theta(nL)` votes: the
  signal/background ratio is `3249L/(L+59)^2`, which is `> 1` only for
  `L <= 3129` (`3249/L` is the leading approximation).
  This is an exact constant, not a general lower bound; it says that the
  marker-gap statistic alone does not give a uniform-in-`L` decoder.

**The packet's goal (1) is not achieved for `U \ E_16`.** What is proved is
one `O(nL)` decoder on a `SING` sub-slice, exact obstructions explaining why
the audited pair is not covered, and the exact remaining gap. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered. No
Lean, no manuscript change, no milestone completion.

Companion finite verifiers:
[`verify_506_x10_anchor.py`](verify_506_x10_anchor.py) (standard library and
`fractions.Fraction` only; exact integer/`Fraction` arithmetic; no
randomness; no floating point in any decision; 135 recorded checks) and
[`verify_506_x10_anchor_fix.py`](verify_506_x10_anchor_fix.py) (same
discipline; exact integer/`Fraction` arithmetic; no floating point in any
decision or printed value; 82 recorded checks) for the R-A8/R-A10-R-A12
repairs. Recorded outputs are in Section 7. Every six-digit value printed by
the first verifier is a truncation (`show` floors), not an exact rational;
the audit [x10-anchor-audit-506.md](x10-anchor-audit-506.md) lists the exact
values, and the fix verifier prints exact fractions only.

Labels: **proved here** (argument in this note from imported statements),
**imported audited** (proved in a named note with an independent audit
PASS, at that scope), **verified finite** (exact bounded computation;
evidence only), **open**, **conjecture** (labelled).

## 0. Setting and definitions

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`M = K^{-1}`, `alpha = 59/56`, `L >= 2`, `u >= 3` an integer, and `C_506`,
`H_10`, `N*`, Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2,
3.2 (imported audited). `[S]` is the rotation class of the circular word `S`
(rotation, not reflection: the reads are oriented). At `B = L` and `h = L`,
`C_506(L) = H_10(L)` is the set of primitive length-`L` words (I-SPEC), and a
read is `Y = S_{x+R}` with `R` uniform in `Z_L` and each coordinate
independently through `K`; `q_S` is its law.

For `k >= 9`, `H^(k) = {S in H_10 : the L cyclic k-windows of S are pairwise
distinct}`, `k*(S) = min{k >= 9 : S in H^(k)}`, `E_k` is the order-`k`
Eulerian class of [x10-t16-506.md](x10-t16-506.md) Section 2, and

```
T_16 = {S in RES \ H_R1 : k*(S) >= 16},
A    = (H_V u H_ACAG^bal) u A_dag u H_R1,
P    = {k* >= 16} cap (NP1-home \ A),
U    = {k* >= 16} cap (SUPERLIN \ [NP1-home u A]),
SING = {S : some letter has multiplicity 1},
SUPERLIN = SING u C2odd u C3neq u REFL,
```

with `RES`, `H_V`, `H_ACAG^bal`, `A_dag`, `H_R1`, `NP1-home` as in
[x10-decoder-half-506.md](x10-decoder-half-506.md) Section 2 (I-DEF). The
exact remainder display used is

```
H_10 \ VC'' = (T_16 \ E_16) u (P \ E_16) u (U \ E_16)   (disjoint),
```

from [x10-remainder-506.md](x10-remainder-506.md) Section 6 (I-REM),
audited with repairs R-1--R-4. All words are read cyclically.

**Notation.** For a word `S` and a position `p`, `W_j(S,p) = S[p-j ..
p-j+15]` (`j = 0..15`, cyclic indices) is the length-16 window starting at
`p-j`; it contains `S[p]` at offset `j`. For a read multiset
`Y_1..Y_n`, `count(w) = #{(read, cyclic position) : the 16-window equals w}`.
`H_SING16 := SING ∩ H^(16)`.

## 1. Scope, sources and imports

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20`
symmetric substitution; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching
allowed; `n` iid uniform-start oriented reads of common length `L`; the
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`
for `n >= 1` including preprocessing and output). This packet works in the
`X10'` slice `h = L` (`B = L`), as every audited predecessor does.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-P) | Definition P, Definition V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + [audit](composition3-audit-506.md) | imported audited |
| (I-YARD) | `N*` monotone in `B`; `10^-8 L(u+ln L) <= N*(L,L,2^-u)` | composition3 `X5`(1)(3) | imported audited |
| (I-DEF) | the classes of Section 0 | [x10-decoder-half-506.md](x10-decoder-half-506.md) Sections 0.3, 2; [x10-remainder-506.md](x10-remainder-506.md) Section 0 | imported audited definitions |
| (I-T16) | `E_k` classes, `Phi_k`, the order-16 branch, the remainder display after audit R1 | [x10-t16-506.md](x10-t16-506.md) + [audit](x10-t16-audit-506.md) PASS with repairs R1-R8 (applied) | imported audited |
| (I-REM) | the remainder display of Section 0 | [x10-remainder-506.md](x10-remainder-506.md) + [audit](x10-remainder-audit-506.md) PASS with repairs R-1--R-4 (applied) | imported audited |
| (I-SPEC) | at `h = L` the own-length fibre is automatic; `C_506(L) = H_10(L)` | composition3 Section 1.1 | imported audited |
| (I-PU) | `S_U, S_U' in U \ E_16`, distinct classes, `D_16` equal | [x10-pu-remainder-506.md](x10-pu-remainder-506.md) Theorems A, B + [audit](x10-pu-remainder-audit-506.md) R-A1--R-A7 | imported audited |

Context only, not used as a premise:
[x10-circuit-likelihood-506.md](x10-circuit-likelihood-506.md) Theorem CL
(the circuit-list family is obstructed on `T_16`),
[x10-superlin-506.md](x10-superlin-506.md) Theorem O (reversal-invariant
lag statistics are obstructed on the `SUPERLIN` piece),
[x10-wholeread-decoder-506.md](x10-wholeread-decoder-506.md) Theorems A/B.
None of them contains the statements below.

## 2. The `ANCHOR` decoder

**Definition 2.1 (`ANCHOR`, a branch at exponent `u`).** On input
`(n, L, Y_1..Y_n)` it does the following.

1. **Letter counts.** Count `N_a` over all reads. Estimate the multiplicity
   of `a` by `mhat_a = round((N_a/n - L/60) / (14/15))`. Let `c` be the
   least letter with `mhat_c = 1`; if there is none, abstain.
2. **Anchor set.** Sort all 16-window values by value (`O(nL)` radix
   passes). Let `Ahat = {w : w contains c, count(w) >= n/4}`.
3. **Chain check.** For each `w in Ahat` let `j(w)` be the offset of `c` in
   `w`. Require that `j` is a bijection onto `0..15` and that
   `W_j[0..14] = W_{j+1}[1..15]` for `j = 0..14` (with `W_j` the member of
   offset `j`); else abstain.
4. **Localisation and consensus.** For each read, scan its `L` windows and
   look each up in `Ahat` (binary search in the 16 sorted anchor values, or a
   merge with the sorted window list: deterministic `O(log 16)` per window, no
   hash table, audit repair R-A8). If some window `W_j` starts at `t`, locate
   the read at `i = t + j`. (All hits give the same `i` or the read is
   skipped; a read with no hit is skipped.) Rotate the located read to put `i`
   at `0`, and add its letters to per-position counters. If fewer than `n/2`
   reads are located, abstain.
5. **Output and certificate.** Let `g` be the per-position majority word.
   Accept only if `g` has a unique letter at position `0` (which must be
   `c`), if `g`'s 16 anchor windows equal `Ahat`, and if the majority word
   recomputed from `g`'s anchor set equals `g`. The certificate is `g`
   itself (`VERIFY_u` checks exactly the three conditions of this step and
   the chain check, in `O(nL)`).

All steps are deterministic given the reads. Work: counting and sorting
`nL` 16-mers and letter counts is `O(nL)` word-RAM with words of
`Theta(log(nL))` bits (radix sort over 8-bit digits of the 32-bit encoded
16-mer, 4 passes); localisation is `O(L)` per read; consensus `O(nL)`.

## 3. Theorem A: correctness on `SING ∩ H^(16)`

**Lemma 3.1 (anchor uniqueness; proved here).** *Let `S in H_SING16` with
`L >= 16`, and let `c` be a letter of multiplicity 1, at position `p`. Then
the 16 windows containing `c` are exactly `W_0..W_15`, they are pairwise
distinct, and each occurs exactly once in `S`.*

*Proof.* The windows containing `p` are those starting at `p-j`,
`j = 0..15`, i.e. `W_j`. They are distinct by `H^(16)`. A window containing
`c` starts at some `t` with `t <= p <= t+15`, i.e. `t = p-j`. Since `c`
occurs only at `p`, no other window contains `c`. `[]`

**Lemma 3.2 (per-distance window bound; proved here).** *In the setting of
Lemma 3.1 (so `L >= 16`), let `w` be a 16-mer containing `c` with `m >= 1`
occurrences of `c`, and `w` not one of the `W_j`. Then*

```
sum_{e in Windows(S)} K(e,w) <= A_m + (1/20)^m,
```

*where*

```
A_1 = (19/20)^15/60 + 15 (19/20)^14/60^2,
A_2 = 2 (19/20)^15/60 + 14 (19/20)^14/60^2,
A_m = m (19/20)^(17-m) 60^(1-m) + (16-m) (19/20)^(16-m) 60^(-m)  (m >= 3),
```

*and*

```
max_{m>=1} [ A_m + (1/20)^m ] = A_1 + 1/20
   = 4895006685782884121/81920000000000000000 = 0.0597535... < 1/16.
```

*Proof.* `K(e,w) = (19/20)^(16-d)(1/60)^d`, `d = d(e,w)`. Split the windows
`e` of `S` by whether they contain `c`.

(a) `e` contains `c`: by Lemma 3.1 `e` is one of the `W_j`, once each, and
`W_j` has `c` exactly at offset `j`. If `w` has `c` at the offsets `Q`,
`|Q| = m`, then `W_j` and `w` differ at every offset of `Q` except possibly
`j`, so `d(W_j,w) >= m - [j in Q]`, and also `d(W_j,w) >= 1` since
`w != W_j`. For `m = 1` this gives `d >= 1` for `j in Q` and `d >= 2` for
`j notin Q` (at offset `j`, `W_j` has `c` and `w` does not); for `m = 2`,
`d >= 1` resp. `d >= 2`; for `m >= 3`, `d >= m-1` resp. `d >= m`. Summing
the weights (decreasing in `d`) gives `A_m`.

(b) `e` does not contain `c`: each such `e` occurs at most once by
`H^(16)`, and summing over *all* `c`-free 16-mers `e` gives
`prod` over the `m` `c`-positions of `w` of `(sum_{x != c} 1/60)` times
`prod` over the other positions of `(sum_x K(x,w_i)) = (3/60)^m = (1/20)^m`
(the identity is checked exactly for `m = 1..4` in the verifier). So this
part is `<= (1/20)^m`.

The maximum is at `m = 1`: `A_2 + 1/400 = 0.019839... < 0.059753...`, and
for `m >= 3`, `A_m <= (60m+16)/60^m <= 196/60^3` and `(1/20)^m <= 1/8000`
(verified exactly). The old 16-window overcount
`sum_d [16 (19/20)^(16-d) 60^-d + C(15,d-1) 3^d (19/20)^(16-d) 60^-d]
= 154941066006598241418377/881596846080000000000000 = 0.175750...`
is strictly larger; the difference is exactly the overcount of the 16 anchor
windows at every distance. `[]`

**Lemma 3.3 (anchor set; proved here).** *Let `S in H_SING16`, `L >= 17`,
`u >= 3`, `n >= 4L(u+2)`, and suppose `c` of step 1 is a letter of
multiplicity 1 of `S`. Then with probability at least `1 - 2^{-(u+2)}` the
set `Ahat` of step 2 is exactly `{W_0,...,W_15}`.*

*Proof.* For `w = W_j`: `count(w)` is a sum over the `n` reads of the
indicator that the read window at `p-j` equals `W_j`; its mean is at least
`n (19/20)^16 >= (43/100) n` ([A]) (the other windows contribute
non-negatively). Chernoff: `Pr[count < n/4] <= exp(-n D(1/4 || 43/100))`.
The exact lower bound `D(1/4 || 43/100) >= 7/100` is checked in the verifier
([K], rational `atanh` bounds, no floating point). At `n >= 68(u+2)`,
`7n/100 >= (u+7) ln 2` (suffices: `7n/100 >= 0.7(u+7)`, linear, `[K]`), so
the union over the 16 true anchors is at most
`16 exp(-7n/100) <= 16 2^{-(u+7)} = 2^{-(u+3)}`.
For a non-anchor `w` containing `c`: the mean is at most `p0 n` by Lemma 3.2,
`p0 = 4895006685782884121/81920000000000000000 < 1/4`, so
`Pr[count >= n/4] <= exp(-n D(1/4 || p0))` and the exact lower bound
`D(1/4 || p0) >= 9/50` holds ([K]). At `n = 4L(u+2)`, `L >= 17`,
`9n/50 = 18L(u+2)/25 >= (u+3) ln 2 + ln(nL)` (suffices:
`18L(u+2)/25 >= 0.7(u+3) + ln(4L^2(u+2))`; exact boundary check at
`L = 17, u = 3` and monotonicity in `L` and `u`, `[K]`). Union over the at
most `nL` observed values of `w` gives at most `2^{-(u+3)}`. The two parts
sum to `2^{-(u+2)}`. `[]`

**Lemma 3.4 (multiplicity estimate; proved here).** *Let `S` be any circular word of length `L`, and
`n >= 4L(u+2)`. Then with probability at least `1 - 2^{-(u+1)}`, for every
letter `a`, `|mhat_a - m_a| < 1/2`.*

*Proof.* `N_a` is a sum over reads of `X = #a`, with `E X = L/60 +
(14/15) m_a` and `Var X <= L/4` (condition on the rotation: the coordinates are
independent given it and the conditional mean is rotation-invariant); over
`n` reads, Var `<= nL/4` and `|X - EX| <= L`. Bernstein at deviation
`t = 7/15` gives
`Pr[|N_a - E N_a| >= n t] <= 2 exp(-n t^2 / (2(L/4 + Lt/3)))`. The
coefficient is `t^2/(2(1/4+t/3)) = 98/365` ([F]). At `n >= 4L(u+2)` the
exponent is at least `(u+4) ln 2`: `4(u+2)(98/365) >= 0.7(u+4)` is the linear
inequality `1365 u >= 2380` ([K], true for `u >= 2`). Union over the four
letters and the factor 2 gives `8 exp(...) <= 8 2^{-(u+4)} = 2^{-(u+1)}`. `[]`

**Lemma 3.5 (located probability; proved here, one finite part verified).**
*Suppose `Ahat = {W_0,...,W_15}` and `L >= 17`. A read is located with
probability at least `3/4`; in fact the probability that some anchor window of
the read is uncorrupted is exactly*

```
p_loc = 2019089894973348173767/2621440000000000000000 = 0.77022167014059...
```

*for every `L >= 17` (the located probability is at least this).*

*Proof.* A read is located whenever one of its 16 anchor windows is
uncorrupted, and `P(some W_j window clean)` is this event's probability. For
`L >= 31` the 31 positions `p-15..p+15` are distinct; a corruption at
distance `d != 0` from `p` kills the offsets `[-j <= d <= 15-j]`, so with
`a` (resp. `b`) the nearest corrupted distance on the right (resp. left),
in `{1,...,15}` or the sentinel `16`, the surviving offsets are
`[16-a, b-1]` and the event is `a+b >= 17`. With
`Pr[a = d] = (19/20)^(d-1)/20` for `d <= 15` and `Pr[a = 16] = (19/20)^15`,
the exact sum is `(19/20) sum_{a+b >= 17} Pr[a] Pr[b] = p_loc`. For
`17 <= L <= 30` the windows wrap; the exact inclusion-exclusion over the 16
windows, `P(union) = sum_{J != empty} (-1)^(|J|+1) (19/20)^min(L, 16+span(J))`,
gives the same fraction `p_loc` for every such `L` (checked exactly in the
verifier, `[A]`). `p_loc >= 3/4`. `[]`

**Lemma 3.6 (consensus tail; proved here).** *With `n' >= n/2` located reads,
the probability that the per-position majority errs at some position is at
most*

```
L exp(-(81/200) n') <= L exp(-(81/100) L (u+2)) <= 2^{-(u+3)}
```

*for `L >= 17`, `u >= 3`, `n >= 4L(u+2)`.*

*Proof.* The located event is decreasing in the corruption set, so by FKG a
located read errs at any fixed position with probability at most `1/20`
(and the reads are iid given location). Hoeffding at `n'` copies:
`exp(-2 n' (1/2 - 1/20)^2) = exp(-(81/200) n')`; union over the `L`
positions. Then `(81/100)L(u+2) >= (u+3) ln 2 + ln L` (suffices:
`(81/100)L(u+2) >= 0.7(u+3) + ln L`; exact boundary check at `L = 17, u = 3`
and monotonicity, `[K]`). `[]`

**Theorem A (`ANCHOR` on `H_SING16`; proved here).** *At the slice `B = L`,
with `N_q = 4L(u+2)` (`u >= 3`), so `N_q <= c_q N*` with `c_q = 6 x 10^8` by
(I-YARD), `ANCHOR` is `(P-complete)` on `H_SING16` for `L >= 17`: for every
`S in H_SING16` with `L >= 17` and `n >= N_q` it returns a verified rotation
of `S` with probability at least `1 - 2^-u`, in worst-case `O(nL)` word-RAM
work. For `2 <= L <= 15` the chain check cannot pass (audit repair R-A1),
and `L = 16` is not `(P-complete)` (Remark 3.7).*

*Proof.* Take `n >= 4L(u+2)`, `u >= 3`, `L >= 17`. By Lemma 3.4, `mhat` is
exact on all letters w.h.p., so `c` is a letter of multiplicity 1 (the least
one); if `S` has several letters of multiplicity 1, `c` is one of them and
occurs once. By Lemma 3.3, `Ahat` is `{W_0..W_15}` w.h.p., and the chain
check passes by Lemma 3.1. In each read, a hit of `W_j` at `t` gives
`i = t+j`; since `W_j` occurs in `S` only at `p-j`, the read position `t`
must correspond to `S` position `p-j`, so `i = p + (t - (p-j)) = p + r` where
`r` is the read's rotation: every hit of every read gives the same, correct
`i`. The located reads are iid noisy copies of `S` aligned at `p`. The
failure probability is at most the sum of four terms:

* Lemma 3.4 (multiplicity): `2^{-(u+1)}`;
* Lemma 3.3 (anchor set): `2^{-(u+2)}`;
* located tail, Lemma 3.5: `P[Bin(n, p_loc) < n/2] <= exp(-n D(1/2||p_loc))
  <= exp(-n/7) <= 2^{-(u+3)}` (since `D(1/2||p_loc) >= D(1/2||3/4)
  = (1/2) ln(4/3) >= 1/7` and `n/7 >= (u+3) ln 2`, `[K]`);
* consensus, Lemma 3.6: `2^{-(u+3)}`;

and `2^{-(u+1)}+2^{-(u+2)}+2^{-(u+3)}+2^{-(u+3)} = 2^-u`. The certificate
conditions of step 5 hold for `g = [S]` rotated to `p`. Work is `O(nL)` by
Definition 2.1. `[]`

**Remark 3.7 (`L = 16` is not `(P-complete)`).** *For `S = A^15 C in
H_SING16` the decoder is not `(P-complete)`, for any `u`.* At `L = 16` the
16 windows are the 16 rotations of the read. On the event `Ahat` is the 16
rotations of `S` (probability at least `1 - 2^{-(u+1)}` at
`n >= max(N_q, 315)`, by the `L = 16` case of the same union bounds, checked
exactly), a read is located iff it is a rotation of `S`. Since a rotation of
`S` has exactly one `C` and 15 `A`s, this has probability
`p16 = (19/20)^16 + 15 (19/20)^14/3600
= 13583113658309030057/30720000000000000000 = 0.442158... < 1/2`
(the `C` stays `C` and no `A` changes, or the `C` becomes `A` and exactly one
`A` becomes `C`). Hence, on that event, `P[n' >= n/2] <= exp(-n D(1/2||p16))
<= exp(-n/150)` (`D(1/2||p16) >= 1/150`, `[B]`), and the success probability
is at most
`2^{-(u+1)} + exp(-n/150) <= 2^{-(u+1)} + 2^{-u} < 1 - 2^-u` once
`n >= 105u` and `u >= 3` (`[E]`). So for `n = max(N_q, 105u)` the decoder
fails `(P-complete)` at `L = 16`.

**Theorem A' (slice `(P-sound)` on `H^(16)`; proved here).** *At `B = L`,
for every `L >= 16`, every `S in H^(16)` (not necessarily `SING`) and every
`n >= C_0 N*(L,L,2^-u)` with an absolute `C_0`, `ANCHOR` returns a verified
`g` that is not a rotation of `S` with probability at most `2^-u`.*

*Proof.* If `ANCHOR` accepts, `Ahat` (a set of 16 windows containing the
letter `c_g` of `g`, one at each offset) equals the set of windows of `g`
containing `c_g`, and the consensus equals `g`. Let `m` be the multiplicity
of `c_g` in `S`. Every `w in Ahat` has `count(w) >= n/4`. For `S in H^(16)`
every 16-mer occurs at most once, so for any `w` the windows of `S` at
Hamming distance `1` from `w` are at most `16 m + 3` (those containing
`c_g`, plus three `c_g`-free words). Their mean count is at most
`(16m+3)(19/20)^15/60 n` plus higher-order terms, and the mean of a true
window is `>= (43/100)n`. If `m >= 2`, the `16m >= 32` windows containing
`c_g` (as a multiset) have mean `>= (43/100)n > n/4`; as a set they occupy
the interval of starting positions `[p_min-15, p_max]`, of size
`16 + (p_max-p_min) >= 17 > 16`, so `|Ahat| >= 17` w.h.p., contradicting the
chain check (a bijection onto `0..15` needs exactly `16` values). If `m = 0`, no
window of `S` contains `c_g`, so every `w in Ahat` (which contains `c_g`) is
non-anchor with mean at most `1/20 n` (part (b) of Lemma 3.2), so
`Ahat` is empty w.h.p. and the chain check fails. Hence `m = 1` w.h.p.; all
`w in Ahat` are true windows of `S` around its unique `c_g` (Lemma 3.1).
The 16 windows around `c_g` cover only `31` positions, so they do not by
themselves determine `g` (audit repair R-A5); what determines it is the
consensus: the located reads are aligned noisy copies of `S`, and the
per-position majority over `n' >= n/2` of them is `S` at every position with
probability at least `1 - L exp(-(81/200)(n/2))`. Conditioning on location
cannot increase the per-position error, since the located event is
decreasing in the corruption set (or one uses the crude conditional bound
`(1/20)/(65733/125000) < 1/10`). The error `2^-u` is the sum of the
`O(exp(-c n))` events at `n >= C_0 N*`. `[]`

*Scope.* Theorem A' is a `(P-sound)` statement at the slice restricted to
truths in `H^(16)`; Definition P's clause over all `S in C_506` with
`|S| <= B` is **not** proved for this branch (for `S` outside `H^(16)`, a
repeated window `e` can make a non-anchor `w` exceed the threshold, and the
branch may accept a wrong `g`; the exact obstruction is not analysed here).
Likewise `(P-complete)` is proved at the slice `B = L` only, not for
`B > L` (`h > L`).

## 4. The audited pair `S_U` / `S_U'`: exact A-rich obstructions

Let `L = 2000`, `S_U = T, C, G` at `0, 100, 300`, `S_U'` at `0, 100, 500`,
`A` elsewhere. By (I-PU), both are in `U \ E_16`, are distinct classes and
have equal `D_16`.

**Lemma 4.1 (`S_U, S_U' notin H^(16)`; proved here).** *`A^16` occurs
`1952` times in `S_U` (and in `S_U'`). Hence neither lies in `H^(16)`, and
Theorem A does not apply to them.*

*Proof.* The `A`-runs are `99, 199, 1699` (`S_U`) and `99, 399, 1499`
(`S_U'`); a run of length `r >= 16` contains `r-15` occurrences of `A^16`,
so `84 + 184 + 1684 = 1952` and `84 + 384 + 1484 = 1952`. `[]`

**Lemma 4.2 (anchor counts; proved here, exact values computed).** *In
`S_U`, the expected read count of the true anchor window `W_0 = T A^15` is
`15.534073 n`, and of the non-anchor `T`-window `T A^14 C` it is
`0.280512... n`. Hence at the threshold `n/4` the anchor set contains
non-anchor windows; at a threshold above `0.281n` the 16 true anchors are
isolated by counting, but the localisation of Lemma 4.3 still fails.*

*Proof.* For a 16-mer `w`, `E[count(w)] = n sum_{e in W(S)} (19/20)^{16-d}
(1/60)^d`. In `S_U` the only repeated 16-window is `A^16` (1952 times), so
the dominant terms are `1952 (19/20)^15/60` for `w` at distance 1 from
`A^16` and `1952 (19/20)^14/60^2` at distance 2; the verifier computes the
full exact sums ([E]):
`1908826972335310165069/122880000000000000000 = 15.534073668...` and
`103408286333690108081/368640000000000000000 = 0.280512929...` (the
six-digit `15.534073` and `0.280512` are truncations; the abstract's
`0.280513` is a rounding error). `[]`

**Lemma 4.3 (locator failure; proved here).** *Suppose the 16 true anchor
windows `W_j` are given exactly. Consider the locator that, in a read,
chooses a `T` position maximising the number of matching `W_j` (window at
`i-j` equals `W_j`). On `S_U` it errs with probability `> 7/20`.*

*Proof.* For any `T` position in an `A`-run interior (in particular the true
`T`), a corruption at offset `d != 0` kills exactly the offsets `j` with
`-j <= d <= 15-j` (`T`'s 30 neighbours are all `A` in `S_U`); with `a` the
nearest corrupted distance on the right and `b` on the left (sentinel `16`),
the match count is
`max(0, min(15, b-1) - max(0, 16-a) + 1)`. The distribution is computed
exactly by a DP over the `2^16` masks of killed offsets with corruption
probability `1/20` (audit repair R-A6: the first version maximised the
positive offset instead of taking the nearest one, which overcounted for
right-hand corruptions).
Choose `57` interior positions pairwise more than `30` apart and more
than `30` from the true `T` (`floor(69/31)+floor(169/31)+floor(1669/31) =
60`, minus at most `3` near the true `T`). Their corruption neighbourhoods
are disjoint, so their match counts are iid with CDF `F` and independent of
the true `T`'s; with `Z ~ Bin(57, 1/60)` the number of them that are `T`,
the probability that one beats the true count is
`1 - sum_t dist[t] (59/60 + F(t)/60)^{57}`. Adding the event that the true
`T` is itself corrupted (`1/20`), the verifier evaluates the result:
`> 7/20` ([E]; the exact value is `0.354368068...`). `[]`

*Remark.* The failure bound `7/20` already refutes `(P-complete)` for this locator (which
demands success `1 - 2^-u >= 7/8`, i.e. failure `<= 1/8`) at every `u >= 3`
for this locator.

**Theorem B (A-rich obstruction on the audited pair; proved here).** *Let
`S_U`, `S_U'` be as above. Then (i) both lie in `SING \ H^(16)` (`A^16`
occurs `1952` times in each), so `ANCHOR`'s class `H_SING16` does not
contain them; (ii) in `S_U` the `n/4`-threshold anchor set contains
non-anchor windows (the `T`-window `T A^14 C` has mean `0.281n > n/4`),
while the true anchor windows have mean `15.534n`; (iii) even if the 16 true
anchor windows are supplied exactly, the max-match locator of Lemma 4.3 errs
with probability `> 7/20` because a spurious `T` inside an `A`-run
matches every anchor window whose `A`-neighbourhood is uncorrupted, while the
true `T` is only one candidate.*

*Proof.* (i) is Lemma 4.1, (ii) Lemma 4.2, (iii) Lemma 4.3. `[]`

**Lemma 4.4 (marker-gap ratio; proved here).** *Let two singleton marker
letters be at cyclic gap `g`. In one read the true pair contributes with
probability `(19/20)^2`, and the spurious marker pairs number
`(1 + M_1)(1 + M_2)` with `M_i` binomial, spread over `L` gaps, giving
`~L/3600` per gap. The true-gap/single-spurious-gap mean ratio is exactly
`3249L/(L+59)^2`; it exceeds `1` only for `L <= 3129` (`3249/L` is the
leading approximation).*

*Proof.* True pair: `(19/20)^2 = 361/400` per read. Expected marker pairs per
read `(1 + (L-1)/60)^2 = ((L+59)/60)^2`; per gap
`((L+59)/60)^2 / L ~ L/3600`. Ratio
`(361/400) * 3600L/(L+59)^2 = 3249L/(L+59)^2`. `[]`

This is not a lower bound against all decoders; it is an exact count showing
that the marker-gap statistic alone cannot be uniform in `L`.

**Separation check (verified finite, two points).** The fixed-lag count
`M_200[(C,G)]` of a read has mean exactly `328/225 = 1.457777...` on `S_U`
reads and `44/75 = 0.586666...` on `S_U'` reads ([E]; `1.457777` and
`0.586666` are truncations); it is `O(L)` per read to compute.
With `X <= L` per read, `Var <= L E[X]`, so at `n >= 10^7` the two
distributions are separated by Chebyshev with error below `1/8`. This shows
only that the pair is separable by an `O(nL)` statistic that already knows
the lag; it is not a decoder and does not identify the lag.

## 5. What remains for `U \ E_16`

The `SING` part of `U \ E_16` is open. The two methods tried here fail for
one reason: on `A`-rich truths (the witnessed members of `U`), every
marker is surrounded by a long `A`-run, so every local context of the marker
is shared by `Theta(L)` positions, and the correct rotation can only be
fixed by the marker constellation, whose statistics are diluted by the
`Theta(L)` spurious markers per read. The anchor-consensus method of
Theorem A works precisely when no 16-window repeats, which excludes
`S_U` and `S_U'` (Lemma 4.1). A uniform-in-`L`
`O(nL)` method for `A`-rich `SING` is not known; the exact obstructions above
localise the difficulty to the constellation statistics, whose signal ratio
`O(1/L)` (Lemma 4.4) cannot be overcome by sampling.

## 6. Census

The verifier ([B]) enumerates primitive circular classes exactly (Lyndon
words) at small `L`:

* binary, `L = 16, 17, 18`: `4080, 7710, 14532` primitive classes; `SING`
  classes `2, 2, 2`; `H^(16)` classes `4080, 7710, 14526`; `SING ∩ H^(16)`
  classes `2, 2, 0`. So `SING ∩ H^(16)` is nonempty at `L = 16, 17` and the
  smallest binary `SING` classes are `A^{L-1} C` and `A C^{L-1}` up to
  rotation, and at `L = 18` both are outside `H^(16)` because `A^16` repeats
  - consistent with Lemma 4.1's phenomenon.
* ternary, `L = 4..12`: the primitive class counts are
  `18, 48, 116, 312, 810, 2184, 5880, 16104, 44220` with `SING` counts
  `15, 36, 81, 174, 363, 744, 1509, 3042, 6111`.
* the Hamming-1 bound of Lemma 3.2 is checked exhaustively on all binary
  `SING ∩ H^(16)` classes at `L = 16, 17, 18` (64 instances, all `<= 19`).

These are finite counts, evidence only for the general statements.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_anchor.py` (standard library and
`fractions.Fraction`; exact arithmetic; no randomness; `135` recorded
checks):

* [A] `K M = I` exactly at `eps = 1/20`; `alpha^2 > 11/10`; `(19/20)^16 >
  43/100`; `(19/20)^15 > 46/100`.
* [C] the per-distance mean is `A_1 + 1/20 = 0.059753... < 1/16` and the
  16-window overcount `0.175750...` is strictly larger; the Hamming-1 count
  is checked exhaustively on binary `SING ∩ H^(16)` classes at
  `L = 16, 17, 18`.
* [B] the census of Section 6.
* [D] on `S = A^16 C` (`L = 17`): primitivity, `SING`, `H^(16)`, the 16
  distinct anchor windows, the offset property, the chain overlap, and the
  exact location of every one of the 17 rotations.
* [E] `S_U`, `S_U'`: distinct classes, `SING`, not `H^(16)`, equal `D_16`;
  `A^16` counted `1952`; the anchor means `15.534073...` and `0.280512...`;
  the exact match-count DP and the independent-position bound `> 7/20`;
  the lag-200 means
  exact `328/225` and `44/75` and the Chebyshev separation at `n >= 10^7`.
* [F] the Bernstein coefficient `98/365` (`n = 4L(u+2)` gives `(u+4) ln 2`
  for `u >= 3`), Pinsker `D(1/4||11/25) >= 361/5000`, the consensus exponent
  `81/200` at `n/2 = 4000` (`L = 400`, `u = 3`), and
  `N_q = 4L(u+2) <= 6 x 10^8 N*` for `u = 3..59`, `L >= 2`.

The repair-specific exact constants are checked by the second companion
[`verify_506_x10_anchor_fix.py`](verify_506_x10_anchor_fix.py) (standard
library and `Fraction`; exact integer/Fraction arithmetic; no floating
point in any decision or printed value; `82` recorded checks):

* [A] `q^16 > 43/100`; `p0 = A_1 + 1/20 = 4895006685782884121/81920000000000000000`
  and the per-`m` values `A_m + (1/20)^m` with the maximum at `m = 1`
  (`A_2 + 1/400 < p0`, `m >= 3` tail); the `c`-free surplus is exactly
  `(1/20)^m` for `m = 1..4`; the old overcount is `154941066006598241418377/881596846080000000000000 > p0`;
* [A] `p_loc = 2019089894973348173767/2621440000000000000000` exactly for
  every `L = 17..31` (inclusion-exclusion) and `>= 3/4`; at `L = 16`,
  `p_loc = (19/20)^16 = 288441413567621167681/655360000000000000000 < 1/2`;
* [B] the exact rational KL lower bounds `D(1/4||43/100) >= 7/100`,
  `D(1/4||p0) >= 9/50`, `D(1/2||3/4) >= 1/7`, `D(1/2||p16) >= 1/150`
  (three-term `atanh` bounds, no floating point);
* [C] each concentration inequality at the boundary `L = 17`, `u = 3`
  (`n = 340`) with its monotonicity certificate in `L` and `u`, using
  `ln 2 <= 7/10` for every exponential comparison;
* [D] `4(u+2) <= 6(u+ln L)` for `u >= 3`, `L >= 2`;
* [E] the `L = 16` counterexample constants
  (`p16 = 13583113658309030057/30720000000000000000 < 1/2`).

Recorded output 2026-12-14 of the first verifier (long repeated lines
elided):

```
== [A] channel and constants ==
[ok] [A] K M = I at eps=1/20, entry (A,A)
...
[ok] [A] alpha^2 > 11/10
    (19/20)^16 = 220063/500000  (19/20)^15 = 463291/1000000
[ok] [A] (19/20)^16 > 43/100
[ok] [A] (19/20)^15 > 46/100
== [C] per-distance window bound ==
    E[count(w)]/n <= A_1 + 1/20 = 59753/1000000
[ok] [C] non-anchor mean < 1/16 (per-distance counts)
[ok] [C] non-anchor mean < 1/4
[ok] [C] the 16-window overcount is strictly larger
    exhaustive binary instances L=16..18 checked: 64
== [B] census ==
...
    L=16 alphabet=AC: primitive classes=4080, SING=2, H^16=4080, SING cap H^16=2
    L=17 alphabet=AC: primitive classes=7710, SING=2, H^16=7710, SING cap H^16=2
    L=18 alphabet=AC: primitive classes=14532, SING=2, H^16=14526, SING cap H^16=0
== [D] ANCHOR components on a small word ==
[ok] [D] AAAAAAAAAAAAAAAAC primitive
[ok] [D] SING
[ok] [D] H^(16)
[ok] [D] 16 anchor windows are distinct
[ok] [D] anchor j carries c at offset j
[ok] [D] anchor chain overlaps
[ok] [D] rotation 0: located at 16
...
[ok] [D] rotation 16: located at 0
== [E] the audited pair S_U / S_U' (L = 2000) ==
[ok] [E] S_U and S_U' are distinct rotation classes
[ok] [E] both in SING
[ok] [E] neither is in H^(16)
[ok] [E] equal D_16 (the audited collision, re-checked)
[ok] [E] S_U A-runs are 99, 199, 1699
[ok] [E] S_U' A-runs are 99, 399, 1499
[ok] [E] A^16 occurs 1952 times in S_U
[ok] [E] A^16 occurs 1952 times in S_U'
    E[count(true anchor)]/n = 15.534073...  E[count(2-error fake)]/n = 0.280512...  (truncations)
[ok] [E] true anchor mean > 15 n
[ok] [E] 2-error fake mean > n/4 (threshold test cannot isolate)
[ok] [E] match-count distribution normalised
    P(a spurious T beats the true T) >= 5537/15625
[ok] [E] locator fails with probability > 1/4
[ok] [E] locator fails with probability > 7/20
    E[M_200(C,G)]/read under S_U = 1457777/1000000  under S_U' = 293333/500000
[ok] [E] the lag-200 (C,G) mean separates the pair by > 4/5
[ok] [E] Var bound L*mu < 10^6
[ok] [E] at n >= 10^7 the fluctuation 2 sqrt(n L mu) < n/10 < separation/8
== [F] concentration constants ==
    Bernstein exponent coefficient (n/L) = 268493/1000000
[ok] [F] n = 4 L (u+2) at u=3 gives exponent >= (u+4) ln2 (ln2 <= 7/10)
[ok] [F] exponent coefficient in (u+2) exceeds ln2
...
[ok] [F] consensus exponent 81/200 per located read
[ok] [F] at L=400,u=3 the consensus exponent (81/200)(n/2) exceeds u ln2 + ln L
[ok] [F] N_q = 4 L (u+2) <= 6*10^8 N* for u = 3..59, L >= 2

all checks passed (135 recorded checks)
```

Recorded output 2026-12-14 of the fix verifier (the `p_loc(L)` lines
`L = 18..30` and the `m = 3..7` lines are elided):

```
== [A] exact constants ==
[ok] [A] channel q = 19/20, p = 1/20
[ok] [A] q^16 > 43/100 (true anchor mean)
[ok] [A] c-free surplus = (1/20)^m exactly, m = 1
...
    m = 1: A_m = 799006685782884121/81920000000000000000  A_m + (1/20)^m = 4895006685782884121/81920000000000000000
    m = 2: A_m = 799006685782884121/46080000000000000000  A_m + (1/20)^m = 914206685782884121/46080000000000000000
...
[ok] [A] p0 = 4895006685782884121/81920000000000000000
[ok] [A] A_1 = 799006685782884121/81920000000000000000
[ok] [A] A_2 = 799006685782884121/46080000000000000000
[ok] [A] p0 = A_1 + 1/20
[ok] [A] p0 < 1/16 (sharpened non-anchor mean)
[ok] [A] p0 < 1/4
[ok] [A] m = 2 value below m = 1
[ok] [A] m >= 3 tail below p0
[ok] [A] B_m decreasing at m = 3
[ok] [A] B_m decreasing coefficientwise
[ok] [A] A_m <= (60m+16)/60^m for m = 3..9
[ok] [A] old Hamming-1 overcount = 154941066006598241418377/881596846080000000000000
[ok] [A] sharpened mean is strictly smaller than the old overcount
    p_loc(31) = 2019089894973348173767/2621440000000000000000
[ok] [A] the a+b nearest-corruption sum equals p_loc
[ok] [A] p_loc(17) = p_loc(31) exactly
[ok] [A] p_loc(17) >= 3/4
...
[ok] [A] p_loc(31) >= 3/4
[ok] [A] L = 16: p_loc = q^16 = (19/20)^16
[ok] [A] L = 16: p_loc < 1/2
== [B] Chernoff exponent lower bounds ==
...
[ok] [B] D(1/4||43/100) >= 7/100
[ok] [B] D(1/4||p0) >= 9/50
[ok] [B] ln(4/3) >= 2/7
[ok] [B] D(1/2||3/4) >= 1/7
[ok] [B] L = 16 located probability for A^15 C < 1/2
[ok] [B] D(1/2||p16) >= 1/150
== [C] concentration inequalities, boundary L = 17, u = 3 ==
    n = 4 L (u+2) = 340
[ok] [C] multiplicity at u = 3: 1365 u >= 2380
[ok] [C] multiplicity coefficient: 3920 u >= 2555 u
[ok] [C] true anchors at L=17,u=3
[ok] [C] true anchors monotone in u and L
[ok] [C] non-anchor union boundary: 2^87 >= 2^5 * 4 L^2 (u+2)
[ok] [C] non-anchor monotone in u
[ok] [C] non-anchor monotone in L
[ok] [C] located tail at L=17,u=3
[ok] [C] located tail monotone
[ok] [C] consensus boundary: 2^98 >= 2^5 * 17
[ok] [C] consensus monotone in u
[ok] [C] consensus monotone in L
[ok] [C] failure budget 1/2+1/4+1/8+1/8 = 1
== [D] the N* comparison ==
[ok] [D] u >= 4: 4(u+2) <= 6u
[ok] [D] ln 2 >= 1/3 (u = 3: 4*5 <= 6*(3+ln L))
[ok] [D] at u = 3, L >= 2: 4(u+2) <= 6(u+ln L)
== [E] the L = 16 counterexample S = A^15 C ==
[ok] [E] L=16 anchor true part: 2^32 >= 16*2^4
[ok] [E] L=16 anchor non-anchor part: 2^82 >= 16*n*2^4
[ok] [E] located probability = q^16 + 15 q^14/3600
[ok] [E] located probability < 1/2
[ok] [E] n >= 105u makes n/150 >= (7/10)u >= u ln 2
[ok] [E] n >= 105u and n >= N_q is nonempty for u >= 4
[ok] [E] at u = 3 use n = max(N_q, 315) = 320

all checks passed (82 recorded checks)
```

## 8. Limitations and failed approaches

* **No decoder for `U \ E_16`.** Theorem A covers `H_SING16`, which is not
  known to meet `U`. `S_U` and `S_U'` are outside `H^(16)` and are not
  separated by a decoder here (only by the fixed-lag two-point check).
* **A first attempt at a general `SING` decoder by marker voting failed.**
  Sampling one `c`-position per read and voting for `(t, letter)` recovers
  the anchored profile with signal `57/L` against background
  `Theta(1)` from spurious markers; the exact ratios are in Lemma 4.4's
  computation. This is the same `O(1/L)` dilution.
* **The `(P-sound)` clause over all of `C_506`** is not proved for the
  `ANCHOR` branch: for truths with repeated 16-windows the threshold set can
  contain non-anchor windows and the verifier's acceptance is not proved
  sound. Only the `H^(16)` slice is proved.
* **`B > L`** is not treated.
* **`U ∩ H_SING16` nonemptiness** is open; the search at `L = 400` over
  A-rich words with `k* = 16` found only `A_dag` members.

**Audit repairs applied (2026-12-13, branch
`research/506-s50-x10anchoraudit-20261213`).** R-A1: Theorem A is
restricted to `L >= 16` (for `2 <= L <= 15` the chain check cannot pass).
R-A2: the anchor means are the exact fractions of Lemma 4.2. R-A3: the
marker-gap ratio is `3249L/(L+59)^2` and the threshold is `L <= 3129`.
R-A4: the lag-200 means are `328/225` and `44/75`. R-A5: Theorem A' is
completed by the consensus argument, not by the 16 windows around `c_g`.
R-A6: the locator match count takes the nearest corrupted offset on the
right, not the farthest; the mask DP is the definition. R-A7: the Hamming-1
sum is `0.175750...`, not `703/4000`, and the Bernstein coefficient is
`98/365`.

**Theorem-level repairs applied (2026-12-14, branch
`research/506-s50-x10anchorfix-20261213`).** R-A8: step 4 uses a binary
search in the 16 sorted anchor values, so the work is worst-case `O(nL)`.
R-A10: `N_q = 4L(u+2)`; the comparison `N_q <= 6 x 10^8 N*` is re-checked
as `4(u+2) <= 6(u+ln L)`. R-A11: the probability of an uncorrupted anchor window is the exact
`p_loc = 2019089894973348173767/2621440000000000000000 = 0.770221...` for
every `L >= 17` (the audit's mask value; for `17 <= L <= 30` the windows wrap
and it is an exact inclusion-exclusion, and at `L = 16` it is only
`(19/20)^16`), so a read is located with probability at least `p_loc`, and
the binomial tail is bounded by
`exp(-n D(1/2||p_loc)) <= exp(-n/7)`. R-A12: Lemma 3.2 uses per-distance
counts; the non-anchor mean drops from `0.175750...` to
`p0 = 0.059753...`, so the anchor union closes at `L >= 17` with the
original `n/4` threshold. The repaired Theorem A holds for `L >= 17`; the
audit's `L >= 16` is corrected because `L = 16` fails the located step
(Remark 3.7). The independent audit
[x10-anchor-audit-506.md](x10-anchor-audit-506.md) keeps the original FAIL
verdicts and records these repairs in its Section 9.

## 9. Ledger

- **Question.** For #506 milestone 2 at exactly `eps = 1/20`, gap-map leaves
  O4/O5 on the `SING` part of `U \ E_16`: is there an oriented/anchor-based
  worst-case `O(nL)` decoder for isolated markers with slice `(P-sound)`,
  `(P-complete)`, `N_A <= C N*`, separating the audited `S_U`/`S_U'` pair?
- **Result.** Not achieved for `U \ E_16`. Proved: (Theorem A) the
  `ANCHOR` decoder is `(P-complete)` on `SING ∩ H^(16)` at `B = L` for
  `L >= 17` with `N_q = 4L(u+2) <= 6 x 10^8 N*` and `O(nL)` worst case, and
  `(P-sound)` at the slice on `H^(16)`; `L = 16` is not `(P-complete)`
  (Remark 3.7); (Theorem B/Lemmas 4.1-4.3) on the audited pair the
  method is obstructed exactly: `A^16` occurs 1952 times (outside `H^(16)`),
  anchor means 15.534n vs 0.281n, and the max-match locator errs with
  probability `> 7/20`; (Lemma 4.4) marker-gap signal/background ratios
  `3249L/(L+59)^2` are `L`-limited. `S_U` and `S_U'` are separated
  only by the fixed-lag two-point statistic `M_200[(C,G)]` (means
  `328/225` vs `44/75`, Chebyshev at `n >= 10^7`).
- **Epistemic class.** Analytical research note: Theorem A, A', B, Lemmas
  3.1-3.6, 4.1-4.4 are proved here modulo the labelled audited imports;
  exact counts, census, DP and the small-word run are verified finite
  (135 exact checks in the first verifier, 82 in the fix verifier). Not
  Lean-checked, audited with repairs in
  [x10-anchor-audit-506.md](x10-anchor-audit-506.md). Method obstructions
  only; no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the packet read model and scope
  lock; `h = L` for the slice; the audited imports of Section 1.
- **Evidence.** Sections 2-4 and the verifier output of Section 7.
- **Failed approaches.** Marker voting by sampled positions (`O(1/L)`
  dilution); threshold anchor isolation on A-rich words (fakes at `n/4`);
  max-match marker localisation (`> 7/20` failure); pairwise marker-gap
  histograms (`3249L/(L+59)^2`); the 16-window overcount of the anchor mean
  (`0.175750`, too weak for small `L`; per-distance counts are needed);
  `L = 16` for `ANCHOR` (located probability `0.442158... < 1/2`, Remark
  3.7); constructing a `U ∩ H^(16)` witness at `L = 400`
  (a packet search over A-rich words with `k* = 16` found only `A_dag`
  members; scratch computation, not part of the verifier).
- **Recommended next packet.** (a) Independent re-audit of this note after
  R-A8, R-A10-R-A12 (Lemmas 3.1-3.6, Theorems A/A'/B, the exact counts of
  Section 4). (b) Decide
  `U ∩ H^(16)`: either a witness in `U \ E_16` (then Theorem A decodes it) or
  a proof that it is empty. (c) For A-rich `SING`: a constellation
  statistic with an `O(nL)` computation and a proof uniform in `L`, or an
  exact obstruction for the whole constellation family; the
  `3249L/(L+59)^2`
  ratio is the quantitative obstacle. (d) `P \ E_16` slice `(P-sound)` with
  read-local defect-phase information; (e) `T_16 \ E_16` implicit circuit
  scoring.
- **Branch and commit.**
  `research/506-s50-x10anchorfix-20261213`, based on
  `origin/research/506-s50-x10anchoraudit-20261213` (`980ed78e`) with
  `origin/optimal-noisy` merged in; signed commits on the branch - see
  `git log`.
