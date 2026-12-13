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

* **Theorem A (decoder on `SING ∩ H^(16)`; proved here).** The anchor
  windows around the unique letter `c` of a `SING` truth are exactly the 16
  windows containing `c`; on `H^(16)` (16-windows pairwise distinct) they
  occur nowhere else, and any 16-mer containing `c` is at Hamming distance
  `1` from at most `19` true windows. Hence the `n/4`-threshold anchor set is
  exactly those 16 windows, each read is located consistently, and
  rotation-consensus recovers `[S]`. This is `(P-complete)` on
  `H_SING16 = SING ∩ H^(16)` at the slice `B = L` with `N_q = 3L(u+2)` and
  `N_q <= c_q N*` (`c_q = 6 x 10^8`), worst-case `O(nL)` word-RAM, error
  `<= 2^-u`. The branch's `(P-sound)` is proved at the slice on `H^(16)`
  (not on all of `H_10`).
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
  errs with probability `>= 3/10` because a spurious `T` inside an `A`-run
  matches every anchor window while the true `T` matches a random subset.
  So the anchor-count method is not `(P-complete)` on any class containing
  the audited pair.
* **Marker-gap routes are quantitatively obstructed (proved here).** For
  two singleton marker letters the gap vote of the true pair is `O(n)` while
  the spurious pairs fill `L` bins with `Theta(nL)` votes: the
  signal/background ratio is `3249/L`, which is `> 1` only for `L < 3249`.
  This is an exact constant, not a general lower bound; it says that the
  marker-gap statistic alone does not give a uniform-in-`L` decoder.

**The packet's goal (1) is not achieved for `U \ E_16`.** What is proved is
one `O(nL)` decoder on a `SING` sub-slice, exact obstructions explaining why
the audited pair is not covered, and the exact remaining gap. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered. No
Lean, no manuscript change, no milestone completion.

Companion finite verifier:
[`verify_506_x10_anchor.py`](verify_506_x10_anchor.py) (standard library and
`fractions.Fraction` only; exact integer/`Fraction` arithmetic; no
randomness; no floating point in any decision or printed value; 133 recorded
checks). Recorded output is in Section 7.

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
   look each up in `Ahat`. If some window `W_j` starts at `t`, locate the read
   at `i = t + j`. (All hits give the same `i` or the read is skipped; a read
   with no hit is skipped.) Rotate the located read to put `i` at `0`, and add
   its letters to per-position counters. If fewer than `n/2` reads are
   located, abstain.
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

**Lemma 3.1 (anchor uniqueness; proved here).** *Let `S in H_SING16`, let
`c` be its unique letter at position `p`. Then the 16 windows containing `c`
are exactly `W_0..W_15`, they are pairwise distinct, and each occurs exactly
once in `S`.*

*Proof.* The windows containing `p` are those starting at `p-j`,
`j = 0..15`, i.e. `W_j`. They are distinct by `H^(16)`. A window containing
`c` starts at some `t` with `t <= p <= t+15`, i.e. `t = p-j`. Since `c`
occurs only at `p`, no other window contains `c`. `[]`

**Lemma 3.2 (Hamming-1 bound; proved here).** *In the setting of Lemma 3.1,
let `w` be a 16-mer containing `c` that is not one of the `W_j`. Then*

```
sum_{e in Windows(S)} (19/20)^(16-d(e,w)) (1/60)^(d(e,w))
   <= sum_{d=1}^{16} [ 16 (19/20)^(16-d) 60^-d
                       + C(15,d-1) 3^d (19/20)^(16-d) 60^-d ]
   = 703/4000 < 1/4.
```

*Proof.* `K(e_i, w_i)` is `19/20` if equal and `1/60` otherwise, so the
window `e` contributes `(19/20)^(16-d)(1/60)^d`, `d = d(e,w)`. For fixed `d`
count windows `e` at distance `d` from `w`. If `e` contains `c`, it is one of
the 16 `W_j`, giving the first term. If not, then `e` differs from `w` at
`w`'s `c` position, and at `d-1` further positions, with `3^d` letter
choices: `C(15,d-1) 3^d` words, each occurring at most once by Lemma 3.1
(for `c`-free `e`: at most once by `H^(16)`). The sum is evaluated exactly
in the verifier ([C]): `703/4000`. `[]`

**Lemma 3.3 (anchor set; proved here).** *Let `S in H_SING16`, `n >= 1`, and
suppose `c` of step 1 is the unique letter of `S`. Then with probability at
least `1 - exp(-n/100)` (up to the union over the observed 16-mers) the set
`Ahat` of step 2 is exactly `{W_0,...,W_15}`.*

*Proof.* For `w = W_j`: `count(w)` is a sum over the `n` reads of the
indicator that the read window at `p-j` equals `W_j`; its mean is at least
`n (19/20)^16 >= (43/100) n` ([A]) (the other windows contribute
non-negatively). Chernoff with Pinsker
(`D(1/4 || b) >= 2(1/4 - b)^2`): `Pr[count < n/4] <= exp(-n D(1/4 || 43/100))
<= exp(-n/16)` since `2(1/4 - 43/100)^2 = 162/2500 > 1/16`.
For a non-anchor `w` containing `c`: the mean is at most `(9/50)n` by
Lemma 3.2, so `Pr[count >= n/4] <= exp(-n D(1/4 || 0.1757)) <= exp(-n/100)`
(Pinsker at the exact mean bound `0.1757` gives
`2(1/4 - 0.1757)^2 > 1/100`). Union over the at most
`nL` observed values of `w` gives the statement.

**Lemma 3.4 (multiplicity estimate; proved here).** *Let `S` be any circular word of length `L`, and
`n >= 3L(u+2)`. Then with probability at least `1 - 2^-u`, for every letter
`a`, `|mhat_a - m_a| < 1/2`.*

*Proof.* `N_a` is a sum over reads of `X = #a`, with `E X = L/60 +
(14/15) m_a` and `Var X <= L/4`; over `n` reads, Var `<= nL/4` and
`|X - EX| <= L`. Bernstein at deviation `t = 7/15` gives
`Pr[|N_a - E N_a| >= n t] <= 2 exp(-n t^2 / (2(L/4 + Lt/3)))`. The
coefficient is `t^2/(2(1/4+t/3)) = 268493/10^6 > 7/10/(3)` ([F]), so at
`n >= 3L(u+2)` the exponent is at least `(u+2) ln 2 > u ln 2 + ln 4`;
union over the four letters. `[]`

**Theorem A (`ANCHOR` on `H_SING16`; proved here).** *At the slice `B = L`,
with `N_q = 3L(u+2)` (so `N_q <= c_q N*` with `c_q = 6 x 10^8` by
(I-YARD)), `ANCHOR` is `(P-complete)` on `H_SING16`: for every
`S in H_SING16` and `n >= N_q` it returns a verified rotation of `S` with
probability at least `1 - 2^-u`, in worst-case `O(nL)` word-RAM work.*

*Proof.* Take `n >= 3L(u+2)`. By Lemma 3.4, `mhat` is exact on all letters
w.h.p., so `c` is a letter of multiplicity 1 (the least one); hence `c` is
the unique letter of `S` (if `S` has several letters of multiplicity 1, any
of them is unique in the sense that it occurs once). By Lemma 3.3, `Ahat`
is `{W_0..W_15}` w.h.p., and the chain check passes by Lemma 3.1. In each
read, a hit of `W_j` at `t` gives `i = t+j`; since `W_j` occurs in `S` only
at `p-j`, the read position `t` must correspond to `S` position `p-j`, so
`i = p + (t - (p-j)) = p + r` where `r` is the read's rotation: every hit of
every read gives the same, correct `i`. A read is located whenever at least
one of its 16 anchor windows is uncorrupted; the probability of that
event is at least `P(no corruption) + P(exactly one corruption away from p)
= (19/20)^31 + 30 (1/20)(19/20)^30 > 1/2` (a corruption at `p` itself kills
all 16 windows and is excluded), so each read is located with probability
at least `1/2` and `n' >= n/2` w.h.p. The located reads are iid noisy copies of `S` aligned at `p`. At
each position the majority over `n'` copies errs with probability at most
`exp(-2 n' (1/2 - 1/20)^2) = exp(-(81/200) n')` ([F]); union over the `L`
positions and the failure events gives error at most `2^-u` for
`n >= 3L(u+2)` (the exponents are linear in `n/L >= 3(u+2)`; at the
worst point `L = 400`, `u = 3` the consensus exponent is
`(81/200)(n/2) >= 1215` against `u ln 2 + ln L < 9`, and the anchor
exponent `n/100 >= 12` against `u ln 2 + ln L < 9`; the verifier checks the
constants). The certificate
conditions of step 5 hold for `g = [S]` rotated to `p`. Work is `O(nL)` by
Definition 2.1. `[]`

**Theorem A' (slice `(P-sound)` on `H^(16)`; proved here).** *At `B = L`,
for every `S in H^(16)` (not necessarily `SING`) and every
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
window is `>= (43/100)n`. If `m >= 2`, at least `32` windows containing
`c_g` have mean `>= (43/100)n > n/4`, so `|Ahat| >= 32` w.h.p.,
contradicting the chain check (`|Ahat| = 16`). If `m = 0`, every `w in
Ahat` is non-anchor with mean `< n/4` (the `m = 0` case of the same sum), so
`Ahat` is empty w.h.p. and the chain check fails. Hence `m = 1` w.h.p.; all
`w in Ahat` are true windows of `S` around its unique `c_g` (Lemma 3.1),
`g`'s windows at offsets `0..15` from `c_g` equal `S`'s, so `g` is a
rotation of `S`, and the consensus being `g` is then consistent. The error
`2^-u` is the sum of the `O(exp(-c n))` events at `n >= C_0 N*`. `[]`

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
`0.280513 n`. Hence at the threshold `n/4` the anchor set contains
non-anchor windows; at a threshold above `0.281n` the 16 true anchors are
isolated by counting, but the localisation of Lemma 4.3 still fails.*

*Proof.* For a 16-mer `w`, `E[count(w)] = n sum_{e in W(S)} (19/20)^{16-d}
(1/60)^d`. In `S_U` the only repeated 16-window is `A^16` (1952 times), so
the dominant terms are `1952 (19/20)^15/60` for `w` at distance 1 from
`A^16` and `1952 (19/20)^14/60^2` at distance 2; the verifier computes the
full exact sums ([E]): `15534073/10^6` and `4383/15625`. `[]`

**Lemma 4.3 (locator failure; proved here).** *Suppose the 16 true anchor
windows `W_j` are given exactly. Consider the locator that, in a read,
chooses a `T` position maximising the number of matching `W_j` (window at
`i-j` equals `W_j`). On `S_U` it errs with probability at least `3/10`.*

*Proof.* For any `T` position in an `A`-run interior (in particular the true
`T`), the number of matching anchors is `max(0, neg - pos - 1)` where `pos`
is the largest corrupted offset in `1..15` and `neg` the largest in `-15..-1`
(`T`'s 30 neighbours are all `A` in `S_U`). The distribution is computed
exactly by a DP over the 30 positions with corruption probability `1/20`.
Choose `57` interior positions pairwise more than `30` apart and more
than `30` from the true `T` (`floor(69/31)+floor(169/31)+floor(1669/31) =
60`, minus at most `3` near the true `T`). Their corruption neighbourhoods
are disjoint, so their match counts are iid with CDF `F` and independent of
the true `T`'s; with `Z ~ Bin(57, 1/60)` the number of them that are `T`,
the probability that one beats the true count is
`1 - sum_t dist[t] (59/60 + F(t)/60)^{57}`. Adding the event that the true
`T` is itself corrupted (`1/20`), the verifier evaluates the result:
`> 3/10` ([E]). `[]`

*Remark.* The failure bound `3/10` already refutes `(P-complete)` (which
demands success `1 - 2^-u >= 7/8`, i.e. failure `<= 1/8`) at every `u >= 3`
for this locator.

**Theorem B (A-rich obstruction on the audited pair; proved here).** *Let
`S_U`, `S_U'` be as above. Then (i) both lie in `SING \ H^(16)` (`A^16`
occurs `1952` times in each), so `ANCHOR`'s class `H_SING16` does not
contain them; (ii) in `S_U` the `n/4`-threshold anchor set contains
non-anchor windows (the `T`-window `T A^14 C` has mean `0.281n > n/4`),
while the true anchor windows have mean `15.534n`; (iii) even if the 16 true
anchor windows are supplied exactly, the max-match locator of Lemma 4.3 errs
with probability at least `3/10` because a spurious `T` inside an `A`-run
matches every anchor window whose `A`-neighbourhood is uncorrupted, while the
true `T` is only one candidate.*

*Proof.* (i) is Lemma 4.1, (ii) Lemma 4.2, (iii) Lemma 4.3. `[]`

**Lemma 4.4 (marker-gap ratio; proved here).** *Let two singleton marker
letters be at cyclic gap `g`. In one read the true pair contributes with
probability `(19/20)^2`, and the spurious marker pairs number
`(1 + M_1)(1 + M_2)` with `M_i` binomial, spread over `L` gaps, giving
`~L/3600` per gap. The true-gap/single-spurious-gap mean ratio is
`3249/L`; it exceeds `1` only for `L < 3249`.*

*Proof.* True pair: `(19/20)^2 = 361/400` per read. Expected marker pairs per
read `(1 + (L-1)/60)^2 = ((L+59)/60)^2`; per gap
`((L+59)/60)^2 / L ~ L/3600`. Ratio `(361/400) 3600/L = 3249/L`. `[]`

This is not a lower bound against all decoders; it is an exact count showing
that the marker-gap statistic alone cannot be uniform in `L`.

**Separation check (verified finite, two points).** The fixed-lag count
`M_200[(C,G)]` of a read has mean `1.457777` on `S_U` reads and `0.586666` on
`S_U'` reads (exact `Fraction`s, [E]); it is `O(L)` per read to compute.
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
`fractions.Fraction`; exact arithmetic; no randomness; `133` recorded
checks):

* [A] `K M = I` exactly at `eps = 1/20`; `alpha^2 > 11/10`; `(19/20)^16 >
  43/100`; `(19/20)^15 > 46/100`.
* [C] the exact sum of Lemma 3.2 is `703/4000 < 1/4`; the Hamming-1 bound
  is checked exhaustively on binary `SING ∩ H^(16)` classes at
  `L = 16, 17, 18`.
* [B] the census of Section 6.
* [D] on `S = A^16 C` (`L = 17`): primitivity, `SING`, `H^(16)`, the 16
  distinct anchor windows, the offset property, the chain overlap, and the
  exact location of every one of the 17 rotations.
* [E] `S_U`, `S_U'`: distinct classes, `SING`, not `H^(16)`, equal `D_16`;
  `A^16` counted `1952`; the exact anchor means `15.534073` and `0.280513`;
  the exact match-count DP and the independent-position bound `> 3/10`;
  the lag-200 means
  `1.457777` and `0.586666` and the Chebyshev separation at `n >= 10^7`.
* [F] the Bernstein coefficient `268493/10^6` (`n = 3L(u+2)` suffices),
  Pinsker `D(1/4||11/25) >= 361/5000`, the consensus exponent `81/200`, and
  `N_q = 3L(u+2) <= 6 x 10^8 N*`.

Recorded output 2026-12-13 (long repeated lines elided):

```
== [A] channel and constants ==
[ok] [A] K M = I at eps=1/20, entry (A,A)
...
[ok] [A] alpha^2 > 11/10
    (19/20)^16 = 220063/500000  (19/20)^15 = 463291/1000000
[ok] [A] (19/20)^16 > 43/100
[ok] [A] (19/20)^15 > 46/100
== [C] Hamming-1 window bound ==
    E[count(w)]/n <= sum_d [...] = 703/4000
[ok] [C] non-anchor mean < 1/4
[ok] [C] non-anchor mean < 9/50 (margin)
    exhaustive binary instances L=16..18 checked: 64
== [B] census ==
...
    L=15 alphabet=AC: primitive classes=2182, SING=2 (L<16: H^16 vacuous)
    L=16 alphabet=AC: primitive classes=4080, SING=2, H^16=4080, SING cap H^16=2
    L=17 alphabet=AC: primitive classes=7710, SING=2, H^16=7710, SING cap H^16=2
    L=18 alphabet=AC: primitive classes=14532, SING=2, H^16=14526, SING cap H^16=0
    L=12 alphabet=ACG: primitive classes=44220, SING=6111 (L<16: H^16 vacuous)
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
    E[count(true anchor)]/n = 15534073/1000000  E[count(2-error fake)]/n = 4383/15625
[ok] [E] true anchor mean > 15 n
[ok] [E] 2-error fake mean > n/4 (threshold test cannot isolate)
[ok] [E] match-count distribution normalised
    P(a spurious T beats the true T) >= 87869/250000
[ok] [E] locator fails with probability > 1/4
[ok] [E] locator fails with probability > 3/10
    E[M_200(C,G)]/read under S_U = 1457777/1000000  under S_U' = 293333/500000
[ok] [E] the lag-200 (C,G) mean separates the pair by > 4/5
[ok] [E] Var bound L*mu < 10^6
[ok] [E] at n >= 10^7 the fluctuation 2 sqrt(n L mu) < n/10 < separation/8
== [F] concentration constants ==
    Bernstein exponent coefficient (n/L) = 268493/1000000
[ok] [F] n = 3 L (u+2) gives exponent >= (u+2) ln2
    Pinsker lower bound on D(1/4||11/25) = 361/5000
[ok] [F] anchor KL > 7/100
[ok] [F] D(1/4||43/100) >= 1/16 (Pinsker)
[ok] [F] D(1/4||0.1757) >= 1/100 (Pinsker at the exact mean bound)
    P(read located) >= P(no corruption or one outside p) = 65733/125000
[ok] [F] a read is located with probability > 1/2
[ok] [F] consensus exponent 81/200 per located read
[ok] [F] at L=400,u=3 the consensus exponent (81/200)(n/2) exceeds u ln2 + ln L
[ok] [F] N_q = 3 L (u+2) <= 6*10^8 N* at u=3
[ok] [F] same for u = 3..59 (linear in u)

all checks passed (133 recorded checks)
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

## 9. Ledger

- **Question.** For #506 milestone 2 at exactly `eps = 1/20`, gap-map leaves
  O4/O5 on the `SING` part of `U \ E_16`: is there an oriented/anchor-based
  worst-case `O(nL)` decoder for isolated markers with slice `(P-sound)`,
  `(P-complete)`, `N_A <= C N*`, separating the audited `S_U`/`S_U'` pair?
- **Result.** Not achieved for `U \ E_16`. Proved: (Theorem A) the
  `ANCHOR` decoder is `(P-complete)` on `SING ∩ H^(16)` at `B = L` with
  `N_q = 3L(u+2) <= 6 x 10^8 N*` and `O(nL)` worst case, and `(P-sound)` at
  the slice on `H^(16)`; (Theorem B/Lemmas 4.1-4.3) on the audited pair the
  method is obstructed exactly: `A^16` occurs 1952 times (outside `H^(16)`),
  anchor means 15.534n vs 0.281n, and the max-match locator errs with
  probability `> 3/10`; (Lemma 4.4) marker-gap signal/background ratios
  `3249/L` is `L`-limited. `S_U` and `S_U'` are separated
  only by the fixed-lag two-point statistic `M_200[(C,G)]` (means
  `1.457777` vs `0.586666`, Chebyshev at `n >= 10^7`).
- **Epistemic class.** Analytical research note: Theorem A, A', B, Lemmas
  3.1-3.4, 4.1-4.4 are proved here modulo the labelled audited imports;
  exact counts, census, DP and the small-word run are verified finite
  (133 exact checks). Not Lean-checked, not audited. Method obstructions
  only; no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the packet read model and scope
  lock; `h = L` for the slice; the audited imports of Section 1.
- **Evidence.** Sections 2-4 and the verifier output of Section 7.
- **Failed approaches.** Marker voting by sampled positions (`O(1/L)`
  dilution); threshold anchor isolation on A-rich words (fakes at `n/4`);
  max-match marker localisation (`> 3/10` failure); pairwise marker-gap
  histograms (`3249/L`); constructing a `U ∩ H^(16)` witness at `L = 400`
  (a packet search over A-rich words with `k* = 16` found only `A_dag`
  members; scratch computation, not part of the verifier).
- **Recommended next packet.** (a) Independent audit of this note (Lemmas
  3.1-3.4, Theorems A/A'/B, the exact counts of Section 4). (b) Decide
  `U ∩ H^(16)`: either a witness in `U \ E_16` (then Theorem A decodes it) or
  a proof that it is empty. (c) For A-rich `SING`: a constellation
  statistic with an `O(nL)` computation and a proof uniform in `L`, or an
  exact obstruction for the whole constellation family; the `3249/L`
  ratio is the quantitative obstacle. (d) `P \ E_16` slice `(P-sound)` with
  read-local defect-phase information; (e) `T_16 \ E_16` implicit circuit
  scoring.
- **Branch and commit.**
  `research/506-s50-x10anchor-20261213`, based on `origin/optimal-noisy` at
  `b2a1c86c`; signed commits on the branch - see `git log`.
