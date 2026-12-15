# An exact obstruction to located-vote decoders on `S_U^(L) \in U \ E_16`, and what remains for leaf O4 (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **research note; partial and unaudited. It proves an exact
obstruction (option (3) of the packet): on the named class
`S_U^(L) \in U \ E_16` (`L >= 2000`), every decoder in the precisely
defined located-vote family `FV` (Section 2) — any function of the
oracle-located reads, including `ANCHOR`/`ANCHOR-SM` consensus with
perfect anchor identification — fails `(P-complete)` at every fixed
gate multiple `n = K L (u+2)`, already at the Theorem S gate
`n = 32L(u+2)`, `u = 3`. It proves no decoder for `U \ E_16`, no bound
on the `R > 1/4` part in general, and no general lower bound; O4 stays
OPEN. Not Lean-checked.** Session 50, 2026-12-15, branch
`research/506-s50-o4decoder-20261215`, based on
`origin/optimal-noisy` (tip `26902811`, which already contains the
shift-mass re-audit merge 192). The parallel O5 vote-bound packet
(`research/506-s50-o5vote-20261215`) is neither duplicated nor
imported.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506; milestone 2: exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed;
`n` iid uniform-start oriented reads of common length `L`; the
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM
`O(nL)` for `n >= 1`, including preprocessing and output). This
packet works in the `X10'` slice `B = L` (`h = L`), `L >= 2000` for
the named class, exactly `eps = 1/20`. No other noise rate is
considered. No merged note is edited except the gap-map progress
entry of Section 6.

Companion exact verifier:
[verify_506_x10_o4_decoder.py](verify_506_x10_o4_decoder.py)
(standard library and `fractions.Fraction` only; exact
integer/`Fraction` arithmetic; no randomness; no floating point in
any decision; 52 recorded checks). No log comparison occurs in this
note.

Labels: **proved here** (argument from the literal read law and the
labelled audited imports), **imported audited** (proved in a named
merged note with an independent audit PASS at that scope), **verified
finite** (exact bounded computation; evidence only for the displayed
instances), **open**, **conjecture** (labelled; none is used).

## 0. Result

The packet asks for a fixed `O(nL)` length-blind branch on
`U cap H_SING16 cap E_16^c` with `(P-complete)` and slice
`(P-sound)` at `C N*`, `B = L`, the hard part being the `R > 1/4`
part of `U \ E_16` (the classes the notes call `S_U`, `S_U'`):
either a sharper joint hit-interval/shift bound making a vote-based
located decoder succeed there, or an exact obstruction for
vote-based located decoders on a named class. This note proves the
obstruction half, for the family `S_U^(L)`. Note that `S_U^(L)` is
not in `H^(16)` (`A^16` occurs `L-48` times, so it is not in
`H_SING16 = SING cap H^(16)`); it lies in the second-stage region
`U cap (H^(16))^c cap E_16^c`, where the `R > 1/4` part of `U \ E_16`
named in the packet (the classes `S_U`, `S_U'`) lives. The first-stage
sub-piece `U cap H_SING16 cap E_16^c` is the `ANCHOR` theorem's home and is
not the class here.

* **Theorem OBS (Section 4).** Let `S_U^(L)` be `T` at `0`, `C` at
  `100`, `G` at `300`, `A` elsewhere (`L >= 2000`); it lies in
  `U cap SING cap E_16^c` (imported audited, (I-PU)). Let `FV` be
  the located-vote family of Definition 2.3: decoders whose output
  is any function (possibly randomised, coins independent of the
  reads) of the oracle-located reads with respect to the true
  anchor windows `{W_j}`, abstaining when there is no located read.
  Then for every `FV` decoder, at `u = 3` and `n = 160L`
  (`= 32L(u+2)`, the Theorem S gate form),
  `Pr[output = [S_U^(L)]] <= Ghat(m)`, `m = floor(L/16)`, where
  `Ghat(125) < 61/100 < 7/8 = 1 - 2^-3` and `Ghat(127) <= 1/2`
  exactly (verifier [B]); by the proved ratio bound `9/10` per
  block count `m`, the bound is `< 7/8` for every `L >= 2000` and
  `<= 1/2` for every `L >= 2032`. Hence no `FV` decoder with gate
  `N_q <= 32L(u+2)` is `(P-complete)` on this class at `u = 3`.
* **Every fixed gate (Corollary 4.2).** For every fixed integer
  `K >= 1`, at gate `n = 5KL` (`u = 3`), every `FV` decoder has
  `Pr[output = [S]] < 7/8` whenever
  `L >= L0(K) := 16*(128 + floor(9K/56))` (explicit; Bernoulli step
  checked in verifier [C]). So no `FV` decoder with gate at most
  `K L(u+2)` is `(P-complete)` on
  `{S_U^(L) : L >= 2000}` at `u = 3`, for any fixed `K`.
* **Mechanism (Section 3).** Spaced blocks: a located read has at
  most one non-special block hit, and the non-special blocks
  (truth window `A^16`) are independent Bernoulli(`p1`) hits given
  the read start, `p1 = (4/15)(19/20)^15` with `1/9 < p1 < 1/8`.
  There are at least `m-3` non-special blocks, so one read is
  located with probability at most `F(m-3) =
  Pr[Bin(m-3, p1) <= 1]`, exponentially small in `L`. The crude
  shift-mass bound `P[located at d] <= r_d` is useless here
  (`R(S_U) = 241.503...` at `L = 2000`, imported (I-AO)); the block
  bound is the joint hit-interval bound the packet asked for, and
  on this class it points the other way: located reads
  asymptotically do not exist at gate sample sizes.
* **Scope.** This is an obstruction for the named family `FV`
  only, on the named class `S_U^(L)`. It is not a general lower
  bound, it does not touch non-located estimators, longer anchor
  windows, `U \ SING`, `B > L`, or the selector composition, and
  it upgrades no leaf: O4 stays **OPEN**.

Relation to the audited record: `ANCHOR` itself already abstains
on `S_U` at `L = 2000` because its chain check fails (two distinct
offset-0 anchor words above threshold; [x10-anchor-su-506.md]
Corollary 2.2, audited). Theorem OBS is stronger in method and
different in scope: it grants the decoder the *perfect* anchor set
`{W_j}` for free and shows the located-vote step itself still
fails, for every `L >= 2000` in the family and at every fixed gate
multiple. It is consistent with Theorem S ((P-complete) on
`H_SM = {R <= 1/4, (S3)}`): `S_U^(L)` has `R` growing linearly
(`R = 241.503...` at `L = 2000`) and lies far outside `H_SM`.

## 1. Setting and imports

Throughout `eps = 1/20`, `K(a,a) = 19/20` and `K(a,b) = 1/60` for
`a != b`, `L >= 2`, `u >= 3` an integer, and `C_506`, `H_10`,
`N*`, Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md)
Sections 1, 1.2, 3.2 (imported audited). At `B = L` every truth
has `h = L`, so `C_506(L) = H_10(L)` is the set of primitive
length-`L` words (I-SPEC), and a read has law
`q_S(y) = (1/L) sum_{x in Z_L} prod_i K(S_{x+i}, y_i)` (uniform
start `x`, independent substitutions given `x`).

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P, Definition V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + audit | imported audited |
| (I-SPEC) | at `h = L`, `C_506(L) = H_10(L)` = primitive words | composition3 Section 1.1 | imported audited |
| (I-YARD) | `10^-8 L(t+ln L) <= N*(L,L,delta)`, `t = log2(1/delta)` | composition3 `X5(3)` | imported audited |
| (I-PU) | `S_U^(L)`, `S_U'^(L)` are distinct classes in `U \ E_16` for every `L >= 2000` (Proposition 4.2, Theorem B) | [x10-pu-remainder-506.md](x10-pu-remainder-506.md) + audit PASS with repairs R-A1--R-A7 | imported audited |
| (I-DEF) | `SING`, `SUPERLIN`, `U`, `E_k`, `H^(k)`, `k*`, `A_dag`, `H_R1`, `NP1-home` | [x10-decoder-half-506.md](x10-decoder-half-506.md) Section 2; [x10-t16-506.md](x10-t16-506.md) Section 2 | imported audited definitions |
| (I-ANCHOR-DEF) | `ANCHOR` steps 1--5; hits and location over the `L` cyclic read windows; located = all hits same origin; consensus = per-position majority of located reads | [x10-anchor-506.md](x10-anchor-506.md) Definition 2.1 | imported audited (definition) |
| (I-AO) | chain rigidity on the multiplicity/anchor events; `R(S_U) = 241.503...` at `L = 2000`; the `S_U` chain clash | [x10-anchor-off-506.md](x10-anchor-off-506.md) Theorem 1, Section 4 + audits; [x10-anchor-su-506.md](x10-anchor-su-506.md) Corollary 2.2 | imported audited |
| (I-SM) | Theorem S: `(P-complete)` on `H_SM` (with `R <= 1/4`) at `N_q = 32L(u+2)` | [x10-shiftmass-506.md](x10-shiftmass-506.md) + [repair](x10-shiftmass-repair-506.md) + [re-audit](x10-shiftmass-reaudit-review-506.md) PASS with repairs | imported audited |

No unaudited statement is used as a premise. The parallel O5
packet is not imported.

**Notation.** For `S in SING`, `c*` is the least letter (order
`A < C < G < T`) of multiplicity `1`, at position `p`;
`W_j = S[p-j .. p-j+15]` (cyclic, `j = 0..15`). A *hit* of a read
`Y` is a pair `(j, t)`, `t in Z_L`, with the cyclic read window
`Y[t..t+15] = W_j`; its *origin* is `t+j`. `Y` is *located* (with
respect to `{W_j}`) if it has at least one hit and all hits have
the same origin; `i0 = p - x` is the true alignment of a read
started at `x`.

## 2. The named class and the located-vote family

**Definition 2.1 (the class).** For `L >= 2000` let
`S_U^(L)` be the length-`L` word with `T` at `0`, `C` at `100`,
`G` at `300`, and `A` elsewhere. By (I-PU) it is primitive, in
`SING subset SUPERLIN`, with `k* >= 16`, not in `NP1-home`,
`A_dag`, `H_V`, `H_ACAG^bal` or `H_R1`, and not in `E_16`; hence
`S_U^(L) \in U \ E_16`, and in `SING`. Its letter multiplicities
are `A : L-3`, `C = G = T = 1`, so the least singleton letter is
`c* = C` at `p = 100`.

**Lemma 2.2 (anchor windows; proved here).** *For
`S = S_U^(L)`, `L >= 2000`, and `j = 0..15`,*
`W_j = S[100-j .. 115-j]` *has `C` at offset `j` and `A` at every
other offset. The 16 windows are pairwise distinct.*

*Proof.* The starts `100-j` range over `[85, 100]`; the covered
positions are `[85, 115]` as integers, hence as residues mod `L`
(`L >= 2000 > 115`, no wrap). This interval contains the marker
`100` and neither `0` nor `300`. So each window contains exactly
the `C` at its offset `j`, and `A` elsewhere. Distinctness is
immediate from the offset of `C`. `[]` (Verifier [D] checks the
literal `L = 2000` instance exhaustively.)

**Definition 2.3 (the family `FV`, located-vote decoders).** Fix
`S \in SING` with anchor windows `{W_j}` as above. The *located
reads* of an input `(Y_1, ..., Y_n)` are the reads that are
located (Section 1 notation), each rotated so its common hit
origin sits at position `0`; write `Lambda` for this multiset of
aligned located reads (`Lambda = empty` if none). An `FV`
decoder is any algorithm (deterministic, or randomised with
coins independent of the reads and of `S`) whose output is either
abstain or a word `g` with `[g] = [S]`-candidate of the form
`F(Lambda, coins)`, where `F` is an arbitrary function and
`F(empty, .) = abstain`. The family is judged, as usual, by
`Pr[F outputs a rotation of S]` over reads and coins.

*Includes:* the consensus step of `ANCHOR` and of `ANCHOR-SM`
given perfect anchor identification (`Ahat = {W_j}`): the
per-position majority word, any located-count gate, any margin
test, any tie-breaking — all are functions of `Lambda`. On the
chain-passing event of (I-AO) a real `ANCHOR` run has
`Ahat = {W_j}` and its located reads are exactly the oracle
ones, so this is the voting step in isolation, with anchor
estimation granted for free.

*Excludes:* decoders using unlocated reads; spectrum/inversion
branches; candidate scorers over all reads (pair/triple
statistics); located voting with anchor windows of length
other than `16` or with anchor sets other than `{W_j}` as the
voting basis; decoders hard-coding the truth. None of these is
claimed obstructed here (Section 5).

## 3. Spaced blocks: located reads are exponentially rare on `S_U^(L)`

Fix `S = S_U^(L)`, `L >= 2000`, `m = floor(L/16)`, and partition
the read positions `Z_L` into blocks
`B_b = [16b, 16b+15]`, `b = 0, ..., m-1` (a remainder of
`< 16` positions is unused). For a read started at `x`, block
`b` has truth window `e_b = S[x+16b .. x+16b+15]` (cyclic in
`S`). Call block `b` *special* (relative to `x`) if `e_b`
contains a marker position (`0`, `100` or `300`), and
*non-special* otherwise; then `e_b = A^16`. A block is *hit* if
its read window `Y[16b..16b+15]` equals some `W_j`.

**Lemma 3.1 (at most three special blocks; proved here).**
*For every start `x`, at most three blocks are special; hence at
least `m-3` blocks are non-special.*

*Proof.* Block `b` is special via marker `mu` iff
`x + 16b \in [\mu-15, \mu]` (cyclic arc of 16 residues). The
starts `s_b = x + 16b`, `b = 0..m-1`, are distinct in `Z_L`
with pairwise differences `16k`, `0 < |k| <= m-1`. A nonzero
such residue has cyclic distance at least `16` from `0`: for
`k > 0` it is `16k \in [16, 16(m-1)] \subset [16, L-16]`
(using `16m <= L`), and for `k < 0` it is `L - 16|k| \in
[16, L-16]`. An arc of 16 consecutive residues has diameter
`15`, so it contains at most one `s_b`. Three markers give at
most three special blocks. `[]` (Verifier [D] checks the worst
case `3` exhaustively over all starts at `L = 2000`.)

**Lemma 3.2 (block hits are independent Bernoulli(`p1`);
proved here).** *Condition on the read start `x`. The hit
indicators of the non-special blocks are independent, each
Bernoulli(`p1`) with*
`p1 = sum_j K(A^16, W_j) = 16 (19/20)^15 (1/60) = (4/15)(19/20)^15`,
*where `1/9 < p1 < 1/8` (exact bounds, verifier [A]).*

*Proof.* Given `x`, read letters at distinct positions are
independent, and blocks are disjoint position sets. A
non-special block has truth window `A^16`; the events
`{window = W_j}` are disjoint (`W_j` distinct, Lemma 2.2) of
probability `K(A^16, W_j) = (19/20)^15 (1/60)` each (Hamming
distance exactly `1`: `W_j` differs from `A^16` only at its `C`
offset). Sum over `j`. `[]`

**Lemma 3.3 (located forces at most one block hit; proved
here).** *If a read `Y` is located (any shift), at most one of
the `m` blocks is hit. In particular at most one non-special
block is hit.*

*Proof.* A hit of block `b` with window `W_j` has origin
`16b + j \in B_b`. Blocks are pairwise disjoint, so hits in two
distinct blocks have distinct origins, contradicting location.
`[]` (Verifier [E] checks this implication exhaustively on a
binary toy; the argument above is the proof.)

**Corollary 3.4 (located probability; proved here).** *For one
read of `S_U^(L)`,*
`P[located] <= F(m-3) := (1-p1)^(m-3) + (m-3) p1 (1-p1)^(m-4) = Pr[Bin(m-3, p1) <= 1]`,
*with `p1` as in Lemma 3.2. The bound is uniform in the read
start.*

*Proof.* Condition on `x`. By Lemma 3.3, located implies at
most one non-special block hit. The non-special count
`N >= m-3` (Lemma 3.1) and the hit indicators are independent
Bernoulli(`p1`) (Lemma 3.2), so
`P[located | x] <= Pr[Bin(N, p1) <= 1] <= Pr[Bin(m-3, p1) <= 1]`,
the last step since `Pr[Bin(N, p) <= 1]` is nonincreasing in
`N` (couple `Bin(N+1, p) = Bin(N, p) + Bernoulli(p)`). Average
over `x`. `[]`

*Remark.* This is the joint hit-interval bound of the packet in
the form that matters on this class: `P[located at d] <= r_d`
(shift-mass Lemma 2.2) is vacuous here (`sum_d r_d = R =
241.503...` at `L = 2000`), while Corollary 3.4 bounds the
*total* located probability, all shifts together, using that
hits in two far-apart blocks cannot share an origin. No
independence beyond conditioning on the start is used.

## 4. Theorem OBS: no located-vote decoder is `(P-complete)` on `S_U^(L)`

**Theorem OBS (proved here modulo (I-PU) for membership).**
*Let `L >= 2000`, `S = S_U^(L)`, `u = 3`, `n = 160L`
(`= 32L(u+2)`). For every `FV` decoder `D` (Definition 2.3),*
`Pr[D outputs a rotation of S] <= Ghat(m) := 160 (16m+15) F(m-3)`,
*`m = floor(L/16)`, `F` as in Corollary 3.4. Exactly
(verifier [B]): `Ghat(125) < 61/100 < 7/8` and
`Ghat(127) <= 1/2`; and `Ghat(m+1)/Ghat(m) <= 9/10` for all
`m >= 125`. Hence the probability is `< 7/8 = 1 - 2^-3` for
every `L >= 2000` and `<= 1/2` for every `L >= 2032`. In
particular no `FV` decoder with gate `N_q <= 32L(u+2)` is
`(P-complete)` on `{S_U^(L) : L >= 2000}` at `u = 3` (then
`n = 32L(u+2)` is in the quantifier `n >= N_q` of (P-complete)).*

*Proof.* If `D` outputs a word, `Lambda` is nonempty
(Definition 2.3), so at least one read is located. By a union
bound over the `n` reads and Corollary 3.4 (uniform in start),
`Pr[output] <= Pr[Lambda nonempty] <= n F(m-3) <=
160 (16m+15) F(m-3) = Ghat(m)`, using `L <= 16m+15`. For the
randomised case, condition on the reads: the conditional
output probability is `0` when `Lambda` is empty, so the same
bound holds after averaging over coins.

It remains to evaluate `Ghat`. Write `N = m-3` and
`F(N) = (1-p1)^(N-1) (1-p1 + N p1)`. Then
`F(N+1)/F(N) = (1-p1) (1-p1+(N+1)p1)/(1-p1+Np1)
= (1-p1) (1 + p1/(1-p1+Np1)) <= (1-p1)(1 + 1/N)`,
since `1-p1+Np1 >= Np1`. Also
`(16(m+1)+15)/(16m+15) = 1 + 16/(16m+15)`. Both factors
decrease in `m` (resp. `N`); at `m = 125`, `N = 122` their
product is `(2031/2015)(1-p1)(123/122) <= 9/10` (exact rational
inequality, verifier [B]). Hence `Ghat(m+1)/Ghat(m) <= 9/10`
for all `m >= 125`, so `Ghat` is decreasing there, with exact
values `Ghat(125) < 61/100` and `Ghat(127) <= 1/2` (verifier
[B]; `m = 125` covers `2000 <= L <= 2015`, `m >= 127` covers
`L >= 2032`). `(P-complete)` at `u = 3` requires success
probability at least `1 - 2^-3 = 7/8` on every truth of the
class at the gate; the displayed bound is strictly below
`7/8` throughout. `[]`

**Corollary 4.2 (every fixed gate multiple; proved here).**
*Fix an integer `K >= 1` and `u = 3`, `n = 5KL` (i.e.
`n = K L (u+2)`). Every `FV` decoder satisfies*
`Pr[output = [S_U^(L)]] < 7/8` *for all*
`L >= L0(K) := 16*(128 + floor(9K/56))`.
*Hence no `FV` decoder with gate
`N_q <= K L (u+2)` for any fixed `K` is `(P-complete)` on
`{S_U^(L) : L >= 2000}` at `u = 3`.* (The quantifier in
`(P-complete)` is `n >= N_q`, so the bound at `n = K L (u+2)`
refutes gates up to that size; a gate larger than the threshold's
`n` is not obstructed by this argument.)

*Proof.* As in Theorem OBS with `160` replaced by `5K`:
`Pr <= 5K (16m+15) F(m-3) = (K/32) Ghat(m)
<= (K/32) Ghat(127) (9/10)^(m-127) <= (K/64) (9/10)^j`,
`j = m-127`, using `Ghat(127) <= 1/2`. Bernoulli's inequality
`(10/9)^j >= 1 + j/9` gives `(9/10)^j <= 1/(1+j/9)`; with
`j = floor(9K/56) + 1 >= 1` one has `1 + j/9 > K/56`, so
`(9/10)^j < 56/K` and the bound is `< (K/64)(56/K) = 7/8`.
`m >= 127 + j = 128 + floor(9K/56)` is implied by
`L >= 16*(128 + floor(9K/56))`. The exact rational checks for
sample `K = 1, 32, 100, 1000, 10000` (Bernoulli instance and
the resulting bound) are verifier [C]; the algebra above is
uniform in `K`. `[]`

*Remarks.* (i) At general exponent `u` the same proof gives
the bound with `K` replaced by `K(u+2)/5`, hence an explicit
`L0(K, u)`; only `u = 3` is needed to refute
`(P-complete)`. (ii) By (I-YARD), gates `n = K L (u+2)` are
exactly the gate form of every located branch in the audited
record (e.g. Theorem S, `K = 32`, with
`32L(u+2) <= 4.4 x 10^9 N*` by the audited yardstick); the
obstruction says the located-vote step cannot be completed by
*any* `FV` decoder at such a gate on this class. No transfer
to gates `C N*` with `C N*` exceeding every fixed multiple of
`L(u+2)` is claimed (that would need an upper bound on `N*`,
which is not imported here). (iii) `ANCHOR-SM`'s located gate
(`n/2` located reads) fails a fortiori on this class, but
Theorem OBS needs no gate: even one located read is absent
with probability `> 1 - Ghat(m)`.

## 5. What remains open on `U \ E_16`

Not reached here, honestly:

* **Other decoders for the `R > 1/4` part.** Theorem OBS
  excludes only `FV` (Section 2). Remaining routes include:
  estimators using unlocated reads (candidate scoring by
  oriented pair/triple statistics over all reads — the orient
  and triple notes supply verifier-side pieces, no estimator);
  spectrum branches at order `> 16` (order `<= 16` is obstructed
  on this very pair by (I-PU)); full-read likelihood methods
  outside the named circuit-list family. None is proved here.
* **Longer anchor windows.** Block geometry changes with window
  length `k` (`p1` becomes `(k/16)`-scaled spacing sums); a
  `k > 16` located-vote analogue is *not* analysed here and is
  not claimed obstructed or completable.
* **`U \ SING`, `U cap (H^(16))^c` beyond `S_U^(L)`, the
  `R > 1/4` truths outside this family, `B > L`, slice
  `(P-sound)` in full, and the selector composition with the
  `P \ E_16` branch:** all untouched. In particular the
  packet's second stage (the same statement on
  `U cap (H^(16))^c`) uses the phrase in its `SING` sense only
  through `S_U^(L)`; no decoder for `(H^(16))^c` is proved.
* **Sharper located bounds on other subclasses:** the block
  argument of Section 3 is a general tool (located implies at
  most one hit block for any spaced partition), but here it is
  evaluated only on `S_U^(L)`. Whether a joint bound enlarges
  `H_SM` beyond `R <= 1/4` on some other explicit subclass is
  open; on `S_U^(L)` it cannot, by Theorem OBS.

Hence O4 stays **OPEN** as a leaf: this packet closes the
located-vote route on one named family inside `U \ E_16` and
proves no decoder anywhere on `U \ E_16`.

## 6. Gap-map update

*Gap-map update made by this packet:* one progress paragraph
under O4 in [m2-gap-map-506.md](m2-gap-map-506.md), before the
"Closes M2 if proved?" line. The O4 label is unchanged (OPEN).

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o4_decoder.py`
(standard library and `fractions.Fraction`; exact arithmetic;
no randomness; no floating point in any decision; 52 recorded
checks):

* [A] `p1 = (4/15)(19/20)^15` exact; `1/9 < p1 < 1/8`.
* [B] `Ghat(125) < 61/100 < 7/8`, `Ghat(127) <= 1/2`, the two
  exact ratio factors `(2031/2015)` and `123/122` with product
  `<= 9/10`, factor monotonicity instances, and
  `Ghat(126) < Ghat(125)`, `Ghat(127) < Ghat(126)` exact.
* [C] Bernoulli instances `(10/9)^j >= 1 + j/9` and
  `(K/32) Ghat(127) (9/10)^j < 7/8` at `K = 1, 32, 100, 1000,
  10000`, with `L0(K) = 16*(127+j)` values.
* [D] literal `L = 2000` geometry: counts, `c* = C` at `100`,
  the 16 anchor windows (Lemma 2.2), `sum_j K(A^16, W_j) = p1`,
  distinctness, and for every start `x` at most `3` special
  blocks with every non-special truth window `A^16`
  (Lemma 3.1 instance; the general proof is in the text).
* [E] deterministic toy (`S = A^11 C` binary, window `4`):
  located implies at most one non-special block hit, and
  located at the true origin implies none; exhaustive over all
  starts and reads (6048 located instances).
* [F] note-text and gap-map status checks.

## 8. Honesty

**Proved here (from the literal read law and the labelled
audited imports):** Lemmas 2.2, 3.1, 3.2, 3.3, Corollary 3.4,
Theorem OBS and Corollary 4.2. The evaluations
`Ghat(125) < 61/100`, `Ghat(127) <= 1/2` and the ratio bound
`9/10` are exact rational computations (verifier [B]) combined
with the proved monotonicity in `m`; they are part of the
proof, not sampling evidence. Membership
`S_U^(L) \in U \ E_16` is imported audited (I-PU), not
re-proved.

**Verified finite (exact, bounded; evidence only for the
displayed instances):** block [D] (the `L = 2000` instance
geometry and the start-by-start special-block count) and
block [E] (the deterministic toy). The Bernoulli instances of
[C] are exact instances of a proved general inequality.

**Imported audited:** the statements of the Section 1 table
at their scopes.

**Open:** every item of Section 5. **This note has not been
independently audited and is not Lean-checked. No leaf is
upgraded; O4 stays OPEN; no general lower bound and no
milestone completion is claimed.**

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`,
  `L >= 400`, gap-map leaf O4: a fixed `O(nL)` length-blind
  branch on `U cap H_SING16 cap E_16^c` with `(P-complete)` and
  slice `(P-sound)` at `C N*` — in particular the `R > 1/4`
  part of `U \ E_16` (`S_U`, `S_U'`): either a sharper joint
  hit-interval/shift bound making a vote-based located decoder
  succeed there, or an exact obstruction for vote-based
  located decoders on a named class.
- **Result.** Option (3), exact, unaudited. Proved: the
  spaced-block joint bound (located forces at most one
  non-special block hit; non-special blocks are independent
  Bernoulli(`p1`), `p1 = (4/15)(19/20)^15`), hence on
  `S_U^(L) \in U \ E_16` (`L >= 2000`, imported audited) one
  read is located with probability at most
  `Pr[Bin(m-3, p1) <= 1]`, `m = floor(L/16)`. Consequently
  every located-vote decoder `FV` (Definition 2.3: any function
  of the oracle-located reads, abstaining on empty; includes
  `ANCHOR`/`ANCHOR-SM` consensus with perfect anchors) outputs
  `[S_U^(L)]` with probability `< 7/8` at `u = 3`, `n = 160L`
  (`<= 1/2` for `L >= 2032`), and `< 7/8` at every fixed gate
  `n = K L (u+2)` for `L >= 16*(128 + floor(9K/56))`. So no
  `FV` decoder is `(P-complete)` on this class at any such
  gate. Not proved: any decoder on `U \ E_16`, the same on
  `U cap (H^(16))^c` beyond this family, the selector
  composition, `U \ SING`, `B > L`, or any general lower
  bound. O4 stays **OPEN**.
- **Epistemic class.** Analytical research note with exact
  finite verification: an exact method obstruction for a
  named decoder family on a named class, modulo audited
  imports; not Lean-checked, not independently audited, no
  milestone completion, no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock;
  slice `B = L`; `L >= 2000` for the named class; `u = 3` in
  the gate statements (general `u` by the same proof);
  Definition P/V; the imports of Section 1 at their scopes.
- **Evidence.** Sections 2--4;
  `verify_506_x10_o4_decoder.py` (exact checks in blocks
  [A]--[F], including every start `x` at `L = 2000` for the
  special-block count).
- **Failed approaches.** The per-counter plurality refinement
  at counter `0` (invalid: every located read votes `C` at
  counter `0` by the hit-span identity, so counter `0` carries
  no signal; the general bound via `Lambda` nonempty is used
  instead). Bounding `P[located]` by the shift mass
  `sum_d r_d = R` (vacuous on this class, `R = 241.503...`).
  A spaced-block lower bound on `P[located at 0]` for a
  subclass extension (blocks control only spaced windows;
  unaligned spurious hits outside the span are not excluded,
  so no useful lower bound was obtained — the obstruction
  direction, which needs only the implication, is what
  blocks give).
- **Recommended next packet.** An independent audit of this
  note (in particular Lemmas 3.1--3.3, the ratio bound, and
  the `FV` definition's coverage of `ANCHOR` consensus); then
  a non-located estimator for the `R > 1/4` part of
  `U \ E_16` (unlocated-read statistics with an estimator,
  not only a verifier), or a `k > 16` anchor analysis stating
  exactly where the block bound stops.
- **Branch and commit.** `research/506-s50-o4decoder-20261215`,
  based on `origin/optimal-noisy`; signed commits per
  `AGENTS.md`, pushed to `origin` by the ssh URL.
