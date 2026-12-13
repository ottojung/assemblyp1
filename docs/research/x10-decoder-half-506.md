# The `X10'` decoder half at `B = L`: the exact `H_inv` characterisation, an order-16 inversion branch closing `{k* = 15}`, and the exact remainder `T_16` (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note, proved here modulo the labelled audited imports of
Section 1; NOT independently audited; not Lean-checked.** Session 50,
2026-12-13, branch `research/506-s50-x10dec-20261213`, based on
`origin/optimal-noisy` at `f6770e24`, with `origin/optimal-noisy` at
`59dd9363` merged in (signed). This packet delivers the decoder half
of `X10'` as far as the merged record and the new argument below allow:

* **the exact `H_inv` characterisation** `H_inv = H^(14)`, correcting the
  record: the merged and kernel-checked refutation of
  `H_inv = H_10 cap {k* <= 15}` is accepted, and the audit's relation
  `H_inv = (H_10 cap {k* <= 15}) cap Forced` is sharpened to
  `H_inv = {14-windows pairwise distinct}` (the `->` direction is
  kernel-checked, the converse is proved here);
* **a new order-16 inversion branch** `out_inv16`/`check_inv16`, proved
  here to be promise-certified on the whole level-15 class
  `H^(15) = {S in H_10 : the L cyclic 15-windows are pairwise distinct}`,
  with `c = C_0 = 10^18`, worst-case `O(nL)`, and slice `(P-sound)`. Since
  `H^(15) = {k* <= 15}`, this closes the `{k* = 15}` remainder exactly;
* **the exact decoder-half map**: after the new branch, the only part of
  `RES \ H_R1` not decoded at `O(nL)` is
  `T_16 = {S in RES \ H_R1 : k* >= 16}` (Section 5), for which the merged
  obstruction notes give exact blindness results and no decoder.

**No full `O(nL)` decoder on all of `H_10` is proved.** The remainder
`H_10 \ VC'` of Section 5 is nonempty and is stated exactly. No milestone
completion and no general lower bound is claimed. Exactly `eps = 1/20`
symmetric substitution; no other noise rate is considered. No Lean, no
manuscript change.

Companion finite verifier:
[`verify_506_x10_decoder_half.py`](verify_506_x10_decoder_half.py)
(standard library only; exact integer and `Fraction` arithmetic; no
randomness; no floating point in any decision; about one minute). Recorded
output is in Section 8.

Labels: **proved here** (argument in this note from imported statements),
**imported audited** (proved in a named note with an independent audit
PASS, at that scope), **verified finite** (exact bounded computation;
evidence only), **open**, **conjecture** (labelled), **refuted** (named
counterexample or kernel-checked negation).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`M = K^{-1}` (`M(a,a) = 59/56`, `M(a,b) = -1/56`), `alpha = 59/56`,
`L >= 2`, `u >= 3` an integer, `b = ceil(log2 L)`, and `C_506`, `H_10`,
`N*`, Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2,
3.2 (imported audited). `[S]` is the rotation class of the circular word
`S`. A word is read cyclically; `A^k` means the literal word of `k` copies
of the letter `A`, never a set or a type.

For `k >= 9` put `H^(k) = {S in H_10 : the L cyclic k-windows of S are
pairwise distinct}` and `k*(S) = min{k >= 9 : S in H^(k)}` (the minimum
exists because the `L`-windows of a primitive word are its rotations).
`H^(k)` is monotone in `k`.

### 0.1 The corrected `H_inv`

`H_inv` is the home class of the order-15 inversion branch of
[x10-k14-506.md](x10-k14-506.md): `S in H_inv` iff `S in H_10`, the
`14 -> 15` successor map is forced, and it is a single `L`-cycle
(`AssemblyP1/X10K14Inversion.lean`, `HInv`).

- **Theorem H14 (proved here; the `->` direction is kernel-checked).**
  For every `L >= 14` and every word `S` of length `L`,

  ```
  S in H_inv  <=>  the L cyclic 14-windows of S are pairwise distinct
              <=>  S in H^(14).
  ```

  The `->` direction is the Lean theorem `hInv_imp_windows14Distinct`
  (kernel-checked). The converse is proved in Section 3. Hence
  `H_inv -> k* <= 14` (sharpening the recorded `k* <= 15`), and
  `H_inv` is *not* the level-15 class.
- **Consequences (proved here).** `H_inv cap {k* >= 14} = {k* = 14}`;
  `H^(15) \ H_inv = {k* = 15}`; `H_inv cap T_16 = empty`. The k14 note's
  equality `H_inv = H_10 cap {k* <= 15}` is **refuted** (kernel-checked
  counterexample `0^15 1` at `L = 16`, 128 binary counterexamples at
  `L = 16` by the census [C]); the audit's repaired relation
  `H_inv = (H_10 cap {k* <= 15}) cap Forced` is true but not tight,
  because `SingleCycle` already forces distinct `14`-windows.

### 0.2 The order-16 inversion branch

- **Theorem I16 (proved here, unaudited).** Let `L >= 16`. Put
  `T16(u,L) = max( 30000 L(u+24), 3x10^11 / L )` and
  `H^(15) = {S in H_10 : the L cyclic 15-windows of S are pairwise
  distinct} = {k* <= 15}`. The branch `out_inv16` of Section 4 is
  length-blind, `B`-blind, worst-case `O(nL)` word-RAM for `n >= 1`, and
  promise-certified with
  `N_q(B,L,u) = T16(u,L) <= 10^18 N*(B,L,2^-u)` uniformly in `B >= L`,
  **`c_q = 10^18`, `C_0 = 10^18`**, for **(P-complete) on `H^(15)`** and
  **(P-sound) on the slice `B = L`**.
- **Coverage (proved here).** `RES \ H_R1` is partitioned into the part with
  `k* <= 15`, decoded by `out16` (`k* <= 13`), `out_inv` (`k* = 14`) and
  `out_inv16` (`k* = 15`), and `T_16`.
- **Composed slice selector (proved here from Proposition X3').** Over the
  five branches `{V, ACAG, ANCHOR, out12, out_inv16}` at `L >= 400`, with
  `k = 5`, `s = 3`, `u = t+3`, the selector constant is
  **`C_slice = 25 x 10^18 = 2.5 x 10^19`**.

### 0.3 The exact decoder-half map at `B = L`, `L >= 400`

With the definitions of Section 2, the slice-verified cover is

```
VC'(L) = (H_V u H_ACAG^bal) u A_dag(L) u H_R1(L) u H^(15)(L),
```

and, using `H^(15) = {k* <= 15}` and the old three-piece decomposition,

```
H_10 \ VC' =  T_16
            u ( {k* >= 16} cap (NP1-home \ [(H_V u H_ACAG^bal) u A_dag u H_R1]) )
            u ( {k* >= 16} cap (SUPERLIN \ [(H_V u H_ACAG^bal) u A_dag u H_R1]) )
```

(a disjoint union; the boolean identity is checked exhaustively in verifier
[E]). The first piece is the target `T_16`; the second still has the folding
branch `(P-complete)` (imported audited) but no slice `(P-sound)`; the third
has pair decoders only at `O(nL log L)` (or `O(nL log L + L^9)` for
`REFL`) and no `O(nL)` certificate. `H_10 \ VC'` is nonempty: the census
[D] at `L = 17` exhibits `272` binary words with `k* >= 16` (outside the
`H^(15)` cover), and `T_16` itself is nonempty by the imported four-marker
family of the k16 note (modulo the recorded `REFL` reading).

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
`X10'` slice `h = L` for soundness, as every audited predecessor does;
`(P-complete)` is at truths of length `L` for every bound `B >= L` in the
sense of Definition P.

### 1.1 Imports used in proofs

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-P) | Definition P, Definition V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + [audit](composition3-audit-506.md) | imported audited |
| (I-YARD) | `N*` monotone in `B`; `10^-8 L(t+lnL) <= N*(L,L,delta) <= 15000 L(t+lnL)`; exponent shift `N*(B,L,2^{-(u+1)}) <= 5 N*(B,L,2^-u)` | composition3 `X5`(1)(3), `X2'(c)` | imported audited |
| (I-FE) | window counting, separable inverse channel `M = K^{-1}`, Bernstein at deviation `1/(2L)`, union bound; general-`k` variance lemma `Var(T_c) <= k^2 alpha^{2k}/L` | [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) Theorem A1 + [audit](linear-time-full-read-decoder-audit-506.md) A1-A3 PASS | imported audited; the `k = 16` instance is re-derived in Lemma 4.1 |
| (I-R1) | `R1` implies `k`-mer rigidity; `R1` decidable from the spectrum in `O(L)` | [full-read-dispatch-506.md](full-read-dispatch-506.md) Theorem A + [audit](full-read-dispatch-audit-506.md) Section 2.1 PASS with a stated proof repair | imported audited |
| (I-DEF) | `H_10`, `COVER_anchor`, `SUPERLIN`, `RES`, `A_dag`, `H_V`, `H_ACAG^bal`, `H_R1`, `R1mult`, `G9(D)`, `NP1-home` | [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Sections 2, 5.2 + [reaudit](full-read-bl-anchor-reaudit-506.md) PASS; [x10-decoder-506.md](x10-decoder-506.md) Section 2 | imported audited definitions |
| (I-SPEC) | at `h = L` the own-length fibre is automatic; `C_506(L) = H_10(L)` = the primitive length-`L` words | composition3 Section 1.1; x10-wholeread Lemma 2.1 | imported audited |
| (I-SHORT) | `SHORT` tag 10 branch `(P-complete)` on `H_10` at `L < 400`, `c_q = 2^4140`, `C_0 = 2^4096` | [short-read-shared-verify-506.md](short-read-shared-verify-506.md) Thms 2.4-2.6 + audit PASS with repairs | imported audited |
| (I-VACAG) | `V` (tag 9), `ACAG` (tag 7): slice `(P-complete)`/`(P-sound)` on `H_V`, `H_ACAG^bal`; `c_q, C_0,q <= 2.4x10^12`; composed `C_BL = 3x10^14` | [shared-verify-composition-506.md](shared-verify-composition-506.md) Secs. 3.1, 4.5 + audit | imported audited |
| (I-ANCH) | anchor branch (tag 11) `(P-complete)` on `A_dag`, slice `(P-sound)` (Cor. V.1); `c = 3x10^12`, `C_0 = 3x10^13` | [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Thms A, V + reaudit PASS | imported audited |
| (I-R12) | `out12` on `H_R1`: `c = C_0 = 3x10^12` | [x10-decoder-506.md](x10-decoder-506.md) Theorems R12-C, R12-S (audited PASS R-1..R-4) | imported audited |
| (I-R13) | `out13` on `H_T`: `c = C_0 = 3x10^12` | [x10-res-506.md](x10-res-506.md) Theorems R13-C, R13-S (audited PASS F1-F15) | imported audited |
| (I-R14) | `out14` on `H_2`: `c = C_0 = 3x10^12` | [x10-resrep-506.md](x10-resrep-506.md) Theorems A14, S14 (audited PASS R1-R8) | imported audited |
| (I-R16) | `out16` on `H_13`: `c = C_0 = 6x10^12` | [x10-r11-506.md](x10-r11-506.md) Theorems A16, S16 (audited PASS R-A..R-E) | imported audited |
| (I-INV) | `out_inv` on `H_inv`: `c = C_0 = 10^18`, `T_inv = max(9000 L(u+22), 10^11/L)` | [x10-k14-506.md](x10-k14-506.md) Theorem I (audited PASS with repairs) | imported audited; its `H_inv` equality is refuted and is not used |
| (I-K16) | bounded-order oriented spectrum blindness on the four-marker family in `T_16` | [x10-k16-506.md](x10-k16-506.md) Theorem B (audited PASS R-1..R-11) | imported audited at its scope |
| (I-NP) | `(P-complete)` on `NP1-home = H_q`: `N_q = 3150 L(u+ln L)`, `c_q = 3.15x10^11`, `O(nL)`, `L >= 2000` | [near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) Theorem 2.1 + [audit](near-periodic-open-pieces-audit-506.md) PASS with repairs | imported audited |
| (I-EUL) | `E_15` Eulerian-uniqueness branch, conditional on the open `(H_conn)` | [x10-euler-506.md](x10-euler-506.md) Theorems U, E | **conditional on `(H_conn)`**; not counted as a decoder |

Context only, **not** used as a premise: [x10-np1-506.md](x10-np1-506.md)
(audited; its certified spectrum obstruction and the open `(P-sound)` of
`NP1-home \ VC`), [x10-euler-506.md](x10-euler-506.md) (its `H_inv` import
row is stale, see Section 7.2), [x10-k16-506.md](x10-k16-506.md) (audited
obstructions), [x10-k14-audit-506.md](x10-k14-audit-506.md) and
[lean-506-k14-inversion-audit-506.md](lean-506-k14-inversion-audit-506.md)
(the `H_inv` review), [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md)
and the guard status updates (full `B > L` soundness; not used here).

## 2. Definitions of the cover and the remainder

For `L >= 400` (the range of `RES`; `A_dag` is defined for
`400 <= L <= 4^9`) and `S in H_10`:

* `H_V = ((H) cap R1 cap {L >= 100}) u {L <= 9}`;
  `H_ACAG^bal = {A^s C^{m2} A^t G^{m4} : all blocks >= ceil(L/8)}`
  (`L >= 1600`);
* `A_dag(L)`: primitive words with a cyclic `9`-mer `a` occurring exactly
  once and total false-match weight `W(a) = sum_{w != a} 60^{-d(w,a)} <= 1/20`
  over the `L` cyclic `9`-windows (`d` = Hamming distance);
* `H_R1(L)`: `R1mult(G9(D_9(S)))` (every `8`-mer vertex has total non-loop
  out-edge multiplicity at most `1`);
* `COVER_anchor = (H_V u H_ACAG^bal) u NP1-home`;
  `SUPERLIN = SING u C2odd u C3neq u REFL` (`SING` = some letter has
  multiplicity `1`); `RES = H_10 \ [COVER_anchor u SUPERLIN u A_dag]`;
* `NP1-home(L)` (`L >= 2000`): `S_x = V_{x mod p}` off at most one position,
  `V` of minimal cyclic period `p`, `p | L`, `2p <= L`,
  `p <= H_max = sqrt(L/ln L)`;
* `T_16 = {S in RES \ H_R1 : k*(S) >= 16}`.

All of these are the imported audited definitions (I-DEF), (I-NP); no new
model is introduced.

## 3. The corrected `H_inv` characterisation

**Lemma 3.1 (proved here; `->` kernel-checked).** For `L >= 14` and any
word `S` of length `L`, `S in H_inv` iff the `L` cyclic `14`-windows of `S`
are pairwise distinct.

*Proof.* (`->`) This is `hInv_imp_windows14Distinct`
(`AssemblyP1/X10K14Inversion.lean`), kernel-checked: `SingleCycle` is a
bijection `Fin L -> {e : D_14(S)_e > 0}`, so the support has exactly `L`
elements; the `L` cyclic `14`-windows of `S` lie in that support and cover
it, hence are all distinct.

(`<-`) Suppose the `L` cyclic `14`-windows are distinct. Then the support of
`D_14(S)` has exactly `L` elements and every `14`-mer in it occurs exactly
once. Forcedness: for an occurring `e`, the successor letter of its unique
occurrence is positive, and any positive `z` (i.e. `D_15(e z) > 0`) comes
from an occurrence of `e` followed by `z`; there is only one occurrence, so
there is exactly one such `z` and `|succSet(e)| = 1`. Single cycle: the
induced successor map sends the window at position `i` to the window at
position `i+1`; starting at position `0`, the `L` iterates are the `L`
distinct windows, so the map is a single `L`-cycle. Hence `H_inv` holds
(`H_10` is also automatic: if `S` had a proper cyclic period `d`, then the
`14`-windows at `i` and `i+d` would be equal, so distinctness already forces
primitivity). `[]`

**Remark 3.2.** At `L = 14` or `15`, `H_inv = H_10` (all `14`-windows of a
primitive word are distinct). The k14 branch abstains at `L = 14` and runs
at `L = 15` (Section 4.2 of the k14 note); `SHORT` covers `L < 400` in any
case.

**Corollary 3.3 (proved here).** For `L >= 14`:
`H_inv cap {k* >= 14} = {k* = 14}`, `H^(15) \ H_inv = {k* = 15}`,
`H_inv cap T_16 = empty`. In particular the k14 note's open question
"`H_inv cap R_{>=14}` nonempty at `L >= 400`" is exactly the question
whether `{k* = 14} cap RES \ H_R1` is nonempty.

*Proof.* If `k* = 14`, the `14`-windows are distinct, so `H_inv`; and
`k* >= 14`. Conversely `H_inv` gives `k* <= 14` and `k* >= 14` gives
`k* = 14`. A word of `H^(15)` not in `H_inv` has distinct `15`-windows but
not distinct `14`-windows, so `k* = 15`; conversely `k* = 15` is in
`H^(15)` and not `H^(14) = H_inv`. Finally `T_16` has `k* >= 16 > 14`. `[]`

**Remark 3.4 (the length-54 witness).** The literal word of the k14 note
Remark 4.2a has `k* = 14`, lies in `H_inv`, fails `R1mult`, and every one
of its `41` unique `9`-mers has `W <= 1/20` (verifier [G]); hence it would lie
in `A_dag` wherever `A_dag` is defined (`L >= 400`), which is why its `RES`
membership was withdrawn. It is a witness in `H_inv cap {k* = 14} cap
(H_10 \ H_R1)`, not in `R_{>=14}`.

## 4. The order-16 inversion branch

### 4.1 Inversion at order 16

**Lemma 4.1 (proved here; the general-`k` argument of (I-FE) Section 4.1
instantiated at `k = 16`).** Let `S` be a word of length `L >= 16`, `c` a
`16`-mer and `m_c = D_16(S)_c`. For one read `Y ~ q_S` (`|S| = L`) put
`T_c(Y) = (1/L) sum_{x in Z_L} prod_{i=0}^{15} M(c_i, Y_{x+i})`. Then

```
E[T_c] = m_c / L,   |T_c| <= alpha^16,
Var(T_c) <= V_16 / L,   V_16 = 16^2 alpha^32.
```

*Proof.* Identical to the k14 note Lemma 4.1 with `k = 15` replaced by
`k = 16`: `sum_a M(c,a) K(s,a) = (MK)_{c,s} = delta_{c,s}` gives the mean;
`|M| <= alpha` gives the sup bound; the `x`-summands are uncorrelated unless
the coordinate intervals `{x,...,x+15}` and `{x',...,x'+15}` meet, which
happens for at most `16^2` differences, and Cauchy-Schwarz bounds each
covariance by `alpha^32`; `Var(T | start) = L^{-2} sum_{x,x'} Cov`. `k <= L`
is used so that the `16` coordinates of a window are `16` distinct cyclic
positions. `[]`

### 4.2 The branch and the verifier

**Branch `out_inv16(u)`.** Input `n`, `L`, reads `Y_1..Y_n`, integer
`u >= 3`. It knows neither `h` nor `B`.

1. If `L < 16` or `n < T16(u,L)`: abstain.
2. Whole-read cyclic `16`-mer counts `N_16` in a direct array indexed by the
   packed base-4 code (`4^16` counters): one rolling-code increment per read
   and cyclic position.
3. Invert: apply the integer matrix `tilde M = 56 M` (entries `59` on the
   diagonal, `-1` off it) along each of the `16` coordinates (`16` passes
   over `4^16` entries), divide by `56^16 n` and round to the nearest
   integer, obtaining `Dhat`. If some `Dhat_c < 0` or `sum_c Dhat_c != L`:
   abstain.
4. Build the `15`-mer margins `Dhat_15(e) := sum_z Dhat_{e z}` and, for
   every `e` with `Dhat_15(e) > 0`, the set `Z(e) := {z : Dhat_{e z} > 0}`.
   If `|Z(e)| != 1` for some `e`: abstain. Let `succ(e) = e[1..15] z`. If
   `succ` is not a single `L`-cycle on `{e : Dhat_15(e) > 0}`: abstain.
5. Traverse the cycle and output `g` (first letters) with certificate
   `C = (tag 18, sparse list of (16-mer, Dhat))` for the positive entries.

**Verifier `check_inv16(g, C)`**, after the shared envelope (I-ENV):

1. Caps first: reject unless `L >= 16`, `|g| = L`, the certificate is a
   sparse list of distinct `16`-mer codes with counts `>= 1`, support
   `<= L`, counts `<= nL`, and every count field `<= nL+n+1`.
2. Reject unless `g` is primitive (prefix-function test) and `D_16(g)`
   equals the certificate multiset.
3. Recompute `N_16` and `Dhat` from the reads exactly as in steps 2-3 of the
   branch; reject unless the certificate expands to `Dhat`.
4. Reject unless the forcedness and single-cycle checks of step 4 pass on
   `Dhat` and `g` is the resulting cycle word.

**Theorem V16 (work; proved here).** `out_inv16` and `check_inv16` are
fixed, deterministic and worst-case `O(nL)` word-RAM on every input
(abstaining in `O(1)` below the gate, `O(nL)` above it).

*Proof.* Step 1 is `O(1)`. Step 2 is `O(nL)` increments. Step 3 is
`16 x 4 x 4^16` integer operations, and `16 x 4 x 4^16 = 2^38 = 274877906944
<= 3x10^11 <= nL` at the gate `n >= 3x10^11/L` (verifier [B]); the division
and rounding are `O(4^16) <= O(nL)` more operations. Steps 4-5 touch the
sparse support (`<= L`) and the cycle (`O(L)`). The verifier repeats the
same work. `[]`

*Space remark.* The word-RAM model charges time, and at the gate
`4^16 <= nL`, so the dense table is inside the `O(nL)` space the input itself
allows. A 64-bit implementation of the `4^16` table needs about `34` GB,
more than the `15` GB of this machine; a streaming or external-memory variant
is an engineering question, not part of the word-RAM claim.

### 4.3 Correctness

**Theorem I16 (proved here, unaudited).** Let `L >= 16`, `u >= 3`,
`T16(u,L) = max(30000 L(u+24), 3x10^11/L)`, and
`H^(15) = {S in H_10 : the L cyclic 15-windows are pairwise distinct}`.
Then `out_inv16` is promise-certified in the sense of Definition P with

```
N_q(B,L,u) = T16(u,L) <= 10^18 N*(B,L,2^-u)   uniformly in B >= L,
c_q = C_0 = 10^18,
```

for **(P-complete) on `H^(15)`** and **(P-sound) on the slice `B = L`**.

*Proof.* Let `E` be the event `Dhat = D_16(S)`.

*Probability of `E`.* By Lemma 4.1, `V_16 = 16^2 alpha^32`, `|T_c| <=
alpha^16`. Bernstein's inequality for the average of `n` iid copies at
deviation `t = 1/(2L)`, with `b = 2 alpha^16` and `sigma^2 <= V_16/L`,
gives per coordinate

```
Pr[|Dhat_c - m_c| >= 1/2] <= Pr[|L mean T_c - m_c| >= 1/2]
   <= 2 exp( - n t^2 / (2 sigma^2 + 2 b t / 3) )
   =  2 exp( - n / (C_B L) ),      C_B = 8 V_16 + (8/3) alpha^16.
```

The union bound over `4^16` coordinates gives
`Pr[E] >= 1 - 2 x 4^16 exp(-n/(C_B L)) >= 1 - 2^-u` for
`n >= C_B L (ln(2 x 4^16) + u ln 2)`; by `ln 2 < 7/10`,
`(u+33) ln 2 <= (7/10)(19/6)(u+24)` for `u >= 3`, and
`30000 >= (133/60) C_B` (exact in verifier [B]), so `n >= 30000 L(u+24)`
suffices.

*(P-complete).* Let `S in H^(15)`. On `E`, `Dhat = D_16(S)`. Every `15`-mer
of `S` occurs exactly once (support of `D_15(S)` has `L` elements), so its
successor is unique and the forcedness check passes; the successor map is
the cyclic order of `S`, a single `L`-cycle because `S` is primitive. The
cycle word is a rotation of `S`, and the certificate is `Dhat`.

*(P-sound).* Fix `S in C_506` with `|S| = L`. On `E`, if the branch
returns `g`, then `D_16(g) = D_16(S)` and `D_15(S)` has a forced successor
map which is a single `L`-cycle. Hence every `15`-mer of `S` occurs exactly
once, `G_15(D_15(S))` is that cycle, and both `S` and `g` are its cycle
word; so `g` is a rotation of `S`. A wrong verified output therefore implies
`E^c`, of probability `<= 2^-u`.

*Scale.* `30000 L(u+24) <= 30000 x 9 L(u+lnL) = 270000 L(u+lnL)
<= 270000 x 10^8 N* = 2.7x10^13 N*` (using `u+24 <= 9(u+lnL)` for `u >= 3`
and `ln L >= 2`), and `3x10^11/L <= 10^18 x 5x10^-8 L <= 10^18 N*` (using
`N* >= 10^-8 L(u+lnL) >= 5x10^-8 L` and `L >= 16`). Hence
`T16 <= 10^18 N*`. `[]`

**Corollary 4.2 (proved here).** For `L >= 16`, every `S in RES \ H_R1`
with `k* <= 15` has a slice-`(P-complete)`/slice-`(P-sound)` `O(nL)` branch:
`out16` if `k* <= 13`, `out_inv` if `k* = 14`, `out_inv16` if `k* = 15`.
At `L = 15`, `H_10 = H_inv` and `out_inv` covers all of `H_10`.

*Proof.* `H^(13) subset H^(14) subset H^(15)`; the branch home classes are
`H^(13)`, `H_inv = H^(14)` and `H^(15)`, and `{k* <= 15}` is exactly
`H^(15)` by monotonicity. `[]`

**Remark 4.3.** The branch `out_inv16` supersedes the nested `out14`,
`out16`, `out_inv` for *coverage*; the earlier branches remain useful as
independent, separately audited decoders with smaller constants on their
home classes. No branch here is used in the new proof except as named
coverage.

## 5. The exact decoder-half map and its (P-sound) treatment

### 5.1 What is decoded, with constants

All rows are at `B = L` for the soundness column; `(P-complete)` is for
every `B >= |S|`.

| Home class | Branch | `c_q` | `C_0` | Status |
|---|---|---|---|---|
| `L < 400`, all `H_10` | `SHORT` tag 10 | `2^4140` | `2^4096` | imported audited |
| `H_V` | `V` tag 9 | `<= 2.4x10^12` | `<= 2.4x10^12` | imported audited |
| `H_ACAG^bal` | `ACAG` tag 7 | `<= 2.4x10^12` | `<= 2.4x10^12` | imported audited |
| `A_dag` (`L <= 4^9`) | `ANCHOR` tag 11 | `3x10^12` | `3x10^13` | imported audited |
| `H_R1` | `out12` tag 12 | `3x10^12` | `3x10^12` | imported audited |
| `H^(10) = H_2` | `out14` | `3x10^12` | `3x10^12` | imported audited |
| `H^(13)` | `out16` | `6x10^12` | `6x10^12` | imported audited |
| `H_inv = H^(14)` | `out_inv` | `10^18` | `10^18` | imported audited |
| `H^(15)` | `out_inv16` | `10^18` | `10^18` | **proved here, unaudited** |
| `E_15` | `out_eu` | `5x10^18` | `5x10^18` | **conditional on `(H_conn)`** |
| `NP1-home` | folding | `3.15x10^11` | **open** | `(P-complete)` audited; slice `(P-sound)` open |

`H^(10) subset H^(13) subset H^(14) subset H^(15)`, so the first rows are
nested for coverage. `H_V` and `H_ACAG^bal` are separate home classes, and
either may meet the `H^(k)` chain.

### 5.2 The slice `(P-sound)` statements, explicitly

For a branch `q` with constant `C_0`, the slice statement is: for every
`L >= 2`, every `u >= 3`, every `S in C_506` with `|S| = L`, and every
`n >= C_0 N*(L,L,2^-u)`, `Pr[out_q returns a verified (g,C) with g not a
rotation of S] <= 2^-u`. The unconditional rows are `SHORT`, `V`, `ACAG`,
`ANCHOR`, `out12`, `out13`, `out14`, `out16`, `out_inv` (all imported
audited) and `out_inv16` (proved here). The folding branch on `NP1-home` has
no slice `(P-sound)` on record. The `E_15` branch's slice `(P-sound)` is
proved only conditionally on `(H_conn)`.

The composed slice selector over `{V, ACAG, ANCHOR, out12, out_inv16}` for
`L >= 400`, with `k = 5`, `s = ceil(log2(k+1)) = 3`, `u = t+3`, has, by
Proposition X3' (imported audited),

```
C_slice = 5^{ceil(s/2)} max_q C_0,q = 25 x 10^18 = 2.5 x 10^19,
error <= (k+1) 2^-u = 6 x 2^{-(t+3)} <= 2^-t,
```

and work `O(knL) = O(nL)`. For `L < 400` the single `SHORT` branch has
`C = 2^4140` (its `N_q`) and covers all of `H_10`. The uniform absolute
constant over all `L` is therefore `C = max(2^4140, 2.5x10^19) = 2^4140`.

Full `(P-sound)` for `B > L` is not re-proved here: it needs the strong
length guard composed with each slice branch, whose current status is
recorded in the guard notes ([full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md)
and the `guard2l` status updates; per the packet the strong guard is
recorded for all `h > L`). This note neither uses nor re-audits that
composition; every soundness statement above is at `B = L`.

### 5.3 The remainder

The boolean identity of Section 0.3 is verified exhaustively in [E]. Its
three pieces are:

1. **`T_16`**: no `O(nL)` decoder is proved. The k16 note gives exact
   bounded-order spectrum blindness on the four-marker family (Theorem B),
   the euler note decodes `E_15 cap T_16` only conditionally on `(H_conn)`,
   and the rest is open.
2. **`{k* >= 16} cap (NP1-home \ ...)`**: folding is `(P-complete)` at
   `c_q = 3.15x10^11` (audited), but the slice `(P-sound)` certificate is
   open (ALIGN/NOBIAS; x10-np1).
3. **`{k* >= 16} cap (SUPERLIN \ ...)`**: no `O(nL)` certificate. The pair
   decoders are `O(nL log L)` for `SING`, `C2odd`, `C3neq`, and
   `O(nL log L + L^9)` for `REFL` (anchor Section 5.1), none `O(nL)`, and
   spectrum+pair is refuted as a complete statistic (reflection mates at
   `L = 15`).

No general word-RAM lower bound is claimed for any piece. `T_16` is
nonempty by the imported four-marker family (modulo the recorded `REFL`
reading), and the census [D] at `L = 17` finds `272` binary words with
`k* >= 16`.

## 6. Obstructions and open statements

* **Bounded-order spectrum blindness on `T_16`** (imported audited, k16
  Theorem B): on the four-marker family `S_m` (`m >= 182`), every branch
  fed by an exact order-`k` spectrum estimate is blind for every fixed `k`.
  In particular no order-`17`, order-`18`, ... inversion branch can cover
  all of `T_16`; the order-`16` branch of Section 4 is the last one that
  closes a level, and it closes exactly `k* <= 15`.
* **Projection blindness** (k16 Theorem A): on a `12`-marker family, every
  statistic of the projection onto `{A,C}` is blind. Narrow class
  restriction, not a general lower bound.
* **`E_15`** (euler note): a decoder for `E_15` exists only conditionally on
  `(H_conn)`. `H_inv = H^(14) subset E_15` (single cycle gives a unique
  Eulerian circuit), so `E_15 cap T_16 = empty` is *not* claimed; the euler
  witness at `L = 428` lies in `E_15 cap {k* >= 16}` modulo its `REFL`
  reading.
* **`T_16 \ E_15`**: open, no decoder.
* **`NP1-home` slice soundness**: open.
* **`SUPERLIN` at `O(nL)`**: open; only superlinear pair decoders.
* **`H_inv cap R_{>=14}` nonemptiness at `L >= 400`**: open, and by
  Corollary 3.3 exactly the question whether `{k* = 14} cap RES \ H_R1` is
  nonempty. The length-54 witness fails `RES` (it would be in `A_dag`), and
  no other witness is known.

## 7. Relation to the merged record

### 7.1 Statements that stand

* k14 Theorem I (the branch and its `(P-complete)`/slice `(P-sound)`) does
  not use the refuted equality; it stands for `H_inv` as defined, which is
  now known to be exactly `H^(14)`.
* The k16 note's `T_16 cap H_inv = empty` stands; with Theorem H14 the
  reason is `k* >= 16 > 14`.
* The euler note's `H_inv subset E_15` stands (single cycle gives unique
  Eulerian circuit); its `E_15 \ H_inv` witness stands (its `15`-windows are
  not distinct, so it is not `H^(14)`).
* The k14 note's `H_inv subset {k* <= 15}` stands but is not sharp:
  `H_inv subset {k* <= 14}`.

### 7.2 Statements to correct (documentation defects)

* [x10-k14-506.md](x10-k14-506.md) Section 4.2, Remark 4.3, Theorem I
  "Equivalently" and the ledger: `H_inv = H_10 cap {k* <= 15}` is
  **refuted** (kernel-checked). The repaired relation
  `H_inv = (H_10 cap {k* <= 15}) cap Forced` is true; the exact statement is
  `H_inv = H_10 cap H^(14)` (Theorem H14).
* [x10-euler-506.md](x10-euler-506.md) import row (I-K14) and Sections 0,
  5.3, 7, 8 still quote the refuted equality. Its conclusions that use only
  the implication or the subset (`S notin H_inv` from non-distinct
  `15`-windows; `H_inv cap T_16 = empty`) remain true, but the equality
  should not be cited.
* [lean-506-k14-inversion-audit-506.md](lean-506-k14-inversion-audit-506.md)
  says "the euler note does not cite `H_inv` (checked by grep)"; the merged
  euler note does cite it (row (I-K14)), so that sentence is stale.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_decoder_half.py` (standard library
and `fractions.Fraction` only; exact integer/`Fraction` arithmetic; no
randomness; no floating point in any decision; about one to two minutes).
`--labels L` prints one line per primitive binary word of length `L` with
its census labels. It checks:

* [A] the exact `ln 2` bracket `(69/100, 7/10)` by the `atanh(1/3)` series
  with geometric tail, and `4 ln 2 > 2`;
* [B] the order-16 constants: `V_16 = 16^2 alpha^32`,
  `C_B = 8 V_16 + (8/3) alpha^16`, the gate `30000 >= (133/60) C_B`, the
  integer inequalities `u+33 <= (19/6)(u+24)` and `u+24 <= 9(u+ln L)`,
  the scale `3x10^11/L <= 10^18 N*`, and `16 x 4 x 4^16 = 2^38 <= 3x10^11`;
* [C]/[D] the exhaustive binary census of primitive words `L = 14..17`:
  `HInv == WindowsDistinct(14)`, `HInv cap {k* >= 14} == {k* = 14}`,
  `{k* >= 16}` disjoint from `HInv` and from the level-15 class, the
  level-15 words not in `HInv` (`128` at `L = 16`), and the order-16 forced
  single-cycle property of every level-15 word;
* [E] the set-algebra identity of Section 0.3 and the old three-piece
  identity on every admissible boolean assignment;
* [F] the selector arithmetic `k = 5`, `s = 3`, `5^2 = 25`,
  `C_slice = 2.5x10^19`, `6 x 2^-(t+3) <= 2^-t`;
* [G] the length-54 witness: `k* = 14`, `HInv`, `R1mult` fails, and every
  unique `9`-mer has `W <= 1/20`.

Recorded output 2026-12-13:

```
[ok] [A] ln2 > 69/100 (exact series)
[ok] [A] ln2 < 7/10 (exact series + geometric tail)
[ok] [A] ln2 > 2/3
[ok] [A] 4 ln2 > 2, so ln L >= 2 for L >= 16
[ok] [B] 30000 >= (133/60) C_B, so T = 30000 L(u+24) suffices: C_B = 1395182163613562295951991853856487841896634130842632099459/128176428603879402532689167928577701605642970486276096 < 1800000/133
[ok] [B] u+33 <= (19/6)(u+24) for every u >= 3
[ok] [B] u+24 <= 9(u+ln L) for u >= 3 and ln L >= 2
[ok] [B] 30000*9 = 270000 <= 10^8 (scale to N*)
[ok] [B] 3*10^11/L <= 10^18 * 5*10^-8 * L for L >= 16
[ok] [B] 16*4*4^16 <= 3*10^11 (inversion work at the gate): 16*4*4^16 = 274877906944
[ok] [B] 4^16 <= 3*10^11 (dense table inside the gate's nL)
[ok] [B] alpha^16 < 59/25: alpha^16 = 21559177407076402401757871041/9354238358105289311446368256

[C/D] exhaustive binary census of primitive words, L = 14..17
  L  prim  k<=13  k=14  k=15  k>=16  lvl15  lvl15-Hinv  HInv  R1  HInv&R1
  14 16254  16254      0      0      0  16254          0 16254 14574   14574
  15 32730  32610    120      0      0  32730          0 32730 28320   28320
  16 65280  64928    224    128      0  65280        128 65152 55840   55808
[ok] [D] L = 16: level-15 but not HInv = 128 (the audit count): got 128
  17 131070 130118    442    238    272 130798        238 130560 107270  107202
[ok] [C] HInv == WindowsDistinct(14) on every primitive binary word L = 14..17
[ok] [C] HInv cap {k* >= 14} == {k* = 14} on the census
[ok] [D] every level-15 word has a forced single 16-successor cycle
[ok] [D] {k* >= 16} is disjoint from HInv and from the level-15 class
[ok] [E] H_10 \ VC' = T_16 u (NP1-home remainder) u (SUPERLIN remainder), and the old three-piece identity, on every admissible boolean assignment
[ok] [F] 2^s >= k+1 for k = 5, s = 3
[ok] [F] 5^ceil(s/2) = 25
[ok] [F] selector constant 25 * 10^18 = 2.5 * 10^19
[ok] [F] (k+1) 2^-(t+3) <= 2^-t for t >= 3
[ok] [F] max branch C_0 = 10^18 (out_inv16), others <= 3*10^13
[ok] [G] length-54 witness: primitive: L = 54
[ok] [G] length-54 witness: k* = 14 (13-windows repeat, 14 distinct)
[ok] [G] length-54 witness: in HInv
[ok] [G] length-54 witness: R1mult fails
[ok] [G] length-54 witness: every unique 9-mer has W <= 1/20 (so it would lie in A_dag wherever A_dag is defined): max W = 13437022464161/403107840000000
all checks passed
```

The census is over binary words only. Every census word is labelled by the
verifier with its `k*`-class (`<=13`, `14`, `15`, `>=16`), membership in
`HInv`, in the level-15 class and in `R1`; the table reports the exact
multiplicities. Since every census length is `< 400`, the decoder actually
scheduled at those lengths is `SHORT` for all of them, and the structural
labels are the finer classification. The census is evidence for the
identities, not their proof: Theorem H14 and Corollary 3.3 are proved for
every word and every `L >= 14` in Section 3, and Theorem I16 is proved for
every `L >= 16` in Section 4.

## 9. Limitations and failed approaches

* **No decoder on `T_16`.** The fixed-order inversion ladder stops at order
  16 by the k16 bounded-order obstruction; going to order 17 or beyond
  cannot cover the obstructed family.
* **`E_15` is conditional.** The `(H_conn)` termination hypothesis is open;
  no part of `E_15` coverage is counted here.
* **No full `B > L` soundness.** All soundness claims are at `B = L`; the
  strong-guard composition is recorded elsewhere and not reused here.
* **Space.** The `4^16` dense table is `O(nL)` entries at the gate but about
  `34` GB at 64 bits, above this machine's memory; the theorem is a
  word-RAM statement.
* **The new branch is unaudited.** An independent audit should check: the
  `k = 16` variance and Bernstein constants, the `4^16` union bound, the
  gate arithmetic, and the (P-sound) propagation argument on arbitrary
  `S in C_506`.
* **`H_inv cap R_{>=14}` nonemptiness** is not resolved; the length-54
  witness is `A_dag`-covered.
* Exactly `eps = 1/20`; no Lean, no manuscript change, no milestone
  completion, no general lower bound.

## 10. Ledger

- **Question.** For #506 milestone 2 at exactly `eps = 1/20`, decoder half of
  `X10'`: which part of `H_10` is already decoded in `O(nL)` with
  `(P-complete)` and `N_A <= C N*` by audited merged results, with the
  corrected `H_inv`, and how much of the remainder can be closed?
- **Result.** (1) `H_inv = H^(14)` exactly (`->` kernel-checked, `<-` proved
  here), so `H_inv cap {k* >= 14} = {k* = 14}` and the k14 branch closes
  exactly the `k* = 14` slice; the level-15 class is strictly larger and the
  `128` words at `L = 16` distinguish them. (2) A new order-16 inversion
  branch closes `H^(15) = {k* <= 15}` with `c = C_0 = 10^18`, `O(nL)`,
  slice `(P-sound)`; hence `RES \ H_R1 \ T_16` is fully decoded by the
  nested ladder. (3) The exact remainder of `H_10` is
  `T_16 u (NP1-home remainder) u (SUPERLIN remainder)` intersected with
  `{k* >= 16}`; the `O(nL)` decoder-half cover has selector constant
  `2.5x10^19` at `L >= 400`. (4) No full decoder on `H_10`.
- **Epistemic class.** Analytical research note: new proofs (Theorem H14
  converse, Theorem I16) are proved here and unaudited; the census is
  verified finite evidence; the imports are audited notes; the `E_15` and
  `(H_conn)` results are conditional and not counted.
- **Assumptions.** Exactly `eps = 1/20`; the packet's read model and scope
  lock; `h = L` for soundness (slice); the audited imports of Section 1;
  the recorded `REFL` and `NP1-home` readings where the merged notes use
  them.
- **Evidence.** Sections 3-5 and the exact verifier output of Section 8
  (`[A]`-`[G]`).
- **Failed approaches.** Extending the inversion ladder past order 16 (k16
  Theorem B); counting `E_15` as a decoder (conditional on `(H_conn)`);
  establishing `H_inv cap R_{>=14}` nonemptiness via the length-54 witness
  (`A_dag`-covered).
- **Recommended next packet.** Either (a) an independent audit of Theorem
  I16 and the `H_inv = H^(14)` converse (Lean formalisation of the converse
  is a short target: `HInv <-> H10 and WindowsDistinct 14`), or (b) the
  `T_16` frontier: `(P-sound)` of `NP1-home` on the slice, and an `O(nL)`
  statistic for `T_16 \ E_15` not of fixed-order spectrum type.
- **Branch and commit.** `research/506-s50-x10dec-20261213`, based on
  `origin/optimal-noisy` at `f6770e24`, merged with `59dd9363`; commits
  `764e3ba9`, `8d7c2c22`, `c90f9ac2` (signed)
  history (`git log`).
