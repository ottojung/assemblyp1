# The anchor branch is not `(P-sound)` for `B > L`: an exact `h = L+1` spectrum collision certifies a length-`L` word (#506)

Status: **research note, new refutation, independently audited** in
`full-read-bl-anchor-soundness-audit-506.md` (`c646f2e`): the witness, the
mixture, admission, tag 11, plurality and the scope all pass. Non-blocking
findings: the exact average false-match weight is `W0 + 9/(401*60^9)`, not
`W0` (margin unaffected); the zero-match discard convention in step 4 is
needed but unstated; "not scheduled for `B > L`" should read "not the
designated covering branch"; `0.65001` should be `0.650002`. The audit also
found that the same witness refutes full `(P-sound)` of the dispatch Euler
tag-8 branch; alignment tag 9 is exposed but unproved either way; blocks tag 7
abstains on it. `(GUARD)` stays open. Earlier status: **research note, new
refutation, not an audit.** Session 49, 2026-12-12,
branch `research/506-s49-anchsound-20261212`, based on `origin/optimal-noisy`
at `208f4e8`. Exactly `epsilon = 1/20` symmetric substitution; no other noise
rate is considered. It refutes the full `(P-sound)` clause of the tag-11
anchor branch of [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) for
`B > L`, for every finite `C_0`, on an explicit class truth of length
`h = L+1`. It does **not** solve milestone 2, does not discharge `X10'`,
does not refute `(P-complete)` on `A_dag` at `h = L`, does not touch the
slice `(P-sound)` (Corollary V.1 there, `h = L`), does not refute the
`O(nL)` work bound, and claims no general lower bound. No Lean, no manuscript
or slide change.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).

Sources read and used, at their audited statements unless flagged:
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) with
[full-read-bl-anchor-audit-506.md](full-read-bl-anchor-audit-506.md) and
[full-read-bl-anchor-reaudit-506.md](full-read-bl-anchor-reaudit-506.md)
(the branch `out_10`, tag 11, Theorem A, Theorem V, Corollary V.1, and the
explicit statement that full `(P-sound)` at `|S| > L` is open);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, `C_506`, `X10'`);
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)
(shared `VERIFY_u`, `STRUCT` core);
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
with [linear-time-full-read-decoder-audit-506.md](linear-time-full-read-decoder-audit-506.md)
(the cyclic `9`-mer front end, Theorem A1);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
(the general `(GUARD)` statement, the refutation of proposed guards, and the
`B = L` versus `B > L` separation problem);
[x9-word-soundness-506.md](x9-word-soundness-506.md) with
[x9-word-soundness-audit-506.md](x9-word-soundness-audit-506.md) and
[long-read-soundness-506.md](long-read-soundness-506.md) with
[long-read-soundness-audit-506.md](long-read-soundness-audit-506.md) (how
`h > L` truths defeat length stages and generators of other `B = L` branches;
the witness style `A^m C`).

Companion finite verifier:
[`verify_506_full_read_bl_anchor_soundness.py`](verify_506_full_read_bl_anchor_soundness.py)
(standard library only; exact `Fraction`/integer arithmetic; no Monte Carlo, no
floating point in any decision). Recorded output is in Section 6.

Labels: **proved** (argument here), **imported** (proved in an audited note
named), **verified finite** (exact bounded computation, evidence only),
**open**, **conjecture** (labelled, unproved).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`t = log2(1/delta) >= 3`, `u >= 3` integer, `L = 400`, `gap = 2891/6000` and
`pT = (19/20)^9`.

Let `S = A^9 C^{392}`, so `|S| = 401 = L+1`, and `S' = A^9 C^{391}`, so
`|S'| = 400 = L`.

- **Theorem 1 (refutation; proved here).** `S in C_506` and `S' in C_506`
  (primitive, singleton own-length `L`-spectrum fibre). For every finite
  `C_0`, with `u = 3` and
  `n = max(ceil(C_0 N*(401,400,1/8)), 10^14)`,
  ```
  Pr[ out_10 returns a tag-11-verified (g,C) with g not a rotation of S ] > 7/8 > 2^-3.
  ```
  The word returned is `g = S' = A^9 C^{391}` (length `L != h`). Hence the
  anchor branch satisfies `(P-sound)` for no finite `C_0`.
- **Mechanism (exact spectrum collision; proved here).** The branch's cyclic
  `9`-mer front end, applied to length-`L` reads of a length-`h` truth, has
  expectation equal to the average of the cyclic `9`-spectra of the `h`
  circularized clean reads. At `S` (`h = L+1`) this average is exactly
  ```
  E[Dhat] = ((L-8) D(S') + 9 D(A^8 C^{L-8}))/(L+1),
  ```
  which rounds to `D(S')` with probability `>= 1 - 1/32` at `n >= 10^14`. The
  eight wrapped windows of each circularized read supply precisely the
  `C^j A^{9-j}` counts that a linear window count would miss, so the recovered
  spectrum, the admitted anchor `A^9`, and the tag-11 payload are those of the
  **length-`L`** truth `S'`. Only the alignment sees the difference, and it
  reconstructs `S'`.
- **What it defeats.** Exactly the full `(P-sound)` clause of the tag-11
  anchor branch `out_10` (the `|S| > L` part), for every finite `C_0`. It does
  not defeat Theorem A's `(P-complete)` on `A_dag` at `h = L`, Corollary V.1
  (the slice `B = L`), the `O(nL)` work bound, or linear time; no lower bound
  is claimed.
- **Repair.** Not proved. A gate is necessary, and no gate that depends only
  on the recovered spectrum can work: the spectrum is literally a valid
  length-`L` spectrum. The aligned-read-count gate provably fails on this
  witness (exact inequality, Section 5.3). The general gate is the open
  `(GUARD)` of [full-read-length-guard-506.md](full-read-length-guard-506.md)
  Section 6. Conditional on `(GUARD)` holding at constants `(C_G, C_0^g)`,
  the guarded branch would be promise-certified on `A_dag` (Section 5.4).
  This is a conditional statement, not a construction.
- **Composition.** Unchanged. The anchor branch was already assessed as
  slice-only and not scheduled for `B > L`; the composition theorem already
  required `(P-sound)` on the full home class and recorded `X10'` as open.
  The refutation removes this branch from the set of possible repairs for
  `B > L`; it changes no constant and no theorem.

## 1. Setting, definitions, and the branch

### 1.1 Read law and `C_506`

`S in C_506(L)` is a primitive circular DNA word of length `h = |S| >= L`
whose own-length `L`-spectrum fibre is a singleton: the multiset of the `h`
length-`L` windows determines `S` up to rotation (composition3 Section 1.1,
quoted). A read is a uniform-start oriented length-`L` window of `S`, each
coordinate passed through `K` independently; `q_S` is the read law.
`N*(B,L,delta)` is the minimax requirement whose comparator knows `B` but not
`h`. The audited yardstick `X5` gives `N* >= 1`, `N* >= c_B B^4 t/L` for
`B > L` (`c_B = 1/52500`) and `10^-8 L(t+ln L) <= N* <= 15000 L(t+ln L)` at
`B = L` (imported).

### 1.2 Definition P and Definition V

As in [composition3-promise-506.md](composition3-promise-506.md) Section 3.2
(audited). A branch `q = (H_q, N_q, out_q)` in worst-case `O(nL)` word-RAM
work, returning `ABSTAIN` or a `VERIFY_u`-verified `(g,C)`, is
*promise-certified* with constants `C_0 >= 1`, `c_q` if

- **(P-complete)** for every `S in H_q`, every `B >= |S|`, every integer
  `u >= 3`, and every `n >= N_q(B,L,u)` with
  `N_q(B,L,u) <= c_q N*(B,L,2^-u)`, `out_q` returns a verified certificate
  for a rotation of `S` with probability at least `1 - 2^-u`;
- **(P-sound)** for every `L >= 2`, every `B >= L`, every `S in C_506` with
  `|S| <= B`, every integer `u >= 3`, and every
  `n >= C_0 N*(B,L,2^-u)`,
  `Pr[ out_q returns a verified (g,C) with g not a rotation of S ] <= 2^-u`.

`H_q` is the promise class. `(P-sound)` quantifies over all truths `<= B`,
including truths outside `H_q`, and is strongest at `B = |S|` (quoted from
composition3). No soundness of `VERIFY_u` is assumed (Definition V); the only
guarantee against a wrong verified output is the branch's `(P-sound)` clause.

### 1.3 The tag-11 anchor branch `out_10`

Quoted from [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Section 3
(Theorem A) and Section 4 (Theorem V):

1. If `n < 14000 L(u+14)`, output `A^L` (abstention).
2. Run the cyclic `9`-mer spectrum front end at exponent `u+1`; on failure
   output `A^L`.
3. Enumerate the unique `9`-mers of the recovered counts, compute
   `W(a) = sum_{w != a} 60^{-d(w,a)}` over the recovered multiset, and let
   `a` be the lexicographically least one with `W(a) <= 1/20` (under the
   standard order `A < C < G < T`); if none, output `A^L`.
4. Per read: exact search of `a` over the `L` linear windows of `Y+Y`; if the
   matches are not all congruent mod `L`, discard the read; else rotate so
   `a` starts at `0`.
5. Per position `j >= 9`: plurality vote over the aligned reads (positions
   `0..8` output `a` directly); fixed tie-break. Output the rotation class.
6. Emit the tag-11 certificate: payload the sparse spectrum `D`, the anchor
   `a`, and the margins `m_j = C_j - max_ell W_{j,ell}`.

`check_ANCHOR` (tag 11) is fixed and deterministic: `L`-cap
`400 <= L <= 4^9`; `D` is the `9`-mer spectrum of `g` (cyclic slide windows);
`a` occurs once in `g` and `W(a) <= 1/20`; and the deterministic recompute from
`(a, Y_1..Y_n)` re-runs steps 4-5, checks the output equals `g`, and checks
every margin `m_j >= n gap/2`.

### 1.4 The cyclic spectrum front end

The front end of [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
Sections 2.1-2.2 treats **each read as circular** and slides the length-`k`
window (`k = min(9,L) = 9` here) over `x in Z_L`, incrementing the count of the
window. With `M` the integer inverse channel (`56 M` has entries `59` on the
diagonal and `-1` off it), it computes
```
Dhat_c = (1/n) sum_y N_y prod_{i=1..9} Mtilde(c_i, y_i) / 56^9,   Mtilde = 56 M,
```
and rounds each `Dhat_c` to the nearest integer. The identity
`sum_y K(a,y) Mtilde(c,y) = 56 [a = c]` is exact (checked in the verifier).
The treatment of reads as circular is where the `h = L` branch assumption
enters the algorithm (the source says so explicitly); for `h > L` the same
deterministic algorithm is simply run on non-circular reads.

## 2. The witness pair and `C_506` membership

### 2.1 The words

Fix `L = 400` and put
```
S  = A^9 C^{L-8}  = A^9 C^392   (h = 401),
S' = A^9 C^{L-9}  = A^9 C^391   (h' = 400 = L).
```

### 2.2 Membership (proved)

**Lemma 2.1.** `S in C_506(L)` and `S' in C_506(L)`.

*Proof.* Both words are primitive: each has exactly one `A`-run and one
`C`-run, and the `A`-set is a single interval of length `9`, invariant under no
nontrivial rotation.

Singleton fibre for `S` (length `h = L+1`): the vertices of the order-`(L-1)`
de Bruijn graph are the `(L-1)`-mers of `S`. Starting in the `A`-run at offset
`s in [0,8]` the `(L-1)`-mer is `A^9 C^{L-10}` (`s = 0`), `A^8 C^{L-9}`
(`s = 1`), and `A^{9-s} C^{L-8} A^{s-2}` (`s = 2..8`); starting in the
`C`-run at offset `r` it is `C^{L-8} A^7` (`r = 0`), `C^{L-9} A^8` (`r = 1`),
and `C^{L-8-r} A^9 C^{r-2}` (`r = 2..L-9`). All `L+1` of them are distinct:
the two families have different first letters (`A` versus `C`), and within
each family the lengths of the leading run identify the offset. Hence every
vertex has in-degree = out-degree = `1`. The graph is a disjoint union of
directed cycles, and the edges of `S` form one closed walk through all edges,
so it is a single cycle and has a unique Euler circuit up to rotation: the
fibre is a singleton. For `S'` (`h = L`) its `L` windows are exactly its `L`
rotations, and primitivity determines the class. The finite verifier
rechecks at `L = 400` that all `(L-1)`-mers are distinct, and enumerates
Euler circuits exhaustively for both words at `L = 10, 11, 12` (all
singleton). `[]`

## 3. The spectrum collision

### 3.1 The front-end expectation for any `h`

**Lemma 3.1 (proved).** *For any truth `S` of length `h >= L` and any
`9`-mer `c`,*
```
E[Dhat_c] = (1/h) sum_{r in Z_h} D_c(R_r),
```
*where `R_r` is the circularized clean read `S[r..r+L-1]` (indices mod `h`)
and `D_c(R_r)` is the number of cyclic `9`-windows of `R_r` equal to `c`.*

*Proof.* By linearity and the fact that a read has start `r` uniform in
`Z_h`, the noisy window at offset `x` of a read is the channel applied to
`R_r` at position `x`. For each window, `E[prod_i Mtilde(c_i, Y_{x+i})]/56^9 =
1[clean window = c]` by the identity above, applied coordinatewise. Summing
over `x in Z_L` gives `D_c(R_r)`. `[]`

### 3.2 The exact average at the witness

**Lemma 3.2 (proved).** *Let `L = 400`. The two clean read types of `S` are*
```
A-deletion (9 starts):  A^8 C^{L-8},   C-deletion (L-8 starts):  A^9 C^{L-9},
```
*with cyclic `9`-spectra*
```
A^8 C^{L-8}: A^j C^{9-j}: 1 (j=1..8),  C^j A^{9-j}: 1 (j=1..8),  C^9: L-16,
A^9 C^{L-9}: A^9: 1,  A^j C^{9-j}: 1 (j=1..8),  C^j A^{9-j}: 1 (j=1..8),  C^9: L-17.
```
*Hence*
```
E[Dhat]_{A^9} = (L-8)/(L+1) = 392/401,
E[Dhat]_{A^j C^{9-j}} = E[Dhat]_{C^j A^{9-j}} = 1   (j = 1..8),
E[Dhat]_{C^9} = L-17 + 9/(L+1) = 153592/401,
E[Dhat]_c = 0 otherwise.
```
*The exact spectrum of `S'` is `D(S')`: `A^9: 1`, both families `: 1`,
`C^9: L-17`, and the nearest-integer rounding of `E[Dhat]` equals `D(S')`;
every coordinate of `E[Dhat]` is at distance at least `383/802` from a
half-integer.*

*Proof.* Enumerating the `h = L+1` deletions (each read misses position
`r-1`) gives the two types with the stated multiplicities; the cyclic spectra
of the two words are direct counts of windows in two-run cyclic words (each
window is a block of `A`s followed by a block of `C`s, or the reverse). The
average of `392` copies of `A^9 C^{L-9}` and `9` copies of `A^8 C^{L-8}`,
divided by `401`, is displayed. `392/401` rounds to `1` and `153592/401 =
383.02...` rounds to `383`; the margins are
`|392/401 - 1/2| = |9/401 - 1/2| = 383/802` and `1/2` for the integers. All
items are computed exactly in the verifier. `[]`

### 3.3 Concentration and rounding

**Lemma 3.3 (proved).** *At `L = 400`, `n >= 10^14`,*
```
Pr[ Dhat = D(S') ] >= 1 - 1/32.
```

*Proof.* Write `T_r = (1/L) sum_{x in Z_L} prod_i M(c_i, Y_{x+i})`, so
`Dhat_c = L (1/n) sum_r T_r`. Since `|prod_i M| <= alpha^9` with
`alpha = 59/56`, `|T_r| <= alpha^9` and
`Var(Dhat_c) <= L^2 alpha^{18}/n`. Every coordinate of `E[Dhat]` is at
distance at least `383/802` from a half-integer (Lemma 3.2), so Chebyshev and a
union bound over the `4^9` types give
```
Pr[Dhat != D(S')] <= 4^9 L^2 alpha^18 / (n (383/802)^2) <= 4.71 x 10^11 / n,
```
which is at most `1/32` for `n >= 1.51 x 10^13`, in particular at `10^14`
(exact rational check in the verifier; `alpha^18 < 3` is used only to display
the decimal). `[]`

**Corollary 3.4 (proved).** *On the event `Dhat = D(S')`, the anchor selection
of step 3 returns `a = A^9`.*

*Proof.* In `D(S')` the count-one `9`-mers are `A^9`, `A^j C^{9-j}` and
`C^j A^{9-j}` (`j = 1..8`); `C^9` has count `L-17`. With `W0 = W(A^9) =
2 sum_{j=1..8} 60^{-j} + (L-17) 60^{-9} = 0.033898... <= 1/20`, `A^9` is
admitted. It is lexicographically least among all count-one `9`-mers under
`A < C < G < T` (every other one has a `C` at or before position `8` while
`A^9` is all `A`), and the verifier checks exactly that it is the least
admitted one. `[]`

## 4. Alignment and the certificate

**Lemma 4.1 (votes and margins; proved).** *On the event `Dhat = D(S')`, for
every `j in [9, L-1]` the plurality of the aligned reads at position `j` is
`C`, and `m_j >= n gap/2` for all such `j`, with probability at least
`1 - 2^-40`.*

*Proof.* Let `f = (L-8)/(L+1) = 392/401`, `pT = (19/20)^9`, and let `W0` be as
in Corollary 3.4. For a read, the probability that it covers the true anchor
occurrence is `f`; given that, the anchor is exact with probability `pT`; given
that, a disjoint position `j >= 9` is exact with probability `19/20`.
Averaged over reads, the probability of a false exact anchor match (at any
window) is at most `W0`: by the union bound over the `L` cyclic windows with
`60^{-d}` per window, and by Lemma 3.1 the average of those per-read weights
is `W0`.

Fix `j >= 9` and a letter `ell != C`, and put `Z_r = 1[aligned and letter C at
j] - 1[aligned and letter ell at j]`, in `{-1,0,1}`. Then
```
E[Z] >= f pT (19/20) - W0 - (f pT /60 + W0) = f pT (14/15) - 2 W0 >= 0.5072.
```
Since `gap/2 = 0.2409...`, `E[Z] - gap/2 >= 1/4`. Hoeffding for variables in
`[-1,1]` gives `Pr[(1/n) sum Z < gap/2] <= exp(-n (1/4)^2/2)`, which at
`n >= 10^14` is far below `2^-40`; a union over the at most `3L <= 2^11`
`(j, ell)` pairs, using `e^-1 < 1/2`, gives the claim. The margin statement is
the same inequality summed over reads: `C_j - W_{j,ell} >= n gap/2` for every
`ell != C`, so `m_j >= n gap/2` and `C` is the strict plurality. `[]`

**Lemma 4.2 (certificate; proved).** *On the intersection of the events of
Lemma 3.3 and Lemma 4.1, `check_ANCHOR` accepts the tuple `(g, D) = (S',
D(S'))` with the anchor `A^9` and the computed margins.*

*Proof.* Item 1: `400 <= 400 <= 4^9`. Item 2: `D(S')` is the cyclic `9`-mer
spectrum of `S'` by construction. Item 3: `A^9` occurs once in `S'` (the
`C`-run has length `391 >= 9`), and `W(A^9) = W0 <= 1/20`. Item 4: the
deterministic recompute from `(A^9, reads)` returns `S'` (positions `0..8`
are `A^9`; positions `9..L-1` are `C` by Lemma 4.1) and all margins exceed
`n gap/2` (Lemma 4.1). `[]`

**Theorem 1 (refutation; proved).** *`S = A^9 C^392 in C_506(400)` and, for
every finite `C_0`, with `u = 3` and
`n = max(ceil(C_0 N*(401,400,1/8)), 10^14)`,*
```
Pr[ out_10 returns a tag-11-verified (g,C) with g not a rotation of S ] > 7/8.
```
*Hence `out_10` satisfies `(P-sound)` for no finite `C_0`.*

*Proof.* `n >= C_0 N*` and `n >= 10^14 >= 14000 * 400 * (3+14)`, so the branch
is past its default threshold and runs at exponent `u = 3`; the front end's
exponent is `u+1 = 4` and `10^14 >= 14000 * 400 * (4+14)` as well. By
Lemma 2.1, `S in C_506`. By Lemmas 3.3, 4.1 and 4.2, with probability at least
`1 - 1/32 - 2^-40 > 7/8` the branch returns the verified `g = S'`. Since
`|g| = 400 != 401 = |S|`, `g` is not a rotation of `S`. And `7/8 > 2^-3 =
2^-u`. Since Definition P quantifies over `u >= 3`, one `u` violating the
bound suffices; the same argument at any larger `u` uses the same `n_0` and
`2^-u < 2^-3`. `[]`

## 5. Scope, what fails, and the repair

### 5.1 Exact scope of the refutation

Defeated: the `(P-sound)` clause of Definition P for the tag-11 anchor branch
`out_10` (the `|S| > L` part), for every finite `C_0`. Not defeated: Theorem A's
`(P-complete)` on `A_dag` at `h = L`; Corollary V.1's slice `(P-sound)` at
`B = L`; the `O(nL)` worst-case work bound (the branch still runs in `O(nL)`
on the witness); any lower bound (none is claimed). Note that `S' in A_dag`
while `S` is not a length-`L` word, so `A_dag` does not apply to the witness
itself; the refutation is about `(P-sound)`, which quantifies over all of
`C_506`.

### 5.2 Spectrum-only gates cannot repair the branch

A gate that depends only on the recovered spectrum `Dhat` (and `g` derived from
it) cannot help: on the witness `Dhat = D(S')` is literally the spectrum of a
primitive length-`L` word, so every spectrum-only predicate that accepts the
true length-`L` candidate also accepts it here. In particular the `L`-cap,
`D = spectrum(g)`, `a` unique in `g`, and `W(a) <= 1/20` checks all pass
(Lemma 4.2). This is an impossibility for that gate class only, not for all
gates.

### 5.3 The aligned-read-count gate fails on the witness

Let `A` be the number of aligned reads. Under a length-`L` truth with the same
anchor, `E[A] >= pT - W0`; under `S` (length `L+1`), `E[A] <= f pT + W0`.
These intervals overlap on the witness:
```
pT - W0 = 0.59635... < f pT + W0 = 0.65001...,
```
so no threshold on `A` can both accept the true length-`L` candidate with
high probability and reject the witness (exact check in the verifier). The
overlap holds whenever `W0 > pT(1-f)/2 = 0.00707...`; since `A_dag` admits
anchors with `W` up to `1/20`, even the admissible-anchor form does not
separate in general.

### 5.4 The exact open repair statement, and a conditional branch

A repair is a gate `Psi(reads, g, u)` in `O(nL)` work satisfying `(GUARD)` of
[full-read-length-guard-506.md](full-read-length-guard-506.md) Section 6.1:
completeness for `|S| = L` at the `B = L` count, and soundness for every
`|S| > L` at `n >= C_0^g N*(B,L,2^-u)`. That statement is **open** there, and
the witness here is a further obstruction for the proposed gate forms: the
clean reads of `S` are all at rotation distance `0` or `1` from `g` (exactly
`392` and `9` of them; verifier), so the two truths are locally almost
indistinguishable; any separating signal must come from the joint deletion
pattern across reads, and no gate form for that is proved.

*Conditional statement (not claimed).* If `(GUARD)` holds with constants
`(C_G, C_0^g)`, then the anchor branch composed with `Psi` is promise-certified
on `A_dag` with
```
C_0 = 5 max(3 x 10^13, C_0^g),   c_10 = max(3 x 10^13, C_G 10^8),
```
because `N*(L,L,2^-u) >= 10^-8 L(u+ln L)` absorbs the guard's completeness
threshold `C_G L(u+ln L)`, and the exponent shift `u -> u+1` costs the factor
`5` via `X2'(c)` (the bookkeeping is the length-guard note's Section 5
conditional statement, instantiated with the anchor's slice constant
`3 x 10^13`). No such `(GUARD)` is proved here, so the repaired branch is
**not constructed**.

### 5.5 Composition status

The composition of [composition3-promise-506.md](composition3-promise-506.md)
is conditional on `X6'`-`X10'` holding on their full home classes with
`(P-sound)`. The anchor branch was already only slice-certified and was
recorded as `(P-sound)` open for `B > L`; Theorem 1 replaces "open" by
"refuted" for that branch. No composition constant, home class, or theorem
changes. `X10'` remains undischarged, and no other branch's status is touched.

## 6. Finite verifier

`python3 docs/research/verify_506_full_read_bl_anchor_soundness.py` (standard
library only; exact `Fraction`/integer arithmetic; no randomness). It checks,
among others: the inverse-channel identity; `pT >= 63/100`; `gap = 2891/6000`;
`alpha^18 < 3`; primitivity and singleton fibre at `L = 400` (all `(L-1)`-mers
distinct) and exhaustive Euler enumeration at `L = 10, 11, 12`; the exact
mixture formula for `E[Dhat]` by enumerating all `401` deletions; that
`E[Dhat]` sums to `L`; that its rounding is exactly `D(S')`; the rounding
margin `383/802`; that every clean read is at rotation distance `<= 1` from
`g` (392 at `0`, 9 at `1`); `W(A^9) <= 1/20`; that `A^9` is the least admitted
unique `9`-mer; the vote margin mean `>= gap/2 + 1/4`; the Hoeffding and
Chebyshev unions at `n_0 = 10^14`; that `10^14` exceeds the branch threshold;
the aligned-count overlap; and the final constant inequality.

Recorded output 2026-12-12:

```
[ok] channel: K(a,a)=19/20, K(a,b)=1/60, M=56*K^{-1} (59 diag, -1 off)
[ok] pT = (19/20)^9 >= 63/100
[ok] gap = 1097/2000 - 1/15 = 2891/6000
[ok] alpha^18 < 3
[ok] lengths: |S| = 401 = L+1, |S'| = 400 = L
[ok] S and S' primitive
[ok] S: all (L-1)-mers distinct (=> in=out=1 => singleton L-fibre)
[ok] S': all (L-1)-mers distinct (=> singleton L-fibre)
[ok] small L=10: S has a singleton L-spectrum fibre (Euler enumeration)
[ok] small L=10: S' has a singleton L-spectrum fibre (Euler enumeration)
[ok] small L=11: S has a singleton L-spectrum fibre (Euler enumeration)
[ok] small L=11: S' has a singleton L-spectrum fibre (Euler enumeration)
[ok] small L=12: S has a singleton L-spectrum fibre (Euler enumeration)
[ok] small L=12: S' has a singleton L-spectrum fibre (Euler enumeration)
[ok] spectrum of S' has total L
[ok] cyclic front end is a mixture of exactly two clean read types
[ok] E[Dhat] = ((L-8) D(S') + 9 D(A^8 C^(L-8)))/(L+1) exactly
[ok] E[Dhat] sums to L
[ok] nearest-integer rounding of E[Dhat] is exactly the spectrum of S'
[ok] all rounding margins stay >= 383/802
[ok] every clean read is at rotation distance <= 1 from g (distance 0: C-deletions, 1: A-deletions)
[ok] g is not a rotation of S (lengths differ)
[ok] W(A^9) over D(S') <= 1/20
[ok] A^9 is the lexicographically least admitted unique 9-mer
[ok] S' lies in A_dag
[ok] f = (L-8)/(L+1)
[ok] mean per-read margin > gap/2 + 1/4
[ok] Hoeffding exponent n0*t^2/2 >= 100 at n0 = 10^14
[ok] Hoeffding union at n0: 3L*e^-100 < 2^11*2^-100 = 2^-89 < 2^-40
[ok] Chebyshev union over 4^9 types at n0 is < 1/32
[ok] n0 = 10^14 >= 14000*L*(3+14) (branch runs past its default)
[ok] aligned-count gate intervals overlap: pT-W0 < f*pT+W0
[ok] aligned-count overlap threshold: W0 > pT(1-f)/2
[ok] wrong verified probability at n0: 1 - 1/32 - 2^-40 > 1/8 = 2^-3

L = 400, h = 401, g = |S'| = 400
W(A^9) = 0.0338983051 <= 1/20 = 0.05
mean per-read margin lower bound = 0.5072339402, gap/2 = 0.2409166667
rounding union bound at n0 = 4.705e-03 < 1/32
OK: all full-read B=L anchor soundness checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the proofs above and the imported audited facts.

## 7. Limitations

- The refutation is at `L = 400` (one realisable instance suffices for the
  universally quantified `(P-sound)`); the mechanism (the exact mixture
  identity) holds for every `L >= 18`, but the concentration threshold `n_0`
  is stated only at `L = 400`.
- It refutes the tag-11 anchor branch as defined. It is not an impossibility
  proof for other branches, for other anchors, or for a guarded version.
- The repair is open: `(GUARD)` is open, and the conditional branch of
  Section 5.4 depends on it.
- No Lean, no milestone claim, no general lower bound, no change to the
  composition.

## Ledger

- **Question.** Does the tag-11 anchor branch of the `B = L` anchor note
  satisfy full `(P-sound)` over all truths `S in C_506` of every length
  `h >= L` (the `|S| > L` part), at `n >= C_0 N*(B,L,2^-u)`, with explicit
  constants, keeping `(P-complete)` on `A_dag` and `O(nL)` work? If not, give
  a realisable `h > L` truth with a verified wrong emission of probability
  bounded away from `0` for every finite `C_0`, say exactly what is defeated,
  and give the repaired branch if one exists.
- **Result.** Full `(P-sound)` is **refuted** for every finite `C_0`: at
  `L = 400`, `S = A^9 C^392 in C_506` (`h = 401`), the branch verifies the
  wrong length-`400` word `S' = A^9 C^391` with probability `> 7/8` at
  `n = max(ceil(C_0 N*(401,400,1/8)), 10^14)` (Theorem 1). Mechanism: the
  cyclic front end's expectation is exactly
  `((L-8)D(S') + 9D(A^8C^{L-8}))/(L+1)`, which rounds to `D(S')`
  (Lemmas 3.1-3.3); the anchor `A^9`, the tag-11 payload, and the plurality
  output are those of `S'` (Corollary 3.4, Lemmas 4.1-4.2). Not defeated:
  `(P-complete)` on `A_dag` at `h = L`, the slice `(P-sound)`, `O(nL)`, or
  any lower bound. Repair: not constructed; spectrum-only gates cannot work,
  the aligned-count gate fails on the witness, and a general gate is the open
  `(GUARD)`. Conditional on `(GUARD)` at `(C_G,C_0^g)`, the guarded branch is
  promise-certified on `A_dag` with `C_0 = 5 max(3 x 10^13, C_0^g)` and
  `c_10 = max(3 x 10^13, C_G 10^8)`. The composition is unchanged.
- **Epistemic class.** New analytical refutation (Theorem 1) with exact
  finite verification; conditional repair statement labelled conditional;
  no audit, no Lean, no milestone claim.
- **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`;
  single-strand oriented uniform-start common-length reads; `N*` comparator
  knows `B` not `h`; Definition P with Definition V; the branch `out_10` and
  `check_ANCHOR` as defined in the accepted anchor note; standard `9`-mer
  order `A < C < G < T`; audited `X5` yardstick facts.
- **Evidence.** Proofs in Sections 2-5; exact verifier output in Section 6
  (spectrum mixture, rounding margins, anchor admission, vote/margin bounds,
  Chebyshev/Hoeffding unions, fibre checks).
- **Failed approaches.** Expecting the anchor branch's margins to reject long
  truths (they do not: the aligned fraction is `392/401` at `h = L+1`, so the
  margins concentrate above `n gap/2`). Expecting a spectrum-only gate to
  separate the two truths (the recovered spectrum is literally `D(S')`).
  Expecting the aligned-read-count gate to separate (the exact intervals
  overlap even at `W0 = 0.034`). Treating verifier acceptance as soundness
  (Definition V assumes none).
- **Recommended next packet.** (i) Independent audit of this refutation,
  especially the front-end expectation mixture and the vote-mean constant.
  (ii) Prove or refute `(GUARD)` for the length-`L` candidate set at the
  `N*` scale (the shared open problem), or prove a branch-specific
  abstention rule for `out_10` on long truths with an explicit `O(nL)`
  statistic. (iii) If a gate is found, verify the guarded branch's
  `(P-complete)` on `A_dag` and `(P-sound)` at the shifted exponent.
  (iv) The same mixture mechanism should be tested against the other
  `B = L` branches with cyclic front ends (blocks, near-periodic) before
  trusting their open `(P-sound)` rows.
- **Branch and commit.** `research/506-s49-anchsound-20261212`, based on
  `origin/optimal-noisy` at `208f4e8`; this note and its verifier are
  committed on it (signed commits) and pushed to origin. Not merged.
