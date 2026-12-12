# Anchor alignment at `B = L`: an `O(nL)` `(P-complete)` decoder on the well-separated unique-9-mer class for `400 <= L <= 4^9`, with a new shared-verifier tag (#506)

Status: **research note, new result, not an audit; repaired after independent
audit.** Re-audited at `37e84131`
(`docs/research/full-read-bl-anchor-reaudit-506.md`): all four repairs and
Corollary V.1 (the tag-11 slice (P-sound)) are correct, and `B > L` stays open.
It found the §5.2 decomposition `OPEN = A_dag u SUPERLIN u RES` false as an
equality (it holds only as an inclusion); §5.2 and the summaries now state the
exact identity `OPEN = RES u (A_dag \ COVER) u (SUPERLIN \ COVER)` and the
inclusion. Full (P-sound) at
`|S| > L` and `O(nL)` on `RES` remain open. Session 49, 2026-12-12, branch `research/506-s49-anchfix-20261212`,
based on `origin/optimal-noisy` at `bb8baed`; this revision repairs the audit
at `2ad6943d` (`docs/research/full-read-bl-anchor-audit-506.md`) of the note at
`5e29ba4` (§8 lists the repairs). It works only on the `B = L` slice at
exactly `eps = 1/20`. It does **not** solve milestone 2, does not discharge
`X10'`, and claims no general lower bound. New proved items: (i) the anchor
class `A_dag` (some unique 9-mer with total false-match weight `<= 1/20`, §2) with
an `O(nL)` decoder at the sharp sample scale and absolute `C0 = 3x10^13`
(Theorem A, §3); (ii) exact coverage: `A_dag(L)` is nonempty for every
`400 <= L <= 4^9` (explicit primitive family, Proposition F), has density
`>= 0.7` at `L = 400` (Proposition D), contains an explicit non-`R1`
no-singleton member of `U2(400)` (Proposition U, so this is the first `O(nL)`
progress proved inside `U2`), and is empty for `L > 4^9` (pigeonhole,
Proposition E); (iii) exact routing: total-1 near-periodic words and the
reflection mates provably lack an admissible anchor (Propositions N, R) and
are routed to the folding branch and the pair-list branch; (iv) one new fixed
shared-verifier tag `ANCHOR = 11` (Theorem V, §4); (v) the `O(nL)`-open class
of `X10'` at `B = L` and its uncovered residual (`OPEN_{O(nL)}` and `RES`,
§5). No Lean, no manuscript or slide change.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).

Sources read and used, at their audited statements unless flagged:
[full-read-bl-decoder-506.md](full-read-bl-decoder-506.md) with
[full-read-bl-decoder-audit-506.md](full-read-bl-decoder-audit-506.md);
[full-read-bl-decoder-fix-506.md](full-read-bl-decoder-fix-506.md) with
[full-read-bl-decoder-fix-audit-506.md](full-read-bl-decoder-fix-audit-506.md)
(repaired Theorem U, exact `U2` formula);
[full-read-bl-pairlist-506.md](full-read-bl-pairlist-506.md) with
[full-read-bl-pairlist-audit-506.md](full-read-bl-pairlist-audit-506.md)
(kernel reduction, multiplicity `<= 3`, restated Theorem 5.2);
`full-read-bl-repairs2-506.md` on `origin/research/506-s49-bldrep2-20261212`
at `62462a5` (corrected `U2` census `12, 156, 324, 2460, 8712` at
`L = 10..14`, `T_sep` repair, second convolution run; read from that branch,
not merged);
[full-read-bl-certificate-506.md](full-read-bl-certificate-506.md) with
[full-read-bl-certificate-audit-506.md](full-read-bl-certificate-audit-506.md)
(`G*` `(P-sound)` at `C0 = 2^42`, `G*` not complete at `B = L`);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definitions P/V,
`X10'`, `X5` items 1-4);
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)
(shared `VERIFY_u`, tags 0-9, `C_BL = 3 x 10^14`);
[short-read-shared-verify-506.md](short-read-shared-verify-506.md) with
[short-read-shared-verify-audit-506.md](short-read-shared-verify-audit-506.md)
(`SHORT` tag 10, `L < 400` covered);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md) and
[near-periodic-decline-506.md](near-periodic-decline-506.md) with
[near-periodic-decline-audit-506.md](near-periodic-decline-audit-506.md)
(total-1 home class, folding, open pieces);
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
with [linear-time-full-read-decoder-audit-506.md](linear-time-full-read-decoder-audit-506.md)
(spectrum front end); [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
with [full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md)
(`N*` sandwich, order-`<= 9` uniqueness).

Companion finite verifier:
[`verify_506_full_read_bl_anchor.py`](verify_506_full_read_bl_anchor.py)
(standard library only; exact `Fraction`/integer arithmetic; no Monte Carlo,
no floating point in any decision). Recorded output is in §6.

Labels: **proved** (argument here), **imported** (proved in an audited note
named), **verified finite** (exact bounded computation, evidence only),
**open**, **conjecture** (labelled, unproved).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`t = log2(1/delta) >= 3`, `u >= 3` integer, `S` primitive circular of
length `h = L` (singleton fibre automatic at `h = L`: yardstick Lemma 1.1,
imported). A read is `Y_x = S_{x+R}` for uniform `R in Z_L`, each coordinate
through `K`. `N*(L,L,delta)` satisfies
`10^-8 L(t+lnL) <= N* <= 15000 L(t+lnL)` (imported yardstick).

- **Anchor class (§2, proved).** For `400 <= L <= 4^9`, `A_dag(L)` is the set
  of primitive length-`L` words possessing a 9-mer `a` occurring exactly once
  cyclically with total false-match weight
  `W(a) = sum_{w != a} 60^{-d(w,a)} <= 1/20`, the sum over the `L` cyclic
  9-windows (`d` Hamming distance). `A_dag(L)` is nonempty for every such `L`
  (explicit family, Proposition F); has density `>= 0.7` at `L = 400`
  (Proposition D); contains an explicit non-`R1` no-singleton member of
  `U2(400)` (Proposition U); and `A_dag(L) = emptyset` for `L > 4^9`
  (pigeonhole, Proposition E). Near-periodic total-1 words and reflection
  mates provably lie outside `A_dag` (Propositions N, R).
- **Theorem A (§3, proved here from the imported spectrum front end).**
  On `A_dag`, the anchor-align-plus-plurality estimator returns `[S]` with
  probability `>= 1 - 2^-u` at `n >= 14000 L(u+14)` for integer
  `u = ceil(t)+45`, i.e. in packet form `C0 = 3x10^13`,
  `n >= C0 N*(L,L,delta)`, success `>= 1 - delta/C0`, in worst-case `O(nL)`
  word-RAM time for every `n >= 1`. Slice-sound on `|S| = L` for
  non-default outputs; full `(P-sound)` against `|S| > L` is open.
- **Theorem V (§4, proved here).** The tag `ANCHOR = 11` extends the shared
  `VERIFY_u` (precedent: the `SHORT` tag) and is fixed, deterministic and
  worst-case `O(nL)` on every input. The anchor branch's `(P-complete)` clause
  holds on the slice `|S| = L`, and its slice `(P-sound)` is proved in
  Corollary V.1 (`C_0 = 3x10^13`). Verifier acceptance is not soundness
  (`VERIFY_u` assumes none); full `(P-sound)` for truths `|S| > L` is open.
- **Map and fastest methods (§5, assembled).** The `O(nL)`-open class is
  `OPEN_{O(nL)} = H_10 \ [(H_V union H_ACAG^bal) union NP1-home]`, which is
  exactly `RES union (A_dag \ COVER) union (SUPERLIN \ COVER)` and is
  contained in (not equal to) `A_dag union SUPERLIN union RES`: `A_dag` is slice-only,
  `SUPERLIN = SING union C2odd union C3neq union REFL` is decoded only at
  `O(nL log L)` or `O(nL log L + L^9)`, and `RES` is the
  uncovered-by-any-proved-decoder residual (the old formula (O)). Fastest
  unconditional general method proved: the exponential yardstick decoder
  `O(nL Q_L + 4^L Q_L L)` at sharp samples (imported); conditional:
  Theorem C under `(H-List)` (imported, repaired). No `O(nL)` decoder for
  all of `H_10` is proved, and no general lower bound is claimed.

## 1. Setting and imported interfaces

### 1.1 Read law at `B = L`

`S` primitive circular of length `L`; read `Y` is a uniform rotation with
iid `K` noise per coordinate. Labelled 9-mer spectrum: exact cyclic counts
recoverable by the imported front end below.

### 1.2 Imported proved inputs (audited statements)

- **Spectrum front end** (bldecode3 Theorem A1, audited): at
  `n >= 14000 L(u+ln L)` the exact cyclic `k_s`-mer counts
  (`k_s = min(9,L) = 9` for `L >= 400`) are recovered w.p. `>= 1 - 2^-u`,
  in `O(nL)` word operations.
- **Yardstick** (`X5(3)`, audited):
  `10^-8 L(t+lnL) <= N*(L,L,delta) <= 15000 L(t+lnL)`; order-`<= 9` counts
  determine the word up to rotation (Theorem 4.3 there).
- **`U2` formula** (decoder repair note §3.1, re-audited): for `L >= 10` the
  proved-uncovered remainder after the audited rows and repaired Theorem U is
  `U2(L) = {not R1} cap ({L<100} union {not (H)}) cap {no singleton} \
  (H_ACAG^bal union NP1-home)`, with corrected values
  `12, 156, 324, 2460, 8712` at `L = 10..14` (repairs2 note, two exact C
  censuses).
- **Pair-list rows** (pairlist Theorem 5.2 as restated in repairs2 §2.4):
  count-2 odd-cofactor and count-3 non-equilateral words decode at
  `C0 = 10^13` in `O(nL log L)` time (`M = 1` cases); reflection mates in
  `O(nL log L + L^9)`; general case conditional on `(H-List)`.
- **`G*` soundness** (certificate note Theorem 3.3, audited): `(P-sound)`
  over all truths with absolute `C0 = 2^42`.
- **Shared verifier** (shared-verify note, audited): fixed deterministic
  `VERIFY_u`, `O(nL)` per tag, tags 0-9 plus `SHORT = 10` for `L < 400`.

## 2. The anchor class

Fix `k = 9`. For a word `S` of length `L >= 9`, the cyclic 9-windows are
`w_0,...,w_{L-1}`. For a 9-mer `a` occurring exactly once among them put

```
W(a) = sum_{j : w_j != a} 60^{-d(w_j, a)}      (d Hamming distance).
```

**Definition.** For `400 <= L <= 4^9`, `A_dag(L)` is the set of primitive
circular length-`L` words possessing a 9-mer `a` that occurs exactly once
cyclically and has `W(a) <= 1/20` (*existence-based admission*; no ordering is
involved). The decoder selects the lexicographically least 9-mer among the
unique 9-mers with `W <= 1/20`; this is a choice of witness, not part of the
class definition.

Admission is decidable from the exact cyclic 9-mer counts without the truth:
enumerate the at most `L` 9-mers of count 1, evaluate `W` on each (`O(L)` per
candidate), and keep those with `W <= 1/20`; total `O(L^2)`, absorbed at the
spectrum threshold exactly as the previous selection was.

The bound `60^{-d}` is the per-window false-match bound: if window `w_j`
has distance `d >= 1` from `a`, then
`P[noisy copy of w_j equals a] = prod_i K <= (1/60)^d` (agreeing positions
contribute `19/20 <= 1`). Hence on the spectrum-good event, with the true
anchor known, a read has `P[any false exact match] <= W(a) <= 1/20` by the
union bound over the `L` linear search windows (each mod-`L` class once;
§3.2), while `P[true copy exact] = (19/20)^9 >= 0.63` (exact §6).

**Proposition F (explicit family; proved).** *For every `L >= 400`,
`S_L = A^9 B` with `B` any `A`-free word of length `L-9` lies in `A_dag(L)`
(and in `C_506`).* Proof: `A^9` occurs once (every other window contains a
non-`A` letter: windows inside `B` are `A`-free; windows straddling the
junction contain `B` letters). Neighbouring windows (offsets `+-1..+-8`)
have `d >= 1` with sum `<= 2 sum_{j>=1} 60^{-j} = 2/59`; far windows are
`A`-free, `d = 9`. So `W(A^9) <= 2/59 + L 60^{-9} <= 1/20` for all
`L <= 4^9` (exact §6; `L 60^{-9} <= 4^9 60^{-9} < 10^-6`). Primitivity: the
`A`-positions form one interval of length 9, invariant under no nontrivial
rotation. Fibre automatic at `h = L`. []

**Proposition D (density at `L = 400`; proved).** *A uniform random
length-400 word is primitive and lies in `A_dag(400)` with probability
`>= 0.7`.*

Proof: let `W_0` be the window at 0. `P[W_0` not unique `] <= L/4^9`
(union over the other windows, `P[w_j = W_0] = 4^{-9}`). Let "close" mean
`d <= 2`; `P[d(w_j,W_0) <= 2] = q3 = 11/8192` exactly (the comparison graph
`{(i, i+j mod L) : i = 0..8}` is a forest for every `j` at `L = 400`, so the
nine agreement indicators are independent `Bernoulli(1/4)`; agreements
`>= 7`: `(C(9,7) 3^2 + C(9,8) 3 + 1)/4^9 = 352/262144`, exact §6). If `W_0` is
unique and at most one other window is close, then
`W(W_0) <= 1/60 + (L-2)/216000 <= 1/20` at `L = 400`
(`1/60 + 398/216000 = 0.01851 <= 0.05`). Hence, on the uniqueness event,
failure implies at least two close windows:
`P[fail and W_0 unique] <= E[#{close}]/2 = (L-1) q3/2` (Markov). Finally a
non-primitive word of length 400 has a proper period `d | 400`, `d <= 200`,
so `P[not primitive] <= sum_{d|400, d<400} 4^d / 4^400 < 4^-190`. Therefore
`P[S primitive and S in A_dag(400)] >= 1 - L/4^9 - L q3/2 - 4^-190
= 0.729919... - 4^-190 >= 0.7` (exact §6). Admission is existence-based:
on the good event `W_0` itself is a unique 9-mer with `W <= 1/20`, so no
least-unique comparison is needed. []

**Proposition E (pigeonhole cap; proved).** *`A_dag(L) = emptyset` for
`L > 4^9`.* Proof: `L` cyclic 9-windows over `4^9` types; two coincide, so
no 9-mer is unique. []

**Proposition N (near-periodic routing; proved).** *Let `S` coincide with a
`q`-periodic word off at most one position, with `L/q >= 13`. Then
`S notin A_dag`.* Proof: let `a` be any unique 9-mer of `S` and `v_0` its
background version (defect reverted). `v_0` occurs at every period repeat
far from the defect: at least `M - 9` occurrences with `M = L/q >= 13`,
each at distance `<= 1` from `a`. Hence
`W(a) >= (M-9)/60 >= 4/60 > 1/20`. In particular no total-1 near-periodic
word with `q <= L/13` (all of `NP1-home`: `q <= H_max = sqrt(L/lnL) <= L/13`
for `L >= 2000`) is in `A_dag`; that class is routed to the folding branch
(imported). []

**Proposition R (reflection-mate routing; proved).** *The reflection mates
of decoder-note Theorem R (three `C` markers, gaps `>= 9`, `L >= 30`) have
no unique 9-mer, hence lie outside `A_dag`.* Proof: `A^9` occurs `L-27 >= 3`
times; each `A^j C A^{8-j}` occurs exactly 3 times (once per marker); no
other letters occur. Every 9-mer type has count `>= 3`. They are routed to
pair-list row (d) (imported). []

**Proposition U (first `O(nL)` step inside `U2`; proved).** *The word
`S = A^9 C^{190} G C^{99} G C^{100}` of length 400 lies in
`A_dag(400) cap U2(400)`.* Proof (each item exact in §6): anchor `A^9`
unique with `W <= 2/59 + 400*60^{-9} <= 1/20`; primitive (single
`A`-interval of length 9); not `R1` (vertex `C^8` has the loop plus two `G`
exits and one `A` exit, i.e. three non-loop out-edges with multiplicity); no
singleton letter (`A:9, C:389, G:2`); not `(H)` (`k_a = 6`,
`W_1 = 247588048/660969 > 374 > 40 = L/10`); not `NP1-home` (every fold
`h | 400`, `h <= 8` has majority `C` with total defects `11 != 1`; also this
class is empty at `L = 400 < 2000`); not `H_ACAG^bal` (empty at
`L = 400 < 1600`; directly `G`-count `2 < L/8 = 50`). []

## 3. The anchor decoder (Theorem A)

**Estimator** (parameters `L`, reads `Y_1..Y_n`, exponent `u`).
1. If `n < 14000 L(u+14)` (exact integer compare; `13 >= ln L` for
   `400 <= L <= 4^9`, so this dominates `14000 L(u+1+ln L)`): output `A^L`.
2. Run the imported spectrum front end at exponent `u+1`; on failure output
   `A^L`. Else exact cyclic 9-mer counts are known.
3. Anchor selection: enumerate the unique 9-mers, compute `W` exactly for
   each, and let `a` be the lexicographically least one with `W(a) <= 1/20`;
   if none, output `A^L`. Cost `O(L^2)`.
4. Per read: exact search of `a` over the `L` linear windows of `Y+Y`
   (naive `O(L)`); if the matches are not all congruent mod `L`, discard the
   read; else rotate so `a` starts at 0.
5. Per position `j >= 9`: plurality vote over aligned reads (anchor positions
   `0..8` output `a` directly). Tie-break fixed. Output the rotation class.
6. Emit with the tag-11 certificate of §4 (payload: sparse spectrum, anchor,
   margins).

**Theorem A (proved here from the imported front end).** *For
`400 <= L <= 4^9` and `S in A_dag(L)`, at
`n >= 14000 L(u+14)` the estimator outputs `[S]` with probability
`>= 1 - 2^-u`. For every primitive length-`L` truth, a wrong **non-default**
output has probability `<= 2^-u` (slice-soundness; the default `A^L` is an
abstention). Worst-case time `O(nL)` for every `n >= 1`.*

*Proof.* Let `G` be the spectrum-good event (`P >= 1 - 2^{-(u+1)}`,
imported). On `G` the exact counts are known, so the selected `a` is a true
unique 9-mer of `S` with `W(a) <= 1/20` (existence is the definition of
`A_dag`; the least admitted witness is one of them). Per read, with
`pT = (19/20)^9 >= 0.63` and `pF <= W(a) <= 1/20` (union bound, §2):
for `j >= 9`, `P[vote correct] >= pT(19/20) - pF >= 1097/2000` (write
`{correct} supset {anchor exact} cap {pos-`j` exact} \\ {any false}`,
using independence of the disjoint anchor/position-`j` noise), and for each
wrong letter `P[vote] <= pF + 1/60 <= 1/15`. With
`gap = 1097/2000 - 1/15 = 2891/6000`, Hoeffding on
`C_j - W_{j,ell} = sum Z_r in {-1,0,1}^n` gives
`P[plurality wrong at j] <= exp(-n gap^2/2)` per `(j,ell)`; union over
`3L` pairs.

For the margins `m_j = C_j - max_ell W_{j,ell}` the verifier asks
`m_j >= n gap/2`. Hoeffding with deviation `gap/2` gives
`P[m_j < n gap/2] <= 3 exp(-n gap^2/8)` per `j`, hence at most
`3L exp(-n gap^2/8)` over the voted positions.

At the threshold `n >= 14000 L(u+14)`, using `L >= 400`,
`n gap^2/2 >= 14000*400*(u+14) gap^2/2 >= 650000 (u+14)` and
`n gap^2/8 >= 14000*400*(u+14) gap^2/8 >= 160000 (u+14)`. Since
`ln 2 < 0.7` and `ln(3L) <= ln(3*4^9) < 14`, both
`0.7(u+2)+14` bounds are dominated for `u >= 3`; hence vote error and margin
error are each `<= 2^{-(u+2)}` (exact §6). Together with `G^c`, total error
`2^{-(u+1)} + 2^{-(u+2)} + 2^{-(u+2)} = 2^-u`.

Slice-soundness: on `G` intersected with the vote- and margin-good events,
the deterministic steps 3-5 reconstruct `[S]` when an admitted anchor exists
(unique anchor frame), and otherwise abstain; any emitted non-default wrong
rotation class requires one of the three bad events, probability `<= 2^-u`.
Time: step 1 `O(1)`; front end `O(nL)` (imported); selection `O(L^2) <= O(nL)`
since `n >= 14000*17 L > 9L` at threshold for `u >= 3` (exact §6); per-read
`O(L)`; votes `O(nL)`. Below threshold, `O(1)` plus `O(L)` default output. []

*Packet form.* With `u = ceil(t)+45` an integer
(`2^45 >= 3x10^13`, exact §6), `u+14 <= t+60`, and
`t+60 <= 17(t+lnL)` because `t+lnL >= 8` (`t >= 3`, `ln L > 5` for
`L >= 400`) and `17(t+lnL)-(t+60) = 16t+17lnL-60 >= 16*3+17*5-60 = 73`.
With `N* >= 10^-8 L(t+lnL)`, `n >= 3x10^13 N*` implies the threshold
(`14000*17/10^-8 = 2.38 x 10^13 <= 3x10^13`, exact §6), and
`2^{-u} <= 2^{-t-45} = delta/2^45 <= delta/(3x10^13)`.

*Remark.* Anchor positions need no vote (exact on alignment); positions
`9..L-1` use plurality, not majority, tolerating discards. Misaligned reads
are counted as adversarial in the `pF` term; no conditioning is used.

## 4. The `ANCHOR = 11` tag (Theorem V)

Extend the shared `VERIFY_u` tag set `{0,...,10}` with `11 = ANCHOR`
(precedent: the `SHORT` tag extension, audited). Payload: sparse 9-mer
spectrum `D` (support `<= L`), anchor `a`, margins
`m_j = C_j - max_ell W_{j,ell}`. Check `check_ANCHOR`, all with saturated
headers first:

1. `L`-cap: reject unless `400 <= L <= 4^9` (absolute constants).
2. Core: `D` is the 9-mer spectrum of `g` (slide windows, `O(|g|)`).
3. `a` occurs once in `g` and `W(a) <= 1/20` (exact `Fraction` compare,
   `O(L)`).
4. Recompute deterministically from the reads: spectrum front-end counts
   are *not* recomputed (they are certified by `D` against `g`); instead
   re-run steps 4-5 of §3 from `(a, Y_1..Y_n)` in `O(nL)`, check the output
   equals `g` and every margin `m_j >= n*gap/2` with
   `gap = 2891/6000` (exact compare).

**Theorem V (proved here).** *`check_ANCHOR` is fixed, deterministic and
worst-case `O(nL)` on every input. On the promise `A_dag` with `|S| = L`,
the anchor branch emits tag-11 pairs accepted by `check_ANCHOR` with
probability `>= 1 - 2^-u` (the `(P-complete)` clause). Verifier acceptance
is not soundness: it certifies only the checks of items 1-4, not that
`g` is a rotation of `S`. The branch's `(P-sound)` on the slice `B = L` is
Corollary V.1; full `(P-sound)` for `B > L` is open.*

*Proof.* Work: steps 1-3 are `O(L)`; step 4 is one deterministic pass
`O(nL)`; `|g| L <= 3nL` under the envelope `n >= L` as in shared-verify
Theorem 2.2 (exact §6). Acceptance on the promise follows Theorem A: on the
good event the recompute matches and margins concentrate above `n*gap/2`
(the `gap^2/8` bound of §3). Slice transfer is the multiplexer argument of
shared-verify Corollary 3.2 (fixed tag, same run event).

Acceptance is not soundness: Definition V assumes no soundness of
`VERIFY_u`, and item 3 checks `a` against `g`, not against `S`; the
deterministic recompute from `(a, reads)` can agree with a wrong `g` on a
bad event.

**Corollary V.1 (slice `(P-sound)` of the branch; proved).** *On the slice
`B = L`, the anchor branch is `(P-sound)` with `C_0 = 3x10^13`: for every
integer `u >= 3`, every primitive `S` of length `L`, and every
`n >= 3x10^13 N*(L,L,2^-u)`,
`Pr[ out returns a verified (g,C) with g not a rotation of S ] <= 2^-u`.*

*Proof.* A verified wrong output is a wrong non-default output (the default
`A^L` carries no certificate). By Theorem A with the same `u`, its
probability is at most `2^-u` once `n >= 14000 L(u+14)`. And
`3x10^13 N* >= 3x10^5 L(u+lnL) >= 14000 L(u+14)` because `ln L > 5`
(`3x10^5(u+5) >= 14000(u+14)` for `u >= 3`, exact §6). For `L < 400` or
`L > 4^9` the `L`-cap rejects every certificate, so the bound is trivial.
[]

Full `(P-sound)` for `B > L` (truths `|S| > L`) is **open** (window-law
expectations differ), as for every other `B = L` branch.

## 5. Coverage map at `B = L`, fastest methods, and the open/residual classes

### 5.1 Rows (each at its cited status)

| Class (`B = L`) | Method / source | Time | Reads | Verified cert? | Status |
|---|---|---|---|---|---|
| all truths, `L < 400` | `SHORT` tag 10 ([short-read-shared-verify-506.md](short-read-shared-verify-506.md), audited) | `O(nL)` | `c_q = 2^4140` | **yes** | imported audited |
| `H_V union H_ACAG^bal` | `V` + ACAG selector ([shared-verify-composition-506.md](shared-verify-composition-506.md) Cor. 4.5, audited) | `O(nL)` | `C_BL = 3 x 10^14` | **yes** | imported audited; proper subclass |
| near-periodic total-1 home, `L >= 2000` | folding ([near-periodic-final-506.md](near-periodic-final-506.md), audited at `s <= 16L-3`) | `O(nL)` | `350 L(u+lnL)` | partial | imported audited; `(P-sound)` outside open |
| unique letter, any `L` | pair read-off ([full-read-bl-decoder-fix-506.md](full-read-bl-decoder-fix-506.md) §2.2, repaired) | `O(nL log L)` | `C0 = 10^13` | no | imported (`h`-correct) |
| count-2 odd / count-3 non-equilateral | pair-list rows (a),(b),(d) (repairs2 §2.4) | `O(nL log L)` (`+L^9` for (d)) | `C0 = 10^13` | no | imported (`h`-correct) |
| reflection mates | pair-list row (d) (repairs2 §2.4) | `O(nL log L + L^9)` | `C0 = 10^13` | no | imported (`h`-correct) |
| **anchor class `A_dag`, `400 <= L <= 4^9`** | **anchor align + plurality (Theorem A)** | **`O(nL)`** | **`C0 = 3x10^13`** | **slice cert verified; branch (P-sound) Cor. V.1; `B > L` open** | **proved here** |
| all of `H_10` | yardstick enumerate-all-words (decoder note §8(a)) | `O(nL Q_L + 4^L Q_L L)` | sharp | no | imported (fastest unconditional general) |
| all of `H_10` | Theorem C under `(H-List)` (decoder-fix §4) | `O(nL log L + T_A + T_sep + MnL)` | `C0(k,R) N*` | no | conditional on `(H-List)` |

### 5.2 The `O(nL)`-open class and the uncovered residual

With `H_10 = {S in C_506 : |S| = L}` and `L >= 400`, let

```
COVER_{O(nL)}(L) = (H_V u H_ACAG^bal) u NP1-home,
OPEN_{O(nL)}(L)  = H_10 \ COVER_{O(nL)}(L),
SUPERLIN(L)      = SING u C2odd u C3neq u REFL,
RES(L)           = H_10 \ [ COVER_{O(nL)}(L) u SUPERLIN(L) u A_dag(L) ].
```

`SING` = {a letter of multiplicity 1}, `C2odd`/`C3neq` the pair-list count
classes, `REFL` the reflection-mate family, `A_dag` of §2. `RES(L)` is the
**uncovered-by-any-proved-decoder residual** (the old formula (O)), not the
exact remaining open class of `X10'`. Since `A_dag` and `SUPERLIN` are
subsets of `H_10`, set algebra gives the exact identity and the cover

```
OPEN_{O(nL)}(L) = RES(L) u (A_dag(L) \ COVER_{O(nL)}(L)) u (SUPERLIN(L) \ COVER_{O(nL)}(L)),
OPEN_{O(nL)}(L) subseteq A_dag(L) u SUPERLIN(L) u RES(L).
```

The cover is not an equality: `A_dag` and `SUPERLIN` are not disjoint from
`COVER_{O(nL)}` (the re-audit `full-read-bl-anchor-reaudit-506.md` §3.2
gives an `L = 400` word in `A_dag cap H_V`). An earlier revision stated the
cover as an equality; that was wrong. The pieces separate as follows:

- `SUPERLIN(L)` is decoded only in `O(nL log L)`, or
  `O(nL log L + L^9)` for `REFL` (pair-list rows, `h`-correct, no verified
  certificate). It does not close `O(nL)` `X10'`.
- `A_dag(L)` has an `O(nL)` decoder with a **slice** certificate (tag 11):
  `(P-complete)` and branch `(P-sound)` on `B = L` (Corollary V.1), but
  `(P-sound)` for `B > L` is open (§4).
- `NP1-home` is in `COVER_{O(nL)}` as an `O(nL)` folding row, but only
  partially `(P-sound)`.
- `RES(L)` contains `U2(L)` members with no admissible anchor (e.g. words
  whose every unique 9-mer has `W > 1/20`), the equilateral count-3 and
  large-`g` count-2 cases, and every pair class needing `(H-List)`; no
  `O(nL)` decoder is proved on it.

`X10'` at `O(nL)` is therefore open on all of `OPEN_{O(nL)}(L)` as displayed:
`(P-complete)` is missing on `RES`, and full `(P-sound)` (`B > L`) is missing
on every row, including `A_dag` (whose slice case is Corollary V.1) and the
imported verified rows at their own audited scope. No general lower bound is
claimed.

### 5.3 Fastest proved method for truths not covered

Unconditional, sharp samples, every primitive truth: the yardstick decoder
`O(nL Q_L + 4^L Q_L L)` with `Q_L <= 9*4^9 L^8` (imported decoder note
§8(a)). Conditional on `(H-List)`: Theorem C (imported, repaired). No `O(nL)`
method is proved on `RES(L)`; on `OPEN_{O(nL)}(L)` the only `O(nL)` decoder is
`A_dag`'s slice certificate. Theorem 6.1 of the pairlist note (one-way
convolution reduction, repaired by the second run in repairs2 §2.6) is not
a lower bound. A failed construction is not an impossibility proof.

## 6. Finite verifier

`python3 docs/research/verify_506_full_read_bl_anchor.py` (standard library
only; exact `Fraction`/integer arithmetic; no Monte Carlo, no floating
point). It checks: `q3 = 11/8192`; the density bound `>= 0.7` at `L = 400`
including the primitivity loss and the existence-based admission witness;
`pT >= 0.63`; the vote gap `>= 2891/6000`; the packet constant
`2.38 x 10^13 <= 3x10^13`; `u = ceil(t)+45` with the rational `ln L`
threshold; both Hoeffding slopes (`gap^2/2` for votes, `gap^2/8` for
margins); the admission bound for the family and Proposition U instance
(primitive, unique anchor, `W <= 1/20`, not-`R1` with three non-loop exits,
counts, exact `W_1`, fold totals); the reflection-mate no-unique-9-mer
instance; the `|g|L <= 3nL` envelope; `2^45 >= 3x10^13`; `k_a = 6` brackets
at `L = 400`.

Recorded output 2026-12-12 (after the audit repairs):

```
[ok] e bounds: 2.718 < e < 2.72 (exact partial sum + geometric tail)
[ok] q3 = P[Bin(9,1/4)>=7] = 11/8192 (exact)
[ok] density: 1/60 + (L-2)/60^3 <= 1/20 at L=400 (exact)
[ok] density: comparison graphs are forests for every j at L=400
[ok] density: P[S primitive in A_dag(400)] >= 0.7299 - 4^-190 >= 0.7
       density bound = 0.7299 (primitivity loss < 4^-190)
[ok] existence repair: audit witness primitive, W_0 unique <= 1/20, least unique > 1/20, some unique <= 1/20
       witness: W(window 0) ~ 4.785e-06; W(least unique) ~ 0.483898; min unique W ~ 2.327e-07
[ok] pT = (19/20)^9 >= 0.63 (exact integers)
[ok] vote gap = 1097/2000 - 1/15 = 2891/6000 (exact)
[ok] C0: 14000*17/1e-8 = 2.38e13 <= 3e13 (exact integers)
[ok] 2^45 >= 3e13 (exact)
[ok] u=ceil(t)+45: u+14 <= t+60 and 17(t+lnL) >= t+60 for t>=3, lnL>=5
[ok] slice (P-sound): 3e5(u+lnL) >= 14000(u+14) at u=3, lnL=5 (exact)
[ok] rational ln bounds: 5 < ln 400, ln(4^9) < 13, ln(3*4^9) < 14
[ok] vote slope 14000*400*gap^2/2 >= 650000 (exact)
[ok] margin slope 14000*400*gap^2/8 >= 160000 (exact)
[ok] union bounds at u=3: slope*(u+14) >= 0.7(u+2)+14 (exact)
       slopes: vote 650057.4, margin 162514.4
[ok] family S_L: primitive, anchor A^9 unique, W <= 1/20 at L=400,1600 (exact)
[ok] U2 member L=400: primitive, anchor unique, W <= 1/20 (exact)
[ok] U2 member: not R1 (C^8 has loop + 2 G + 1 A exits; 3 non-loop)
[ok] U2 member: no singleton (counts A,C,G,T = 9,389,2,0)
[ok] U2 member: W_1 = 247588048/660969 > 40 = L/10, so not (H)
[ok] U2 member: all folds h in {1,2,4,5,8} strict majority, total 11 != 1
[ok] U2 member: H_ACAG vacuous at L=400 (<1600), directly G-count 2 < 50
[ok] U2 member: NP1-home vacuous at L=400 (<2000)
[ok] reflection mates L=30: every 9-mer count >= 3, none unique (exact)
[ok] envelope |g|L <= 3nL for n >= L (exact)
[ok] k_a(400) = 6 via 2.718^6 > 400 > 2.718^5 (exact integers)
OK: all full-read B=L anchor checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the proofs above and the imported audited
facts.

## 7. Limitations

- Theorem A is `(P-complete)` on `A_dag` only, with slice certificate
  (tag 11); the branch's slice `(P-sound)` is Corollary V.1, but full
  `(P-sound)` against `|S| > L` is open, so the branch cannot yet be
  scheduled unconditionally in the shared selector.
- `A_dag(L) = emptyset` for `L > 4^9` (proved); density `>= 0.7` is proved
  only at `L = 400` (formula `1 - L q3/2 - L/4^9` goes negative past
  `L ~ 1100`); nonemptiness for all `400 <= L <= 4^9` is the explicit family.
- The `O(L^2)` selection is absorbed only because the spectrum threshold
  has `n >= 14000*17 L = 238000 L`; the argument uses `h = L` through the
  front end.
- Near-periodic total `>= 2`, marginal band, `R2` bias/concentration, and
  `(H-List)` stay at their imported open scopes. No Lean, no manuscript
  change, no milestone completion, no general lower bound. Exactly
  `eps = 1/20`.

## 8. Repairs after the independent audit

The independent audit at `2ad6943d` found four substantive items; this
revision fixes them as follows (all other claims stay at their stated
status).

1. **Density/admission (Proposition D).** `A_dag` now uses existence-based
   admission: some unique 9-mer with `W <= 1/20` (the decoder picks the
   lexicographically least admitted witness). The audit's `L = 400` witness
   is admitted under this rule but not under the old least-unique rule; the
   witness is checked exactly in §6. Discovery without the truth is
   `O(L^2)` from the exact spectrum counts (at most `L` unique candidates),
   absorbed at the threshold. The Markov proof now bounds `W(W_0)` directly
   and subtracts the primitivity loss `< 4^-190`, giving
   `>= 0.7299 - 4^-190 >= 0.7`.
2. **Margins and exponent.** The margin check `m_j >= n gap/2` is charged to
   Hoeffding with deviation `gap/2`, exponent `gap^2/8` (not the vote
   exponent `gap^2/2`); the vote and margin unions are each bounded by
   `2^{-(u+2)}`. `u = ceil(t)+45` is an integer. The threshold is the
   rational `14000 L(u+14)` (since `ln L <= 13` on the range and
   `ln L > 5` for `L >= 400`), avoiding an exact comparison against the
   irrational `ln L`. `C0 = 3x10^13` is rechecked and remains conservative
   (`2.38x10^13` suffices; the audit notes `10^13` would already work at
   `L >= 400`).
3. **Tag 11.** Theorem V now claims `(P-complete)` on the slice; the
   branch's slice `(P-sound)` is written as Corollary V.1 (it is not a
   verifier-soundness claim: `VERIFY_u` has none by Definition V). Full
   `(P-sound)` for `B > L` stays explicitly open.
4. **Formula (O).** Replaced by the `O(nL)`-open class
   `OPEN_{O(nL)} = H_10 \ [(H_V union H_ACAG^bal) union NP1-home]` and the
   uncovered-by-any-proved-decoder residual `RES`; the superlinear rows
   `SING union C2odd union C3neq union REFL` and the slice-only `A_dag` are
   separated from `RES` in §5.2.

Minor audit corrections applied in the same pass: the `U2(400)` member's
`R1` failure has three non-loop out-edges (two `G`, one `A`), exact
`W_1 = 247588048/660969 > 40`, and the `H_ACAG`/`NP1-home` classes are
vacuous at `L = 400`; Theorem A now says "wrong non-default output" (the
default `A^L` is an abstention).

## Ledger

- **Question.** At `B = L`, `L >= 400`, `eps = 1/20`: does anchor alignment
  (unique well-separated `k = Theta(log L)` word found without the truth,
  per-read hash location in `O(L)`, per-position plurality, shared-`VERIFY_u`
  certificate) give an `O(nL)` `(P-complete)` decoder at
  `N <= C N*` with absolute `C`, and for how large a class? Which truths
  have such an anchor, how is it found, what is the 5%-noise error, where
  do anchor-less (near-periodic, repeat-rich) truths go, what is fastest
  elsewhere, and what stays open?
- **Result.** Yes on `A_dag` (some unique 9-mer, `W <= 1/20`): `O(nL)`,
  `C0 = 3x10^13`, tag-11 `(P-complete)` and branch `(P-sound)` on the slice
  (Theorems A, V, Corollary V.1); `(P-sound)` for `B > L` is open. Anchor
  found from the exact 9-mer spectrum (imported front
  end) without the truth; per-read location by exact search (`pT >= 0.63`,
  false `<= W <= 1/20`); plurality gap `2891/6000`. Coverage: nonempty for
  all `400 <= L <= 4^9` (family), density `>= 0.7` at `L = 400` (existence
  admission, primitivity loss subtracted), an explicit `U2(400)` member
  (first `O(nL)` step inside `U2`), empty past `4^9`. Anchor-less routing
  proved: total-1 near-periodic (folding) and reflection mates (pair-list
  (d)); the rest is `OPEN_{O(nL)} = RES union (A_dag \ COVER) union
  (SUPERLIN \ COVER)`, contained in `A_dag union SUPERLIN union RES`.
  Fastest general proved: exponential yardstick (unconditional) / Theorem C
  (conditional on `(H-List)`).
- **Epistemic class.** Analytical research note with finite exact
  verification, repaired after an independent audit. Proved here:
  existence-based admissibility, Propositions F, D, E, N, R, U,
  Theorems A, V, the `gap^2/8` margin bound and the `C0`/`u` arithmetic.
  Imported at audited statements: spectrum front end, `N*` sandwich, `U2`
  formula/census, pair-list rows, `G*` soundness, shared verifier. Verified
  finite: §6 instances. Labelled conjecture: `(H-List)` polynomial bound.
  Open: `O(nL)` on `RES(L)`, `(P-sound)` at `|S| > L`, `O(nL)` all-lag
  correlation. Not an independent audit, no Lean, no milestone claim.
- **Assumptions.** Exactly `eps = 1/20`; `B = L` slice with slice promise;
  primitive circular singleton-fibre truths (`h = L`); `n` iid uniform-start
  oriented reads; word-RAM with `Omega(log n)`-bit words; imported fronts
  at audited scope.
- **Evidence.** Proofs in §§2-5; verifier output in §6 (exact
  `Fraction`/integer checks; density with primitivity loss and the
  existence-admission witness; both Hoeffding slopes; family/`U2`/reflection
  instances; envelope, `k_a`, constant arithmetic); repair list in §8.
- **Failed approaches.** Approximate-match anchors with fixed separation
  from *all* windows (impossible: adjacent windows are within distance 2;
  repaired by the weight `W` with no exemption needed). Long anchors
  `k =omega(1)` (no `O(nL)` exact-spectrum front end past width 9;
  spectrum+`o(L)` lags refuted for excursions). Unique Anchor without
  weight cap (far-window false matches diverge with `L`; repaired by the
  `1/20` admission). Single structural certificate (loses branch soundness;
  repaired by tag multiplexer, following the `SHORT` precedent). Treating
  the Markov bound on `W_0` as a bound on the least unique 9-mer (false; the
  §6 witness; repaired by existence admission). Treating `VERIFY_u`
  acceptance as soundness (Definition V assumes none; the branch's slice
  `(P-sound)` is Corollary V.1, not a property of the verifier). Treating
  the `O(nL log L)` pair-list rows as closing
  `O(nL)` `X10'` (they are separated in `OPEN_{O(nL)}`).
- **Recommended next packet.** (i) Independent re-audit of this repair
  (existence admission and density, `gap^2/8` margins, integer `u`, tag-11
  status, `OPEN_{O(nL)}`/`RES`). (ii) Longer anchors (`k ~ c log L`) with an
  `O(nL)` discovery front end to cover `L > 4^9` and raise large-`L`
  density. (iii) `(P-sound)` for the anchor branch at `|S| > L` (the slice
  case is Corollary V.1). (iv) `O(L log L)` separator search to restore
  `O(nL log L)` pair-list times. (v) Attack `(H-List)` gaps.
- **Branch and commit.** `research/506-s49-anchfix-20261212`, based on
  `origin/optimal-noisy` at `bb8baed`; this note and its verifier committed
  on it (signed commits, no merge commits). Not merged.
