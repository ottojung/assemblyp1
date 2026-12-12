# An `O(nL)` decoder at `B = L` for every primitive truth: exact coverage map, a unique-letter decoder at `O(nL log L)`, a spectrum+pair counterexample at `L = 15`, and the conditional pair-list decoder (#506)

Status: **research note, audited (full-read-bl-decoder-audit-506.md, 94b42a5): Theorem R PASS; Theorem U FAIL as written (step 2) and Theorem C's union bound needs repair, both repaired in full-read-bl-decoder-fix-506.md; the title overclaims O(nL) for every primitive truth**, session 49, 2026-12-12, branch
`research/506-s49-bldec-20261212`, based on `origin/optimal-noisy` at
`4bd54f3` (newest tip, pulled first). It works only on the `B = L` slice at
exactly `eps = 1/20`. It does **not** solve milestone 2, does not discharge
`X10'`, and claims no general lower bound. New proved items: a unique-letter
decoder at the sharp sample scale in `O(nL log L)` time (Theorem U, §3,
incl. all balanced excursions), an infinite reflection-mate family refuting
"spectrum+pair determines the word" together with the first such pair at
`L = 15` (Theorem R, §4), and an assembled conditional pair-list decoder
with explicit constants and an exact statement of its one open hypothesis
(Theorem C, §5). The unconditional `O(nL)` decoder for every primitive
truth remains open; §2 maps exactly what is covered, §7 states the exact
blockers, and §8 gives the fastest general methods proved, with exact
running times. No Lean, no manuscript or slide change.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator receives neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output). This packet is the `(P-complete)` half of `X10'` at `B = L`:
an estimator for every primitive length-`L` truth, `n >= C0 N*(L,L,delta)`,
success probability `>= 1 - delta/C0`, absolute `C0`, knowing `h = L`
only through the slice promise `B = L`.

Sources read and used, at their audited statements unless flagged:
`full-read-bl-certificate-506.md` on
`origin/research/506-s49-blcert-20261212` at `eb9e9fb` (unaudited:
`(P-sound)` of `X10'` via dense branch `G*`, `C0 = 2^42`; `(P-complete)`
reduced to an `O(nL)` decoder at `N*(L,L) <= 15000 L(3 + ln L)`);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) with
[full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md)
(`10^-8 L(t+lnL) <= N*(L,L,delta) <= 15000 L(t+lnL)`; exact order-`<=9`
counts at `n >= 14000 L(t+lnL)`; order-`<=9` uniqueness Theorem 4.3);
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
with its audit ( `O(nL)` `9`-mer front end, fixed-width spectrum
obstruction Theorem B, fixed-placement pair route);
[alignability-split-full-read-506.md](alignability-split-full-read-506.md)
with [alignability-split-audit-506.md](alignability-split-audit-506.md)
(alignment under `(H)`; failed dispatch);
[full-read-dispatch-506.md](full-read-dispatch-506.md) with
[full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md) (R1
certificate, coverage `{R1} union {L>=100,(H)}`);
[full-read-blocks-506.md](full-read-blocks-506.md) with
[full-read-blocks-audit-506.md](full-read-blocks-audit-506.md) (balanced
four-block decoder, excursion lag-query obstruction) and
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) with its
audit (ACAG branch not `(P-sound)` for `|S| > L`);
[full-read-degeneracy-sharp-rate-506.md](full-read-degeneracy-sharp-rate-506.md)
with [full-read-degeneracy-audit-506.md](full-read-degeneracy-audit-506.md)
(pair counts at `h = L` audited; `h > L` clause rejected);
[full-read-coupled-guard-506.md](full-read-coupled-guard-506.md) with its
audit (nearest-window adaptation refuted);
[pair-spectrum-phase-ambiguity-506.md](pair-spectrum-phase-ambiguity-506.md),
[pair-class-decoder-506.md](pair-class-decoder-506.md) with
[session49-decoder-pinning-audit-506.md](session49-decoder-pinning-audit-506.md)
§6 corrected statements (pair front end constant `160`, conditional
decoder constants `C(r)`, integral-phase lister with lift caveat,
`L = 12` binary triple collision, full-support triple separation);
the near-periodic sequence
[near-periodic-full-read-506.md](near-periodic-full-read-506.md) /
[near-periodic-repair-506.md](near-periodic-repair-506.md) /
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) /
[near-periodic-align-506.md](near-periodic-align-506.md) /
[near-periodic-decline-506.md](near-periodic-decline-506.md) /
[near-periodic-final-506.md](near-periodic-final-506.md), each with its
audit (folding given the period; total-1 home class end-to-end `O(nL)`;
marginal/total->=2 open), and the marginal note on
`origin/research/506-s49-npmarg-20261211` at `f42723a` (unaudited:
marginal band and high-frequency total `>= 2` closed at realised
`h* = 1`, score-margin closure elsewhere);
`shared-verify-composition-506.md` on
`origin/research/506-s49-vshared-20261212` at `62c0b7f` (unaudited:
shared `VERIFY_u`; selector on `R4 union W_R1 union H_gamma3` with
`C = 2x10^15`, and at `B = L` on `H_V union H_ACAG^bal` with
`C_BL = 3x10^14`, `H_V` lying in R1);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definitions P/V,
`X10'`, `X5` items 1-4).

Companion bounded verifier:
[`verify_506_full_read_bl_decoder.py`](verify_506_full_read_bl_decoder.py)
(standard library only; exact `Fraction`/integer arithmetic; the single
Monte Carlo block is labelled corroboration only). Recorded output is in
§9. Two further exact exhaustive computations (DNA `L = 12,13,14`
spectrum+pair injectivity and DNA pair-only class census `L <= 14`) were
run with a small exact C program (integer signatures, canonical
representatives); their method and counts are stated in §6 and cross-checked
against the shipped Python verifier at `L <= 11` / `L <= 8`.

Labels: **proved** (argument here), **imported** (proved in an audited
note named), **verified finite** (exact bounded computation, evidence
only), **MC** (Monte Carlo corroboration), **open**, **conjecture**
(labelled, unproved).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`M = K^-1` (`59/56` diagonal, `-1/56` off), `alpha = 59/56`,
`t = log2(1/delta) >= 3`, and `S` is a primitive circular DNA word of
length `h = L >= 2` (singleton fibre automatic, yardstick Lemma 1.1).
`Q_L = sum_{r<=9} 4^r L^{r-1} <= 9 * 4^9 L^8` is the order-`<=9` query
count of the yardstick note.

- **Coverage map (§2).** The proved unconditional coverage at `B = L` is
  exactly: all truths for `L <= 9`; R1-rigid truths (Euler branch);
  `(H)`-alignable truths for `L >= 100` (modulo the alignment work guard);
  balanced four-block truths `H_ACAG^bal` for `L >= 1600`; the
  near-periodic total-1 home class for `L >= 2000`; **and, new here,
  every word with a letter of multiplicity exactly 1, at `O(nL log L)`
  time** (Theorem U). The shared-verifier composition's `B = L` class
  `H_V union H_ACAG^bal` is contained in this union (`H_V subset R1`).
  The remaining proved-uncovered class `U2(L)` (§2.2) still contains
  `Theta(L^2)` explicit classes (doubled-marker excursions; reflection
  mates of §4).
- **Theorem U (§3, proved here from the imported pair front end).** Every
  primitive length-`L` truth with a unique letter is decoded at
  `n >= 160 L(u + 1 + log2(2L))` reads, error `<= 2^-u`, in worst-case
  `O(nL log L)` time; in packet form, `C0 = 10^13` and success
  `>= 1 - delta/C0` at `n >= C0 N*(L,L,delta)`. The branch abstains
  unless the rounded pair data exhibit the unique-letter pattern; on
  the slice `|S| = L` a wrong output is contained in the pair-rounding
  error event (slice-soundness).
  All balanced excursions lie in this class, closing that family at
  `O(nL log L)` (the `O(nL)` lag-query obstruction of the blocks note is
  not contradicted: it governs `o(L)`-lag decoders, this decoder uses
  all lags via FFT).
- **Theorem R (§4, proved here).** Spectrum+pair does **not** determine
  the word in general: for every `L >= 30`, `L != 38`, the two sparse
  three-marker words with cyclic gap multisets `(9,10,L-19)` in opposite
  orientations are primitive, in distinct rotation classes, with
  identical `9`-mer spectra and identical labelled pair data, pair class
  exactly these two classes, both in `U2(L)`, separated by the single
  triple moment at offsets `(0,9,19)` pattern `CCC`. The first
  spectrum+pair collision (any `L`) is at `L = 15` (gap multisets
  `(4,5,6)`; verified finite, §9): spectrum+pair is injective on DNA
  primitive classes for `L <= 14` (exact exhaustive, §6) and fails at
  `L = 15`.
- **Theorem C (§5, assembled; conditional).** Given a pair-class lister
  running in `T_A` time producing `M` classes, the pair+moment decoder
  (pair front end `O(nL log L)`; sequential separator tests of order
  `<= 9`, each `O(nL)`; separators found by comparing candidate count
  vectors) decodes every truth at
  `n >= max{160 L(u+2+log2(2L)), C(R) L(u+2+log2(2M))}`, error
  `<= 2^-u`, time `O(nL log L + T_A + M * 4^9 L^9 + M nL)`, where
  `R <= 9` is the largest separator order used and `C(r)` are the
  pinning-audit constants (`C(3) = 101.59...`, `C(4) = 197.60...`,
  `C(9) = 1662.04...`, exact in §9). Separation by order `<= 9` always
  exists (yardstick Theorem 4.3); order `<= 3` suffices under full
  Fourier support (re-derived §5.2). The single open hypothesis is
  `(H-List)`: a polynomial-time pair-class lister (§6). Under
  `(H-List)` with `M = L^{O(1)}` the sample count is
  `O(L(u + ln L)) <= C0 N*(L,L,2^-u)` with an explicit `C0(k,R)` (§5.3).
- **Fastest general methods proved (§8).** Unconditional, sharp samples:
  estimate all order-`<=9` counts and search, time
  `O(nL Q_L + 4^L Q_L L)` with `Q_L <= 9*4^9 L^8`. Conditional on
  `(H-List)`: Theorem C. `O(nL)` is proved only on the subclasses of
  §2; the exact blockers are §7. **No `O(nL)` decoder for every primitive
  truth is proved, and no general lower bound is claimed** (a failed
  construction is not an impossibility proof).

## 1. Setting and imported interfaces

### 1.1 Read law and pair data

`S` primitive circular of length `L`; a read is `Y_x = S_{x+R}` for
uniform `R in Z_L`, each coordinate then through `K`. Every read is a
full noisy rotation of `S`; this is special to `B = L` and is used in
every expectation below. Labelled pair counts
`Q_d(a,b) = #{x : S_x = a, S_{x+d} = b}`. Pair-class of `S`: words with
identical `Q_d(a,b)` for all `d,a,b`, modulo rotation.

### 1.2 Imported proved inputs (audited statements)

- **Yardstick counts (X5).** `10^-8 L(t+lnL) <= N*(L,L,delta) <=
  15000 L(t+lnL)`; at `n >= 14000 L(t+lnL)` all order-`<=9` one-hot
  counts at distinct offsets are recovered exactly w.p. `>= 1-delta`
  (event `(C)`), and order-`<=9` counts determine the word up to
  rotation (Theorem 4.3 there).
- **Pair front end (pinning audit §6(2), corrected).** At
  `n >= 160 L(u + 1 + log2(2L))` all `16L` labelled pair counts are
  recovered exactly w.p. `>= 1 - 2^-u`, computed in `O(nL log L)` word
  operations (16 cyclic correlations by FFT; upper bound audited at
  `h = L`).
- **Moment tests (pinning audit §6(2)).** For an order-`r` count at fixed
  distinct offsets/pattern, the `x`-summed inverse-channel statistic
  rounded at `n >= C(r) L(u + 1 + log2(2 N))` is exact for `N` tests
  w.p. `>= 1 - 2^-u`, with `C(r) = 4(2 r^2 alpha^{2r} + 2 alpha^r/3)`;
  one test costs `O(nL)`.
- **Spectrum front end (bldecode3 Theorem A1).** Exact cyclic
  `min(9,L)`-mer counts in `O(nL)` time at `n >= 14000 L(u+lnL)`.
- **Dispatch/alignment/blocks/near-periodic.** As in §2 table; each
  imported at its audited statement including caveats (alignment work
  guard needs the sum hypothesis for its abort bound; near-periodic
  folding given the selected period, total-1 home class end-to-end).

## 2. Exact coverage map

### 2.1 Covered classes

`k_s = min(9,L)`, `k_a = max(1, ceil(ln L))`, `beta = 29/813`,
`W_d(S) = sum_x beta^{H_{k_a}(x,d)}`, `(H)`: `max_{d!=0} W_d <= L/10`.
R1: every vertex of the `k_s`-de Bruijn multigraph has at most one
non-loop out-edge counted with multiplicity.

| Class | Decoder | Time | Samples | Status |
|---|---|---|---|---|
| all primitive, `L <= 9` | `L`-mer spectrum | `O(nL)` | `14000L(t+lnL)` | imported audited |
| R1 (all `L`) | Euler | `O(nL)` | `14000L(u+lnL)` | imported audited (dispatch Thm A/B) |
| `(H)`, `L >= 100` | alignment | `O(nL)`* | `500(t+lnL)` | imported audited; *abort bound needs sum hyp. |
| `H_ACAG^bal`, `L >= 1600` | blocks (§4 of blocks note) | `O(nL)` | `24000L(t+lnL)` | imported audited |
| near-periodic total-1 home, `L >= 2000` | folding | `O(nL)` | `C L(u+lnL)` | imported audited (final note, repaired) |
| **unique letter (any `L`)** | **pair read-off (Thm U)** | **`O(nL log L)`** | **`160L(u+1+log2(2L))`** | **proved here §3** |
| full-support words | pair+triple (Thm C, R=3) | `O(nL log L + T_A + ...)` | sharp | conditional on (H-List) |

The `B = L` composition class `H_V union H_ACAG^bal` of the shared-verifier
note satisfies `H_V subset R1` (alignment-promise-check audit), hence is
contained in the union above. The near-periodic marginal note
(`f42723a`, unaudited) would additionally close the total-`>=2`
high-frequency and marginal cases at realised `h* = 1` (and under a
score-margin premise at `h* >= 2`); it is **not** counted as proved
coverage here.

### 2.2 The proved-uncovered remainder

Modulo the alignment work guard, the audited remainder before this note
is `U(L) = {not R1} cap ({L<100} union {not (H)})`
(blocks note Theorem 1, audited), with the near-periodic total-1 layer
`NP1` conditional on read-based selection (now proved end-to-end on its
home class by the final note: selection plus folding, total rounded
`= 1`). After Theorem U the proved-uncovered class is

```
U2(L) = { not R1 } cap ( {L<100} union {not (H)} )
        cap { no letter of multiplicity 1 } \ ( H_ACAG^bal union NP1-home ),
```

empty for `L <= 9`. `U2(L)` is nonempty for all large `L`: it contains
the `Theta(L^2)` balanced doubled-marker excursions
`A^{a1} C^2 A^{a2} G^2 A^{a3} T^2` (`a_i >= ceil(L/8)`: `not R1` by three
`A^8` exits for `L` large, `not (H)` by the repeat argument,
no unique letter, not in `NP1` since every fold `h <= H_max` has total
defects `6 != 1` — finite instance checked §9, general argument in
blocks §2.3 pattern) and the `Theta(L^2)` reflection mates of §4
(distinct gap triples `>= 9` summing to `L`, two orientations each).
No `O(nL)` decoder is proved on `U2(L)`; Theorem C decodes it
conditionally on `(H-List)`.

## 3. The unique-letter decoder (proved here)

**Theorem U.** *Let `S` be primitive circular of length `L >= 2` with
some letter `X` occurring exactly once. Let `u >= 3` and
`n >= 160 L(u + 1 + log2(2L))`. The estimator: (1) estimate all labelled
pair counts by the imported FFT front end and round; (2) if exactly one
letter `X` has rounded count `1` (from rounded `Q_0`), continue, else
abstain; (3) for each `d`, if exactly one letter `a` has rounded
`Q_d(X,a) = 1` with the other three `0`, set `W_d = a`, else abstain;
(4) output the rotation class of `(W_0,...,W_{L-1})`. Then:*
- *(completeness) if `S` has a unique letter, the output is `[S]` with
  probability `>= 1 - 2^-u`;*
- *(slice-soundness) for every primitive length-`L` truth, a wrong
  output (not `[S]`) occurs with probability `<= 2^-u` (with the
  unshifted exponent; `<= delta/C0` in packet form below);*
- *worst-case time `O(nL log L)` word operations for every `n >= 1`.*

*Proof.* On the pair front-end good event (probability `>= 1 - 2^-u`,
imported §1.2) every rounded count equals `Q_d(a,b)`. If `X` occurs
once, at position `p`, then `Q_d(X,a) = 1[S_{p+d} = a]`: exactly one
`a` has value `1`, namely `S_{p+d}`; steps (2)-(3) pass and the read-off
word is the rotation of `S` starting at `p`. If `S` has no unique
letter, step (2) abstains on the good event (rounded `Q_0` shows no
count `1`); if `S` has a unique letter but the rounded `X`-row fails
the pattern of step (3), that is also contained in the bad event.
Hence any wrong output — and any output at all when the truth has no
unique letter — requires failure of the good event, probability
`<= 2^-u`: this is slice-soundness on `|S| = L` (the argument uses
`h = L` through the front end's expectations; for `|S| > L` the
window-law expectations differ and no claim is made). Time: front end
`O(nL log L)` (imported); steps (2)-(3) are `O(L)` table scans,
absorbed for `n >= 1`. For `n = 0` there are no reads and the estimator
abstains after the `O(L)` header check; the `O(nL log L)` bound is
stated for `n >= 1` as in the scope lock. []

*Packet form.* Take `u = t + 44` (`2^-u <= delta / 10^13` since
`2^44 >= 10^13`, exact §9). The threshold
`160 L(t + 45 + log2(2L)) <= 2720 L(t + ln L) <= 10^13 N*(L,L,delta)`
(using `log2(2L) <= 1 + (100/69) ln L` from `ln 2 >= 0.69`, exact §9,
and `N* >= 10^-8 L(t+lnL)`), so with `C0 = 10^13` the estimator succeeds
with probability `>= 1 - delta/C0` at every `n >= C0 N*(L,L,delta)`.

*Corollary (excursions).* Every balanced excursion
`A^{a1} C A^{a2} G A^{a3} T` (either marker orientation) has three
unique letters, hence is decoded by Theorem U in `O(nL log L)` time at
the sharp scale. This does not contradict the blocks note's Theorem 4
obstruction (spectrum + `q = o(L)` adaptively chosen lags insufficient):
Theorem U estimates **all** lags by FFT. Whether excursions admit an
`O(nL)` decoder is open (§7).

*Remark.* The read-off is the `O(L^2)` direct recovery recorded in
pair-class note §5.1 (Proposition 3.2 there); Theorem U assembles it
with the audited front-end constants, the abstention checks, and the
packet-form `C0`. Finite corroboration: exhaustive `L <= 8` (§9 block B)
and a fixed-seed Monte Carlo end-to-end run at `L = 16` (§9 block I,
labelled MC).

## 4. Reflection mates: spectrum+pair does not determine the word (proved here)

**Theorem R.** *Let `L >= 30`, `L != 38`, gaps `(g1,g2,g3) = (9,10,L-19)`
(distinct, `>= 9`, sum `L`). Let `S` have `C` at three positions with
cyclic gaps `(g1,g2,g3)` and `A` elsewhere, and `S'` the same with gaps
`(g1,g3,g2)`. Then: (i) `S,S'` are primitive, in distinct rotation
classes, `S'` a rotation of the reversal of `S`; (ii) `S,S'` have
identical cyclic `9`-mer spectra and identical labelled pair counts;
(iii) the pair class of `S` is exactly `{[S],[S']}`; (iv) `S,S' in
U2(L)`; (v) the triple moment at offsets `(0,9,19)`, pattern `CCC`, has
count `1` in `S` and `0` in `S'`.*

*Proof.* (i) A nontrivial period shift preserves the 3-point `C`-set,
hence rotates the gap sequence; distinct gaps force the identity, and
letter counts (one `C`-block structure with three isolated `C`'s)
exclude a repetition factor. The cyclic gap sequences `(g1,g2,g3)` and
`(g1,g3,g2)` are not cyclic rotations of each other (distinct entries),
and reversal sends one to the other.
(ii) Spectrum: gaps `>= 9` means every length-9 window contains at most
one `C`. The windows are `A^9` (count `L - 27`) and, per marker and per
offset `j = 0..8`, `A^j C A^{8-j}` (count `3` each) — depending only on
the marker count `3`. Pair counts: `Q_d(C,C)` is the ordered-difference
multiset of the `C`-set, `{g1,g2,g3,L-g1,L-g2,L-g3}` (each once;
distinctness uses `L >= 30`, `L != 38`, so no `g_i = L/2` and no
coincidences among the six values). Then
`Q_d(A,C) = 3 - Q_d(C,C)`, `Q_d(C,A) = 3 - Q_d(C,C)`,
`Q_d(A,A) = (L-3) - Q_d(A,C)`, all other letters `0` — all forced by the
gap multiset, identical for both orientations.
(iii) Any word with the same pair signature has letter counts
`(L-3,3,0,0)` (from `Q_0`), hence is determined by its `C`-set, which
has the same ordered-difference multiset. By the three-point turnpike
lemma below the gap multiset is `{g1,g2,g3}`, leaving exactly the two
orientations.
(iv) `not R1`: vertex `A^8` has three non-loop exits `A^8C` counted
with multiplicity (one per marker; checked `L = 30,1600` §9).
`not (H)`: at shift `d = 1`, `H_{k_a}(x,1) = 0` whenever both windows
avoid markers; at most `6 k_a` starts are bad (each marker lies in at
most `k_a` starts of each window), so `W_1 >= L - 6 k_a`. This exceeds
`L/10` iff `k_a < 3L/20`; since `k_a <= ln L + 1 < 3L/20` for
`L >= 30` (at `L = 30`: `ln 30 + 1 < 4.41 < 4.5 = 3*30/20`, using
`ln 30 < 3.41` from `e > 2.7`; the gap `3L/20 - ln L - 1` is increasing
for `L > 20/3`), `(H)` fails.
No unique letter (`C`-count `3`). Not in `H_ACAG^bal` (`G`-count `0`).
Not in the near-periodic total-1 home class: for `L < 2000` that class
is empty; for `L >= 2000` and every fold `h <= H_max` each residue class
has `>= sqrt(L ln L) > 6` positions of which at most `3` are markers, so
the folded majority is `A^h` and the total defect count is `3 != 1`.
(v) Offsets `(0, g1, g1+g2) = (0,9,19)`, relative marker positions
`{0,9,19}` in `S` and `{0,9,L-10}` in `S'` (gaps `(9,L-19,10)`). In `S`:
start `0` gives `CCC`; start `9` needs `18` to be a marker (it is not);
start `19` needs `28` (not a marker for `L >= 30`). Count `1`. In `S'`:
start `0`: `+9` is a marker, `+19` is not (`19 != L-10` since `L != 29`,
and `19 != 0,9`); start `9`: `+9 = 18` is not a marker (`18 != L-10`
since `L != 28`); start `L-10`: `+9 = L-1` is not a marker. Count `0`.
[]

**Lemma (three-point turnpike on `Z_L`).** *For `L >= 30`, `L != 38`,
the ordered-difference multiset of a 3-point subset of `Z_L` with
distinct gaps `(9,10,L-19)` determines the gap multiset.* Proof: the
difference multiset is `{g_i} union {L-g_i}` with complementary pairs
`{9,L-9}, {10,L-10}, {L-19,19}`. A candidate gap triple picks one
element per complementary pair; flipping a subset `T` changes the sum
by `sum_{i in T} (L - 2 g_i)` with values `L-18, L-20, 38-L`. No
nonempty proper subset sums to `0` for `L >= 30`, `L != 38` (singletons
nonzero; pairs give `2L-38, 20, 18`; the full set gives `L`), so the
only triple summing to `L` is the gap triple itself. []

**Sharpness (verified finite).** The smallest spectrum+pair collision
is at `L = 15`: `C` at `{0,4,9}` vs `{0,4,10}` (gaps `(4,5,6)` vs
`(4,6,5)`), identical `9`-mer spectrum and pair data, primitive,
reversal mates, triple-separated (§9 block E). Exhaustive DNA census
(§6) shows no spectrum+pair collision for `L <= 14`. Finite instances
with gaps `(4,5,L-9)` collide for every `15 <= L <= 29` (§9). Hence no
decoder using only the exact spectrum and exact pair data (in
particular no spectrum+pair lister of any runtime) is correct on the
whole class; triple (or higher) moments are necessary already on this
explicit family. This is a route refutation, not a lower bound against
other statistics.

## 5. The conditional pair-list decoder (assembled)

### 5.1 Statement

**Hypothesis (H-List).** There is a deterministic lister which, from
the exact labelled pair counts `Q`, outputs representatives of all
`M` rotation classes of the pair class in `T_A` word operations.

**Theorem C.** *Conditionally on (H-List), for every primitive `S`
there is a decoder at exponent `u >= 3` and
`n >= max{160 L(u+2+log2(2L)), C(R) L(u+2+log2(2M))}` (with `R <= 9` the
largest separator order used; `C(r)` as in §1.2) that returns `[S]`
with probability `>= 1 - 2^-u`, in worst-case time*
`O(nL log L + T_A + T_sep + M nL)`,
*where `T_sep <= M * sum_{r=3}^{9} 4^r L^r = O(M * 4^9 L^9)` is the cost
of computing candidate count vectors to find separators.*

*Proof (assembly).* Run the pair front end at exponent `u+1` (error
`<= 2^{-(u+1)}`) and list the `M` pair-class candidates by (H-List);
the truth is among them. While more than one candidate remains, pick
two distinct remaining candidates and find a separating moment of
order `r <= 9` by comparing their exact count vectors (computed from
the candidate words; existence by yardstick Theorem 4.3: distinct
rotation classes have different order-`<=9` count vectors, so some
query separates). Estimate that count from the reads (one `O(nL)`
test, exact rounding by the imported Bernstein bound at exponent
`u+1`) and eliminate candidates inconsistent with the rounded value.
The truth survives every test on the good event; each test eliminates
at least one candidate, so at most `M-1` tests occur. The union bound
over the front end (`2^{-(u+1)}`) and the `<= M` tests (each
`<= 2^{-(u+1)}` by the `log2(2M)` term) gives total error `<= 2^-u` at
the displayed threshold (the `+2` absorbs the two-stage split relative
to the pinning-audit form). Costs: front end `O(nL log L)`; lister
`T_A`; vector computation per candidate at order `r`: at most
`L^{r-1}` offset tuples times `4^r` patterns times `O(L)` positions
`= O(4^r L^r)`, summed over `r <= 9` and `M` candidates; tests
`(M-1) * O(nL)`. []

### 5.2 When order 3 suffices (re-derived)

**Proposition.** *If `S` has full Fourier support (`F(k) != 0` as a
1-hot vector for every `k`), then any two distinct pair-class members
are separated by some triple moment (`R = 3`).*

*Proof.* Write `F'(k) = eps_k F(k)` (pair-data characterisation,
imported from the pair-spectrum note §2, audited). A triple count with
pattern `(c0,c1,c2)` at offsets determining frequencies `(a,b,-a-b)`
gives `F_{c0}(a) F_{c1}(b) conj(F_{c2}(a+b))`. Full support lets us
choose, for each `(a,b)`, letters with all three factors nonzero, so
equality of all triple counts forces `eps_a eps_b conj(eps_{a+b}) = 1`,
i.e. `eps_{a+b} = eps_a eps_b` for all `a,b`. Hence `eps_k = eps_1^k`
and `eps_1^L = 1`, so `F'(k) = w^{rk} F(k)`: `S'` is a rotation of `S`.
[]

In particular the reflection mates of §4 are triple-separated (direct
computation there), consistent with full support off the degenerate
frequencies. Order 3 does **not** suffice in general: the binary
`L = 12` pair of §6 has identical pair and triple counts (imported,
re-verified §9) and is separated at order 4.

### 5.3 Sharpness and instantiations

If `M <= L^k` then `log2(2M) <= 1 + k log2 L` and
`u + 3 + k log2 L <= (2 + 2k)(u + ln L)` (using `u >= 3` and
`log2 L <= (100/69) ln L <= 1.45 ln L` from `ln 2 >= 0.69`), so the
sample bound is `O_{k,R}(L(u+lnL)) <= C0 N*(L,L,2^-u)` with the crude
explicit `C0 = 10^8 * max(320, C(R)(2+2k))` (with `C(R) <= C(9) < 10^5`,
exact §9) — an absolute constant once `(k,R)` are fixed.
Instantiations of (H-List) known today:

- *Integral-phase subfamily* (imported, pinning §6(1)(4)): if every
  pair-class phase ratio is a root of unity, `M <= 2^{tau(L)}
  L^{tau(L)/2}` and a lister runs in
  `O(2^{tau} L^{2+tau/2} phi(L)^2)` — polynomial for prime `L`
  (`O(L^5)`), quasipolynomial in general — **conditional on a supplied
  pair-class element/lift** (pinning §6(4)); unconditional listing is
  the backtracking search, whose node count `V` has no proved
  polynomial bound. Non-integral phases occur already at `L = 7`
  (imported refutation), so this subfamily is proper.
- *Backtracking lister* (imported §5.1 of pair-class note): cost
  `O(VL)`, `V <= 4^L` trivially; no polynomial bound on `V` is proved
  in general. With `T_A = O(VL)` Theorem C is unconditional but its
  runtime is `O(nL log L + VL + M 4^9 L^9 + M nL)` with
  `M, V <= 4^L` — worse than §8(a) unless `V` is small.

For `O(nL log L)` total time one needs additionally `M = O(log L)` and
`T_sep = O(nL log L)`; for `O(nL)` one needs in addition an
`O(nL)` pair front end (§7). Neither is proved.

## 6. The `(H-List)` gap: evidence and exact obstruction

**Finite evidence (verified finite).** DNA pair-class sizes are tiny in
every exhaustive census: max `2` for `L = 6,7,8` (shipped verifier,
exact Python) and max `2,4,2,4,4,4` for `L = 9,...,14` (separate exact
C run: integer signatures, maximal-rotation canonical representatives;
primitive-class counts agree with the Möbius formula, e.g.
`1,397,740` at `L = 12`, `19,172,790` at `L = 14`, cross-checked against
the Python verifier at `L <= 8`). Binary pair classes have max size
`<= 8` for `L <= 16` (imported census). DNA spectrum+pair is injective
for `L <= 14` (shipped verifier `L <= 11`; C runs `L = 12,13,14`:
`1,397,740`, `5,162,220`, `19,172,790` classes, `0` collisions) and
fails at `L = 15` (§4). These are finite computations: evidence only.

**Conjecture (labelled, unproved).** *The pair-class size `M` is at
most `L^{O(1)}` for every primitive DNA word, and the backtracking
lister visits `V = L^{O(1)}` nodes.* No proof and no superpolynomial
counterexample family is known to this note; the integral bound
`2^{tau} L^{tau/2}` covers only the integral subfamily, and the
`L = 7` non-integral phases show the Galois candidate list is
incomplete in general. Triple separation fails in general (binary
`L = 12`, §5.2); order `<= 9` separation is proved (yardstick), so the
only missing input for Theorem C is the lister.

## 7. Why `O(nL)` is not proved: the three exact blockers

1. **All-lag pair front end.** Every sharp-rate pair-statistic route
   above computes all `16L` lag correlations per read: `O(nL log L)` by
   FFT (imported, audited upper bound), `O(nL^2)` direct. An `O(L)`-per-read
   all-lag correlation would give `O(nL)` for Theorem U and for the
   front end of Theorem C. No such algorithm is known; the converse
   reduction from general convolution is **not proved** (audit repair:
   the standard convolution conjecture does not formally imply this
   restricted problem is hard). Labelled conjecture, one-way.
2. **Lag-query adversary (excursions).** Spectrum + `q = o(L)`
   adaptively chosen lag pair counts cannot decode balanced excursions
   (blocks Theorem 4, audited). Theorem U escapes it only by FFT
   all-lag estimation. Any `O(nL)` excursion decoder must therefore use
   a statistic that is not a small set of lags — none is proved here.
3. **Candidate generation.** Without `(H-List)`, the only proved
   general candidate generation is exhaustive search (§8(a)) or
   backtracking with unbounded `V`. Fixed-width spectra are refuted
   for every fixed width (bldecode3 Theorem B, audited), and
   spectrum+pair is refuted as a complete statistic at `L = 15` (§4,
   proved here) — but pair+moment separation plus a lister (Theorem C)
   is not refuted by either.

No general `O(nL)` lower bound is claimed anywhere above: each blocker
is either a labelled conjecture, a query-model obstruction, or an open
listing problem.

## 8. Fastest general methods proved (exact running times)

**(a) Unconditional, sharp samples, every primitive truth.**
Estimate all order-`<=9` counts (yardstick event `(C)`: exact w.p.
`>= 1-delta` at `n >= 14000 L(t+lnL)`; front-end cost `O(nL Q_L)`:
per query per read an `O(L)` `x`-sum), then enumerate all `4^L` words,
compute each word's `Q_L` counts (`O(Q_L L)` per word), output any
match (exists and is `[S]` by yardstick Theorem 4.3). Total worst-case
time `O(nL Q_L + 4^L Q_L L)` word operations,
`Q_L <= 9 * 4^9 L^8`, space `O(nL)` input plus `O(Q_L)` counters.
This is the yardstick decoder with its runtime made explicit; it is
proved and sharp in samples, and exponential in time.

**(b) Conditional (Theorem C).** `O(nL log L + T_A + O(M 4^9 L^9) +
M nL)` under `(H-List)`; with a polynomial lister and `M = L^{O(1)}`
this is polynomial, and `O(nL log L)` iff additionally `M = O(log L)`.

**(c) `O(nL)` subclasses (proved, imported/§3).** `L <= 9` (all truths);
R1; `(H)` with `L >= 100` under the sum hypothesis for the guard;
`H_ACAG^bal` (`L >= 1600`); near-periodic total-1 home class
(`L >= 2000`). Theorem U is `O(nL log L)`, not `O(nL)` (blocker 1).

## 9. Finite verifier

`python3 docs/research/verify_506_full_read_bl_decoder.py` (standard
library only; exact `Fraction`/integer arithmetic except the labelled
MC block). Recorded output 2026-12-12:

```
[ok] pair Bernstein coefficient C(2)=42.3881 < 160 (exact Fraction)
[ok] C(3) in (101,102): 101.5914 (exact)
[ok] C(4) in (197,198): 197.6076 (exact)
[ok] C(9)=1662.04 < 100000 (exact)
[ok] yardstick 8*C_B=13296.3569 <= 14000 (exact)
[ok] ln2 >= 0.69 via (27183/10000)^69 <= 2^100 (exact integers)
[ok] coefficients 5/3<2 and 100/69<2: 160(t+1+log2(2L)) <= 320(t+lnL) (exact rationals)
[ok] C0_U: 320/1e-8 = 3.2e10 <= 1e11 (exact integers)
[ok] 2^44 >= 1e13: error 2^{-(t+44)} <= delta/1e13 (exact)
[ok] 160*17/1e-8 = 2.72e11 <= 1e13: shifted threshold dominated (exact integers)
[ok] order<=9 query count Q(L) <= 9*4^9*L^8 at sample L (exact integers)
[ok] unique-letter words DNA L=2..8 (8944 classes): pair signature determines class and read-off reconstructs (exact exhaustive)
[ok] DNA pair-only census L=6,7,8 max class size <= 2 (L=6: 670 classes, 664 pair-classes, max size 2, L=7: 2340 classes, 2328 pair-classes, max size 2, L=8: 8160 classes, 8052 pair-classes, max size 2, exact exhaustive)
[ok] DNA (spectrum,pair) injective for all primitive classes L<=11: L=10:104754, L=11:381300 (exact exhaustive; L=12..14 separate C run quoted in note)
[ok] L=15 reflection mates (C@{0,4,9} vs {0,4,10}): identical 9-mer spectrum and pair data, primitive, distinct classes, triple-separated (exact)
[ok] gaps (4,5,L-9) orientations L=16..29: identical spectrum+pair (exact finite)
[ok] gaps (9,10,L-19) orientations L=30,31,100,1600: identical spectrum+pair (exact finite; L=1600 membership in block F)
[ok] L=1600 three-marker word: C-count 3, no unique letter (exact)
[ok] L=1600 word is not R1: vertex A^8 has 3 non-loop exits A^8C (exact)
[ok] L=1600 word fails (H): W_1=1573.24 > L/10=160 (exact Fraction)
[ok] L=1600 orientations triple-separated at (0,9,19)/CCC: 1 vs 0 (exact)
[ok] L=30 gaps-(9,10,11) word: not R1 (3 exits A^8C), no unique letter, W_1=15.225 > 3 (exact Fraction)
[ok] excursion L=48: 812 balanced classes have distinct pair signatures (exact finite; unique-letter rigidity also in block B)
[ok] excursion L=48: A^8 exits to three letters (not R1, exact)
[ok] excursion L=1600: unique markers C,G,T and W_1=1573.24 > 160 (not (H), exact)
[ok] doubled excursion L=1600: marker counts 2, no unique letter, W_1=1570.45 > 160 (not (H), exact)
[ok] doubled excursion L=1600: every fold h|1600, h<=14 has majority A^h and total defects 6 (not NP1, exact finite)
[ok] binary L=12 pair (imported): identical pair+triple counts, separated at order 4 offsets (1,2,4)/0000 (exact re-verification)
[ok] MC (fixed seed, corroboration only): unique-letter read-off at L=16, n=23040 rounds exactly and recovers the class
OK: all full-read B=L decoder checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the proofs above and the imported audited
facts. The `L = 12,13,14` spectrum+pair census and `L <= 14` pair-only
census of §6 are separate exact C runs (integer signatures; counts
cross-checked with the shipped verifier where they overlap).

## 10. Limitations and what remains

- No `O(nL)` decoder for every primitive truth is proved. Theorem U is
  `O(nL log L)`; Theorem C is conditional on `(H-List)`; the
  unconditional general method (§8(a)) is exponential in time.
- `(H-List)` — polynomial pair-class listing in the presence of
  non-integral phases — is the single open hypothesis for a
  polynomial-time sharp decoder (§6). The polynomial pair-class bound
  is a labelled conjecture supported only by finite censuses.
- Theorem U's slice-soundness is proved only on `|S| = L`; full
  `(P-sound)` (against `|S| > L`) for the unique-letter branch is open
  (window-law expectations of the cyclic pair statistics are not
  analysed here), so this branch does not by itself discharge `X10'`
  (whose soundness half is supplied by `G*` in the blcert note).
- The `O(nL)` all-lag correlation question is a labelled conjecture
  (converse reduction to convolution unproved); the excursion
  `O(nL)` question is open beyond the proved `o(L)`-lag obstruction.
- Near-periodic total-`>=2` and marginal cases rest on the unaudited
  marginal note (`f42723a`) or on the decline note's `(H-GAP)`; not
  counted as proved coverage.
- No Lean, no manuscript change, no milestone completion, no general
  lower bound. Exactly `eps = 1/20`.

## Ledger

- **Question.** At `B = L`, `eps = 1/20`: is there an estimator with
  `n >= C0 N*(L,L,delta)`, absolute `C0`, worst-case `O(nL)` word-RAM
  time (or usable abstention), returning every primitive length-`L`
  truth up to rotation with probability `>= 1 - delta/C0`, knowing only
  `B = L`? Which part of the class do the audited branches already
  cover, and what is the fastest general method proved if `O(nL)`
  fails somewhere?
- **Result.** `O(nL)` for every truth: not proved (and not refuted).
  Proved here: (i) exact coverage map (§2) with the unique-letter class
  added at `O(nL log L)` and sharp samples (`C0 = 10^13` in packet
  form), covering all balanced excursions (Theorem U); (ii) an explicit
  infinite reflection-mate family in the uncovered remainder refuting
  spectrum+pair decoding, with pair class exactly 2 and a single
  triple-moment separator, and the first such pair at `L = 15`
  (Theorem R); (iii) a conditional pair-list decoder (Theorem C) whose
  only unproved input is `(H-List)`, polynomial pair-class listing.
  Fastest unconditional general method: `O(nL Q_L + 4^L Q_L L)` at
  sharp samples (§8(a)).
- **Epistemic class.** Analytical research note. Theorems U and R and
  the turnpike lemma are proved here (U from the imported audited pair
  front end); Theorem C is assembled from audited imports under the
  explicitly labelled hypothesis `(H-List)`; censuses are verified
  finite evidence; the polynomial pair-class bound is a labelled
  conjecture; the convolution statement is a labelled one-way
  conjecture. Not an independent audit, no Lean, no milestone claim.
- **Assumptions.** Exactly `eps = 1/20`; `h = B = L` slice (estimator
  may use the slice promise; no other knowledge); primitive circular
  singleton-fibre truths (fibre automatic at `h = L`); `n` iid
  uniform-start oriented single-strand reads; word-RAM with
  `Omega(log n)`-bit words; imported fronts at their audited statements.
- **Evidence.** Proofs in §§2-5, 7-8; verifier output in §9 (exact
  Bernstein/query constants, exhaustive unique-letter rigidity `L<=8`,
  DNA pair census `L<=8`, spectrum+pair injectivity `L<=11`, reflection
  family instances and membership checks, excursion/doubled-excursion
  instances, binary `L=12` re-verification, labelled MC corroboration);
  separate exact C censuses to `L=14` (§6).
- **Failed approaches.** Spectrum+pair decoding (refuted at `L=15`,
  Theorem R); spectrum + `o(L)` lags for excursions (imported
  obstruction); triple-only separation in general (binary `L=12`,
  imported, re-verified); integral-phase listing without a supplied
  lift (non-integral phases at `L=7`, imported); `O(nL)` all-lag pair
  estimation by known FFT-free means (no construction; labelled
  conjecture, not a lower bound).
- **Recommended next packet.** (i) Independent audit of this note,
  especially Theorem U's packet-form constants and Theorem R's
  turnpike lemma. (ii) Attack `(H-List)`: prove a polynomial
  pair-class bound (or exhibit a superpolynomial pair-class family —
  a checked counterexample would kill the pair-list route and be
  equally valuable), e.g. by extending the univariate/Galois lister
  beyond integral phases. (iii) Decide `O(nL)` all-lag correlation for
  four-letter indicator sequences, or prove the reduction from
  convolution. (iv) Extend Theorem U to count-2 letters
  (turnpike from `Q_d(X,.)` sums) to shrink `U2(L)` further.
- **Branch and commit.** `research/506-s49-bldec-20261212`, based on
  `origin/optimal-noisy` at `4bd54f3`; this note and
  `verify_506_full_read_bl_decoder.py` are committed on it (signed
  commits, see branch history). Not merged.
