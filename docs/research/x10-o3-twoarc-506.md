# O3 two-arc case (`c = 2`): exact classification, reduction to periodic-prefix block substitutions, and exhaustive arc enumeration beyond `h = 24` (#506 milestone 2, exactly `eps = 1/20`)

Status: **analytical note with exact finite checks; independently audited
2026-12-16** ([x10-o3-twoarc-506-review.md](x10-o3-twoarc-506-review.md),
PASS with repairs R-TWOARC-1 to R-TWOARC-5 below). No Lean
formalization, no milestone completion. Issue #506, milestone 2, exactly
`eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3twoarc-20261215`, based on `origin/optimal-noisy`
(`33ea2364`) with `origin/research/506-s50-o3wordsaudit-20261215` (commit
`ddc4049d`) merged first.

This packet addresses the two-arc case `c = 2` of the all-words bordered lag
lemma left open in [x10-o3-words-506.md](x10-o3-words-506.md) and
[x10-o3-lag-506.md](x10-o3-lag-506.md), and extends the exact binary search
beyond `h = 24` by the complete arc enumeration (with an explicit labelled
counting convention). It imports the audited structural lemmas WORDS-INT,
WORDS-ARC and WORDS-BAL of [x10-o3-words-506.md](x10-o3-words-506.md) (audit
[x10-o3-words-506-review.md](x10-o3-words-506-review.md)) and LAG-TILE,
LAG-FIBRE of [x10-o3-lag-506.md](x10-o3-lag-506.md) (audit
[x10-o3-lag-review-506.md](x10-o3-lag-review-506.md)). **O3 stays OPEN.**

**Audit repair note (2026-12-16, R-TWOARC-1 to R-TWOARC-5).** Independently
audited in [x10-o3-twoarc-506-review.md](x10-o3-twoarc-506-review.md); all
finite counts are reproduced by
[verify_506_x10_o3_twoarc_audit.py](verify_506_x10_o3_twoarc_audit.py)
(written from scratch). R-TWOARC-1: the Sec. 2.2 description of `S` and `T` as
concatenations of length-`m` prefixes of `p` starting at phase `0` is
corrected: the second segment starts at phase `r = m mod d` (the exact
decompositions are `S = p[0:m+d] + p[0:G]` and `T = p[0:m] + p[0:m]`).
R-TWOARC-2: the pure-window phase count in Sec. 3.1(3) is corrected; the
conclusion `spectrum(S) = spectrum(T)` for `z = w[:G]`, `G >= L` is unchanged
and verified exhaustively. R-TWOARC-3: in the Sec. 3.2 proposition the excess
pure phases are the complement of the cyclic interval `[r, r+h] mod d` (not
`h+1..d-1` when `r != 0`); the multiset identity and the `K = 0` case are
verified. R-TWOARC-4: the Sec. 4.2 parenthetical on the `m <= 12` all-word
comparison is narrowed to what is checked. R-TWOARC-5: the Sec. 4.1
sentence on full pair-counter checks is corrected (they are checked on the
displayed examples and, through Block B, on all solutions for `m <= 8`;
the fast search itself uses the exact `11`-count equivalence). No theorem
statement is weakened; no finite count changed.

Companion finite verifier:
[`verify_506_x10_o3_twoarc.py`](verify_506_x10_o3_twoarc.py) (standard
library only; exact integer arithmetic; no randomness; no floating point in
any decision).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Exact `c = 2` classification | **PROVED HERE** (Theorem TWO-ARC-CLASS, Sec. 2): after rotating `S`, the two arc starts are at distance `d in [1,m]`; `d = m` is tiling (`S` a rotation of `g^2`); for `d < m`, `G = m-d`, `w` has linear period `d` and border `G`, `w = u^q u[:r]` (`u = w[:d]`, `m = qd + r`), and `z` is a multiset permutation of `w[:G]`, with `S = w + w[G:m] + z` and `T = w + w`. |
| 2 | `c = 2` WORDS-LAG | **CLASSIFICATION + PROVED SUBCASES; FULL IMPLICATION OPEN** (Secs. 2--3): Theorem TWO-ARC-CLASS reduces every two-arc configuration to a `d`-periodic word with a gap permutation; spectrum proportionality is proved for tiling, for `r = 0` with `z = w[:G]`, and (independent of lags) for `z = w[:G]` with `G >= L` (slip-count proof). The prefix `z = w[:G]` is **not** forced in general: explicit non-prefix lag solutions occur already at `m = 19`, `L = 16` (Sec. 3.3). No general proof and no counterexample are obtained here. |
| 3 | Finite arc enumeration beyond `h = 24` | **EXACT FINITE EVIDENCE** (Sec. 4): all labelled two-arc tuples `(m,d,u,z)` for binary words, `m <= 24` (`h = 2m <= 48`), every `L` with `5m/6 < L <= m`, are enumerated with the explicit convention of Sec. 4.1; no spectrum counterexample; non-prefix lag solutions are counted separately (first at `m = 19`). |
| 4 | Impact on O3 at `B > L` | **NO UPGRADE** (Sec. 5): the classification and finite evidence narrow the `c = 2` case but do not prove WORDS-LAG; `O3` stays **OPEN**. |
| 5 | Impact at `B = L` | **NO CHANGE** (Sec. 6): Lemma B-L-EXACT of [x10-o3-lag-506.md](x10-o3-lag-506.md) makes the combinatorial core at `m = h = L` empty without lag/fibre/primitivity; that slice belongs to O4. |
| 6 | What remains for `c >= 3` | **OPEN** (Sec. 6): the `c >= 3` arc configurations, in particular multiple overlaps/gaps, are untouched. LAG-SEP shows lag conditions alone are insufficient for `c = 3` when the arc structure is absent. |
| 7 | O3 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete. |

## 1. Setting

Use the exact hypothesis set of [x10-o3-words-506.md](x10-o3-words-506.md)
Sec. 1, specialized to `c = 2`: `g` is a circular word of length `m`,
`P` is a count-1 pattern of `g` with `r <= 3` offsets and span
`<= floor(19L/20)`, `S` is a circular word of length `h` satisfying `(a)`,
`(b)` and `(lag)` for every `s < L`, and `L <= m < 6L/5`, i.e.
`5m < 6L`. By WORDS-INT, `h = c m`; at `c = 2`, `h = 2m`, and the two
`P`-occurrences of `S` are the two arcs of WORDS-ARC. By WORDS-ARC every arc
has length `m` and spells the same rotation `w = rot_theta(g)` at all `m`
offsets. Thus `spectrum(g) = spectrum(w)` and LAG-FIBRE only needs
`spectrum(S) = 2 spectrum(w)`.

In the finite enumeration below, `S` is tested for the arc + balance + lag
conditions without searching for `P`; this is a superset of all actual
two-arc configurations, hence a no-counterexample result there is the
strongest finite check for the two-arc implication.

## 2. Exact classification of two-arc configurations

### 2.1 Theorem TWO-ARC-CLASS (proved here)

Let `S` be a circular word of length `2m` covered by exactly two full arcs of
length `m`, both spelling the same word `w` of length `m` (WORDS-ARC), and
assume WORDS-BAL (`z` below is a multiset permutation of `w[:G]`). Then,
after a rotation of `S` and swapping the two arcs if necessary, there is an
integer `d in [1,m]` such that:

1. If `d = m`, then `S = w + w` (up to rotation `w+w`), i.e. `S` is a
   rotation of `g^2`; the tiling case is trivial for all lags and spectra.
2. If `d < m`, put `G = m - d`. Then:
   - (period/border) `w[x] = w[x-d]` for all `d <= x < m`; equivalently
     `w = u^q u[:r]` with `u = w[:d]`, `q = floor(m/d)`, `r = m mod d`;
     equivalently `w` has border length `G`: `w[d:m] = w[:G] = w[m-G:m]`;
   - (gap) `S = w + w[G:m] + z` with `|z| = G`;
   - (balance) `z` has the same letter multiset as `w[:G]`;
   - (target) `T = w + w` is a rotation of `g^2` and has the same lag-pair
     counts as `2` copies of the circular word `w`.

*Proof.* Rotate `S` so the first arc starts at `0`; the second start is
`d_0 in [1, 2m-1]`. Swapping the arcs/rotating by `-d_0` replaces `d_0` by
`2m - d_0`; one of `d_0, 2m-d_0` lies in `[1,m]`, call it `d`.

For `d = m`, the arcs are `[0,m)` and `[m,2m)`, disjoint and covering the
circle, and both equal `w`, so `S = w+w`.

For `d < m`, the arcs are `A_0 = [0,m)` and `A_1 = [d,d+m)`. On their
overlap `[d,m)`, WORDS-ARC gives both `S[x] = w[x]` (from `A_0`) and
`S[x] = w[x-d]` (from `A_1`), hence `w[x] = w[x-d]` for `x in [d,m)`.
Iterating gives `w = u^q u[:r]` with `u = w[:d]`; in particular
`w[d:m] = w[:G]` for `G = m-d` (the border). The union of the arcs is
`[0,m+d)`; on `[m,m+d)`, `A_1` supplies `S[m+t] = w[G+t]` for
`0 <= t < d`, i.e. the block `w[G:m]`. The uncovered gap is `[m+d,2m)` of
length `2m-(m+d) = G`; write its letters as `z`. Hence
`S = w + w[G:m] + z`. WORDS-BAL says the gap multiset equals the multiset of
overlap extras; the overlap is `[d,m)`, where `S[d:m] = w[d:m] = w[:G]`, so
`z` has the same multiset as `w[:G]`. The statement about `T = w+w` is
immediate because `w` is a rotation of `g`. `[]`

Remarks. The case `d = m` is already excluded as a primitive `S in C_506`
for `c = 2` (LAG-TILE: `S` is a rotation of `g^2`). The classification is
exact and combinatorial; it does **not** use the lag hypothesis beyond
`c = 2`, WORDS-ARC and WORDS-BAL.

### 2.2 The periodic-prefix (tiling) subcase `z = w[:G]`

When `z = w[:G]`, the classified word becomes
```
S = w + w[G:m] + w[:G] = w + rot_G(w),      T = w + w.
```
Since `w` is the length-`m` prefix of the infinite `d`-periodic word
`p = u^infty`, the exact decompositions are `S = p[0:m+d] + p[0:G]` (using
`w[G:m] = p[G:m] = p[m:m+d]`) and `T = p[0:m] + p[0:m]`; the second segment
starts at phase `r = m mod d`, not at phase `0`. Writing `w = u + P` with
`|u| = d`, `|P| = G`, and `v = rot_r(u) = w[G:m]`, we have
`S = u P v P` and `T = u P u P`. Thus `S` and `T` agree everywhere except on
the contiguous block `D = [m, m+d)` of the second half, where `S` has
`v = rot_r(u)` and `T` has `u` (a block substitution of length `d`). The
following elementary facts are exact (also checked in Block A of the
verifier):

- If `G >= L`, spectrum proportionality is immediate by the slip-count
  proof of Sec. 3.1(3) (no length-`L` window contains both slips, and the
  pure-window phase counts agree).
- If `G < L`, the lag conditions at lags `s <= G` are automatic for
  `z = w[:G]`; the first effective lags are `s = G+t = m-k` with
  `1 <= t <= L-1-G` and `k = d-t in [m-L+1, d-1]`. All empirical constraints
  occur here.

The `z = w[:G]` restriction is **not** forced, either below the `5m/6`
threshold or at it. Below the threshold, e.g. at `m = 7`, `L = 3`,
`w = 0010010`, `d = 3`, `z = 0001 != w[:4] = 0010`, the lag conditions hold
and the spectrum is proportional. At the threshold itself the exhaustive
search finds the first non-prefix lag solutions at `m = 19`, `L = 16`
(`d = 2`, `G = 17 >= L`; Sec. 3.3). Hence any proof must allow non-prefix
gap words, at least when `G >= L`.

## 3. The `c = 2` implication: proved subcases, exact counterexamples to prefix forcing, and the remaining statement

### 3.1 Proved subcases

The following are proved here (in fact the last two need no lag hypothesis).

1. **Tiling `d = m`.** `S = w+w` up to rotation (Theorem TWO-ARC-CLASS);
   spectrum and all lags are trivial. This is the LAG-TILE case and is
   excluded for primitive `S in C_506` by LAG-FIBRE.
2. **Aligned period `r = 0` with `z = w[:G]`.** If `r = m mod d = 0`, then
   `w[G:m] = u` and `u + w[:G] = w`, so `S = w+w = T` exactly.
3. **Prefix gap with `G >= L` (slip-count proof).** Assume `z = w[:G]`.
   Write the infinite `d`-periodic word as `p = u^infty`. Then
   - `T = p[0:m] + p[0:m]`: two segments of length `m`, starting at phase `0`;
   - `S = p[0:m+d] + p[0:G]`: segments of lengths `m+d` and `G`, both
     starting at phase `0`.
   Call a *slip* an index where the phase resets to `0` immediately after a
   segment whose last letter has phase `r-1` (for `T` both segments have
   length `m`; for `S`, `m+d ≡ G ≡ r (mod d)`, so both segment-final phases
   are again `r-1`). A length-`L` window is determined by its starting phase
   and by the offsets of the slips it contains. If `G >= L`, every segment
   in both words has length at least `L`, so no length-`L` window contains
   two slips (consecutive slip distance is a segment length `>= L > L-1`).
   - *One-slip windows.* For each `t = 1..L-1` (window has `t` letters before
     the slip) there is exactly one such window per slip, and its content is
     the length-`t` suffix of a segment (phases `r-t,...,r-1`) followed by a
     length-`(L-t)` prefix `p[0:L-t]`. Both words have exactly two slips, so
     these counts and contents agree (`2` per `t`).
   - *Pure (no-slip) windows.* Put `N = m-L >= 0` (note `N >= d` exactly when
     `G >= L`). `T` contributes starts at offsets `i = 0..N` in each of its two
     length-`m` segments, with phases `i mod d` in the first and `(r+i) mod d`
     in the second (the second segment starts at phase `r`, not `0`). `S`
     contributes offsets `0..N+d` in the length-`m+d` segment (phases
     `i mod d`) and `0..N-d` in the length-`G` segment (phases `(r+i) mod d`).
     The interval `[0,N+d]` has one more offset of every residue mod `d` than
     `[0,N]`, and `[0,N-d]` has one fewer; the shifted second intervals cancel
     between `S` and `T`, hence the per-phase pure counts in `S` equal those
     in `T`.
   Therefore `spectrum_L(S) = spectrum_L(T) = 2 spectrum_L(w)` whenever
   `z = w[:G]` and `G >= L`, for every period word `u` and every alphabet.
   (Spectrum equality then also gives every lag `s < L` by taking length-`L`
   window marginals.)

### 3.2 What the lag conditions add beyond Sec. 3.1

For a general gap word `z`, Theorem TWO-ARC-CLASS leaves exactly the data
`(d, u, z)` with `z` a permutation of `p[0:G]`. The lag hypotheses become
equalities of circular pair counts between `S = p[0:m+d] + z` and
`T = p[0:m] + p[0:m]`. Two regimes behave differently:

- **`G >= L` (short period `d <= m-L`).** Segment `p[0:m+d]` already has
  length `> L`; windows meeting `z` are controlled by substrings of `z` of
  length `< L` together with periodic contexts. The prefix case is settled
  by Sec. 3.1(3), but non-prefix `z` can also be lag-valid (Sec. 3.3), so
  the lag hypotheses are genuinely needed here.
- **`G < L` (long period).** For `z = w[:G]`, lags `s <= G` are automatic and
  the effective lags are `s = G+t`, `1 <= t <= L-1-G` (equivalently
  `s = m-k`, `k = d-t in [m-L+1, d-1]`). In the exhaustive range every
  lag-valid tuple with `G < L` has `z = w[:G]` and is spectrum-proportional;
  no general proof of that reduction is obtained here, and the two-slip
  windows (both slips inside one length-`L` window, possible exactly when
  `G < L`) are precisely where the slip-count argument of Sec. 3.1(3)
  stops. The prefix subcase nevertheless has an exact window-type reduction:

  **Proposition (proved here).** Let `z = w[:G]` and `G < L`. Put
  `h = m-L` (so `0 <= h < d`) and `K = d-h-1 = L-G-1 >= 0`. Classify
  length-`L` windows by starting phase and slip offsets (Sec. 3.1). Then,
  relative to `T`:
  - `S` has exactly `K` excess pure windows, one of each phase outside the
    cyclic interval `[r, r+h] mod d` (for `r = 0` these are exactly
    `a = h+1, ..., d-1`): pure starts in the length-`m+d` segment at offsets
    `0..d+h`, versus offsets `0..h` in each of the two length-`m`
    segments of `T`, the second starting at phase `r` (the length-`G`
    segment contributes no pure window);
  - `S` has exactly `K` two-slip windows, indexed by `t = 1..K` (the number
    of letters before the first slip; the second slip is internal exactly
    when `t < L-G`);
  - for one-slip windows with `t` letters before the slip (`1 <= t <= L-1`),
    `T` has `2` per `t`, while `S` has `1_{t>=d-h} + 1_{t<=G}` per `t`;
    hence `S` is missing exactly `2K` one-slip windows (counted with
    multiplicity in `t`).
  Consequently `spectrum_L(S) = spectrum_L(T)` for `z = w[:G]`, `G < L`, is
  equivalent (after cancelling letter-identical windows common to both) to
  the multiset identity
  ```
  {K excess pure words} ⊎ {K two-slip words} = {2K missing one-slip words}
  ```
  in the letter alphabet. In particular if `K = 0` (i.e. `G = L-1`) the
  identity is empty and spectrum equality holds for every `u` with
  `z = w[:G]`, without any lag hypothesis.

  The effective lags `s = G+t` (`1 <= t <= K`) are exactly `K` in number,
  matching the `K` two-slip windows; whether they imply the displayed
  identity for every `u` is the remaining analytic step in this subcase.

### 3.3 Prefix forcing is false at the threshold: exact `m = 19` example

At `m = 19`, `d = 2`, `u = 10`, `G = 17`, `L = 16`, the word
`w = 1010101010101010101` (alternating) has prefix `w[:G] =
10101010101010101`, but the permuted gap word
`z = 10101010101010110` (the last three letters `101` replaced by `110`)
gives `S = w + w[G:m] + z` with all lag-pair counts at lags `s < 16` equal to
those of `T = w+w`, and `spectrum_16(S) = 2 spectrum_16(w)`, although
`z != w[:G]`. (Checked exactly in Block A of the verifier; see also the
counts in Sec. 4: non-prefix lag solutions first occur at `m = 19`, where
they are exactly the `4` labelled tuples at `L = 16` and none occur at
`L = 17,18,19`.)
Consequently "lags force `z = w[:G]`" is false as a general `c = 2` lemma,
even for `L > 5m/6`. The strongest possible statement must either allow
these end-swap gap words (which occur only in the `G >= L` regime in the
enumerated range) or restrict to `G < L`.

### 3.4 Status of the full `c = 2` implication

Neither a proof of `spectrum_L(S) = 2 spectrum_L(w)` for all classified
tuples `(d,u,z)` satisfying the lags, nor a spectrum-bad tuple, is obtained
in this packet. What is proved is the exact classification plus the subcases
in Sec. 3.1; what is computed is that no bad tuple exists for binary words
with `m <= 24` (Sec. 4). The remaining analytic content is exactly: for
`G < L`, derive spectrum proportionality from the high lags
`s in [G+1, L)` (and, in the enumerated range, the prefix reduction); for
`G >= L`, derive it from lags `s < L` allowing the non-prefix end-swaps of
Sec. 3.3. Until one of those steps is proved, `c = 2` WORDS-LAG stays open
as a universal statement, with the finite evidence of Sec. 4 as its status
in the searched range.

## 4. Finite arc enumeration beyond `h = 24`

### 4.1 Exact counting convention

We enumerate **labelled two-arc tuples** over the binary alphabet:
```
(m, L, d, w, z)
  m >= 2,   L_min(m) = floor(5m/6)+1 <= L <= m,
  1 <= d < m,   G = m-d,
  w in {0,1}^m with w[x] = w[x-d] for d <= x < m
     (equivalently u = w[:d] in {0,1}^d and w = u^q u[:r]),
  z in {0,1}^G with the same number of 1s as w[:G],
  S = w + w[G:m] + z,   T = w + w.
```
A tuple is a **lag solution** if
`count_S(a,b at lag s) = count_T(a,b at lag s)` for every `0 <= s < L` and
every pair `(a,b) in {0,1}^2`; it is **bad** if in addition
`spectrum_L(S) != spectrum_L(T)` (equivalently, not `2` copies of the
length-`L` circular spectrum of `w`).

The tuple `(m,L,d,u,z)` is counted once for every `u in {0,1}^d` and every
distinct multiset permutation `z` of `w[:G]`. Counts are **not** quotiented
by rotation of `S`, by swapping the two arcs, or by a smaller period of `w`.
For fixed `d`, `u -> w` is injective (`u = w[:d]`), so this is an exact
labelled count. The tiling case `d = m` is excluded from the tables below: it
has `G = 0`, `S = T = w+w`, and contributes `2^m` labelled trivial solutions
for every `L` (all spectrum-proportional).

In the binary alphabet the lag-pair equality for every `(a,b)` at a fixed
`s` is equivalent to equality of the number of `11` pairs plus equality of
the total number of `1`s (`s = 0`, which holds automatically because `z` has
the same multiset as `w[:G]`): with `N_1` ones in each word, the counts are
`n_11`, `n_10 = N_1 - n_11`, `n_01 = N_1 - n_11`,
`n_00 = 2m - 2N_1 + n_11`. The verifier uses this exact equivalence for the
fast search; it checks circular window multisets on all reported solutions,
and full pair counters on the displayed examples and (through Block B) on
all solutions for `m <= 8`.

### 4.2 Results

The exhaustive arc enumeration (Block C of
[`verify_506_x10_o3_twoarc.py`](verify_506_x10_o3_twoarc.py); Block B
independently cross-checks it against direct all-word enumeration for
`m <= 8`) covers `m = 2..24`, i.e. `h = 2m <= 48` (twice the `h <= 24`
range of [x10-o3-words-506.md](x10-o3-words-506.md) Sec. 4), and every
integer `L` in `floor(5m/6)+1 .. m`.

The `checked` column counts distinct `(d,u,z)` tuples examined for that `m`
(tuples failing a lag below `L_min(m)` are shared by all `L` and counted once);
the `N(m,L)` column gives the number of labelled lag-solution certificates
`(m,L,d,u,z)` for each allowed `L`, summing to the `total` column. `bad = 0`
in every row. Non-prefix lag solutions (`z != w[:G]`) are counted by the
verifier separately: exactly `4` at each of `m = 19, 21, 23`, none at any
other `m <= 24`, for a total of `12` non-prefix certificates (Sec. 3.3).

| `m` | `L` range | checked tuples | total lag sols | `N(m,L)` by `L` | bad |
|---:|---:|---:|---:|---|---:|
| 13 | 11..13 | 21,738 | 446 | `11:266 12:156 13:24` | 0 |
| 14 | 12..14 | 46,020 | 818 | `12:418 13:236 14:164` | 0 |
| 15 | 13..15 | 96,324 | 634 | `13:306 14:216 15:112` | 0 |
| 16 | 14..16 | 201,796 | 1,378 | `14:626 15:432 16:320` | 0 |
| 17 | 15..17 | 419,402 | 786 | `15:482 16:272 17:32` | 0 |
| 18 | 16..18 | 873,012 | 2,522 | `16:1042 17:788 18:692` | 0 |
| 19 | 16..19 | 1,806,234 | 2,090 | `16:1098 17:614 18:342 19:36` | 0 |
| 20 | 17..20 | 3,743,212 | 6,032 | `17:1934 18:1586 19:1328 20:1184` | 0 |
| 21 | 18..21 | 7,711,202 | 3,144 | `18:1498 19:762 20:556 21:328` | 0 |
| 22 | 19..22 | 15,905,392 | 10,768 | `19:3502 20:2850 21:2308 22:2108` | 0 |
| 23 | 20..23 | 32,696,774 | 3,166 | `20:1690 21:926 22:506 23:44` | 0 |
| 24 | 21..24 | 67,270,374 | 21,232 | `21:6062 22:5330 23:5008 24:4832` | 0 |

Totals: `m = 13..24` examined **130,791,480** labelled `(d,u,z)` tuples and
found **53,016** labelled lag-solution certificates (summed over `L`);
including the `m = 2..12` arc cross-check (19,226 checked tuples, 852 lag
solutions) the full range has **130,810,706** checked tuples and **53,868**
lag-solution certificates. No bad certificate occurs anywhere in the range;
non-prefix lag solutions first occur at `m = 19` (Sec. 3.3), total `12`
(`4` at each of `m = 19,21,23`), and are included in the totals above.
(Block B checks the arc enumeration against a direct enumeration over all
arc words `w` for `m <= 8`; for `m <= 12` the entries use the same labelled
convention as the table, and completeness over all words is WORDS-ARC,
audited.)

*(Implementation note: the verifier's fast binary search checks equality of
`11` pair counts at each lag; the equivalence to full `(a,b)` pair-count
equality under the fixed letter multiset of `S` and `T` is the elementary
identity in Sec. 4.1, and displayed solutions are rechecked with full pair
counters.)*

**Result.** In the entire enumerated range there is **no bad tuple**: every
lag solution - prefix or not - has `spectrum_L(S) = 2 spectrum_L(w)`.
Non-prefix lag solutions first occur at `m = 19` (Sec. 3.3) and are all
spectrum-proportional. This is finite evidence only: completeness is proved
for this labelled range, not for arbitrary `m`.

## 5. What this changes for O3

**At `B > L` (O3 proper, `R1reg = {L < h < 6L/5}`).** The two-arc case is now
exactly classified (Theorem TWO-ARC-CLASS): every `c = 2` configuration is a
`d`-periodic word with a gap permutation, the tiling case is trivial, and
the prefix-gap subcase with `G >= L` has provably equal spectrum. But the
full implication "lags + arcs imply spectrum" for `c = 2` is **not proved**
here (Sec. 3.4), and prefix forcing is false in general (Sec. 3.3). The
exhaustive binary evidence extends to `h = 2m <= 48` with no bad tuple.
The all-words bordered lag lemma therefore remains the missing bridge for
bordered `S in C_506` at `c = 2` (and a fortiori for `c >= 3`), and **O3
stays OPEN**.

**At the `B = L` slice.** Nothing changes. By Lemma B-L-EXACT of
[x10-o3-lag-506.md](x10-o3-lag-506.md) Sec. 2.2 (audited, item 1 PASS) the
combinatorial core at `m = h = L` is empty without any border, fibre,
primitivity or lag hypothesis, and the slice belongs to O4, not to O3 proper.
The two-arc analysis (which has `h = 2m > m >= L`) is irrelevant there.

**For `c >= 3`.** Nothing is proved. The `c >= 3` arc configurations
(multiple overlaps and gaps, phase jumps at several boundaries) are
untouched; LAG-SEP already shows that for `c = 3` the lag conditions alone,
without the arc structure, do not force spectrum proportionality. Extending
the classification of Sec. 2 to `c >= 3` is the natural next step but is a
genuinely larger problem (several distinct gaps `d_i` and gap words).

No leaf changes status, no constant changes, milestone 2 is not complete.

## 6. Verification

`python3 docs/research/verify_506_x10_o3_twoarc.py` (standard library only,
exact integer arithmetic; `--quick` limits the exhaustive block to `m <= 16`;
default is the reported `m <= 24`; `--max-m N` overrides the bound):

- **A.** Classification identities on displayed examples: period, border,
  `w = u^q u[:r]`, WORDS-BAL permutation, `z = w[:G]` block-substitution
  `S = u P v P`, `T = u P u P` with difference only on `D`, the hard-case
  `(m,d,u,L) = (12,5,01001,11)` lag-valid/spectrum-proportional/non-rotation
  example, the small-`L` non-prefix example, and tiling `d = m`.
- **B.** Exact brute all-word cross-check of the labelled arc enumeration for
  `m <= 8`.
- **C.** Exhaustive labelled arc enumeration for `m = 2..24`, all
  `L_min(m) <= L <= m`, no bad tuple; non-prefix lag solutions counted
  (first at `m = 19`, Sec. 3.3).
- **D.** (inside A/C) tiling `d = m` and exact `WORDS-BAL` identities.

## 7. Ledger

**Question.** Packet #506/O3, gap-map leaf O3, exactly `eps = 1/20`: settle
WORDS-LAG in the two-arc case `c = 2` of
[x10-o3-words-506.md](x10-o3-words-506.md) (prove
`spectrum(S) = 2 spectrum(g)` from the lag + arc hypotheses, or exhibit an
explicit exact `c = 2` counterexample and strongest true replacement), and
extend the finite search beyond `h = 24` by committed arc enumeration with an
exact counting convention.

**Result.** Exact classification of all two-arc (`c = 2`) configurations
(Theorem TWO-ARC-CLASS): arc distance `d`, period/border identity
`w = u^q u[:r]`, gap word `z` a permutation of `w[:G]`, `S = w + w[G:m] + z`.
Proved spectrum subcases: tiling `d = m`; aligned `r = 0` with prefix gap;
prefix gap with `G >= L` (slip-count proof, Sec. 3.1). Prefix forcing is
refuted at the `5m/6` threshold by an exact `m = 19`, `L = 16` non-prefix
lag-valid, spectrum-proportional example (Sec. 3.3). The full `c = 2`
implication (lags + arcs imply spectrum for arbitrary gap words and for
`G < L`) is **not proved** here, and no spectrum counterexample is found:
exhaustive labelled arc enumeration for binary words with `m <= 24`
(`h <= 48`) examines 130,810,706 tuples, finds 53,868 lag-solution
certificates (12 of them non-prefix: `4` at each of `m = 19,21,23`) and
0 bad tuples. **WORDS-LAG stays OPEN in general; O3 stays
OPEN; no leaf upgraded.**

**Epistemic class.** Analytical proofs for Theorem TWO-ARC-CLASS and the
statements marked proved in Sec. 3; exact finite computation as evidence
(complete for the stated labelled range, not a proof beyond it); imported
WORDS-INT/ARC/BAL and LAG-TILE/LAG-FIBRE at their audited scope. No general
lower bound, no Lean, no milestone completion; independently audited
2026-12-16 with repairs R-TWOARC-1 to R-TWOARC-5.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; all-words fibre
convention of `C_506`; exact arithmetic in `(a)`, `(b)`, `(lag)`; binary
alphabet in the finite section; `5m < 6L` for the `R1` range; no assumption
of primitivity/unborderedness in the classification; LAG-FIBRE only when
passing to the singleton-fibre contradiction.

**Evidence.** Theorem TWO-ARC-CLASS and Sec. 2--3 proofs;
[`verify_506_x10_o3_twoarc.py`](verify_506_x10_o3_twoarc.py) Blocks A--C;
the exact counts in Sec. 4.

**Failed approaches.** Treating the lag conditions alone as sufficient for
spectrum proportionality (refuted for `c = 3` by LAG-SEP of
[x10-o3-words-506.md](x10-o3-words-506.md) Sec. 3.1; the arc structure is
essential). Assuming `z` is the prefix (false below the threshold:
`m=7,L=3` in Sec. 2.2; and false at the threshold in the `G >= L` regime:
`m=19,L=16` in Sec. 3.3). Extending the `5m/6` prefix observation from
`m <= 18` to all `m` (the enumeration itself refutes it at `m = 19`).
Quotienting by rotations without an explicit convention (withdrawn in
R-WORDS-1; Sec. 4.1 fixes a labelled convention). Searching only tiling
`g^c` configurations (LAG-TILE already handles those). Proving the `G < L`
prefix case by slip counting alone: two-slip windows appear exactly there,
and the pure-window phase counts differ, so the lag equations at
`s in [G+1,L)` must do real work (Sec. 3.2); no closed proof of that step
was found in this packet.

**Recommended next packet.** (i) Prove the remaining `c = 2` steps of
Sec. 3.4: for `G < L`, derive spectrum proportionality (in the prefix case)
from the high lags `s = m-k`, `k in [m-L+1,d-1]`, e.g. by expressing both the
lag-difference and the window-type difference in the slip coordinates of
Sec. 3.1; for `G >= L` with arbitrary `z`, characterize the admissible end
swaps (Sec. 3.3) and show they preserve every length-`L` window count.
(ii) Extend the two-arc classification and the labelled arc enumeration to
`c = 3` (two distinct gaps), where LAG-SEP shows the arc structure is
essential. (iii) Targeted SAT/heuristic search for a spectrum-bad tuple at
`m > 24`, first for small periods `d = 2,3` (the regime where non-prefix
solutions occur), before any wider search.

**Branch and commit.** `research/506-s50-o3twoarc-20261215`, based on
`origin/optimal-noisy` (`33ea2364`) with
`origin/research/506-s50-o3wordsaudit-20261215` (`ddc4049d`) merged first;
this note and its verifier are committed on that branch (signed commits;
`Co-authored-by` per AGENTS.md).
