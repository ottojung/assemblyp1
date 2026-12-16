# Independent audit of the O3 two-arc packet (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit; PASS with repairs R-TWOARC-1 to R-TWOARC-5.**
Audited packet: [x10-o3-twoarc-506.md](x10-o3-twoarc-506.md) and
[verify_506_x10_o3_twoarc.py](verify_506_x10_o3_twoarc.py) on
`origin/research/506-s50-o3twoarc-20261215` (tip `f950b735`). Audit branch
`research/506-s50-o3twoarcaudit-20261216`, based on the packet branch with
`origin/optimal-noisy` merged in. Independent verifier:
[verify_506_x10_o3_twoarc_audit.py](verify_506_x10_o3_twoarc_audit.py),
written from scratch (no code shared with the packet verifier; standard
library only; exact integer arithmetic; no randomness).

The audit uses the imported results at their audited scopes: WORDS-INT,
WORDS-ARC and WORDS-BAL of [x10-o3-words-506.md](x10-o3-words-506.md)
(audit [x10-o3-words-506-review.md](x10-o3-words-506-review.md)), and
LAG-TILE, LAG-FIBRE and Lemma B-L-EXACT of
[x10-o3-lag-506.md](x10-o3-lag-506.md) (audit
[x10-o3-lag-review-506.md](x10-o3-lag-review-506.md)). The scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) is
unchanged.

## 0. Verdicts

| # | Audited item | Verdict |
|---|---|---|
| 1 | Theorem TWO-ARC-CLASS: statement, hypotheses (including `5m < 6L`) and proof | **PASS** |
| 2 | Proved subcases: tiling, aligned `r = 0` prefix, prefix gap `G >= L`, and the exact `G < L` window-type reduction | **PASS with repairs** R-TWOARC-1, R-TWOARC-2, R-TWOARC-3 |
| 3 | Refutation of universal prefix forcing (`m = 19`, `L = 16`, `d = 2`) | **PASS** |
| 4 | Finite search `m = 2..24`: completeness, counting convention, independent reproduction, non-prefix examples, no `m = 25, 27` claim | **PASS with repair** R-TWOARC-4 |
| 5 | Scope: full `c = 2` implication not claimed, O3 OPEN, `c >= 3` untouched, `B = L` unchanged, no leaf upgraded | **PASS** |
| 6 | Packet verifier: rerun, 81 checks test the stated claims and are not vacuous | **PASS with repair** R-TWOARC-5 |

AUDIT-STATUS: <<item 1 **PASS** (TWO-ARC-CLASS statement, hypotheses and proof re-derived; exhaustive two-arc reconstruction for `m <= 8`); item 2 **PASS with repairs** R-TWOARC-1..3 (the `G >= L` prefix slip-count conclusion verified exhaustively but its pure-window phase count corrected; the `G < L` window-type identity and `K = 0` case verified, excess-pure phase set corrected to the complement of `[r, r+h]`); item 3 **PASS** (`m = 19`, `L = 16` example recomputed exactly with full pair counters and window multiset; not a WORDS-LAG counterexample); item 4 **PASS with repair** R-TWOARC-4 (independent rerun reproduces 130,810,706 checked tuples, 53,868 lag solutions, 12 non-prefix certificates, 0 bad; a `m <= 12` parenthetical is narrowed); item 5 **PASS** (full `c = 2` implication not claimed, `O3` stays OPEN, `c >= 3` untouched, `B = L` unchanged, no leaf upgraded); item 6 **PASS with repair** R-TWOARC-5 (packet verifier rerun quick and full: 81 checks, non-vacuous on mutation tests; a note sentence on full pair-counter coverage is corrected); `O3` stays **OPEN**>>

## 1. Theorem TWO-ARC-CLASS (item 1: PASS)

**Statement.** Let `S` be a circular word of length `2m` covered by exactly
two full arcs of length `m`, both spelling the same `w`, and assume
WORDS-BAL. Then, after rotating `S` and swapping the arcs, there is
`d in [1,m]` with: `d = m` gives `S = w + w` up to rotation; `d < m` gives
`G = m-d`, `w` has linear period `d` and border `G` (`w = u^q u[:r]`,
`u = w[:d]`), `S = w + w[G:m] + z` with `z` a multiset permutation of
`w[:G]`, and `T = w + w` is a rotation of `g^2` whose lag-pair counts are
those of two copies of circular `w`.

**Hypotheses.** The theorem itself uses only `c = 2`, WORDS-ARC and
WORDS-BAL; it does not use `5m < 6L`, lags beyond `s = 0`, primitivity or
the fibre property. That is consistent with the note: `5m < 6L` enters only
through the `R1` range of the setting and the finite section
(`L_min(m) = floor(5m/6)+1`). WORDS-INT gives `h = 2m` for `c = 2`, and
WORDS-BAL is exactly the lag-0 condition, both at audited scope.

**Proof.** Re-derived line by line. Rotating so arc 0 starts at `0` and
arc 1 at `d_0 in [1,2m-1]`, then replacing `d_0` by `2m-d_0` if needed, is
valid because the two arcs spell the same `w`. For `d = m` the arcs tile the
circle. For `d < m`, the overlap `[d,m)` gives `w[x] = w[x-d]`; iterating
gives `w = u^q u[:r]` and the border `w[d:m] = w[:G] = w[m-G:m]`. The union
is `[0,m+d)`, arc 1 supplies `w[G:m]` on `[m,m+d)`, and the gap `[m+d,2m)`
has length `G`. WORDS-BAL makes the gap multiset equal to the overlap extras,
which are exactly `w[:G]`. The `T` statement follows from `w` being a
rotation of `g` and `w+w` being two copies of circular `w`.

**Independent check.** Block A of
[verify_506_x10_o3_twoarc_audit.py](verify_506_x10_o3_twoarc_audit.py)
reconstructs every two-arc configuration for `m <= 8`: all arc distances
`d_0`, all arc words `w`, all `2^G` gap fills, with the arc-overlap
consistency required. For every one it checks the gap size `G = m-d`, the
rotated decomposition `S = w + w[G:m] + z`, and that the balanced gap
condition is exactly the lag-0 condition `multiset(S) = 2 multiset(w)`
(equivalently WORDS-BAL). Displayed examples also check
`w = u^q u[:r]`, the border, and `T`'s pair counts as twice the circular
pair counts of `w`.

## 2. Proved subcases (item 2: PASS with repairs)

1. **Tiling `d = m`.** `S = w+w` (Thm TWO-ARC-CLASS). The spectrum is
   trivially proportional and all lags hold. `S` is a rotation of `g^2`,
   hence not primitive, so it is excluded for `S in C_506` (LAG-TILE or
   LAG-FIBRE at audited scope). Verified for all `w` with `m <= 8` and the
   relevant `L`.
2. **Aligned `r = 0` with prefix gap.** If `d | m` then `w = u^q`,
   `w[G:m] = u` and `w[:G] = u^{q-1}`, so `S = w + u + u^{q-1} = w+w = T`.
   Verified for all `m <= 12`, `d | m`, all `u`.
3. **Prefix gap with `G >= L` (slip-count proof).** The conclusion
   `spectrum_L(S) = spectrum_L(T)` is true; the audit confirms it
   exhaustively for all `m <= 12`, all `d`, all `u` and all allowed `L` with
   `G >= L`. The preliminary assertion that lags `s <= G` are automatic for
   `z = w[:G]` is verified for all `m <= 18` but is not proved in the note
   (it is not used in the `G >= L` proof, which is spectrum-only). The
   proof's one-slip count is correct. The pure-window
   paragraph, however, treated the second length-`m` segment of `T` as
   starting at phase `0`, whereas it starts at phase `r = m mod d`; its
   displayed per-phase formula `2 * #{0<=i<=N, i≡a mod d}` is therefore not
   the `T` count. The interval argument still gives the conclusion once the
   common shift `r` of the second intervals is accounted for. This is the
   bookkeeping repair **R-TWOARC-2** (no statement weakened).
4. **The exact `G < L` window-type reduction.** Audited by direct window
   classification for all `m <= 10`, all `d`, `u`, `L` with `G < L`. The
   one-slip count `1_{t>=d-h} + 1_{t<=G}` for `S` (versus `2` for `T`),
   the `K` two-slip windows and the `2K` missing one-slip windows are all
   confirmed. The signed window multiset difference equals
   `{K excess pure} + {K two-slip} - {2K missing one-slip}`, and spectrum
   equality is equivalent to the displayed multiset identity; the `K = 0`
   case (`G = L-1`) holds for every `u`. One correction: the excess pure
   phases are the complement of the cyclic interval `[r, r+h] mod d`, not
   `h+1..d-1` (they coincide only for `r = 0`); e.g. `m = 7`, `d = 3`,
   `u = 001`, `L = 6` has excess phase `0`, not `2`. Repair **R-TWOARC-3**.

   The note's claim (Sec. 3.2) that every lag-valid tuple with `G < L` in
   the exhaustive range has `z = w[:G]` and is spectrum-proportional is
   reproduced: the independent enumeration finds no non-prefix lag solution
   with `G < L` and no bad tuple at all.

   A related wording repair, **R-TWOARC-1**: Sec. 2.2 described `S` and `T`
   as concatenations of length-`m` prefixes of `p` starting at phase `0`.
   The exact decompositions are `S = p[0:m+d] + p[0:G]` and
   `T = p[0:m] + p[0:m]`, and the second segment starts at phase `r`. The
   following `uPvP` / `uPuP` description was already exact.

## 3. Refutation of universal prefix forcing (item 3: PASS)

The example `m = 19`, `d = 2`, `u = 10`, `G = 17`, `L = 16`,
`z = 10101010101010110` is recomputed independently (Block C of the audit
verifier): `z` is a permutation of `w[:G]`, `z != w[:G]`, `G >= L`,
`L_min(19) = 16`, full circular pair counters agree at every `s < 16`, and
the length-16 window multiset of `S` is exactly twice that of `w`. `S` is
not a rotation of `T`.

It is correctly presented as a refutation of "lags force `z = w[:G]`",
**not** as a counterexample to WORDS-LAG: its spectrum is proportional, so
LAG-FIBRE would only force it to be a rotation of `g^2` (and it is not a
counterexample). The enumeration confirms that the non-prefix certificates
are exactly `4` at each of `m = 19, 21, 23` and none elsewhere for
`m <= 24`; at `m = 19` all four are at `L = 16`, and every non-prefix
certificate has `G >= L` (in fact `d = 2`, `u in {01,10}`, `G = L+1`).

## 4. Finite search (item 4: PASS with repair)

**Enumeration and completeness.** The tuples are the labelled
`(m,L,d,u,z)` of the note: `1 <= d < m`, `u in {0,1}^d`,
`w = u^q u[:r]`, and `z` a distinct multiset permutation of `w[:G]`,
`S = w + w[G:m] + z`, `T = w+w`. Completeness for the stated range follows
from WORDS-ARC (audited): every `P`-occurrence carries a full arc, and
Theorem TWO-ARC-CLASS shows every two-arc `S` is of this form after
rotation/swap. The audit's exhaustive reconstruction of all two-arc
configurations for `m <= 8` checks the parametrization directly. The
counting convention is stated explicitly (labelled; no quotient by
rotation, arc swap or smaller period; one `z` per distinct multiset
permutation) and the audit enumerates exactly that convention.

**Independent reproduction.** Block D of
[verify_506_x10_o3_twoarc_audit.py](verify_506_x10_o3_twoarc_audit.py) is a
from-scratch implementation (different structure: the target `T` n11 counts
are computed as twice the circular counts of `w` and cached lazily, and the
`u -> w` construction is direct). It reproduces every row of the note's
table for `m = 13..24` (checked tuples and `N(m,L)`), the `m = 2..12`
subtotals (`19,226` tuples, `852` lag solutions), and the grand totals:
**130,810,706** checked tuples, **53,868** labelled lag-solution
certificates, **12** non-prefix certificates, **0** bad tuples. Full
`(a,b)` pair counters are rechecked on all solutions with `m <= 10` and on
every non-prefix certificate; a separate exhaustive check confirms that,
for binary circular words with equal one-counts, equal `11`-counts at a lag
imply equality of all four pair counts (the identity used by the fast
search). Runtime of the full audit verifier: about 4.5 minutes on
billy-dev, well inside the 30-minute allowance. Memory is a few MB.

**Exploratory probe.** The `d = 2` probe at `m = 25, 27` is exploratory and
is not claimed anywhere in the packet (Block E of the audit verifier checks
that the note contains no `m = 25` / `m = 27` claim).

**Repair R-TWOARC-4.** The Sec. 4.2 parenthetical "the `m <= 12` counts also
agree with the all-word enumeration convention for every allowed `L`" is
not what Block B checks and mixes conventions: Block B compares the
labelled arc counts with a direct enumeration over all arc words `w` for
`m <= 8` only, and the words-note necklace search counts different objects.
The sentence is narrowed to the checked statement; the finite counts
themselves are unchanged and reproduced.

## 5. Scope (item 5: PASS)

Checked against the note and the gap map:

- The full `c = 2` implication is **not** claimed: the note's verdict table
  says "CLASSIFICATION + PROVED SUBCASES; FULL IMPLICATION OPEN", Sec. 3.4
  states that neither the implication nor a spectrum-bad tuple is obtained,
  and the ledger says "WORDS-LAG stays OPEN in general".
- **O3 stays OPEN**; the note and gap map say so, and no leaf is upgraded
  ("No leaf changes status, no constant changes, milestone 2 is not
  complete").
- `c >= 3` is untouched (Sec. 5 explicitly says nothing is proved there).
- `B = L` is unchanged: the note keeps the B-L-EXACT slice in O4, and the
  two-arc analysis has `h = 2m > m >= L`, so it is irrelevant there.
- No other leaf is upgraded; the twoarc gap-map entry remains `OPEN`.

## 6. Packet verifier (item 6: PASS with repair R-TWOARC-5)

`python3 docs/research/verify_506_x10_o3_twoarc.py --quick` runs 73 checks
in about 1 s; the full run (`m <= 24`) runs **81 checks** in 7 min 21 s,
reproducing the reported table, `130,810,706` checked tuples, `53,868` lag
solutions, `12` non-prefix certificates and `0` bad tuples. The checks are
not vacuous in the substantive sense: Block A asserts exact lag equality,
exact window-multiset proportionality and non-rotation on displayed
examples; Block B compares arc counts, bad counts and non-prefix counts
against a direct enumeration over all arc words for `m <= 8`; Block C asserts
`bad = 0` per `m` over a nonempty solution set. Mutation tests on a `/tmp`
copy confirm the checks bite: forcing `spectrum_ok = False` or
`lags_ok = False`, replacing the `m = 19` gap word by the prefix, or dropping
`d = m-1` from the enumeration each make the verifier fail. Several Block A
checks (lengths, first-half equality) are structural sanity checks that are
true by construction; they are harmless but carry no independent content.
The verifier does not check the universal proofs (Secs. 2-3), which is
expected of a finite verifier and is covered by the audit's Blocks A-B.

## 7. Repairs

All repairs are bookkeeping or wording in
[x10-o3-twoarc-506.md](x10-o3-twoarc-506.md); no theorem or count is
weakened.

- **R-TWOARC-1** (Sec. 2.2): `S` and `T` are not concatenations of
  length-`m` prefixes of `p` all starting at phase `0`. Corrected to
  `S = p[0:m+d] + p[0:G]`, `T = p[0:m] + p[0:m]`, with the second segment at
  phase `r = m mod d`.
- **R-TWOARC-2** (Sec. 3.1(3), pure windows): the second `T` segment starts
  at phase `r`; the per-phase formula is corrected. The interval argument
  and the conclusion `spectrum(S) = spectrum(T)` are unchanged (and
  verified exhaustively).
- **R-TWOARC-3** (Sec. 3.2 proposition): the excess pure phases are the
  complement of `[r, r+h] mod d`, not `h+1..d-1` when `r != 0`. The
  multiset identity, the `K` counts and the `K = 0` case are verified.
- **R-TWOARC-4** (Sec. 4.2): the `m <= 12` all-word-comparison parenthetical
  is narrowed to the checked `m <= 8` comparison over arc words.
- **R-TWOARC-5** (Sec. 4.1): the sentence "checks full pair counters and
  circular window multisets on all reported solutions" is corrected. The
  packet verifier checks window multisets on all reported solutions, but
  full pair counters only on the displayed examples and, through Block B, on
  all solutions for `m <= 8`; the fast search itself uses the exact
  `11`-count equivalence. (The audit verifier rechecks full pair counters on
  all solutions with `m <= 10` and on every non-prefix certificate.)

A dated audit repair note listing R-TWOARC-1..5 is added to the note.

## 8. Ledger

**Question.** Independently audit the O3 two-arc packet (#506 milestone 2,
exactly `eps = 1/20`): the exact two-arc classification, the proved
subcases, the prefix-forcing refutation, the exhaustive arc enumeration
`m <= 24`, the scope, and the finite verifier.

**Result.** PASS with repairs R-TWOARC-1..5. The classification theorem and
its proof are correct. The proved subcases are correct as statements; two
proof bookkeeping lines (phase of the second `T` segment) and the
excess-pure phase set are corrected. The `m = 19` example and every finite
count are reproduced exactly by a from-scratch verifier
([verify_506_x10_o3_twoarc_audit.py](verify_506_x10_o3_twoarc_audit.py),
full run `status=OK`): 130,810,706 checked tuples, 53,868 lag solutions,
12 non-prefix certificates, 0 bad. O3 stays OPEN.

**Epistemic class.** Independent audit (PASS with repairs). The universal
statements remain analytical proofs; the finite search remains exact
computation, complete for its labelled range, not a proof beyond it. No
Lean, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; imported
WORDS-INT/ARC/BAL and LAG-TILE/LAG-FIBRE/B-L-EXACT at their audited scopes;
binary alphabet in the finite part; `5m < 6L` (equivalently
`L >= L_min(m)`) for the `R1` range.

**Evidence.** [verify_506_x10_o3_twoarc_audit.py](verify_506_x10_o3_twoarc_audit.py)
(full run: 250,184 checks after the final edits, `fails=0`), the packet
verifier rerun (quick 73 checks, full 81 checks), the mutation tests, and
the line-by-line re-derivation of Secs. 1-3 above.

**Failed approaches.** None needed; no counterexample or refuted theorem
was found. The audit did find that the two phase-bookkeeping lines and the
excess-phase set were wrong as written, which is recorded as repairs rather
than as a failed mathematical approach.

**Recommended next packet.** Prove the remaining `c = 2` steps of Sec. 3.4
(high lags for `G < L`; admissible end swaps for `G >= L`), then extend the
classification to `c = 3`; the corrected phase bookkeeping of R-TWOARC-2/3
is the right coordinate system for that proof.

**Branch and commit.** `research/506-s50-o3twoarcaudit-20261216`, based on
`origin/research/506-s50-o3twoarc-20261215` (`f950b735`) with
`origin/optimal-noisy` (`79e000d7`) merged first; this review and the
independent verifier are committed there (signed commit; `Co-authored-by`
per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-TWOARC-1 to R-TWOARC-5; no mathematical claim of the packet is refuted).
