# Independent audit of the O3 `c = 2` packet (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit; PASS with repairs R-O3C2-1 to R-O3C2-7.**
Audited packet: [x10-o3-c2-506.md](x10-o3-c2-506.md) and
[verify_506_x10_o3_c2.py](verify_506_x10_o3_c2.py) on
`origin/research/506-s50-o3c2-20261216` (tip `0b66ebc7`). Audit branch
`research/506-s50-o3c2audit-20261216`, based on the packet branch with
`origin/optimal-noisy` merged in (already contained at `da47564e`).
Independent verifier: [verify_506_x10_o3_c2_audit.py](verify_506_x10_o3_c2_audit.py),
written from scratch (no code shared with the packet verifier; binary words
are bit masks; standard library only; exact integer arithmetic; no
randomness; no floating point in any decision).

The audit uses the imported results at their audited scopes: WORDS-INT,
WORDS-ARC and WORDS-BAL of [x10-o3-words-506.md](x10-o3-words-506.md)
(audit [x10-o3-words-506-review.md](x10-o3-words-506-review.md)),
Theorem TWO-ARC-CLASS with repairs R-TWOARC-1..5 of
[x10-o3-twoarc-506.md](x10-o3-twoarc-506.md) (audit
[x10-o3-twoarc-506-review.md](x10-o3-twoarc-506-review.md)), and LAG-TILE,
LAG-FIBRE and Lemma B-L-EXACT of [x10-o3-lag-506.md](x10-o3-lag-506.md)
(audit [x10-o3-lag-review-506.md](x10-o3-lag-review-506.md)). The scope lock
of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) is
unchanged.

## 0. Verdicts

| # | Audited item | Verdict |
|---|---|---|
| 1 | Lemma C2-FORM and Lemma C2-DEFECT: statements, hypotheses (`5m < 6L`, all-words fibre convention) and proofs | **PASS** |
| 2 | Proposition ANAGRAM-FAIL: exact witness, minimality `m = 7`, not in the arc family for any `d`, presented only as a refutation of a proof route | **PASS with repair** R-O3C2-4 |
| 3 | Regime `G >= L`: the slip decomposition, the pure-window identity, the one-slip reduction, stated as sufficient and not necessary | **PASS with repair** R-O3C2-5 |
| 4 | Finite evidence: C2-ROT (`54` instances at `m <= 18`; `3` of `24310` at `m = 19`), the `m = 13` fibre example, C2-PREF (`2102` instances at `m <= 12`) | **PASS with repairs** R-O3C2-1, R-O3C2-2, R-O3C2-7 |
| 5 | `c = 3` setup: C3-PER, C3-BAL, C3-TILE | **PASS with repair** R-O3C2-3 |
| 6 | Scope: neither missing `c = 2` step claimed proved, WORDS-LAG OPEN for `c = 2`, O3 OPEN, no other leaf upgraded, `B = L` unchanged | **PASS** |
| 7 | Packet verifier: rerun, `8330` checks test the stated claims and are not vacuous | **PASS with repairs** R-O3C2-1, R-O3C2-6 |

AUDIT-STATUS: <<item 1 **PASS** (C2-FORM and C2-DEFECT re-derived; the defect identity is rechecked for every binary `X` and anagram `A` at `m <= 10` and every `s` including `0`, while the packet verifier checks only arc-shaped pairs at `m <= 8` and `s >= 1`, a coverage repair); item 2 **PASS with repair** R-O3C2-4 (`m = 7`, `L = 6` witness recomputed with full pair counters, primitive `X`, no arc-family member for any `d <= m`, minimality exhaustive over every `X` at `m <= 6`, where every lag-valid pair has `A = X`; only a `d = m` parenthetical is narrowed); item 3 **PASS with repair** R-O3C2-5 (slip decomposition re-derived, pure `p`-part automatic, conditions sufficient and explicitly not necessary, both sufficient conditions failing at `m = 19` while the spectrum holds; the `h = m-L` notation is disambiguated from `h = |S|`); item 4 **PASS with repairs** R-O3C2-1, R-O3C2-2, R-O3C2-7 (C2-ROT reproduced for every `u`: 60 instances, 54 canonical, exactly one lag-valid `z` per instance at `m <= 18` and it is `P`; `m = 19` exactly 3 of 24310 for both `u`, all rotations; `m = 13` fibre 11 mates, 10 bad; C2-PREF reproduced for every `u`: 16160 instances, 2102 canonical, 307 with a solution, every solution `z = P`; the stale `6212` count and the unproved necessity sentence are corrected); item 5 **PASS with repair** R-O3C2-3 (C3-PER, C3-BAL and C3-TILE re-derived; the C3-PER overlap chain is corrected for the wrap-around orientation; the displayed example has one overlap, a gap of length 3 and balanced multisets); item 6 **PASS** (neither `c = 2` step claimed proved, WORDS-LAG OPEN for `c = 2`, `O3` stays OPEN, `B = L` unchanged, no leaf upgraded); item 7 **PASS with repairs** R-O3C2-1, R-O3C2-6 (packet verifier rerun: 8330 checks in about 1.2 s; mutations in Blocks A--D are caught; the displayed `m = 4` bad prefix and the `d = m` arc-family case are not tested by it, both checked in [verify_506_x10_o3_c2_audit.py](verify_506_x10_o3_c2_audit.py)); `O3` stays **OPEN**>>

## 1. Lemma C2-FORM and Lemma C2-DEFECT (item 1: PASS)

**C2-FORM.** The statement `S = X A`, `T = X X`, `A ~ X`,
`S = p[0:m+d] + z`, `T = p[0:m] + p[0:m]` with `X = w`, `A = v z`,
`v = w[G:m]` is re-derived. The proof is correct:
`v = rot_r(u)` because `w = u^q u[:r]` and `G = m-d = (q-1)d + r`; hence
`multiset(v) = multiset(u)` and `multiset(A) = multiset(u) + multiset(P) =
multiset(w)`. The last identity uses `w = P v` and `v ~ u`. Also
`w + w[G:m] = p[0:m] + p[m:m+d] = p[0:m+d]` since `m = G + d` and `p` is
`d`-periodic. The independent verifier checks all four decompositions for
every `(m, d, u, z)` with `m <= 12`, and additionally that `T` has twice
the circular pair counts and twice the circular window multisets of `w`.

**Hypotheses.** Both lemmas are purely combinatorial identities on circular
words: they use neither `5m < 6L` nor the all-words fibre convention `C_506`
nor primitivity. `5m < 6L` is part of the packet's setting and is used by the
regime arguments (Secs. 3--4), not by these identities; the fibre convention
enters only through the exclusion of the tiling case (`LAG-TILE` with
primitive `S in C_506`, Sec. 1). That is consistent with how the note states
them and is not a defect.

**C2-DEFECT.** The statement is re-derived. Write `T_i = w_{i mod m}` and
`S = T + e` with `e_{m+j} = b_j = A_j - X_j`. Expanding `S_i S_{i+s}` gives
the linear terms `sum_j b_j w_{j-s}` and `sum_j b_j w_{j+s}`, and the
quadratic term `sum_{j<m-s} b_j b_{j+s}` (positions `i = m+j` whose shifted
partner is still inside the support). The proof is correct, including the
`s = 0` case: `2 sum_j b_j w_j + sum_j b_j^2 = #(A=1,X=0) - #(A=0,X=1) = 0`
because `A ~ X`. The binary equivalence used afterwards (equal one-counts
and equal `11`-counts at a lag determine all four pair counts) is checked
exhaustively for every circular binary word with `n <= 8` and every lag.

**Independent check.** The audit verifier checks the defect identity for
**every** binary `X` and **every** anagram `A`, at every `m <= 10` and every
`0 <= s < m` (3,233,368 checks in total across all blocks, under a minute). The
packet verifier checks it only for arc-shaped `(m, d, u, z)` with `m <= 8`
and `1 <= s < m`; that is a narrower instance of the general statement, not
a false one. R-O3C2-6 records the `s = 0` part of that wording in Sec. 7.

## 2. ANAGRAM-FAIL (item 2: PASS with repair R-O3C2-4)

The witness `m = 7`, `L = 6`, `X = 0001011`, `A = 0001101` is recomputed
exactly: `5m = 35 < 36 = 6L`; `A` is an anagram of `X`; `X` is primitive
(length 7 prime, not constant); all four pair counters agree with `T = X X`
at every `s = 0..5`; and the length-6 window multisets of `S = X A` and
`T = X X` differ. The note does not claim `S in C_506` and does not claim
that WORDS-LAG fails; it says explicitly that the anagram strengthening is
false and that a proof must use the arc-specific relation between `A` and
`X`. The witness is not in the two-arc family for any `d`, so it cannot
satisfy `(a)` and `(b)` for a count-1 pattern of a two-arc configuration; it
is consistent with the two-arc search finding no bad tuple. The presentation
is therefore only a refutation of a proof route, as required.

**Minimality.** The audit verifier repeats the exhaustive check over
**every** `X` (no rotation quotient), every anagram `A` and every `L` with
`5m < 6L` and `L <= m`, for `m <= 6`, and finds no lag-valid pair with
differing spectra. Stronger: every pair `(X, A)` that is lag-valid for
some allowed `L` at `m <= 6` has `A = X` (4, 8, 16, 32, 64 such pairs for
`m = 2..6`), so at those lengths the lags
alone already force `A = X` and there is nothing to refute. The first
non-identity lag-valid pair is the `m = 7` witness.

**Repair R-O3C2-4.** Sec. 2.1 says the tuple fails the arc structure for
every `d in [1, m]` and adds "(checked for all `d` in the verifier)". The
packet verifier loops over `d < m` only. The statement is true for `d = m`
as well (`G = 0`, `v = X`, and `A != X`), and the audit verifier checks it;
the parenthetical is narrowed to say that the verifier checks `d < m` and
why `d = m` fails.

## 3. Regime `G >= L`: slip decomposition (item 3: PASS with repair R-O3C2-5)

The decomposition is re-derived from the definition. The segment starts
(slips) are `0, m+d` for `S` and `0, m` for `T`; consecutive slips are at
distance `m+d`, `G` for `S` and `m` for `T`, all `>= L` because `G >= L` and
`m >= L`. Hence a length-`L` window contains at most one slip.

*Pure windows.* For `S`: starts `0..h+d` in the `p`-segment and `0..h-d` in
`z` (`h = m-L`). For `T`: starts `0..h` in each of the two segments, and both
segments are `p[0:m]`, so both contribute phase `i mod d`: `2 c_h(a)` copies
of phase `a`. For `S`'s `p`-segment `[0,h+d]` is `[0,h]` plus one full period,
so it contributes `c_h(a) + 1`. The `p`-parts therefore match automatically,
and `S-pure = T-pure` is exactly
`{z[t:t+L] : 0 <= t <= h-d} = {p[a:a+L] : c_h(a) - 1 copies}`. This is correct
as written; I recomputed it from first principles on instances with `r != 0`
(e.g. `m = 14`, `L = 11`, `d = 3`) and the multisets agree.

*One-slip windows.* With `t = 1..L-1` letters before the slip,
`T_t = p[m-t:m] + p[0:L-t]` occurs twice in `T`;
`U_t = p[m-t:m] + z[0:L-t]` and `V_t = z[G-t:G] + p[0:L-t]` occur once
each in `S`. This is correct (`t <= G` is needed at the slip `0`, and
`G >= L > t`; `t < L < m` at the slip `m+d`). The resulting identity is
correctly labelled a **sufficient** condition: the note says explicitly
that the categories can cancel against each other and that the conditions
are not necessary. I confirmed that for the `m = 19` end swap
`z = rot_2(P)` both sufficient conditions fail (the pure-window multiset
differs from `M_h - M_d`, and the one-slip multisets differ) while
`spectrum_16(S) = 2 spectrum_16(w)` holds, so non-necessity is witnessed.

The audit verifier also checks the two identities on all 60 `G >= L`
instances with `m <= 18`: the p-part difference `T-pure - S-p` is exactly
`M_h - M_d`, the pure identity is equivalent to the z-window identity (both
hold for the prefix `z = P`), and whenever the one-slip identity holds the
full spectrum is proportional. The one-slip identity holds in 54 of the
60 instances, so it is not necessary either.

**Repair R-O3C2-5.** The overlap parameter `h = m - L` used in Secs. 3--4
collides with `h = |S| = 2m` of Sec. 1 (and with `h = 3m` in Sec. 5). The
formulas are correct only with `h = m - L`; a sentence after the Sec. 3
heading now says so explicitly, and Sec. 1 no longer writes `h = 2m` for
`|S|`.

## 4. Finite evidence (item 4: PASS with repairs R-O3C2-1, R-O3C2-2, R-O3C2-7)

All statements below are finite evidence, complete for the stated ranges,
never proof; the note labels C2-ROT and C2-PREF as conjectures.

**C2-ROT.** The audit verifier enumerates every `(m, L, d, u)` with
`2 <= m <= 18`, `floor(5m/6)+1 <= L <= m`, `1 <= d < m`, `G = m-d >= L`, and
every multiset permutation `z` of `P`, for **every** `u` (not only the
canonical representative). Result: 60 instances for all `u` (54 with `u`
canonical, the note's count), and in every instance **exactly one** lag-valid
`z`, namely `P`. So the check at `m <= 18` has real content ("no second lag
solution"), and every lag-valid `z` is a rotation of `P`. Restricting to
canonical `u` is legitimate because the property is invariant under rotating
`u` (rotating `u` rotates `w`, `P`, `v` and `z` together). No instances occur
for `m <= 6`, so the verifier's loop starting at `m = 4` is complete.

**`m = 19`, `L = 16`, `d = 2`.** `G = 17`, `P = (10)^8 1`, `C(17,9) = 24310`
gap words. For each `u in {10, 01}` exactly 3 are lag-valid; all three are
rotations of `P`; all three have `spectrum_16(S) = 2 spectrum_16(w)`. For
`u = 10` they are exactly `P`, `01 P[2:]` and `P[:14] 110`. The verifier's
count and set match the note.

**The `m = 13`, `L = 11`, `d = 2`, `u = 01` fibre example.** Exactly 11
anagrams of `P` share `P`'s circular 11-spectrum (they are the 11 distinct
rotations of `P`), and exactly 10 of them have
`spectrum_11(S) != 2 spectrum_11(w)`; `P` is the only good one. Moreover no
non-prefix member of the fibre is lag-valid (a lag-valid bad one would be a
bad two-arc tuple, contradicted by the audited enumeration). The example
correctly shows that "same circular spectrum as `P`" is not sufficient.

**C2-PREF.** For `m <= 12`, every `(m, L, d, u)` with `G < L` and
`K = L-G-1 >= 1`, and every multiset permutation `z` of `P`, imposing only
the high lags `s = G+1..L-1` leaves `z = P` as the only solution. Counts:
2102 instances with canonical `u`, 307 of them with a solution; over all
`u`, 16160 instances and 794 with a solution. The packet verifier starts at
`m = 3`; there is no `K >= 1` instance at `m = 2`, so the range is complete.
Full pair counters are rechecked on every solution.

**Counting convention.** An instance is a tuple `(m, L, d, u)` counted once;
`u` is taken canonical up to rotation (nothing is quotiented by rotations of
`S` or by smaller periods of `w`). The note states "all d, all canonical u,
all L"; the all-`u` runs above confirm that the canonical quotient loses
nothing.

**Repair R-O3C2-1.** The note's Sec. 7 said the packet verifier runs `6212`
checks; it prints `8330` (the header and the ledger already said `8330`).
**Repair R-O3C2-2.** Sec. 3.3 said sharing `P`'s circular spectrum is
"neither necessary ... nor sufficient", justifying non-necessity with
`m = 19`. At `m = 19` all three lag-valid words are rotations of `P` and do
share its circular spectrum, and no lag-valid word outside the rotation
orbit is known in the checked range; necessity is open (C2-ROT would give
it). The sentence is narrowed to "not sufficient; necessity open".
**Repair R-O3C2-7.** Sec. 3.4 attributed C2-ROT to the two-arc enumeration
at `m <= 24`; that enumeration establishes no bad tuple but does not test
rotation membership. The sentence is narrowed to the direct `m <= 19`
evidence. (Combining the audited enumeration's non-prefix certificates with
the rotation check of those 12 certificates in the audit verifier does give
C2-ROT for `m <= 24`, since every other lag solution is the prefix `P`; this
is an audit remark, not a claim of the note.)

## 5. The `c = 3` setup (item 5: PASS with repair R-O3C2-3)

**C3-PER.** The lemma is true: for a consistent pair of arcs spelling the
same `w`, an overlap position read at offsets `x` and `x'` gives
`w[x] = w[x']`, and `x' = x - delta` (mod `m`) with `delta` the shorter
circular distance. The audit verifier brute-forces every consistent two-arc
configuration on `Z_{3m}` for `m <= 6`, both orientations, and confirms
`w[x] = w[x-delta]` for `delta <= x < m`. The displayed proof chain,
however, writes the shared position as `s_j + x - delta`, which equals
`s_i + x` only when `delta = s_j - s_i`; for the wrap-around case
`delta = 3m - (s_j - s_i)` the shared position is `s_i + x - delta = s_j + x`.
The lemma is unchanged; the proof line is corrected (R-O3C2-3).

**C3-BAL.** Correct: it is WORDS-BAL, whose proof is independent of `c`
(sum the `c` arc multisets, use `(lag)` at `s = 0`). On the displayed
configuration (`m = 6`, `w = 001001`, starts `0, 3, 12`) the audit verifier
recomputes: one overlap region of length 3 at `delta = 3`, a gap of length 3,
gap letters `001` and overlap extras `001`.

**C3-TILE.** Correct: starts `0, m, 2m` tile `Z_{3m}`, `S = w^3` is a
rotation of `g^3` and is non-primitive; LAG-TILE applies. Verified for every
`w` and `m <= 6`.

The classification itself is labelled OPEN and is not claimed.

## 6. Scope (item 6: PASS)

Checked against the note, the gap map and the ledger:

- Neither missing `c = 2` step is claimed proved: Sec. 3.4 says "neither is
  proved" for C2-ROT and the spectrum statement, Sec. 4.4 says the high-lag
  step is not obtained, and the verdict table marks items 5--7 as
  CONJECTURE/OPEN finite evidence.
- **WORDS-LAG stays OPEN for `c = 2`**: the ledger says so; the anagram
  counterexample is explicitly not a counterexample to WORDS-LAG.
- **O3 stays OPEN**: stated in the header, Sec. 6 and the ledger; the gap-map
  entry E16 remains labelled `OPEN` with "no branch covers all of `R1`". The
  audit adds no upgrade; no other leaf changes status.
- **`B = L` unchanged**: Sec. 6 keeps the `B = L` slice in O4 via Lemma
  B-L-EXACT; the `c = 2` analysis has `h = 2m > m >= L` and does not touch it.
- The `c = 3` classification is not claimed; milestone 2 is not complete.

## 7. Packet verifier (item 7: PASS with repairs R-O3C2-1, R-O3C2-6)

Rerun: `python3 docs/research/verify_506_x10_o3_c2.py` prints
`OK: 8330 exact checks passed` in about 1.2 s. Per block: A 6039, B 41,
C 61, D 2164, E 25 checks.

**Do the checks test the stated claims, and are they non-vacuous?** Block A
asserts exact identities on the `m = 19` example and the defect equation on
arc-shaped data; Block B asserts the exact witness, primitivity, the arc
exclusion and the minimality search; Block C asserts rotation inclusion,
the exact `m = 19` count and the exact `m = 13` fibre counts; Block D
asserts `K = 0` proportionality, the existence of a bad `K >= 1` prefix and
the `2102`/`307` counts; Block E asserts the displayed `c = 3` identities.
Mutation tests on a copy confirm that the checks bite: changing `X` in
Block B fails 2 checks; changing the expected `m = 19` count to 4 fails 1;
changing `54` to `55` fails 1; corrupting the defect's quadratic range
fails 664. One mutation is not caught: widening the high-lag range from
`s = G+1..L-1` to `s = G..L-1` still passes, because the lag at `s = G`
adds no constraint in the checked range. This is a sensitivity limit, not a
false claim.

**Coverage limits (reported, not failures).** Block A's defect check is
arc-shaped only (`m <= 8`, `s >= 1`; the general identity and `s = 0` are
covered by the audit verifier). Block B checks the arc family for `d < m`
only (R-O3C2-4). Block C tests lags through the exact `11`-count
equivalence rather than full pair counters; the audit verifier rechecks
full pair counters on every lag-valid `z`. Block D's bad-prefix check
searches for some instance instead of checking the displayed
`(4, 4, 3, 001)`; the audit verifier checks the displayed one exactly
(`G = 1`, `K = 2`, `S = 00100100`, `T = 00100010`, spectra differ). Block E
is a single displayed example (checked independently).

**Repair R-O3C2-6.** Sec. 7 item A said the defect identity is checked for
"every `s`"; the packet verifier checks `1 <= s < m`. The note now says so;
`s = 0` is the automatic 1-count identity proved in Sec. 1.2.

## 8. Repairs

All repairs are in [x10-o3-c2-506.md](x10-o3-c2-506.md); a dated audit
repair note R-O3C2-1..7 is added there. No theorem statement is weakened
and no finite count changes.

- **R-O3C2-1** (Sec. 7): `6212` checks corrected to `8330`.
- **R-O3C2-2** (Sec. 3.3): "neither necessary nor sufficient" narrowed to
  "not sufficient; necessity open". At `m = 19` all lag-valid words are
  rotations of `P` and share its circular spectrum.
- **R-O3C2-3** (Sec. 5.2, proof of C3-PER): the overlap chain is corrected
  for the wrap-around orientation `delta = 3m - (s_j - s_i)`.
- **R-O3C2-4** (Sec. 2.1): the arc-family exclusion is checked for `d < m`
  by the verifier; `d = m` fails because `A != X`.
- **R-O3C2-5** (Secs. 1 and 3--4): the overlap parameter `h = m - L` is
  disambiguated from `h = |S|`.
- **R-O3C2-6** (Sec. 7 item A): "every `s`" narrowed to `1 <= s < m`.
- **R-O3C2-7** (Sec. 3.4): C2-ROT is no longer attributed to the two-arc
  enumeration at `m <= 24`; only the direct `m <= 19` check is claimed.

## 9. Ledger

**Question.** Independently audit the O3 `c = 2` packet (#506 milestone 2,
exactly `eps = 1/20`): Lemmas C2-FORM and C2-DEFECT, the anagram-strengthening
refutation, the `G >= L` slip decomposition, the finite evidence (C2-ROT,
the `m = 13` fibre example, C2-PREF), the `c = 3` setup, the scope and the
packet verifier.

**Result.** PASS with repairs R-O3C2-1..7. Both lemmas are correct and were
rechecked at a wider scope than the packet verifier (every binary `X` and
anagram `A`, `m <= 10`, every `s` including `0`). ANAGRAM-FAIL is exact, `m = 7`
is minimal (every lag-valid pair at `m <= 6` even has `A = X`), and the
witness is outside the arc family for every `d`. The slip decomposition is
correct and correctly labelled sufficient-only; both sufficient conditions
fail at the `m = 19` end swap while the spectrum is proportional. The finite
evidence is reproduced independently and completely for its ranges, with the
counts 54 (60 over all `u`) instances for C2-ROT, 3 of 24310 at `m = 19`,
11/10 at the `m = 13` fibre, and 2102/307 (16160/794 over all `u`) for
C2-PREF. The `c = 3` period, balance and tiling statements are correct; the
C3-PER proof line needed the wrap-around repair. Scope is unchanged and O3
stays OPEN.

**Epistemic class.** Independent audit (PASS with repairs). The universal
statements remain analytical proofs; the finite searches remain exact
computation, complete for their ranges, not proof beyond them. No Lean, no
milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; imported
WORDS-INT/ARC/BAL, TWO-ARC-CLASS with R-TWOARC-1..5, LAG-TILE, LAG-FIBRE and
B-L-EXACT at their audited scopes; all-words fibre convention; binary
alphabet in the finite part; `5m < 6L`.

**Evidence.** [verify_506_x10_o3_c2_audit.py](verify_506_x10_o3_c2_audit.py)
(3,233,368 checks, `OK`, under a minute), the packet verifier rerun (8330 checks,
`OK`), the per-block counts and mutation tests in Sec. 7, and the
line-by-line re-derivations in Secs. 1--5 above.

**Failed approaches.** None needed: no counterexample and no refuted theorem
was found. The found issues are a stale check count, an unproved necessity
claim, a wrap-around proof line, a notation collision and verifier coverage
gaps, recorded as repairs rather than as failed mathematical approaches.

**Recommended next packet.** Prove C2-ROT from the defect equations
(residue sums and truncated autocorrelations, starting with a rotation
defect), or prove C2-PREF and then the `G < L` multiset identity; the
`X A` versus `X X` formulation and the exact defect equations are the right
coordinate system. Then extend the classification to `c = 3`.

**Branch and commit.** `research/506-s50-o3c2audit-20261216`, based on
`origin/research/506-s50-o3c2-20261216` (`0b66ebc7`) with
`origin/optimal-noisy` (`33044be5`) merged in; this review, the independent
verifier and the repairs are committed there (signed commit; `Co-authored-by`
per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-O3C2-1 to R-O3C2-7; no mathematical claim of the packet is refuted and no finite count changes).
