# Independent audit of the two-petal front of `TB`: short-petal exclusion, boundary case `p = q = L`, and the exact `B(2,7)` search (#506, milestone 2, leaf O1, gap-map entry E10)

Status: **independent audit; PASS with repairs R-O1PE-1-R-O1PE-5, applied on
this audit branch.** Session 50, 2026-12-22, branch
`research/506-s50-o1petalsaudit-20261222`, based on
`origin/research/506-s50-o1petals-20261222` at `30a31d70` with
`origin/optimal-noisy` (`9e228c1a`) merged first. Exactly `epsilon = 1/20`
symmetric substitution; no other noise rate. Milestone 2 is **not** claimed,
no general lower bound is proved, and leaf O1 stays **OPEN** on `Res400`.

Audited target: [x10-o1-petals-506.md](x10-o1-petals-506.md) at `30a31d70`
(signed commits `73275e60`, `19666c1e`, `30a31d70`) with its verifier
[verify_506_x10_o1_petals.py](verify_506_x10_o1_petals.py) and corrected
searcher [verify_506_x10_o1_petals_search.go](verify_506_x10_o1_petals_search.go),
and the O1 progress paragraph it added to [m2-gap-map-506.md](m2-gap-map-506.md).

Inputs read on `origin/optimal-noisy` (`9e228c1a`) and the target branch, at
their audited scope: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O1 and
E10 entries of [m2-gap-map-506.md](m2-gap-map-506.md) with all
`AUDIT-STATUS` paragraphs; [x10-o1-upper2-506.md](x10-o1-upper2-506.md) with
[x10-o1-upper2-506-review.md](x10-o1-upper2-506-review.md) (R-O1UP-1..7);
[x10-o1-struct-506.md](x10-o1-struct-506.md) with
[x10-o1-struct-506-review.md](x10-o1-struct-506-review.md) (R-O1ST-1..8);
[x10-o1-jointw-506.md](x10-o1-jointw-506.md) with
[x10-o1-jointw-506-review.md](x10-o1-jointw-506-review.md) (R-O1JW-1..7);
[x10-o1-span3-506.md](x10-o1-span3-506.md) with
[x10-o1-span3-506-review.md](x10-o1-span3-506-review.md) (R-O1SP-1..3);
[x10-o1-band-506.md](x10-o1-band-506.md) with
[x10-o1-band-506-review.md](x10-o1-band-506-review.md) (R-O1B-1..7);
[x10-o1-tb2-506.md](x10-o1-tb2-506.md) with
[x10-o1-tb2-506-review.md](x10-o1-tb2-506-review.md) (R-O1TB2-1..5);
[x10-o1-pair-506.md](x10-o1-pair-506.md) with
[x10-o1-pair-506-review.md](x10-o1-pair-506-review.md) (R-O1P-1..3);
[x10-o1-rig2-506.md](x10-o1-rig2-506.md) with
[x10-o1-rig2-506-review.md](x10-o1-rig2-506-review.md) (R-O1R2-1..3); and the
earlier O1 notes listed in the target's Sec. 1 with their reviews
([x10-o1-rig-506.md](x10-o1-rig-506.md),
[x10-o1-share-506.md](x10-o1-share-506.md),
[x10-o1-fibre-506.md](x10-o1-fibre-506.md),
[x10-o1-l5-506.md](x10-o1-l5-506.md),
[x7-o1-tb-506.md](x7-o1-tb-506.md), [x7-o1-tag0-506.md](x7-o1-tag0-506.md),
[x10-o1-d0-506.md](x10-o1-d0-506.md), [x10-o1-tbdec-506.md](x10-o1-tbdec-506.md),
[x10-o1-r04-506.md](x10-o1-r04-506.md), [x10-o1-jp-506.md](x10-o1-jp-506.md),
[x7-o1-arm-506.md](x7-o1-arm-506.md), [x7-o1-r0-506.md](x7-o1-r0-506.md),
[x7-balance-506.md](x7-balance-506.md)) . Only repaired forms are used;
R-O1UP-1..7, R-O1ST-1..8, R-O1JW-1..7, R-O1SP-1..3, R-O1B-1..7,
R-O1TB2-1..5, R-O1P-1..3, R-O1R2-1..3, R-O1R-1..6, R-O1L-1..7, R-O1T-1..8,
R-O1JP-1..7, R-O1D-1..3, R-S1..8, R-F1..2, R-L5-1..4, R-TB1..7, R-r0-1..6,
R1..R5 and every earlier repair stay in force.

Method: I did not write the target. I re-derived the proofs by hand and wrote
an independent verifier,
[verify_506_x10_o1_petals_audit.py](verify_506_x10_o1_petals_audit.py)
(`274` exact checks, pinned total, fatal blocks, semantic mutations, about
`68` s and `23` MB peak RSS, standard library only, no code shared with the
packet verifier), and an independent searcher,
[verify_506_x10_o1_petals_audit_search.go](verify_506_x10_o1_petals_audit_search.go)
(own implementation, exact SHA-256 signature of the reduced fractions with an
exact cross-multiplication recheck of every digest class, full offset sets
taken modulo the cycle length), which reproduces the cap-25 `B(2,7)` table and
summary.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | `TB cap C_506`: a `TB` truth exhibited (every coordinate and membership side condition) or the cap proved empty | **PASS** (no truth is exhibited and no emptiness proof is claimed; the cap stays **OPEN**, which the note states, and the two-petal route is only a sufficient construction) |
| 2 | The two-petal fronts: two-petal part of `TB` claimed empty, or a two-petal `TB` truth exhibited | **PASS with repair** R-O1PE-1 (Theorem 4.1(3) and Corollary 4.2 narrowed: triple balance is not available for every `TB` truth at large `L`); **PASS with repair** R-O1PE-2 (Theorems 3.1 and 3.2 use only degree-`2` marginals, which keeps Theorem 4.1(4)-(5)) |
| 3 | Every exact computation: rerun the verifier; recompute a meaningful part with own code | **PASS** (packet verifier reruns green at `111` checks; every pinned datum reproduced by the independent verifier; the cap-25 `B(2,7)` row reproduced by the independent searcher) |
| 4 | Imports at their audited scope, repaired forms, no claim removed by an earlier audit reintroduced (in particular `r0 <= L-1`, R-O1P-1) | **PASS** (each import checked against its repaired statement; the note's `p = q` sentence is a new valid argument, not R-O1P-1's invalid circulation step) |
| 5 | Failed approaches recorded, not used | **PASS** |
| 6 | Scope: O1 OPEN on `Res400`, no leaf upgraded, milestone 2 not complete, exactly `epsilon = 1/20`, no new axiom, `sorry` or `admit` | **PASS** |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing, non-vacuous; at least 10 further mutations incl. statement-level | **PASS with repairs** R-O1PE-3, R-O1PE-4 (two descriptions of what the verifier checks in Sec. 5 are wrong) and R-O1PE-5 (hash scope for short cycles); 16 further mutations tried, all caught |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair** R-O1PE-1 (one conditional sentence narrowed; the `AUDIT-STATUS` is added below and E10 stays `LABEL: OPEN`) |

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1PE-1-R-O1PE-5 (applied on this audit branch to [x10-o1-petals-506.md](x10-o1-petals-506.md) and the O1 gap-map entry; every packet item passes after the repairs, the independent verifier [verify_506_x10_o1_petals_audit.py](verify_506_x10_o1_petals_audit.py) runs `274` exact checks with a pinned total in about `68` s and `23` MB peak RSS, and O1 stays **OPEN**).

## 1. `TB cap C_506` (item 1)

**PASS.** The note exhibits no `TB` truth, so there is no coordinate or
membership side condition to check, and it claims no emptiness proof. Its
"TB cap" paragraph states the cap stays **OPEN** ("No `TB` truth is exhibited
and none is excluded"), and the verdict table says the same ("OPEN
(unchanged)"). The two-petal reduction is presented as a sufficient route,
not as an emptying proof, and the cap is not claimed empty anywhere in the
note. The product-weight paragraph (centered weight covers `r0 = L`,
`r0 = L-1`, `r0 <= 16`; the band `17 <= r0 <= L-2` is open beyond the
padded-arm crossovers) is consistent with the repaired scopes of
[x10-o1-tb2-506.md](x10-o1-tb2-506.md) (R-O1TB2-1..5) and
[x10-o1-band-506.md](x10-o1-band-506.md) (R-O1B-1..7); no truth is decided by
that arm there either. The gap-map entry E10 keeps `LABEL: OPEN`.

## 2. The two-petal fronts (item 2)

**PASS with repairs R-O1PE-1, R-O1PE-2.**

### 2.1 Theorem 3.1 (short petal) and Theorem 3.2 (boundary `p = q = L`)

Both are correct, and I re-derived them.

*Theorem 3.1.* Rigidity (Theorem 2.1 of
[x10-o1-rig-506.md](x10-o1-rig-506.md), audited R-O1R-1..6, statement
unchanged by the repairs) gives `p = q <= L-1` from equal normalized
degree-`2` marginals and simplicity of both cycles. With the shared window `v`
of length `L-1 >= p` at position `0`, `v` is a factor of `C^inf` and of
`Y^inf`, so both are `u^inf` for the same `u = v[0..p-1]`, a rotation of `C`
and of `Y`; two primitive words of equal length that are periods of the same
bi-infinite word are rotations of each other, so `C = Y` as circular words and
the vertex sets coincide (`p >= 1`), contradicting exactly one shared vertex.

*Theorem 3.2.* With `C = (v,c)`, `Y = (v,y)`, `c != y`, equal normalized
degree-`2` marginals at `A = (0,1)` give `M_1(C) = M_1(Y)` as integer bigram
multisets (equal lengths), and the displayed identity
`B_v + {(u,c),(c,s)} = B_v + {(u,y),(y,s)}` gives the case analysis I checked
exhaustively: distinct-distinct forces `c = y`, and a coincidence on one side
forces both sides to be `2{(u,u)}`, hence `c = y`. Every case contradicts
`c != y`. This includes `L = 2` (`B_v` empty, `u = s`).

*Repair R-O1PE-2 (2026-12-22).* Neither proof uses the degree-`3`
hypothesis: Theorem 3.1 uses rigidity (degree `2`) and Theorem 3.2 the bigram
counts at `A = (0,1)` (degree `2`). I recorded this in the note after
Theorem 3.2. It is load-bearing for Theorem 4.1(4)-(5) after R-O1PE-1.

### 2.2 Theorem 4.1 and Corollary 4.2

Items (1), (2), (4), (5) are correct:

1. `min(m,m2) = 1`: Lemma 4.1 of [x10-o1-share-506.md](x10-o1-share-506.md)
   as repaired R-S1 (shared-vertex hypothesis, which holds here) gives
   `F >= N(m,m2)` at `F(c_S) = 1`, and `N(m,m2) = 1` exactly when
   `min(m,m2) = 1` (I re-checked the necklace counts by Burnside,
   `N(2,2) = 2`, `N(3,3) = 4`, `N(m,m2) >= 2` for `2 <= m,m2 <= 6`).
2. Exactly one shared vertex: the spectrum graph of the single word `S` is
   connected, so `k >= 1` (Theorem 4.3(1) proof of the share note), and
   `k >= 2` contradicts the singleton fibre by Theorem 2.1 of
   [x10-o1-fibre-506.md](x10-o1-fibre-506.md) (audited R-F1: edge-disjoint
   petals, which the two-petal form gives). The proof sentence now records
   both halves.
4. `|C| >= L` is the `PB1` definition of the varying cycle; `|Y| >= L` is
   Theorem 3.1 (degree-`2` form, R-O1PE-2) because `|Y| <= L-1` is excluded.
5. `not (|C| = |Y| = L)` is Theorem 3.2 (degree-`2` form, R-O1PE-2).

*Item (3) is not established in general, and this is the one substantive
finding.*

*Repair R-O1PE-1 (2026-12-22).* Theorem 4.1(3) says a two-petal `TB` truth has
equal normalized degree-`2,3` marginals, "triple balance plus the two-petal
reduction". But `TB = PB1 \ A3*` is exactly the triple-balanced case only at
`L = 400` ([x7-o1-tag0-506.md](x7-o1-tag0-506.md) Sec. 7: the `A3*` threshold
is `< 1` for every pattern at `L = 400` because `560 V3max * 400 < C'`). At
larger `L`, `TB` contains truths whose triple numerators are nonzero but
sub-threshold, as stated in Corollary 4.3 of [x7-o1-tb-506.md](x7-o1-tb-506.md)
as repaired R-TB1 ("this is all of `TB` at `L = 400`, but at larger `L` the set
`TB` also contains truths with nonzero sub-threshold triple numerators").
Triple balance is therefore a hypothesis, not a consequence, and Theorem
4.3(2) of the share note (repaired R-S3) is stated under it.

What survives exactly (and is now in the note): let `S` be a two-petal truth
and `P` a degree-`3` pattern. `N_P(S) = |p d_h(P) - e_P h| =
m2 |p d_Y(P) - q d_C(P)|`.

* If `S` is not triple-balanced, some `N_P` is a nonzero integer, so
  `N_P >= 1`, and `P` witnesses `A3*` whenever
  `560 Var_P L <= C'`, i.e. whenever `560 V3max L <= C'` with
  `V3max = 9 alpha^6 + 1/4 = 387335047633/30840979456 >= Var_P`. This holds
  at `L = 400` and for every `L <= 178114`, so there `TB` forces triple
  balance.
* If `p = q`, then `N_P = m2 p |d_Y(P) - d_C(P)|` is a nonzero multiple of
  `p >= L`, and `L^2 >= 560 V3max L/C'` for every `L >= 400`; triple
  balance is forced at every `L` in that range.
* For `p != q` at large `L` it remains open whether a `TB` truth can fail
  triple balance. I did not find a counterexample; the statement is unproved,
  not refuted.

Corollary 4.2 is accordingly narrowed to triple-balanced `S` (in particular
`L = 400`, `560 V3max L <= C'`, or `p = q`), and the gap-map sentence and the
note's verdict row and ledger are narrowed the same way. The other
conclusions of the note stand: every two-petal `TB` truth has `min(m,m2) = 1`,
exactly one shared vertex, and `|C|, |Y| >= L` with `(|C|,|Y|) != (L,L)`.

## 3. Exact computations (item 3)

**PASS.**

* Packet verifier: `python3 docs/research/verify_506_x10_o1_petals.py` prints
  `OK: 111 checks passed` (about `92` s here; the note's gap-map paragraph
  says about `55` s -- a load-dependent timing, the machine is shared, and no
  mathematical claim depends on it).
* Independent verifier: `python3 docs/research/verify_506_x10_o1_petals_audit.py`
  prints `OK: 274 checks passed` (about `68` s, `23` MB peak RSS). It
  recomputes, with its own code: the truncated-mask emulation against the old
  searcher's `7 10` output (`382` records, histogram
  `0:1, 1:11, 2:25, 3:53, 4:78, 5:87, 6:72, 7:40, 8:14, 9:1`); the exhaustive
  alphabet-4 boundary universes at `L = 5,6,7`; the short-petal rotation
  collision counts; the three primitive censuses; the `B(2,7)` Python
  enumeration to length 16 (per-length counts, `6` groups, `6` pairs, `0`
  mixed, `0` shared-one); the two-petal necklace/quotient arithmetic with
  bounded fibre witnesses and an explicit necklace construction.
* Independent searcher: `go run verify_506_x10_o1_petals_audit_search.go 7 25`
  gives the same per-length table (to length 25) and the same summary
  (`257` groups, max group `4`, `287` pairs, `0` mixed-length, `0`
  shared-one) as the packet's `7 24` run.
* The note's cap-20 claim about the old searcher: I reran the audited
  searcher at `K = 7, maxlen = 20` and got `133953` records with
  `len 0: 1, len 1: 21`, exactly as the note says, while the exact counts for
  cycle lengths `<= 21` are `101958` records with `len 1: 2`. The `K <= 6`
  results are unaffected because at most `64` vertices exist there.
* I also checked the note's statement that the widened searcher is the
  audited one with only the mask widened: the diff is the mask type, its
  set/clear operations, the popcount and the mask comparison; the arithmetic
  and the enumeration order are unchanged (the wide mask is mutated and
  restored instead of passed by value, which is equivalent).

## 4. Imports (item 4)

**PASS.** Each import is used at its audited, repaired scope:

| Import | Repaired scope | Use in the target |
|---|---|---|
| [x10-o1-rig-506.md](x10-o1-rig-506.md) Theorem 2.1 | R-O1R-1..6; the statement was not repaired | Theorem 3.1 (degree `2`) |
| [x10-o1-l5-506.md](x10-o1-l5-506.md) Theorem 2.1, Lemma 1.1 | R-L5-1..4 (neither statement was narrowed) | Theorem 3.1 context, balance algebra of Theorem 4.1 |
| [x10-o1-share-506.md](x10-o1-share-506.md) Lemma 4.1 | R-S1: shared-vertex hypothesis | Theorem 4.1(1), with a shared vertex |
| [x10-o1-share-506.md](x10-o1-share-506.md) Theorem 4.3 | R-S3: item (2) under triple balance, item (1) via connectivity | Theorem 4.1(2) and (3) |
| [x10-o1-fibre-506.md](x10-o1-fibre-506.md) Theorem 2.1 | R-F1: edge-disjoint petals | Theorem 4.1(2), two-petal form |
| [x7-o1-tb-506.md](x7-o1-tb-506.md) Corollary 4.3 | R-TB1: `r0 <= L`; `r0 in [4,L]` only for triple-balanced truths | the `r0` import row, quoted in the repaired form |
| [x10-o1-pair-506.md](x10-o1-pair-506.md) Corollary 4.2 | R-O1P-1: `r0 <= L`; the `L-1` bound is **OPEN** | the `r0` import row, quoted in the repaired form |
| [x10-o1-rig2-506.md](x10-o1-rig2-506.md) Sec. 2.5 | R-O1R2-1..3: "cycle lengths `<= 38`" | the `B(2,6)` import row, quoted as `<= 38` |
| [x10-o1-tb2-506.md](x10-o1-tb2-506.md) Theorem 3.1, Corollaries 3.2-3.4 | R-O1TB2-1..5 | the centered-weight import row |

No claim removed by an earlier audit is reintroduced. In particular the
`r0 <= L-1` sentence ("at `p = q` the vertex marginal separates, so
`r0 <= L-1`") is *not* the invalid circulation argument of R-O1P-1: at
`p = q` the vertex marginal (degree `L-1`, `A = (0,...,L-2)`) of two simple
cycles is `1/p` on `V(C)` and `1/q` on `V(Y)`, and with exactly one shared
vertex and `p >= L >= 2` the vertex sets differ, so it separates and
`r0 <= L-1`. This is a fresh valid argument in the equal-length case and is
consistent with R-O1P-1 leaving the general bound open. The note's verdict
row keeps `r0 <= L-1` as **OPEN** (R-O1P-1).

## 5. Failed approaches (item 5)

**PASS.** The four recorded failures are (i) the `B(2,7)` run at cycle
lengths `<= 29`, killed by `SIGKILL` (resource; no data from it is used),
(ii) the unchanged audited searcher at `K = 7` (the truncated `uint64` mask;
replaced by the widened copy), (iii) the agreement-profile triple-count bound
(recorded in R-O1R2-2, not retried), and (iv) the general-degree vertex
circulation argument for `r0 <= L-1` (invalid, R-O1P-1, not used). I checked
that none of them is used as a proof step or as data: no `SIGKILL` run
numbers appear, the `K = 7` old-searcher output is only cited as the bug
exhibit, and the `r0 <= L-1` sentence is the separate equal-length argument
above.

## 6. Scope (item 6)

**PASS.** The note keeps O1 **OPEN** on `Res400`, upgrades no leaf (E10 stays
`LABEL: OPEN`), does not claim milestone 2, works at exactly
`epsilon = 1/20` symmetric substitution only, and adds no Lean, axiom,
`sorry` or `admit` (it is a research note; the only "admitted" strings are
prose about the truncated searcher admitting repeated vertices).

## 7. The verifier (item 7)

**PASS with repairs R-O1PE-3, R-O1PE-4, R-O1PE-5.**

* Counts pinned: `PINNED_TOTAL = 111` is asserted at the end. **Yes.**
* Every block failure fatal: `check` asserts and the blocks run sequentially
  in `main`. **Yes.**
* Exact parsing, not substring: the verifier parses nothing; every
  comparison is exact equality of integers, tuples or dicts. **Yes.**
* Non-vacuous: mostly yes, with these observations. In block `[A]` the first
  five checks are shift identities (`(1 << (L-1)) == 2**(L-1)` for `L = 5..9`,
  `1 << 6 == 64`, `1 << 7 == 128`); they verify no graph's vertex count (the
  mask checks after them are meaningful). `CAP24 == dict(...)` is a
  self-comparison that pins a literal; the non-vacuous cap-24 checks are
  `sum(LEN_K7[1:]) == CAP24["cycles"]` and `mixed == 0 and shared == 0`.
  `comb(m+1, m) // (m+1) == 1` is the identity `binom(m+1,m) = m+1` (it is
  still the statement `Q = 1` at `m2 = 1`). All other checks test real data.
* Two descriptions of what the verifier checks are wrong, and are repaired:
  * **R-O1PE-3 (2026-12-22).** The `[C]` bullet says "all primitive binary
    words of length `p <= L-1`, two words sharing a window of length `L-1`
    are rotations". Without the equal-length restriction this is false: at
    `L = 6` the primitive words `0011` and `001101` share the windows `00110`
    and `10011` and are not rotations (my verifier checks the exact
    collision counts among all primitive words: `25` at `L = 5`, `85` at
    `L = 6`, every one a rotation pair, all at equal length). The verifier
    itself skips unequal lengths, so the code is right and the description is
    narrowed.
  * **R-O1PE-4 (2026-12-22).** The `[F]` bullet says "`B(2,5)`" but the block
    uses `db_cycles(4, ...)`, i.e. `B(2,4)` at `L = 5`, and it claims the
    fibre is checked `>= 2`, which the packet verifier does not compute. The
    description is corrected, and my audit verifier supplies the fibre
    evidence (explicit bounded witnesses `F >= 2`, the exact `L = 2`
    bouquet `F(1,1) = 1`, `F(2,2) = 2`, and the necklace construction at
    `(m,m2) = (2,2)`).
* **R-O1PE-5 (2026-12-22).** The note's Sec. 4.1 says the searcher "hashes
  the exact normalized degree-`2,3` marginals". For cycles of length
  `n <= K` the code loops `t <= K && t < n` and omits the offsets `t >= n`,
  so for those short cycles the hash is a projection of the exact signature
  (still no false negatives; a hash collision can only create a false
  positive). The independent searcher, which takes every offset modulo `n`,
  reproduces the cap-25 summary exactly, so no reported number changes.
* Further mutations (the packet's 6 are in `[G]`): I tried 16 more, all
  rejected by the assertion that accepts the true datum (12 data-level, 4
  statement-level): boundary maxgroup/pairs/shared at `L = 5,6,7`; census
  groups/shared1/words at `(8,14)`, `(8,16)`, `(9,14)`; per-length totals at
  lengths 16 and 25; the cap-24 pair pin and the cap-24 mixed-length
  conclusion; the wide-mask popcount and the truncated mask words; and the
  statement-level variants "a `k >= 2` equal pair exists, so `k = 1` carries
  Theorem 3.2", "Theorem 3.1 extended to `min = L`" (fails: the `B(2,4)` pair
  has min length `15 >= L`), "a shared `(L-1)`-window forces equal length"
  (fails without primitivity of both), and "length rigidity at `L = 5`"
  (fails: all equal groups there are equal-length). The durable script is
  [verify_506_x10_o1_petals_audit_mutations.py](verify_506_x10_o1_petals_audit_mutations.py)
  (about `39` s) and it ends with `total 16 caught 16`.

## 8. The gap-map update (item 8)

**PASS with repair R-O1PE-1.** The O1 progress paragraph is accurate about
the note's status (`not independently audited`), the check count (`111`
pinned), the searcher bug, and the cap-25 numbers (all reproduced). Its
conditional sentence "conditionally on the shared-one exclusion there is no
two-petal `TB` truth (Corollary 4.2)" repeated the unproved item (3) and is
narrowed to "conditionally on the shared-one exclusion and triple balance --
in particular at `L = 400`, where `TB` is exactly the triple-balanced case,
or with equal petal lengths" (R-O1PE-1). No label is upgraded: ENTRY E10
stays `LABEL: OPEN` with `STATUS: <<general H_7 is OPEN>>`, and the O1 leaf
stays **OPEN** on `Res400`. The `AUDIT-STATUS` paragraph below the progress
paragraph records this audit.

## Repairs

* **R-O1PE-1 (Theorem 4.1(3), Corollary 4.2, verdict row 3, front paragraph,
  ledger, gap-map paragraph).** Triple balance is not automatic for `TB`
  truths at large `L` (`TB` is exactly triple-balanced only at `L = 400`;
  R-TB1). Item (3) and Corollary 4.2 are narrowed to triple-balanced `S`
  (automatic at `L = 400`, for `560 V3max L <= C'` i.e. `L <= 178114`, and
  for `p = q` at every `L >= 400`).
* **R-O1PE-2 (Theorems 3.1, 3.2).** Both proofs use only equal normalized
  degree-`2` marginals and simplicity; recorded, so Theorem 4.1(4)-(5) stay
  valid under R-O1PE-1.
* **R-O1PE-3 (Sec. 5, `[C]` bullet).** The rotation statement needs equal
  lengths; the unrestricted form is false (`0011` vs `001101` at `L = 6`).
* **R-O1PE-4 (Sec. 5, `[F]` bullet).** `B(2,4)` at `L = 5`, not `B(2,5)`;
  the packet verifier does not check the fibre, the audit verifier does
  (bounded witnesses).
* **R-O1PE-5 (Sec. 4.1).** For `n <= K` the searcher hash omits the offsets
  `t >= n`; the cap-25 summary is nevertheless reproduced by a full-offset
  searcher.

No repair changes a branch, selector or constant, upgrades a label, or
completes a milestone.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1PE-1-R-O1PE-5 (applied on this audit branch to [x10-o1-petals-506.md](x10-o1-petals-506.md) and the O1 gap-map entry; every packet item passes after the repairs, the independent verifier [verify_506_x10_o1_petals_audit.py](verify_506_x10_o1_petals_audit.py) runs `274` exact checks with a pinned total in about `68` s and `23` MB peak RSS, and O1 stays **OPEN**).
