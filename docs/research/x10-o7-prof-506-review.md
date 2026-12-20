# Independent audit of `x10-o7-prof-506.md` (#506, milestone 2, leaf O7, E27): PASS with repairs R-O7PR-1--R-O7PR-10

Status: **independent audit review; PASS with repairs; O7 stays OPEN and E27
keeps its label; no milestone completion.** Session 50, 2026-12-20, branch
`research/506-s50-o7profaudit-20261220`, based on
`origin/research/506-s50-o7prof-20261220` at `bcdb2618` (signed commits
`807fd22b` and `bcdb2618`) with `origin/optimal-noisy` merged in (already
contained at that tip, `bd9af177`). I wrote none of the audited material and
reused none of its code: my independent exact verifier is
[verify_506_x10_o7_prof_audit.py](verify_506_x10_o7_prof_audit.py)
(standard library and `fractions.Fraction` only, no randomness, no floating
point in any decision).

Scope lock and benchmark:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and issue
#506, milestone 2 - exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`, branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rate is considered.
This audit proves no general lower bound, closes no leaf and does not claim
milestone 2.

Labels: **PASS**, **PASS with repair**, **FAIL**; the repairs are
R-O7PR-1--R-O7PR-10, applied inline to the audited note with dated markers.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Every claim of the Result and every row of the ledger | **PASS with repairs** R-O7PR-1, 2, 3, 4, 5, 6, 8, 9, 10 |
| 2 | The FO-R aggregate results (§2-§4), proof line by line, and the decided `R < r < L` regimes | **PASS with repairs** R-O7PR-1, 2, 3 |
| 3 | The failed approach `k(r-1)+1 <= R` | **PASS** |
| 4 | The full order-4 pair from a 4-mer multiset is span-limited | **PASS with repairs** R-O7PR-3 |
| 5 | The A-boundary block twins | **PASS with repairs** R-O7PR-7, 8 |
| 6 | The binary/DNA searches and their honest bound | **PASS** |
| 7 | The exact computations of §5, the verifier, parsing, non-vacuity | **PASS with repairs** R-O7PR-4, 7 |
| 8 | Scope | **PASS** |
| 9 | The gap-map update | **PASS with repairs** R-O7PR-1, 2, 4 |

AUDIT-STATUS: <<Independent audit `o7profaudit-20261220` (2026-12-20), [x10-o7-prof-506-review.md](x10-o7-prof-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_prof_audit.py](verify_506_x10_o7_prof_audit.py), `OK (9092 exact checks)` by default and `OK (9096 exact checks)` with `--long`, no shared code): overall **PASS with repairs** (R-O7PR-1--R-O7PR-10; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed complete, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **PASS with repairs** (every Result and ledger claim checked; R-O7PR-1: Prof-1(iii) lacked `D(S) != D(g)`; R-O7PR-2: Prof-2(d)'s "only aggregate determined by a single profile"; R-O7PR-3: "size `R`" and the §4.1 multiset wording; R-O7PR-4: the census range; R-O7PR-5: the lemmaw4 comparison; R-O7PR-6: "4-decks"; R-O7PR-8: the family extent; R-O7PR-9: the `(1/2)/b_5` attribution; R-O7PR-10: the epistemic class of Prof-2(c)); item 2 **PASS with repairs** (Prof-1(i),(ii),(iv) and the Hellinger chain proved under R-O7PR-1; only `r = L` is decided at the FO-R pair; `1 <= r <= L-1` stays OPEN; Prof-2(a),(b),(c) correct; Prof-3(a),(b),(c) correct); item 3 **PASS** (the disjoint-window objection is accurate and the approach is not used); item 4 **PASS with repairs** (span `R-1` is exact: equal `D_4` but `P^{0,4}` differs at `h = 10`); item 5 **PASS with repairs** (the family is twin at every size-`<=2` shape, primitive and `h`-spectrum-distinct for `6 <= h <= 200`; the shipped verifier omits the size-1 shape, R-O7PR-7); item 6 **PASS** (the census is binary and finite, labelled evidence only, and is not used as a negative proof; the `h <= 22` range is independently confirmed by the audit); item 7 **PASS with repairs** (target verifier reruns `OK (8804 exact checks)` in 48 s at 34 MB and `OK (8806 exact checks)` with `--long` in 237 s at 87 MB; counts asserted, every block failure fatal; R-O7PR-7: `[F]` covers a subset of lengths over Lyndon roots, `[E]` omits the size-1 shape, `[G]` is regex-based with one tautological check and no integer pin, `[H]` does not mutate `[C]`/`[G]`); item 8 **PASS** (O7 OPEN, E27 label kept, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no axiom/sorry/admit, no removed claim reintroduced); item 9 **PASS with repairs** (the O7 paragraph is accurate after R-O7PR-1--R-O7PR-9, labelled unaudited, and upgrades no label; this AUDIT-STATUS is added).>>

## 1. What was audited, and how

The target is [x10-o7-prof-506.md](x10-o7-prof-506.md), its verifier
[verify_506_x10_o7_prof.py](verify_506_x10_o7_prof.py) and the O7 paragraph
of [m2-gap-map-506.md](m2-gap-map-506.md). The signed commits are
`807fd22b` (packet) and `bcdb2618` (span witness and verifier pins).

Read first on `origin/optimal-noisy`, at their stated scopes: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O7
and E27 entries of [m2-gap-map-506.md](m2-gap-map-506.md); rank 1 of
[m2-route-review2-506.md](m2-route-review2-506.md) §3.2 with
[m2-route-review2-506-audit.md](m2-route-review2-506-audit.md)
(R-M2R2-1--R-M2R2-5); [x10-o7-spec-506.md](x10-o7-spec-506.md) with
[x10-o7-spec-506-review.md](x10-o7-spec-506-review.md)
(R-O7SA-1--R-O7SA-4); [x10-o7-blind-506.md](x10-o7-blind-506.md) with
[x10-o7-blind-506-review.md](x10-o7-blind-506-review.md)
(R-O7BL-1--R-O7BL-3); [x10-o7-w-506.md](x10-o7-w-506.md),
[x10-o7-quant-506.md](x10-o7-quant-506.md), [x10-o7-mw-506.md](x10-o7-mw-506.md),
[x10-o7-qpair-506.md](x10-o7-qpair-506.md), [x10-o7-tq-506.md](x10-o7-tq-506.md),
[x10-o7-m0-506.md](x10-o7-m0-506.md), [x10-o7-be-506.md](x10-o7-be-506.md),
[x10-o7-sep-506.md](x10-o7-sep-506.md), [x10-o7-sparse-506.md](x10-o7-sparse-506.md)
with their reviews (R-O7W-1--7, R-O7WF-1--3, R-O7Q-1--7, R-O7MW-1--6,
R-O7PQ-1--5, R-O7TQ-4--8, R-O7M0-1--8, R-O7BE-1--4, R-O7SEP-1--3,
R-O7SP-1--10); [lemmaw-llt-506.md](lemmaw-llt-506.md),
[lemmaw-saddle-506.md](lemmaw-saddle-506.md), [lemmaw-multi-506.md](lemmaw-multi-506.md)
and [lemmaw-near-506.md](lemmaw-near-506.md) with their reviews; and the
`anti`--`anti7` notes with their reviews (R-O7A7-1--14 in force). Only
repaired forms are used below. The two-run pair chain
(`x10-o7-w`/`quant`/`mw`/`qpair`/`tq`/`m0`/`be`/`sep`/`sparse`/`anti*`) is
cited by the target as context only; none of its theorems is used in the
target's proofs, so the audit checks that no merged statement of that chain
is contradicted (item 8) rather than re-auditing it.

My verifier recomputes every finite claim from the note independently:
the channel and read law, the clean/noisy total variations and the
`1/(h b_L)`, `1/(lcm b_L)` bounds, the Hellinger bracket and the `L = 32`
certificate, the `h = 10` and `h = 16` span witnesses, the `M_2` law at
`L = 4`, the order-2 family, and a full order-4 census over binary
necklaces for every `h <= 22` (Duval roots repeated to length `h`, an
order-3 bit-parallel fingerprint as a filter, exact profiles afterwards, so
cross-period pairs are covered). It also parses the note's pins exactly and
runs statement-level mutations.

Runtimes (`billy-dev`, one process at a time): target verifier
`OK (8804 exact checks)` in 48.2 s at 33.8 MB, `--long`
`OK (8806 exact checks)` in 237.1 s at 86.9 MB; audit verifier
`OK (9092 exact checks)` in 32.4 s at 122.2 MB, `--long`
`OK (9096 exact checks)` in 118.0 s at 432.9 MB. Every process stayed well
under 1.5 GB.

## 2. Item 1 - the Result and the ledger, claim by claim

| Claim | Verdict | Evidence |
|---|---|---|
| Prof-1(i) clean and noisy `1/h` bound | correct | `D(S)-D(g)` is a nonzero integer vector with zero sum, so `l1 >= 2`; `p = M^L q` and `|M|_{1->1} = 31/28` |
| Prof-1(ii) cross-length `1/lcm` bound | correct | each coordinate is an integer multiple of `1/lcm(h,m)` (the numerators are multiples of `gcd(h,m)`) and the vector has zero sum; injectivity of `K^{tensor L}` gives `p_S != p_g` from `q_S != q_g` |
| Prof-1(iii) Hellinger chain | **false as stated, repaired R-O7PR-1** | the hypothesis `D(S) != D(g)` is missing; at `S = g` the bound reads `0 >= 1/(h b_L)^2 > 0` |
| Prof-1(iv) `TV_n >= 1 - 10^{-9}` at `C N*` | correct given (iii) | `h > 2^{L-2}`, `B >= h`, (I1) `N* >= c_B B^4 t/L`, `t >= 3`, the exact `L = 32` certificate `>= 10^9` and its increasing ratio |
| Prof-2(a) profile-determined aggregates are blind | correct | FO-R profile equality inserted in the definition |
| Prof-2(b) single shape / `q` shapes | correct | Lemma Joint and `|U(X)| <= 1 + q(r-1)` |
| Prof-2(c) `M_2` is not `2`-determined | correct | the `L = 4` pair has equal order-2 profiles and `M_2` TV `43904/151875` (recomputed) |
| Prof-2(d) full profile determines `M_r` | first half correct, **second half repaired R-O7PR-2** | every `M_r` is determined by the full profile, not only `M_L` |
| Prof-3(a) `D_R` equality gives span `<= R-1` | correct | each `R`-window occurrence maps to a `J`-pattern; the multiset sum is invariant |
| Prof-3(b) the bound is exact at `h = 10` | correct | `D_4` equal, `P^{0,4}` differs (recomputed) |
| Prof-3(c) in-class de Bruijn instance | correct | `D_4` equal, 16 distinct 4-windows, `P^{0,5}` differs, clean TV `1/2`, noisy TV `20923/50625` (all recomputed) |
| Prof-3(d) read-length consequence | **wording repaired R-O7PR-3** | the witness shape has size 2, not `R` |
| Census `h <= 22`, no full order-4 collision | true, **description repaired R-O7PR-4** | the shipped verifier checks a subset of lengths over Lyndon roots; the audit checks every `h <= 22` and finds none |
| Order-2 family `6 <= h <= 200` | true, **extent repaired R-O7PR-8** | all size-`<=2` shapes agree, both words primitive, `h`-spectra differ; `h = 5` is a rotation pair |
| Ledger Result/Epistemic class | **repaired R-O7PR-1, 2, 10** | (iii)'s hypothesis; `M_r`; Prof-2(c) is imported |

No row of the ledger changes the goal, the noise rate or a label.

## 3. Item 2 - the FO-R aggregate results (§2-§4)

### 3.1 Theorem Prof-1

§2.1: the clean TV formula is the definition of `TV(p_S,p_g)`; the
`l1 >= 2` argument for same length and the `1/lcm` argument for different
lengths are correct (the difference vector has zero coordinate sum, and its
coordinates are multiples of `1/lcm`). §2.1's inverse-kernel transfer is
correct: `K = (14/15) I + (1/60) J`, `M = (15/14) I - (1/56) J`, diagonal
`59/56`, off-diagonal `-1/56`, column `l1` norm `62/56 = 31/28`, and the
`l1 -> l1` norm is multiplicative under tensor products (the column sums of
`A tensor B` are products).

§2.2: `H^2 = 2(1-BC)` and `TV <= H sqrt(1-H^2/4) <= H` are standard, and
`TV >= H^2/2` follows by squaring. `BC_n = BC^n` for product laws. The one
defect is the missing hypothesis in (iii): `D(S) != D(g)` must be assumed
(R-O7PR-1), since otherwise the first inequality is `0 >= 1/(h^2 b_L^2)`.
With it, the chain is correct.

§2.3: `n/(2h^2b_L^2) >= C c_B t h^2/(2Lb_L^2) >= C c_B t 2^{2L-4}/(2Lb_L^2)`;
`h > 2^{L-2}` and `B >= h` are exactly what is used. The `L = 32` value is
`233659688528290046343094533148332579121127440230702567652520859497922797642264039101310439528599915249795072/174996121243911397344042968724562633134186901622713197852065939529844741557981253010315959315200625
> 10^9`, and `3136 L/(961(L+1)) > 1` for every `L >= 32`. §2.4 correctly
refuses to read a `(P-sound)` certificate out of a two-law statement.

Which regimes are decided at the FO-R pair: only `r = L`, quantitatively
(Prof-1). `r = 1` is open after R-O7SA-1, and `2 <= r <= L-1` is open
(neither blindness nor separation). The profile-determined subfamily is
blind (Prof-2(a)), and `M_2` is already outside it (Prof-2(c)). No
`R < r < L` regime is decided.

### 3.2 Theorem Prof-2

(a) and (b) are correct and are exactly the repaired Span-R class. (c) is
the audited Proposition Spec-4 instance: at `L = 4` the pair
`AACACC`/`AACCAC` has equal order-2 profiles at every shape in `[0,3]`,
both words are in `C_506(4)` (6 distinct 3-windows each), and the `M_2`
laws have TV `43904/151875` while the full read laws have TV
`85064/151875` (recomputed exactly); the `M_2` mean vector agrees, as the
`k r = 2 <= R` moment statement requires. (d)'s first sentence is correct;
its second sentence was wrong and is repaired (R-O7PR-2).

### 3.3 Theorem Prof-3

(a) is correct for every shape of span `<= R-1` (translate the shape into
`[0,R-1]`). (b) is verified: `AAAAACAAAC` and `AAAACAAAAC` have equal
`D_4`, and `P^{0,4}` is `{AA:7, AC:1, CA:1, CC:1}` versus
`{AA:6, AC:2, CA:2}`. (c) is verified: `AAACACAACCCCACCA` and
`AAAACAACCACACCCC` are order-4 de Bruijn cycles, have equal `D_4`,
16 distinct 4-windows each, 5-window supports of size 16 meeting in 8,
`P^{0,5}` equal to `{AA:5, AC:3, CA:3, CC:5}` versus
`{AA:4, AC:4, CA:4, CC:4}`, clean TV `1/2` and noisy TV `20923/50625`.

## 4. Item 3 - the failed approach

The record is accurate. Theorem Spec-3 gives moment agreement only for
`k r <= R` because Lemma Joint sees the union of `k` queried `r`-shapes;
`k` windows can be pairwise disjoint, so the union can be `k r`, and
`k(r-1)+1 <= R` does not bound it. The record says "invalid in general" (a
failed inference, not a claimed counterexample to moment agreement), and the
approach is not used in any proof. The `R < r < L` aggregate stays open
accordingly.

## 5. Item 4 - the full order-4 pair from a 4-mer multiset

Span-limited, and exactly so. Equal `D_R` gives equality at every shape
contained in `R` consecutive offsets (Prof-3(a)); the `h = 10` pair shows a
span-`R` shape (`{0,4}`) is not controlled (Prof-3(b)); the in-class
`h = 16` de Bruijn pair shows the same at read length `L = 5` for the
word-level profile `{0,5}` while being a legitimate `C_506(5)` pair with
distinct noisy laws (Prof-3(c)). Hence an Eulerian `D_R` match cannot by
itself produce full order-`R` profile equality at `L > R`. This is a
delimitation of one construction, not an impossibility proof for other
constructions, and the note says so. The only defect is the "size `R`"
wording (R-O7PR-3) and the `(1/2)/b_5` attribution (R-O7PR-9).

## 6. Item 5 - the A-boundary block twins

The construction is `A^{h-4}CACC` versus `A^{h-4}CCAC`. For every
`6 <= h <= 200` (I also checked `h <= 500`) the two words have equal pattern
multisets at the unigram shape and at every `{0,d}` shape, `d = 1..h-1`
(hence at every size-2 shape by translation), are primitive at `L = h`, and
have different `h`-spectra, so both lie in `C_506(h)` and their read laws
differ. At `h = 5` they are rotations, and at `h = 2,3` they are not
primitive, so the `h >= 6` start is sharp for this family. The claim is
finite only: no proof for all `h` is given, and the note says so. Defects:
the shipped `[E]` checks only size-2 shapes (the size-1 shape agrees, but is
not checked; R-O7PR-7), and "extends the audited `L = 4,5` instances" mixes
read lengths with word lengths (R-O7PR-8).

## 7. Item 6 - the searches and their honest bound

The note performs no search past `h = 22` and no DNA search: the census is
binary necklaces, `h <= 22`. It is labelled finite evidence only, the
`5 <= L <= 31` injectivity range stays explicitly **open**, and it is not
used as a negative proof anywhere (the only uses are the statement "no full
order-4 explicit pair is exhibited" and the delimitation of the Eulerian
construction). The `h <= 22` range itself is confirmed independently: my
census over length-`h` necklaces finds no order-4 twin at any `h <= 22`
(order-3 pair counts `1, 1, 4, 7, 18, 31` at `h = 12, 14, 16, 18, 20, 22`).
An earlier long `h = 22` run of mine was killed from outside twice; the
final order-3-refinement run completed in 61 s, and the shipped `--long`
verifier also completes. Memory and time are not hidden: the target's
`--long` costs 237 s at 87 MB.

## 8. Item 7 - the exact computations of §5 and the verifier

Rerun: `OK (8804 exact checks)` default (48.2 s, 33.8 MB) and
`OK (8806 exact checks)` with `--long` (237.1 s, 86.9 MB); the count
difference is exactly the two `n4 == 0` checks added for `h = 21, 22`.
Every `check` appends to one failure list and `main` returns 1 if it is
nonempty, so every block failure is fatal.

Counts pinned and asserted: yes for `n4 == 0` at each checked length,
`n3 == 7` at `h = 18`, `n3 >= 1` at `h = 12`, and the `L = 32` certificate
`>= 10^9`. Not pinned: the census is limited to
`{6,10,12,14,16,18,20}` (plus `21,22`), the `[E]` family omits the size-1
shape, and `[G]` parses no integer pin at all.

Exact parsing rather than substring: no. `[G]` uses unanchored `re.search`
and `re.findall`; the check
`all(Fraction(20923,50625) == Fraction(20923,50625) for _ in allt)` is
tautological; several pins stated in the note (`8605184/28629151`, the §0
display, the family words, the census lengths) are not parsed. My audit
parser adds whole-token checks for `10^{-k}` tokens (a `210^{-9}` trap is
rejected), all `c_B`, `b_L`, `TV(q_S,q_g)` matches, both de Bruijn displays,
the range phrases and every `epsilon = ...`.

Non-vacuity: the verifier is not vacuous overall (the de Bruijn pair, the
family and the census are real computations with real failures available),
but several checks are weak: `[B]`'s "clean formula against a direct
computation" compares two implementations of the same definition;
`[C]`'s `2175L > 961` is a free-standing arithmetic fact; `[G]`'s
`20923/50625` check is tautological; `[H]`'s `bc^n != bc^{n+1}` mutation is
trivial and `[C]`, `[G]` are never mutated. Further mutations I tried
(statement-level: a wrong TV pin, a wrong `b_L`, a wrong `c_B`, `h <= 23`,
`10^{-8}`, a corrupted de Bruijn display, `epsilon = 1/10`, `h <= 201`; and
computational: a corrupted de Bruijn word, a corrupted family word, the
`(28/31)^5` replacement, the `L = 31` certificate) are all killed by my
audit verifier; the corresponding target checks that survive are the ones
listed above.

## 9. Item 8 - scope

- O7 stays **OPEN** and E27 keeps its label; no leaf or tree label is
  upgraded, and the O7 paragraph contains no `CLOSED`/`PROVED-AUDITED`.
- Milestone 2 is not claimed complete; the note and the ledger say so.
- Exactly `epsilon = 1/20`: every `epsilon = ...` occurrence is `1/20`; no
  other noise rate is considered.
- No new axiom, `sorry` or `admit`: the note contains no such token (it is
  not Lean).
- No claim removed by an earlier audit is reintroduced: Theorem Spec-1 is
  cited only "as repaired", the `r = 1` case is stated OPEN (R-O7SA-2), the
  span statement is the R-O7SA-4 form (shapes inside `R` consecutive
  offsets), the `5 <= L <= 31` range stays separate, and no Lemma W,
  `(6.1)`, Theorem Q or Lemma SEP claim is made. The two-run chain is cited
  as context only.
- No general word-RAM lower bound and no `O(nL)` algorithm are claimed.

## 10. Item 9 - the gap-map update

The added O7 paragraph is labelled "unaudited" and upgrades no label. Its
statements are accurate after the repairs above, with one exception that is
corrected here: the Hellinger chain needs `D(S) != D(g)` (R-O7PR-1), and
"only the full profile determines `M_r`" is narrowed to "the full profile
determines `M_r` (`M_2` is already not `2`-determined)" (R-O7PR-2). The
census range sentence is attributed to the verifier although the shipped
verifier covers a subset (R-O7PR-4); the audit checks every `h <= 22`. The
`AUDIT-STATUS` quote above is added to the entry.

## 11. Repairs

| Repair | Location | Content |
|---|---|---|
| R-O7PR-1 | note §0 Prof-1(iii), §2.2 | Add `D(S) != D(g)` (equivalently `q_S != q_g`); without it `S = g` refutes the display. |
| R-O7PR-2 | note §0 Prof-2(d), §3(d), ledger class | Every `M_r` is determined by the full profile; `r = L` is only the case where separation at the FO-R pair is known. |
| R-O7PR-3 | note §0 Prof-3(d), §4.1, failed approaches | "size `R`" -> "size at most `R`"; "as a multiset" -> "as a word"; "beyond span 4" -> "span `>= R`". |
| R-O7PR-4 | note §0 census, §5.1, §5.3 | The shipped verifier checks `{6,10,12,14,16,18,20}` (`{21,22}` long) over Lyndon roots; the audit checks every `h <= 22` with length-`h` necklaces. |
| R-O7PR-5 | note §5.1 | The census is a different object from lemmaw4's moment-vector census; it complements rather than extends it. |
| R-O7PR-6 | note §5.3 | "equal 4-decks" -> "equal full order-4 profiles (every shape of size `<= 4`)". |
| R-O7PR-7 | note §7 `[E]`, `[F]`, `[G]`, `[H]` | Narrow to the shipped checks: no size-1 shape, subset of lengths, no printing, regex parsing with a tautological check and no integer pin, mutations not covering `[C]`/`[G]`. |
| R-O7PR-8 | note §0 family | "extends the audited `L = 4,5` instances" -> "contains the `h = 6` pair and extends the verified range of `h`". |
| R-O7PR-9 | note §4.3 | The `(1/2)/b_5` bound is `TV(q) >= TV(p)/b_L`, not Theorem Prof-1(i) (`1/(h b_L)`). |
| R-O7PR-10 | note ledger Epistemic class | Split Prof-2: (a),(b),(d) proved here, (c) imported audited. |

## 12. Reproducibility

`python3 docs/research/verify_506_x10_o7_prof_audit.py` runs in 32.4 s at
122.2 MB (`--long`: 118.0 s at 432.9 MB), and the target verifier in 48.2 s
at 33.8 MB (`--long`: 237.1 s at 86.9 MB). All runs were foreground, one
process at a time, on `billy-dev`.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-O7PR-1--R-O7PR-10)**
