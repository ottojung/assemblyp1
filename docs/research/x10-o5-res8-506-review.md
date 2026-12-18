# Independent audit of the O5 res8 packet: the exact `RES'''` characterisation, the far-singleton reduction, the `S1` refutation, and the fourteen-word search family (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **independent audit note; the audited packet is
[x10-o5-res8-506.md](x10-o5-res8-506.md) at `aeca1412` on
`origin/research/506-s50-o5res8-20261218`. Verdicts are per item below; seven
repairs are applied on this audit branch (R-O5R8-1--R-O5R8-7), two of them to
merged notes. The universal O5 statement stays OPEN; O5 stays OPEN; no
milestone is completed.**

Session 50, 2026-12-18, branch `research/506-s50-o5res8audit-20261218`, based
on `origin/research/506-s50-o5res8-20261218` with `origin/optimal-noisy`
merged first. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2). Exactly `eps = 1/20`; no other noise rate is considered.

My verifier is
[verify_506_x10_o5_res8_audit.py](verify_506_x10_o5_res8_audit.py): my own
Aho-Corasick construction, my own dense step matrices and exact integer toy
traces, my own shifted-window run DP for `f(sigma)` and `J(0,sigma)`, my own
int64 modular prefix/suffix trace (validated against a direct dense trace at
`L = 40, 41`), my own CRT and my own prime set (105 primes in
`[6298421, 6299987]`, disjoint from the packet's `[6698383, 6699977]`, the
res7 set `[6798413, 6799999]`, the res7 audit set `[7098293, 7099991]`, the
res6 set `[6498343, 6499991]`, the res6 audit set `[6548299, 6549979]`, the
res4 set `[6998357, 6999997]`, the res5 set `[7298209, 7299961]`, the res4
audit set near `7.6 x 10^6` and the wit set near `6 x 10^6`). Delivered runs:
`3801 checks, 0 failed, OK` (default: `ACA_b60`, `X6080`, `F_02_151`), and
`239 checks, 0 failed, OK` (`--full --skip-crt`, all fourteen family words for
the structural facts). `--full` with the CRT is supported; the exact masses of
the other eleven words were not delivered (see item 4). Peak memory about
135 MB per process; the default run is 2-4 minutes with a warm development
cache (`O5A_CACHE`; the cold residue pass is about 15 minutes at 1-2 s per
prime per word) and `O5A_CHUNK=<k>` stops the residue pass after `k` new
primes per word so an interrupted run resumes from the cache.

The packet verifier was also rerun (item 6): `4077 checks, 0 failed, OK`,
the delivered count.

## 1. Item verdicts

### Item 1 - the refutation of `S1 <= 1 - p_loc`: PASS with repair R-O5R8-2

**My own exact recomputation** (block `[S]`, my own run DP: no Aho-Corasick, no
shared code; `f(sigma)` over the `31`-window integer DP and `J(0,sigma)` over
the two-window DP of span `31 + |sigma|`, `Sigma0 = J_near + p_loc S_far` from
independence at `|sigma| >= 31`):

| word | `S1` (mine) | `Sigma0` (mine) | note's value | `S1 > 1 - p_loc` |
|---|---|---|---|---|
| `X6080` | 0.236488421773056 | 0.614381772331950 | same | yes |
| `XGEN` | 0.272004866297544 | 0.733433622155404 | same | yes |
| `V_02_151` | 0.262349847771287 | 0.789830122452951 | same | yes |
| `X8050` (control) | 0.218730199510812 | 0.554855847420224 | same | no |

`1 - p_loc = 0.229778329859...` and `p_loc` is recomputed two ways
(`16 q^16 - 15 q^17` by my own inclusion-exclusion and `(19/20)^16 (7/4)`).
The note's Section 4 table reproduces to every digit, and the four
inequalities hold exactly. The identity
`S1 = (S_near - J_near) + (1 - p_loc) S_far` and `J(0,31) = p_loc f(31)` are
checked exactly.

**Every place in the merged record where `S1 <= 1 - p_loc` is stated or used.**

1. [x10-o5-res6-506.md](x10-o5-res6-506.md), Corollary 2.2(a) proof. Stated as
   proved (`S1 = sum P[hit at sigma, no hit at 0] <= P[no hit at 0]`). A
   merged conclusion, `{P > c} subseteq RED_pos`, depended on it. It was
   repaired by R-O5R7-2 to `Q = P - P_0 <= 1 - p_loc`; **the conclusion still
   holds via `Q`**, since `P_0 >= P - Q >= P - (1 - p_loc)` gives the same
   `Psi_0 >= P - c`.
2. [x10-o5-res6-506-review.md](x10-o5-res6-506-review.md), item 2. Stated as a
   re-derivation of the same conclusion (not as a new theorem). The
   conclusion holds via `Q`. It was left unedited by the res7 audit; **it is
   narrowed now by R-O5R8-2** (a dated repair note in place).
3. [x10-o5-res7-506.md](x10-o5-res7-506.md), Section 0(a) branch (a),
   Theorem 2.1 (the display), and the Ledger. Stated as an inequality
   *satisfied by the ceiling tuple* `(2/5, 1/4, 7/10, 11/20)`, which is true
   (`3/20 <= 1 - p_loc`) and is all the ceiling argument needs. No merged
   conclusion depends on it as a universal bound; the tuple also satisfies
   `Q <= 1 - p_loc`, so the ceiling conclusion is unchanged. The res7
   recommendation "(ii) a proof of `S1 <= 1 - p_loc`" is closed negatively; a
   dated repair note is added to Remark 2.2a.
4. [x10-o5-res7-506-review.md](x10-o5-res7-506-review.md), item 1 (the tuple
   check `3/20 = 0.15 <= 0.22977...`), item 2 (the enumeration),
   Section 3 ("`S1 <= 1 - p_loc` is neither proved nor refuted here") and
   the recommended next packet. These are tuple facts or statements about the
   state of knowledge at res7; the res7 review itself already records that the
   merged res6 review repeats the step and that its conclusion holds via `Q`.
   They are superseded by the refutation, not wrong when written.
5. The O5 gap-map entry: the res7 paragraph lists `S1 <= 1 - p_loc` for the
   tuple, and the res8 paragraph records the refutation. The tuple statement
   is true.
6. [verify_506_x10_o5_res7.py](verify_506_x10_o5_res7.py) and
   [verify_506_x10_o5_res6.py](verify_506_x10_o5_res6.py), block `[0]`,
   check the ceiling tuple's `S1 <= 1 - p_loc`; tuple checks, not claims. The
   other O5 verifiers use `S1` only through the proved `P_0 >= P - S1` and
   `P <= p_loc + S1`.
7. Elsewhere `S1` appears only through the audited identity
   `S1 = S_sum - Sigma0` ([x10-o5-res-506.md](x10-o5-res-506.md) Section 3;
   [review](x10-o5-res-review-506.md)) and the proved bound
   `P <= p_loc + S1` ([x10-o5-res2-506.md](x10-o5-res2-506.md) (I-P0B)), which
   are different statements.

**Which merged claims were wrong.** Two, and both as *steps*, not conclusions:
the res6 Corollary 2.2(a) proof step (already repaired by R-O5R7-2) and its
repetition in the res6 review (repaired now by R-O5R8-2). The universal
inequality is false on the scope; the tuple statements are true but are not
universal bounds, and the res7 remark "not proved false" is now superseded.

### Item 2 - the exact case split `RES''' = {P > 1/3, Psi <= s}`: PASS

**Theorem 2.1** (`RED_exact <=> Psi > 0 and 2L Psi^2 > ln 2`), line by line:
`RED_exact` is `Psi > 0` plus the union condition at an explicit `u >= 3`,
`2L(u+2)Psi^2 >= ln L + (u+3) ln 2`, i.e. `u (A - ln 2) >= ln L + 3 ln 2 - 2A`
with `A = 2L Psi^2`. If `A > ln 2`, `u >= max(3, ceil((ln L + 3 ln 2 -
2A)/(A - ln 2)))` works (`u` unbounded). If `A <= ln 2`, the left side is
`<= 0` for every `u >= 0` and the right side is `>= ln L + ln 2 > 0`, so no
`u` works. Correct, and it matches the audited (I-NEXT-U) at `X = Psi`.

**Corollary 2.2.** `subseteq`: `RES''' = RES'' \ RED_exact` with
`RES'' = RES' \ RED \ {P <= 1/3}`; `not RED_exact` is `Psi <= 0` or
(`Psi > 0` and `2L Psi^2 <= ln 2`), both giving `Psi <= s` when `Psi > 0`
(and `Psi <= 0 < s` otherwise). Converse: for `S in RES'` with `P > 1/3` and
`Psi <= s`, `Phi <= Psi_0 <= Psi <= s` (joint law; `Psi = Psi_0 + 2T_exact`,
`T_exact >= 0`); if `Phi <= 0` then not `RED`, else `2L Phi^2 <= 2L s^2 =
ln 2` and the Theorem 2.1 algebra at `Phi` gives no admissible `u`, so not
`RED`; hence `S in RES''`, and `2L Psi^2 <= ln 2` gives not `RED_exact`.
Correct. My verifier checks the equivalences on exact toys and at every
delivered word.

**Corollary 2.3 and the constant 0.3593.** `Psi_0 <= Psi <= s`;
`P_0 = (Psi_0 + P + 1/10)/2 <= (P + 1/10 + s)/2`; with (I-RES7) Theorem 2.3
`P <= 0.5891` and `s <= sqrt(ln 2/800) < 0.02944`, so
`P_0 <= (0.5891 + 0.1 + 0.02944)/2 = 0.35927 < 0.3593`. Checked exactly
(`[0]`), together with `s < 0.02944` by squaring and the covering constant
`0.5891` (`ln(2)/800 < (0.5891 - c)^2`; `0.5889` shown insufficient).

**The first branch in its side-condition form is empty on `RES'''`.** On
`RES'''` one has `Psi_0 <= s`, so `2L Psi_0^2 <= ln 2`; hence no word of
`RES'''` satisfies `2P_0 > P + 1/10` *and* `2L(2P_0 - P - 1/10)^2 > ln 2`.
Correct. (The plain first branch `2P_0 <= P + 1/10` is not empty - a word
with `0 < Psi_0 <= s` would be in both - which is why the side-condition form
is the right statement.)

**An upper bound on `T_exact` cannot empty the second branch.** On `RES'''`,
`Psi = Psi_0 + 2T_exact <= s`; an upper bound on `T_exact` can only make `Psi`
smaller, and what has to be shown to remove a word from the second branch is
`Psi > s` (or, moving it to the first branch, `Psi <= 0` with the
`P_0`-poor covering). It cannot prove `Psi > s`. The res7 recommendation
"an upper bound on `T_exact` contradicting `2L Psi^2 > ln 2`" is vacuous
because `2L Psi^2 <= ln 2` is already Corollary 2.2. Correct. (Wording caveat,
no repair: read literally, an upper bound can move a word with `Psi_0 <= 0`
into the first branch; that does not empty `RES'''`.)

### Item 3 - the far-singleton reduction: PASS

**Lemma 3.1.** `Z[t] = S[p+t]`, `r = q - p` is a counter (`|r| >= 16`), and
`Z[r] = S[q]` has multiplicity 1 in `Z`. For `d != 0`, `r - d != r`, so
`Z[r-d] != Z[r]`: `Good(r)` is empty, `G'_r = 0`, and
`T_exact = min_{counters} G' <= 0`. Every `G' >= 0` (sums of located masses),
so `T_exact = 0`, and `Psi = Psi_0 + 2T_exact = Psi_0` by (I-RES6)
Proposition 3.2. Correct. Scope: `S in SING`, `q != p`, cyclic distance
`>= 16`; the singleton need not be `c*` (in the `ACA` words it is `G`).

**Theorem 3.2.** Substituting `Psi = Psi_0` in Corollary 2.2 gives
`RES''' <=> {P > 1/3, Psi_0 <= s}` for such `S in RES'` at `L >= 400`.
Correct. Scope: it is a statement about words that *have* a far singleton;
it says nothing about the rest. On the delivered family `ACA_b60` has a far
singleton, and my exact run gives `T_exact = 0`, `Psi = Psi_0 = +0.324455`
(`[C]`), so the reduction is exercised, not vacuous. The note's Remark 3.2a
"five far-singleton words" is right (the five `ACA` words); Section 5.1's
claim that the two `CGAT` words also have one was wrong (R-O5R8-5).

### Item 4 - the fourteen-word exact search: PASS with repairs R-O5R8-3--R-O5R8-6

**Independently recomputed, with my own code and a disjoint prime set**
(105 primes in `[6298421, 6299987]`, 2372 bits, my own AC construction, int64
modular trace validated against a direct dense trace, my own CRT):

| word | `P` | `P_0` | `Psi_0` | `Psi` (r) | `T_exact` | `RES''` | `RED_exact` | `RES'''` |
|---|---|---|---|---|---|---|---|---|
| `ACA_b60` | 0.596631131637338 | 0.510543167203032 | +0.324455 | +0.324455 (61) | 0 | no (`RED`) | yes | no |
| `X6080` | 0.410281486946032 | 0.313971852066425 | +0.117662 | +0.199429 (340) | 0.040883 | yes | yes | no |
| `F_02_151` | 0.334451232718896 | 0.240265743231997 | +0.046080 | +0.046290 (152) | 0.000106 | yes | yes | no |

Every row reproduces the packet (and the res7 `V_02_151` row for `F_02_151`,
which is the same word and the above-gate word nearest the gate). **No
`RES'''` member and no `P_0`-poor word with `P > 1/3`** among them
(`Psi_0 > 0` on all three). The `X6080` `P, P_0` displays of the wit packet
reproduce.

**What I could afford.** Three words exactly, with every one of the 400 origin
masses reconstructed per word; `--full` (fourteen words) was not delivered.

**Repairs.** The family as defined does not consist of fourteen `L = 400`
members of `RES'`:

* **R-O5R8-3.** `CGAT_02_150 = A^2 C G^150 A T^247` and
  `CGAT_60_60 = A^60 C G^60 A T^279` have `401` letters, not `400`. They stay
  in the slice, `n p^2 < 2^53` still holds, and `60^401` needs 2369 bits
  (below the 2381-bit prime product), so only the displayed length was wrong.
* **R-O5R8-4.** `ACA_b20` has `R = 0.119108586418... < 3/8`, so it is not in
  `RES'`; "the same checks run for all fourteen" was false (thirteen do).
* **R-O5R8-5.** The two `CGAT` words have no far singleton (`A` occurs 3
  resp. 61 times), so only the five `ACA` words have one.
* **R-O5R8-6.** The prime set is `[6698383, 6699977]` (2381 bits), not the
  displayed `[6598433, 6599987]` (2379 bits); the disjointness and modulus
  conclusions are unchanged.

The packet verifier's `--full` would report these (`[B]` checks
`L == 400` and `R > 3/8`); my `[B]` checks the repaired facts exactly and
`--full --skip-crt` is green (239 checks).

### Item 5 - scope: PASS

`O5` is `OPEN` in the Status line, Section 0, Section 6, the Honesty list and
the Ledger; no leaf is upgraded; milestone 2 is not claimed complete; no
general lower bound is claimed. The note uses earlier results only in
repaired form (Section 1 cites R-O5R5-1, R-R3-1--R-R3-3, R-O5R4-2/R-O5R4-4,
R-W1--R-W2, R-A1--R-A6, R-O5V-1, R-O5G-1, R-O5M-2, R-O5N-1--R-O5N-4,
R-O5R-1--R-O5R-4, R-O5R6-1, R-O5R7-1--R-O5R7-2). I checked in particular that
it does not claim `RED_pos subseteq RED_exact` without the side condition
(R-R3-1; the first branch is stated in its side-condition form), does not
claim `P_0 <= 0.55` on all of `RES'''` (R-R3-3), keeps the `G'` run lemma in
its run form (R-O5R4-2), and keeps `n p^2 < 2^53` per word (R-O5R6-1). No
claim removed by an earlier audit is reintroduced. The only merged theorem
contradicted is the res6 `S1` display (item 1), which was already repaired;
the family defects of item 4 are the note's own, now repaired.

### Item 6 - the verifier: PASS with notes

**Rerun of [verify_506_x10_o5_res8.py](verify_506_x10_o5_res8.py):** default
mode with a development cache `O5_RES8_CACHE` (the cold residue pass was run
in chunks, `O5_RES8_CHUNK`, on this shared host): **4077 checks, 0 failed,
OK** - the delivered count, with the table rows printed at the note's values.
The `--full` run was not delivered: it would fail structurally on the family
(item 4), and its exact masses were not needed for the audit.

**Mutations** (copies of the verifier, the note and the gap map in a scratch
directory; the packer verifier run with the cache):

| # | mutation | caught | by |
|---|---|---|---|
| M1 | note: `X6080` `P` last digit +1 | yes | `[E]` exact table row |
| M2 | note: `ACA_b60` `T_exact` `0.000000` -> `0.000001` | yes | `[E]` exact table row |
| M3 | note: `X6080` `u*` `3` -> `4` | **no** | (`u*` is not pinned) |
| M4 | gap map: the res8 paragraph's `O5 stays **OPEN**` -> `CLOSED` | yes | `[E]` gap-map paragraph |
| M5 | gap map: `ENTRY E23` `LABEL: OPEN` -> `CLOSED` | **no** | (substring pin over the O5 entry) - caught by `verify_506_m2_gap_map.py` (`tree label OPEN != entry label`) |
| M6 | note: the exact status sentence weakened | yes | `[E]` exact status sentence |
| M7 | verifier: `[C]` good/bad swapped (`==` for `!=`) | yes | `[A]` margin decomposition and `[C]` margins |
| M8 | verifier: `[S]` `S1 > 1 - p_loc` reversed | yes | `[S]` the strict inequality |
| M9 | verifier: `[0]` `0.3593` -> `0.3592` | yes | `[0]` the `P_0` ceiling |

Notes on strength and vacuity: the table pins are cell-exact parses (a row is
matched by its name cell and every pinned cell compared as a string), so M1
and M2 are caught; but the `u*` column and the prose values of Section 0 are
not pinned (M3), so the note's numbers are only as strong as `[C]`/`[D]`
outside the tables. `[C]`'s "`x % p == res`" re-check is automatic once the
CRT used those residues, and its "min margin = Psi_0 + 2 T_exact" check is
internal consistency; the independent evidence for the masses is my disjoint
prime set. The O5-entry label pin is a substring test (M5), caught only by
the gap-map verifier. `[0]` checks `p_loc > 77/100` but does not recompute
`p_loc` (a wrong `p_loc` is caught later by `[D] f(0) = p_loc`). `[B]` checks
`a < 292` as a sufficient ARC condition rather than the per-letter
`M(alpha, beta)`.

## 2. Repairs applied

* **R-O5R8-1** ([x10-o5-res8-506.md](x10-o5-res8-506.md) Section 0(b)). The
  display `S in RED_exact <=> 2P_0 - P - 1/10 > 0 and 2L(2P_0 - P -
  1/10)^2 > ln 2` substitutes `Psi_0` for `Psi`; `RED_exact` is about
  `Psi = min M_r = Psi_0 + 2T_exact`, and `Psi_0 > 0` is only a sufficient
  condition (res3 Theorem 3.1, R-R3-1). Narrowed to
  `RED_exact <=> Psi > 0 and 2L Psi^2 > ln 2` (Theorem 2.1), with a dated
  repair note; the `RES'''` characterisation is unchanged.
* **R-O5R8-2** (merged [x10-o5-res6-506-review.md](x10-o5-res6-506-review.md)
  item 2, and a note in merged [x10-o5-res7-506.md](x10-o5-res7-506.md)
  Remark 2.2a). The step `S1 <= 1 - p_loc` is false on the scope; the true
  and sufficient step is `Q = P - P_0 <= 1 - p_loc`. The conclusion
  `{P > c} subseteq RED_pos` is unchanged.
* **R-O5R8-3** (res8 note Definition 5.1 / Section 0(d)). The two `CGAT`
  words have length 401.
* **R-O5R8-4** (res8 note Section 5.1). `ACA_b20` has `R < 3/8` and is not in
  `RES'`; thirteen of fourteen meet the structural conditions.
* **R-O5R8-5** (res8 note Section 5.1). Only the five `ACA` words have a far
  singleton.
* **R-O5R8-6** (res8 note Section 5.2). The prime set is
  `[6698383, 6699977]`, 2381 bits.
* **R-O5R8-7** (res8 note Section 0). The display
  `sqrt(ln 2/800) = 0.029431...` is corrected to `0.029434...`
  (`0.0294346...`; the proof bound `s < 0.02944` is unaffected).

## 3. What is not established

Nothing here closes O5 or decides `(DICH)`: `RES'''` emptiness stays open, no
`P_0`-poor member of `RES''` with `P > 1/3` is known, and `(P-sound)` on the
rest of `RES''`, `(P-complete)` on `U \ E_16`, `B > L` and composition into
`X10'` remain open. The exact search is a finite statement about three words
of a family and is not a general bound.

## Ledger

- **Question.** Independent audit of the O5 res8 packet at `aeca1412`: the
  `S1 <= 1 - p_loc` refutation and every merged use of it, the exact case
  split `RES''' = {P > 1/3, Psi <= s}` with `Psi_0 <= s`, `P_0 <= 0.3593`,
  the empty first branch and the `T_exact` remark, the far-singleton
  reduction, the fourteen-word search family, scope and the verifier.
- **Result.** Items 2, 3 and 5 PASS; items 1, 4 and 6 PASS with repairs.
  `S1 <= 1 - p_loc` is independently refuted on `X6080`, `XGEN`, `V_02_151`
  (control `X8050` below), every delivered table row of the packet
  reproduces, and seven repairs are applied (two of them to merged notes).
  O5 stays OPEN.
- **Epistemic class.** Audit note with independent exact verification: my own
  code, my own prime set, exact rational decisions, two merged records
  narrowed with dated repair notes.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; the packet's Section 1 imports at their audited
  scopes.
- **Evidence.** [verify_506_x10_o5_res8_audit.py](verify_506_x10_o5_res8_audit.py)
  (3801 checks default, 239 with `--full --skip-crt`, 0 failed, `OK`; 105
  primes in `[6298421, 6299987]`); the packet verifier's default rerun
  (4077 checks, 0 failed, `OK`); the mutation table of item 6.
- **Failed approaches.** A cold `--full` run of the packet verifier: the
  family is not fourteen `RES'` words as defined, and the exact masses of the
  other eleven words were out of budget; my three-word run and the structural
  `--full` run were used instead.
- **Recommended next packet.** The `Psi_0 > s` inequality on a subclass
  beyond the far-singleton one (a lower bound on `T_exact` from the `G'_r`
  run form), or a `P_0`-from-the-joint-law bound on the repaired band
  `{1/3 < P <= 0.5891}`.
- **Branch and commit.** `research/506-s50-o5res8audit-20261218`, based on
  `origin/research/506-s50-o5res8-20261218` with `origin/optimal-noisy`
  merged; signed commits per `AGENTS.md`, pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5R8-1-R-O5R8-7 (applied on this audit branch); every packet item passes after the repairs, the delivered exact values are independently reproduced with a disjoint prime set, the family-definition defects are narrowed, and the universal O5 statement stays OPEN**
