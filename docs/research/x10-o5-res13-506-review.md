# Independent audit of the O5 res13 packet: the tree-improved joint-law floor and the three-word exact search (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **independent audit note; the audited packet is
[x10-o5-res13-506.md](x10-o5-res13-506.md) at `e0013fd8` on
`origin/research/506-s50-o5res13-20261219` (branch tip `fad36823`, a merge of
`origin/optimal-noisy`). Verdicts are per item below; four repairs are applied
on this audit branch (R-O5R13-1--R-O5R13-4, all to the packet note), and an
`AUDIT-STATUS` paragraph is added to the O5 entry of the gap map. The
universal O5 statement stays OPEN; O5 stays OPEN; no milestone is
completed.**

Session 50, 2026-12-19, branch `research/506-s50-o5res13audit-20261219`, based
on `origin/research/506-s50-o5res13-20261219` (`fad36823`) with
`origin/optimal-noisy` merged first. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2). Exactly `eps = 1/20`; no other noise rate is considered.

The record this audit builds on, read first on `origin/optimal-noisy` and used
only in its repaired form: [x10-o5-res12-506.md](x10-o5-res12-506.md) with
[x10-o5-res12-506-review.md](x10-o5-res12-506-review.md)
(R-O5R12-1--R-O5R12-2), [x10-o5-res11-506.md](x10-o5-res11-506.md) with
[x10-o5-res11-506-review.md](x10-o5-res11-506-review.md)
(R-O5R11-1--R-O5R11-2), [x10-o5-res10-506.md](x10-o5-res10-506.md) with
[x10-o5-res10-506-review.md](x10-o5-res10-506-review.md)
(R-O5R10-1--R-O5R10-3), [x10-o5-res9-506.md](x10-o5-res9-506.md) with
[x10-o5-res9-506-review.md](x10-o5-res9-506-review.md) (R-O5R9-1--R-O5R9-9),
[x10-o5-res8-506.md](x10-o5-res8-506.md) with
[x10-o5-res8-506-review.md](x10-o5-res8-506-review.md) (R-O5R8-1--R-O5R8-7),
[x10-o5-res7-506.md](x10-o5-res7-506.md) with
[x10-o5-res7-506-review.md](x10-o5-res7-506-review.md) (R-O5R7-1--R-O5R7-2),
[x10-o5-res6-506.md](x10-o5-res6-506.md) with
[x10-o5-res6-506-review.md](x10-o5-res6-506-review.md) (R-O5R6-1), and the
earlier O5 notes and reviews they cite (res5, res4, res3, res2, res, wit, vote,
mass, trace, next), each with its repair labels. The repaired forms in force
are respected: `s = sqrt(ln 2/(2L)) = 0.029435250...` (R-O5R9-1), the
Corollary 3.2 condition as the first display only (R-O5R9-2), `Q` (not `S1`)
as the located step (R-O5R7-2, R-O5R8-2), `X6080 in RES''` (R-O5R9-5), no
`Tau = T_run` (R-O5R9-4), no `Psi = s` crossing claim (R-O5R11-2) and no
"equivalently" for the two sufficient routes (R-O5R10-2).

My verifier is
[verify_506_x10_o5_res13_audit.py](verify_506_x10_o5_res13_audit.py), written
for this audit and sharing no code with the packet's: my own Aho-Corasick
construction, my own modular trace factorisation (the cyclic interval split
`Rest_o = SUF[o+w] @ PRE[o]` in two frames, all-integer decisions with the
`n p^2 < 2^53` exactness bound), my own prime set (110 primes in
`[2998313, 2999999]`, 2367 bits against the 2363 needed for `60^400`,
disjoint from every other O5 prime set on record - the lowest other set is
res12's audit set at `3.19e6`), my own 31-window hit DP, my own two-window
joint DP, my own `F_J` automaton, my own CRT, my own maximum spanning tree
(Kruskal) and my own note parser. The default run covers one family word
(`F_03_150`); `--full` covers all three. The delivered run is
`--full`: `6298 checks, 0 failed, OK` (warm `44.5 s`, `381 MB` peak resident), with
`n p^2 < 2^53` checked per word (`n = 188/202/188`).

## 1. Item verdicts

### Item 1 - Theorem 2.1 (Hunter's tree inequality) as used: PASS

* The statement is Hunter's classical bound: for events `A_1, ..., A_k` and a
  spanning tree `T`, `P(union_i A_i) <= sum_i P(A_i) - sum_{{i,j} in T}
  P(A_i cap A_j)`.
* The proof is correct by induction: `k = 1` is trivial, `k = 2` is the exact
  two-event identity; for `k >= 3` a leaf `v` with neighbour `u` gives
  `P(union) = P(B) + P(A_v) - P(A_v cap B)` with `B = union_{i != v} A_i`, and
  `A_v cap B` contains `A_v cap A_u`, so `P(union) <= P(B) + P(A_v) - q_{vu}`;
  the induction hypothesis on `T - v` adds the remaining edges. The inequality
  direction is right at each step.
* It applies to the event structure: `A_s = O_0 cap H_s` for the `L-1`
  nonzero origins is a finite family with `q_{ab} = P(A_a cap A_b) >= 0`; any
  spanning tree is allowed, in particular the maximum over the subgraph `G(S)`
  of exactly known weights - provided `G(S)` is connected. That is checked (my
  Kruskal builds a spanning tree with `L - 2` edges on every family word).
* I checked the inequality exhaustively on toys: for `AACAG` (`w = 2`) and
  `AACAGC` (`w = 3`) I enumerated the literal read law, formed every pair
  probability of the events `A_s`, and verified the inequality for **every**
  spanning tree (the count `k^(k-2)` is checked), the maximum-tree form, and
  the plain union bound; the maximum tree weight is nonnegative and the union
  bound is loose when the events overlap.

### Item 2 - Theorem 2.2 (the exact 31-spaced pair weights): PASS

* The segment facts are right: a hit at origin `sigma` is a window match
  starting at `t = sigma - j`, `j in [0,15]`, so `H_sigma` is a function of the
  read letters in `[sigma-15, sigma+15]`, and `O_0 = H_0` of `[-15, 15]`.
* Far-far: `|a|, |b| >= 31` and `|a-b| >= 31` make the three segments
  `[a-15,a+15]`, `[b-15,b+15]`, `[-15,15]` pairwise disjoint (a gap of at least
  one position), so (I-Z) gives
  `P(O_0 cap H_a cap H_b) = p_loc f(a) f(b)`. Correct.
* Near-far: `|a| <= 30`, `|b| >= 31`, `|a-b| >= 31`: `H_b` is disjoint from
  `[-15,15]` and from `[a-15,a+15]`, so
  `P(A_a cap A_b) = P(A_a) P(H_b) = J(0,a) f(b)`. Correct; `J(0,a)` is the
  two-window joint probability computed exactly by the joint DP.
* The 31-separation scope is exact: `[a-15,a+15]` and `[b-15,b+15]` are
  disjoint iff the cyclic distance is at least `31`, and `31` is also the
  threshold separating `[-15,15]` from `[a-15,a+15]`. No value is claimed for
  the near-near case, which is the honest limit (Section 7).
* I checked the factorisation exhaustively on the toys with room for a
spaced pair (`AACAAAAG`, `AACAGTAG` at `w = 2`),
  for every spaced pair with at least one far origin, and both formulas
  (`p_loc f(a) f(b)`, `J(0,a) f(b)`) hold at the exact toy values.

### Item 3 - Theorem 2.3 (the tree-improved floor): PASS

* `P_0 = p_loc - P(union_{s != 0} A_s)` and `Sigma0 = sum_{s != 0} P(A_s)` are
  exact, so Hunter gives `P_0 >= p_loc - Sigma0 + Tree`; the sign is right
  (an upper bound on the union is a lower bound for `P_0`), and
  `Psi_0 = 2P_0 - P - 1/10` is the definition (res4/res6).
* The `RES'''` consequence is correct: `Psi_0 <= s` (I-RES8 Corollary 2.3) and
  `P <= c + s` (I-RES10 Theorem 2.1) give
  `Sigma0 - Tree >= p_loc - (c + 2s + 1/10)/2`. At `L = 400` my exact value is
  `0.411008089...` (with `s(400)` bracketed in
  `(0.0294352505, 0.0294352506)`), i.e. `0.411008` at six decimals.
* Strict improvement on every family word, exactly: `Tree = 0.006008949 /
  0.006054896 / 0.006241445 > 0`, taking the floor from `-0.013244711 /
  -0.019189952 / -0.043325535` to `-0.007235762 / -0.013135055 / -0.037084089`.
  The floor stays negative, `0.24` below the threshold
  `(P + 1/10 + s)/2 = 0.233184 / 0.232015 / 0.227900`, so no sub-band is added.
* The maximum spanning tree is re-derived independently: I build the complete graph on `1..L-1`
  with the exact Theorem 2.2 weights (only 31-spaced pairs with at least one
  far origin, `J(0,a)` for the near one) and run Kruskal; the weight equals the
  note's `Tree` at nine decimals, every chosen edge is 31-spaced, and the star
  lower bound of Remark 2.3a (`Tree >= max_near J * sum far spaced f`) holds
  exactly.
* The necessary condition has room on the family (`Sigma0 - Tree = 0.777457 /
  0.783357 / 0.807306`), so it excludes nothing there; the note says exactly
  that.

### Item 4 - The three-word exact search at `L = 400`: PASS

* Family: `F_03_150`, `F_05_151`, `F5_03_149_20` exactly as in Definition 4.1,
  all length `400`. Structural `RES'` facts reproduced exactly with my own
  code: `SING` with `c* = C` at `p = 3 / 5 / 3`, primitive, outside `H^(16)`
  (the 400 cyclic 16-windows are not pairwise distinct), the exact cyclic runs
  of Definition 4.1, `R = 1.062187246925 / 1.070578876936 / 1.101906340118 >
  3/8`, and ARC / `SPLITF'` / `SPLITCLEAN'` (only `G` is ARC-active, and its
  runs are below `M(0,15) = 292`; the split premises are empty because every
  capped adjacent run is below `15`).
* Prime set: regenerating from the stated top `3099997` with the same stopping
  rule gives exactly `110` primes in `[3098243, 3099997]`, product `2372` bits
  (`> 2363 = bitlength(60^400)`). It is disjoint from every other O5 set on
  record: every other recorded set descends from a top at least `3199999` and
  spans less than `5000`, so all lie above `3.19e6`.
* No `RES'''` member and no above-gate word with `Psi <= s`: all three words
  are `RED_exact` (minimal `u* = 4 / 5 / 10`, and `u*-1` fails), so none is in
  `RES'''`; the two above-gate words (`P = 0.336933`, `0.334595`) have
  `Psi = +0.048283` (`1.640 s`) and `+0.046349` (`1.574 s`); the third is below
  the gate (`P = 0.326365`) with `Psi = +0.040269` (`1.368 s`), still above
  `s`. `RES''` is `yes / yes / no` (the third is below the gate), `RED` is
  `no` on all three.
* Independent recomputation, with my own code and the disjoint prime set
  `[2998313, 2999999]` (110 primes, 2367 bits): **all three words** in full -
  every one of the `400` origin masses by CRT for each word, every residue
  re-checked, every origin in `[0, 60^400)`, `P[N=0] + P[N=1] <= 1`, and every
  margin. The exact values equal the note's at printed precision:
  `P = 0.336932629231045 / 0.334594902015552 / 0.326364617597659`,
  `P_0 = 0.242534964049418 / 0.240396578140227 / 0.233247099623703`,
  `Psi = +0.048283 (r=151) / +0.046349 (152) / +0.040269 (150)`.
  `T_run <= T_exact`, `Psi = Psi_0 + 2 T_exact`, `T_run <= T_exact`,
  `Q <= 1 - p_loc - P[N=0]`, `P_0 >= p_loc - Sigma0` and the four floors of
  res10 Proposition 2.2 all hold exactly. What I could afford: the full
  three-word family (the packet's three-word limit), not a larger search.
* `S_sum`, `Sigma0`, `S1` and `Phi` are reproduced by my own 31-window DP and
  two-window joint DP (`f(0) = p_loc` exactly), and the note's display table
  agrees at printed precision.

### Item 5 - Failed approaches and limits: PASS with repairs R-O5R13-1--R-O5R13-3

* The four required bullets are present and are not used as proof lines: the
  tree floor cannot close the band (`0.006` against `0.24`; the exact `P_0`
  exceeds the threshold by only `0.0094` at `F_03_150`), near-near tree edges
  are omitted, there is no universal lower bound on `Tree`, and the
  far-singleton subclass yields no new bound.
* Two of the bullet statements were not correct as written and are narrowed:
  * **R-O5R13-1** (far-singleton bullet): "on the far-singleton exact words on
    record `p_loc - Sigma0` is negative as well" is false at `ACA_b40`, a
    far-singleton word with `p_loc - Sigma0 = +0.616387920` (res9's exact
    display; it is a `RED` word with `P = 0.688802`, outside the band).
    Narrowed to "negative on most but not all".
  * **R-O5R13-2** (near-near bullet): "`J(0,a)` for both `|a|,|b| <= 30`" is
    not a well-formed quantity (one origin) and names the wrong object:
    `J(0,a)` is the two-window joint and *is* computable (Theorem 2.2's
    proof uses exactly that joint DP). The omitted weight is the three-window
    joint `P(A_a cap A_b) = P(O_0 cap H_a cap H_b)`. Narrowed to that object.
* **R-O5R13-3** (Honesty, float label): the line located "the family-selection
  screen of Section 4" in this note, but Section 4 describes no screen; the
  screen is the one recorded in the earlier packets (res12 Section 4). The
  float label itself is honest (evidence only, no proof line uses it), and
  the note's proof lines are all exact.

### Item 6 - Scope: PASS

* O5 stays **OPEN** in the Status line, Section 0(c), Section 6, Section 10,
  the ledger and the gap map; `(DICH)` is open; no leaf is upgraded;
  milestone 2 is not claimed complete; no general lower bound is claimed.
* No claim removed by an earlier audit is reintroduced: the repaired forms in
  force are all respected (I checked each of R-O5R9-1, R-O5R9-2, R-O5R7-2 /
  R-O5R8-2, R-O5R9-5, R-O5R9-4, R-O5R11-2 and R-O5R10-2 in the text).
* No merged theorem is contradicted: the note strengthens
  `P_0 >= p_loc - Sigma0` (I-NEXT-P0) and agrees with `Psi >= Psi_0 >= P - c`
  (res10), `RES''' = {P > 1/3, Psi <= s}` and `Psi_0 <= s` on `RES'''`
  (res8), `Q <= 1 - p_loc` (res7) and the spaced ceilings of res11.
* Exactly `eps = 1/20`; no other noise rate appears. No Lean is involved, so
  no new axiom, `sorry` or `admit` (and none occurs in the text).

### Item 7 - The verifier: PASS with notes

* **Rerun.** `python3 docs/research/verify_506_x10_o5_res13.py` gives
  `8523 checks, 0 failed, OK`, the delivered count: `316 MB` peak resident
  (the note says `320 MB`; the `1.5 GB` limit is respected) and `41 s` on a
  fully warm development cache, consistent with the note's `68 s`. (A first
  warm attempt took `377 s` because one word's cached records were discarded
  by the two-prime spot validation and recomputed - the documented cache
  caveat; no decision differs.)
* **Strength.** The checks test the stated claims at the stated strength:
  `Fraction`/integer arithmetic in every exact decision, rigorous
  atanh-series log brackets, a per-word `n p^2 < 2^53` bound before the
  `float64` carrier, a toy validation of the trace against exhaustive
  enumeration of the literal read law, the `F_J` thresholds computed, all
  `400` origin masses CRT-reconstructed with range and sum checks, and the
  note and gap-map tables compared numerically at their printed precision.
* **Non-vacuity and mutations.** Not vacuous overall. Its internal mutations
  (`M1`-`M8`) are real, and I ran three external mutations on copies (the
  packet verifier on a mutated note, warm cache): `M1` (a `P` table cell, last
  digit) is **caught**; the statement-level `M2` ("no `RES'''` member and no
  above-gate word with `Psi <= s`" -> "some ...") and `M3` (the floor
  direction `>=` -> `<=` in Theorem 2.3) **survive**. The tables and a few
  tokens are pinned; the note's theorem statements are not.
* **Exact parsing.** Single values are pinned by exact parsing, not substring
  tests: table cells are split on `|` and compared numerically at their
  printed precision, the `E23` `LABEL`/`NODE` are exact line matches, and the
  gap-map decimals are compared as a whole list. Weaknesses: some pins are
  against hard-coded literals (`0.411008`, the gap-map decimal list, the
  `1.640/1.574/1.368` factor table), and the `[C]` re-check `x % p == res` is
  automatic once the CRT used those residues - the independent evidence for
  the masses is the prime set and the range/sum certification.
* **Files.** It reads only the note and the gap map from its own directory,
  both in the repository; `numpy` is the only non-standard-library dependency.
  It does not depend on files absent from the repository.
* **Cold-run note.** The resumable cache is documented (`O5_RES13_CACHE`,
  `O5_RES13_CHUNK`, `--compute-only`, two spot residues re-validated per word
  when used). I reproduced the reason for it: on this host long runs are
  killed from outside, and the cache resumed the pass without changing a
  decision. Caveat: the spot validation covers two primes per word only, so a
  corrupted record at another prime could survive a warm run; the range and
  sum checks after the CRT would then almost surely fail, and the note pins
  would catch a wrong table.

### Item 8 - The gap-map update: PASS

* The res13 progress paragraph states the tree floor, the `Tree` decimals, the
  `0.411008...` necessary condition, the threshold `0.233183...`, the three-word
  search with its prime set and margins, and the OPEN status. Every decimal is
  at my exact value (checked as a whole parsed list), it is labelled
  "(2026-12-19, O5 res13 packet; unaudited)", and it upgrades no label:
  `ENTRY E23` stays `LABEL: OPEN`.
* I added an `AUDIT-STATUS` paragraph with this audit's verdict; no label
  changed.

## 2. Repairs applied

All four repairs are narrowings in [x10-o5-res13-506.md](x10-o5-res13-506.md),
each with a dated repair note in place; no mathematical claim and no pinned
value changes.

* **R-O5R13-1** (Section 7, far-singleton bullet). "on the far-singleton
  exact words on record `p_loc - Sigma0` is negative as well" -> "negative on
  most but not all (`ACA_b40` has `+0.616387920`; it is a `RED` word with
  `P = 0.688802` outside the band)". Evidence: res9 Section 5's exact display.
* **R-O5R13-2** (Section 7, near-near bullet). "`J(0,a)` for both
  `|a|,|b| <= 30` is a general two-window joint probability" -> "the pair
  weight `P(A_a cap A_b) = P(O_0 cap H_a cap H_b)` for both `|a|,|b| <= 30` is
  a general three-window joint probability ... (`J(0,a)` itself is the
  two-window joint of Theorem 2.2 and is computable)". No conclusion changes.
* **R-O5R13-3** (Honesty). "the family-selection screen of Section 4" -> "the
  family-selection rationale of Section 4 rests on the float screens recorded
  in the earlier packets (res12 Section 4)". The label "evidence only"
  stands.
* **R-O5R13-4** (Section 0(a)). "The improvement is exactly the joint-hit
  mass the union bound `Sigma0` over-counts" -> "a tree-weighted part of the
  joint-hit mass ... (`Tree <= Sigma0 - P(union)` by Hunter)". The strict
  improvement and its value are unchanged.

## 3. What is not established

Nothing here closes O5 or decides `(DICH)`: `RES'''` emptiness stays open, the
band `{1/3 < P <= c+s}` has no `Psi > s` proof, the tree floor is word-dependent
and gives no sub-band, and `(P-sound)` on the rest of `RES''`, `(P-complete)`
on `U \ E_16`, `B > L` and composition into `X10'` remain open. The three-word
search is a finite statement and not a general bound.

## Ledger

- **Question.** Independent audit of the O5 res13 packet at `e0013fd8`:
  Hunter's tree inequality as used, the exact 31-spaced pair weights, the
  tree-improved joint-law floor and its `RES'''` consequence, the three-word
  exact search at `L = 400` with its prime set and margins, the recorded
  failed approaches and limits, scope, the verifier and the gap-map update.
- **Result.** Items 1, 2, 3, 4, 6 and 8 PASS; item 5 PASS with repairs
  R-O5R13-1--R-O5R13-3; item 7 PASS with notes. Four repairs applied. All
  three family rows reproduce exactly with my own code and the disjoint prime
  set `[2998313, 2999999]` (`6298 checks, 0 failed, OK`), including the tree
  floor `0.006008949 / 0.006054896 / 0.006241445` and the margins
  `+0.048283 / +0.046349 / +0.040269`; the packet verifier reruns green
  (`8523 checks, 0 failed, OK`, `316 MB`).
- **Epistemic class.** Audit note with independent exact verification: my own
  code, my own prime set, exact integer/rational decisions, four narrowed
  statements.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; the packet's Section 1 imports at their audited scopes.
- **Evidence.** [verify_506_x10_o5_res13_audit.py](verify_506_x10_o5_res13_audit.py)
  (`6298 checks, 0 failed, OK` on all three words; resumable development cache,
  off by default); the packet verifier's rerun; the mutations of item 7.
- **Failed approaches.** My first trace implementations mixed the matrix
  orientation and the wrapping-anchor frames; the final verifier cross-checks
  its split trace against a direct dense trace at `L = 33` and against
  exhaustive enumeration on toys. Long cold runs of my verifier were killed
  from outside on this shared host (the same phenomenon the packet records),
  so its residue pass was resumed from its own chunk cache; the cached records
  are cross-validated by the note pins they reproduce.
- **Recommended next packet.** The packet's own: `Psi > s` on
  `{1/3 < P <= c+s} cap RES'` remains the universal statement; the tree route
  is quantified as too weak, so the remaining options are a genuinely new
  joint-law input for `P_0`, a `T_exact` lower bound on `RES'''` words, or the
  far-singleton subclass where the problem is `Psi_0 > s`.
- **Branch and commit.**
  `research/506-s50-o5res13audit-20261219`, based on
  `origin/research/506-s50-o5res13-20261219` (`fad36823`) with
  `origin/optimal-noisy` merged; signed commits per `AGENTS.md`, pushed to
  `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5R13-1--R-O5R13-4 (applied on this audit branch); every packet item passes after the repairs, all three family rows are independently reproduced with a disjoint prime set, and the universal O5 statement stays OPEN**
