# Independent audit of the O5 res9 packet: the goal-1 route analysis, the two-sided run bound and the nine-word exact search (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **independent audit note; the audited packet is
[x10-o5-res9-506.md](x10-o5-res9-506.md) at `98ef3378` on
`origin/research/506-s50-o5res9-20261218`. Verdicts are per item below; nine
repairs are applied on this audit branch (R-O5R9-1--R-O5R9-9). The universal
O5 statement stays OPEN; O5 stays OPEN; no milestone is completed.**

Session 50, 2026-12-18, branch `research/506-s50-o5res9audit-20261218`, based
on `origin/research/506-s50-o5res9-20261218` with `origin/optimal-noisy`
merged first. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2). Exactly `eps = 1/20`; no other noise rate is
considered.

The record this audit builds on, read first on `origin/optimal-noisy` and used
only in its repaired form: [x10-o5-res8-506.md](x10-o5-res8-506.md) with
[x10-o5-res8-506-review.md](x10-o5-res8-506-review.md) (R-O5R8-1--7),
[x10-o5-res7-506.md](x10-o5-res7-506.md) with
[x10-o5-res7-506-review.md](x10-o5-res7-506-review.md) (R-O5R7-1--2),
[x10-o5-res6-506.md](x10-o5-res6-506.md) with
[x10-o5-res6-506-review.md](x10-o5-res6-506-review.md) (R-O5R6-1), and the
earlier O5 notes and reviews (res5, res4, res3, res2, res, wit, vote).

My verifier is [verify_506_x10_o5_res9_audit.py](verify_506_x10_o5_res9_audit.py),
written from scratch for this audit and sharing no code with the packet's: my
own Aho-Corasick construction, my own dense integer step matrices and exhaustive
brute force for the toys, my own sliding-window modular trace (a two-stack
queue for the `L-16` no-output positions, the 16-step special block cached by
its 16-mer; `float64` is only an exact integer carrier for the matrix products),
my own CRT and my own prime set (107 primes in `[4598203, 4599989]`, disjoint
from the packet's `[4198333, 4199989]` and from every O5 set above
`5.99 x 10^6`), my own 31-window hit DP and two-window joint DP, and my own
`F_J` DP (validated against brute-force enumeration at `m <= 5`). The trace
machinery is validated end to end on toys against exhaustive enumeration of
the literal read law, and the modular trace against a direct dense product
before use at `L = 400`.

Delivered runs: `2649 checks, 0 failed, OK` (default, the three words
`N_02_160`, `N5_02_150_12`, `N_02_168`), in about `1.5` minutes with a warm
development cache (`O5R9A_CACHE`, off by default), about `240 MB` per worker.
`--full` adds `X6080` and is supported but was not delivered (the residue pass
is the cost; a cold prime is several seconds per worker on this loaded host).
The packet verifier was also rerun (item 6): `6009 checks, 0 failed, OK`, the
delivered count.

## 1. Item verdicts

### Item 1 - Section 0(a), the route analysis: PASS

Every step is checked against the audited statements.

* **Route B.** On `RES'''` the audited (repaired) [x10-o5-res8-506.md](x10-o5-res8-506.md)
  Corollary 2.2 gives `RES''' = {S in RES' : P > 1/3, Psi <= s}` and
  Corollary 2.3 gives `Psi_0 <= Psi <= s`. The first branch in its
  side-condition form is `2P_0 > P + 1/10` (i.e. `Psi_0 > 0`) *and*
  `2L Psi_0^2 > ln 2`; on the branch `0 < Psi_0 <= s` forces
  `2L Psi_0^2 <= 2L s^2 = ln 2`, so it is empty. The note's Theorem 2.3
  states the proof with `Psi_0 <= Psi <= s` alone, from which
  `2L Psi_0^2 <= ln 2` does not follow for a negative `Psi_0`; the sign case
  `Psi_0 > 0` is what is used (repair R-O5R9-9). The conclusion is correct.
  Emptying the plain first branch would not touch the second branch
  `{0 < Psi <= s}`: correct. The joint law supplies only the floor
  `P_0 >= p_loc - Sigma0` (audited (I-NEXT-P0)) and the two upper bounds are
  `P_0 <= P` and `P_0 <= p_loc`; on the band `{1/3 < P <= 0.5891}` they give
  `2P_0 - P - 1/10 <= P - 1/10 > 0.2333` and
  `<= 2 p_loc - P - 1/10 >= 2 p_loc - 0.5891 - 1/10 = 0.851343...`, both
  positive, so neither can rule out `2P_0 > P + 1/10`: correct (the proof
  prints `0.851342`, one digit off; repair R-O5R9-6).
* **Route C.** With `Psi = Psi_0 + 2 T_exact` (audited (I-RES6) Proposition
  3.2) and `T_exact <= T_ub`, `Psi <= Psi_0 + 2 T_ub`: correct. On the second
  branch `2L Psi^2 <= ln 2` already holds, so no upper bound on `T_exact` can
  contradict it; the direction needed is a lower bound `Psi > s`: correct.
  The parenthetical that `T_ub < T_exact` "can only lower the bound on `Psi`"
  is loose wording (then `Psi_0 + 2T_ub` is not an upper bound at all), but
  the mathematical content is right.
* **Route A** is not dismissed: the note says it is the only closure route,
  and the two-sided run bound is presented as a constraint, not an emptiness
  proof (item 2).

No route is dismissed without a proof: B and C are proved impossible, A stays
open. `RES''' = {P > 1/3, Psi <= s}` being the audited characterisation, the
remaining universal statement is exactly `Psi > s` on `{P > 1/3} cap RES'`.

### Item 2 - Section 0(b), the two-sided run bound and Corollary 3.2: PASS with repairs R-O5R9-2, R-O5R9-3, R-O5R9-4

* **Definitions.** `Good(r) = {d != 0 : Z[r-d] = Z[r]}`,
  `G'_r = sum_{d in Good(r)} P_d`, `A_m = sum_{1<=d<=m} P_d`,
  `B_m = sum_{1<=d<=m} P_{-d}`: the repaired (R-O5R5-1) left-run convention.
* **Lemma 3.1.** The containment `{1..j} u {-1..-(len-1-j)} subseteq Good(r)`
  is the repaired run containment, and `G'_r >= A_j + B_{len-1-j}` follows
  because all `P_d >= 0`. The case split is correct: if `j <= m` then
  `len-1-j >= m`; if `j >= len-1-m` then `j >= m`; in both cases one sum
  alone gives the bound. The "remaining case" is in fact empty for *every*
  `len` (`len-1-m = m` for odd `len`, `= m+1` for even), so the parenthetical
  "only possible when `len` is even, `m = len/2 - 1`" is wrong (repair
  R-O5R9-3); the argument there is vacuous. Checked on five toys at every
  counter, and the case analysis exhaustively for `len <= 39`.
* **`T_exact >= Tau`** holds by the minimum over counters. `Tau <= T_run`
  always holds (pointwise `min(A_m,B_m) <= A_j + B_{len-1-j}`); the note's
  Remark 3.2a claims `Tau = T_run` on the family, which is **false** on the
  three exactly recomputed words (repair R-O5R9-4): `N_02_160`
  `Tau = 0.0000758 < T_run = 0.0000956`, `N_02_168`
  `0.0000712 < 0.0000880`, `N5_02_150_12` `0.0000711 < 0.0000726`.
* **Corollary 3.2.** `Psi = Psi_0 + 2 T_exact <= s` gives
  `Tau <= T_exact <= (s - Psi_0)/2`; `Psi_0 = P_0 - Q - 1/10` with
  `P_0 >= P - Q` and `Q <= 1 - p_loc` (R-O5R7-2) gives `Psi_0 >= P - c`; hence
  `(s - Psi_0)/2 <= (s - P + c)/2`. Correct, and
  `c = 2 - 2 p_loc + 1/10 = 0.559556659...` recomputes exactly. At `P = 1/3`
  the last bound is `(s - 1/3 + c)/2 < 0.12783`: correct.
* **The "in particular" step is withdrawn (repair R-O5R9-2).** Section 0(b)
  claimed `sum_{0<|d|<=m(r)} P_d <= s - Psi_0`; since
  `sum = A_m + B_m` can be twice `min(A_m, B_m)` (e.g. `A_m = B_m`), the
  displayed necessary condition does not imply it. The Honesty section already
  says "Corollary 3.2 ... first display only".
* **Non-vacuity in the region that matters.** On a `RES'''` member
  `(s - Psi_0)/2 >= 0`, so the condition `min(A_m,B_m) <= (s-Psi_0)/2` is a
  real constraint (it fails, for instance, on `N_02_160`, where
  `Psi_0 > s` gives `(s-Psi_0)/2 = -0.000076 < Tau`). But it is an upper bound
  on one of `A_m`, `B_m`: it is the opposite direction of what proving
  `Psi > s` needs (`T_exact >= (s - Psi_0)/2 + something`), so it cannot by
  itself empty `RES'''`. The note says exactly that.

### Item 3 - Section 0(c), the exact search: PASS with repairs R-O5R9-1, R-O5R9-7, R-O5R9-8

* **The family.** Nine words, all of length 400, checked structurally for all
  nine (SING with `c* = C` at `p = index(C)`, primitive, outside `H^(16)`,
  exact cyclic runs, `R > 3/8`, exact `M(alpha,beta)` for ARC and the split
  conditions).
* **The prime set.** 108 primes in `[4198333, 4199989]`, product 2377 bits
  against the 2363 needed for `60^400`: reproduced exactly (my own primality
  test). Disjointness from every O5 set on record holds, but the note's figure
  is wrong (repair R-O5R9-7): the O5 verifiers descend from `5999990` with
  hundreds of primes, so the lowest prime on record is about `5990233`
  ([verify_506_x10_o5_far.py](verify_506_x10_o5_far.py)), not `5998481`. All
  of them are still far above `4.2 x 10^6`.
* **The exactness bound.** `n p^2 < 2^53` per word holds (`n = 178` for the
  three recomputed words, `178 * 4199989^2 = 3.14 x 10^15 < 9.01 x 10^15`).
  My trace never accumulates in `float64` (the final contraction is summed as
  `int64`, where `n^2 p^2 < 2^63`).
* **Independent recomputation with my own code and the disjoint prime set
  `[4598203, 4599989]`** (107 primes, 2369 bits): all 400 origin masses of
  `N_02_160`, `N5_02_150_12`, `N_02_168` reconstruct in `[0, 60^400)`, and
  every cell of both tables for these words reproduces at its printed
  precision: `P`, `P_0`, `Psi_0`, `Psi` and its argmin (`161`, `151`, `169`),
  `T_run`, `T_exact`, `u*` (`408`, `4`, `none`), `S_sum`, `Phi`, `Sigma0`,
  `S1`, `p_loc - Sigma0`. The exact values behind the frontier claims:
  `s = 0.02943525...`, `Psi(N_02_160) = 0.02977989 > s`,
  `Psi(N_02_168) = 0.01651278 < s`, `Psi(N5_02_150_12) = 0.04823732`.
* **No `RES'''` member and no above-gate word with `Psi <= s`.** On my words:
  `N5_02_150_12` is above the gate (`P = 0.3368 > 1/3`) with `Psi > s`;
  `N_02_160` is below the gate with `Psi > s`; `N_02_168` is below the gate
  with `Psi < s`. The six other words are read from the table only (below).
* **The summary digits.** `1/3 - P(N_02_160) = 0.019232...` (`0.019233`):
  correct. `Psi(N_02_160) - s = 0.0003446...`: the note prints `+0.000346`,
  which uses `s = 0.029434`; with the correct `s` it is `+0.000345` (repair
  R-O5R9-1). The above-gate factor `0.048237/s = 1.638...` is `1.64`:
  correct. `2L Psi^2` at `N_02_160` is `0.70947...`, not `0.7096` (repair
  R-O5R9-8). `u* = 408` reproduces.
* **What I could afford.** Three words exactly, each with every one of the
  400 origin masses and both tables fully reproduced; the packet's `--full`
  (nine words) was not rerun, and my `--full` (`X6080`) was not delivered.
  The six words not recomputed here are covered by the packet's own `--full`
  run, which I did not reproduce.

### Item 4 - the boundary conventions: PASS with repair R-O5R9-1

* `s = sqrt(ln 2/(2L))`: at `L = 400`, `0.029435 < s < 0.029436` exactly
  (`s = 0.029435250...`); the note writes `0.029434...` (repair R-O5R9-1).
  Every proof uses only `s <= sqrt(ln 2/800) < 0.02944`, which is true.
* `Psi <= s` versus `Psi < s`: `RES'''` is characterised by `Psi <= s`
  (Corollary 2.2), and `RED_exact` by `Psi > 0` and `2L Psi^2 > ln 2`, i.e.
  `Psi > s` when `Psi > 0`. At `Psi = s` exactly the word is in `RES'''` and
  not in `RED_exact`: consistent, and the boundary case belongs to `RES'''`.
* The gate `P > 1/3` is strict in `RES''` (`P <= 1/3` is removed), and
  (I-GATE) covers `P <= 1/3`: at `P = 1/3` exactly the word is gate-covered
  and not in `RES''`. Consistent.
* Hence the search's "no word with `P > 1/3` and `Psi <= s`" is exactly what is
  needed: every `RES'''` member lies in `RES'` with `P > 1/3` and
  `Psi <= s`. (The note states the equivalent pair "no `RES'''` member and no
  word with `P > 1/3` and `Psi <= s`"; the first is the second by Corollary
  2.2, so the two clauses are one statement, not two.)

### Item 5 - scope: PASS

O5 is OPEN in the Status line, Section 0, Section 6, the Honesty list and the
Ledger; no leaf is upgraded; milestone 2 is not claimed complete; no general
lower bound is claimed. The note uses earlier results only in repaired form
(R-O5R5-1, R-R3-1/R-R3-2/R-R3-3, R-O5R4-2/R-O5R4-4, R-W1/R-W2, R-A1--A6,
R-O5V-1, R-O5G-1, R-O5M-2, R-O5N-1--4, R-O5R-1--4, R-O5R6-1, R-O5R7-1--2,
R-O5R8-1--7), and no claim removed by an earlier audit is reintroduced (the
`S1 <= 1 - p_loc` step appears only as the refuted statement, not as a proof
step). Exactly `eps = 1/20`; no new axiom, `sorry` or `admit` (the note has
no Lean). The one internal contradiction I found is the note's own
`X6080 in RED` sentence, repaired as R-O5R9-5; it contradicts no merged
theorem.

### Item 6 - the verifier: PASS with notes

* **Rerun.** `python3 docs/research/verify_506_x10_o5_res9.py` (default, with
  the development cache `O5_RES9_CACHE`): **6009 checks, 0 failed, OK**, in
  about 30 s warm - the delivered count. `--full` (17840 claimed) was not
  rerun; it is about 32 minutes of residue pass on this host and my own
  nine-word run was not affordable either.
* **Word count and prime set are exactly as the note says**: three default
  words (`N_02_154`, `N_02_160`, `N5_02_150_12`), 108 primes in
  `[4198333, 4199989]`, 2377 bits.
* **Mutations tried on copies** (cache on, note and gap map copied alongside):

  | # | mutation | caught | by |
  |---|---|---|---|
  | M1 | note table: `N_02_154` `P` last digit +1 | yes | `[E]` table row |
  | M2 | note prose: "`P > 1/3`" -> "`P >= 1/3`" in the search conclusion | **no** | (Section 0 prose is not pinned) |
  | M3 | verifier `[C]`: good/bad swapped (`!=` -> `==`) | yes | 1120 failures, `[C]` margin pins |
  | M4 | verifier `[D]`: `S_far` range `31` -> `32` | yes | the `Sigma0` consistency check (its own literal `31`) |
  | M5 | verifier `[0]`: `0.02944` -> `0.02943` | yes | `[0]` the `s` bracket |
  | M6 | verifier `[D]`: floor check weakened to `p_loc - Sigma0 - 1` | **no** | (no independent pin of the floor) |
  | M7 | gap map: `ENTRY E23` `LABEL: OPEN` -> `CLOSED` | yes | `[E]` exact `LABEL` parse |

* **Strength and vacuity.** The family table is pinned by exact parsing of
  every cell (not substrings), so M1 is caught; but the cells are compared
  through `float` formatting rather than exact rational intervals (my
  verifier compares exact values at printed precision). The `[C]` re-check
  `x % p == res` is automatic once the CRT used those residues; the
  `min margin = Psi_0 + 2 T_exact` check is internal consistency. The
  `[D]` floor `P_0 >= p_loc - Sigma0` is checked but can be weakened
  undetected (M6), and the Section 0 prose is not pinned at all (M2), so a
  statement-level text change there passes: the textual claims are only as
  strong as `[C]`/`[D]`. The `X6080` `S1`/`Sigma0` display checks do not run in
  default mode.
* My own verifier pins the three words' table rows and the note's aggregate
  sentences exactly, and catches mutations of a table cell, a row name, a
  `Psi` cell, a classification cell and the `E23` label.

### Item 7 - the gap-map update: PASS

The O5 entry's res9 paragraph states exactly what the note proves: the
side-condition branch empty by the audited characterisation, an upper bound
on `T_exact` unable to contradict the second branch, the joint-law floor,
`G'_r >= min(A_m,B_m)` with the necessary condition `min(A_m,B_m) <=
(s-Psi_0)/2` (no withdrawn "in particular"), and the nine-word search with
`N_02_160` as the closest approach at `P = 0.314101 < 1/3`, `Psi = 0.029780`.
It is labelled "unaudited" and no label is upgraded: `ENTRY E23` stays
`LABEL: OPEN` (`NODE: X10' slice (P-sound) at B=L`). I added an
`AUDIT-STATUS` paragraph with the audit verdict.

## 2. Repairs applied

All repairs are to the res9 packet note [x10-o5-res9-506.md](x10-o5-res9-506.md)
unless stated, each with a dated repair note in place.

* **R-O5R9-1** (Section 0 preamble, Section 0(c), Section 5). The display
  `sqrt(ln 2/800) = 0.029434...` is corrected to `0.029435...`
  (`s = 0.02943525...`); the derived `+0.000346` for `Psi(N_02_160) - s` becomes
  `+0.000345` (`0.0003446...`). The `1.64` factor and the proof bound
  `s < 0.02944` are unaffected. The merged res8 note's R-O5R8-7 display
  carries the same one-digit error; it is recorded here and left for a future
  packet.
* **R-O5R9-2** (Section 0(b)). The "in particular
  `sum_{0<|d|<=m(r)} P_d <= s - Psi_0`" is withdrawn: `A_m + B_m` can be
  `2 min(A_m,B_m)`. The proved statement is the displayed
  `min(A_m,B_m) <= (s - Psi_0)/2 <= (s - P + c)/2`.
* **R-O5R9-3** (Lemma 3.1 proof). The case `m < j < len-1-m` is empty for
  every `len`, not "only possible when `len` is even".
* **R-O5R9-4** (Remark 3.2a). `Tau = T_run` is false on the exact family
  (`Tau < T_run` on all three recomputed words), and "the condition holds with
  room" is false wherever `Psi_0 > s`; the condition holds with room on
  `N_02_168` (`Tau <= 0.000071 <= 0.006549 = (s-Psi_0)/2`).
* **R-O5R9-5** (Section 4). `X6080` is in `RES''`, not in `RED`
  (`Phi = -0.180648524 < 0`); `ACA_b40` is in `RED`.
* **R-O5R9-6** (Theorem 2.1 proof). `2 p_loc - 0.5891 - 1/10 = 0.851343...`,
  not `0.851342`.
* **R-O5R9-7** (Section 0(c)). The O5 prime sets on record do not all start at
  or above `5998481`; they descend from `5999990` (to about `5990233` in the
  far verifier). The disjointness conclusion is unchanged.
* **R-O5R9-8** (Section 5, the `u*` bullet). `2L Psi^2 = 0.70947...` at
  `N_02_160`, not `0.7096`.
* **R-O5R9-9** (Theorem 2.3 proof). The emptiness of the first branch uses
  `Psi_0 > 0`; `2L Psi_0^2 <= ln 2` does not follow from `Psi_0 <= s` alone.

## 3. What is not established

Nothing here closes O5 or decides `(DICH)`: `RES'''` emptiness stays open, no
`RES'''` member is known, and `(P-sound)` on the rest of `RES''`,
`(P-complete)` on `U \ E_16`, `B > L` and composition into `X10'` remain open.
The exact search is a finite statement about nine words, six of which this
audit did not recompute, and not a general bound. Route A (`Psi > s` on a
subclass beyond the far-singleton one) is the only remaining closure route,
and the two-sided run bound is a constraint in the opposite direction.

## Ledger

- **Question.** Independent audit of the O5 res9 packet at `98ef3378`: the
  goal-1 route analysis (Route B not a closure route, Route C structurally
  impossible, the joint-law floor versus a `P_0` upper bound), the two-sided
  run bound `G'_r >= min(A_m,B_m)` and the necessary condition on `RES'''`,
  the nine-word exact search, the boundary conventions, scope, the verifier
  and the gap-map update.
- **Result.** Items 1, 5, 7 PASS; items 2, 3, 4 PASS with repairs; item 6
  PASS with notes. Nine repairs R-O5R9-1--R-O5R9-9 applied. Three family
  words reproduce completely with my own code and a disjoint prime set; the
  packet verifier's default rerun is green (6009 checks).
- **Epistemic class.** Audit note with independent exact verification: my own
  code, my own prime set, exact rational decisions, nine narrowed displays or
  proof lines.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; the packet's Section 1 imports at their audited scopes.
- **Evidence.** [verify_506_x10_o5_res9_audit.py](verify_506_x10_o5_res9_audit.py)
  (2649 checks default, 0 failed, `OK`, 107 primes in `[4598203, 4599989]`);
  the packet verifier's default rerun (6009 checks, 0 failed, `OK`); the
  mutation table of item 6.
- **Failed approaches.** Recomputing the whole nine-word family (`--full`):
  the residue pass does not fit the budget on this loaded host; three words
  were recomputed and the rest are table-read. Recovering the exact minimum
  prime of the older O5 sets: the verifiers' sets depend on each packet's
  bit target, so only the bound "above `5.99 x 10^6`" is claimed.
- **Recommended next packet.** Route A: a lower bound on `T_exact` proving
  `Psi > s` on a subclass beyond far-singleton (the necessary condition of
  Corollary 3.2 is the constraint to respect), or a `P_0` upper bound on
  `{1/3 < P <= 0.5891}` strong enough for the plain first branch.
- **Branch and commit.** `research/506-s50-o5res9audit-20261218`, based on
  `origin/research/506-s50-o5res9-20261218` with `origin/optimal-noisy`
  merged; signed commits per `AGENTS.md`, pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5R9-1-R-O5R9-9 (applied on this audit branch); every item passes after the repairs, the route analysis and the two-sided run bound are correct, three family words are independently reproduced with a disjoint prime set, and the universal O5 statement stays OPEN**
