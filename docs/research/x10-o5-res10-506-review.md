# Independent audit of the O5 res10 packet: the sharpened covering `RES''' <= {1/3 < P <= c+s}`, the four-floor union, the refuted Route-B bound, and the three-word exact search (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **independent audit note; the audited packet is
[x10-o5-res10-506.md](x10-o5-res10-506.md) at `d47196da` on
`origin/research/506-s50-o5res10fix-20261219`. Verdicts are per item below;
three repairs are applied on this audit branch, R-O5R10-1 and R-O5R10-2 to the
packet note and R-O5R10-3 to its gap-map paragraph. The universal O5 statement
stays OPEN; O5 stays OPEN; no milestone is completed.**

Session 50, 2026-12-19, branch `research/506-s50-o5res10fixaudit-20261219`,
based on `origin/research/506-s50-o5res10fix-20261219` (`d47196da`) with
`origin/optimal-noisy` merged first. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2). Exactly `eps = 1/20`; no other noise rate is considered.

The record this audit builds on, read first on `origin/optimal-noisy` and used
only in its repaired form: [x10-o5-res9-506.md](x10-o5-res9-506.md) with
[x10-o5-res9-506-review.md](x10-o5-res9-506-review.md) (R-O5R9-1--R-O5R9-9),
[x10-o5-res8-506.md](x10-o5-res8-506.md) with
[x10-o5-res8-506-review.md](x10-o5-res8-506-review.md) (R-O5R8-1--R-O5R8-7),
[x10-o5-res7-506.md](x10-o5-res7-506.md) with
[x10-o5-res7-506-review.md](x10-o5-res7-506-review.md) (R-O5R7-1--R-O5R7-2),
[x10-o5-res6-506.md](x10-o5-res6-506.md) with
[x10-o5-res6-506-review.md](x10-o5-res6-506-review.md) (R-O5R6-1), and the
earlier O5 notes and reviews they cite (res5, res4, res3, res2, res, wit,
vote, trace, next).

My verifier is
[verify_506_x10_o5_res10_audit.py](verify_506_x10_o5_res10_audit.py), written
for this audit and sharing no code with the packet's: my own Aho-Corasick
construction, my own dense integer step matrices and exhaustive enumeration of
the literal read law for the toys, my own prefix/suffix modular trace (`float64`
only as an exact integer carrier, under the `n p^2 < 2^53` bound checked here),
my own prime set (106 primes in `[5348263, 5349997]`, disjoint from every other
O5 prime set on record), my own CRT, my own 31-window hit DP and two-window
joint DP, and my own `F_J` automaton. Delivered runs: `1354 checks, 0 failed,
OK` (default, `F_02_151`) and `3783 checks, 0 failed, OK` (`--full`, all three
words). Peak memory `261.2 MB`. A cold default run is about nine minutes at the
measured `4.5 s` per prime on this host; the delivered runs used the resumable
development cache `O5R10A_CACHE` because this shared host repeatedly kills
longer processes from outside (the cgroup OOM counter does not move; the res7 record
reports the same for its cold runs).

The packet verifier was also rerun (item 7): `6051 checks, 0 failed, OK`,
`252.9 MB` peak, 43 s with its development cache.

## 1. Item verdicts

### Item 1 - the sharpened covering and the closed high-`P` range: PASS

Every step is re-derived.

* `Psi = Psi_0 + 2 T_exact >= Psi_0`: `T_exact = min_{|r| >= 16} G'_r` and
  each `G'_r = sum_{d in Good(r)} P_d` is a sum of located masses `P_d >= 0`
  ((I-RES6) Proposition 3.2). Correct.
* `Psi_0 = 2P_0 - P - 1/10 = P - 2Q - 1/10`, `Q = P - P_0`, and
  `Q <= 1 - p_loc` is the repaired step R-O5R7-2 (res7 Proposition 2.2,
  audited), not the refuted `S1` form. Hence
  `Psi_0 >= P - 2(1 - p_loc) - 1/10 = P - c`, `c = 2 - 2 p_loc + 1/10`.
* On `RES'''`: `Psi_0 <= Psi <= s` ((I-RES8) Corollary 2.3) and `P > 1/3`
  ((I-RES8) Corollary 2.2), so `P <= c + s`. Correct, and it is exactly what
  the res9 Corollary 3.2 necessary condition forces (`min(A_m,B_m) <=
  (s - Psi_0)/2` with `A_m, B_m >= 0` gives `Psi_0 <= s`).
* On `{P > c + s}`: `Psi >= P - c > s > 0`, so `2L Psi^2 > 2L s^2 = ln 2`,
  and (I-RES8) Theorem 2.1 gives `RED_exact`; (I-NEXT-U) at `X = Psi` gives a
  finite `u >= 3` satisfying the union condition, and (I-VOTE) gives the slice
  with `C_0 <= 6 x 10^8`. Correct.

The constants are checked as rigorous intervals in my `[0]`, with rational
atanh-series log brackets and bisected square-root brackets:
`p_loc = 2019089894973348173767/2621440000000000000000 = (19/20)^16 (7/4) =
16 q^16 - 15 q^17 = 0.770221670140...` (all three forms agree exactly),
`c in (0.559556659718820, 0.559556659718821)`,
`s = sqrt(ln 2/(2L)) <= sqrt(ln 2/800) in (0.029435250, 0.029435251)`
(the lower end from the *lower* `ln 2` bound), and
`c + s in (0.588991910281, 0.588991910282)`, hence `c + s < 0.5891` with
`0.5891 - (c + s) in (0.000108089718, 0.000108089719)` and `0.5889`
insufficient. The covering is a genuine improvement of the merged
`{P <= 0.5891}` (res7 Theorem 2.3), not a contradiction of it.

### Item 2 - the four-floor union: PASS

Each floor is re-derived from an audited import and is valid for every
`S in SING`:

* `P - c`: from `Q <= 1 - p_loc` (R-O5R7-2), as in item 1;
* `Phi`: the joint-law identity `2P_0 - P - 1/10 = Phi + E[(N - 2 1_{O_0})
  1_{N >= 2}] >= Phi` ((I-RES5) Theorem 2.1, audited; re-derived in res6);
* `2(p_loc - Sigma0) - P - 1/10`: from `P_0 >= p_loc - Sigma0`
  ((I-NEXT-P0), (I-RES6) Proposition 2.1(1)), a union bound over the other hit
  of `O_0 cap {N >= 2}`;
* `P - 2 S1 - 1/10`: from `P_0 >= P - S1` ((I-RES6) Proposition 2.1(2)).

All four are lower bounds for `Psi_0`, hence for `Psi`, so their maximum is
too, and on `RES'''` each is at most `Psi_0 <= s`. My `[D]` checks
`Psi_0 >= max{...}` and `Psi >= max{...}` exactly on all three words. On
`F_02_151` the maximum is `P - c = -0.225105427...` as the note says (the
other three are `-0.381958...`, `-0.473668...`, `-0.290248...`), and the note's
Section 3 display of all four values parses exactly against mine.

### Item 3 - the refuted Route-B bound: PASS

Independently recomputed (my own trace, my own disjoint prime set):
`P = 0.334451232718896`, `P_0 = 0.240265743231997`,
`(P + 1/10)/2 = 0.217225616359448`, so `P_0 - (P + 1/10)/2 =
0.023040127... > 0` (my exact bracket is `(0.023040126, 0.023040127)`), and
`Psi_0 = 2P_0 - P - 1/10 = +0.046080254 > 0`. The bound
`P_0 <= (P + 1/10)/2` is therefore **false** at `F_02_151`, which lies on the
band (`P = 0.3344... <= 0.5891`); no upper bound `P_0 <= f(P)` with
`f(P) <= (P + 1/10)/2` can hold there.

That Route B cannot close O5 anyway is (I-RES9) Theorem 2.3 (audited, with
its sign repair R-O5R9-9): on `RES'''` the first branch in side-condition
form is already empty by the exact characterisation, and emptying the plain
first branch would leave `{P > 1/3, Psi <= s}`, on which the task is
`Psi > s`. The note's conclusion is correctly scoped.

### Item 4 - the three-word exact search: PASS

Independently recomputed with my own code and the disjoint 106-prime set
`[5348263, 5349997]` (2370 bits against the 2363 needed for `60^400`; every
origin mass of all three words reconstructed, every value certified in
`[0, 60^400)` by the sum bound `sum_d D_d < 60^400`):

| word | `P` | `P_0` | `Psi_0` | `Psi` (r) | `T_run` | `T_exact` | `u*` |
|---|---|---|---|---|---|---|---|
| `F_02_151` | `0.334451232718896` | `0.240265743231997` | `+0.046080254` | `+0.046289941` (152) | `0.000104844` | `0.000104844` | 5 |
| `F_02_160` | `0.314100731893329` | `0.221844729150027` | `+0.029588726` | `+0.029779887` (161) | `0.000095580` | `0.000095580` | 408 |
| `F_02_161` | `0.311911901077686` | `0.219887185992355` | `+0.027862471` | `+0.028051674` (162) | `0.000094602` | `0.000094602` | none |

Every cell of the packet's Section 5 tables reproduces at its printed
precision, including `S_sum`, `Phi`, `Sigma0`, `S1`, `p_loc - Sigma0`, the
`RED`/`RES''`/`RED_exact`/`RES'''` decisions and the minimal `u*` (checked
with `u*-1` insufficient where `u* > 3`). `T_run = T_exact` on all three (the
run form is not strict on these words).

* **Prime set.** The packet's 108 primes in `[4198333, 4199989]` are exactly
  res9's set (I recomputed both products: 108 primes, 2377 bits each, the
  same list), and they are disjoint from every other O5 prime set on record:
  the complete list of O5 prime-set sources is far/trace `5999990`, gate
  audit `4999999` and `5999999`, res4 `6999997`, res4 audit `7599989` and
  `999983`, res5 `7299997`, res5 audit `5999993`, res6 `6499999`, res6 audit
  `6549999`, res7 `6799999`, res7 audit `7099999`, res8 `6699999`, res9
  audit `4599999`, wit `5999990`, wit audit `6999999`, plus this audit's
  `5349999`; none has a prime in `[4198333, 4199989]`.
* **No `RES'''` member.** Only `F_02_151` is above the gate, and it is
  `RED_exact` (`Psi > s` and `2L Psi^2 > ln 2`); `F_02_160` and `F_02_161`
  have `P < 1/3`, so they are not in `RES''`.
* **No above-gate word with `Psi <= s`.** `F_02_151` has
  `Psi = +0.046289941 > s = 0.029435250...` (my `[D]` checks
  `Psi^2 > ln 2/800` against the upper `ln 2` bound).
* **The gate.** `P(F_02_151) = 0.334451 > 1/3 > 0.314101 = P(F_02_160)`, so
  `P = 1/3` is crossed between the two.
* **The margin line.** `Psi(F_02_160) = +0.029779887 > s > +0.028051674 =
  Psi(F_02_161)`, both below the gate (where (I-GATE) covers them), so
  `Psi = s` is crossed between them.
* **What I could afford.** All three words in full, each with all 400 origin
  masses, and the whole `S_sum`/`Sigma0` block; the alternative was exact
  big-integer arithmetic, not needed since the modular trace is exact under
  the checked bound.

`F_02_151` is res7's `V_02_151` and `F_02_160` is res9's `N_02_160`, so those
rows are consistency checks with the merged record as the note says, while
`F_02_161` is new; my set is disjoint from res7's and res9's audit set, so
even the consistency rows are computed independently here. The note's claim
that `F_02_151` is the above-gate word with the smallest exact margin on
record is consistent with every exact O5 table I scanned: the next smallest
above-gate margins are `+0.048235` (res6 `W_02`), `+0.048237` (res9
`N5_02_150_12`) and `+0.048` (res4 `W_C`), while the smaller margins such as
res9's `+0.038735` and `+0.044475` sit below the gate.

### Item 5 - the threshold claims: PASS

* On `F_02_151` the threshold `(P + 1/10 + s)/2` lies in
  `(0.231943, 0.231944)` (my exact bracket; the note's `P_0 > 0.231943` is
  the correct form).
* The exact `P_0 = 0.240265743...` is above it by `0.008322...`.
* The best located floor is `max(p_loc - Sigma0, P - S1) =
  max(-0.019608452, 0.072101385) = 0.072101385...`, i.e. `0.072101`, and it
  is `0.159841...` below the threshold (`threshold - (P - S1) in
  (0.159841, 0.159842)`).
* To close: a Route-A proof on the band needs either a `P_0` lower bound
  above `(P + 1/10 + s)/2` - the located floors are `0.16` to `0.25` short -
  or a `T_exact` lower bound above `(s - Psi_0)/2` (equivalently
  `Psi > s`). On `F_02_151` itself `Psi > s` already holds, so the word is
  not the obstruction; the threshold display shows how far the located route
  is from proving it in general.

### Item 6 - scope: PASS

O5 is `OPEN` in the Status line, Section 0, Section 6, Section 0(e), the
Honesty list and the Ledger; no leaf is upgraded; milestone 2 is not claimed
complete; no general lower bound is claimed. Exactly `eps = 1/20` throughout,
and no other noise rate appears. No Lean, so no new axiom, `sorry` or `admit`.

The note uses the merged record only in repaired form: the `s` display is
`0.029435250...` (R-O5R9-1), the Corollary 3.2 condition is the first display
only (R-O5R9-2), `Tau = T_run` is not used (R-O5R9-4), `X6080 in RES''` is not
contradicted (R-O5R9-5), `2L Psi^2 = 0.70947` (R-O5R9-8), and Theorem 2.3 is
cited with the `Psi_0 > 0` sign case (R-O5R9-9). `S1 <= 1 - p_loc` appears only
as the refuted statement (Section 5), never as a proof step; the res8
`RED_exact` form is the `Psi` one (R-O5R8-1); and `Q` is the located step
(R-O5R7-2, R-O5R8-2). No claim removed by an earlier audit is reintroduced,
and no merged theorem is contradicted - the covering is a strict subset of
res7's band. The only inaccuracies I found are the two wording points
repaired below.

### Item 7 - the verifier: PASS with notes

* **Rerun.** `python3 docs/research/verify_506_x10_o5_res10.py` (with its
  development cache `O5_RES10_CACHE` and `O5_RES10_CHUNK` to survive the
  external kills): **6051 checks, 0 failed, OK**, peak `252.9 MB` (the note's
  `249.7 MB` figure is not reproduced to the last digit; both are a few
  hundred MB, the conclusion is unchanged), 43 s warm. The cold residue pass
  is the cost and was delivered in chunks.
* **Default word count and prime set exactly as the note says**: the three
  words of Definition 4.1, 108 primes in `[4198333, 4199989]`, 2377 bits.
* **Mutations tried on copies** (note, gap map and verifier copied to a
  scratch directory, the cache reused so each run is about 45 s):

  | # | mutation | caught | by |
  |---|---|---|---|
  | M1 | note prose: `F_02_151` `P` last digit +1 | yes | `[E]` P5 (the prose pin) |
  | M2 | verifier `[C]`: good/bad swapped (`!=` -> `==`) | yes | `[A]` margin decomposition and `[C]` margins |
  | M3 | gap map: `ENTRY E23` `LABEL: OPEN` -> `CLOSED` | yes | `[E]` exact `ENTRY`/`LABEL` parse |
  | M4 | verifier `[D]`: floor check weakened `P_0 >= p_loc - Sigma0 - 1` | **no** | (no independent pin of the floor) |
  | M5 | note prose: "The other two are below the gate" -> "at or below the gate" | **no** | (Section 0 prose is not pinned) |
  | M6 | prime set top changed | not run | (a changed set invalidates the cache; the cold run is not affordable on this host) |

* **Strength and vacuity.** Not vacuous overall: real mutations are killed,
  including a statement-level one (the label). The two survivors are
  weaknesses, not errors: the located floor is checked but not pinned
  independently (M4), and the Section 0 prose is unpinned (M5), so textual
  claims there are only as strong as the `[C]`/`[D]` values. Single values
  are pinned by exact parsing, not substring matching: table rows are matched
  by their name cell and every cell compared numerically with the exact value
  at its printed precision (`dec_ok`), prose values are extracted by exact
  regex tokens, and the O5 label is an exact `ENTRY E23`/`LABEL` parse. As in
  the earlier O5 packets, the `[C]` re-check `x % p == res` is automatic once
  the CRT used those residues; the independent evidence for the masses is the
  disjoint prime set and the range/sum certification.

### Item 8 - the gap-map update: PASS with repair R-O5R10-3

The O5 entry's res10 paragraph states exactly what the note proves (the
covering `Psi >= Psi_0 >= P - c`, `c+s <= 0.588991910282...`, the comparison
with res7's `0.5891`, the slice on `P > c+s`, the four floors, the Route-B
refutation, the three-word search with the gate and margin crossings) with
every decimal at my exact value. It is labelled "unaudited" and upgrades no
label: `ENTRY E23` stays `LABEL: OPEN` with `NODE: X10' slice (P-sound) at
B=L`.

One repair, R-O5R10-3: the paragraph said the 108-prime CRT is "disjoint from
every other O5 set on record" while the set is res9's - true only with "other"
read as excluding res9. It now says "the same 108 primes as res9's, hence
disjoint from every other O5 set on record". I also added an `AUDIT-STATUS`
paragraph with the audit verdict.

## 2. Repairs applied

All repairs are narrowing displays or wording; no mathematical claim changes.

* **R-O5R10-1** ([x10-o5-res10-506.md](x10-o5-res10-506.md), preamble). "the
  O5 prime sets on record all lie above `5.9 x 10^6`" is narrowed to "the
  earlier O5 prime sets on record": this packet's own set is res9's
  `[4198333, 4199989]` at `4.2 x 10^6`. The repaired R-O5R9-7 content is
  unchanged. Dated repair note in place.
* **R-O5R10-2** ([x10-o5-res10-506.md](x10-o5-res10-506.md), Section 3).
  "or, equivalently, a `T_exact` lower bound" is narrowed to "alternatively":
  a better `P_0` bound and a `T_exact` lower bound are two different
  sufficient routes to `Psi > s`, not equivalent statements. Dated repair
  note in place.
* **R-O5R10-3** ([m2-gap-map-506.md](m2-gap-map-506.md), O5 res10 paragraph).
  The prime-set sentence is clarified as above (the set is res9's).

## 3. What is not established

Nothing here closes O5 or decides `(DICH)`: `RES'''` emptiness stays open, the
band `{1/3 < P <= c+s}` has no `Psi > s` proof, `(P-sound)` on `RES''` beyond
the certified classes, `(P-complete)` on `U \ E_16`, `B > L` and composition
into `X10'` remain open. The three-word search is a finite statement and not a
general bound. `F_02_151` is a single word; its `Psi > s` does not extend.

## Ledger

- **Question.** Independent audit of the O5 res10 packet at `d47196da`: the
  sharpened covering `RES''' <= {1/3 < P <= c+s}` and the high-`P` slice, the
  four-floor union, the refuted Route-B bound `P_0 <= (P + 1/10)/2`, the
  three-word exact search with its prime set and crossings, the threshold
  displays, scope, the verifier, and the gap-map update.
- **Result.** Items 1-5 PASS, item 6 PASS, item 7 PASS with notes, item 8
  PASS with R-O5R10-3. Three repairs R-O5R10-1--R-O5R10-3 applied. All three
  family rows reproduce completely with my own code and the disjoint prime
  set `[5348263, 5349997]`; the covering, the floors and the Route-B
  refutation are re-derived exactly; the packet verifier's 6051 checks rerun
  green.
- **Epistemic class.** Audit note with independent exact verification: my own
  code, my own prime set, exact rational decisions, three narrowed displays.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; the packet's Section 1 imports at their audited
  scopes.
- **Evidence.** [verify_506_x10_o5_res10_audit.py](verify_506_x10_o5_res10_audit.py)
  (1354 checks default, 3783 with `--full`, 0 failed, `OK`; 106 primes in
  `[5348263, 5349997]`, 2370 bits; 261.2 MB peak); the packet verifier's
  rerun (6051 checks, 0 failed, `OK`, 252.9 MB); the mutation table above.
- **Failed approaches.** A single cold run of either verifier: killed
  repeatedly from outside on this shared host (the OOM counter does not
  move); the resumable caches and chunked residue passes were used instead,
  with all decisions unchanged. A prime-set mutation of the packet verifier:
  it invalidates the cache and needs a cold run, so it was not executed.
- **Recommended next packet.** The same as the packet's: a proof of `Psi > s`
  on the band `{1/3 < P <= c+s}`, via a `P_0` lower bound stronger than
  `P - c` (a `Q` bound below `1 - p_loc`) or a `T_exact` lower bound above
  `(s - Psi_0)/2`, respecting the res9 Corollary 3.2 constraint.
- **Branch and commit.** `research/506-s50-o5res10fixaudit-20261219`, based
  on `origin/research/506-s50-o5res10fix-20261219` (`d47196da`) with
  `origin/optimal-noisy` merged; signed commits per `AGENTS.md`, pushed to
  `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5R10-1-R-O5R10-3 (applied on this audit branch); every item passes after the repairs, all three family rows are independently reproduced with a disjoint prime set, the covering, the floor union and the Route-B refutation are correct, and the universal O5 statement stays OPEN**
