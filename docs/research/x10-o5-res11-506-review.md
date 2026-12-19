# Independent audit of the O5 res11 packet: the no-hit step, the spaced far-hit ceiling, and the three-word exact search (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **independent audit note; the audited packet is
[x10-o5-res11-506.md](x10-o5-res11-506.md) at `12ebc3fc` on
`origin/research/506-s50-o5res11-20261219`. Verdicts are per item below; two
repairs are applied on this audit branch (R-O5R11-1 and R-O5R11-2, both to the
packet note), and an `AUDIT-STATUS` paragraph is added to the O5 entry of the
gap map. The universal O5 statement stays OPEN; O5 stays OPEN; no milestone is
completed.**

Session 50, 2026-12-19, branch `research/506-s50-o5res11audit-20261219`, based
on `origin/research/506-s50-o5res11-20261219` (`12ebc3fc`) with
`origin/optimal-noisy` merged first. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2). Exactly `eps = 1/20`; no other noise rate is considered.

The record this audit builds on, read first on `origin/optimal-noisy` and used
only in its repaired form: [x10-o5-res10-506.md](x10-o5-res10-506.md) with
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
mass, trace, next).

My verifier is
[verify_506_x10_o5_res11_audit.py](verify_506_x10_o5_res11_audit.py), written
for this audit and sharing no code with the packet's: my own Aho-Corasick
construction and state encoding, my own grouped sparse steps, my own
prefix/suffix modular trace (with the wrapped-window block split written out
explicitly; `float64` only as an exact integer carrier under the
`n p^2 < 2^53` bound checked here), my own match-run DP for `f(sigma)`, my own
two-window joint DP for `J(0,sigma)`, my own `F_J` automaton encoding, my own
CRT, and my own prime set (109 primes in `[3498487, 3499999]`, 2370 bits,
disjoint from every other O5 prime set on record - I re-scanned the repository's
O5 verifiers: eleven other sets with tops from `4199999` to `7299997`).
Delivered run: `2611 checks, 0 failed, OK` on all three family words
(`--full`, with the resumable development cache `O5AUDIT_CACHE`, off by
default). Peak memory of my verifier: see the ledger; the default run is one
word, `--full` is the longer run behind the flag.

The packet verifier was also rerun (item 7): `6093 checks, 0 failed, OK` -
the delivered count.

## 1. Item verdicts

### Item 1 - Theorem 2.1, the no-hit step: PASS

Every line is re-derived from the audited imports, and the identity is
additionally checked against exhaustive enumeration of the literal read law
on three toys (`w = 2, L = 5`, `w = 2, L = 6`, `w = 3, L = 8`).

* `Q = P - P_0 = P[N = 1] - P[N = 1, O_0] = P[N = 1, O_0^c]`: on `N = 1` the
  origin is unique, so `{N = 1}` is the disjoint union of the
  `{N = 1, origin d}` and subtracting the `d = 0` term leaves the `O_0^c`
  part. Correct.
* On `{O_0^c}` the event `{N = 1}` is the complement of `{N = 0} u {N >= 2}`
  (the two are disjoint), so
  `Q = P[O_0^c] - P[N = 0] - P[N >= 2, O_0^c]` and
  `P[O_0^c] = 1 - f(0) = 1 - p_loc`. Correct.
* The identity for `P[N = 0]`: `W` is the trace of the no-output product of
  (I-TRA); a word has a closed walk in that product exactly when it has no hit
  origin, and then exactly one (the canonical walk), so `P[N = 0] = W/60^L`.
  Checked exactly on toys (`W/60^L` equals the enumerated no-hit mass) and on
  the family (`P[N = 0] + P[N = 1] <= 1` with the CRT no-hit numerator in
  `[0, 60^L)`).
* The sign: `P[N >= 2, O_0^c] >= 0` gives
  `Q <= 1 - p_loc - P[N = 0]`, and the strict improvement over the merged
  `Q <= 1 - p_loc` is exactly the no-hit mass. Correct.
* The consequences: `Psi_0 = 2P_0 - P - 1/10 = P - 2Q - 1/10 >=
  P - 2(1 - p_loc - P[N=0]) - 1/10`, and `Psi = Psi_0 + 2 T_exact <= s` on
  `RES'''` (I-RES8 Cor. 2.2, I-RES6 Prop. 3.2) gives the first display;
  `T_exact >= 0` the second; the covering
  `RES''' cap {P[N=0] >= z} subseteq {1/3 < P <= c - 2z + s}` follows with
  `P > 1/3` from `RES''`. Correct.

### Item 2 - the `z = 0.06` class: PASS

* The constant: `c - 2(0.06) + s` lies in `(0.468991910281, 0.468991910282)`
  by rigorous rational `ln 2` brackets and exact rational arithmetic (my
  `[0]`), while `c + s` lies in `(0.588991910281, 0.588991910282)`; the band
  shrinks by exactly `0.12`.
* The nonemptiness witness: the exact `P[N = 0]` values are
  `0.061996 / 0.062527 / 0.061436` on the three family words, all `>= 0.06`,
  so the class is nonempty on the exact family as the note says.
* No claim beyond that is made: the class form is the universal statement, and
  the note says no positive universal lower bound on `P[N = 0]` is proved.

### Item 3 - Theorem 2.2, spaced far-hit independence: PASS

* The scope of the product: `H_e` depends only on read letters in
  `[e-15, e+15]` (a hit at origin `e` has window `[e-j, e-j+15]`,
  `j in [0,15]`), `O_0` only on `[-15, 15]`, so for `E subseteq
  {31 <= |e| <= L-31}` with pairwise cyclic distance `>= 31` all these segments
  are pairwise disjoint, and (I-Z) gives independence. Correct.
* `P(O_0 cap bigcap H_e) = p_loc prod f(e)` and
  `P(O_0^c cap bigcap H_e) = (1 - p_loc) prod f(e)`: correct by independence.
* `P_0 <= p_loc prod (1 - f)`: `{N = 1, origin 0} subseteq
  O_0 cap bigcap H_e^c` (a `31`-separated `e` is not `0`). Correct.
* `P <= p_loc prod + 1 - p_loc`: `P = P_0 + Q <= P_0 + 1 - p_loc`
  (I-RES7 Prop. 2.2). Correct.
* The last display: `{>= 2 hits among E} subseteq {N >= 2}` is independent of
  `O_0`, and `P(>= 2 among E)` is the displayed bracket by independence.
  Correct.
* The necessary condition on `RES'''`: `P_0 >= P - (1 - p_loc)` and the third
  display give `prod >= (P - 1 + p_loc)/p_loc`. Correct.

My verifier checks the toy forms exactly by enumeration: at `w = 2`,
`L = 9`, `E = (3, 6)` (spacing `2w - 1 = 3`), both independence displays,
both ceilings and the `>= 2` display.

### Item 4 - the three-word exact search: PASS

Independently recomputed with my own code and the disjoint 109-prime set
`[3498487, 3499999]` (2370 bits against the 2363 needed for `60^400`; every
origin mass of all three words reconstructed, every value certified in
`[0, 60^400)` by the sum bound `sum_d D_d + W < 60^400`):

| word | `P` | `P_0` | `Psi_0` | `Psi` (r) | `T_run` | `T_exact` | `u*` |
|---|---|---|---|---|---|---|---|
| `F_08_151` | `0.334589149571670` | `0.240396578840292` | `+0.046204` | `+0.046365` (152) | `0.000081` | `0.000081` | 5 |
| `F_14_150` | `0.336913971713156` | `0.242537283464208` | `+0.048161` | `+0.048345` (151) | `0.000092` | `0.000092` | 4 |
| `F_02_152` | `0.332131221366616` | `0.238145654269376` | `+0.044160` | `+0.044368` (153) | `0.000104` | `0.000104` | 6 |

Every cell of both packet tables reproduces at its printed precision, as do
the derived quantities of the bounds table:

* `P[N=0] = 0.061996 / 0.062527 / 0.061436`, `|E| = 11`,
  `prod (1-f) = 0.969443 / 0.969443 / 0.969427`,
  `q_new = 0.229697`, `cover(no-hit) = 0.465000 / 0.463939 / 0.466120`,
  `cover(spaced) = 0.588829` for all three;
* `RED_exact` on all three (`Psi > 0` and `2L Psi^2 > ln 2`, with `u*` admissible and
  `u*-1` shown insufficient where `u* > 3`); `RES''` on the two above-gate
  words and not on `F_02_152`; no `RES'''` member;
* no above-gate word with `Psi <= s`: the two above-gate margins are
  `+0.046365` and `+0.048345`, and the below-gate word has `+0.044368 > s`.
* `S_sum = 1.051711747 / 1.044064637 / 1.059906006` and
  `Sigma0 = 0.789411620 / 0.783459027 / 0.795780883` reproduce, with
  `f(0) = p_loc` exact on each word, `p_loc - Sigma0 < 0` and
  `S1 > 1 - p_loc` on all three.

**The prime set.** I recomputed the packet's set from its stated top
`3899999`: 108 primes, minimum `3898417`, maximum `3899989`, product 2365
bits. Disjointness from every O5 set on record holds: the other sets found in
the repository have tops `4199999, 4599999, 5349999, 5999990, 5999993,
6299999, 6499999, 6549999, 6699999, 6799999, 7099999, 7299997`, all above
`3899989` (the nearest is res9/res10's `4199999`).

**What I could afford.** All three words in full - every one of the 400 origin
masses per word, both tables, and the whole `S_sum`/`Sigma0`/spaced-set block -
with my own prime set. The alternative would have been exact big-integer
arithmetic, which the modular trace makes unnecessary under the checked
`n p^2 < 2^53` bound.

### Item 5 - the failed approaches: PASS

* The three failed approaches are confined to Section 7 and the ledger, with
  an explicit "recorded so that a later packet does not retry" for the
  Kounias-Hunter tree bound. No proof line uses any of them.
* The plain tree bound is only asserted to be negative, with the exact values
  `S_sum = 1.051711747 > 1` and `max f < 0.009` quoted as the reason; `S_sum`
  reproduces in my `[D]`, and `max f < 0.009` is consistent with my exact `f`
  profile (the largest far value on these words is of order `10^-3`).
* The spaced ceiling is presented as a proved but weak bound (Section 0(a)):
  that is what the exact product `0.969443` shows, and the note does not claim
  it bites.
* "No universal lower bound on `P[N = 0]` is proved" is stated in Remark 2.1a,
  Section 6 and Section 7 - correctly, since the no-hit step is
  word-dependent.
* The float screen of Section 4 is labelled "evidence only, not a proof line"
  and Section 10 repeats it; no exact claim uses it.

### Item 6 - scope: PASS

O5 is `OPEN` in the Status line, Section 0, Section 6, the Honesty list and
the Ledger; `RES'''` emptiness is neither proved nor refuted; no leaf is
upgraded; milestone 2 is not claimed complete; no general lower bound is
claimed. Exactly `eps = 1/20` throughout, no other noise rate. The merged
record is used only in repaired form: `s = 0.029435250...` (R-O5R9-1), the
Corollary 3.2 condition only in its first display, `Q` (not `S1`) as the
located step (R-O5R7-2, R-O5R8-2), `X6080` in `RES''` (R-O5R9-5), no
`Tau = T_run`, no `sum P_d <= s - Psi_0`. `S1 <= 1 - p_loc` appears only as
the refuted statement, never as a proof step. No merged theorem is
contradicted: the no-hit step is a strengthening of `Q <= 1 - p_loc`, and
the spaced ceiling is new. No Lean, so no new axiom, `sorry` or `admit`.

### Item 7 - the verifier: PASS with notes

* **Rerun.** `python3 docs/research/verify_506_x10_o5_res11.py`:
  **6093 checks, 0 failed, OK**, the delivered count. The run needed the
  verifier's documented resumable cache `O5_RES11_CACHE` (off by default,
  re-validated by fresh spot residues): on this shared host the uncached run
  was killed from outside several times, exactly as the earlier O5 records
  report for their cold runs; the cache changed no decision. The residue pass
  is `327` prime-word residues at `2.5-4 s` each with two workers, i.e. about
  `11` minutes cold, under the `20`-minute bound; my cached reruns took
  `1-6` minutes including every other block, depending on host load.
* **Memory.** Measured maximum resident of the full rerun: `335844 kB`
  (about `328 MiB`); the note's `331 MB` is the same figure up to the MB/MiB
  convention and host variation.
* **After the repairs.** The rerun is repeated on the repaired note:
  `6093 checks, 0 failed, OK` again (the repairs change no pinned value).
* **Prime set and modulus.** 108 primes in `[3898417, 3899989]`, product 2365
  bits - reproduced with my own primality test.
* **Mutations tried on copies** (the verifier, the note and the gap map copied
  to a scratch directory, the cache reused):

  | # | mutation | caught | by |
  |---|---|---|---|
  | M1 | note main table: `F_08_151` `P` last digit `+1` | yes | `[E]` main-table cell pin (`6093 checks, 1 failed`) |
  | M2 | gap map: `ENTRY E23` `LABEL: OPEN` -> `CLOSED` | yes | `[E]` exact `LABEL`/`NODE` parse (`[FAIL] ... E23 LABEL: CLOSED`) |
  | M3 | note prose: "no above-gate word with `Psi <= s`" -> "some above-gate word with `Psi <= s`" | **no** | (statement-level prose is not pinned: `6093 checks, 0 failed, OK`) |

* **Strength and vacuity.** Not vacuous overall: the tables are pinned cell by
  cell, the E23 label exactly, and real mutations are killed. The survivor M3
  is a genuine weakness: the Section 0 prose is unpinned, so its statement-level
  content is only as strong as the tables and `[C]`/`[D]`. Single values are
  pinned by exact parsing, not substring tests: table cells are matched by a
  full-row split and compared numerically at printed precision (`dec_ok`),
  the E23 label is an exact `^LABEL:`/`^NODE:` parse, and the gap-map decimals
  are compared as a whole list. Some of these pins are consistency pins
  against hard-coded literals rather than against exact values (the `s`
  token, the gap-map decimal list), and the `[C]` re-check `x % p == res` is
  automatic once the CRT used those residues; the independent evidence for
  the masses is the disjoint prime set and the range/sum certification. As in
  the res9/res10 audits, a weakening of the `[D]` located floor would not be
  caught.
* **Files.** The verifier reads only the note and the gap map from its own
  directory, both in the repository; it has no dependency on files absent from
  the repository.

### Item 8 - the gap-map update: PASS

The res11 paragraph states exactly what the note proves (the no-hit step with
its class covering and both constants, the spaced independence with both
ceilings and the necessary condition, the three-word search with its margins
and no-hit band and the weak spaced covering) with every decimal at my exact
value, is labelled "unaudited", and upgrades no label: `ENTRY E23` stays
`LABEL: OPEN` with `NODE: X10' slice (P-sound) at B=L`. The branch's gap-map
diff adds only this paragraph. I added an `AUDIT-STATUS` paragraph with the
audit verdict.

## 2. Repairs applied

Both repairs are narrowing displays in [x10-o5-res11-506.md](x10-o5-res11-506.md),
each with a dated repair note in place; no mathematical claim of the packet
changes, and no pinned value changes.

* **R-O5R11-1** (Section 5, "What the exact values decide", the no-hit
  bullet). The sentence "exact `P[N = 0]` is between `0.061436` and `0.062527`,
  so `Q <= 0.167252`" draws a uniform bound from the wrong end of the range:
  `Q <= 1 - p_loc - P[N = 0]` and the range give `Q <= 0.168342`, while
  `0.167252 = 1 - p_loc - 0.062527` holds only for the word with the largest
  `P[N = 0]`. Narrowed to both true statements: `Q <= 0.167252` for that word
  and `Q <= 0.168342` from the range alone (the largest exact `Q` is
  `0.094377`).
* **R-O5R11-2** (Section 0(b) and Section 5). The sentences "the margin line
  `Psi = s` is again crossed only below the gate" (twice) are not established
  by the family: all three exact words have `Psi > s` (`+0.046365`,
  `+0.048345`, `+0.044368`), so no crossing is exhibited at all and the
  location of a crossing is a screen-level statement. Narrowed to what the
  exact values show: no word of the family has `Psi <= s`, and the below-gate
  word is covered by the gate.

## 3. What is not established

Nothing here closes O5 or decides `(DICH)`: `RES'''` emptiness stays open, the
band `{1/3 < P <= c+s}` has no `Psi > s` proof (`Theorem 2.1` needs a positive
uniform lower bound on `P[N = 0]`, and the spaced product stays at `0.969443`
on the family), and `(P-sound)` on `RES''` beyond the certified classes,
`(P-complete)` on `U \ E_16`, `B > L` and composition into `X10'` remain
open. The three-word search is a finite statement and not a general bound.

## Ledger

- **Question.** Independent audit of the O5 res11 packet at `12ebc3fc`: the
  no-hit step `Q <= 1 - p_loc - P[N=0]` and its class covering, the `z = 0.06`
  band and its nonemptiness witness, the spaced far-hit independence with its
  ceilings and necessary condition, the three-word exact search with its prime
  set and crossings, the failed approaches, scope, the verifier, and the
  gap-map update.
- **Result.** Items 1-6 PASS, item 7 PASS with notes, item 8 PASS. Two
  repairs R-O5R11-1--R-O5R11-2 applied. All three family rows and both
  bounds-table columns reproduce exactly with my own code and the disjoint
  prime set `[3498487, 3499999]`; Theorems 2.1 and 2.2 are re-derived and
  toy-checked by exhaustive enumeration; the packet verifier's 6093 checks
  rerun green.
- **Epistemic class.** Audit note with independent exact verification: my own
  code, my own prime set, exact rational decisions, two narrowed displays.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; the packet's Section 1 imports at their audited
  scopes.
- **Evidence.** [verify_506_x10_o5_res11_audit.py](verify_506_x10_o5_res11_audit.py)
  (2611 checks, 0 failed, `OK` on all three words; 109 primes in
  `[3498487, 3499999]`, 2370 bits, peak `201752 kB`); the packet verifier's
  rerun (6093 checks, 0 failed, `OK` before and after the repairs, peak
  `335844 kB`); the mutation table of item 7.
- **Failed approaches.** A single uncached run of either verifier on this
  shared host: killed from outside (the cgroup OOM counter does not move for
  my process), so the documented resumable caches were used with no decision
  changed.
- **Recommended next packet.** The same as the packet's: the remaining
  universal statement is `Psi > s` on `{1/3 < P <= c+s}`. Theorem 2.1 reduces
  it to a uniform lower bound on the no-hit mass `P[N = 0]` (or on
  `P[N >= 2, O_0^c]`) at the band, or a `T_exact` lower bound above
  `(s - Psi_0)/2`.
- **Branch and commit.** `research/506-s50-o5res11audit-20261219`, based on
  `origin/research/506-s50-o5res11-20261219` (`12ebc3fc`) with
  `origin/optimal-noisy` merged; signed commits per `AGENTS.md`, pushed to
  `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5R11-1-R-O5R11-2 (applied on this audit branch); every packet item passes after the repairs, all three family rows are independently reproduced with a disjoint prime set, the two new theorems are re-derived, and the universal O5 statement stays OPEN**
