# Independent audit of the O5 res7 packet: the joint-law ceiling, the repaired located step, the sharpened covering and the twelve-word exact search (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **independent audit note; the audited packet is
[x10-o5-res7-506.md](x10-o5-res7-506.md) at `097ed87a` on
`origin/research/506-s50-o5res7-20261218`. Verdicts are per item below; two
repairs are applied on this audit branch, R-O5R7-1 to the res7 note and
R-O5R7-2 to the merged res6 note's Corollary 2.2 display. The universal O5
statement stays OPEN; O5 stays OPEN; no milestone is completed.**

Session 50, 2026-12-18, branch `research/506-s50-o5res7audit-20261218`, based
on `origin/research/506-s50-o5res7-20261218` with `origin/optimal-noisy`
merged first. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2). Exactly `eps = 1/20`; no other noise rate is
considered.

My verifier is [verify_506_x10_o5_res7_audit.py](verify_506_x10_o5_res7_audit.py):
my own Aho-Corasick construction, my own step application, my own
prefix/suffix factorisation, my own CRT, my own prime set (108 primes in
`[7098293, 7099991]`, disjoint from the packet's `[6798413, 6799999]`, from
the res6 set `[6498343, 6499991]`, the res6 audit set `[6548299, 6549979]`,
the res5 set `[7298209, 7299961]`, the res4 set `[6998357, 6999997]` and every
earlier O5 set below `6 x 10^6`), my own 31-window hit DP and my own `F_J` DP.
Delivered runs: `2159 checks, 0 failed, OK` (default, five above-gate words)
and `5057 checks, 0 failed, OK` (`--full`, all twelve words). Peak memory
about 263 MB per process; the default run takes about 43 s and the full run
about 130 s with a warm development cache, and a cold default run is about
6 minutes of residue pass on this host (measured `1.36 s` per residue on two
processes over a 25-prime chunk). Every row of the packet's Section 4 table
reproduces to every printed digit.

## 1. Item verdicts

### Item 1 - the joint-law ceiling: PASS

The tuple `(P, P_0, S_sum, Sigma0) = (2/5, 1/4, 7/10, 11/20)`, `S1 = 3/20`,
is checked exactly in my `[0]` against every bound the note lists:

* `P_0 >= p_loc - Sigma0`: `1/4 >= p_loc - 11/20 = -0.0202...`;
* `P_0 >= P - S1`: `1/4 >= 1/4` (equality);
* `P <= p_loc + S1`: `2/5 <= 0.9202...`;
* `2 P_0 - P >= p_loc - S_sum`: `1/10 >= p_loc - 7/10 = 0.0702...`;
* `0 <= P_0 <= min(P, p_loc)`: `0 <= 1/4 <= 2/5`;
* `S_sum = Sigma0 + S1`: `7/10 = 11/20 + 3/20`;
* `S1 <= 1 - p_loc`: `3/20 = 0.15 <= 0.22977...`;
* `P > 1/3` and `Psi_0 = 2 P_0 - P - 1/10 = 0`;
* the joint-law inequality `2 P_0 - P - 1/10 >= Phi` with
  `Phi = p_loc - S_sum - 1/10 = p_loc - 4/5 = -0.029778... < 0`
  (`p_loc < 4/5` is exact).

I also checked `Q = P - P_0 = 3/20 <= 1 - p_loc` on the tuple, which is the
repaired located step of item 2; the tuple satisfies it too. The conclusion
follows: a chain of these inequalities that proved `Psi_0 > 0` on
`{P > 1/3}` would prove it for the tuple (which satisfies all of them and has
`P = 2/5 > 1/3`), but the tuple has `Psi_0 = 0`. So no chain of them proves
`Psi_0 > 0` on `{P > 1/3}`. The note correctly says the tuple is not claimed
to be realized by a word. (The tuple's joint-law slack is
`Psi_0 - Phi = 4/5 - p_loc = 0.029778...`, nonnegative as required.)

One wording point, no repair needed: `S1 <= 1 - p_loc` is listed as a
property of the tuple and is true, but it is not an established universal
bound (item 2); the ceiling conclusion is unaffected because the tuple also
satisfies the repaired `Q <= 1 - p_loc`.

### Item 2 - the repair of the res6 display: PASS with repair R-O5R7-2

**The new proof of `Q = P - P_0 <= 1 - p_loc`, line by line.**
`P - P_0 = P[N = 1] - P[N = 1, origin 0] = sum_{sigma != 0} P[N = 1, origin
sigma]` uses that on `N = 1` the hit origin is unique, so `{N = 1}` is the
disjoint union of the `{N = 1, origin sigma}`. For `sigma != 0`, the event
`{N = 1, origin sigma}` is contained in `{origin sigma is hit} cap {0 is not
hit}`: the unique hit origin is `sigma`, and `0 != sigma` is then not hit.
Each such event is contained in `{0 is not hit}`, so
`Q <= P[0 is not hit] = 1 - p_loc` (`p_loc = f(0) = P[hit at 0]`). Correct,
and it is the inequality that the chain actually needs.

**Every use of `S1 <= 1 - p_loc` in the merged record.**

1. [x10-o5-res6-506.md](x10-o5-res6-506.md) Corollary 2.2(a) proof: the only
   merged conclusion that uses it. The conclusion `{P > c} subseteq RED_pos`
   (hence `2P_0 > P + 1/10` there) still holds with `Q <= 1 - p_loc`: the
   chain `P_0 >= P - Q >= P - (1 - p_loc)` gives the same
   `Psi_0 >= P - c`. I have applied R-O5R7-2 there (below).
2. [x10-o5-res6-506-review.md](x10-o5-res6-506-review.md) item 2: the review
   repeats the step in its re-derivation of Corollary 2.2 ("`S1 <= 1 - p_loc`
   gives `Psi_0 >= P - c`"). Its conclusion is the same one and holds with
   the repaired `Q` step; I left the merged review unedited and record it
   here.
3. The res7 note's Theorem 2.1 lists `S1 <= 1 - p_loc` among the tuple's
   inequalities; that is a true statement about the tuple (item 1), not a
   claim that it is a proved universal bound.

No other merged note uses it: elsewhere `S1` appears only through the audited
exact identity `S1 = S_sum - Sigma0` ([x10-o5-res-506.md](x10-o5-res-506.md)
Section 3, [review](x10-o5-res-review-506.md)) and the proved bound
`P <= p_loc + S1` ([x10-o5-res2-506.md](x10-o5-res2-506.md) (I-P0B)), which
are different statements. My verifier checks `Q <= 1 - p_loc` and `S1 >= Q`
on every exact toy; it finds no counterexample to `S1 <= 1 - p_loc` either,
so I do not claim it false.

### Item 3 - the sharpened covering: PASS

Line by line. The reduction
`RES''' subseteq {P > 1/3, 2P_0 <= P + 1/10} union {P > 1/3, 0 < Psi <=
sqrt(ln 2/(2L))}` is (I-RES3) Corollary 3.2 as repaired (R-R3-3); I checked
its two cases: if `Psi <= 0` then `min_r G'_r = (Psi - Psi_0)/2 <= -Psi_0/2`
and `G'_r >= P_0` gives `2P_0 <= P + 1/10`; if `Psi > 0` without an admissible
`u`, (I-NEXT-U) gives `2L Psi^2 <= ln 2`. On the first set,
`2P_0 <= P + 1/10` and `P_0 >= P - Q` give `P <= 2Q + 1/10 <= c` by the
repaired step. On the second, `Psi = Psi_0 + 2 T_exact >= Psi_0` ((I-RES6)
Proposition 3.2, `T_exact >= 0`) gives `2P_0 <= P + 1/10 + Psi` and then
`P <= 2Q + 1/10 + Psi`, hence
`P <= 2(1 - p_loc) + 1/10 + sqrt(ln 2/(2L))`.

Constants, exact: `c = 2 - 2 p_loc + 1/10` lies in `(0.5595, 0.5596)`
(`p_loc` recomputed in my `[0]` as `(19/20)^16 7/4` and as the displayed
fraction); `ln(2)/800 < (0.5891 - c)^2` with rigorous rational `ln 2`
brackets (so `c + sqrt(ln 2/800) < 0.5891`), and `ln(2)/800 > (0.5889 - c)^2`
(so `0.5889` would not suffice). Since `L >= 400`, this bounds every
second-branch member. The inclusion `{1/3 < P <= c} subset {P <= 0.5891}`
holds because `c < 0.5596 < 0.5891`. The bound is sharper than the res6
`{P < 61/100}` (Remark 2.2a there). No error found; the covering is a
reduction, not an emptiness proof, as the note says.

### Item 4 - the exact search over the twelve words: PASS

Independently recomputed with my own code, my own CRT and the disjoint prime
set `[7098293, 7099991]` (108 primes, product 2458 bits against the 2363
needed; the `n p^2 < 2^53` bound checked per word), every origin mass of all
twelve words:

| word | `P` | `P_0` | `Psi_0` | `Psi` (r) | `u*` | `RES''` | `RED_exact` | `RES'''` |
|---|---|---|---|---|---|---|---|---|
| `V_02_151` | `0.334451232718896` | `0.240265743231997` | `+0.046080` | `+0.046290` (152) | 5 | yes | yes | no |
| `V_02_149` | `0.339136293120947` | `0.244562711386614` | `+0.049989` | `+0.050203` (150) | 4 | yes | yes | no |
| `V_26_140` | `0.339216144555003` | `0.247869691599691` | `+0.056523` | `+0.079108` (374) | 3 | yes | yes | no |
| `V_18_140` | `0.355513619577724` | `0.260947908005590` | `+0.066382` | `+0.073903` (382) | 3 | yes | yes | no |
| `V_22_140` | `0.347601893908997` | `0.254813404110873` | `+0.062025` | `+0.077888` (378) | 3 | yes | yes | no |
| `V_30_140` | `0.330405018647721` | `0.240144982138471` | `+0.049885` | `+0.077629` (370) | 3 | no (gate) | yes | no |
| `V_14_152` | `0.332255267229178` | `0.238274768473549` | `+0.044294` | `+0.044475` (153) | 6 | no (gate) | yes | no |
| `V_02_170` | `0.292840655095319` | `0.203028582284958` | `+0.013217` | `+0.013389` (171) | none | no (gate) | no | no |
| `V_26_170` | `0.273495436085428` | `0.189983828637387` | `+0.006472` | `+0.023783` (374) | none | no (gate) | no | no |
| `V_30_170` | `0.266131989814885` | `0.184063097187396` | `+0.001994` | `+0.023259` (370) | none | no (gate) | no | no |
| `V_02_185` | `0.263452101081655` | `0.177753959308546` | `-0.007944` | `-0.007796` (186) | none | no (gate) | no | no |
| `V_P` | `0.214198433334861` | `0.141374975047731` | `-0.031448` | `+0.028284` (305) | none | no (gate) | no | no |

So the five above-gate words are exactly the `RES'' cap RED_exact` set, and
the other seven are below the gate (`P <= 1/3`), as the note says. The
smallest above-gate true margin is `+0.046290` at `V_02_151`, and
`0.046290 / sqrt(ln 2/800)` lies in `[1.57, 1.58)`. **No `RES'''` member and
no `P_0`-poor word with `P > 1/3`** is found among them (the `P_0`-poor words
are `V_02_185` and `V_P`, both with `P <= 0.2635`; `V_02_185` has a negative
margin, `V_P` has `2L Psi^2 = 0.64 < ln 2`). I also reproduced `S_sum` and
`Phi` for all twelve by my own 31-window DP, with `f(0) = p_loc` exactly for
each, `Phi < 0`, `Psi_0 >= Phi` and the slack `Psi_0 - Phi > 0.38`; and the
`V_P` row reproduces the audited res4 values (`P`, `P_0`, `Psi` at `r = 305`,
`Phi = -0.876205849`).

What I could afford: all twelve words in full. The packet's exactness bound
and prime disjointness are re-checked independently (108-prime set of mine,
2458 bits).

### Item 5 - the failed approaches: PASS with repair R-O5R7-1

* *The joint-law slack is unbounded above.* Confirmed, and here is a proof the
  note does not display: on the audited family `S_k = (A^15 C)^k` (with the
  defect) of [x10-o5-res-506.md](x10-o5-res-506.md), `S_k in RES'` and
  `S_sum(k) = S(25) + (k - 25) T` with `T = 0.013996... > 0` (I-RES), while
  `Psi_0 = 2P_0 - P - 1/10 >= -11/10` is bounded below; the slack is
  `Psi_0 - Phi = Psi_0 - p_loc + S_sum + 1/10 -> infinity`. So no constant
  upper bound exists on `RES'`.
* *No `P_0`-poor word found.* Confirmed on the exact part: on all twelve
  exact words the `P_0`-poor ones have `P <= 0.2635 < 1/3`. The float
  screens (four-run grid, five-run screen, `L = 800` probe) are evidence
  only and are not reproduced by my exact verifier.
* *The dropped `n = 196/208` words.* My AC construction gives `n = 196`,
  `208`, `208` for `A^4 C G^152 T^243`, `A^8 C G^151 T^240`,
  `A^8 C G^170 T^221`, so they are outside the exactness bound at the primes
  used. The sentence "`n p^2 < 2^53` fails for them at `p > 6.58 x 10^6`" was
  not exact for the `n = 196` word (threshold `6.780 x 10^6`); R-O5R7-1 fixes
  it. The family's twelve words have `n in {152, 166, 178}`, and
  `178 * (6.8 x 10^6)^2 = 8.23 x 10^15 < 2^53` holds at every prime used.
* *The cache used for `--full` runs.* The cache is off by default
  (`O5_RES7_CACHE` unset), and when a directory is given, at every start the
  first two stored primes per word are recomputed and compared with the
  stored residues and `W`, and the whole file is discarded on any mismatch;
  records are keyed by the word string, truncated lines are skipped, and
  every reconstructed origin value is checked against the a priori range
  `0 <= x < 60^400`. That spot check is not a proof of soundness, but the
  range check is a strong backstop: a single corrupted record would shift
  the CRT value by a nonzero multiple of `M/p > 2^2435`, so it lands in
  `[0, 60^400)` only for at most one adversarial shift. I used the same
  mechanism with my own cache and my own primes and it changed no decision.

### Item 6 - scope: PASS

O5 is OPEN in the Status line, Section 0, Section 6, the Honesty list and the
Ledger; no leaf is upgraded; milestone 2 is not claimed complete; no general
lower bound is claimed. The note uses earlier results only in repaired form
(the Section 1 table cites R-O5R5-1 for res5 Lemma 3.1, R-R3-1/R-R3-2/R-R3-3
for res3, R-O5R4-2/R-O5R4-4 for res4, R-W1/R-W2 for wit, R-A1--R-A6 for res2,
R-O5V-1 for the gate, R-O5G-1, R-O5M-2, R-O5N-1--4, R-O5R-1--4, R-O5R6-1,
R-TR-1). I checked in particular that it does not claim `RED_pos subseteq
RED_exact` without the side condition (R-R3-1), does not claim `P_0 <= 0.55`
on all of `RES'''` (R-R3-3), does not use the `G'` run lemma outside its run
form (R-O5R4-2), and keeps the `n p^2 < 2^53` bound per word (R-O5R6-1). No
claim removed by an earlier audit is reintroduced. No merged theorem is
contradicted except the res6 Corollary 2.2 display reported in item 2 (whose
conclusion stands).

### Item 7 - the verifier: PASS with notes

Rerun of the packet verifier `python3 docs/research/verify_506_x10_o5_res7.py`
on this host, with a development cache and chunked residue passes (the cold
run was killed by an external `SIGKILL` several times, exactly as the note
records): **6032 checks, 0 failed, OK**, the delivered default count, with
`V_02_151`, `V_02_185`, `V_P` printed at the values of the note. `--full`
(23837 checks claimed) was not rerun: it is about 22 more minutes of residue
pass on this host and is repeatedly killed; all twelve words are instead
independently reproduced by my own verifier (item 4), which is the stronger
check. Peak memory of both verifiers is about 250 MB.

Mutations tried on copies (the copy runs in a scratch directory with copies
of the note and the gap map, otherwise unchanged):

| # | mutation | caught | by |
|---|---|---|---|
| M1 | note text: `V_02_151` `P` `0.334451232718896` -> `...897` | yes | `[E] note displays the exact P of V_02_151` |
| M2 | gap map: one `OPEN` -> `CLOSED` inside the O5 entry | **no** | (the pin is a substring test over the whole O5 entry, which still contains `OPEN`) |
| M2' | gap map: every `OPEN` -> `CLOSED` inside the O5 entry | yes | `[E] O5 entry still OPEN` |
| M3 | `[B]` run-pin expectation with the `A` and `G` run lengths exchanged | yes | `[B] exact cyclic runs` on all three default words |
| M4 | `[0]` ceiling tuple: `S1 <= 1 - p_loc` relaxed to `S1 <= 1/10` | yes | `[0] ceiling tuple: S1 <= 1 - p_loc` |
| M5 | `[C]` `bad(r)` computed with `==` instead of `!=` | yes | `[A] margin decomposition` and the `[C]` margin checks |
| M6 | `[0]` `p_loc` fraction with the last denominator digit changed | yes | `[D] f(0) = p_loc exactly` on every default word |

Notes on strength and vacuity:

* `[0]` does not recompute `p_loc` from the geometry; it only checks
  `p_loc > 77/100`. A wrong `p_loc` is caught later by `[D]` (`f(0) = p_loc`
  exactly, mutation M6), not by `[0]`.
* `[C]`'s `x % p == res` consistency check is automatic once the CRT used
  those residues for every origin; it is not an independent check of the
  residues (my disjoint-prime computation is).
* `[C]`'s `min margin = Psi_0 + 2 T_exact` check recomputes the same formula
  from the same reconstructed masses; it verifies internal consistency, not
  the masses.
* `[E]` is a text pin and is only as strong as `[C]`; the displayed-value
  pins are substring tests, and the O5 label pin is a substring test over
  the whole O5 entry (M2 above), so a single changed word inside the entry is
  not caught, while the entry's actual status phrase is.
* `[B]` checks `a < 292` (a sufficient condition for ARC failure for every letter since `M(alpha,beta) <= M(15,0) = 292`) rather than the exact per-letter `M(alpha_a, beta_a)`; my verifier checks the exact condition.

## 2. Repairs applied

* **R-O5R7-1** (res7 note, Section 5, dropped words). The sentence "`n p^2 <
  2^53` fails for them at `p > 6.58 x 10^6`" is exact only for the two
  `n = 208` words. Narrowed to the per-word thresholds `sqrt(2^53/n)`
  (`6.780 x 10^6` for `n = 196`, `6.581 x 10^6` for `n = 208`), with a dated
  repair note; the conclusion (the words are dropped) is unchanged.
* **R-O5R7-2** (merged [x10-o5-res6-506.md](x10-o5-res6-506.md), Corollary
  2.2(a) proof). The displayed reason `S1 <= P[no hit at 0]` treats
  overlapping summands as disjoint; it is replaced by the disjoint `N = 1`
  origin argument `Q = P - P_0 <= 1 - p_loc`, with a dated repair note. The
  conclusion `{P > c} subseteq RED_pos` is unchanged.

## 3. What is not established

Nothing here closes O5 or decides `(DICH)`: `RES'''` emptiness stays open,
no `P_0`-poor member of `RES''` is known, and `(P-sound)` on the rest of
`RES''`, `(P-complete)` on `U \ E_16`, `B > L` and composition into `X10'`
remain open. The twelve-word search is a finite statement and not a general
bound. `S1 <= 1 - p_loc` is neither proved nor refuted here.

## Ledger

- **Question.** Independent audit of the O5 res7 packet at `097ed87a`: the
  joint-law ceiling tuple, the repair of the res6 located step, the sharpened
  covering `RES''' subseteq {P <= 0.5891}`, the twelve-word exact search,
  the failed approaches, scope, and the verifier.
- **Result.** Items 1, 3, 4, 5 (after R-O5R7-1) and 6 PASS, item 2 PASS with
  R-O5R7-2, item 7 PASS with notes. All twelve table rows reproduce exactly
  with my own code and a disjoint 108-prime set; the ceiling tuple, the
  covering constants and the repaired step are re-derived and checked
  exactly. O5 stays OPEN.
- **Epistemic class.** Audit note with independent exact verification: my
  own code, my own prime set, exact rational decisions, two narrowed
  displays.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; the packet's Section 1 imports at their audited
  scopes.
- **Evidence.** [verify_506_x10_o5_res7_audit.py](verify_506_x10_o5_res7_audit.py)
  (2159 checks default, 5057 with `--full`, 0 failed, `OK`, 108 primes in
  `[7098293, 7099991]`, 2458 bits, peak 263 MB); the packet verifier's
  default rerun (6032 checks, 0 failed, `OK`); the mutation table above.
- **Failed approaches.** Rerunning the packet verifier cold or with
  `--full`: killed by the shared host's external `SIGKILL`; the cache,
  chunked passes and my independent verifier were used instead.
- **Recommended next packet.** A `P_0`-from-the-joint-law bound on
  `{1/3 < P <= 0.5891}` strong enough to empty the first branch, or an upper
  bound on `T_exact` contradicting `2L Psi^2 > ln 2` on the second, or a
  proof of `S1 <= 1 - p_loc` (which would restore the res6 display).
- **Branch and commit.** `research/506-s50-o5res7audit-20261218`, based on
  `origin/research/506-s50-o5res7-20261218` with `origin/optimal-noisy`
  merged; signed commits per `AGENTS.md`, pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5R7-1-R-O5R7-2 (applied on this audit branch); every packet item passes after the repairs, the twelve-word search and the covering are independently reproduced with a disjoint prime set, and the universal O5 statement stays OPEN**
