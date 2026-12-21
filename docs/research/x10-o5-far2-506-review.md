# Independent audit of the O5 far-singleton gate packet: the exact `Q` window, the no-hit obstruction, and the three-word exact frontier (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`, `L >= 400`)

Status: **independent audit note; the audited packet is
[x10-o5-far2-506.md](x10-o5-far2-506.md) at `e6017178` on
`origin/research/506-s50-o5far2-20261221`. Verdicts are per item below; three
repairs are applied on this audit branch (R-O5F2-1--R-O5F2-3, all to the
packet note), and an `AUDIT-STATUS` paragraph is added to the O5 entry of the
gap map. The universal O5 statement stays OPEN; O5 stays OPEN; no milestone
is completed.**

Session 50, 2026-12-21, branch `research/506-s50-o5far2audit-20261221`, based
on `origin/research/506-s50-o5far2-20261221` (`e6017178`) with
`origin/optimal-noisy` (`f999ccd5`) merged first. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2). Exactly `eps = 1/20`; no other noise rate is considered, and no
goal is changed.

The record this audit builds on, read first on `origin/optimal-noisy` and used
only in its repaired form: [x10-o5-fs-506.md](x10-o5-fs-506.md) with
[x10-o5-fs-506-review.md](x10-o5-fs-506-review.md) (R-O5F-1--R-O5F-8),
[x10-o5-res14-506.md](x10-o5-res14-506.md) with
[x10-o5-res14-506-review.md](x10-o5-res14-506-review.md) (R-O5R14-1),
[x10-o5-res13-506.md](x10-o5-res13-506.md) with
[x10-o5-res13-506-review.md](x10-o5-res13-506-review.md)
(R-O5R13-1--R-O5R13-4), [x10-o5-res12-506.md](x10-o5-res12-506.md) with
[x10-o5-res12-506-review.md](x10-o5-res12-506-review.md)
(R-O5R12-1--R-O5R12-2), [x10-o5-res11-506.md](x10-o5-res11-506.md) with
[x10-o5-res11-506-review.md](x10-o5-res11-506-review.md)
(R-O5R11-1--R-O5R11-2), [x10-o5-res10-506.md](x10-o5-res10-506.md) with
[x10-o5-res10-506-review.md](x10-o5-res10-506-review.md)
(R-O5R10-1--R-O5R10-3), [x10-o5-res9-506.md](x10-o5-res9-506.md) with
[x10-o5-res9-506-review.md](x10-o5-res9-506-review.md) (R-O5R9-1--R-O5R9-9),
[x10-o5-res8-506.md](x10-o5-res8-506.md) with
[x10-o5-res8-506-review.md](x10-o5-res8-506-review.md) (R-O5R8-1--R-O5R8-7),
[x10-o5-res7-506.md](x10-o5-res7-506.md), [x10-o5-res6-506.md](x10-o5-res6-506.md),
and the earlier O5 notes and reviews they cite (res5, res4, res3, res2, res,
wit, vote, mass, trace, next, anchor), each with its repair labels.

My verifier is
[verify_506_x10_o5_far2_audit.py](verify_506_x10_o5_far2_audit.py), written
from the definitions for this audit and sharing no code with the packet's
verifier or with its imported machinery: my own Aho-Corasick construction, my
own `F_J` automaton DP, my own exhaustive enumeration of the literal read law
for the toys, my own prefix/suffix factorisation and two-stack sliding-window
product, my own prime set (112 primes in `[2598367, 2599999]`, 2387 bits,
disjoint from the packet's `[2398391, 2399993]` and from every other O5 set on
record), my own CRT, my own structural checks and my own note parser. The
delivered runs are the default one and `--mutations`: `2676` and `2703` checks,
`0` failed, `OK`; peak memory `305.3 MB`; about `26`-`32 s` with the
development cache (`O5F2A_CACHE`, off by default, two cached primes per word
re-validated by fresh computation before use). A cold single-process run is
about `18` minutes on this host (`3.2 s` per prime-word measured, `112 x 3`
prime-words); the delivered pass used the documented cache and two parallel
`--word` processes, which change no decision.

The packet verifier was also rerun (item 8): `python3
docs/research/verify_506_x10_o5_far2.py` gives `2641 checks, 0 failed`, `OK`,
`223.1 MB` peak, `64.4 s` with its own development cache.

## 1. Item verdicts

### Item 1 - the proved lemmas: PASS

Every line is re-derived and checked exactly (my verifier `[L]`, with `[0]` for
the constants).

* **Lemma 2.1 (`Q` form).** `Q = P - P_0` by definition, so
  `2P_0 - P - 1/10 = P - 2Q - 1/10 = P_0 - Q - 1/10`; the two equivalences are
  the rearrangements `2Q < P - 1/10 - s` and `P_0 - Q > 1/10 + s`. Checked for
  all rational `P, P_0` in a four-by-four grid and `s in {S_LO, S_HI, 1/11}`.
* **Lemma 2.2 (saturation).** At the far counter `r = q - p`, `Z[r] = S[q]`
  has multiplicity `1`, so the positions with `Z[q'] = Z[r]` are exactly
  `{r}`: the run length is `1`, `m = floor((1-1)/2) = 0` and `A_0 = B_0 = 0`
  are empty sums. The res9 Corollary 3.2 first display
  `min(A_m,B_m) <= (s - Psi_0)/2` therefore reads `0 <= (s - Psi_0)/2`, i.e.
  `Psi_0 <= s`. The run length `1` is checked at the far counter of every
  family word. (The lemma is imported as `(I-FS)` Lemma 2.2; the packet's
  Section 2 attributes it correctly.)
* **Lemma 2.3 (the no-hit threshold).** The identity
  `1 - p_loc - z_need = (7/30 - s)/2` is exact: with
  `c = 2 - 2p_loc + 1/10` and `z_need = (c + s - 1/3)/2`,
  `1 - p_loc - z_need = 1 - p_loc - (1 - p_loc) - (1/10 - 1/3 + s)/2
  = (7/30 - s)/2`. Checked for `s in {S_LO, S_HI, 1/7}`. The consequence is
  correct: if `P[N=0] >= z_need` then
  `Q <= 1 - p_loc - P[N=0] <= (7/30 - s)/2 < (P - 1/10 - s)/2` for `P > 1/3`,
  and Lemma 2.1 gives `Psi_0 > s`; and `P[N=0] < z_need` on `RES'''` is
  (I-RES12) Theorem 2.3. Remark 2.3a's disjointness is exact.
* **Proposition 2.4 (the `Q` window).** The lower end is the res14 box line
  `Q > (7/30 - s)/2` (from `Psi_0 <= s` and `P > 1/3`), the upper end is
  Lemma 2.1 with `Psi_0 <= s` (res8 Corollary 2.3). The width is
  `(P - 1/10 - s)/2 - (7/30 - s)/2 = (P - 1/3)/2`, checked exactly for three
  `P` and three `s`; at `P = 1/3` both ends are `(7/30 - s)/2`. (Since
  `RES'''` has `P > 1/3` strictly, the collapse is an algebraic statement
  about the two displays, as the note says.)

The constants used are exact: `p_loc = (19/20)^16 (7/4) = 16q^16 - 15q^17 =
2019089894973348173767/2621440000000000000000`, `c = 0.559556659718820...`,
`s(400) = 0.0294352505628...`, `z_need = 0.127829288474...`,
`(7/30 - s)/2 > 0.101949`.

### Item 2 - the exact obstruction witness: PASS

The res14 tuple `(P, P_0, S_sum, Sigma0, S1, P[N = 0]) =
(7/20, 1/5, 73/100, 29/50, 3/20, 7/100)` is checked exactly against every
recorded inequality used (my `[G]`):

* `Psi_0 = 2P_0 - P - 1/10 = -1/20 < S_LO < s`; `P = 7/20 > 1/3`;
  `Psi_0 <= s`; `T_exact = 0` and `Psi = Psi_0 + 2 T_exact = Psi_0`;
  `T_exact <= (s - Psi_0)/2`; the run saturation `min(A_m,B_m) = 0 <=
  (s - Psi_0)/2`.
* the far-singleton constraints `T_exact = 0`, `Psi = Psi_0` and the
  saturation hold at the tuple, so the tuple satisfies the box of
  (I-RES14) Theorem 2.1 *and* the far-singleton lines.
* `P <= c - 2z_0(400) + s`, `Q = 3/20 > (7/30 - s)/2`,
  `P_0 <= (P + 1/10 + s)/2`, `z_0(400) <= 7/100 < z_need`,
  `P_0 >= p_loc - Sigma0`, `P_0 >= P - S1` (equality), `P_0 <= min(P, p_loc)`,
  `Sigma0 <= S_sum`, `S1 = S_sum - Sigma0`, `Q <= 1 - p_loc - P[N=0]`,
  `P <= 2(1 - p_loc - P[N=0]) + 1/10 + s`, the four res10 floors
  (`Psi_0 >= P - c`, `>= Phi`, `>= 2(p_loc - Sigma0) - P - 1/10`,
  `>= P - 2S1 - 1/10`), each checked exactly.

The logic of Theorem 2.6 is correct: a tuple of the inequality system with
`P > 1/3` and `Psi_0 < s` shows that no conjunction of those inequalities
implies the target. The note correctly says the tuple is not claimed to be
realised by a word, so this is a statement about the method, not about O5.

### Item 3 - the three new exact words: PASS with repair R-O5F2-1

* **Structural membership.** With my own code: each word has length `400`,
  is `SING` with `c* = C` at `p = 1`, primitive, outside `H^(16)`, has the
  exact cyclic runs `(A,1), (C,1), (A,b), (G,1), (T,397-b)`, and exact
  `R = 1.966770715081 / 1.982213756087 / 1.997656797092 > 3/8`. The adjacent
  runs at `p` are `alpha_A = 1`, `beta_A = 15` and `alpha_a = beta_a = 0`
  for every other letter: the only ARC-active letter is `A`, with
  `M(1,15) = 278` (my own `F_J` DP), and the `A`-runs `139/140/141` are below
  it. The `SPLITF'` and `SPLITCLEAN'` premises are empty. `G` at position
  `b + 2` is a far singleton (cyclic distance `b + 1 >= 16` from `p`). Hence
  all three are in `RES'`.
* **Exact masses.** I recomputed all `400` origin masses of all three words
  by CRT over my own 112 primes in `[2598367, 2599999]` (modulus above
  `n 60^400`, `n = 166` AC states; every origin in `[0, 60^400)`; every
  residue re-checked against `(x + W) mod p = T_o`; `sum_d D_d + W <=
  60^400`; `P[N=0] + P[N=1] <= 1`). The exact values agree with the note at
  every printed digit:
  `P = 0.337649816806154 / 0.335228692430462 / 0.332823659837399`,
  `P_0 = 0.243783612145615 / 0.241562960123128 / 0.239362536266766`,
  `Psi_0 = Psi = +0.049917407485076 / +0.047897227815795 /
  +0.045901412696133` (with `T_exact = 0`),
  `Q = 0.093866204660539 / 0.093665732307334 / 0.093461123570633`,
  `P[N = 0] = 0.062324225491170 / 0.061756507193087 / 0.061193960304091`.
  The no-hit floor `P + P[N=0] - (1 - p_loc)` is
  `0.170195712437914 / 0.167206869764139 / 0.164239290282080`, the threshold
  `(P + 1/10 + s)/2` (with `s` at the upper bracket)
  `0.233542533684521 / 0.232331971496674 / 0.231129455200143`, and the
  deficits `0.063346821246607 / 0.065125101732535 / 0.066890164918063`.
* **The decisions.** `P > 1/3` for `F1_139`, `F1_140` and fails for
  `F1_141`; `Psi_0 > s` for all three; no word is a `RES'''` member (all are
  `RES'` far-singleton words with `Psi_0 > s`, so (I-RES8) Theorem 3.2 puts
  none in `RES'''`); the tightest above-gate `Psi_0` is `F1_140` with
  `Psi_0 - S_HI = 0.018462... > 0.018`; `F1_141` has
  `Psi_0/s = 1.5594...`, i.e. `1.56` times `s` at two decimals; at `F1_140`
  `Q = 0.093665...` is below the box's `(7/30 - s)/2 > 0.101949` and below
  the target's `(P - 1/10 - s)/2 = 0.102896...` (window width
  `0.000947679...`).
* **Repair R-O5F2-1** (Section 3.1). The packet said the active letters were
  `A` and `T`, with `alpha_T = 0`, `beta_T = 15`, and put `G` at cyclic
  distance `b + 2`. By the definition of `alpha_a`, `beta_a` (the `a`-run
  ending at `p-1` resp. starting at `p+1`), `T` is not adjacent to
  `p = index(C)`, so `alpha_T = beta_T = 0`, `J(0,0)` is empty and `T` is not
  ARC-active; and `G` is at position `b + 2`, i.e. distance `b + 1`. Both
  conclusions (ARC fails; `b + 1 >= 16`) are unchanged, and the `T`-runs are
  below `M(0,15) = 292` in any case. The note now says this with a dated
  repair note.
* The float screen of Section 5 is labelled "evidence only", "no proof line
  uses them" and "no crossing claim is proved"; I checked that no exact claim
  of the note rests on it. It cannot be reproduced exactly by design; the
  exact statements are the three words above.

### Item 4 - imports: PASS

I checked each row of the Section 1 table against the audited source at its
scope and in its repaired form:

* `(I-PV)`, `(I-DEF)`, `(I-Z)`, `(I-TRA)`, `(I-RES')`, `(I-WIT)`, `(I-RES6)`,
  `(I-RES7)`, `(I-RES8)`, `(I-RES9)`, `(I-RES10)`, `(I-RES11)`, `(I-RES12)`,
  `(I-RES14)`, `(I-FS)` are cited with their repair labels; the statements
  quoted are the repaired ones.
* `(I-GATE)` is the R-O5V-1 form `3 x 2^{-(u+2)} <= 2^-u`; the repaired
  forms `s = 0.0294352505...` (R-O5R9-1), Corollary 3.2 first display only
  (R-O5R9-2), `Q` not `S1` (R-O5R7-2, R-O5R8-2), no `Tau = T_run` (R-O5R9-4)
  and no `Psi = s` crossing claim beyond a screen (R-O5F-5, R-O5R11-2) are
  respected.
* (I-RES8) Theorem 3.2 is used only at its `RES'` scope (Section 0(a),
  Section 4), and `RES''' <= RES'` is noted. (I-RES12) Theorem 2.3 is used
  for `P[N = 0] < z_need` on `RES'''`; (I-RES9) Corollary 3.2 only in its
  first display.
* No claim removed by an earlier audit is reintroduced: `S1 <= 1 - p_loc`
  does not appear as a proof step, `X6080` is not claimed in `RED`, and the
  res10 "equivalently" is not reused (the one "equivalently" in the
  recommended packet is the exact identity `Q = 1 - p_loc - P[N=0] -
  P[N>=2, O_0^c]`, which is a genuine equivalence, not the two-route
  confusion of R-O5R10-2).

### Item 5 - failed approaches recorded, not used: PASS with repair R-O5F2-2

Each is stated as recorded and none is used as a proof line:

* *The structural cap* `Q <= sum_{d != 0} min(r_d, 1/60)`: recorded in
  [x10-o5-fs-506.md](x10-o5-fs-506.md) Section 7 as far too weak
  (`1.765626`, `2.265553` on the two far-singleton words, `0.868947` on the
  control, against the needed `0.102`). **Repair R-O5F2-2:** the packet
  displayed the range `1.77`-`2.27`, which does not contain the recorded
  `1.765626`; it now displays the three values and the repaired range
  `0.87`-`2.27` of R-O5F-3. The conclusion is unchanged.
* *The run structure:* Lemma 2.2 shows the res9 condition is saturated at the
  far counter (exactly `Psi_0 <= s`); recorded as not retried. Correct.
* *The no-hit route:* Lemma 2.3 shows it proves the target only where
  `P[N=0] >= z_need`, disjoint from `RES'''` (where `P[N=0] < z_need`); the
  no-hit ceiling is R-O5R12. Correct.
* *The recorded constraint box:* Theorem 2.6 exhibits the exact tuple with
  every recorded inequality and `Psi_0 < s`; correctly described as ruling
  out the whole class of such derivations rather than one floor.
* *The exact search for an above-gate word with `Psi_0 <= s`:* the three exact
  words bracket the gate with `Psi_0 > s`; no such word is found. The screen
  puts the crossing below the gate but this is explicitly not proved.

### Item 6 - the recommended next packet: PASS

Each element follows from the proved facts:

* `Psi_0 > s` on the far-singleton subclass remains: it is exactly the
  unresolved inequality of Section 6 (Theorem 3.2 of res8).
* "Any proof must produce `Q <= (7/30 - s)/2`": Proposition 2.4 gives
  `Q > (7/30 - s)/2` for every `RES'''` member, so `Q <= (7/30 - s)/2` on the
  band would empty `RES'''`. "At `P = 1/3`" is the tightest point of the
  window (width `(P - 1/3)/2`).
* "Must use an input beyond runs and the no-hit route": Lemma 2.2 and
  Lemma 2.3 respectively.
* "A new joint-law lower bound on `P[N = 0] + P[N >= 2, O_0^c]`": the exact
  identity `Q = 1 - p_loc - P[N = 0] - P[N >= 2, O_0^c]` of (I-RES11)
  Theorem 2.1 turns such a bound into a `Q` upper bound.
* "`Q <= 1/10` would already suffice since `(7/30 - s)/2 > 0.1019 > 1/10`":
  correct, `Q <= 1/10 < (7/30 - s)/2` contradicts Proposition 2.4.
* "Or a larger exact frontier search": the screen is the only guide and is
  labelled evidence; the three-word limit is the packet convention.

### Item 7 - scope: PASS

O5 stays **OPEN** (Status line, Section 0(c), Section 6, Section 10, the
ledger and the gap map), no leaf is upgraded, milestone 2 is not claimed
complete, no general lower bound is claimed, exactly `eps = 1/20` appears and
no other noise rate, and no axiom, `sorry` or `admit` is introduced (the note
and verifier contain no Lean; the tokens do not occur). `RES'''` emptiness is
stated as neither proved nor refuted and `(DICH)` as open.

### Item 8 - the verifier: PASS with notes

* **Rerun.** `python3 docs/research/verify_506_x10_o5_far2.py` gives
  `2641 checks, 0 failed`, `OK`, `223.1 MB` peak, `64.4 s` with its
  development cache (the cold residue pass is the cost and was delivered in
  chunks with the documented resumable cache, which changes no decision).
* **Counts.** The script pins the substantive counts (exactly `112` primes,
  the range `[2398391, 2399993]`, the `2374`-bit product above `60^400`, three
  family words, at most `L` nonzero origin masses) but only prints its total
  check count; it does not assert it. The delivered total is `2641`, stable
  across reruns.
* **Every block failure fatal.** `check` appends to `FAILS` and `main`
  returns `1` when it is nonempty; a chunk-limited residue pass returns `False`
  from `run_family`, prints `INCOMPLETE` and exits `2` (the R-O5F-8 form). In
  the default mode every block failure is fatal.
* **Exact parsing, not substring.** The note tables are split on `|`, keyed by
  row label and compared numerically with the exact value at the printed
  precision (`dec_ok`); the gap-map decimals are parsed into tokens and
  compared as a whole ordered list; the `RES'''` cell is an exact string.
  No pinned value is tested by substring. Weaknesses: the `Psi_0 > s` column
  is not pinned, and `M3` is only a replace-count test of the `OPEN` string.
* **Non-vacuous.** The `[C]` block is substantive (all 400 origins per word,
  range and sum checks), `[B]` checks the structural facts, `[A]` checks the
  machinery against brute force.
* **Mutations.** I ran `18` further mutations of the note or gap map through
  the packet verifier (warm cache): `M1`-`M8` (each table cell of `P`, `P_0`,
  `Psi_0`, `Q`, `P[N=0]`, the floor, the threshold and a row label) and `M17`
  (a gap-map decimal) are **caught**; `M9` (the `Psi_0 > s` column
  `yes -> no`), `M10`-`M16` (statement-level prose: the no-above-gate-word
  sentence, the `Q` form, the window width, the `RES'` scope of `RES'''`, the
  no-hit identity, `1.56 times s`, the `OPEN` label) and `M18` (the `E23`
  label `OPEN -> CLOSED`) **survive**. So the numeric tables are pinned but
  the note's statements and the `E23` label are not: the verifier's evidence
  for those is the audit's own reading, not its pins. This is the same
  weakness recorded by the earlier O5 audits; I record it rather than repair
  the packet verifier.

### Item 9 - the gap-map update: PASS

The far2 paragraph states the `Q` form, the no-hit threshold identity, the
`Q` window, the obstruction, the three-word search with the five decimals and
the OPEN status. Every decimal is at my exact value (checked as a whole parsed
list by my verifier), it is labelled "(2026-12-21, O5 far-singleton gate
packet; unaudited)", it is a "Progress, not a closure", and it upgrades no
label: `ENTRY E23` stays `LABEL: OPEN` with `NODE: X10' slice (P-sound) at
B=L`. I added an `AUDIT-STATUS` paragraph with this audit's verdict; no label
changed.

## 2. Repairs applied

All three are narrowings in [x10-o5-far2-506.md](x10-o5-far2-506.md), each
with a dated repair note in place; no mathematical claim and no pinned value
changes.

* **R-O5F2-1** (Section 3.1). The `T` parenthetical (active letters) is
  corrected: `alpha_T = beta_T = 0`, so `T` is not ARC-active; and the
  far-singleton distance is `b + 1`, not `b + 2`. ARC still fails, the far
  singleton still exists.
* **R-O5F2-2** (Section 7). The structural-cap range `1.77`-`2.27` is replaced
  by the recorded values `1.765626`, `2.265553`, `0.868947` (range
  `0.87`-`2.27`).
* **R-O5F2-3** (Section 0(b)). "All of which lie above `2.5 x 10^6`" is
  narrowed: the res4 audit's short-word block descends from `999983`; every
  other recorded O5 set lies above `2.5 x 10^6`. The disjointness conclusion
  is unchanged.

## 3. What is not established

Nothing here closes O5 or decides `(DICH)`: `RES'''` emptiness stays open,
the far-singleton inequality `Psi_0 > s` has neither a proof nor an
above-gate counterexample, `(P-sound)` on the rest of `RES''`,
`(P-complete)` on `U \ E_16`, `B > L` and composition into `X10'` remain
open. The three-word search is a finite statement and not a general bound.
The obstruction tuple is a statement about the recorded inequalities, not a
word.

## Ledger

- **Question.** Independent audit of the O5 far-singleton gate packet at
  `e6017178`: the `Q` form, the no-hit threshold identity and its
  consequence, the `Q` window and its collapse, the exact obstruction tuple
  with the far-singleton constraints, the three-word exact frontier at
  `L = 400` with its prime set and decisions, the imports in repaired form,
  the recorded failed approaches, the recommended next packet, scope, the
  verifier and the gap-map update.
- **Result.** Items 1, 2, 4, 6, 7 and 9 PASS; item 3 PASS with repair
  R-O5F2-1; item 5 PASS with repair R-O5F2-2; item 8 PASS with notes. Three
  repairs R-O5F2-1--R-O5F2-3 applied. All three family rows reproduce exactly
  with my own code and the disjoint 112-prime set `[2598367, 2599999]`
  (`2676 checks, 0 failed, OK`; `2703` with `--mutations`), the obstruction
  tuple is re-checked exactly, and the packet verifier reruns green
  (`2641 checks, 0 failed, OK`).
- **Epistemic class.** Independent audit note with independent exact
  verification: my own code, my own prime set, exact rational and integer
  decisions, three narrowed displays.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; the packet's Section 1 imports at their audited
  scopes.
- **Evidence.** [verify_506_x10_o5_far2_audit.py](verify_506_x10_o5_far2_audit.py)
  (`2676` checks default, `2703` with `--mutations`, `0` failed, `OK`,
  `305.3 MB` peak); the packet verifier's rerun (`2641 checks`, `223.1 MB`);
  the 18-mutation table of item 8.
- **Failed approaches.** Cold runs of the exact residue pass on this shared
  host are slow under load (about `3.2 s` per prime-word), so the delivered
  pass used the documented resumable cache and two parallel `--word`
  processes; cached records are re-validated by fresh computation and
  cross-checked by the note pins they reproduce. My first trace implementation
  used an elementwise sum for `trace(S C)`, which is not exact in float64
  (`n^2 p^2 > 2^53`); it was replaced by per-diagonal dot products
  (`n p^2 < 2^53`) and validated against brute force on toys.
- **Recommended next packet.** The packet's own: `Psi_0 > s` on the
  far-singleton subclass remains; by Proposition 2.4 a proof must produce
  `Q <= (7/30 - s)/2` (at `P = 1/3`), i.e. contradict the recorded necessary
  condition, and by Lemmas 2.2-2.3 it must use an input beyond the run
  structure and the no-hit route. A concrete target is a new joint-law lower
  bound on `P[N = 0] + P[N >= 2, O_0^c]` (`Q <= 1/10` would suffice), or a
  larger exact search at the screened frontier.
- **Branch and commit.** `research/506-s50-o5far2audit-20261221`, based on
  `origin/research/506-s50-o5far2-20261221` (`e6017178`) with
  `origin/optimal-noisy` (`f999ccd5`) merged; signed commits per `AGENTS.md`,
  pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5F2-1--R-O5F2-3 (applied on this audit branch); every packet item passes after the repairs, the three family rows are independently reproduced with a disjoint 112-prime set, the obstruction tuple is re-checked exactly, and the universal far-singleton statement stays OPEN**
