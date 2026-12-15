# Independent audit of `x10-o4-decoder-506.md`: the located-vote obstruction on `S_U^(L) in U \ E_16` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs R1-R3, applied to the
audited note on this branch; not Lean-checked; no milestone completion; no
general lower bound.** Session 50, 2026-12-15, branch
`research/506-s50-o4decoderaudit-20261215`, based on
`origin/research/506-s50-o4decoder-20261215` (`ab28df46`) with
`origin/optimal-noisy` (`26902811`) already an ancestor (the merge reports
"Already up to date"). I did not write the audited note and I did not reuse
its verifier code. Exactly `eps = 1/20` symmetric substitution; the slice is
`B = L`; no other noise rate is considered.

Audited note: [x10-o4-decoder-506.md](x10-o4-decoder-506.md), author
verifier `verify_506_x10_o4_decoder.py` (52 checks, all passing on this
branch).
Companion finite verifier of this audit:
[`verify_506_x10_o4_decoder_audit.py`](verify_506_x10_o4_decoder_audit.py)
(written from the definitions, sharing no code with the author's verifier;
standard library only; exact integer/`Fraction` arithmetic; no randomness;
no floating point in any decision; about 90 seconds; 56 recorded checks).

Labels as in the audited note: **proved** (argument from imported
statements), **imported audited**, **verified finite** (exact bounded
computation; evidence only), **repair** (a correction applied to the audited
note), **open**.

## 0. Verdicts

| Packet item | Verdict |
|---|---|
| 1. Class membership and region (`S_U^(L) in U \ E_16`, in the O4 region) | **PASS with repair R1** (region sentence) |
| 2. Lemmas 3.1-3.3, independence, `p1`, binomial bound, ratio `9/10`, attempt to break | **PASS** |
| 3. `FV` contains `ANCHOR`/`ANCHOR-SM` consensus and every function of located reads; conclusions, thresholds | **PASS with repairs R2-R3** (gate direction, wording) |
| 4. Scope (method obstruction, not a lower bound; no leaf upgraded) | **PASS** |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R3 (applied on this review branch); every packet item passes after the repairs.>>

## 1. Method and scope

I read the definitions in [x10-anchor-506.md](x10-anchor-506.md)
(`ANCHOR`, Definition 2.1, and `H_SING16 = SING cap H^(16)`),
[x10-shiftmass-506.md](x10-shiftmass-506.md) (`ANCHOR-SM`, Definition 3.2,
Theorem S with the repair and the re-audit), [composition3-promise-506.md](composition3-promise-506.md)
(Definition P/V), [x10-pu-remainder-506.md](x10-pu-remainder-506.md)
(Proposition 4.2, Theorem B) with its audit, and the O4 entry of
[m2-gap-map-506.md](m2-gap-map-506.md). I then recomputed every part of the
argument from the definitions with my own code
([`verify_506_x10_o4_decoder_audit.py`](verify_506_x10_o4_decoder_audit.py)),
using exact integers and `Fraction`s only, and read the proof line by line.
I tried to break the located-mass bound on exact toys with parameters
different from the author's (Section 3.3).

Taken as imported (not re-verified here): Definition P/V and the remainder
display (I-P), the slice identity `C_506(L) = H_10(L)` (I-SPEC), the
`S_U`/`S_U'` memberships (I-PU), and the `ANCHOR`/`ANCHOR-SM` definitions.
Theorem S is context, not a premise of the obstruction.

## 2. Item 1: the class and the region (PASS with repair R1)

**Membership import.** Proposition 4.2 of
[x10-pu-remainder-506.md](x10-pu-remainder-506.md) proves that for `L >= 2000`
the words `S_U` (`T, C, G` at `0, 100, 300`, `A` elsewhere) and `S_U'` are
primitive, in `SING subset SUPERLIN`, satisfy `k* >= 16`, are not in
`NP1-home`, `A_dag`, `H_V`, `H_ACAG^bal` or `H_R1`, and are not in `E_16`;
Theorem B extends this to every `L >= 2000` and gives `[S_U] != [S_U']` with
`D_16(S_U) = D_16(S_U')`. The independent audit
[x10-pu-remainder-audit-506.md](x10-pu-remainder-audit-506.md) passes
"Lemma 4.1, Proposition 4.2, Theorem B (`U` pair)" with **PASS**, repairs
R-A1-R-A7 applied. So `S_U^(L) in U \ E_16` is a legitimate audited import,
and the note's Definition 2.1 restates exactly that list.

**Region.** I rechecked at `L = 2000` from the definitions: `S_U` is
primitive (no divisor period of `L = 2^4 * 5^3`), `SING` (`C, G, T` once),
`A^15` occurs `1955` times so `k* >= 16`, and `A^16` occurs
`L - 48 = 1952` times. Hence `S_U^(L) notin H^(16)` and therefore
`S_U^(L) notin H_SING16 = SING cap H^(16)`. It lies in the second-stage open
region `U cap (H^(16))^c cap E_16^c`, which is exactly the `R > 1/4` part of
`U \ E_16` that the packet names as the hard part; the first-stage
`U cap H_SING16 cap E_16^c` is the `ANCHOR` theorem's home and is a
different sub-piece. The O4 leaf is about the `X10'` remainder at `B = L`,
whose `U` piece is `U \ E_16`, so the class is in the region the leaf asks
about. The note's Definition 2.1 and Section 5 say this correctly; only the
opening sentence of Section 0 named `H_SING16` without the distinction.

*Repair R1 (applied).* Section 0 now states that `S_U^(L) notin H^(16)`
(`A^16` occurs `L-48` times) and that the class is the second-stage
`U cap (H^(16))^c cap E_16^c` region.

## 3. Item 2: the spaced-block argument (PASS)

### 3.1 The lemmas

I re-derived each proof:

* **Lemma 3.1 (at most three special blocks).** For a start `x` the block
  starts `s_b = x + 16b`, `b = 0..m-1`, are pairwise distinct mod `L`:
  a difference is `16k` with `1 <= |k| <= m-1`, and `16|k| in [16, L-16]`
  because `16m <= L`. Block `b` is special through marker `mu` iff
  `s_b in [mu-15, mu]`, a cyclic arc of 16 residues of diameter 15, which
  therefore holds for at most one `s_b`. Three markers give at most three
  special blocks, so at least `m-3` are non-special. Correct.
* **Lemma 3.2 (independent Bernoulli(`p1`) hits).** Given `x`, blocks are
  disjoint position sets, so their read windows are independent; for a
  non-special block the truth window is `A^16`, and the 16 events
  `{window = W_j}` are disjoint because the `W_j` are pairwise distinct
  (Lemma 2.2). Each has probability `(19/20)^15 (1/60)` (Hamming distance
  exactly `1`), so `p1 = 16 (19/20)^15 / 60 = (4/15)(19/20)^15`. My
  independent kernel computation confirms
  `p1 = 16 * 57^15 / 60^16` (using
  `K(e,w) = 57^(16-d)/60^16` at Hamming distance `d`), and
  `1/9 < p1 < 1/8` exactly (`p1 = 0.123544...`). Correct.
* **Lemma 3.3 (located forces at most one block hit).** A hit of block `b`
  at offset `j` has origin `16b + j in B_b = [16b, 16b+15]`; the `B_b` are
  disjoint, so hits in two blocks have different origins and the read is not
  located. Correct (hits at non-block-aligned positions are irrelevant: the
  implication only needs the block-aligned ones).
* **Corollary 3.4.** `located` implies at most one non-special block hit;
  the non-special hit count is `Bin(N, p1)` with `N >= m-3`, and
  `Pr[Bin(N,p1) <= 1]` decreases in `N` (coupling). Averaging over the
  start (the bound does not depend on `x`). Correct.

### 3.2 Theorem OBS and the ratio

* Union bound: if the decoder outputs a word then `Lambda` is nonempty, so
  `Pr[output] <= Pr[Lambda nonempty] <= n F(m-3)`; `n = 160L` and
  `L <= 16m+15` give `Ghat(m) = 160(16m+15)F(m-3)`. The randomised case is
  the same conditioned on the reads.
* Ratio: `F(N) = q^(N-1)(q + Np)`, so
  `F(N+1)/F(N) = q(1 + p/(q+Np)) <= q(1 + 1/N)`; with
  `N = m-3` and the factor `(16m+31)/(16m+15) = 1 + 16/(16m+15)`, both
  factors decrease in `m`, and at `m = 125` the exact product is
  `(2031/2015)(1-p1)(123/122) = 0.890258... <= 9/10`. My verifier checks
  `Ghat(m+1)/Ghat(m) <= 9/10` exactly for every `m = 125..400`, and
  `Ghat` strictly decreasing there.
* Values: `Ghat(125) = 0.604573... < 61/100`, `Ghat(126) = 0.538226...`,
  `Ghat(127) = 0.479103... <= 1/2`. Hence `< 7/8` for all `L >= 2000`
  (`m >= 125`) and `<= 1/2` for all `L >= 2032` (`m >= 127`). Correct.

### 3.3 Attempt to break the bound

The author's toy is binary `A^11 C` with window `4`. I wrote different exhaustive
toys: every read of the alphabet is enumerated, with exact substitution
weights, and for every start `x` I compare the exactly weighted located
probability with `Pr[Bin(N(x), p1_toy) <= 1]`, where `N(x)` is the number of
non-special blocks for that start - a per-start form stronger than the
averaged `m-3` bound. Configurations: binary `{A,C}`, one marker, `L = 12`,
`k = 2`, substitution `1/20` and `1/4`; ternary `{A,C,G}`, markers
`C,G,C` at `1,4,7` (spread), `1,2,3` (clustered) and `0,9,5` (across the
wrap), `L = 10`, `k = 2`, substitution `1/3`. In every instance
`P[located | x] <= Pr[Bin(N(x), p1)]` held, the exactly enumerated mass of
"at most one non-special block hit" equalled the binomial formula, and every
located read had at most one block-aligned hit. I could not break the bound;
the displayed inequalities are exact instances, not sampling evidence.

## 4. Item 3: the family `FV` and the conclusions (PASS with repairs R2-R3)

**Coverage.** `FV` (Definition 2.3) is any `F(Lambda, coins)` with
`F(empty) = abstain`, `Lambda` the located reads rotated to their common
origin, coins independent of reads and `S`. This contains (i) every function
of the located reads, and (ii) the consensus/vote steps of `ANCHOR` (step 4
localisation + per-position majority, step 5 gates with `Ahat = {W_j}`) and of
`ANCHOR-SM` (steps 2-4: localisation, `n/2` located gate, margin test
`G_r - V_r >= n/100`, certificate) under perfect anchor identification
`Ahat = {W_j}`. The chain-passing event of (I-AO) gives `Ahat = {W_j}` for a
real `ANCHOR` run, so the idealization is exactly "anchor estimation granted
for free". Correct.

**Conclusions.** Since `(P-complete)` at `u = 3` asks for success
`>= 1 - 2^-3 = 7/8` for every truth of the class and every admissible `n`,
the bounds `< 7/8` (all `L >= 2000` at `n = 160L`) and `< 7/8` at
`n = 5KL`, `L >= L0(K)`, refute it. The threshold algebra is exact: with
`j = floor(9K/56)+1`, Bernoulli gives `(9/10)^j <= 1/(1+j/9)`,
`1+j/9 > K/56`, so `(K/32)Ghat(m) <= (K/64)(9/10)^j < 7/8`. My verifier
checks this for every `K = 1..3000` (the author checked five samples), and
that `L0(K) = 16*(127+j)`.

**Repair R2 (applied: gate direction).** Definition P quantifies
`(P-complete)` over `n >= N_q`; an obstruction at `n0` therefore refutes
gates `N_q <= n0`, not gates `N_q >= n0`. The note's "no `FV` decoder with
gate of the form `n >= K L (u+2)`" is not what the proof gives: the displayed
bound `(K'/32) Ghat(m)` grows linearly in the gate multiple `K'`, so at a
gate much larger than `L(u+2)` it exceeds `7/8` and proves nothing (a
located-vote decoder has many located reads there). The exact-gate statement
and the threshold `L0(K)` are unaffected; the note now says
`N_q <= K L(u+2)` (and `N_q <= 32L(u+2)` in Theorem OBS).

*Repair R3 (applied, wording).* "Definition 2.2" -> "Definition 2.3" and
"ratio bound `9/10` per block" -> "per block count `m`".

## 5. Item 4: scope (PASS)

The note is explicit that this is an obstruction for the named family `FV`
on the named class `S_U^(L)`: it is not a general lower bound, it does not
touch non-located estimators, longer anchor windows, `U \ SING`, the rest of
the `R > 1/4` part, `B > L` or the selector composition, and it upgrades no
leaf (Section 5). I found no upgrade anywhere: the O4 entry `E22` keeps
`LABEL: OPEN`, and the added gap-map paragraph ends "**O4 stays OPEN.**".
The obstruction is consistent with Theorem S (which lives on
`H_SM = {R <= 1/4, (S3)}`; `S_U` has `R = 241.503...` at `L = 2000`,
imported) and with the `ANCHOR` theorem on `H_SING16` (which does not contain
`S_U`).

*Remark (mine, not claimed in the note).* The note does not claim anything
about the full `ANCHOR` decoder on `S_U`. That is a fair scope: `FV` is the
voting step in isolation, and the note says so.

## 6. Gap-map update

The O4 prose entry gains the paragraph below with this audit's status
quote. `E22` is unchanged, the O4 label stays **OPEN**, and no other leaf is
touched.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R3 (applied on this review branch); every packet item passes after the repairs.>>

## 7. Honesty

**Proved here (this audit):** no new mathematical theorem; the audit
re-derives the author's proofs and confirms them. **Verified finite
(exact, bounded; evidence only):** the toy enumerations of Section 3.3 and
the exact arithmetic ranges of Sections 3.2-4. **Imported audited:** the
`S_U`/`S_U'` memberships (I-PU), the `ANCHOR`/`ANCHOR-SM` definitions, and
Definition P/V. **Open:** everything the note lists in its Section 5.

Not Lean-checked. No leaf is upgraded. No general lower bound and no
milestone completion is claimed.

## Ledger

- **Question.** Is the O4-decoder note's exact obstruction correct - the
  class `S_U^(L) in U \ E_16` (audited import) in the O4 region, the
  spaced-block lemmas (independence, located implication, `p1`), the
  binomial and ratio bounds, the `FV` family's coverage of
  `ANCHOR`/`ANCHOR-SM` consensus with perfect anchors, the `< 7/8`,
  `<= 1/2` and `L0(K)` conclusions, and the scope?
- **Result.** Yes, after repairs R1-R3: the region sentence is corrected
  (`S_U notin H^(16)`, second-stage region), the gate direction is
  corrected (`N_q <= K L(u+2)`), and two wording slips are fixed. The
  bound `< 7/8`, the value `<= 1/2` for `L >= 2032` and the threshold
  `L0(K) = 16(128 + floor(9K/56))` are exact and uniform. The obstruction
  is for the located-vote family only on one named class, not a lower
  bound; O4 stays OPEN.
- **Epistemic class.** Independent audit of an analytical research note
  with exact finite verification; PASS with repairs; not Lean-checked.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 2000` for the named class; `u = 3` in the gate statements;
  Definition P/V; the note's Section 1 imports at their scopes.
- **Evidence.** Sections 2-5 above; `verify_506_x10_o4_decoder_audit.py`
  (exact arithmetic; every read of five toys; `K = 1..3000`; the literal
  `L = 2000` geometry); the audited pu-remainder membership.
- **Failed approaches.** Attempts to break the located-mass bound on
  clustered-marker, wrap-around and dense-substitution toys (none broke
  it); reading the `n >=` gate statement as proved (it is not).
- **Recommended next packet.** A non-located estimator for the `R > 1/4`
  part of `U \ E_16` (unlocated-read statistics with an estimator, not
  only a verifier), or a `k > 16` anchor analysis stating exactly where the
  block bound stops.
- **Branch and commit.** `research/506-s50-o4decoderaudit-20261215`, based
  on `origin/research/506-s50-o4decoder-20261215` (`ab28df46`) with
  `origin/optimal-noisy` (`26902811`) merged first; signed commits per
  `AGENTS.md`, pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**.
