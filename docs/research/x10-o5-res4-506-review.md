# Independent audit of the O5 res4 packet: swap symmetry, `G'` bound, exact `RES'''` search (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **independent audit note; the audited packet is
[x10-o5-res4-506.md](x10-o5-res4-506.md) at `47946005` (packet commit
`4710aa3a`). Verdicts are per item below; four repairs
R-O5R4-1--R-O5R4-4 are applied to the packet note on this audit branch. The
universal O5 statement stays OPEN; O5 stays OPEN; no milestone is completed.**

Session 50, 2026-12-17, branch `research/506-s50-o5res4audit-20261217`, based
on `origin/research/506-s50-o5res4-20261217`. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2, exactly `eps = 1/20`). Exactly `eps = 1/20`; no other noise rate
is considered.

My verifier is [verify_506_x10_o5_res4_audit.py](verify_506_x10_o5_res4_audit.py)
(`--full` adds `W_P`, `W_Q`; `--line` adds the partners of `W_C`, `W_D` on the
line `a + g = 165` and the res3 anchor `Y7095`). It shares no code with the
packet verifier: the Aho-Corasick automaton, the cyclic trace, the segment
factorisation, the CRT, the `F_J` DP and the 31-window DP are re-implemented
from the definitions, and the CRT prime set is disjoint from every earlier O5
verifier (primes just below `7.6 x 10^6`, versus `[6998357, 6999997]` in the
packet and primes below `6 x 10^6` in the earlier O5 packets). The carrier is
float64 by default with the exactness bound `n p^2 < 2^53` checked
(`--carrier int64` is available with `n p^2 < 2^63`); every exact decision is
made on Python integers or `fractions.Fraction`. The delivered run
`--full --line` reports 8502 checks, 0 failed, `OK`.

## 1. Item verdicts

### Item 1 - the margin decomposition `M_r = Psi_0 + 2G'_r`: CONFIRMED

With `bad(r) = {d != 0 : S[p+r-d] != S[p+r]}`, `B_r = sum_{d in bad(r)} P_d`,
`good(r)` its complement in `{d != 0}`, `G'_r = sum_{d in good(r)} P_d` and
`G_r = P_0 + G'_r`, the identity `P = P_0 + B_r + G'_r` gives
`M_r = P - 2B_r - 1/10 = 2P_0 - P - 1/10 + 2G'_r = Psi_0 + 2G'_r`, and
`M_r = 2G_r - P - 1/10`. The derivation is a one-line partition and is
correct; the sign conventions are consistent (`G'_r >= 0`, `M_r >= Psi_0` with
equality iff `G'_r = 0`). I re-derived it and checked it exactly on three toy
words with a small window length (`AACAGC` `w = 3`, `ACAGG` `w = 2`,
`AACAGCT` `w = 2`), where my trace equals brute-force enumeration over all
observed words with the `57/1` kernel and the uniform-start law, at every
counter and every `d`. The aggregate identity
`sum_r G_r = sum_d agree(d) P_d`, `agree(d) = #{q : S[q] = S[q+d]}`, also
holds exactly on the same toys. The note's remark that the res3 note uses the
convention `d <-> -d` is harmless: `agree(d) = agree(-d)` and the margin
multiset is reflected under `r -> -r`.

### Item 2 - the swap symmetry `P_d(a,g) = P_{-d}(g,a)`: CONFIRMED WITH REPAIR (R-O5R4-4)

The proof composes three symmetries of the origin masses: rotation, reversal
(the kernel is symmetric and the noise iid, so `q_S(y) = q_{rev S}(rev y)`),
and alphabet relabelling. With `pi = (A G)`,
`S_{g,a} = rot(pi(rev S_{a,g}))`, hence `P_d(S_{a,g}) = P_{-d}(S_{g,a})`; the
argument is correct (I checked the reversal/rotation bookkeeping and the toy
identities `P_d(rot S) = P_d(S)`, `P_d(rev S) = P_{-d}(S)` and the four-run
swap at `L = 7` by exact trace).

The consequences: `P` and `P_0` are invariant under the swap, so `P_0/P` is,
and on `a + g = 165` the ratio is exactly symmetric about `a = 165/2`. The
"whole margin multiset" consequence needs one extra line that the note does
not give: the isometry `i(q) = p' + p - q` maps `bad_S(r)` to `-bad_{S'}(-r)`,
so `B_r(S) = B_{-r}(S')` and `M_r(S) = M_{-r}(S')` (R-O5R4-4 adds it).

Exact reproduction (all 400 masses, my own CRT):
`P_d(80,50) = P_{-d}(50,80)`, `P_d(15,150) = P_{-d}(150,15)`,
`P_d(50,115) = P_{-d}(115,50)`, with `P` and `P_0` equal in each pair
(`W_A/W_B`: `P = 0.440338687368672`, `P_0 = 0.343066020233232`; the line pairs:
`0.336911364558664 / 0.242536912140548` and
`0.343255881739412 / 0.251547390757010`), the margin argmin at `r = 50` for
`W_A` and `r = 350` for `W_B`, and `S_sum(W_A) = S_sum(W_B) = 0.773586047`
exactly, with `f_{W_A}(sigma) = f_{W_B}(-sigma)` for all `sigma` (the
mechanism of Theorem 3.3). The float scan of the line reproduces as evidence:
`P_0/P` displays in `[0.7199, 0.7330]` on `a = 15, 20, ..., 125, 150`, minimal
at `a = 15` and repeated at `a = 150`.

### Item 3 - the `G'_r` bound `Psi >= Psi_0 + 2 min(A_m, B_m)`: CONFIRMED WITH REPAIR (R-O5R4-2); the general lemma is REFUTED as stated

The proof's step "let `[s,e]` be the run containing `q`, of length
`len >= m` (the multiplicity of `a`)" is not valid: a letter's multiplicity is
its total count, not the length of the run containing `q` (a letter can have
several short runs). Even granting `len >= m`, the second case needs
`len - 1 - j >= m`, which does not follow from `j <= m - 1`.

Exact counterexample (block `[G]` of my verifier):
`S = A^10 C G^5 T^10 A^2 T^5`, `L = 33`, `c* = C` at `p = 10`. Every `q != p`
has multiplicity at least `m = 5` (`A` 12, `G` 5, `T` 15), yet at the counter
`r = 16` (the first `A` of the two-letter `A`-run) `G'_r` is strictly smaller
than `min(A_5, B_5)` (exact integers over `60^33`). The lemma as stated is
therefore false; the repair replaces the multiplicity hypothesis by the run
hypothesis "every position `q != p` lies in a cyclic run of length `>= 2m`",
under which the proof is correct (`j >= m` gives `A_m`; `j <= m-1` gives
`len - 1 - j >= 2m - 1 - (m-1) = m` and hence `B_m`).

The two applications are confirmed. For `W_P` (`m = 47`, runs `95/135/169`)
and `W_Q` (runs `115/95/189`) the run hypothesis holds (`2m = 94`, the
shortest run is `95`), the multiplicity hypothesis holds, and
`A_47 = B_47 = 0.019456` (`W_P`), `A_47 = 0.023230`, `B_47 = 0.023231`
(`W_Q`) reproduce exactly. `W_Q`: `Psi_0 + 2 min(A,B) = +0.036126` and
`2L (Psi_0 + 2 min)^2 = 1.044... > ln 2`, so the certificate places it in
`RED_exact` (true margin `Psi = +0.060986` at `r = 95`). `W_P`:
`Psi_0 + 2 min(A,B) = +0.007463` with `2L (..)^2 = 0.0446 < ln 2`, and the true
margin `Psi = +0.028284 > 0` has `2L Psi^2 = 0.640 < ln 2`: the instance fails
only the union condition, as claimed, and is not in `RED_exact`.

### Item 4 - the near-flatness of `P_0/P` along the line is not exact: CONFIRMED

Two exact values that differ (denominator `60^400`):
`P(15,150) = 0.336911364558664` and `P(50,115) = 0.343255881739412`, and
`P_0(15,150) = 0.242536912140548 != P_0(50,115) = 0.251547390757010`, so
`P_0/P` takes the distinct values `0.719883...` and `0.732827...` on the line.
The exact symmetry about `a = 82.5` is a statement about swap pairs
(`(15,150) <-> (150,15)`, `(50,115) <-> (115,50)`, all exactly equal), not
about the whole line.

### Item 5 - the exact search over six words: CONFIRMED WITH REPAIR (R-O5R4-1)

2400 origin masses (6 words) are reproduced exactly with my own code and my
own 104-prime CRT set, every residue checked, every value in `[0, 60^L]`, the
CRT modulus above `60^400` per origin. The masses, `P`, `P_0`, `Psi_0`, the
minimal `u` and the `RED_exact` decisions all reproduce, and no word is in
`RES'''`.

The classification is not the packet's: `W_C` has exact
`P = 0.336911364558664 > 1/3` (`3N > 60^400`), so it is **not** below the gate.
It lies in `RES'` ([B] checks), `P > 1/3`, `Phi = -0.373859 <= 0` (no `RED`
certificate), so `W_C in RES''`, and it is in `RED_pos cap RED_exact`
(`Psi_0 = +0.048162`, `2L Psi_0^2 > ln 2`, `u* = 4`). The correct tally over the
six words is **four** in `RES'' cap RED_exact` (`W_A`, `W_B`, `W_C`, `W_D`) and
**two** below the gate (`W_P`, `W_Q`), not three and three; the note's table
row for `W_C` (`P > 1/3`: no, `RES''`: no (gate)) and the corresponding text
are repaired. The finite search's conclusion is unaffected: `RES'''` has no
member on the six words, and the case for `RES''` is stronger than reported.

### Item 6 - scope and labels: CONFIRMED

Goal 1 is not decided (neither `RES''' = empty` nor a member is claimed);
O5 stays OPEN and is labelled OPEN in the note and the gap map; the float
material is labelled "computed float (evidence only)" and no proof line uses
it; the earlier repairs are respected (R-R3-1: `RED_pos` needs
`2L Psi_0^2 > ln 2`; R-R3-2: the signed `(DICH)`; R-R3-3: `P_0 <= 0.55` only on
`2P_0 <= P + 1/10`); the recommended next steps are listed as alternatives,
not as proved. No claim narrowed by an earlier audit is reintroduced.

### Item 7 - the verifier: CONFIRMED WITH NOTES

Both shipped modes pass on this host: the default run reports 2547 checks,
0 failed, `OK`, and `--full` reports 3002 checks, 0 failed, `OK`. Nine
mutations were applied to copies of the packet verifier and all nine were
caught:

| # | mutation | caught | by |
|---|---|---|---|
| M1 | margin identity sign (`2G_r - P` -> `2G_r + P`) | yes | `[A]` toy margin decomposition (5 failures) |
| M2 | origin segment `allow` reversed (`15-i` -> `i`) | yes | `TypeError` (undefined special key) |
| M3 | direct trace `allow` reversed (`15-d` -> `d`) | yes | `[A]` direct vs optimised (4 failures) |
| M4 | matmul without modular reduction | yes | 8 failures after the overflow |
| M5 | primality predicate always true | yes | `ValueError` in CRT (non-invertible modulus) |
| M6 | drop mass `0` from `N` | yes | 2 failures |
| M7 | margin constant `1/10` -> `1/5` | yes | `[C]` min margin >= `Psi_0` (7 failures) |
| M8 | word one letter short | yes | `[B]` length/counts (8 failures) |
| M9 | 100 fewer CRT bits | yes | `[C]` prime product and 1607 other failures |

Three verifier weaknesses are recorded (none changes a decision): the
pinned-value checks are skipped silently because the optional pins file
`verify_506_x10_o5_res4_pins.py` is not part of the packet
(R-O5R4-3); `check(3*N > 60**L or 3*N <= 60**L, ...)` is a tautology; and
`[D]` contains a `check(True, ...)`. The CRT self-consistency checks (every
residue against `N`, the modulus bound, the range) are the real content of
`[C]` and they do fire (M6, M9). Runtime on this loaded host was slower than
the note's estimate (roughly 6-10 minutes per fresh word against the claimed
3.5), which is environmental and not a correctness finding.

## 2. Repairs applied to [x10-o5-res4-506.md](x10-o5-res4-506.md)

* **R-O5R4-1** (Section 0(d), the Section 5 table row of `W_C`, the Section 5
  search-result paragraph, the Ledger): `W_C` has exact `P > 1/3`, so it is in
  `RES''` and in `RED_pos cap RED_exact`; the tally is four and two, not three
  and three.
* **R-O5R4-2** (Section 0(c), Lemma 4.1, Theorem 4.2, the Ledger): the
  multiplicity hypothesis does not imply the run-length step used in the
  proof; the hypothesis is strengthened to runs of length `>= 2m` (with the
  exact counterexample recorded), which covers the two family instances.
* **R-O5R4-3** (Section 7): the pinned-value checks of `[C]` run only if the
  optional pins file is present, and it is not shipped with the packet.
* **R-O5R4-4** (Theorem 3.1 / Corollary 3.2): the margin-multiset consequence
  is justified by the bad-set reflection `bad_{S'}(-r) = -bad_S(r)`.

No other change is made to the packet note.

## 3. What is not established

Nothing here closes O5 or decides Goal 1: `RES'''` emptiness `(DICH)` stays
open, no `P_0`-poor member of `RES''` is known, and `(P-sound)` on the rest of
`RES''`, `(P-complete)` on `U \ E_16`, `B > L` and composition into `X10'`
remain open. The finite search and the symmetries are not general lower
bounds.

## Ledger

- **Question.** Independent audit of the O5 res4 packet at `47946005`
  (packet commit `4710aa3a`): the margin decomposition, the swap symmetry of
  `A^a C G^g T^t`, the `G'_r` bound on the `P_0`-poor class, the non-exact
  flatness of `P_0/P`, the six-word exact search, the scope and labels, and
  the verifier with mutations.
- **Result.** Items 1, 4, 6 CONFIRMED; items 2, 3, 5 CONFIRMED WITH REPAIR;
  item 7 CONFIRMED with notes. Four repairs R-O5R4-1--R-O5R4-4 applied.
  Lemma 4.1 is refuted as
  stated (exact `L = 33` counterexample); the `W_C` classification is
  refuted (four, not three, members of `RES'' cap RED_exact`). The packet's
  exact values, both verifier modes and the `RES'''` exclusion reproduce
  independently.
- **Epistemic class.** Audit note with independent exact verification: my
  own code, my own 104-prime CRT set, exact rational decisions; no shared
  code with the packet verifier.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; the packet's Section 1 imports at their audited scopes.
- **Evidence.** [verify_506_x10_o5_res4_audit.py](verify_506_x10_o5_res4_audit.py)
  (8502 checks in `--full --line`, 0 failed, `OK`); the packet verifier's
  default (2547 checks, `OK`) and `--full` (3002 checks, `OK`) runs; the nine
  caught mutations.
- **Failed approaches.** Lifting the toy trace to exact integers at `L = 34`
  with the fixed window 16 (the toy automaton has too many states for exact
  big-integer matrix products at feasible cost); running the packet verifier
  without a checkpoint cache under the harness time limit; a pin-file check
  (the pins file is absent).
- **Recommended next packet.** A `P_0`-from-the-joint-law bound on
  `{P > 1/3}` to find a `P_0`-poor member of `RES''`, or a proof of
  `2P_0 > P + 1/10` (with `2L(2P_0-P-1/10)^2 > ln 2`) on `RES'`, which would
  empty `RES'''` by (I-VOTE).
- **Branch and commit.** `research/506-s50-o5res4audit-20261217`, based on
  `origin/research/506-s50-o5res4-20261217`; signed commits per `AGENTS.md`,
  pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5R4-1--R-O5R4-4 (applied on this audit branch); no leaf is upgraded and the universal O5 statement stays OPEN**
