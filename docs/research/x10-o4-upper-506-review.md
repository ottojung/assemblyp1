# Independent audit of `x10-o4-upper-506.md`: the chain decomposition, KL subadditivity, exact finite facts and float evidence for (Info-Upper)/(Info-Off) (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs U1-A1, U2-A1, U-A2
(applied on this review branch; the repaired note is not re-audited); no
unconditional lower bound; no milestone completion; O4 stays OPEN.**
Session 50, 2026-12-17, branch `research/506-s50-o4upperaudit-20261217`,
based on `origin/research/506-s50-o4upper-20261216` (`5add8313`) with
`origin/optimal-noisy` (`5bc5f90c`) merged first. I did not write the
audited note and I did not reuse its verifier code. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered.

Audited note: [x10-o4-upper-506.md](x10-o4-upper-506.md), author verifier
[`verify_506_x10_o4_upper.py`](verify_506_x10_o4_upper.py) (`169`
recorded checks, all passing on rerun; left unchanged).

Companion finite verifier of this audit:
[`verify_506_x10_o4_upper_audit.py`](verify_506_x10_o4_upper_audit.py)
(written from the definitions, sharing no code with the author's
verifier: brute-force enumeration of all read words for Lemma U1 instead
of a residue-class DP, per-start chain products for Lemma U2, a direct
linearity computation for the mean structure, `Decimal` 60-digit
logarithms instead of `Fraction`-interval `atanh` bounds; standard
library only; no randomness; `2620` checks, all passing on this branch
in about 2.5 minutes).

Labels as in the audited note: **proved**, **imported audited**,
**verified finite** (exact bounded computation; evidence only for the
displayed instances), **computed float** (floating-point computation;
evidence only, not exact), **heuristic** (labelled; never a premise),
**conjecture** (labelled; never a premise), **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Lemma U1 (chain decomposition of the one-read count law into independent residue-chain counts): statement, hypotheses, proof; exhaustive testing on small `L` with own code | **PASS with repair U1-A1** (statement and proof are correct in substance: for a fixed start and orientation the sets `{i, i+e}` lie inside their residue chain, chains use disjoint independent letters, and the count is their sum; the success-step parenthetical "new state `[b = T]`" is wrong - a success forces `Y = C`, so the new state is `0`, which I checked exhaustively on all `4^m` chain contents for `m <= 4`: the literal reading mismatches the 4-state law on 128 instances, the corrected reading on none; independence verified exhaustively by brute force over all `4^L` read words at `L = 4, 6` for every `e`, several truths, all `2L` starts and both orientations) |
| 2 | Lemma U2 (KL subadditivity over chains): the proof, and that it is applied only where the chains really are independent | **PASS with repair U2-A1** (the proof is correct for a fixed start and orientation, where Lemma U1 gives a product joint; the pooled start- and orientation-averaged laws used in Sections 3-5 are mixtures, so the pooled bound needs one extra step, joint convexity of KL followed by averaging: `KL(pooled C_e) <= avg_t KL(C_e at t) <= avg_t sum_r KL(K_r at t)`; the measured chain-product number of Section 5 is exactly the averaged per-start sum, which I reproduced; I verified `KL(C_e) <= sum_r KL(K_r)` per start at `(L, e) = (8, 1), (8, 2), (16, 1), (16, 2)` and the convexity step) |
| 3 | Verified finite to `L = 32`: exact off-diagonal mean equality for `d != e`, diagonal mean gap `98(L-e)/(225L)` (`Zbar` gap exactly `tau_P = 98/(225L)`), exact diagonal KL intervals (`L*KL` 2.82, 7.59, 18.83 at `e = 1`), pointwise off-diagonal domination, the `e = 1` cycle identity | **PASS** (everything reproduced exactly and independently, and the mean structure is reproduced beyond the note's range: `L = 8, 16` for every `e <= L/4` and `L = 32` for every `e = 1..8`, not only `e = 1, 2`; the six diagonal KL values agree with the displayed digits to `1e-9`; the off-diagonal terms are pointwise dominated with ratio caps `0.00223`, `3.3e-7`, `1.7e-6`, `2.3e-7`, `5.1e-7`; the cycle identity holds exactly at `L = 8, 16, 32` for `d in {1, D'}`) |
| 4 | Float evidence (general `e`, `L <= 1024`; `L*KL` falls in `e`, largest at `e = O(1)`, between two fifths and a half at `e = L/4`; a single `U` of order `10^3` plausible) | **PASS with repair U-A2** (evidence-only labelling is intact and no proof is claimed; reproduced exactly by 60-digit `Decimal` code: `L = 128` row `106.1, 102.2, 83.3, 65.1, 41.0` at `e = 1, 2, 8, 16, 32`, and `L = 256` at `e = 1` (`225.4`) and `e = L/4` (`95.1`); `L*KL` falls in `e` on the reproduced rows; the ratio at `e = L/4` is `0.3865` at `L = 128` and `0.4218` at `L = 256`, so "between two fifths and a half" is too strong at `L = 128` - narrowed; the `L = 512` row was not reproduced in this environment (the `e = 1` computation at `L = 512` exceeded the practical pure-Python budget and was killed), so the `e = 1` curve's agreement with the accepted note beyond `L = 256` is the author's, not mine) |
| 5 | (Info-Upper) and (Info-Off) both stay conjectures, Corollary 6.2 stays conditional; no unproved step used as proved; the imported SEQ-TC framework (Lemma INFO, Theorem KLB, repaired Corollary 6.2) and the o4infoaudit repairs R-AUD1..R-AUD3 used only at their audited scopes | **PASS** (both steps are stated and used only as conjectures; the note's `L >= 20000` quantifier and `e <= L/4` range match the audited SEQ-TC scopes; Lemma INFO is quoted for the `A*` truths `H_{D'}`, `H_d` at `L >= 20000` with the lower bound only, exactly as audited (S-A2); the repaired Corollary 6.2 is used only conditionally; the `x10-o4-info` Lemma I1 is used at its audited scope; the note never uses an unproved step as a premise - Section 7 writes the corollary as an explicit implication) |
| 6 | Failed approaches: `KL <= chi-square` measured `Theta(1)`; chain-product bound `Theta(1)`; dense-rate transfer wrong regime; off-diagonal mean equality refuted as law equality at `L = 8` | **PASS** (every measurement reproduced: chi-square `2.7035, 3.4168, 3.7791` at `L = 64, 128, 256` for `e = 1`, matching `2.70, 3.42, 3.78`; chain-product `1.0194` at `L = 64` and `0.9273` at `L = 256` against true pooled KL `0.7072, 0.8805`, matching `1.019, 0.927, 0.707, 0.880`; equal means with different exact laws at `L = 8`, `e = 2`; the dense-rate remark is a qualitative non-transfer statement, labelled as such and used nowhere as a premise - I did not re-derive the paper's dense-read bound and the note claims no transfer) |
| 7 | Scope: O4 stays OPEN; no leaf upgraded; no decoder constructed; no general lower bound claimed | **PASS** (the note states O4 OPEN, no decoder, no leaf upgrade and no general lower bound in the status, the result section and the ledger; nothing in it upgrades a gap-map label) |
| 8 | The verifier: rerun; its `169` checks test the stated claims and are not vacuous | **PASS with recorded limits** (all `169` pass on rerun against the repaired note; blocks [A]-[F] are genuine exact computations over the full grid and 6 of 6 targeted mutations are caught - a loosened diagonal bound, a tightened ratio cap, `98 -> 97` in the mean gap, a shifted `G` marker, a broken mixture coefficient, and an `e = 2 -> e = 1` swap in the mean-equality test; block [G] is shallow text presence only (`9` checks), and the verifier's docstring for block [C] describes an older "7/900 collision" test that the code no longer performs - the note's [C] matches the code, and the rotation-averaged mean at `L = 16`, `e = 3` is the same for `d = 1, 2, D'`, so the docstring claim is stale; I left the author verifier unchanged and record this here) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** U1-A1, U2-A1, U-A2 (applied on this review branch); the repaired note is not re-audited.>>

## 1. Method and scope

I read the audited note in full, its author verifier, the scope lock
([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)), the
SEQ-TC note ([x10-o4-seq-506.md](x10-o4-seq-506.md)) Sections 1, 3, 5-7
and 11 with its audit ([x10-o4-seq-506-review.md](x10-o4-seq-506-review.md)),
the information note ([x10-o4-info-506.md](x10-o4-info-506.md)) and its
audit ([x10-o4-info-506-review.md](x10-o4-info-506-review.md)) with
repairs R-AUD1-R-AUD3, and the O4 entry of
[m2-gap-map-506.md](m2-gap-map-506.md).

I then re-derived the claims from the definitions and recomputed them
with my own code
([`verify_506_x10_o4_upper_audit.py`](verify_506_x10_o4_upper_audit.py)):
the one-read count laws by residue-chain DP (integer weights) and by
brute-force enumeration of all `4^L` read words at small `L`; the chain
marginals by a 4-state DP and by the note's 2-state DP implemented
literally from its text; the mean structure both from the laws and by a
direct linearity computation; KL by `Decimal` 60-digit logarithms
(independently of the author's `Fraction`-interval `atanh` bounds); the
cycle law by a first-letter-enumerated DP; chi-square and per-start chain
products for the obstruction measurements; and note/scope text facts.

The exact computations reach `L = 32` for the full `(d,e)` grid, `L =
256` for the float spot checks, and `L = 64, 128, 256` for the chi-square.
Memory stayed far below the `3 GB` budget with at most 2 processes.

## 2. Item 1: Lemma U1 (PASS with repair U1-A1)

**Statement and hypotheses.** At the `B = L` slice the read is a uniform
rotation of `S` or its reverse complement, then iid substitution. For a
fixed oriented window `u` the letters `Y_i` are independent with
`P(Y_i = b_i) = 57/60` and `P(Y_i != b_i) = 1/60` each. The decomposition
`C_e = sum_r K_r` with `K_r` over the chain `r, r+e, r+2e, ...` is
correct: every `(T,C)` pair at distance `e` sits at positions `i, i+e`
of one chain, chains partition the positions, and different chains use
disjoint independent letters, so the `K_r` are independent. This is
exactly the hypothesis the note states (fixed the read start and
orientation first).

**Proof.** Correct, except the parenthetical on the success transition
(repair U1-A1). The initial mass and the three transition weights are
right: from state `T` (the previous chain letter is `T`), a success
`(Y = C)` has weight `P(C)` and moves to state `0`; `Y = T` has weight
`P(T)` and moves to state `1`; `Y in {G, A}` has weight
`1 - P(T) - P(C)` and stays `0`; from state `0` only `P(T)`/`1 - P(T)`.

**Own tests.**
* Brute force over all `4^L` read words, `L = 4, 6` (every `e`), `L = 8`
  (`e = 1, 2`), truths `H_1`, `H_2`/`H_3`, all `2L` starts and both
  orientations: the joint law of `(K_0,...,K_{e-1})` equals the product
  of the marginals in every instance, and each marginal equals the chain
  DP with the remaining positions summed out.
* The note's 2-state DP implemented literally from its text equals the
  4-state chain law on every chain content of length `m <= 4` with the
  corrected success state, and fails on `128` contents with the literal
  parenthetical.

## 3. Item 2: Lemma U2 (PASS with repair U2-A1)

**Proof.** For a fixed start and orientation the proof is exactly right:
`C_e` is a function of the chain vector, data processing gives
`KL(C_e) <= KL(joint)`, Lemma U1 gives a product joint, and KL of a
product is the sum of the marginal KLs.

**Where the chains are independent.** They are independent separately at
each fixed start (Lemma U1). They are *not* jointly independent across
starts, and the laws used everywhere in Sections 3-5 are the mixtures
over the `2L` starts and orientations. The repair adds the one-line
convexity step that carries the per-start bound to the pooled law
(`KL` is jointly convex): `KL(pooled C_e) <= avg_t KL(C_e at t) <=
avg_t sum_r KL(K_r at t)`. The chain-product number measured in
Section 5 is that averaged sum (`1.0194` at `L = 64, e = 1`), and the
sum of the pooled marginal KLs is at most it (checked: `1.0e-5` against
`6.3e-7` for the pooled count KL at `L = 16`, `e = 2`, `d = 5, 1`); the
note's measured quantity is the former.

**Own tests.** Per start at `(L, e) = (8, 1), (8, 2), (16, 1), (16, 2)`
with truth pairs `(H_3, H_1)`, `(H_5, H_1)`: `KL(C_e) <= sum_r KL(K_r)`
in every instance; pooled convexity `KL(pooled C) <= avg_t KL(C at t)`;
and `avg_t sum_r KL(K_r at t) >= KL(pooled C)`.

## 4. Item 3: the exact finite facts to `L = 32` (PASS)

All exact weights are integers summing to `2L*60^L`; support is common to
all truths at fixed `(L, e)`.

* **Mean structure.** For `L = 8, 16` and every `e <= L/4`, and for
  `L = 32` and every `e = 1..8`, the mean count under `H_{D'}` equals the
  mean under every `H_d`, `d <= L/4`, `d != e`, and the diagonal exceeds
  it by exactly `98(L-e)/(225L)`; dividing by `L-e` gives exactly
  `tau_P = 98/(225L)`. I checked both from the exact laws and by direct
  linearity. The note claims this only for `L = 32` at `e = 1, 2`; I
  reproduced it for all `e`.
* **Mean equality does not force law equality** at `L = 8`, `e = 2`
  (`H_1` vs `H_{D'}`: equal `Fraction` means, different exact laws).
* **Diagonal KL** (60-digit `Decimal` logarithms): `e = 1` gives
  `0.352030682`, `0.4742302632`, `0.5884135917`; `e = 2` gives
  `0.2340008571`, `0.3653006726`, `0.5077887696` at `L = 8, 16, 32`;
  `L*KL = 2.82, 7.59, 18.83` at `e = 1`; strictly increasing in `L`.
* **Off-diagonal terms** at `(8, 2), (16, 1), (16, 2), (32, 1), (32, 2)`:
  every `KL_e(H_{D'}, H_d)`, `d < D`, `d != e`, is at most the diagonal
  `KL_e(H_{D'}, H_e)`; sum ratios `0.00223, 3.3e-7, 1.7e-6, 2.3e-7,
  5.1e-7` (the note's caps `0.0023, 1e-6, 3e-6, 1e-6, 2e-6` hold).
* **`e = 1` cycle identity** (Lemma I1 of the information note): the
  rotation-averaged linear count law equals the cycle-DP mixture exactly
  at `L = 8, 16, 32` for `d in {1, D'}` (denominators `2*60^L*L`).

## 5. Item 4: general-`e` float evidence (PASS with repair U-A2)

Reproduced with full-support `Decimal` DP, no truncation:

| `L` | `e=1` | `e=2` | `e=L/16` | `e=L/8` | `e=L/4` |
|---|---|---|---|---|---|
| 128 | 106.117 | 102.236 | 83.265 | 65.106 | 41.013 |
| 256 | 225.4 | - | - | - | 95.06 |

The note's table gives `106.1, 102.2, 83.3, 65.1, 41.0` for `L = 128` and
`225.4, 95.1` for `L = 256` at the same lags: agreement. `L*KL` decreases
in `e` on these rows. The ratio at `e = L/4` is `0.3865` (`L = 128`) and
`0.4218` (`L = 256`), so the note's "between two fifths and a half" is
false at `L = 128` (repair U-A2; the `L = 512` table ratio would be
`0.4485`, not independently reproduced here). The `L = 512` row could not
be reproduced: the `e = 1` computation at `L = 512` is beyond the
practical pure-Python budget here and was killed by the environment, as
the note itself records for larger `L`. The `U` of order `10^3` remains
plausible evidence, not a proof: `L <= 1024` is far below the `L >= 20000`
range of the conjecture.

## 6. Item 5: the imported framework and the conjectures (PASS)

* (Info-Upper) and (Info-Off) are stated as **conjectures** and used
  only as hypotheses in Section 7's explicit implication; no step treats
  them as proved.
* Lemma INFO is imported exactly at its audited scope (repair S-A2):
  `A*` truths `H_{D'}`, `H_d`, `1 <= d <= L/4`, `L >= 20000`, and only its
  lower bound `739/(1200 L)` is used.
* Theorem KLB and the repaired Corollary 6.2 are used only conditionally,
  and the note's `D' = L//4+1`, `D <= L/4` convention matches the SEQ-TC
  note's.
* The information note's Lemma I1 is used at its audited scope (PASS) for
  the `e = 1` cycle identity; the R-AUD1-R-AUD3 repairs are only
  referenced as the note's audit status, not used as mathematics.

## 7. Item 6: failed approaches (PASS)

* **Chi-square route.** Reproduced `chi^2 = 2.7035, 3.4168, 3.7791` at
  `L = 64, 128, 256` (`e = 1`): `Theta(1)` while the KL target is
  `O(1/L)` and the proved lower bound is `Omega(1/L)`. Correctly stated
  as blocking any `KL <= chi^2` proof of (Info-Upper) with a constant `U`.
* **Chain-product route.** Reproduced the averaged per-start sums
  `1.0194` (`L = 64`) and `0.9273` (`L = 256`) against pooled KL
  `0.7072`, `0.8805`: no `1/L` decay. Correctly stated.
* **Dense-rate transfer.** The note states only that the paper's
  dense-read argument does not transfer to this sparse single-marker
  full-circle geometry, and claims no transfer. It is a qualitative
  remark, labelled as such, and used nowhere as a premise; I did not
  re-derive the paper's dense-read bound.
* **Mean equality vs law equality.** Refuted exactly at `L = 8`,
  `e = 2` (reproduced).

## 8. Item 7: scope (PASS)

O4 **OPEN** throughout; no gap-map label upgraded (the gap-map entry gains
an audit paragraph with the label unchanged); no decoder constructed; no
general lower bound claimed; Corollary 6.2 stays conditional. The note's
own `U`/`Kappa` remain conjectural constants.

## 9. Item 8: the author's verifier (PASS with recorded limits)

`python3 docs/research/verify_506_x10_o4_upper.py` prints `OK: 169 exact
checks passed` on the repaired note. The checks are not vacuous: blocks
[A]-[F] compute the exact laws and KLs and compare them to tight values,
and 6 of 6 targeted mutations are caught:

| Mutation | Result |
|---|---|
| diagonal bound `(8,1)` loosened to `(0.1, 0.2)` | FAIL (1/169) |
| ratio cap `(8,2)` tightened to `1e-9` | FAIL (1/169) |
| mean gap `98 -> 97` | FAIL (diagonal mean gap `L=32 e=1`) |
| `G` marker shifted by one | FAIL (diag KL bounds `L=32 e=1`) |
| mixture coefficient `c1*(k+1) -> c1*(k+2)` | FAIL (identity `L=32 d=1`) |
| mean-equality test at `e = 1` instead of `e = 2` | FAIL (1/169) |

Recorded limits: block [G] is text presence only (`9` checks); the
docstring of block [C] describes an older collision test (`7/900` at
`L = 16, e = 3`) that the code does not perform (the code performs the
`L = 8, e = 2` mean-vs-law test, which matches the note; the
rotation-averaged means at `L = 16, e = 3` are equal for `d = 1, 2, D'`,
so the docstring claim is stale). I left the author verifier unchanged.

## 10. Repairs applied to the note

* **U1-A1** (Lemma U1): success-step parenthetical corrected to
  "new state `0`" (exhaustive evidence in Section 2 above).
* **U2-A1** (Lemma U2): the pooled-law convexity step added after the proof.
* **U-A2** (Status, Section 4, Ledger): the `e = L/4` ratio narrowed to
  "between about 0.39 and 0.45" with the reproduced values
  (`0.3865` at `L = 128`, `0.4218` at `L = 256`).

The repairs are recorded in Section 10 of the note. No theorem count, no
conclusion and no label changes.

## Ledger

- **Question.** Is the note `x10-o4-upper-506.md` (Lemmas U1-U2, exact
  finite facts to `L = 32`, general-`e` float evidence, the two blocked
  routes) correct, correctly labelled and correctly scoped?
- **Result.** Yes, with three narrowed statements. Lemma U1 (with the
  corrected success state) and Lemma U2 (per start, plus the pooled
  convexity step) are correct; every exact finite value reproduces,
  including the mean structure beyond the note's range (`L = 32`, all
  `e`); the float spot checks reproduce; the obstruction measurements
  reproduce exactly; both information steps stay conjectures and O4
  stays OPEN.
- **Epistemic class.** Independent audit with its own exact verifier
  (`2620` checks); finite computations are evidence for the displayed
  instances, not proofs of the conjectures.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; `B = L`
  slice; `H_d` family; `D' = L//4+1`; the audited SEQ-TC framework at its
  audited scope.
- **Evidence.** Sections 2-9; `verify_506_x10_o4_upper_audit.py`; the
  author verifier and its mutation tests; the audited notes cited above.
- **Failed approaches.** The chi-square and chain-product routes remain
  blocked (reproduced); no counterexample to either conjecture was found.
- **Recommended next packet.** A sharp local expansion of the sparse
  count law around its Poisson limit (to get a uniform constant `U`), or
  a martingale/Fisher-information bound along the chains; or the `L =
  512` row in a faster language.
- **Branch and commit.** `research/506-s50-o4upperaudit-20261217`, based
  on `origin/research/506-s50-o4upper-20261216` (`5add8313`) with
  `origin/optimal-noisy` merged first; signed commits per `AGENTS.md`;
  pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**
