# Independent audit of x10-o3-step-506.md (#506/O3, exactly eps = 1/20)

**Review of** [x10-o3-step-506.md](x10-o3-step-506.md)
(branch `research/506-s50-o3step-20261216`, tip `2cfdec11`, based on
`origin/optimal-noisy` `31014e76`), with the independent exact verifier
[verify_506_x10_o3_step_audit.py](verify_506_x10_o3_step_audit.py) (34849
exact checks, standard library only, written from scratch — no code reused
from `verify_506_x10_o3_step.py`). This review re-derives every definition
and recomputes every finite claim independently.

Status of this review: **completed**. No Lean formalization, no milestone
completion, no leaf upgraded. The scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) is
respected: exactly `eps = 1/20`, no general lower bounds, no other noise
rates.

## 0. Verdicts

| # | Item (as stated in x10-o3-step-506.md) | Verdict |
|---|---|---|
| 1 | Step (a) of the `C2-ROT` reduction refuted: every low-valid `z` is a rotation | **PASS** (refutation confirmed: exact witness `m = 25`, `L = 21`, `d = 4`, `u = 101`) |
| 2 | The sharp low-lag range `V_low = {P, rot_{+d}, rot_{-d}}` for `m <= 24` | **PASS** (reproduced; `m = 25` is the first failure) |
| 3 | Step (b) refuted: a lag-valid rotation is `P`, `rot_{+d}(P)` or `rot_{-d}(P)` | **PASS** (refutation confirmed: witness `m = 31`, `L = 26`, `d = 4`, `u = 0101`; further witnesses at `m = 33, 35, 41`) |
| 4 | Lemma ZERO-LAG (`d | m`, `G >= d`: lag `d` forces `z = P`) and the scope of its consequence | **PASS** (proof re-derived; consequence correctly scoped to `r = 0`, `G >= L`, `d | m`) |
| 5 | Lemma HIGH-ID (`D_{m-k} = A(k+r) + A(k-r) - 2A(k) + T_{d-k}` for `z = P`, `G < L`, `m >= 2d`) | **PASS** (proof re-derived; tested exactly on instances) |
| 6 | Consequences: refutations refute only the reduction route; `C2-ROT` and `O3` stay OPEN, no leaf upgraded, no earlier merged theorem contradicted | **PASS** (note states this exactly) |
| 7 | Failed approaches correctly stated; imports used only at audited scopes | **PASS** |
| 8 | The verifier: 34849 checks test the stated claims and are not vacuous | **PASS** (independently reproduced: 34849 exact checks, non-vacuous in every block) |

**Independent audit summary.** item 1 **PASS** (step (a) refuted: exact V_low {742741, 873813, 873814, 1398101, 1398102, 1398106} at m = 25, L = 21, d = 4, u = 101; non-rotation 873814 confirmed; failing lags 18, 19, 20 with D = 1, -2, 3); item 2 **PASS** (sharp range V_low = {P, rot_{+d}, rot_{-d}} for every G >= L instance with m <= 24 and every u; m = 25 is the first failure); item 3 **PASS** (step (b) refuted: rot_{+-2}(P) lag-valid and spectrum-proportional, outside the end-swap orbit, at m = 31, L = 26, d = 4, u = 0101; further witnesses at m = 33, 35, 41); item 4 **PASS** (Lemma ZERO-LAG proved; consequence correctly scoped to r = 0, G >= L, d | m); item 5 **PASS** (Lemma HIGH-ID proved and tested exactly on instances); item 6 **PASS** (refutations refute only the reduction route; C2-ROT and O3 stay OPEN; no leaf upgraded; no earlier merged theorem contradicted); item 7 **PASS** (failed approaches correctly stated; imports used only at audited scopes); item 8 **PASS** (34849 exact checks, non-vacuous, testing the stated claims). Overall: PASS; no repairs needed.

## 1. Item 1 — Step (a) is refuted (PASS)

**Claim.** At `m = 25`, `L = 21`, `d = 4`, `u = 101` the exact capped
`V_low` is `{742741, 873813, 873814, 1398101, 1398102, 1398106}`, containing
the non-rotation `873814` (a double swap, Hamming distance 4, failing only
the top lags `s = 18, 19, 20` with `D = 1, -2, 3`).

**Independent recomputation.** Building `w = u^q u[:r]`, `P = w[:G]`,
`v = w[G:m]` from the definitions (bit `t` = letter `t`, LSB first),
exhaustive enumeration of all `C(21,11) = 352716` gap words gives exactly

```
V_low = {742741, 873813, 873814, 1398101, 1398102, 1398106},
{P, rot_{+4}(P), rot_{-4}(P)} = {742741, 1398101, 1398106}
```

with `rot_{+4}(P) = 742741` and `rot_{-4}(P) = rot_{17}(P) = 1398106`. The
instance satisfies every hypothesis: `5m = 125 < 126 = 6L`, `G = L = 21`
(`G >= L`), `d = h = 4`, `r = 1`, and the fibre convention holds. The word
`z = 873814` is a multiset permutation of `P` (11 ones each) but is **not**
a rotation of `P`; its difference `e = z - P` is `-1` at `t = 0`, `+1` at
`t = 1`, `+1` at `t = 19`, `-1` at `t = 20` (Hamming distance 4). It
satisfies every low lag `s = 1..17` with full four-pair counters and fails
the full lags exactly at `s = 18` (`D = 1`), `s = 19` (`D = -2`),
`s = 20` (`D = 3`). Hence `V_low` is not contained in the rotation orbit:
step (a) is false as a universal statement. The refuted statement matches
step (a) as stated in the audited note.

**Verdict: PASS.** The note's step-(a) refutation is exactly correct and is
an exact counterexample (complete as a refutation of the universal claim).

## 2. Item 2 — The sharp low-lag range (PASS)

**Claim.** `V_low = {P, rot_{+d}, rot_{-d}}` for every `G >= L` instance
with `m <= 24` and every `u`; `m = 25` is the first failure (also at
`m = 27, 29, 31`).

**Independent recomputation.** Block F enumerates, for every `G >= L`
instance with `m <= 24` and every `u` (not only necklace representatives),
the exact `V_low` at `L_min(m) = floor(5m/6)+1`; in every instance
`V_low = {P, rot_{+d}(P), rot_{-d}(P)}`. The equality extends to every
allowed `L` because `V_low` is decreasing in `L` while `P` (slip-count
proof) and the end swaps (Theorem END-LAG) stay in `V_low` for every `L`.
Block A confirms `m = 25` fails (the witness above); block G confirms the
frontier non-rotation witnesses at `m = 27, 29, 31`. This sharpens LOW-ROT
to the exact target set and shows the failure begins immediately above the
audited range.

**Verdict: PASS.** Computed as stated; `m = 25` is the first failure.

## 3. Item 3 — Step (b) is refuted (PASS)

**Claim.** At `m = 31`, `L = 26`, `d = 4`, `u = 0101` the rotations
`rot_{+-2}(P)` are lag-valid with proportional spectra but outside the
end-swap orbit; further witnesses at `m = 33, 35, 41`.

**Independent recomputation.** For `m = 31`, `L = 26`, `d = 4`, `u = 0101`
(`G = 27`, `h = 5`, `r = 3`; `5m = 155 < 156 = 6L`, `G >= L`), `P = 89478485`.
Full enumeration of the `G = 27` rotations shows the lag-valid rotations are
exactly `k = 0, 2, 25`; `k = 2, 25` are outside `{0, +-d} = {0, 4, 23}`.
For both, every circular pair count agrees with `T = w + w` at every lag
`s < 26`, and the length-26 spectrum of `S` is exactly twice that of `w`.
The `k = 2` word `S` is primitive. `rot_{+2}(P) = 55924053` and
`rot_{-2}(P) = rot_{25}(P) = 89478486`. Hence a lag-valid rotation need not
be `P` or an end swap: step (b) is false. The same search reproduces the
further witnesses at `m = 33, 35, 41` (all checked directly against the
definitions). `m = 31` is the first value outside the committed `G >= L`
census (which stops at `m = 30`); no minimality claim over every `u` is
made, consistent with the note.

**Verdict: PASS.** The note's step-(b) refutation is exactly correct.

## 4. Item 4 — Lemma ZERO-LAG and the scope of its consequence (PASS)

**Claim.** If `r = 0` (`d | m`), `G >= d` (`m >= 2d`) and `z` is any
multiset permutation of `P`, then `D_d(z) = 0` forces `z = P`. Corollary:
for `G >= L` and `d | m`, `V_full = {P}`, so `C2-ROT` and the spectrum
conclusion hold for `c = 2` in this subcase.

**Proof check.** Re-derived independently. With `r = 0`, `v = u`, `w` is
`d`-periodic, and at `s = d` the defect is
`D_d = -sum_{t<G} e_t^2 + sum_{t<G-d} e_t e_{t+d}` where `e_t = z_t - P_t`.
By `2 e_t e_{t+d} <= e_t^2 + e_{t+d}^2`, `D_d <= 0`; equality forces
`e_t = e_{t+d}` for `t < G-d`, `e_t = 0` for `t >= G-d` and `e_t = 0` for
`t < d`, which propagate (iterating `t -> t-d`) to `e = 0`, hence `z = P`.
The proof uses only lag `d`, `d`-periodicity of `w` at `r = 0`, and the
anagram property.

**Scope.** In the regime `G >= L` (with `5m < 6L`), `d <= h = m - L` and
`G = m - d > d`, so `G >= d` is automatic; hence ZERO-LAG applies to every
`r = 0` instance with `G >= L`. The consequence is correctly limited to
`c = 2`, `G >= L`, `d | m`; it does not touch `r != 0` (where Sec. 3 shows
the classification is larger). Finite check: every `r = 0` instance with
`m <= 18` and every `z ~ P` has `D_d = 0` only at `z = P`; the exact
formula `D_d = -C` holds on every rotation at `m = 24, 30`.

**Verdict: PASS.** The proof and the stated scope of the consequence are
correct.

## 5. Item 5 — Lemma HIGH-ID (PASS)

**Claim.** For `z = P`, `G < L`, `m >= 2d`, `k in [h+1, d-1]`:

```
D_{m-k} = A(k+r) + A(k-r) - 2A(k) + T_{d-k},
```

with `A(t) = sum_j p_j p_{j+t}` and `T_{d-k} = sum_{i<k} Delta_i Delta_{i-k}`,
`Delta_i = p_{i+r} - p_i`.

**Proof check.** Re-derived independently. With `z = P`, `b = Delta ++ 0^G`,
so `Q_{m-k} = 0` and
`D_{m-k} = sum_{j<d} Delta_j (w_{j+k} + w_{j-k})` (using `m`-periodicity
and `m >= 2d`). Splitting `j < k` (wrap term `w_{j-k} = p_{j-k+r}`) from
`j >= k` gives the two autocorrelation differences `[A(k-r) - A(k)] +
[A(k+r) - A(k)]` plus the correction `sum_{j<k} Delta_j Delta_{j-k} =
T_{d-k}`. The identity holds exactly.

**Test.** Checked exactly on every `G < L` instance with `m <= 16`, every
`u` and every `k in [h+1, d-1]` (16933 cases in block D). For `r = 0` the
identity reduces to `D_{m-k} = 0` identically, consistent with the window
census.

**Verdict: PASS.** The proof and the exact tests are correct.

## 6. Item 6 — Consequences (PASS)

**Claim.** The refutations of (a) and (b) refute only the two-step
reduction route, not `C2-ROT` itself; `C2-ROT` and `O3` stay OPEN; no leaf
is upgraded; no earlier merged theorem is contradicted.

**Check.** Every lag-valid gap word found in the census range and in Sec. 3
is still a rotation of `P` with proportional spectrum. The note correctly
limits itself to invalidating the reduction "step (a) then step (b)" and
leaves `C2-ROT` (arbitrary gap words), the `G < L` multiset identity, `G < d`
and `c >= 3` OPEN. This is consistent with the gap map (E16/O3: `O3 stays
OPEN`, no leaf changes status) and with the imported audited notes
(WORDS-INT/ARC/BAL, TWO-ARC-CLASS, LAG-TILE, LAG-FIBRE, C2-FORM, C2-DEFECT,
GEN-LOW, ROT-BQ, END-LAG, ROT-SHIFT, SLOT, MATCH, END-SPEC, C2-PREF-STRONG),
each used only at its audited scope. No earlier merged theorem is
contradicted.

**Verdict: PASS.** The note says exactly this; no overclaim.

## 7. Item 7 — Failed approaches and imports (PASS)

**Check.** The failed approaches (proving step (a) from Lemma GEN-LOW;
proving step (b) from lag `s = d` for `r != 0`; separating window types for
the `G < L` identity; treating `P`'s circular spectrum as a rotation
characterisation) are correctly stated as obstructions, not lower bounds.
All imports (WORDS-INT/ARC/BAL, TWO-ARC-CLASS with R-TWOARC-1..5, LAG-TILE,
LAG-FIBRE, C2-FORM, C2-DEFECT with R-O3C2-1..7, GEN-LOW with R-O3CROT-A1..A6,
ROT-BQ, END-LAG, ROT-SHIFT, SLOT, MATCH, END-SPEC, C2-PREF-STRONG with
R-O3ROT-1..3) are used only at their audited scopes.

**Verdict: PASS.**

## 8. Item 8 — The verifier (PASS)

**Claim.** `verify_506_x10_o3_step.py` runs 34849 checks that test the
stated claims and are not vacuous.

**Independent check.** The from-scratch audit verifier
`verify_506_x10_o3_step_audit.py` reproduces the same per-block counts
(A: 137, B: 31, C: 1425, D: 16933, E: 16163, F: 132, G: 28; total 34849)
and all results. Every block runs over a non-empty domain (block C has
`r = 0` instances; block D has high-lag cases; block E has both hold and
fail outcomes), so nothing is vacuous. The checks test the stated claims
(exact `V_low` set, non-rotation, failing lags, lag-valid rotations,
proportional spectra, ZERO-LAG, HIGH-ID, HIGH-SPEC, sharp range, frontier
witnesses) rather than tautologies.

**Verdict: PASS.**

## 9. Repairs made to the note

**No wrong statement was found.** Every numerical and logical claim in
`x10-o3-step-506.md` was independently recomputed and confirmed; the
proofs of Lemma ZERO-LAG and Lemma HIGH-ID re-derive correctly; the scopes
stated in the note (regime `G >= L`, `r = 0`, `m >= 2d`, `k in [h+1,d-1]`)
are respected. Consequently no narrowing or dated repair is required.

The only scope caveat worth recording explicitly (already explained in the
note, Sec. 2.3): block F checks the sharp range at `L = Lmin(m)` for each
`m <= 24` and extends it to every allowed `L` by the monotonicity argument
(`V_low` decreases in `L`; `P` and the end swaps stay in `V_low`). This
extension is an argument, not an additional enumeration; it is correctly
flagged in the note.

## 10. Ledger

**Question.** Packet #506/O3, exactly `eps = 1/20`: independently audit the
`x10-o3-step-506.md` note — step (a) refuted at `m = 25`, step (b) refuted
at `m = 31`, sharp range `m <= 24`, Lemma ZERO-LAG, Lemma HIGH-ID, and the
consequences for `C2-ROT` and `O3`.

**Result.** All 8 items **PASS**. The independent from-scratch verifier
reproduces 34849 exact checks. Step (a) and step (b) are confirmed refuted
with exact witnesses; the sharp range is confirmed for `m <= 24`; Lemma
ZERO-LAG and Lemma HIGH-ID are confirmed (proofs re-derived, exact tests
pass); `C2-ROT` and `O3` stay OPEN, no leaf upgraded, no earlier merged
theorem contradicted. No repairs to the note were needed.

**Epistemic class.** Analytical proofs for Lemma ZERO-LAG and Lemma
HIGH-ID (re-derived independently); exact finite computation for the two
refutations (complete counterexamples), the sharp range (complete for the
stated `m <= 24` range), and HIGH-SPEC (finite instances only). Computation
is evidence, not a general lower bound. No Lean, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; the all-words fibre
convention; exact arithmetic; `5m < 6L`; binary alphabet in the finite
sections; `G >= L` in Secs. 2–4; `m >= 2d` in Sec. 5; no primitivity or
unborderedness required in the combinatorial statements.

**Evidence.** `verify_506_x10_o3_step_audit.py` (34849 exact checks, `OK`,
about 7 s), written from scratch with no code shared with
`verify_506_x10_o3_step.py`; the note's own verifier
`verify_506_x10_o3_step.py` (34849 checks, `OK`) rerun and confirmed.

**Failed approaches.** None new; the note's stated failed approaches are
correctly recorded and independently plausible (each is an exact obstruction,
not a lower bound).

**Recommended next packet.** Classify the lag-valid rotations beyond the
end-swap orbit (witnesses at `m = 31`, `d = 4`: `k = +-2`; at odd `m` in the
alternating families, `d = 2`: `k = +-2d`); derive their defect shape and
determine whether they exhaust the lag-valid rotations; prove `C2-ROT`
(non-rotation exclusion) with the full lag set; prove the `K` equations of
Lemma HIGH-ID imply the multiset identity (start with `K = 1`); then `c >= 3`.

**Branch and commit.** `research/506-s50-o3stepaudit-20261217`, based on
`origin/optimal-noisy`, merged with `origin/research/506-s50-o3step-20261216`
(tip `2cfdec11`).

Overall for merge into `optimal-noisy`: **PASS** (every packet item
independently verified; no repairs needed; `C2-ROT` and `O3` stay OPEN;
no leaf upgraded).
