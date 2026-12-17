# Independent audit of `x10-o3-rotcls-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-17, PASS with repairs R-A1 to R-A4.**
The audited packet is [x10-o3-rotcls-506.md](x10-o3-rotcls-506.md) (branch
`research/506-s50-o3rotcls-20261217`, tip `5e0255a9`), with its verifier
[verify_506_x10_o3_rotcls.py](verify_506_x10_o3_rotcls.py), the committed Go
census output
[verify_506_x10_o3_rotcls_census_ge_l_31_32.txt](verify_506_x10_o3_rotcls_census_ge_l_31_32.txt)
and the O3 gap-map entry. This review was written on branch
`research/506-s50-o3rotclsaudit-20261217`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_rotcls_audit.py](verify_506_x10_o3_rotcls_audit.py),
written from scratch for this audit with no code shared with the packet
verifier (different word representation, different helper functions,
different census implementation). Standard library only, exact integer
arithmetic, no randomness in any decision. Fast blocks: `18456` checks in
about `3` s. The heavy census blocks are opt-in: `--census31` (about
`2.5` min), `--census32` (about `4.5` min, `d <= 3`), `--census32all`
(every `d`); they need no new installs (pure Python, peak memory well under
`1 GB`).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | ROT-GEN, ROT-PER, ROT-PER-RES | **PASS with repairs** R-A1 (the `k = 0` parenthetical is false), R-A2 (`Q_s` identity needs `s <= m-k`); ROT-GEN, the positive and negative representatives and the residue sums are correct |
| 2 | N10-ID | **FAIL as printed**, repaired R-A3: the printed identity is false; the corrected identity `D_s = n_10(w,s) - n_10(B,s) - sum_i (w_{m-s+i}-B_{m-s+i})(w_i-B_i)` is proved and checked |
| 3 | ROT-PER-LOW | **PASS**: it is stated as computed for general `k` (not proved), imported for `k = d` at END-LAG's scope; reproduced on 1064 cases with `m <= 18`, `d <= 6`, 598 of them `k != d` |
| 4 | Threshold closure and end-swap closure refutations | **PASS**: both recomputed independently |
| 5 | The explicit `m = 31` non-rotation and the admissibility argument | **PASS**: every listed property recomputed; the admissibility argument is correct and complete |
| 6 | The `m = 31, 32` census and the discarded `m = 33` row | **PASS**: `m = 31` reproduced exactly, `m = 32` reproduced for `d <= 3`, the `m = 33` overflow confirmed by exact `uint64` emulation |
| 7 | Scope | **PASS**: `O3` OPEN, no leaf upgraded, `C2-ROT` in the actual class and `LAG-FIBRE` at `c = 2` stay open, no earlier merged theorem contradicted |
| 8 | The packet verifier | **PASS with caveats**: reruns `30729` checks; mutations are caught in Blocks A, B, C, D, E; Block F's correction term is not exercised (it is identically zero on its range) and the D2 balanced-offset formulation is not distinguished from the raw-offset one |

AUDIT-STATUS: <<item 1 **PASS with repairs** R-A1, R-A2 (ROT-GEN, ROT-PER for 0 < k <= G with q | k and the negative representative, and the residue sums re-derived and checked exactly; the k = 0 parenthetical b = 0 is false, b = Delta ++ 0^G; the Q_s identity needs 1 <= s <= m-k); item 2 **FAIL as printed, repaired** R-A3 (N10-ID is false: m = 13, L = 11, d = 2, u = 01, z = 11111000000, s = 7 gives D = -4 against the printed -3; the corrected identity with (w - B)(w - B) is proved and checked); item 3 **PASS** (ROT-PER-LOW is stated as computed, not proved; 1064 cases reproduced for m <= 18, d <= 6, 598 with k != d; k = d is END-LAG at its audited scope); item 4 **PASS** (threshold refutation m = 25, L = 21, d = 3, u = 110 with V_rot = {0, +-3}, h-d+1 = 2, TOP_2 = 0; end-swap refutations m = 31, d = 4 and m = 33, d = 2 recomputed); item 5 **PASS** (the m = 31 witness is an anagram, all 25 lags vanish with first failure at s = 26, not a rotation, S primitive of period 62, spectrum proportional, P count 2; the admissibility argument is correct: P is not count-1 in g = w, so it refutes C2-ROT only in the normal form and WORDS-LAG stays open); item 6 **PASS** (own census reproduces m = 31: 73/8/1/0 with perL 26:36 27:19 28:11 29:5 30:2, and m = 32 for d <= 3: 40/3/0/0 with all three MULTI lines; the m = 33 uint64 overflow is confirmed by exact emulation: z = P for u = 11111 is BADSPEC only under the truncated arithmetic); item 7 **PASS** (O3 stays OPEN, no leaf upgraded, C2-ROT in the actual class and LAG-FIBRE at c = 2 stay open, no earlier merged theorem contradicted); item 8 **PASS with caveats** (the packet verifier reruns 30729 checks; mutations in A, B, C, D, E are caught; Block F's correction term is identically zero on its range so its sign or removal is not caught, and the D2 balanced-offset mutation is not caught); O3 stays **OPEN**>>

## 1. Method

- Read the packet note, its verifier and the committed census output, and the
  accepted notes it imports.
- Re-derived every proof step by hand.
- Wrote an independent verifier with its own conventions:
  words are tuples of `0/1` integers, circular pair counts are direct sums,
  the census is a fresh bitmask implementation with Gosper enumeration of
  anagrams.
- Tested each mathematical statement on instances, in ranges wider than the
  packet's where the packet range was a loop bound rather than an effective
  range.
- Mutation-tested the packet verifier by running single blocks of edited
  copies (in `/tmp`, never modifying the committed file).
- Ran the packet verifier unchanged: `blocks: A:294 B:1936 C:222 D:1352
  D2:26764 E:59 F:102`, `30729 checks`, `OK`, `2m21s`.

## 2. Item 1: ROT-GEN, ROT-PER, ROT-PER-RES

**ROT-GEN (PASS).** For `z = rot_k(P)`, `A = v z`, `b = A - w`: for `j < d`,
`A_j = v_j = p_{G+j} = p_{r+j}` and `w_j = p_j`, so `b_j = Delta_j`. For
`j = d+t`, `A_{d+t} = z_t = P[(t+k) mod G] = p[(t+k) mod G]` and
`w_{d+t} = p_t`; if `t+k < G` this is `f_k(t)`, and if `t+k >= G` it is
`p_{t+k-G} = p_{t+k-r}` because `G = r (mod d)`, i.e. `f_{k-r}(t)`. Both `f`
depend only on the shift mod `d`. Every step is correct, including `k = 0`.
The audit verifier checks it for every `m <= 16`, `d <= 5`, every `u` and
every `k in [0,G)` (3890 cases), without the `G >= L` restriction, and also
the `k = 0` form `b = Delta ++ 0^G` separately.

**ROT-PER (PASS for `0 < k <= G`, repair R-A1 for `k = 0`).** The positive
representative proof is correct: for `t < G-k`, `q | k` gives `p_{t+k} = p_t`;
for `t >= G-k`, `b_{d+t} = p_{t+k-r} - p_t = p_{t-r} - p_t = -Delta_{t-r}`,
and the position `m-k+t'` with `t' = t-(G-k)` carries `-Delta_{t'}` because
`t - t' = G-k = (r-k) (mod d)` and `Delta` is `q`-periodic. The negative
representative `k = -j`, `q | j`, is also correct: `b = Delta` on
`[0, d+j)` and zero after.

The parenthetical `(for k = 0, z = P and b = 0)` is **false**. For `k = 0`,
`z = P` and `b = Delta ++ 0^G`, which vanishes only when `q | r` (i.e. when
`Delta = 0`). In-regime counterexample: `m = 13`, `d = 2`, `u = 10`
(`q = 2`, `r = 1`), where `b = [-1, 1] ++ 0^11`. The packet verifier's Block B
starts at `k = 1`, so it does not test this. Repair R-A1 applied.

**ROT-PER-RES (PASS with repair R-A2).** The residue sum is correct: the tail
`[m-k, m)` has residue `r + t' (mod d)` at `m-k+t'` since `m-k = r (mod d)`
(as `d | k`), each residue `j = k/d` times, with value `-Delta_{t'}`. The
quadratic-piece proof is correct for `1 <= s <= m-k`: head-head gives
`T_s`; tail-tail gives the truncated autocorrelation; head-tail needs
`g = m-k-s in [0,d)`, and `j` runs over `[m-k-s, d)`.

For `s > m-k` the printed identity is **false**: the head-to-tail pairs still
exist but are no longer of the `TOP` form (the printed indicator is empty
there). In-regime counterexample: `m = 13`, `d = 2`, `u = 10`, `k = 2`,
`s = 12`: `Q_12 = 1`, printed right-hand side `0`. The packet verifier checks
only `s in [1, m-k]` (`range(1, m - k + 1)`), so it does not see this. Repair
R-A2 applied (the statement is narrowed to `1 <= s <= m-k`).

## 3. Item 2: N10-ID (FAIL as printed, repaired R-A3)

The proof's crossing-pair count is wrong: `S = w + B` has `2s` crossing pairs
(`w`-to-`B` and `B`-to-`w`), not `s`, and the circular counts `n_10(w,s)`,
`n_10(B,s)` include wrap-around pairs that are not inside pairs of `S`. The
correct identity is

```
D_s = n_10(w,s) - n_10(B,s) - sum_{i<s} (w_{m-s+i} - B_{m-s+i})(w_i - B_i).
```

The printed identity omits `-sum_i B_{m-s+i}(w_i - B_i)`. It is **false**:
`m = 13, L = 11, d = 2, u = 01, z = 11111000000, s = 7` gives `D_7 = -4`
against the printed `-3` (in the regime `G = 11 = L`). The corrected identity
holds over every random anagram pair tested and over the packet's Block F
range. On Block F's range (`m <= 12`, `d <= 4`, `G >= L`) the correction term
is identically zero (all 102 checks), so Block F passes for both the printed
and the corrected formula and cannot distinguish them; the mutation that
flips the correction's sign is not caught. The stated identity is replaced in
the note by the corrected one, with the corrected proof (R-A3).

## 4. Item 3: ROT-PER-LOW

It is **not** stated as proved: the statement header says "computed here;
`k = d` is Theorem END-LAG", the status paragraph says "computed here and not
proved", and the verdict table says "COMPUTED HERE for general k ... proof for
general k OPEN". The import of the `k = d` case is END-LAG at its audited
scope (`G >= L`), and `TOP` terms only start at `s > G-d`, so the import is
legitimate.

Reproduction: the packet's Block C has `222` cases, as claimed. Its
`instances(16,5)` set has `d in {1,2}` only (the `G >= L` condition forces
`d <= 2`), with `44` cases `k = d` and `178` cases `k != d`; `d = 1` is
trivial (`Delta = 0`). My independent run over `m <= 18`, `d <= 6`, all `u`,
all `q`-orbit `k <= G/2` gives 1064 cases (598 with `k != d`) with no
exception. The "742 cases in session" figure is not reproducible from the
repository and is recorded as session-only evidence.

## 5. Item 4: the two closure refutations

- **Threshold closure.** `m = 25`, `L = 21`, `d = 3`, `u = 110`: `q = 3`,
  `h = 4`, `h-d+1 = 2`, `h < 2d-1 = 5`, and `V_rot = {0, 3, 19} = {0, +-3}`
  while the closure allows only `min(k,G-k) <= 2` with `q | min`, i.e.
  `{0}`. The `TOP` system is non-vacuous and holds: `Delta = [0,-1,1]`,
  `TOP_2 = Delta_2 Delta_0 = 0`. All recomputed independently.
- **End-swap orbit.** `m = 31`, `L = 26`, `d = 4`, `u = 1010`:
  `V_rot = {0, 2, 25}` (so `+-2` is valid, outside `{0, +-4}`). `m = 33`,
  `L = 28`, `d = 2`, `u = 10`: `V_rot = {0, 2, 4, 27, 29}` (so `+-4` is
  valid). Both recomputed; both have proportional spectra for every valid
  rotation.

## 6. Item 5: the explicit `m = 31` non-rotation

`m = 31, L = 26, d = 2, u = 10, G = 29, r = 1, h = 5`:
`5m = 155 < 156 = 6L`, `G >= L`. With
`z = 01101010101010101010101010110`:

- `z` is a multiset permutation of `P` (15 ones each): checked.
- All lags `1 <= s < 26` vanish, and the first nonzero defect is at `s = 26`
  with `D_26 = 1`: checked.
- `z` is not a rotation of `P`; `V_rot = {0, +-2, +-4}` (5 rotations):
  `z` is outside it.
- `S = w + v + z` is primitive with minimal period `62 = 2m`.
- The length-26 spectrum of `S` equals that of `T = w + w` (proportional):
  checked with the multiset of circular windows.
- Hamming distance `4`, with difference `-1, +1, +1, -1` at
  `t = 0, 1, 27, 28` ("double swap at both ends").
- `P` occurs `2` times in the circular `w`.

The admissibility argument is correct and complete: the actual class `C_506`
requires `P` to be a count-1 pattern of the genome `g` (here `g = w` in the
normal form), and `P` occurs twice, so the witness violates a necessary
condition of the class. One violated necessary condition is enough; the note
does not claim it is admissible in any other representation, and it says so
explicitly ("not admissible in the actual `C_506` class"). Therefore it
refutes `C2-ROT` only in the two-arc normal form (which quantifies over all
anagram gap words) and leaves `WORDS-LAG` open. Its spectrum is proportional,
so it does not refute `LAG-FIBRE` either. The note's two scope caveats are
both correct.

The `m = 25` capped-lag double swap of Sec. 4.2 is also reproduced: `cap = 17`,
the six low-valid words are exactly the listed ones, the top failures are
`(18,1), (19,-2), (20,3)`, `V_full = {P}` and `P` occurs `3` times.

## 7. Item 6: the census and the `m = 33` row

I wrote my own census (bitmask words, Gosper anagrams, `int.bit_count`, `u`
one per rotation class by numeric minimum, `bad(z)` the first failing lag,
solution for `L` iff `L <= bad`), validated it on the committed rows
`m = 20` and `m = 25` (exact string match), and then ran:

- `m = 31`: `valid=73 multi=8 nonrot=1 bad=0`, `perL 26:36 27:19 28:11 29:5
  30:2`, and all nine `MULTI`/`NONROT` lines exactly as committed (including
  the six rotation solutions at `L = 26`, `d = 2` and the non-rotation).
- `m = 32`, `d <= 3`: `valid=40 multi=3 nonrot=0 bad=0`, all three `MULTI`
  lines exactly as committed, `perL 27:13 28:11 29:9 30:5 31:2`; since
  `d = 4, 5` have `G <= 28`, every `L >= 29` count already agrees with the
  committed full row (`27:27 28:17 29:9 30:5 31:2`).

Counting convention: the census counts solutions per `L`, so one gap word
valid at several `L` is counted several times (e.g. `P` at `L = 26, 27, 28`);
the numbers above are in the same convention as the committed Go output.

**The `m = 33` overflow.** The searcher stores `2m`-bit words in `uint64`. At
`m = 32`, `2m = 64` and the Go expression `(uint64(1) << 64) - 1` wraps to
`2^64 - 1`, so the rotation mask is exactly all ones and the arithmetic is
exact (I checked `rotr` against exact rotation for all `s` on several words,
including the extremes). At `m = 33`, `2m = 66`: the words are truncated at
construction (`z << (m+d)` loses bits `>= 64`), and `rotr` shifts by
`s % 66`, which is wrong for `s >= 64` and for `66 - s >= 64`. Emulating the
Go `uint64` arithmetic exactly on `m = 33, d = 5, u = 11111, z = P` reproduces
a `BADSPEC` for `z = P` (while the lag check itself does not fail first),
whereas exact arithmetic gives no failing lag and a proportional spectrum.
`z = P` is `w + v + P = w + rot_G(w)`, a rotation of `w + w`, so a bad
spectrum for it is impossible by the slip-count theorem: the overflow
explanation is confirmed. The exact census range of that tool is therefore
`m <= 32`, as the note says.

## 8. Item 7: scope

- `O3` stays OPEN and the `E16` tree entry still has `LABEL: OPEN` (checked
  mechanically).
- No leaf is upgraded: the note never claims a proof of `C2-ROT`,
  `LAG-FIBRE`, `WORDS-LAG` or `O3`, and its verdicts keep them OPEN.
- `C2-ROT` in the actual class stays open (the only known non-rotation is
  inadmissible); `LAG-FIBRE` at `c = 2` stays open and is not refuted (no bad
  spectrum in any computed lag-valid word, rotations and the non-rotation
  included, up to `m = 32`).
- `ROT-CLS` is explicitly a conjecture.
- Imports are used at their audited scopes: END-LAG/END-SPEC in the
  `G >= L` regime and only for end swaps, ROT-BQ at `k = d`, C2-PREF-STRONG
  with `m >= 2d` (the census pruning), ROT-SHIFT with `2d <= m`, ZERO-LAG
  only for its `r = 0` remark, HIGH-ID only as untouched context.
- No earlier merged theorem is contradicted: the non-rotation is beyond the
  `m <= 30` census range, `C2-ROT` was a conjecture, and the repaired ROT-PER
  statements agree with ROT-BQ at `k = d` (the `k = 0` and `s > m-k` issues
  are outside ROT-BQ's audited content).

## 9. Item 8: the packet verifier

Unchanged rerun: `blocks: A:294 B:1936 C:222 D:1352 D2:26764 E:59 F:102`,
`30729 checks`, `OK`, `2m21s`, so the stated count is exact and every block
runs.

Non-vacuity (mutations of single blocks of copies in `/tmp`):

| Mutation | Caught? |
|---|---|
| A: tail shift `(k-r) % d` to `k % d` | yes |
| A: head `Delta` to `0` | yes |
| B: tail `-Delta` to `Delta` | yes |
| B: drop `-TOP` from `Q_s` | yes |
| C: range `G-k+1` to `G-k+2` | yes |
| C: `D_s == 0` to `D_s == 1` | yes |
| D: `min(k,G-k) % q == 0` to `== 1` | yes |
| D: interval step `q` to wrong last element | yes |
| D: spectrum at `L` to `L-1` | **no** |
| D2: balanced `min(k,G-k)` to raw `k` | **no** (equivalent in range) |
| E: witness set `[0,2,25]` to `[0,2,24]` | yes |
| E: Hamming `4` to `3` | yes |
| E: `minperiod(S) == 2m` to `m` | yes |
| E: lags `s < L` to `s <= L` | yes |
| E: `P` count `2` to `1` | yes |
| F: correction sign flipped / correction removed | **no** (term is identically zero on its range) |
| F: printed correction replaced by the correct `(w-B)(w-B)` | no (both hold there) |

The coverage is real but has the two stated weaknesses: Block F does not
exercise the correction term, and Block D's spectrum check is insensitive to
the window length in its range. The effective parameter ranges are smaller
than the loop bounds: Blocks A and B have `d <= 2`, Block C `d <= 2`,
Block D `d <= 3`, Block D2 `d <= 6` (the `G >= L` condition forces this);
D2's `2148` instances are exact.

## 10. Repairs applied to the note

- **R-A1** (Sec. 2.2): the `k = 0` parenthetical is corrected to
  `b = Delta ++ 0^G` (zero iff `q | r`).
- **R-A2** (Sec. 2.3): the `Q_s` identity is narrowed to `1 <= s <= m-k`.
- **R-A3** (Sec. 4.4): N10-ID is replaced by the corrected identity with a
  corrected proof, and the false printed form is documented.
- **R-A4** (Sec. 7): the Block B description no longer claims a residue-sum
  check (it checks the defect shape and the `Q_s` pieces).

The Status line and the epistemic-class line of the note are updated to
record this audit.

## 11. Ledger

**Question.** Is the O3-rotcls packet (`x10-o3-rotcls-506.md`, verifier,
committed census rows, gap-map entry) correct at its stated scope: rotation
defect families, period-family residue/quadratic formulas, low-lag
computation, classification evidence, the `m = 31` full-lag non-rotation,
the `m = 31, 32` census, the discarded `m = 33` row, and the scope?

**Result.** Every mathematical item passes with repairs: ROT-GEN, ROT-PER
(for `0 < k <= G`), ROT-PER-RES residue sums, ROT-PER-LOW as a computed
statement, both closure refutations, the non-rotation witness and its
admissibility argument, the census rows and the overflow reasoning. Two
statements were wrong and are repaired: the `k = 0` parenthetical (R-A1) and
the `Q_s` range (R-A2). One claimed lemma was false and is repaired to a
proved corrected identity: N10-ID (R-A3). One verifier description was
wrong (R-A4).

**Epistemic class.** Independent audit by a different agent with a
from-scratch verifier; analytical re-derivation for the proofs; exact finite
computation for the census and the low-lag statement; the `m = 32` part is
partial by independent code (`d <= 3`) plus exact agreement at `L >= 29`.
Not Lean-checked.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; binary alphabet in
the defect and census sections; `G >= L` (`5m < 6L`) where the note assumes
it; exact arithmetic; `u` one per rotation class in the census (the
documented Go convention).

**Evidence.** [verify_506_x10_o3_rotcls_audit.py](verify_506_x10_o3_rotcls_audit.py)
(18456 fast checks, OK; heavy census modes `--census31`, `--census32`),
the packet verifier rerun (30729 checks, OK), the mutation table of Sec. 9,
and the counterexamples of Secs. 2, 3 and 7.

**Failed approaches.** (i) The printed N10-ID and its crossing-pair proof;
(ii) the unrestricted `Q_s` identity; (iii) the `k = 0` reading `b = 0`;
(iv) the `m = 33` census row; (v) the threshold closure and the end-swap
closure; (vi) `C2-ROT` as a normal-form route to `LAG-FIBRE` (refuted by an
inadmissible witness, so the actual-class statement remains open).

**Recommended next packet.** Make the `m = 31` non-rotation admissible or
prove count-1 excludes it; prove the `q`-orbit necessity of `ROT-CLS` or find
a lag-valid rotation outside it; extend END-SPEC beyond the end-swap orbit to
prove `LAG-FIBRE` at `c = 2` directly; only then the `K = 1` equation of
HIGH-ID.

**Branch and commit.** `research/506-s50-o3rotclsaudit-20261217`, based on
`research/506-s50-o3rotcls-20261217` (`5e0255a9`) with `origin/optimal-noisy`
merged; this review, the audit verifier and the O3 gap-map audit update are
committed there (signed commit, `Co-authored-by` per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-A1-R-A4 (applied on this review branch)**
