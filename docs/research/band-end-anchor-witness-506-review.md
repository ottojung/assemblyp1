# Audit: band `L < h < 2L` end-anchor witness note (#506)

Target: `origin/research/506-s51-endanchorwitness-20261225` at
`48a4a9786222022cdb6649bbd1a6deb9f5d26bfd`
(`research: band end-anchor witness of false XREP-2 candidate head (#506)`).
Audit branch: `research/506-s51-endanchorwitnessaudit-20261225`, based on the target;
`origin/optimal-noisy` is already an ancestor (merge-base `faa843a0fdf2a6732c31325ee746ad52977ae14c`),
so the merge-tree into `optimal-noisy` is clean (fast-forward) with no conflicts.
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2, exactly `epsilon = 1/20`).

## (1) Witness/obstruction statement correct and scoped to band `L < h < 2L`

PASS with repair R-BEAW-1 (proof parenthetical precision).

The note refutes the refutation side of end-anchored completeness for XREP-2
candidate heads in the band. Its central claim, Proposition W, is:

- `L = 1000`, `lambda = 999`, `H_0 = 2L = 2000`, `k = k(H_0) = 34`
  (`b_1 = b_2 = 17`), `k_S = klog(1053) = 31`;
- `S = A^{999} C A^{17} G A^{34} G`, `h = 1053`, primitive, in `C_506(1000)`
  (all `h` cyclic `L`-windows and all `h` cyclic `(L-1)`-windows distinct;
  every vertex of `G_S` has in/out degree 1; the graph is the single cycle
  traversed by `S`);
- `F = S[0, lambda) = A^{999}` occurs once (class `A` present); the true
  `C`-exit `A^{999} C` has count 1 and head `A^{998} C` has count 1;
- for `b = G`, `c(A^{999} G) = 0`, while the existence pattern `B_{0,G}`
  has count 1 at both `k = 34` and `k_S = 31`, with unique anchor `x = 53`;
- this creates the false candidate head `U = A^{998} G` with `c(U) = 0`;
- all contiguous `k`-mers of `U` occur (`A^{34}` count 967 and `A^{33} G`
  count 1 at `k = 34`; `A^{31}` count 973 and `A^{30} G` count 1 at
  `k_S = 31`);
- the fixed end pattern of `U` has count 2 at both `k` values, anchors
  `y = 19, 54`;
- every `Q_s in EA_k(U)` (`s = 0..965` at `k = 34`; `s = 0..968` at
  `k_S = 31`) has cyclic count at least 1 (histograms `930` twos / `36` ones
  at `k = 34`, `933` twos / `36` ones at `k_S = 31`; no zero).

The imported definitions are used as audited:
[band-end-anchor-506.md](band-end-anchor-506.md) (EA_k, EA-cost, EA-select),
[band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2),
[two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, RF,
(R3X), XREP-2 (d3)),
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)
(run classes, `B_{phi,b}`, Lemma TB, (G_B)),
and the scope lock. The note does not edit merged notes or change leaf labels.

Scoping is correct: band only (`L < h < 2L`), candidate heads/run exits only,
refutation side only. Corollary EA-refute fails on U states that `EA_k` and
the fixed end pattern `D_end` do not refute this false head, and that `S`
fails (R3X) at the truth scale because `c(B_{0,G}) >= 1`, `c(F G) = 0`,
`c(U) = 0`, and the only truth-scale `(k_S, lambda)`-pattern (the fixed
end pattern) has count 2. The note explicitly disclaims certificate
completeness for occurring heads, full-span refutation, other proposers, row
membership, lower bounds, band closure, and milestone-2 completion.

## (2) Rerun verifier + `--mutate`

PASS.

- `python3 -I docs/research/verify_506_band_end_anchor_witness.py` =>
  `OK: verify_506_band_end_anchor_witness.py passed (A,B,C,L)` (exit 0).
- `python3 -I docs/research/verify_506_band_end_anchor_witness.py --mutate` =>
  `[A] FAIL`, `[B] FAIL`, `[C] FAIL`, `[L] FAIL`,
  `MUTATE: caught 4/4 blocks` (exit 1).

## (3) Arithmetic/witness claims checked

PASS (spot-checked independently in addition to the verifier).

- `klog(1053) = 31`, `klog(2000) = 34`; `(b_1, b_2) = (17, 17)` at `k = 34`.
- `|S| = 999 + 1 + 17 + 1 + 34 + 1 = 1053`; `1000 < 1053 < 2000`.
- `S` primitive (unique `C` at position 999) and in `C_506(1000)`:
  all `1053` cyclic `L`-windows and all `1053` cyclic `(L-1)`-windows
  distinct; all vertices in/out degree 1.
- `c(A^{999}) = c(A^{999} C) = c(A^{998} C) = 1`; `c(A^{999} G) = 0`.
- Existence pattern `B_{0,G}`: unique anchor `x = 53` (positions `53..86`
  are `A^{34}`; `1018..1051` are `A^{34}`; `1052` is `G`); count 1 at
  both `k = 34` and `k_S = 31`.
- `U = A^{998} G`: `c(U) = 0`; G positions `1017, 1052` give candidate
  anchors `y = 19, 54`, both blocked by the `C` at `999` (and by the `G`
  at `1017` for `y = 54`).
- k-mer counts: at `k = 34`, `c(A^{34}) = 967` (runs `999 + 34` give
  `966 + 1`), `c(A^{33} G) = 1`; at `k_S = 31`, `c(A^{31}) = 973`
  (`969 + 4`), `c(A^{30} G) = 1`.
- Fixed end pattern of `U`: count 2 at both `k` values, anchors `19, 54`.
- `EA_k(U)`: right-block anchors `{19, 54}`; at `k = 34`, counts are
  `2` for `930` offsets and `1` for `36` offsets, minimum 1, no zero;
  at `k_S = 31`, `2` for `933` offsets and `1` for `36` offsets, minimum 1,
  no zero. Full cyclic-scan cross-checks agree.
- `Full(2L)` is false (verifier [A]): `L * 3307^{34} * bitlen(2 * 10^6)
  = 1000 * 3307^{34} * 21` exceeds `32 * 2000 * 3136^{34}`.

## (4) No closure / milestone-2 claim

PASS. The note states "No lower bound, no closure of the band, and no
milestone-2 completion claim", and its ledger's epistemic class is
"Structural proof plus exact finite scans" with no promotion to a general
refutation theorem. It claims only an obstruction for the end-anchored
refutation mechanism on an explicit false candidate head.

## Repairs applied (this audit)

- **R-BEAW-1 (proof parenthetical precision):** in Proposition W(5)'s proof,
  the parenthetical "(For `y_1`, `s = 964,965` block the separator `C` at
  `999`; for `y_2`, `s <= 963` is covered by `y_1`...)" was imprecise:
  `y_2` also matches some offsets with `s <= 963` (for example `s = 946`),
  although those offsets are already certified by `y_1`. The parenthetical now
  states this explicitly. The existence proof and all counts are unchanged;
  the verifier still passes.

## Residual risk / non-claims

- Not Lean-checked (as stated).
- No claim that `EA_k` fails to certify occurring candidate heads; the witness
  is a false head obstructing refutation only.
- No claim about full-span refutation, other proposers, row membership,
  lower bounds, or milestone completion.
- `k = 34` is the algorithm's block length at `H_0 = 2L = 2000`; the
  `k_S = 31` values are recorded only to show the obstruction is not an
  artifact of the scale choice.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-BEAW-1 applied).**