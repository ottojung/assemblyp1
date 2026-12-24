# Independent audit of `x10-o3-phizero-506` (O3 phizero, R1 / X9' near-full branch)

## 0. Scope and verdicts

Audit target (not written by this auditor): branch
`origin/research/506-s50-o3phizero-20261223` at
`9931f713ed851a00a6e1bf081f45bfeaa395c714` (note
[docs/research/x10-o3-phizero-506.md](x10-o3-phizero-506.md), verifier
[docs/research/verify_506_x10_o3_phizero.py](verify_506_x10_o3_phizero.py)).
The note claims the proposed sharpening ("`g_2-1` zero run of `M_j` forces
`Phi = 0`, hence the `g_2-2` pattern") is refuted by exact finite witnesses,
while O3/E16 remain OPEN. This audit was performed from scratch on a branch
based on that target, merged with `origin/optimal-noisy` (already up to date).

Scope lock (read on `origin/optimal-noisy`): #506 milestone 2, exactly
`epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`, branching allowed, `n` iid
uniform-start oriented reads of common length `L`, estimator gets neither `h`
nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. No other noise rates, no
general lower bounds, no milestone completion.

| # | Item | Verdict |
|---|------|---------|
| 1 | Refutation/counterexample correct (zero run does not force `Phi=0`) | **PASS** |
| 2 | Exact finite computations/verifier claims correct and pinned (no vacuous checks); counts/parameters match | **PASS with repairs R-O3PZ-1, R-O3PZ-2** |
| 3 | Imports at audited scope; no new axiom/sorry/admit; O3/E16 remain OPEN; no c=2 closure claimed | **PASS with note R-O3PZ-3** |
| 4 | Exactly `epsilon = 1/20` only | **PASS** |
| 5 | Target verifier runs; independent audit verifier confirms concrete finite claims | **PASS** |

## 1. Item 1 -- refutation

The claimed sharpening (note Sec. 1/6, following the merged O3 chain) is: a
`g_2-1` zero run of the middle block `M_j` at a (primitive) union word forces
`Phi = 0`. A counterexample is a union-span word with `M_j = 0` for
`j < g_2-1` but `Phi != 0`.

Independently recomputed (audit verifier, direct `n_11` count, no code reuse):

- Witness 1: `(q,rho,k) = (7,6,13)`, `g_1 = gcd(7,13)=1`,
  `g_2 = gcd(7,7)=7`, `p = 0000010`. `p` is primitive (`minperiod 7`) and in
  the span `V_1 + V_7 = F_2^7` (kernel/decomposition both confirmed).
  `M = [0,0,0,0,0,0,1]`, so the start zero run holds (`M_0..M_5 = 0`,
  `M_6 != 0`). `Phi = [2,-1,0,0,0,0,-1]`, so `Phi(0)=2=cut_k != 0` and
  `Phi != 0`. This refutes the sharpening as stated (including the primitive
  case).
- Witness 2: `(q,rho,k) = (8,1,13)`, `g_1 = gcd(8,13)=1`,
  `g_2 = gcd(8,12)=4`, `p = 00010001`. `p` is 4-periodic (not primitive,
  `minperiod 4`) and in `V_1 + V_4 = V_4`. `M = [0,0,0,1,-2,1,0,2]`, start
  zero run holds (`M_0..M_2 = 0`). `Phi = [4,-2,0,-2,4,-2,0,-2]`,
  `Phi(0)=4=cut_k != 0`, `sum Phi = 0`. This refutes the broader
  "union-span binary word" form.

Both witnesses satisfy the definitional defect computation (`E_s = D_{s+q}-D_s`
on the `2m` circle at the `d=q` limit instance, `G = rho mod q`,
`G >= 2k+2q`) and the direct `Phi(t)=sum_c f_c f_{c+t}` /
`cut_k = sum_c (p_c-p_{c+k})^2` identities.

Note (non-fatal): witness 1 has `g_2=q` so the span is the whole space
`F_2^q` (the span condition is vacuous). The refutation is still correct; it
just does not exercise a nontrivial span constraint. Witness 2 exercises a
nontrivial span (`V_4`).

## 2. Item 2 -- exact finite computations / pins / non-vacuity

Target verifier run:
- `python3 docs/research/verify_506_x10_o3_phizero.py` -> `OK 4708 checks in 0.5 s, peak 456.2 MB` (after R-O3PZ-2 pin repair; original printed 4704).
- `python3 docs/research/verify_506_x10_o3_phizero.py --mutate` -> `mutations caught 5/5`.

Count decomposition (reconciled): P 700 + S 1524 + R 15 + I 2469 = 4708.
P covers 4 pinned pairs * (2 census pins + 24 primitive checks * 3 + 1 maxlag
+ 100 decomposition checks) = 700. S covers 4 * (100 * 3 identities + start-run
consequence checks) + 4 count pins = 1524 (start-run consequence checks are 160
total, matching pinned counts 64,16,16,64). R covers the two witnesses with
exact M/Phi pins and property checks = 15. I covers 2224 per-entry MID-ID cases
plus 245 decomposition checks = 2469. PINS enforce census (100,24)x4, maxlag
(2,4,4,2), start-run counts (64,16,16,64), and I case count 2224.

Non-vacuity: start-run consequence checks are gated by the start-run predicate
but their count is pinned (64,16,16,64), so omission would fail. Primitive
max-lag is computed over all 24 primitive span words per pair and pinned. The
witness checks are explicit equalities.

Repairs:

- **R-O3PZ-1 (note/reporting).** The note claimed `12.1 MB peak` in three
  places; actual measured peak is ~437-456 MB Python `ru_maxrss` baseline on
  this machine (both target and audit verifiers). Corrected the note to report
  the measured peak and the packet cap (`< 1.5 GB`). This is a reporting
  inaccuracy only; the computation and its result are unchanged.
- **R-O3PZ-2 (verifier pinning).** The target verifier's R block checked the
  refutation properties but did not pin the exact `M`/`Phi` vectors stated in
  the note. Added exact-vector equality checks for both witnesses; updated the
  note's R/total counts (11->15, 4704->4708).

## 3. Item 3 -- imports / scope / status

Imports are at audited scope: the note cites the merged O3 chain
`x10-o3-midid-506` (R-O3MI-1..4), `x10-o3-midhalf-506` (R-O3MH-1..3),
`x10-o3-frontperiod-506` (R-O3FP-1..2), `x10-o3-kuniform-506` (R-O3KU-1..3).
The corresponding review files exist on this branch and record PASS with those
repair IDs. The note uses only repaired/audited forms and does not retry
refuted routes.

No new `axiom`/`sorry`/`admit`/`Admitted` appears in the new note or verifier
(grep checked). No Lean files changed.

O3/E16 remain OPEN; no leaf upgraded; no `c=2` closure claimed; milestone 2 not
complete; `c=3` NOT STARTED (stated in note Secs 0/6/8).

- **R-O3PZ-3 (note, traceability).** The note/packet names "O3/E16 gap-map
  entry (X9' near-full branch R1)" but `docs/research/m2-gap-map-506.md`
  contains no `O3`/`E16`/`phizero`/`midid`/`midhalf`/`frontperiod`/`kuniform`
  entry on this branch or on `origin/optimal-noisy` (searched). No
  `AUDIT-STATUS` quote was added to the gap-map because there is no
  appropriate existing E16/O3 node to annotate without inventing one. The
  O3/E16-open status is preserved by this review and by the note itself.

## 4. Item 4 -- scope lock

The note states `#506 milestone 2, exactly eps = 1/20` throughout and uses
only the `d=q` limit instances / pinned `q=12` pairs described. No other noise
rate, no general lower bound, and no milestone completion is claimed.

## 5. Item 5 -- verifiers

Target verifier: `python3 docs/research/verify_506_x10_o3_phizero.py` passes
(`OK 4708 checks`, `--mutate 5/5`). Audit verifier:
`python3 docs/research/verify_506_x10_o3_phizero_audit.py` passes
(`OK 5460 checks in 1.8 s, peak 437.1 MB`), independently recomputing witnesses,
pinned census/max-lag/start-run data, Phi/cut/M identities, and all 2224
MID-ID cases by direct `n_11` counting and independent span decomposition.
Both are stdlib-only, deterministic, no floating point in decisions.

`python3 docs/research/verify_506_m2_gap_map.py` -> `OK: 1768 gap-map checks passed`.
`python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## 6. Required commands / hygiene

- Target verifier: `OK 4708 checks` (default), `mutations caught 5/5`.
- Audit verifier: `OK 5460 checks`.
- `verify_506_m2_gap_map.py`: OK (1768 checks).
- `scripts/check-research-docs.py`: pass.
- No `axiom`/`sorry`/`admit`/`Admitted` in changed research files.
- O3 remains OPEN; E16 remains OPEN; no c=2 closure; no milestone completion.

AUDIT-STATUS: not added to `m2-gap-map-506.md` because no O3/E16 gap-map entry exists to annotate; adding one would invent structure. O3/E16 remain OPEN.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3PZ-1..R-O3PZ-3 (refutation/counterexample correct and independently reproduced; exact finite claims pinned; note peak-memory figure corrected; verifier R block pinned to exact witness vectors/counts updated; no gap-map E16/O3 node exists so no AUDIT-STATUS line added; O3/E16 remain OPEN; no c=2 closure; no milestone completion).**
