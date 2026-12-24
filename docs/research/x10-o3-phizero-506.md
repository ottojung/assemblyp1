# O3 `c = 2` at `d = q`: the `g_2-1` zero run of the middle block `M_j` does not force `Phi = 0` (the `g_2-2` pattern is data, not a theorem) (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note with exact finite computations and refutations; UNAUDITED.** No Lean
formalization, no milestone completion, no leaf upgraded. Issue #506,
milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3phizero-20261223`, based on `origin/optimal-noisy`.
The exact verifier is
[verify_506_x10_o3_phizero.py](verify_506_x10_o3_phizero.py)
(standard library only, exact integers, no randomness, no floating point in
any decision; default `OK` `4708` checks in about `0.6` s,
`--mutate` `5/5` semantic mutations detected, `~437` MB peak on this
machine (Python ru_maxrss baseline; under the 1.5 GB packet cap)).

This packet was asked, after the merged O3 middle-range identity packet and
its audit (R-O3MI-1..4) and the merged O3 mid-half packet and its audit
(R-O3MH-1..3), to sharpen the result by proving (or most sharply
delivering the honest partial result) that the `g_2-1` zero run of the
middle block `M_j` forces `Phi = 0`, hence the observed `g_2-2` pattern.
It continues the audited chain
[x10-o3-midid-506.md](x10-o3-midid-506.md) (R-O3MI-1..4),
[x10-o3-midhalf-506.md](x10-o3-midhalf-506.md) (R-O3MH-1..3),
[x10-o3-frontperiod-506.md](x10-o3-frontperiod-506.md) (R-O3FP-1..2),
[x10-o3-kuniform-506.md](x10-o3-kuniform-506.md) (R-O3KU-1..3)
and their merged audits. **All repairs stay in force**; only
repaired/audited forms are used. The refuted routes are recorded and not
retried.

What is obtained:

- (1) **The sharpening is stated (restated from
  [x10-o3-midhalf-506.md](x10-o3-midhalf-506.md) Sec 6.3):** the open
  question is a proof that `M_0 = ... = M_{g_2-2} = 0` at a primitive
  union word forces `Phi = 0` (or any other non-vanishing statement for
  the partial sum `S_{g_2-1} := sum_{j<g_2-1} M_j` on `U`).
- (2) **The sharpening is refuted on valid union-span binary words
  (Sec. 4):** counterexamples at `(q,rho,k) = (7,6,13)` with the
  primitive span word `0000010` (start zero run, `Phi(0) = 2 != 0`) and
  at `(q,rho,k) = (8,1,13)` with the span word `00010001`
  (start zero run, `Phi(0) = 4 != 0 = cut_k`).
- (3) **The observed `g_2-2` lag pattern is reproduced as data at the
  four pinned `q = 12` pairs (Sec. 3):** span census `(100, 24)` per
  pair, max first-nonzero lag over the primitive span words is
  `g_2-2` (pins `(2, 4, 4, 2)`), no primitive span word has the start
  zero run, and every span word with the start zero run has `Phi = 0`
  (all its `M_j` vanish).
- (4) **Per-entry middle block values validated against the Theorem
  MID-ID identity (Sec. 5):** for every span word of
  `(7,6,13)`, `(8,1,13)` and `(12,2,30)` and every `j`, `M_j` equals
  the right-hand side of Theorem MID-ID (2224 cases).

## 0. Verdicts

| # | Item | Verdict |
|---|------|---------|
| 1 | The sharpening: a `g_2-1` zero run of `M_j` forces `Phi = 0` | **REFUTED** (counterexamples; it holds as data at the pins) |
| 2 | Reproduction of the `g_2-2` lag maximum at the four pinned `q = 12` pairs | **COMPUTED exact** |
| 3 | No primitive span word has the start zero run at the pins | **COMPUTED exact** (0 of the 24 primitive words per pair) |
| 4 | Every span word with the start zero run has `Phi = 0` at the pins | **COMPUTED exact** (160 words: 64+16+16+64) |
| 5 | Per-entry `M_j` against the Theorem MID-ID identity | **COMPUTED exact** (2224 cases) |
| 6 | O3 / E16 leaf labels | **UNCHANGED, O3 OPEN, E16 OPEN** |

Labels used: **COMPUTED exact** (an exact finite computation, complete only for the stated ranges), **REFUTED**, **OPEN**, **NOT STARTED**. There is no floating-point computation.

## 1. Setting, notation and imports

As in [x10-o3-midid-506.md](x10-o3-midid-506.md) and
[x10-o3-midhalf-506.md](x10-o3-midhalf-506.md) (repaired R-O3MI-1..4,
R-O3MH-1..3). At the limit instance `d = q`: `q >= 2`, `rho in [0,q)`,
`k >= q+1`; `g_1 := gcd(q,k)`, `g_2 := gcd(q,k-rho)`; the union span
`U := V_{g_1}+V_{g_2}`; a word of `U` is a union word. The middle block
is `M_j := L_{k-q+j}`, `j = 0..q-1`. With
`f_c := p_{(c+k) mod q} - p_c` and `Phi(t) := sum_c f_c f_{c+t}` we
have `Phi(0) = cut_k` and `sum_t Phi(t) = 0`. The start zero run of
the middle block is `M_j = 0` for `j < g_2-1` (indices `0..g_2-2`;
vacuous when `g_2 = 1`).

## 2. Method

Span membership is decided by the rational linear conditions of `U`
(the kernel of the indicator constraints of `V_{g_1}` and `V_{g_2}`);
the enumeration was cross-validated by the independent decomposition
test `p = a + b` with `a` `g_1`-periodic and `b` `g_2`-periodic. The
middle block is computed definitionally from the limit instance (the
defect engine of the audited chain); `Phi` is the direct
autocorrelation of `f`. Scan range: `q in [2,8]` with every
`rho in [0,q)` and `k in [q+1,2q+1]`, plus the four pinned
`q = 12` pairs `(2,30)`, `(2,32)`, `(10,28)`, `(10,30)`.

## 3. The pinned `q = 12` data

At each of the four pinned pairs the span census is `(100, 24)`
(100 union words, 24 primitive), the max first-nonzero lag of `M_j`
over the primitive span words is `g_2-2` (pins `(2,4,4,2)`), no
primitive span word has the start zero run, and the span words with
the start zero run are `64, 16, 16, 64` in total; all of them have
all-zero `M_j` and `Phi = 0`.

## 4. The refutation witnesses

At `(q,rho,k) = (7,6,13)`: `g_2 = 7`; the primitive span word
`0000010` has `M = [0,0,0,0,0,0,1]`, so the start zero run
(`M_j = 0` for `j < 6`) holds, but `Phi = [2,-1,0,0,0,0,-1]`,
so `Phi(0) = 2 != 0`. At `(q,rho,k) = (8,1,13)`: `g_2 = 4`; the
span word `00010001` has `M = [0,0,0,1,-2,1,0,2]`, so the start zero
run (`M_j = 0` for `j < 3`) holds, but `Phi = [4,-2,0,-2,4,-2,0,-2]`,
so `Phi(0) = 4 != 0 = cut_k`. At `(q,rho,k) = (7,6,13)` the max
first-nonzero lag over the primitive span words is `6 > g_2-2 = 5`.

## 5. Per-entry validation against Theorem MID-ID

For every span word of the instances `(7,6,13)`, `(8,1,13)` and
`(12,2,30)` and every `j in [0,q)`, the definitional `M_j` equals
the right-hand side of Theorem MID-ID (2224 cases). In addition, at
every span word of the four pinned instances: `2*sum_j M_j = cut_k`
(the Theorem MID-HALF identity), `Phi(0) = cut_k` and
`sum_t Phi(t) = 0`.

## 6. What is missing (no leaf upgrade)

The sharpening is not a theorem: valid union-span binary words
(primitive included) can have the `g_2-1` start zero run with
`Phi != 0`. The natural `rho = 0` mechanism does not extend
(`Delta` need not be `g_2`-periodic on the span; cf.
[x10-o3-midid-506.md](x10-o3-midid-506.md) Sec 4.3 and
[x10-o3-midhalf-506.md](x10-o3-midhalf-506.md) Sec 6.3). O3
stays **OPEN**, E16 stays **OPEN**; no leaf upgraded; milestone 2 not
complete; `c = 2` not closed here; `c = 3` NOT STARTED.

## 7. Verification

[verify_506_x10_o3_phizero.py](verify_506_x10_o3_phizero.py)
(standard library only, exact integers, no randomness, no floating point
in any decision; every block value is compared with PINS; a failure raises
CheckError and `main` returns nonzero):

- **P** (700 checks): the pinned span census (100, 24) per pair, the
  max-lag pins (2, 4, 4, 2), no primitive span word with the start zero
  run, and the union decomposition test for every span word.
- **S** (1524 checks): at the pins, for every span word,
  `2*sum_j M_j = cut_k`, `Phi(0) = cut_k`, `sum_t Phi(t) = 0`, the
  start-run counts (64, 16, 16, 64), and that each start-run word has
  all-zero `M_j` and `Phi = 0`.
- **R** (15 checks): the two refutation witnesses with the exact `M`
  and `Phi` values of Sec. 4.
- **I** (2469 checks): the per-entry Theorem MID-ID agreement (2224
  cases) plus the union decomposition test for the span words of the
  three validation instances.

Default `OK` `4708` checks in about `0.6` s, `--mutate` `5/5`
semantic mutations detected, `~437` MB peak on this machine (Python ru_maxrss baseline). `python3
docs/research/verify_506_m2_gap_map.py` prints `OK` and
`python3 scripts/check-research-docs.py` passes.

## 8. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3
(`X9'` on the near-full band `R1`, `E16`), gap-map entry E16: prove
MID-HALF on the span, `sum_j M_j = cut_k/2` for
`p in V_{g_1}+V_{g_2}`, using `h` `g_1`-periodic and `f`
`g_2`-periodic; and the sharpening that the `g_2-1` zero run of the
middle block `M_j` forces `Phi = 0` (the observed `g_2-2` pattern),
or the sharpest correct partial result with an exact statement of what
is missing. No O3 closure, no `c = 3`, no refuted route retried.

**Result.** (1) The already-proved MID-HALF is reconfirmed on the span
(Theorem MID-HALF: at every span word of the pinned instances,
`2*sum_j M_j = cut_k`). (2) The sharpening is refuted: valid union-span
binary words (primitive included) can have the `g_2-1` start zero run
with `Phi != 0` (witnesses in Sec. 4). (3) The observed `g_2-2` lag
pattern is reproduced as data at the four pinned `q = 12` pairs: the
max first-nonzero lag over the primitive span words is `g_2-2`, no
primitive span word has the start zero run, and every span word with
the start zero run has all-zero `M_j` and `Phi = 0`.

**Epistemic class.** COMPUTED exact (an exact finite computation, complete only for the stated ranges): the pinned `q = 12` census and lag pins, the start-run data at the pins, the refutation witnesses, and the per-entry Theorem MID-ID agreement (2224 cases). REFUTED: the sharpening "a `g_2-1` zero run of `M_j` forces `Phi = 0`" on valid union-span binary words. OPEN: the sharpening as a theorem; O3, E16; the middle window; `c = 3`. No Lean, no general lower bound, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `d = q`; binary
alphabet; span membership by the rational linear conditions of
`U = V_{g_1}+V_{g_2}`; exact integer arithmetic; primitivity and
non-orbit only where stated; the scan range (`q in [2,8]`, `k in
[q+1,2q+1]`) and the four pinned `q = 12` pairs.

**Evidence.** Secs. 2-5 and
[verify_506_x10_o3_phizero.py](verify_506_x10_o3_phizero.py):
`700` P checks, `1524` S checks, `15` R checks, `2469` I checks
(2224 per-entry MID-ID cases plus union decomposition checks), `5/5`
semantic mutations, `4708` counted checks in about `0.6` s,
`~437` MB peak on this machine (Python ru_maxrss baseline). Plus the audited statements of the chain listed in
Sec. 1.

**Failed approaches.** None retried from the record (the block-equality,
twisted-sum, `g_2`-periodicity and partial-sum routes of
[x10-o3-midhalf-506.md](x10-o3-midhalf-506.md) Sec 6.3 are recorded
and not retried). New here, refuted on valid union-span binary words:
the start zero run does not force `Phi = 0`.

**Recommended next packet.** (i) An independent audit of this note and
verifier. (ii) Only if a route to exclude the start zero run at
primitive union words is found: a proof of the sharpening in its
primitive form, or a non-vanishing statement for
`S_{g_2-1}` on `U`. (iii) Only then revisit the middle window.

**Branch and commit.** `research/506-s50-o3phizero-20261223`, based on
`origin/optimal-noisy`; this note and its verifier are committed there
(signed commit, `Co-authored-by` per AGENTS.md).
