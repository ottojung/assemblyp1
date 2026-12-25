# HIGH-P explicit open witness (period above `p_R(L)`, below `L/2`) (#506, exactly `epsilon = 1/20`)

Status: research note; witness-facts record only; not Lean-checked. 2026-12-25,
written against `origin/optimal-noisy` at `98e934b26` (read-only clone). It
records the explicit HIGH-P witness named in
[periodic-run-counts-506.md](periodic-run-counts-506.md) §8 and in
[list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3.4 as a
concrete open witness with verified parameters. It makes no list-completeness
claim, no contest claim, and no milestone-2 completion claim. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels:
[proved] means a direct finite computation or a direct consequence of the cited
audited definition; [imported] means cited from the named audited note.
Links are relative to `docs/research/`.

## 1. Witness HIGH-P (explicit)

Parameters (fixed):

- read length `L = 1000`;
- genome length `h = 5100` (so `2L <= h < K`, the long range used by the map);
- noise/rate context is the #506 scope lock only (`epsilon = 1/20`); this note
  states witness facts and does not use the noise rate.

Deterministic construction [proved, reproduced by
[verify_506_highp_witness.py](verify_506_highp_witness.py)]:

1. `rng = random.Random(50642)`.
2. `base` is 4000 letters drawn as `rng.choice("ACGT")`, in order.
3. `P` is the first primitive word of length 300 drawn as `rng.choice("ACGT")`
   from the same `rng` (the same generator continues after `base`).
4. `S = base[:2000] + P^inf[0, 1100) + base[2000:]`, where
   `P^inf[i] = P[i mod 300]`.

This gives `|P| = 300`, `|S| = 5100`, and one planted periodic stretch of
length 1100 starting at position 2000 in `S`.

## 2. Verified facts

The following are checked by [verify_506_highp_witness.py](verify_506_highp_witness.py)
(standard library, `python3 -I`); `--mutate` makes every mutated check fail.

| Fact | Value | Status |
| --- | --- | --- |
| `L`, `h`, `|P|` | `1000`, `5100`, `300` | [proved] |
| `P` primitive | yes | [proved] |
| `S in C_506(L)` (compacted BEST / `rr_analysis` class test) | yes | [proved] |
| `p_R(L) = floor((L-1-floor(L/2))/2)` | `249` | [proved] |
| `p_high(L) = floor((L-1)/2)` | `499` | [proved] |
| period of planted stretch | `300`, so `p_R(L) < 300 <= p_high(L)` | [proved] |
| `dmin(S) = min_{x!=y} Hamming(W_x,W_y)` | `149` (witnessed at shift `d=300`, start `x=1971`) | [proved] |
| `tau_LW(1000,5100)=tau_3(1000)` | `223` | [proved] |
| `tier(1000)` (`H_gamma3`, `1000 <= L < 4000`) | `29*L/100 - 1 = 289` | [proved] |
| `2L/5 - 1` (`W_band` threshold) | `399` | [proved] |
| outside `H_LW`, `H_gamma3`, `W_band` | `149 < 223, 289, 399` | [proved] |
| low-threshold run class count (`tau = p_R(L)`) | `J = 0` | [proved] |
| low-threshold (R1) | fails (`r1 = False`) | [proved] |
| high-threshold member test (`tau+ = p_high(L)`) | member of `H_RR+(L)`, `r7 = True`, `J = 1` | [proved] |

The low-threshold / high-threshold classification and the `rr_analysis` test are
the ones implemented by the audited verifier
[verify_506_periodic_run_counts.py](verify_506_periodic_run_counts.py) and used
by [periodic-run-counts-506.md](periodic-run-counts-506.md) §8 [imported].

## 3. Meaning (narrow)

HIGH-P is a concrete witness for the "period above `p_R(L)` and up to `L/2`"
obstruction recorded in periodic-run-counts-506 §8 [imported]: at the low
threshold `p_R(L)=249` the planted period-300 stretch is not treated as a run
window and (R1) fails at its first window; at the high threshold
`floor((L-1)/2)=499` the same witness lies in `H_RR+(1000)` and is returned by
the high-threshold XREP-R instance in the periodic-run-counts verifier
[imported: periodic-run-counts-506.md §8 / verify_506_periodic_run_counts.py
block G]. Consequently HIGH-P is outside `H_LW`, `H_gamma3`, and `W_band` by the
verified `dmin`/threshold comparison above [proved], and it is an open witness
for the low-threshold family row but not an obstruction to the proved
high-threshold instance [imported: list-completeness-map-v2-506.md §3.4].

This note does not claim that HIGH-P is outside every merged branch of the full
family beyond the stated threshold rows and the stated low-threshold XREP-R
class; it records the explicit witness facts named above.

## 4. Verifier

[verify_506_highp_witness.py](verify_506_highp_witness.py) reconstructs HIGH-P
from the deterministic construction, recomputes the parameters, checks
`C_506(1000)`, computes `dmin` by the O(h^2) fixed-shift cyclic-window
distance algorithm, computes `tau_LW(1000,5100)` by the LW formula, and checks
the low/high-threshold `rr_analysis` classification. It prints `OK` and exits 0.
With `--mutate` it flips one asserted fact per block and exits 1 after
reporting that every block caught its mutation.

## 5. Evidence / next use

- Source construction and obstruction statement:
  [periodic-run-counts-506.md](periodic-run-counts-506.md) §8.
- Map mention / outside-row facts:
  [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3.4.
- Existing verifier block: [verify_506_periodic_run_counts.py](verify_506_periodic_run_counts.py)
  block G (`HIGHP`).

Recommended next use: when a map/gap-map repair packet records HIGH-P, cite this
note for the concrete parameters and dmin/threshold facts rather than copying
numbers by hand.
