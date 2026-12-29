# M2 band census at `L >= 400` (`dmin(S) < tau_W(L)`) (#506, exactly `epsilon = 1/20`)

Status: finite sampled census / evidence note. Not a proof. Not a milestone-2
closure claim. No general lower bound. No goal change.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon=1/20`, primitive circular
singleton own-length `L`-spectrum fibres, unknown length `h >= L >= 2`,
branching allowed, `n` iid uniform-start oriented reads of common length `L`,
estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`).

## Question

Run a finite band-truth/candidate census at `L >= 400` for band candidates with
`dmin(S) < tau_W(L)` and test every band class that the committed verifier
mechanically tests (proxies labelled). Report number/kinds of sampled
candidates below the cut-off, which tested classes/proxies they pass/fail, and
what remains open. (Map v2 §6 item 5.)

## Inputs (read)

- [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (especially §3.3, §6)
- [two-block-certificates-506.md](two-block-certificates-506.md)
- [band-end-anchor-506.md](band-end-anchor-506.md)
- [band-two-block-506.md](band-two-block-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Definitions (as used)

- Band: `L < h < 2L`, `L >= 400`.
- `W_x` are cyclic `L`-windows; `dmin(S) = min_{x != y} Hamming(W_x, W_y)`.
- `tau_W(L)` is the Theorem WS threshold from
  [list-completeness-map-506.md](list-completeness-map-506.md) §3.1
  (`tau_W(L) = ceil(450*Delta/196)`, with `Delta` the least integer satisfying
  the Bernstein condition there). Values used here: `tau_W(400)=131`,
  `tau_W(456)=143` (script also sanity-checks `tau_W(1000)=200`).
- A sampled "below-cutoff band candidate" means a generated primitive cyclic
  word with `L < h < 2L` and `dmin(S) < tau_W(L)`. C_506 singleton-fibre
  membership is **not** verified by this census (no exhaustive spectrum-
  uniqueness check). Primitivity is checked.

## Method

Script: [verify_506_m2_band_census.py](verify_506_m2_band_census.py)
(`python3 -I`, stdlib only). It computes `dmin` exactly by O(h^2) pairwise
Hamming over cyclic L-windows (with a small stdlib `ctypes` C-hamming
acceleration when a C compiler is available; pure-Python fallback), computes
`tau_W(L)` by the map's exact integer formula, and tests each sampled candidate
against the classes/proxies implemented in the script.

Sampled parameter set (small, for feasible pure-Python runtime): `L=400,h=420`
and `L=456,h=480` (`n_random=2` per bucket).

Sampled families (generated, then canonical-rotation deduped and
primitivity/band filtered): `random`; `near-constant-{1,2,4,8,20}def` (one
sample each); `exact-period-{2,3,5}` and `near-period-{2,3,5}-e{1,4,16}`;
`near-pth-power-e{0,2,8}` for `p in {2,3}` when `h % p == 0`;
two-run `A^x C^(h-x)` / perturbed for `x in {h/2, L-1}`; `low-dmin-gap{1,5,h/3}`;
`low-D-shift{1,h/2,h-L}`.

### Band classes/proxies actually tested by this script

Mechanical (exact as implemented):

| Name in script | Test implemented | Note |
|---|---|---|
| `WSEP row 25` | `dmin >= tau_W(L)` (reported as `in_WSEP = not below_tau_W`) | full WS threshold comparison |
| `H_gamma3 row 27` | `dmin >= tier_gamma3(L)` where `tier_gamma3(L)=8L/25-1` for `400<=L<1000` | threshold test |
| `BALC_{2..6}` row 43 | actual `BALC_Q` certificate test for `Q=2..6`: regime `L<h<6L/5`, find divisor `d<=Q` of `h` whose off-grid shifts all satisfy `D(S,shift) >= 2*(h-L)+12*(Q+1)*a_h(h)` | mechanical certificate test; returns false outside regime / when no such divisor exists |

Proxies / structural checks (labelled):

| Name in script | Proxy/test implemented | Limitation |
|---|---|---|
| `H_GEM_proxy` row 41 | regime `L < h < 4L/3` AND `unique_short_marker(s,L)` (unique short window / unique 2-point / unique 3-point pattern up to the script's small search bounds) | proxy: not the full GEM certificate test from the map |
| `H_NP_16` row 40 | `in_H_NP(s,L,P=16)`: requires band regime and `L>=456`; checks `L-1` windows unique; builds cyclic `L`-window Hamming graph with `kappa=2*tau_N(L)`; rejects if any pair has distance in `[2*tau_N,3*tau_N)`; requires closed-neighborhood components to be cliques/consistent and of size `<=16` | mechanical implementation of the coded H_NP condition; not a proof of map-level H_NP equivalence and not the old note's "NP0 small-shift obstruction" proxy |
| `H_MR_proxy` row 39 | majority letter count `> h/2` and existence of a unique defect pattern of arity 1, 2, or 3 involving a non-majority symbol (within the script's search bounds) | coarse proxy; not the real H_MR branch test |
| `H_RM_proxy` rows 44/45 | structural XREP-RM check on non-run `(L-1)`-windows: computes `k_S`, max occurrence, run/non-run window counts, R2 fails (`occ>4` for a non-run window), R1 fails (no `k_S`-mer certificate). Pass means `R2_fail_count==0 and R1_fail_count==0` | structural/proxy only; XREP-RM is a `2L<=h<K` regime in the map (not band), so this is informative only, not a band listing decision |

Not tested by this script (despite being discussed in the map): `B_R1*` row 16,
`class (A)` row 17, `BALC_1` row 18, `D1` row 28, `W_band` row 26, `LWSEP`
row 42. The script's "listed by proxy" aggregate is only
`H_NP_16 or H_MR_proxy or H_GEM_proxy or BALC_2_6 or H_gamma3 or H_RM_proxy`.

## Results (actual script output)

Command:

```text
python3 -I docs/research/verify_506_m2_band_census.py
```

Recorded output (this repair run):

```text
L=400 h=420 tau_W=131 sampled=28 below_tau_W=26 unlisted_proxy=0
L=456 h=480 tau_W=143 sampled=29 below_tau_W=27 unlisted_proxy=1
===
TOTAL sampled_primitive=57 below_tau_W=53 below_unlisted_by_proxy=1
overall_below_kinds: {'two-run-perturbed': 4, 'near-constant-1def': 2, 'near-constant-2def': 2, 'near-constant-4def': 2, 'near-constant-8def': 2, 'near-constant-20def': 2, 'near-period-2-e1': 2, 'near-period-2-e4': 2, 'near-period-2-e16': 2, 'near-period-3-e4': 2, 'near-period-3-e16': 2, 'near-period-5-e4': 2, 'near-period-5-e16': 2, 'near-2th-power-e2': 2, 'near-2th-power-e8': 2}
overall_fail_counts_among_below: {'H_NP_16': 53, 'BALC_2_6': 53, 'H_gamma3': 53, 'H_MR_proxy': 35, 'H_RM_proxy': 2, 'H_GEM_proxy': 1}
unlisted_examples_count=1
  ex: {'L': 456, 'h': 480, 'dmin': 2, 'tau_W': 143, 'kind': 'near-period-3-e4'} max_occ 1 R1_fail 480 R2_fail 0 J0 True run_win 0 k_S 27
sanity: const_below True 0 random450_below False 268
OK
```

### Interpretation of this run

- Sampled primitive band candidates: 57. Below cut-off (`dmin < tau_W`): 53.
- The script's "listed by proxy" aggregate covered 52/53 below-cutoff
  candidates in this run; 1 remained unlisted by those implemented
  tests/proxies.
- The unlisted example was `near-period-3-e4` at `L=456,h=480` with
  `dmin=2 < 143`; its RM structural info was `max_occ=1, R1_fail=480,
  R2_fail=0, J0=True, run_win=0, k_S=27`. This is evidence only (one sampled
  candidate, no C_506 membership check, and RM/H_NP/MR/GEM are proxy/structural
  here).
- Fail counts among below-cutoff candidates in this run: `H_NP_16` failed 53,
  `BALC_2_6` failed 53, `H_gamma3` failed 53, `H_MR_proxy` failed 35,
  `H_RM_proxy` failed 2, `H_GEM_proxy` failed 1. (A "fail" here means the
  script's implemented test/proxy did not pass.)

## What this shows (evidence, not proof)

1. The committed verifier runs at `L>=400` on a small sampled band-candidate set
   and computes `tau_W`, exact `dmin`, and the six implemented class/proxy
   checks above.
2. In this sampled run, below-`tau_W` band candidates are common (53/57), which
   is consistent with the map's expectation that many low-`dmin` near-periodic
   candidates lie below the WS cut-off.
3. The implemented proxy aggregate does not list every sampled below-cutoff
   candidate (1/53 unlisted in this run). That unlisted case is only a sampled
   candidate with a proxy gap; it is not a C_506 witness.

## What this does NOT show

- No proof that any sampled candidate is in `C_506(L)` (singleton L-spectrum
  fibre). C_506 membership was not exhaustively checked.
- No proof that `U(a) ∩ band` is nonempty.
- No proof that H_MR/GEM/BALC/LWSEP/NPOW0/XREP-RM (map-level real classes)
  fail or hold on these candidates; several checks are proxies/structural and
  some map classes are not tested.
- No exhaustive census, no general lower bound, no closure of M2, no change to
  #506.

## Classes not fully mechanically decided here

- `H_MR` (row 39): needs the real majority-relay branch test.
- `H_NP/NPOW0` (row 40): needs the real near-power branch test / map-level
  equivalence check; the script implements a coded H_NP graph/component test.
- `H_GEM` (row 41): needs the real gem certificate test.
- `LWSEP` (row 42): not implemented; map notes absorption in band by WSEP.
- `BALC_{2..6}` (row 43): script has a mechanical BALC_Q certificate test but
  it only applies in the narrow regime where the test's conditions hold; this is
  not a full map-level BALC coverage proof.
- `B_R1*`, `class (A)`, `BALC_1`, `D1`, `W_band`: not tested by this script.
- `H_RMs/H_RMm` rows 44/45: regime `2L<=h<K`, not band; RM proxy is structural
  only.

## Recommended next packet

1. For the unlisted near-period candidate(s), run real NPOW0/H_MR/GEM branch
   criteria (faithful implementations) and, separately, attempt a small C_506
   singleton-fibre membership check before calling anything a witness.
2. Add optional cheap tests for D1/W_band/B_R1*/classA/BALC_1 if they can be
   stated exactly, keeping proxy labels explicit.
3. If a larger census is wanted, run it as a recorded batch job and commit the
   exact output; do not hand-edit counts.

## Ledger

**Question.** For M2 #506 (exactly epsilon=1/20), census band candidates at
L>=400 with `dmin(S) < tau_W(L)` and test implemented band classes/proxies.

**Result.** The repaired verifier/script pair is internally consistent. A small
feasible sampled run (`L=400,h=420`; `L=456,h=480`; 57 sampled primitive
candidates, 53 below `tau_W`) found 1 below-cutoff candidate not listed by the
script's implemented proxy aggregate (`near-period-3-e4`, `L=456,h=480`,
`dmin=2`). No M2 closure claim and no C_506 witness claim.

**Epistemic class.** Finite sampled computational evidence. Not exhaustive. Not
a proof. C_506 singleton-fibre membership not verified.

**Assumptions.** Scope lock #506, epsilon=1/20 only. `tau_W` formula as in
map-506 Theorem WS / map-v2 §3.1. Class/proxy tests are exactly those
implemented in `verify_506_m2_band_census.py` and are labelled as
mechanical/proxy/structural above.

**Evidence.** `python3 -I docs/research/verify_506_m2_band_census.py` (exit 0,
`OK`; output recorded above in this note). `python3 scripts/check-research-docs.py`
passes.

**Failed approaches.** The original source note reported parameters/families/
counts not produced by the committed script and mislabeled several
classes/proxies (audit R-M2BC-1/R-M2BC-2). Repaired by making the note match the
actual script/output and by making the script feasible at L>=400.

**Recommended next packet.** Real NPOW0/H_MR/GEM branch tests plus a C_506
membership check for the unlisted sampled candidate(s), if pursued.
