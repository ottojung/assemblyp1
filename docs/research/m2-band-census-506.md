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

Run a finite band-truth census at `L >= 400` for band candidates with
`dmin(S) < tau_W(L)` and test every band class mechanically (where
mechanically testable; proxies are labelled). Report number/kinds of band
truths/candidates below the cut-off, which band classes they fail, and what
remains open. (Map v2 §6 item 5.)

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
  the Bernstein condition there). Values: `tau_W(400)=131`, `tau_W(500)=147`,
  `tau_W(1000)=200`.
- `U(a) ∩ band = {S in C_506 : L < h < 2L, dmin(S) < tau_W(L)} \ (H_NP(L,16) ∪ H_MR ∪ H_GEM ∪ BALC_{2..6} ∪ H_gamma3 ∪ H_RMs ∪ H_RMm)` (map v2 §3.3, proved set algebra).

"C_506 band truth" below means a sampled band candidate intended to represent
that form; C_506 singleton-fibre membership is **not** exhaustively verified by
this census (a finite spectrum-uniqueness check is not performed). Primitivity
is checked. Results are finite evidence only.

## Method

Script: [verify_506_m2_band_census.py](verify_506_m2_band_census.py)
(`python3 -I`, stdlib only). It computes `dmin` exactly by O(h^2) sliding-window
Hamming over cyclic L-windows, computes `tau_W(L)` by the map's exact integer
formula, and tests each candidate against band-relevant classes.

Sampled families (per map v2 §6 item 5 and §3.3 named witnesses): `S_GP`-style
near power, B2/SHADOW-like, one/two/three-defect near-constant, two-defect
repeated-context, four-defect mirror shapes `{0,d,2d,4d}` and `{0,d,3d,4d}`,
SHADOW-like run/sep/run words, near powers with extra shifts, random
near-periodic (period q with few edits), and random generic controls.

### Band classes tested

Mechanical (exact from stated threshold/definition in this script):

| Class | Test | Note |
|---|---|---|
| `WSEP` row 25 | `dmin >= tau_W(L)` | full threshold test |
| `B_R1*` row 16 | R1 and `dmin >= 2L/5-1` | threshold+regime |
| class (A) row 17 | R1 and `D(S) >= 2(h-L)+5a_h` | structural (uses `D(S)`) |
| `B_gamma3` row 27 | `dmin >= tier(L)` tiers `(8L/25-1,29L/100-1,13L/50-1)` | threshold |
| `D1` row 28 | singleton non-constant letter | structural count |
| `W_band` row 26 | `dmin >= 2L/5-1` | absorbed-in-band threshold |

Proxies (labelled; not full branch decisions):

| Class | Proxy | Limitation |
|---|---|---|
| `BALC_1` row 18 | RET-A containment in class (A) | proxy only |
| `H_MR` row 39 | almost-constant defect-count proxy (`<=4` defects) | coarse; real H_MR is broader/different |
| `NPOW0/H_NP` row 40 | small-shift obstruction: min_q `D(S,q) < tau0_ub(L)` | FAIL = COP/near-period obstruction detected (not listed by NPOW0); PASS = no obstruction detected by this proxy (not a listing proof) |
| `GEM` row 41 | regime check (`h < 4L/3`) only | full GEM test not implemented |
| `LWSEP` row 42 | not implemented; reports map absorption `H_LW∩band ⊆ H_WS` | full tau_LW not implemented |
| `BALC_{2..6}` row 43 | regime/emptiness check (`h < 9.6e5 => empty on band`) | full BALC not implemented |
| `XREP-RM` rows 44/45 | structural info only (kS, unique kS-mers, runs) | regime 2L<=h<K, not band; informative only |

## Results (finite sampled census)

### L=400 (`tau_W=131`)

- Candidates: 64. Below cut-off (`dmin < tau_W`): 61. Above: 3.
- Above cut-off kinds: random generic (3) — as expected.
- Below cut-off kinds: `S_GP_near_power` (1), `shadow_like_band` (1),
  `one_defect_near_constant` (3), `two_defect_near_constant` (2),
  `two_defect_near_constant_repeated_context` (1), `three_defect_near_constant` (2),
  `four_defect_mirror_shape` (30), `shadow_like` (4),
  `near_power_extra_shift` (12), `random_near_periodic` (5).

Class outcomes on below-cutoff candidates (61):

| Class | Fail | Pass | Meaning |
|---|---:|---:|---|
| WSEP row 25 | 61 | 0 | all below cut-off by construction |
| B_R1* row 16 | 61 | 0 | no R1 dmin>=2L/5-1 witness in sample |
| classA row 17 | 61 | 0 | no separated-length-certificate witness |
| BALC_1 row 18 proxy | 61 | 0 | proxy via classA |
| B_gamma3 row 27 | 61 | 0 | no tier threshold met |
| D1 row 28 | 58 | 3 | only singleton-defect candidates pass |
| H_MR row 39 proxy | 17 | 44 | near-constant/low-defect pass coarse proxy; periodic/random-near-periodic fail |
| NPOW0/H_NP row 40 proxy | 61 | 0 | all have NP0 small-shift obstruction (D(S,q) < tau0_ub); none listed by this proxy |
| GEM row 41 proxy | 61 | 0 | regime/full test not decisive/listing |
| LWSEP row 42 proxy | 61 | 0 | not implemented / absorbed in band |
| BALC_{2..6} row 43 proxy | 61 | 0 | empty on band for h < 9.6e5 |
| W_band row 26 absorbed | 61 | 0 | threshold not met |

Below-cutoff candidates with **no passing class at all** (17): all 12
`near_power_extra_shift` and all 5 `random_near_periodic` samples.

### L=500 (`tau_W=147`)

- Candidates: 63. Below cut-off: 60. Above: 3 (random generic).
- Below-cutoff kinds: same family mix (30 four-defect mirror, 12 near-power
  extra shift, 5 random near-periodic, 4+1 shadow-like, 3+2+1 near-constant,
  1 S_GP, 2 three-defect).
- Class outcomes match L=400: WSEP/B_R1*/classA/BALC1/gamma3/GEM/LWSEP/BALC2-6/W_band
  fail on all below-cutoff; D1 passes 3; H_MR proxy passes 43, fails 17;
  NPOW0 proxy detects NP0 obstruction on all 60.
- No-passing-class candidates (17): all 12 near-power-extra-shift + 5 random-near-periodic.

### L=1000 spot check (`tau_W=200`, limited)

| Candidate | h | dmin | Classes passed (mechanical/proxy) | Notes |
|---|---:|---:|---|---|
| B2_exact_h1600 (SHADOW-like band) | 1600 | 0 | H_MR proxy only | has NP0 obstruction (q=501,D=3); max run 1098; unique 33-mers 66/67 |
| S_GP_h1998 | 1998 | 0 | H_MR proxy only | NP0 obstruction (q=999,D=2); two long A-runs |
| one_defect_h1100 | 1100 | 1 | D1, H_MR proxy | NP0 obstruction (q=1,D=2) |
| four_defect_0d2d4d_h1100_d200 | 1100 | 3 | H_MR proxy only | NP0 obstruction (q=200,D=7) |
| shadow_like_h1600 | 1600 | 0 | H_MR proxy only | NP0 obstruction (q=501,D=3) |

## What this shows (evidence, not proof)

1. **Below-cutoff band candidates are easy to generate at L>=400.** For the
   sampled families suggested by map v2 §6 item 5, 61/64 (L=400) and 60/63
   (L=500) candidates have `dmin < tau_W(L)`; only random generic controls were
   above the cut-off.
2. **Every sampled below-cutoff candidate has an NP0 small-shift obstruction**
   (`D(S,q) < tau0_ub(L)` for some q), so the NPOW0/separated listing route is
   obstructed for these samples (proxy). This is consistent with map v2 §3.3's
   "near-period" structure (Corollary WS-1).
3. **No sampled below-cutoff candidate is listed by the threshold/structural
   band classes tested** except D1 on singleton defects and the coarse H_MR
   almost-constant proxy on low-defect near-constant words. No sample passed
   WSEP, B_R1*, classA, BALC1 proxy, B_gamma3, GEM proxy, LWSEP proxy,
   BALC_{2..6} proxy, or W_band.
4. **The hard residual in this sample is near-power / random near-periodic
   candidates with NP0 obstruction and no passing class** (17/61 at L=400,
   17/60 at L=500). These are exactly the "near powers with extra shifts" /
   random near-periodic cases named by the map.
5. **The four-defect mirror shapes and SHADOW-like samples also fail all tested
   listing classes** (they pass only the coarse H_MR proxy when they are
   near-constant, otherwise none), consistent with map v2 §3.3's open/witness
   discussion.

## What this does NOT show

- No proof that any sampled candidate is in `C_506(L)` (singleton L-spectrum
  fibre) except where already known from cited notes. C_506 membership was not
  exhaustively checked.
- No proof that the band open set `U(a) ∩ band` is nonempty (that would need a
  C_506 member outside every real band class, with full branch checks).
- No proof that H_MR/GEM/BALC/LWSEP/NPOW0/XREP-RM fail on these candidates;
  several checks are proxies or regime/emptiness checks only.
- No general lower bound, no closure of M2, no change to #506.

## Classes not fully mechanically decided here

- `H_MR` (row 39): needs the real almost-constant/majority-relay branch test.
- `NPOW0/H_NP` (row 40): needs the real near-power branch test (the proxy only
  detects NP0 obstruction).
- `GEM` (row 41): needs the gem-ambiguity certificate test.
- `LWSEP` (row 42): needs `tau_LW(L,h)` and the LWSEP test (map notes it is
  absorbed in band by WSEP; still not a listing certificate for below-cutoff).
- `BALC_{2..6}` (row 43): empty on band for `h < 9.6e5` by map §3.3; full
  certificate not implemented.
- `H_RMs/H_RMm` rows 44/45: regime 2L<=h<K, not band; not applicable.

## Recommended next packet

1. For the no-passing-class near-power/random-near-periodic candidates, run the
   real NPOW0/H_NP and H_MR branch criteria (or a faithful implementation) to
   determine whether any are actually listed; if not, attempt to certify C_506
   membership for one explicit witness.
2. Extend the census with a C_506 singleton-fibre check for small
   representative candidates (or a documented proxy) so "band truth" is not just
   "band candidate".
3. Add a mechanical LWSEP/tau_LW computation (even though absorbed in band) and
   a real GEM/BALC regime calculator for completeness of the class table.

## Ledger

**Question.** For M2 #506 (exactly epsilon=1/20), census band candidates at
L>=400 with `dmin(S) < tau_W(L)` and test every band class mechanically.

**Result.** Finite sampled census at L=400,500 (and L=1000 spot check) found
61/64 and 60/63 below-cutoff candidates across the map-suggested families
(near-constant with repeated contexts, near powers with extra shifts,
SHADOW-like, four-defect mirror shapes, random near-periodic). All sampled
below-cutoff candidates fail WSEP/B_R1*/classA/BALC1-proxy/B_gamma3/W_band and
show NP0 small-shift obstruction (proxy). D1 passes only singleton defects;
coarse H_MR proxy passes low-defect near-constant cases; 17/61 (L=400) and
17/60 (L=500) near-power/random-near-periodic candidates have no passing class.
No M2 closure claim.

**Epistemic class.** Finite sampled computational evidence. Not exhaustive. Not
a proof. C_506 singleton-fibre membership not verified.

**Assumptions.** Scope lock #506, epsilon=1/20 only. `tau_W` formula as in
map-506 Theorem WS / map-v2 §3.1. Band class definitions as named in map v2
§1.1/§3.3; several classes tested by proxies (labelled).

**Evidence.** `python3 -I docs/research/verify_506_m2_band_census.py` (exit 0,
self-checks pass). Output recorded in this run.

**Failed approaches.** None (census packet). The first verifier draft had an
inverted NPOW0-proxy direction (counted obstruction as a pass); corrected to
report obstruction explicitly.

**Recommended next packet.** Real NPOW0/H_MR/GEM/LWSEP branch tests on the
17 no-passing-class near-power/random-near-periodic candidates, plus a C_506
membership check for one explicit witness.
