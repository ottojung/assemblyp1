# M2 band census unlisted candidate: faithful branch tests (#506, exactly `epsilon = 1/20`)

Status: finite candidate check / evidence note. Not a proof. Not a milestone-2
closure claim. No general lower bound. No goal change.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon=1/20`, primitive circular
singleton own-length `L`-spectrum fibre truths, unknown length `h >= L >= 2`,
branching allowed, `n` iid uniform-start oriented reads of common length `L`,
estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`).

## Question

For the one sampled below-`tau_W` candidate left unlisted by the census
script's proxy aggregate in [m2-band-census-506.md](m2-band-census-506.md)
(`near-period-3-e4`, `L=456`, `h=480`, `dmin=2`, `tau_W=143`), run the
repair-audit recommendation of
[m2-band-census-506-audit-repair.md](m2-band-census-506-audit-repair.md):
faithful real NPOW0/H_MR/GEM branch tests and a separate `C_506`
singleton-fibre membership check, before any witness claim.

## Candidate (deterministically reproduced)

The candidate is reproduced by the same generator/seed as
[verify_506_m2_band_census.py](verify_506_m2_band_census.py)
(`random.Random(50625129)`, `L=456,h=480`, `n_random=2`), selecting the
`near-period-3-e4` candidate.

- `L=456`, `h=480`, `tau_W(L)=143`, `tau_N(L)=152`.
- `s = (CAT)^{160}` with three `A -> G` edits at positions `118, 250, 370`
  (offset 1 mod 3). Hamming distance to `(CAT)^{160}` is 3.
- Letter counts: `C=160, T=160, A=157, G=3`.
- Exact `dmin(S)=2` (cyclic `L`-window Hamming minimum).
- Primitive: yes.

This is the same sampled candidate reported by the census (`dmin=2 < 143`,
kind `near-period-3-e4`). The generator name is `near-period-3-e4` (four edit
attempts), but this deterministic realization has 3 actual point edits.

## Faithful real branch tests

Script: [verify_506_m2_band_census_unlisted.py](verify_506_m2_band_census_unlisted.py)
(`python3 -I`; `--mutate` supported). "Real" here means the branch's actual
home-class/criterion definition is checked, not the census proxy.

### H_MR (real, almost-constant-proposer-506.md Theorem MR)

Home class `H_MR(L)`: `L < |S| < 2L` and (H1) `S` has a letter of strictly
largest count; and (H2) exact anchor rule `B(S)` gives `Q_1` and
`CLOSE(S,Q_1)` returns `S` (as a rotation), or the fallback marker condition
holds (Theorem MR in [almost-constant-proposer-506.md](almost-constant-proposer-506.md)).

- Band: yes (`L=456 < h=480 < 2L=912`), sub-band `j=0`
  (`H_0 = L < h <= (4/3)L = 608`).
- H1 (strictly largest letter count): **FAILS**. Counts are
  `C=160, T=160, A=157, G=3` (C and T tie for largest).
- H2: not evaluated, because H1 is necessary for `H_MR`.

Result: **NOT in `H_MR` (real home class)**. This is decisive by H1 alone.

### H_GEM (real, gap-elimination-markers-506.md)

Marker hypothesis / home class (map row 24, GEM note §1): some labelled pattern
`P` on `r <= 3` distinct offsets `0 = d_1 < ... < d_r <= s_max`,
`s_max = floor(9L/10)`, occurs exactly once around `S` (cyclic). Regime
`L < h < 4L/3` holds (`480 < 608`).

Exhaustive 1-point / 2-point / 3-point search (C-accelerated, deterministic,
first witness reported):

- **PASS (real GEM marker found).**
- Witness (first found by the search order): `r=2`, offsets `(0,120)`,
  letters `(G,G)`, unique occurrence at position `250`, `s_max=410`.

Manual sanity check of the witness: `G` positions are exactly
`{118,250,370}`; `S[250]=G, S[250+120]=S[370]=G` matches; `S[118]=G` but
`S[238]='A'`; `S[370]=G` but `S[490 mod 480]=S[10]='A'`. So the pattern occurs
only at position 250.

Consequence: the census `H_GEM_proxy` (small bounded search) missed this real
GEM witness. The real GEM criterion is satisfied for this candidate.

### NPOW / H_NP (real, near-power-proposer-506.md Theorem NP)

`H_NP(L,P)`, `P=16` (map row 39): `L < h < 2L` and
(L) `L>=456`,
(W1) cyclic `(L-1)`-windows pairwise distinct,
(G) no window pair has Hamming distance in `[2*tau_N(L), 3*tau_N(L))`,
(T) relation `Hamming(W_x,W_y) < 2*tau_N(L)` is transitive,
(P) each window has at most `P-1` other windows at distance below `2*tau_N(L)`.

Computed values (`tau_N(456)=152`, so gap `[304,456)`):

- (L) `L>=456`: PASS.
- band: PASS.
- (W1): PASS (480 distinct `(L-1)`-windows).
- (G): PASS (no pair in `[304,456)`; actual distance multiset from all pairs is
  `d=2:24, d=3:240, d=4:1908, d=5:9552, d=6:26436, d=456:76800`).
- (T): PASS (transitive).
- (P): **FAIL** (`max_degree = 159`, `max_class_size = 160`, `num_classes = 3`,
  so `159 <= 15` is false).

Result: **NOT in `H_NP(456,16)` (real NPOW home class)**. It fails only (P):
the word is a near 160th power (3 cosets of size 160 under shift by 3), far
above the `P<=16` branch cap.

### NPOW0 / H_NP0 (real applicability check)

`H_NP0` (map row 40, Theorem NP0) is defined for `h == L` only. This candidate
has `h=480 != L=456`, so **NPOW0 is not applicable**. The relevant near-power
branch for this band candidate is NPOW / `H_NP` above.

## C_506 singleton-fibre membership check (separate)

`C_506(L)` (scope convention): primitive circular singleton own-length
`L`-spectrum fibre truths, `h >= L >= 2`.

Checks performed (sufficient certificate, not exhaustive over all length-480
circular words):

- primitive: PASS.
- `h >= L >= 2`: PASS (`480 >= 456 >= 2`).
- W1 (all cyclic `(L-1)`-windows pairwise distinct): PASS.
- all cyclic `L`-windows distinct: PASS (consistent with W1).
- de Bruijn successor well-defined and single cycle of length `h`: PASS.

Certificate: W1 gives a de Bruijn graph on `(L-1)`-windows that is a single
directed cycle of length `h`; therefore the own-length `L`-spectrum determines
the word up to rotation (singleton fibre). This is the same membership argument
used by the near-power note (Theorem NP membership paragraph).

Result: **MEMBER (certified by W1/de Bruijn singleton-fibre argument).**
This is not an exhaustive fibre search.

## Result

For this single sampled candidate (`near-period-3-e4`, `L=456,h=480,dmin=2`):

- Real `H_MR`: **fail** (H1 fails: C and T tie).
- Real `H_GEM`: **pass** (unique 2-point marker exists, span 120).
- Real `NPOW` / `H_NP(L,16)`: **fail** (fails condition P only; p=160 > 16).
- `NPOW0` / `H_NP0`: **not applicable** (`h != L`).
- `C_506` singleton-fibre membership: **member** (certified by W1/de Bruijn).

Therefore this candidate is **not** an unlisted C_506 witness: it is a
`C_506` member that is listed by the real `H_GEM` branch criterion. The census
proxy gap was only a proxy miss (`H_GEM_proxy` did not detect the real GEM
marker).

## What this does NOT show

- No proof for any other unlisted candidate.
- No exhaustive census, no proof that no unlisted `C_506` member exists.
- No proof that GEM's full branch algorithm/constant package applies here
  beyond the home-class marker criterion (the home class is the relevant
  listing criterion; the constructive recovery is the note's theorem).
- No lower bound, no closure of M2, no change to #506.

## Evidence

Commands:

```text
python3 -I docs/research/verify_506_m2_band_census_unlisted.py
python3 -I docs/research/verify_506_m2_band_census_unlisted.py --mutate
python3 scripts/check-research-docs.py
```

Recorded output (2026-12-29):

```text
candidate kind=near-period-3-e4 L=456 h=480 dmin=2 tau_W=143 tau_N=152
H_MR real: in_H_MR=False  H1_strict_majority=False  top=C:160 second=160  band_j=0
  counts={'C': 160, 'A': 157, 'T': 160, 'G': 3}
  H2_note=not evaluated because H1 failed or out of band (H1 is necessary)
H_GEM real: in_H_GEM=True  in_regime_L<h<4L/3=True  s_max=410
  witness=UNIQUE r=2 d0=0 d1=120 a0=G a1=G pos=250 s_max=410
H_NP (NPOW) real P=16: in_H_NP=False
  L>=456=True band=True W1=True G(no gap pair)=True T(transitive)=True P(deg<=15)=False
  min_d=2 max_d=456 gap_count=0 classes=3 max_class=160 max_deg=159
NPOW0 (H_NP0) real: applicable=False in_H_NP0=False
  note=NPOW0 is h==L only (map v2 row 40 / Theorem NP0); candidate has h!=L
C_506 singleton-fibre membership: MEMBER (certified by W1/de Bruijn singleton-fibre argument)
  primitive=True W1=True debruijn_cycle=True L_windows_distinct=True
  certificate=W1 + de Bruijn cycle => own-length L-spectrum singleton fibre (sufficient certificate; no exhaustive fibre search)
MUTATION CHECKS PASSED
OK
```

## Ledger

Question: For the unlisted sampled candidate `near-period-3-e4` (`L=456,h=480,dmin=2`) from the M2 band census, do faithful real NPOW0/H_MR/GEM branch tests and a separate C_506 singleton-fibre membership check support a witness claim?

Result: No witness claim. C_506 membership is certified (W1/de Bruijn singleton-fibre argument). Real H_MR fails (H1: C/T tie). Real GEM passes (unique 2-point marker, offsets (0,120), letters (G,G), pos 250). Real NPOW/H_NP(456,16) fails only condition P (max degree 159 > 15; 3 classes of size 160). NPOW0 is not applicable (h!=L). The candidate is listed by real GEM; the census H_GEM_proxy missed it.

Epistemic class: finite computational evidence for one sampled candidate, plus a sufficient W1/de Bruijn membership certificate for that candidate. No proof for other candidates. No exhaustive census.

Assumptions: scope lock #506 (epsilon=1/20 only). Real criteria as in almost-constant-proposer-506.md (H_MR/H1-H2), gap-elimination-markers-506.md (GEM marker family), near-power-proposer-506.md (H_NP/NPOW and NPOW0 applicability). C_506 membership certified by distinct (L-1)-windows / de Bruijn cycle argument (sufficient, not exhaustive fibre search).

Evidence: `python3 -I docs/research/verify_506_m2_band_census_unlisted.py` and `--mutate` (exit 0, output recorded above). `python3 scripts/check-research-docs.py` passes.

Failed approaches: H_GEM_proxy (census small search bounds) missed the real GEM witness; real GEM exhaustive 1-3 point search found it.

Recommended next packet: if this front continues, scan the remaining census sampled candidates for other proxy misses by running the real GEM/H_MR/NPOW checks (and a W1-based C_506 certificate) on every below-`tau_W` candidate; report any candidate that fails all real branch tests as undecided/unlisted (not a witness without C_506 proof/certificate).
