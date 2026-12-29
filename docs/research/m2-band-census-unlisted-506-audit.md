# Audit: m2-band-census-unlisted-506 (commit 22b0886)

Status: independent audit note. No milestone-2 closure claim. No proof claim.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon=1/20`, primitive circular
singleton own-length `L`-spectrum fibre truths, unknown length `h >= L >= 2`,
branching allowed, `n` iid uniform-start oriented reads of common length `L`,
estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`).

## Target

- Branch audited as target: `research/506-s51-m2_band_census-unlisted-20261229`
- Commit audited: `22b08869fe660acbf3f730379d0b26995a13f59c`
  ("Check unlisted M2 census candidate with real GEM/H_MR/NPOW tests (#506)")
- Files added by target commit:
  - `docs/research/m2-band-census-unlisted-506.md`
  - `docs/research/verify_506_m2_band_census_unlisted.py`
- Audit branch (this work): `research/506-s51-m2_band_census-unlisted-audit-20261229`,
  based on `FETCH_HEAD` = `22b08869...`.

## Commands run

```text
git fetch origin research/506-s51-m2_band_census-unlisted-20261229
git rev-parse FETCH_HEAD
# 22b08869fe660acbf3f730379d0b26995a13f59c

python3 -I docs/research/verify_506_m2_band_census_unlisted.py
# exit 0

python3 -I docs/research/verify_506_m2_band_census_unlisted.py --mutate
# MUTATION CHECKS PASSED / OK, exit 0

python3 scripts/check-research-docs.py
# research documentation integrity checks passed
```

Recorded verifier output (`--mutate`):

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

## Checklist

- [x] Target commit hash verified as `22b08869fe660acbf3f730379d0b26995a13f59c`.
- [x] Audit branch based on target `FETCH_HEAD` (not `main`).
- [x] Verifier runs cleanly (`python3 -I`, exit 0).
- [x] `--mutate` supported and passes.
- [x] `python3 scripts/check-research-docs.py` passes.
- [x] Scope lock present and unchanged: exactly `epsilon=1/20`, band/singleton/fibre/unknown-length/branching/O(nL) constraints stated; no other noise rates; no closure/lower-bound claim.
- [x] No false witness claim: note states "Not a proof. Not a milestone-2 closure claim. No general lower bound. No goal change." and concludes "not an unlisted C_506 witness" (real GEM lists it).
- [x] Candidate reproduction is deterministic and unique in the stated generation: `random.Random(50625129)`, params `(400,[420]),(456,[480])`, `n_random=2`, first/only `near-period-3-e4` at `L=456,h=480`; reproduced counts `C=160,T=160,A=157,G=3`.
- [x] `tau_W(456)=143`, `tau_N(456)=152` match the census script formulas (cross-checked against `verify_506_m2_band_census.py` for L in {100,400,456,1000}).
- [x] H_MR logic faithful to `almost-constant-proposer-506.md` Theorem MR / home class: requires `L < |S| < 2L`, H1 strictly-largest letter count, H2 exact anchor/close. Script treats H1 as necessary; H1 fails (C/T tie at 160), so `in_H_MR=False` is sound. H2 not evaluated (explicitly noted).
- [x] GEM logic faithful to `gap-elimination-markers-506.md` marker hypothesis: family of labelled patterns on `r <= 3` distinct offsets `0=d1<...<dr<=s_max`, `s_max=floor(9L/10)`, unique cyclic occurrence. Exhaustive 1/2/3-point search (C helper) finds witness `r=2, d=(0,120), a=(G,G), pos=250`. Manual sanity check is correct (G positions are exactly {118,250,370}; only pos 250 matches both).
- [x] NPOW/H_NP logic faithful to `near-power-proposer-506.md` Theorem NP: checks (L) `L>=456`, band `L<h<2L`, (W1) distinct cyclic `(L-1)`-windows, (G) no pair in `[2*tau_N,3*tau_N)`, (T) transitivity of `Hamming < 2*tau_N`, (P) max degree <= P-1 with `P=16`. Reported values are internally consistent (3 classes of size 160, max_deg 159, gap_count 0, min_d 2 max_d 456).
- [x] NPOW0 applicability faithful: `H_NP0` is `h==L` only (near-power note Theorem NP0 / map row 40 context cited); candidate has `h!=L`, so not applicable.
- [x] C_506 membership certificate is scoped and sufficient: checks primitivity, `h>=L>=2`, W1, de Bruijn successor well-defined, single cycle of length `h`, and L-window distinctness. This is the standard W1/de Bruijn singleton-fibre argument cited by the near-power note Membership paragraph; note/script explicitly mark it as sufficient certificate, not exhaustive fibre search.

## Findings

No correctness, scope, or claim-escalation defect found.

Minor observations (non-blocking):

- `R-obs-1` (naming, non-blocking): the note/script label the GEM marker-hypothesis class as `H_GEM`; the GEM source note states the marker hypothesis/family P but does not use the symbol `H_GEM`. The criterion is quoted correctly and the map-row reference is given; no repair required.
- `R-obs-2` (robustness, non-blocking): the C helpers are compiled into `/tmp/opencode` (or tempdir) only when the binary path does not exist; a stale same-named binary would be reused. Harmless for this fixed committed audit artifact, but a future rerun-after-edit would be safer with a content-hashed name or unconditional rebuild.

## Verdict

**PASS** (no repairs required).

The target commit's finite unlisted-candidate check is reproducible, its
NPOW0/H_MR/GEM/C_506 logic matches the cited source criteria for this
candidate, and the note makes no false witness or milestone-closure claim.

## Ledger

Question: Is commit `22b08869`'s unlisted-candidate check (`near-period-3-e4`, `L=456,h=480`) faithful and correctly scoped?

Result: PASS. The candidate is reproduced uniquely; `python3 -I docs/research/verify_506_m2_band_census_unlisted.py` and `--mutate` pass; `scripts/check-research-docs.py` passes. Real H_MR fails on necessary H1 (C/T tie). Real GEM passes with a valid unique 2-point witness (G,G) at offsets (0,120), pos 250. Real NPOW/H_NP(456,16) fails only P (max_deg 159, 3 classes of size 160). NPOW0 is not applicable (h!=L). C_506 singleton-fibre membership is certified by W1/de Bruijn cycle (sufficient certificate, not exhaustive search). No witness/closure/lower-bound claim.

Epistemic class: independent audit of a finite computational evidence note; commands re-run locally.

Assumptions: scope lock #506 (epsilon=1/20 only). Source definitions as in `almost-constant-proposer-506.md` (H_MR/Theorem MR), `gap-elimination-markers-506.md` (marker hypothesis/family P), `near-power-proposer-506.md` (H_NP/H_NP0), and C_506 singleton-fibre convention.

Evidence: command outputs recorded above; source-definition cross-checks in cited notes; tau-formula cross-check against `verify_506_m2_band_census.py`; candidate reproduction uniqueness check.

Failed approaches: none needed; no blocking defect found.

Recommended next packet: per the target note's own recommendation, if this front continues, scan remaining census below-`tau_W` candidates with real GEM/H_MR/NPOW checks and a W1/de Bruijn C_506 certificate; report any candidate failing all real branch tests as undecided/unlisted (not a witness without C_506 proof/certificate).
