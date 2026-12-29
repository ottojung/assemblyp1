# Audit: `bl-twoblock-bandL-eanext-506.md` / `verify_506_bl_twoblock_bandL_eanext.py` (#506, exactly `epsilon = 1/20`)

**Audit target.** Branch `research/506-s51-bl-twoblock-bandL-eanext-20261229`, commit `cf2d4f7bdf51c213dd0a184c72e0a1287a3c489f` (note + verifier). This audit was performed on audit branch `research/506-s51-bl-twoblock-bandL-eanext-audit-20261229` based on that commit.

**Scope lock (reproduced).** Issue #506 milestone 2 only, exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (band `L < h < 2L`, `L >= 400` here); branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. No other noise rate, no general lower bound, no closure of band/class, no milestone-2 completion claim.

## Checklist

| Check | Result | Notes |
|---|---|---|
| Target commit fetched/verified | PASS | `git rev-parse FETCH_HEAD` = `cf2d4f7bdf51c213dd0a184c72e0a1287a3c489f`. |
| Verifier run | PASS | `python3 -I docs/research/verify_506_bl_twoblock_bandL_eanext.py` => `[A] OK [B] OK [C] OK [D] OK [L] OK`, exit 0. |
| Mutate mode | PASS | `--mutate` reports expected FAILs in A,B,C,D,L and exits 1 (`MUTATE: FAIL (expected)`). |
| Research-doc integrity | PASS | `python3 scripts/check-research-docs.py` => `research documentation integrity checks passed`. |
| Scope lock (`epsilon=1/20`, band, unknown h/B) | PASS | Note states scope lock explicitly and matches `joint-input-linear-goal-506.md` milestone 2. No other noise rate appears. |
| No closure / no milestone completion claim | PASS | Header and sections 1/3/5/6 repeatedly state "not a milestone-2 completion claim", "No closure of the band...", "No closure of `C_506`...", "no affordable complete mechanism is claimed". |
| BEA-OBS witness data | PASS | `L=1000, lambda=999, h=1503, H0=2000, k=34, b1=b2=17, k_S=32`, `S=A^1000 C A^300 C A^200 C`, `U=A^{998}C`, `R(U)=A^{16}C`, `c(U)=1`, right anchors `{2,303,504}`, `c(R)=3` all match `band-end-anchor-next-506.md` (Witness BEA-OBS) and `band-end-anchor-c506-506.md`; rechecked by verifier [A],[B]. |
| C_506 membership claim | PASS | Note correctly labels as imported from c506 argument and states verifier rechecks primitivity + unique Euler-tour graph data. Verifier [B] checks primitivity, 1503 distinct L-windows, 1502 distinct (L-1)-vertices with unique degree-2 vertex `A^999`, forced Euler tour from both out-edges covering all edges and returning, and rotation equivalence. Matches `band-end-anchor-c506-506.md` Proposition BEA-C506. |
| EA_k obstruction | PASS | EA_k has no certificate and no refutation for U at k=34 (histogram {3:915,2:51}, 966 offsets) and k_S=32 ({3:920,2:48}, 968 offsets); min >=2. Matches c506 Proposition BEA-EA2(4) and verifier [C]. |
| SA_k definition / obstruction | PASS (with observation) | Definition matches `band-end-anchor-506.md` `SA_k(W)={W|_{[0,b_1) union [d-b_2,d)} : k < d <= lambda}`. For BEA-OBS, d=lambda gives the shared end pattern (contains C, count 3); d<lambda gives all-A patterns with max column <=997, matched by anchors 0,1,2 inside `S[0..1000]=A^1000`, hence count >=3. Verifier [C] confirms expected SA histograms (including the single count-3 end-pattern member and all others >=1401 at k=34 / >=1407 at k_S=32) and min >=2. |
| Contiguous k-mer obstruction | PASS | U=A^{998}C has contiguous k-mers A^k (965 windows) and A^{k-1}C (1 window) for k=34; counts 1401 and 3 respectively. For k_S=32: 967/1 windows, counts 1407 and 3. Verifier [C] checks exact histograms and min >=2. |
| Union claim | PASS | Since EA/SA/contiguous all have min count >=2 at k=34 and k_S=32, their union has no count-1 certificate. Verifier [C] checks union min. |
| Full fixed-shape two-block obstruction | PASS (imported) | Note attributes to imported BEA-EA2(5) case split in `band-end-anchor-c506-506.md` (all-A => count >=3 by anchors 0,1,2; contains column 998 => end-anchored/EA family). Not re-proved here beyond cited source; consistent with cited proposition. |
| 3-block certificate P* | PASS | `P*=U|_{[487,500) union [688,701) union [991,999)}` (lengths 13,13,8; 34 points), count 1, unique anchor 2; shadow failures at 697 (anchor 303) and 496 (anchor 504). Matches c506 Proposition BEA-P3; verifier [D] rechecks. |
| Cited/imported facts consistency | PASS | Spot-checked cited notes: BEA-OBS/C_506/EA histograms/P* all present in `band-end-anchor-next-506.md` and `band-end-anchor-c506-506.md`; EA/SA definitions present in `band-end-anchor-506.md`; scope lock in `joint-input-linear-goal-506.md`. |
| Finite-check coverage | PASS | Verifier covers arithmetic/regime, witness primitivity/graph/anchors, EA/SA/contiguous histograms and union min for k=34 and k_S=32, P* count/anchors/shadow-failure columns, and relative links. Mutation covers A/B/C/D/L. |
| No hidden closure/milestone claim | PASS | "No extension claim" / "does not give an affordable complete band mechanism" / "No milestone-2 completion claim" present. |

## Observations (no repair required)

1. **O-1 (precision, non-blocking).** The note says "EA_k(U) has no certificate (966 offsets, minimum count 2)" and similarly for SA_k/contiguous. The actual checked property is stronger: no count-1 certificate and no count-0 refutation (histograms contain only 2,3 for EA; SA/contiguous minima are 3). "No certificate" is true but slightly less precise than "no certificate or refutation; all counts >=2". The cited c506 note states "neither a certificate nor a refutation" for EA.
2. **O-2 (mutate coverage, non-blocking).** `--mutate` flips one expectation per block but does not independently mutate the SA or contiguous histogram/union members inside block C except the k=34 union-min expectation. Normal-mode checks are concrete and pass; this is a mutation-coverage limitation, not a correctness failure.
3. **O-3 (context reference).** The note mentions "repaired band packet on branch ... not duplicated on this branch" as prose (not a relative markdown link). This is harmless and avoids a broken link; no action needed.

## Repairs

None.

## Verdict

**PASS.**

The target note makes a narrow, correctly scoped finite obstruction record. Its imported claims match the cited notes on `origin/optimal-noisy`, its local verifier passes and catches injected mutations in every declared block, and it makes no closure, lower-bound, or milestone-2 completion claim.
