# #506 M2 proof-hygiene: cross-links and notation mismatches for newly merged obstruction/meter notes

Status: small hygiene note (no math changes). 2026-12-25, written against `origin/optimal-noisy` at `42501c0d6` on branch `research/506-s51-maphygiene-20261225`. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only, exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre, unknown `h >= L >= 2`, common read length `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`). No closure claim for milestone 2.

## Purpose

Cross-link the newly merged obstruction/meter notes into the map-v2 gap rows where they are relevant, and record notation mismatches found while reading them. This note does **not** edit [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (to avoid conflicting with its unaudited repair queue R-V2-1..R-V2-10) and does **not** change any mathematical claim.

## Cross-links (map-v2 gap row -> note)

| map-v2 location | Gap/witness row | Relevant merged note | What the note provides (as stated) | Status |
| --- | --- | --- | --- | --- |
| §3.2 (`U(a) ∩ R0`), §6 item 1 | `SPREAD` / spread near-periodic `h = L` (no landmark, no placement-free uniform `O(nL)` proposer) | [spread-obstruction-506.md](spread-obstruction-506.md) | Reduces the SNC placement-free route to one exact cyclic-correlation primitive (`AC`); records `O(nL log L)` FFT cap / `O(nL^2)` direct cap and the noise-floor density obstruction (Lemma NF: `E[Z] >= L/20`). Labels obstruction/route, not a lower bound for all proposers. | merged, audited PASS with repair R-SPDO-1 (see [spread-obstruction-506-review.md](spread-obstruction-506-review.md)) |
| §3.4 (`2L <= h < K`), §6 item 3 | `BAL` (dominant run, no absent letter, `(R4)`/`(L*)` fail) | [bal-meter-506.md](bal-meter-506.md) | Contiguous-pair meter (Lemma PM) extends Lemma LM to pairs; certifies BAL in principle (`delta_{AA}=26 != 0`, route A for pairs) but read count is far above current `c_B h^4/L` budget (`Bpair(AA)` ~ `2.03e12`); obstruction when every pair composition is balanced with run word (Proposition BAL-OB). No closure. | merged, audited PASS with repair R-BALM-1 (see [bal-meter-506-review.md](bal-meter-506-review.md)) |
| §3.4 (`2L <= h < K`), §6 item 3 | `TWO` (two run classes, every letter used by a run word, dominance fails) | [two-meter-506.md](two-meter-506.md) | Weighted multi-run meter algebra (Lemma WM / Proposition WM-COST shape) and the TWO obstruction: algebraically available on the witness but not a closure because `D_v != 0` / spatial-variance / lcm/common-multiple route is not certified from `G_S` alone (Obstruction O-TWO-LCM/O-TWO-BAL). | merged, audited PASS with repairs R-2M-1..R-2M-2 (see [two-meter-506-review.md](two-meter-506-review.md)) |
| §3.4 (`2L <= h < K`), §6 item 2 | `SHADOW`, `SAMECTX`, likely `O2` / band-near-repeat end-pattern failures | [band-two-block-506.md](band-two-block-506.md) | Band `L < h < 2L` forces end regime at truth scale (`H_0(h)=2L`, `D_S=D_end`, `Full(2L)` false for `L>=400`) and gives explicit band witness B2 where no contiguous `k_S`-mer and no end pattern certifies a non-run window (Lemma B1, Corollary B3). | present in tree, audited PASS with repair R-B2B-1 (see [band-two-block-506-review.md](band-two-block-506-review.md)); merge status not re-proved here |
| §3.4 (`2L <= h < K`), §6 item 2 (three-block extension) | `O3`-type spread-near-copy windows (two blocks fail) | [three-block-o3-506.md](three-block-o3-506.md) | Proves block lower bound (`m` spread near-copies defeat `<m` contiguous blocks) and gives an explicit three-block certificate for the concrete `O3` witness; also records cost obstruction (`Theta(L^{r-1})` new placements per vertex, factor `L` over two-block full family). No affordable three-block proposer/closure. | present in tree, audited PASS with repairs R-3BO3-1..R-3BO3-3 (see [three-block-o3-506-review.md](three-block-o3-506-review.md)); merge status not re-proved here |

## Notation mismatches / collision risks (record only)

No mathematical claims are changed by this list; it is for readers cross-linking notes.

1. **Regime names vs witness spacers (`R1`,`R2`).** [two-meter-506.md](two-meter-506.md) uses `R1,R2` as random spacer strings in the TWO witness (`S = A^4500 + R1 + (CGT)^400 + R2`), while [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) uses `R0..R4`, `R1`, `R2`, `R3` as length regimes. Local meaning is clear in context but the symbols collide.
2. **Family constant `C` vs graph constant `C`.** Map-v2 uses `C` for the family/tournament constant (`C = max(18 max_q c_q + 1, C_LO(k)) ...`). [two-meter-506.md](two-meter-506.md) uses `C := H_{nc} + sum_{j=1}^{J} sum_phi Delta_{j,phi}` for a graph/winding-free integer in Lemma WM. Same symbol, different object.
3. **`S_{v,s}` window sum vs truth `S`.** [two-meter-506.md](two-meter-506.md) uses `S` for the truth and `S_{v,s}` for the deterministic weighted window sum; readers should not read `S_{v,s}` as a truth/shift index.
4. **`D_v` / `D(S)` / `D(H)` overload.** Map-v2 uses `D(S,s)=Hamming(S,rot_s S)` and `D(S)=min_{s!=0}D(S,s)`. [two-meter-506.md](two-meter-506.md) uses `D_v` for a winding-invariant integer combination. [band-two-block-506.md](band-two-block-506.md) uses `D_end`, `D_S`, `D_full`, `D(H)` for span/test families. These are unrelated "D" objects.
5. **"Branch m/s" naming.** [two-meter-506.md](two-meter-506.md) refers to "branch m" / "branch s" (from medium-and-dominant-runs terminology), while map-v2 rows name `XREP-RMs`/`XREP-RMm`. Cross-link is intended but the short names are not expanded in the two-meter note.
6. **O3 naming scope.** [three-block-o3-506.md](three-block-o3-506.md) uses `O3` for the concrete witness and "O3-type" for `(r,beta)` spread-near-copy windows with `r=2`; map-v2 §3.4 uses `O2`/`O3` as named witness labels in the long-range list. The labels are consistent here, but "O3-type" is a local definition in the three-block note (not a map-v2 class name).
7. **BAL meter naming/status.** Handover priority 4 asked for a BAL pair meter; `bal-meter-506.md` is now present/merged on `origin/optimal-noisy` (audited R-BALM-1). This hygiene note cross-links it but does not upgrade its closure status: the note itself states no closure and the read count is not within the current budget.

## Evidence / verifier

A tiny factual verifier checks that the cross-linked files exist, that the cited lemma/obstruction labels appear in those notes, and that the notation-collision strings recorded above are present:

- `python3 -I docs/research/verify_506_proof_hygiene_meters.py`

It is a string/existence check only (no mathematical claim is verified).

## Non-claims

- No closure claim for milestone 2.
- No new proposer, lower bound, or contest-resolution claim.
- No edit to [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md); cross-links are recorded here for a later repair pass.
- No claim that BAL/TWO/O3/SHADOW/SAMECTX are outside every merged proposer row except where the cited notes already state so.
