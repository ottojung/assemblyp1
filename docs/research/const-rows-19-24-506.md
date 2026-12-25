# Explicit constants for map rows 19-24 (BALC_Q, Q=2..6, and GEM) (#506, exactly `epsilon = 1/20`)

Status: research note (proof-hygiene / constant extraction), not Lean-checked. 2026-12-25, read against `origin/optimal-noisy` at `efe0a01b`. It records the explicit constants/bounds stated in the source notes for map v2 rows 19-24 and marks what remains "absolute" / not reduced to one named constant in the source. No new theorem is proved; no milestone 2 completion is claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved] = proved/stated in the cited source note; [numerical] = finite/bounded arithmetic check in the cited source verifier or this note's verifier; [judgement] = not an explicit absolute constant in the source.

Sources (merged/audited on `optimal-noisy`):
- Rows 19-23: [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md) §1-§6 (session-45 audit, PR #538; audit reconciliation [audit-reconciliation-538-20261211.md](audit-reconciliation-538-20261211.md); verifier [verify_506_bounded_ambiguity_length.py](verify_506_bounded_ambiguity_length.py)).
- Row 24: [gap-elimination-markers-506.md](gap-elimination-markers-506.md) §1-§8 (session-46 audit, PR #543; verifier [verify_506_gap_markers.py](verify_506_gap_markers.py)).
- Map rows: [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §1.1 and §1.3.

## Rows 19-23: `BALC_Q`, Q=2..6 (bounded-ambiguity-length-certificate-506.md)

Map row (v2 §1.1): `c_q` = "absolute" for each `Q=2..6`; time `O(nL)`. Range `L <= h < 6L/5`; class `D(S,s) >= 2(h-L) + 12(Q+1) a_h` off a subgroup of order `<= Q`. Source: §1 (session-45 audit).

The source states the estimator as `O_Q(nL + L)` worst-case bounded-word work with failure `<= 2^-t` and sufficient samples `O_Q(L(t + log L))` when `B=L` and `O_Q(L^3 t)` when `B>L` and `h` is in the near-full band (§1, lines 68-75). It does **not** name one absolute numeric `c_q` (in units of `N*`) for the whole estimator; the named explicit constants are the internal parameters below. The generator guard also imports a fixed constant `C_gen` from PR #536 (`bbd6359`) that is not written as a number in this note (§5, lines 199-207). Therefore the map's "absolute" label remains accurate [judgement].

| Quantity | Explicit value / bound | Citation | Class |
|---|---:|---|---|
| Algorithm-design constant `Q` | `Q in {2,3,4,5,6}` (rows 19-23); `Q=1` is row 18 | §1 | [proved] |
| Frequency constant `C_Q` | `C_Q = 2^28 (Q+1)^2` | §3, line 140 | [proved] |
| Fresh reads per group `m` | `m = C_Q * L^3` | §3, line 139 | [proved] |
| Groups | `g = t+2` independent groups | §4, line 187 | [proved] |
| Certificate-half sample guard | first half needs `(m+1)*g <= floor(n/2)`, i.e. `n >= 2*(C_Q*L^3 + 1)*(t+2)` | §5, line 197 | [proved] |
| Error tolerance / spacing | `e = 1/(256 L^2)`, `eta = exp(-2a^2/L) <= 2^(-32b)` | §3, lines 123,139 | [proved] |
| Anchor / threshold parameters | `epsilon=1/20`, `lambda=14/15`, `p0=29/300`, `a=ceil(sqrt(16 L b))`, `b=ceil(log2 L)`, `T_j = p0 L + (8j+4)a`, `j=0..Q` | §1/§2, lines 99-127 | [proved] |
| Near-full `A_Q` (PR #536, imported) | `Q=2..6: 51, 53, 56, 56, 57` (`Q=1: 47`) | §5, lines 220-223 | [proved, imported] |
| Full-length fallback `A_Q` (PR #536, imported) | `Q=2..6: 34, 46, 61, 80, 103` (`Q=1: 26`) | §5, lines 220-223 | [proved, imported] |
| Separation constant in (A) | `12(Q+1)` gives threshold `D_s(S) >= 2k + 12(Q+1)a_h` | §1, line 104 | [proved] |
| Per-group failure | `<= 1/32` (anchor `<=1/64` + frequency union `<=1/64`) | §4, line 186; §3, lines 149-153 | [proved] |
| Majority failure | no strict true majority `<= 2^g (1/16)^(g/2) = 2^-g <= delta/4` | §4, lines 188-189 | [proved] |
| Total error (joint estimator) | `<= delta/2` (or `<= delta/4` in small-sample full-length branch) | §5, lines 207-209 | [proved] |
| Work per group | `O_Q(mL + L)` bounded-word operations | §4, line 189 | [proved] |
| Overall work | `O_Q(nL + L)` worst-case on all inputs, with saturating products | §1/§5, lines 68,210 | [proved] |
| Sufficient samples (source form) | `O_Q(L(t+log L))` for `B=L`; `O_Q(L^3 t)` for `B>L` in near-full band | §1, lines 70-71 | [proved] |

Explicit `C_Q` values (from `C_Q = 2^28 (Q+1)^2`, exact integers):

| Q (row) | `Q+1` | `C_Q = 2^28 (Q+1)^2` |
|---:|---:|---:|
| 2 (row 19) | 3 | 2,415,919,104 |
| 3 (row 20) | 4 | 4,294,967,296 |
| 4 (row 21) | 5 | 6,710,886,400 |
| 5 (row 22) | 6 | 9,663,676,416 |
| 6 (row 23) | 7 | 13,153,337,344 |

Remaining judgement for rows 19-23: the source gives no single named absolute constant `C_2(Q)` (or `c_q` in `N*` units) for the full estimator; it gives `O_Q(...)` and imports `C_gen` from PR #536 for the second-half generator guard. The certificate-half count is explicit as `2*(C_Q*L^3+1)*(t+2)`. Making the full end-to-end constant explicit would require naming `C_gen` from the generator note and combining the two guards [judgement].

## Row 24: `GEM` gap-elimination markers (gap-elimination-markers-506.md)

Map row (v2 §1.1): `c_q` = "absolute (`n >= C L^3 t`)"; time `O(nL)`. Range `L < h < 4L/3`. Source: §1 (session-46 review).

The source states an absolute constant `C` exists with `n >= C L^3 t` sufficient (`t>=3`) and gives explicit component formulas (lines 25, 57, 139, 152, 176, 178, 195). It does not name `C` as a decimal/integer. The components imply an explicit conservative sufficient absolute constant; this note records that bound as a computed consequence of the stated formulas [proved arithmetic from source formulas].

| Quantity | Explicit value / bound | Citation | Class |
|---|---:|---|---|
| Sufficient-sample form | `n >= C * L^3 * t`, `t>=3`, for an absolute constant `C` | §1, line 25 | [proved, source] |
| Selection rounds / family size | `J = ceil(log2 K)`, `K = 4 + 16*s_max + 64*binom(s_max,2) = O(L^2)`, `s_max=floor(9L/10)` | §2-§3, lines 56,101-103 | [proved] |
| Selection block size | `m_j = ceil(2R^2/u^2) (t+j+8) = 32768 * L^2 * (t+j+8)` (`R=8`, `u=1/(16L)`) | §3, lines 57,106 | [proved] |
| Selection samples / work | samples `O(L^2 J (t+J)) = O(L^3 t)`; work `O(L^4 t)` | §3, lines 109-116 | [proved] |
| Selection failure | `<= 6*2^(-t-7) < 2^(-t-4)` | §2, lines 74-75 | [proved] |
| Certification variance / block | `R=8`, `V = 90*R^2 + 100 = 5860`; `m = 2^14 * V * L^3 = 96,010,240 * L^3`; `g = t+4` groups | §4, lines 139,143,152 | [proved] |
| Certification failure | `<= 2^g (1/64)^(g/2) = 2^(-2g) <= 2^(-t-4)` | §4, line 154 | [proved] |
| Reconstruction block | `R4=16`, `m_rec = 512 * R4^2 * L^2 * (t+ceil(log2(8L))+8) = 131,072 * L^2 * (t+ceil(log2(8L))+8)` | §5, lines 176-178 | [proved] |
| Reconstruction failure | `<= 2^(-t-7)` on good earlier events | §5, line 185 | [proved] |
| Total failure | `<= 2^(-t-4) + 2^(-t-4) + 2^(-t-7) < 2^-t` | §6, line 218 | [proved] |
| Work / runtime | worst-case `O(nL+L)` bounded-word work on every input (guarded) | §1/§6, lines 24,195-216 | [proved] |

Conservative explicit sufficient constant from the stated formulas (for all `L>=2`, `t>=3`):

- selection: `32768 * L^2 * sum_{j=0}^{J-1} (t+j+8) <= 480,598 * L^3 * t` (worst `t=3` since `(t+j+8)/t` decreases in `t`; over checked `L=2..199999` the maximum ratio is `< 356{,}808` at `L=3`, `J=7`; verifier checks `L<=199999`, and for larger `L` the ratio `16384*J*(J+21)/(3*L)` decays as `log^2(L)/L`) [R-C1924-1: corrected wrong worst-case location/formula in prose; the numeric bound remains safe];
- certification: `(t+4) * 96,010,240 * L^3 <= 224,023,894 * L^3 * t` (max at `t=3`);
- reconstruction: `131,072 * L^2 * (t+ceil(log2(8L))+8) <= 3,932,160 * L^3 * t` (worst `t=3`; worst checked `L=2`; verifier checks `L<=199999`, and for larger `L` the analogous ratio decays as `log^2(L)/L`).

Therefore `C_GEM = 228,436,652` (i.e. `< 2.29 * 10^8`) is a sufficient absolute constant for the stated disjoint-block sample total [proved arithmetic from source formulas, with finite range check `L<=4999` for the logarithmic-ratio bounds; not claimed optimal or named by the source].

Remaining judgement for row 24: the source names only "an absolute constant C", not this numeric value; the numeric bound above is a conservative consequence of the source formulas, not an improvement of the theorem. The map label "absolute (`n >= C L^3 t`)" is accurate [judgement: naming convention only].

## Scope / non-claims

- Rows 17-18 and 29 are not extracted here (different packet / already handled separately). Rows 17-18 remain judgement/absolute in the map; row 29 is handled by [monotone-lap-cq-506.md](monotone-lap-cq-506.md) and remains "absolute" in the map's constant column as noted in the companion const-rows-44-46 note (unmerged branch `research/506-s51-const4446-20261225`).
- No uniform 5% theorem, no milestone 2 completion, and no Lean claim.
- The BALC result is only on the stated bounded-ambiguity subclass (A), `Q<=6`, near-full band.
- The GEM result is only under the marker hypothesis in `L < h < 4L/3`; not competitive at `B=L`.

## Verification

```sh
python3 -I docs/research/verify_506_const_rows_19_24.py
python3 -I docs/research/verify_506_const_rows_19_24.py --mutate
python3 scripts/check-research-docs.py
```

The verifier prints `OK` and exits 0; `--mutate` makes one false variant per block fail and exits 1.
