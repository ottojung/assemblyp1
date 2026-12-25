# Explicit constants for map rows 44-46 (session 44/45/46) and remaining judgement rows (#506, exactly `epsilon = 1/20`)

Status: research note (proof-hygiene / constant extraction), not Lean-checked. 2026-12-25, read against `origin/optimal-noisy` at `fd8cba66`. It records the explicit constants/bounds stated in the source notes for map v2 rows 44-46 and marks remaining judgement where the source gives only "absolute" / "sufficiently large". No new theorem is proved; no milestone 2 completion is claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved] = proved in the cited source note; [numerical] = computed/checked by the cited source verifier; [judgement] = not an explicit absolute constant in the source.

Sources (all merged/audited on `optimal-noisy`):
- Row 44-45: [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), Theorem RM / Proposition SC-RM / Lemma LM / §3.2 (audited PASS with repairs R-MD-1..R-MD-5, [medium-and-dominant-runs-506-review.md](medium-and-dominant-runs-506-review.md); verifier [verify_506_medium_and_dominant_runs.py](verify_506_medium_and_dominant_runs.py)).
- Row 46: [full-length-marker-proposer-506.md](full-length-marker-proposer-506.md), Theorem FM / Proposition RB / §4 (audited PASS with repairs R-FM-1..R-FM-7, [full-length-marker-proposer-506-review.md](full-length-marker-proposer-506-review.md); verifier [verify_506_full_length_marker_proposer.py](verify_506_full_length_marker_proposer.py)).
- Map rows: [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §1.1 table and §1.3.

## Rows 44-45: `XREP-RMs` / `XREP-RMm` (medium-and-dominant-runs-506.md)

Map row (v2 §1.1): `c_q = 6 x 10^10`, time `O(nL+L)`, `L >= 400`, `h > L`, state M. Source: Theorem RM (audited).

| Quantity | Explicit value / bound | Citation | Class |
|---|---:|---|---|
| Read constant `c_RM` | `6 x 10^10` | Theorem RM; Proposition SC-RM | [proved, imported from source audit] |
| Exact `Need` maximum (exact range `H < 12800`) | `5.775005 x 10^10` at `(L,j,k) = (404, 1, 30)` (`h_min = 405`, `k = k_S = 30`) | Proposition SC-RM "Exact range" (verifier [D]) | [numerical, source verifier] |
| Ratio to `XREP-R` at same point | `5.775005e10 / 5.33806e10 = 1.0818546...` (source states `1.0819`) | Proposition SC-RM | [proved arithmetic] |
| Majorant region `H >= 12800`, `42 <= k <= 400` | `G(k) := Phi(k, max(12800, (5/4)^k))`; maximum `G(42) = 1.468 x 10^10` | Proposition SC-RM "Majorant region" (verifier [D]) | [numerical, source verifier] |
| Tail `k > 400` | every non-constant term decreases from `k=400`; sum of non-constant terms below `2 x 10^-7` at `k=400` (two-block `4.4 x 10^-8`, `XREP-R` part `6.2 x 10^-8`, rest below `10^-31`); majorant below meter constant `+ 2 x 10^-7` for every `k > 400` | Proposition SC-RM "Tail" (verifier [D]) | [proved by source term-expansion argument; numerical evaluation at k=400] |
| Meter contribution to `Need` constant | `<= (2/3) * 52500 * 16 * 4 * 36 * rho * 0.6932 * 14 = 8.25268464 x 10^8` (source writes `8.25 x 10^8` / `8.253 x 10^8`) with `rho = 3307/3136` | §2.3 "Is it within the budget?" and Proposition LM-cost/SC-RM (verifier [D]) | [proved arithmetic] |
| Meter sample `m_D` | `ceil((36 rho H^4/L + 2(R + 1) H^2) * 0.6932 * bitlen(8192))` (source also uses `* 14` in the displayed form; `bitlen(8192)=14`) | §3.2 parameters; §2.3 | [proved formula] |
| Two-block sample `m_B` | `B(2k + 1, 1/(4H), 24576 H)` (Bernstein form `B` as in `XREP` note §0) | §3.2 parameters | [proved formula] |
| Block/read budget counts | `N_blk = N_c + m_T + m_R + m_E + m_B + m_D`; `W_blk = W_blk(XREP-R) + 3V((2k + 1) m_B + (2k + 3)^2) + 4 L m_D + 16 V L`, `V = 2H` | §3.2 | [proved formula] |
| Per-block failure probability | `<= 2^-9 + 2*2^-12 = 10 * 2^-12 = 0.00244140625` (events G_c,G_T,G_R,G_E each `<=2^-11`; G_B,G_D each `<=2^-12`) | Theorem RM proof "Events" | [proved] |
| Overall vote failure | `<= 2^g (10 * 2^-12)^{g/2} = (40/4096)^{g/2} <= 2^{-1.66 u} <= 2^-u` for `g >= u/2`, `u>=3` | Theorem RM proof "Block and amplification" | [proved] |
| Time | worst-case `O(nL + L)` word-RAM; block work `O(W_blk)` and `g W_blk <= nL` by affordability | Theorem RM (B3) | [proved] |
| List size | one word per branch; family of two branches (`XREP-RMs`, `XREP-RMm`) | Theorem RM / §5(v) | [proved] |

Remaining judgement inside rows 44-45: none for `c_RM`, failure, or time. The numeric maxima/tail are [numerical] in the source (computed by its verifier [D]); the formulas are explicit. The note does not claim the constants are optimal.

## Row 46: `FMARK` (full-length-marker-proposer-506.md)

Map row (v2 §1.1): `c_q = 1.25 x 10^12`, time `O(nL+L)` (literal constant 3, R-FM-5), `L >= 400`, `h = L`, state M. Source: Theorem FM (audited).

| Quantity | Explicit value / bound | Citation | Class |
|---|---:|---|---|
| Read constant `c_FM` | `1.25 x 10^12` | Theorem FM; Proposition RB | [proved, source audit] |
| Exact `Need(L)` maximum on `400 <= L <= 2 x 10^5` | `1.2070 x 10^12` at `L = 414` (`Need(L) := (2/3) 10^8 max(N_blk/L, W_blk/L^2)`) | Proposition RB (verifier [E]) | [numerical, source verifier] |
| Majorant for `L >= 2 x 10^5` | `M(2 x 10^5) = 7.42 x 10^10`; every majorant term is `a (ln L)^j (ln ln L)^i L^{-q}` with `a>=0,i<=1,j<=6,q>=0.77`, decreasing once `q ln L > j+1` (holds for `L>=2 x 10^5`) | Proposition RB (verifier [E]) | [proved form + numerical evaluation] |
| Candidate/test/vote parameters (at `L=400` example) | `k=26`, `N_c=32`, `m_T=118971`, `m_V=1910`, `N_blk=120913`, `W_blk=2.63 x 10^9` | §4 Parameters (verifier [E]) | [numerical] |
| Candidate count formula | `N_c = ceil(8.32 x 20^k/19^k)` | §4 | [proved formula] |
| Test count formula | `m_T = ceil(Gamma(k) ell L/(B pT))`, `Gamma(k)=52 + ceil(k^2/2000)`, `ell=0.6932 bitlen(Y)`, `Y=2^12(2 k N_c L + 3k)`, `B=floor(L/k)`, `pT=19^k/20^k` | §4 | [proved formula] |
| Vote count formula | `m_V = ceil(33 x 0.6932 bitlen(3L 2^11)/pT)` | §4 | [proved formula] |
| Block/work formulas | `N_blk = N_c + m_T + m_V`; `W_blk = k(m_T k B + 4) + N_c L (3k + 1) 2k (bitlen(m_T k B) + 1) + m_V(3L + 3k) + 10L + L^2` (bounds elementary steps up to factor 3; actual <= `3 W_blk`) | §4; R-FM-5 | [proved formula / bound] |
| Per-block failure probability | `<= 2^-12 + 2^-12 + 2^-11 = 2^-10` (G_c `<=2^-12`, G_T `<=2^-12`, G_V `<=2^-11`) | Theorem FM proof "Block and amplification" | [proved] |
| Overall vote failure | `<= 2^g 2^{-5g} <= 2^{-2u} <= 2^-u` for `g >= u/2`, `u>=3` | Theorem FM proof "Block and amplification" | [proved] |
| Time | worst-case `O(nL + L)`; guard keeps `g W_blk <= nL`, `g N_blk <= n`; work at most `3 nL` (R-FM-5) | Theorem FM (B3); Proposition RB | [proved] |
| Family-count effect | adds one branch: merged family becomes `45+1=46`, `R(46)=71.7996 + 6 log2(46/16)=80.941... <= 89.8` | §8 / map §1.3 | [proved arithmetic] |

Remaining judgement inside row 46: none for `c_FM`, failure, or time. The exact maximum and majorant are [numerical/proved-form] in the source (computed by verifier [E]); the formulas are explicit.

## Remaining judgement (rows 19-24, 29, per map v2)

The packet also asked to record any remaining judgement for session-44/45/46 rows. Rows 44-46 have no remaining "absolute/judgement" constant: their read constants are explicit (`6 x 10^10`, `1.25 x 10^12`). Rows 19-24 remain judgement/absolute in the map (not made explicit here). Row 29 was the R-V2-5 judgement case but now has an explicit `C_Q` in the merged row29cq note; the map v2 table has not yet been updated to show that value.

| Row | Branch | Map constant status | Source note |
|---:|---|---|---|
| 19-23 | `BALC_Q`, `Q=2..6` | "absolute" (no numeric value in map) | [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md) §1 (session-45 audit) |
| 24 | `GEM` gap-elimination markers | "absolute (`n >= C L^3 t`)" (C,t not named as a single explicit absolute in map) | [gap-elimination-markers-506.md](gap-elimination-markers-506.md) §1 (session-46 review) |
| 29 | monotone lap | map table still shows "absolute" (no numeric value in map); explicit `C_Q(Q)=160000*(8*Q^2*16^Q+2)` given separately (R-V2-5 resolved) | [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) §1 (E11, audited); [monotone-lap-cq-506.md](monotone-lap-cq-506.md) |

These rows are outside this packet's extraction target except for this record; no new bound is claimed.

## Evidence / epistemic class

- [proved arithmetic]: ratios, failure-probability identities, meter contribution formula, `R(45)`, `R(46)`, `C_LO` values, and the simple inequalities above (checked by [verify_506_const_rows_44_46.py](verify_506_const_rows_44_46.py)).
- [numerical/imported]: exact maxima/majorants/tails are as reported by the cited source notes and their verifiers; this note does not rerun those source verifiers, it records and sanity-checks the stated arithmetic.
- [judgement]: none for rows 44-46 constants; rows 19-24 remain judgement/absolute as listed; row 29 has an explicit `C_Q` note but the map table is not yet updated (R-C46-1).

## Verification

```sh
python3 -I docs/research/verify_506_const_rows_44_46.py
python3 -I docs/research/verify_506_const_rows_44_46.py --mutate
python3 scripts/check-research-docs.py
```

The verifier prints `OK` and exits 0; `--mutate` makes one false variant per block fail and exits 1.
