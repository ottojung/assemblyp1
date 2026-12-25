# Independent audit: const-rows-44-46-506.md (rows 44-46 explicit constants; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-25
**Audit target:** `origin/research/506-s51-const4446-20261225` at `883a16af69aed455a8ed191cd7fd16a5ba72d636` (note `docs/research/const-rows-44-46-506.md`, verifier `docs/research/verify_506_const_rows_44_46.py`), audited from scratch (this agent did not author the target).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only; exactly `epsilon = 1/20`; length-blind; `N_A <= C N*(B,L,delta)` uniformly in `B>=L`, `0<delta<=1/8`; worst-case word-RAM `O(nL)`). No milestone 2 claim; no general lower bound.
**Sources checked:** [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (Theorem RM / Proposition SC-RM / Lemma LM / §2.3 / §3.2 / §4), [full-length-marker-proposer-506.md](full-length-marker-proposer-506.md) (Theorem FM / §4 / §5 / Proposition RB), [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) rows 44-46 and 19-24,29, [monotone-lap-cq-506.md](monotone-lap-cq-506.md), [list-completeness-map-v2-506-review.md](list-completeness-map-v2-506-review.md) (R-V2-5 context).

## 0. Verdict

**PASS with repairs R-C46-1.** The row 44-46 constants/bounds recorded in the note match the cited source theorem/line locations, and the arithmetic identities/inequalities checked are correct. The verifier passes and `--mutate` is caught. One statement is narrowed: row 29 is no longer a remaining judgement constant in the same way as rows 19-24 because `monotone-lap-cq-506.md` gives an explicit `C_Q` (resolving R-V2-5); the map table still shows "absolute" but the note should not classify row 29 as remaining judgement without that qualification.

## 1. Rows 44-46 constants/bounds vs cited source

**Verdict: PASS.**

### Row 44-45 (`XREP-RMs`/`XREP-RMm`, medium-and-dominant-runs-506.md)

| Note claim | Source check | Arithmetic | Verdict |
|---|---|---:|---|
| `c_RM = 6 x 10^10` (Theorem RM; Proposition SC-RM) | Proposition SC-RM states "With `c_RM = 6 x 10^10`: ..."; Theorem RM states "raw-complete ... with `c_RM = 6 x 10^10`". | `6e10 >= 5.77500e10` yes. | PASS |
| Exact max `5.775005 x 10^10` at `(L,j,k)=(404,1,30)` (`h_min=405`, `k=k_S=30`), `H < 12800` | Proposition SC-RM "Exact range": "the maximum is `5.77500 x 10^10`, at `L = 404`, `j = 1`, `k = 30`". Note gives 5.775005e10 (one extra digit) consistent with source's 5.77500e10 and ratio below. | Consistent. | PASS |
| Ratio `5.775005e10/5.33806e10 = 1.0818546...` (source 1.0819) | Proposition SC-RM: "That is `1.0819` times `XREP-R`'s `5.33806 x 10^10` there." | `5.775005e10/5.33806e10 = 1.0818546...` yes. | PASS |
| Majorant `H>=12800`, `42<=k<=400`: `G(k):=Phi(k,max(12800,(5/4)^k))`; max `G(42)=1.468 x 10^10` | Proposition SC-RM "Majorant region" states same form and `G(42) = 1.468 x 10^10` is the maximum on `42 <= k <= 400`. | `1.468e10 < 6e10`. | PASS |
| Tail `k>400`: every non-constant term decreases from `k=400`; sum of non-constant terms below `2 x 10^-7` at `k=400` (two-block `4.4 x 10^-8`, `XREP-R` part `6.2 x 10^-8`, rest below `10^-31`); majorant below meter constant `+ 2 x 10^-7` for every `k>400` | Proposition SC-RM "Tail" states the same decomposition and numbers. | `4.4e-8 + 6.2e-8 + 1e-31 = 1.06e-7 < 2e-7`. | PASS |
| Meter contribution `<= (2/3)*52500*16*4*36*rho*0.6932*14 = 8.25268464 x 10^8` (`rho=3307/3136`) | §2.3 "Is it within the budget?" gives the same formula/value (`8.25 x 10^8`); Proposition SC-RM gives `8.253 x 10^8`. | Exact product `= 8.25268464e8` (verifier). | PASS |
| `m_D = ceil((36 rho H^4/L + 2(R + 1) H^2) * 0.6932 * bitlen(8192))` (`bitlen(8192)=14`) | §3.2 parameters and §2.3 state same formula (displayed as `*14`). | `bitlen(8192)=14` yes. | PASS |
| `m_B = B(2k + 1, 1/(4H), 24576 H)` | §3.2 parameters states same. | Formula match. | PASS |
| `N_blk = N_c + m_T + m_R + m_E + m_B + m_D`; `W_blk = W_blk(XREP-R) + 3V((2k + 1) m_B + (2k + 3)^2) + 4 L m_D + 16 V L`, `V=2H` | §3.2 states same (with `W_blk(XREP-R)` including rounding term per R-PR-2/R-MD-3). | Formula match. | PASS |
| Per-block failure `<= 2^-9 + 2*2^-12 = 10 * 2^-12 = 0.00244140625` (G_c,G_T,G_R,G_E each `<=2^-11`; G_B,G_D each `<=2^-12`) | Theorem RM proof "Events": "each failing with probability at most `2^-11` ..." and "fails with probability at most `2^-12`..." and "The block fails with probability at most `2^-9 + 2 * 2^-12 = 10 * 2^-12`". | Identity exact. | PASS |
| Overall vote failure `<= 2^g (10 * 2^-12)^{g/2} = (40/4096)^{g/2} <= 2^{-1.66 u} <= 2^-u` for `g >= u/2`, `u>=3` | Theorem RM proof "Circuit and amplification": same formula and bound. | `(40/4096)^(1/4)=2^(-1.6695...) <= 2^-1.66`, and `g>=u/2` gives `<=2^(-1.6695*u)<=2^-u`. | PASS |
| Time worst-case `O(nL + L)` word-RAM; block work `O(W_blk)` and `g W_blk <= nL` | Theorem RM (B3) and proof "Work" state `O(nL + L)` / `O(W_blk)` / `g W_blk <= nL`. | N/A (asymptotic). | PASS |
| List size one word per branch; family of two branches (`XREP-RMs`,`XREP-RMm`) | Theorem RM / §5(v) states "One word per branch. The family has two branches..." | Count matches. | PASS |

### Row 46 (`FMARK`, full-length-marker-proposer-506.md)

| Note claim | Source check | Arithmetic | Verdict |
|---|---|---:|---|
| `c_FM = 1.25 x 10^12` (Theorem FM; Proposition RB) | Theorem FM states `c_FM = 1.25 x 10^12`; Proposition RB states "So `c_FM = 1.25 x 10^12` suffices." | `1.25e12 >= 1.2070e12`. | PASS |
| Exact `Need(L)` max on `400 <= L <= 2 x 10^5` is `1.2070 x 10^12` at `L=414` (`Need(L) := (2/3) 10^8 max(N_blk/L, W_blk/L^2)`) | Proposition RB states same max/location/formula. | Consistent. | PASS |
| Majorant `L >= 2 x 10^5`: `M(2 x 10^5)=7.42 x 10^10`; terms `a (ln L)^j (ln ln L)^i L^{-q}` with `a>=0,i<=1,j<=6,q>=0.77`, decreasing once `q ln L > j+1` (holds for `L>=2 x 10^5`) | Proposition RB states same. | `ln(2e5)=12.206...`, `q*ln L >= 0.77*12.206 = 9.399 > 7 >= j+1`. | PASS |
| Parameters at `L=400`: `k=26`, `N_c=32`, `m_T=118971`, `m_V=1910`, `N_blk=120913`, `W_blk=2.63 x 10^9` | §4 states same values. | `32+118971+1910=120913`. | PASS |
| `N_c = ceil(8.32 x 20^k/19^k)` | §4 states same. | For `k=26`, `ceil(8.32*(20/19)^26)=32`. | PASS |
| `m_T = ceil(Gamma(k) ell L/(B pT))`, `Gamma(k)=52 + ceil(k^2/2000)`, `ell=0.6932 bitlen(Y)`, `Y=2^12(2 k N_c L + 3k)`, `B=floor(L/k)`, `pT=19^k/20^k` | §4 states same formulas. | Formula match. | PASS |
| `m_V = ceil(33 x 0.6932 bitlen(3L 2^11)/pT)` | §4 states same. | Formula match. | PASS |
| `N_blk = N_c + m_T + m_V`; `W_blk = k(m_T k B + 4) + N_c L (3k + 1) 2k (bitlen(m_T k B) + 1) + m_V(3L + 3k) + 10L + L^2` (up to factor 3; actual <= `3 W_blk`) | §4 states same formula and factor-3 bound; Theorem FM proof "Work (B3)" states `at most 3 W_blk`. | Under guard `g*W_blk <= nL`, total `<= 3*nL`. | PASS |
| Per-block failure `<= 2^-12 + 2^-12 + 2^-11 = 2^-10` (G_c,G_T,G_V) | Theorem FM proof states same. | Exact. | PASS |
| Overall vote failure `<= 2^g 2^{-5g} <= 2^{-2u} <= 2^-u` for `g>=u/2`, `u>=3` | Theorem FM proof states `2^g 2^{-5g} <= 2^{-2u} <= 2^-u`. | `2^g*(2^-10)^(g/2)=2^(-4g) <= 2^(-2u)`. | PASS |
| Time worst-case `O(nL + L)`; guard keeps `g W_blk <= nL`, `g N_blk <= n`; work at most `3 nL` (R-FM-5) | Theorem FM (B3) states `O(nL + L)` and guard/work bounds; §5/Proposition RB gives guard arithmetic. `3 nL` is the direct consequence of `3*W_blk` per block and `g*W_blk <= nL` (not a separate literal string in source, but implied). | Consequence correct. | PASS (consequence made explicit) |
| Family-count effect: `45+1=46`, `R(46)=71.7996 + 6 log2(46/16)=80.941... <= 89.8` | §8 / map §1.3 state same. | `R(46)=80.9410...`; `R(45)=80.7508...`. | PASS |

## 2. "Remaining judgement rows 19-24,29" consistency

**Verdict: PASS with repair R-C46-1 (narrowing).**

- Rows 19-23 (`BALC_Q`, `Q=2..6`): map v2 row states `absolute` (no numeric value) with source [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md) §1. Consistent.
- Row 24 (`GEM`): map v2 row states `absolute (n >= C L^3 t)` (C,t not named as a single explicit absolute in map) with source [gap-elimination-markers-506.md](gap-elimination-markers-506.md) §1. Consistent.
- Row 29 (monotone lap): map v2 row still states `absolute` with source [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) §1 (E11, audited). However R-V2-5 (map v2 review) flagged row 29's read constant as unquantified, and [monotone-lap-cq-506.md](monotone-lap-cq-506.md) (merged on `optimal-noisy`) provides an explicit `C_Q(Q)=160000*K_Q` as an admissible constant, explicitly resolving R-V2-5. Therefore row 29 is **not** a remaining judgement constant in the same way as rows 19-24; it has an explicit constant note, while the map table has not yet been updated to show the numeric formula.

**R-C46-1 (narrowing, applied in target note).** The note's section title/body listed row 29 alongside rows 19-24 as "Remaining judgement / ... remain judgement/absolute as listed". Narrowed to: rows 19-24 remain judgement/absolute as listed; row 29 was the R-V2-5 judgement case and now has an explicit `C_Q` in `monotone-lap-cq-506.md` (merged), though the map v2 table still shows `absolute`. No new bound claimed.

## 3. Verifier rerun and arithmetic coverage

**Verdict: PASS.**

Reran on the target note/verifier (this branch, after merge of `origin/optimal-noisy`):

```sh
python3 -I docs/research/verify_506_const_rows_44_46.py
# OK: const-rows-44-46-506 checks passed (5 blocks: A-E)
python3 -I docs/research/verify_506_const_rows_44_46.py --mutate
# OK: --mutate caught 6/6 mutations
```

Coverage (matches claimed arithmetic): block A checks `c_RM`/exact-max/ratio/G(42)/meter formula/tail-sum identities; B checks RM per-block failure identity and vote bound for `u=3..199`; C checks `c_FM`/majorant/L=400 parameter identities; D checks FMARK per-block failure identity and vote bound for `u=3..199`; E checks `R(45)/R(46)/C_LO(45)/C_LO(46)` and SHORT dominance. It does **not** rerun the source verifiers and does not re-derive source maxima/majorants/tail decompositions or the full `m_D/m_B/W_blk` formula structures — which is consistent with the note's stated scope ("sanity-checks the stated constants", "Does NOT rerun the source verifiers").

## 4. Scope / labels / non-claims

**Verdict: PASS.**

The note is labeled "research note (proof-hygiene / constant extraction), not Lean-checked", states "No new theorem is proved; no milestone 2 completion is claimed", cites the scope lock, and uses `[proved]`/`[numerical]`/`[judgement]` labels. The numerical maxima/tail/majorant claims are attributed to source verifiers; arithmetic identities are marked proved. No general lower bound or milestone completion is claimed.

## Recommended small follow-up

- When map v2 is repaired/merged, update row 29's table cell to reference `monotone-lap-cq-506.md` / the explicit `C_Q(Q)=160000*(8*Q^2*16^Q+2)` (or the chosen displayed constant) so the map and the constant notes agree.

Overall for merge into `optimal-noisy`: **PASS with repairs R-C46-1 (row 29 judgement-status narrowed to reflect merged row29cq/R-V2-5 resolution; no theorem/constant changed).**
