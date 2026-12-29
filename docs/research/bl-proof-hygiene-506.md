# Proof Hygiene Note M2 #506, epsilon=1/20

**Scope**: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly epsilon=1/20, primitive circular singleton own-length L-spectrum fibre truths of unknown length h>=L>=2, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B, target N_A <= C N*(B,L,delta) uniformly in B>=L and 0<delta<=1/8, worst-case word-RAM O(nL) for n>=1). No other noise rates. No milestone closure claim.

Status: proof-hygiene synthesis (repaired on audit branch `research/506-s51-blas-proof-hygiene2-audit-20261229`; repairs R-BLH-1..R-BLH-4 in [bl-proof-hygiene-506-audit.md](bl-proof-hygiene-506-audit.md)). It restates constants already present in the cited merged sources; it proves no new theorem and changes no leaf label.

---

## Row-number disambiguation (R-BLH-1)

In [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §1.1:

- map rows **44** and **45** are `XREP-RMs` and `XREP-RMm` from [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), each with read constant `c_q = 6 x 10^10` ([const-rows-44-46-506.md](const-rows-44-46-506.md));
- map row **46** is `FMARK` from [full-length-marker-proposer-506.md](full-length-marker-proposer-506.md), with read constant `c_q = 1.25 x 10^12` ([const-rows-44-46-506.md](const-rows-44-46-506.md)).

The three "session-44/45/46" constant blocks below are the separated-length certificate, bounded-ambiguity length certificate and gap-elimination markers extracted in [row-constants-506.md](row-constants-506.md). They correspond to map rows **17** (retired), **18-23** (row 18 retired; rows 19-23 kept) and **24**, not to map rows 44-46. Common conversion (from `X5(2)`): `c_B = ln(2) / (684 * v5)`, `v5 = 45472/855` (`c_B ~ 1.905423e-5`), with `N*(B,L,2^-u) >= c_B B^4 u / L` for `B > L`, `u >= 3`.

---

## R-SEPG-4: Per-comparison bound

For every integer L >= 2, the per-comparison error probability satisfies

```
p_cmp <= 1 / (1000 * L)
```

*Exhaustive check*: L = 31 .. 50000 with D = tau_0(L); analytic tail for L >= 50000; vacuous for L <= 30 (tau_0(L) > 3L^2/(4(L-1))). Source: [sepgen-r4-506.md](sepgen-r4-506.md) §§2-5 (proof plus exhaustive finite certificate and analytic tail).

The worst ratio p_cmp * L over L = 31..50000 is at L = 35, with value `0.000266...` (< 0.001).

---

## Session-44/45 separated length certificate (map row 17, retired; not map row 44)

Source: [row-constants-506.md](row-constants-506.md) §2 (from [separated-length-certificate-506.md](separated-length-certificate-506.md)).

- `c_B = ln(2) / (684 * v5)`, where `v5 = 45472/855`
- algorithmic budget constant `C_alg^{sep} = 873814`
- Budget bound: `n >= 873814 * L^3 * u` for `L >= 2`, `u >= 3`
- Raw-completeness constant: `c_q^{sep} <= C_alg^{sep} / c_B < 4.586 x 10^10`

---

## Session-44/45 bounded-ambiguity length certificate (map rows 18-23; not map row 45)

Source: [row-constants-506.md](row-constants-506.md) §3 (from [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md)).

- `C_Q^{cert}(Q) = 2^28 * (Q + 1)^2` (Q-dependent, `1 <= Q <= 6`)
- certification budget `n >= 2 * (C_Q^{cert} + 1/8) * (5/3) * L^3 * u` for `L >= 2`, `u >= 3`

Per-Q bounds on `c_q / c_B` (strict ceilings matching the source verifier):

| Q | c_q/c_B bound |
|---|---|
| 1 | < 1.879 x 10^14 |
| 2 | < 4.227 x 10^14 |
| 3 | < 7.514 x 10^14 |
| 4 | < 1.174 x 10^15 |
| 5 | < 1.691 x 10^15 |
| 6 | < 2.302 x 10^15 |

Caveat (from row-constants §3): this is the certification-side explicit constant; the end-to-end constant also inherits the source note's cited generator-guard domination (`C_gen` not re-derived in row-constants), labelled [judgement, cited] there.

---

## Session-46 gap-elimination markers (map row 24; not map row 46)

Source: [row-constants-506.md](row-constants-506.md) §4 (from [gap-elimination-markers-506.md](gap-elimination-markers-506.md)).

- algorithmic budget constant `C_alg^{gap} = 225869826`
- Budget bound: `n >= 225869826 * L^3 * u` for `L >= 2`, `u >= 3`
- Raw-completeness constant: `c_q^{gap} <= C_alg^{gap} / c_B < 1.186 x 10^13`

---

## Row 29: Explicit constant (monotone lap)

- `C_Q^{lap}(Q) = 160000 * (8 * Q^2 * 16^Q + 2)` for `Q >= 1` (distinct from the bounded-ambiguity `C_Q^{cert}` above)

Source: [monotone-lap-cq-506.md](monotone-lap-cq-506.md) (R-MLC-1). The source now gives this explicit sufficient (not claimed optimal) constant; the list-completeness map v2 wording still says "absolute"/"sufficiently large" (see [km-hygiene-row29-506.md](km-hygiene-row29-506.md)), so the formula is source-side explicit only.

---

## K_M Quantification

Source: [km-quantified-506.md](km-quantified-506.md) (see also [506-proof-hygiene-km-lemma-m-506.md](506-proof-hygiene-km-lemma-m-506.md)).

- `K_M^{res}(h) <= 20 * h^4` for all `h >= 2`, in mod-p residue-arithmetic operations
- Word-RAM normalization: `K_M^{word}(h) <= 20 * C_word(c0) * h^4` (R-BG-1), so `K_M := 20 * C_word(c0)` for fixed word-model constant `c0`
- Finite check: `h = 2 .. 20000` verified, max `T / h^4 = 11.875` at `h = 2`
- Asymptotic branch (`h >= 20000`): `P(h)/h <= 15` and total `<= 16 h^4 < 20 h^4`, using the imported Rosser-Schoenfeld envelope cited by Lemma M (`X(h) <= h*(8 log2 h + 17)`); this branch is imported-envelope evidence, not a standalone re-proof of Rosser-Schoenfeld

---

## B-independence and word-RAM

These restate the scope lock; no new claim is proved here.

- B-independence: estimator receives neither h nor B
- Worst-case word-RAM: O(nL) for n >= 1 (including preprocessing and output)
- n iid uniform-start oriented reads of common length L

---

## No closure claim

This note gives explicit per-comparison bounds, constant extractions, and K_M quantification without claiming milestone completion; no leaf label changes and no other noise rate is considered.
