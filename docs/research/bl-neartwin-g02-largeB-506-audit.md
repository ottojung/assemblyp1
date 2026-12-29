# Audit: `bl-neartwin-g02-largeB-506` (R1/near-twin gap, g0=2 large-B crossing)

Audited target: `research/506-s51-bl-neartwin-g02-largeB-20261229` at commit
`810c52d3f24314b5439e3c7771496cd6b8be2153` (note
`docs/research/bl-neartwin-g02-largeB-506.md`, verifier
`docs/research/verify_506_bl_neartwin_g02_largeB.py`).

Base: `origin/optimal-noisy` (fetched into detached HEAD context) / audit branch
`research/506-s51-bl-neartwin-g02-largeB-audit-20261229` based on the target
commit.

Scope lock (506, milestone 2): exactly `epsilon = 1/20` symmetric substitution,
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of
common length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`, worst-case
word-RAM `O(nL)` for `n>=1`. No other noise rates. No closure claim.

## Commands run

- `python3 -I docs/research/verify_506_bl_neartwin_g02_largeB.py` → `OK`.
- `python3 -I docs/research/verify_506_bl_neartwin_g02_largeB.py --mutate` →
  `MUTATION FAIL`, exit 1.
- `python3 scripts/check-research-docs.py` → `research documentation integrity checks passed`.

## Checklist

| Item | Status | Evidence / note |
|---|---|---|
| Scope lock `epsilon=1/20` stated and used | PASS | Note states `Exactly epsilon = 1/20`, `lambda=14/15`, `K=lambda I + (1-lambda)Pi` (57/60 identity, 1/60 otherwise); no other noise rate. |
| No closure / no residual-membership claim | PASS | Title/Status say "candidate ... near-twin gap undecided; no closure claim"; §5 says "not proved and not refuted"; §7 explicitly disclaims confirmed residual member, near-twin decision, g0>=2 obstruction, B>L residual closure, milestone-2 closure, general lower bound, other noise rate, Lean check. |
| g0>=2 large-B construction (structural) | PASS | Independent recomputation: `L=3e9`, `B=2^63`, `h=B-2`, `h'=B-6`, `p=B/2+1,q=B/2-3,p'=B/2-1,q'=B/2-5`, `g0=gcd(h,h')=2`, `lcm=h*h'/2=prod/2`, `p+q=h`, `p'+q'=h'`, `min(p,q,p',q')>=L`, `h!=h'`. Verifier checks these. |
| Primitivity / two-block singleton-fibre argument | PASS | `B/2` is a power of two (for `B=2^63`), so `B/2-3` and `B/2-5` are odd and `gcd(p,q)=gcd(p',q')=1`; hence `A^p C^q` / `A^{p'}C^{q'}` are primitive. The figure-8 de Bruijn Eulerian-uniqueness argument is stated; verifier mechanically checks window multisets, D formula on actual windows, and Eulerian uniqueness for small same-family instances (`B in {24,28,32}`, `L=3`). |
| Explicit D formula / clean TV | PASS | Algebra recomputed: `num_A=(p-L+1)h'-(p'-L+1)h=4L-12=11_999_999_988`, `num_C=4L+4=12_000_000_004`, `num_M=h'-h=-4`, sum `num_A+num_C+2(L-1)num_M=0`, clean TV numerator `16L-16`. Matches note and verifier. |
| A-count bound (Hoeffding) | PASS | Under `A^L`, `P(N_A>=0.9L) >= 1-exp(-0.005*L)` (Hoeffding, mean 0.95L, gap 0.05L). Under `C^L`, mean `L/60`. Under `A^r C^{L-r}`, mean `r*14/15+L/60 <= 0.894L` for `r<=0.94L`, so tail `<=exp(-0.000072*L)`; at most `0.06L` such `r` exceed 0.94L. Index reparameterization gives `sum_{r=1}^{L-1}(P_{A^rC^{L-r}}+P_{C^rA^{L-r}})=2*sum_{r=1}^{L-1}P_{A^rC^{L-r}}`; combined with D coefficients this yields `TV(q_S,q_g) >= (3.52L-29)/prod` (safe constant). Verifier checks tail magnitudes and the algebraic Gamma lower bound. |
| R1 / Gamma lower bound | PASS | `Gamma = D_B*lcm^2 = D_B*prod^2/4 >= TV^2/2*prod^2/4 >= (3.52L-29)^2/8 = 13,939,199,923,440,000,105.125 >= 1.39e19 > G0=3.33e12`. Independent recomputation matches. |
| Crossing formula / threshold arithmetic | PASS | A-count lower asymptotic `D_B >= 6.1952*L^2/B^4` vs near-twin threshold `kappa*L/B^3` gives crossing `B > 6.1952*L/kappa = 5.876e18`; `2^62 < B_cross < 2^63`. For `B=2^63`: `log2(lower)=-186.404`, `log2(threshold)=-185.754`, `log2(clean asymptotic)= -155.518` (threshold-lower gap ~0.650 bits; clean-threshold gap ~30.236 bits). Matches note. |
| Clean D_B upper-bound direction / asymptotic | PASS | Data processing gives `D_B(q_S,q_g) <= D_B(p_S,p_g)`. Exact Decimal small-B same-family checks (`L=1000`, `B in {10^6,10^7,10^8}`) give `D_B(p_S,p_g)*B^3/L` near 4 and `TV*B^2/L` near 8 (verifier). Large-B `4L/B^3` is used as the stated asymptotic/upper-bound scale, consistent with those checks. |
| Large-B gap persistence | PASS | Verifier checks `B=2^64` (lower below threshold, clean above, gap grows by ~1 bit per B doubling) and `B=2^20000` (same qualitative gap: lower far below threshold, clean ~30 bits above threshold). Arithmetic consistent. |
| R2 / marker arithmetic | PASS | `g0=2 < sqrt(L/5.5e8)=2.3355`; `L=3e9 > Q_B*g0^2-4=83,999,996`; `B_marker=G0*g0^2/(kappa*L) ~ 1.404e12`; `2^63 >> B_marker`; `B_cross >> marker`. Verifier checks. |
| Verifier integrity / mutation | PASS | `--mutate` perturbs `kappa` and is caught by the constant-range assertion (`MUTATION FAIL`, exit 1). Script is stdlib-only, deterministic, no network. |
| Research-doc integrity check | PASS | `python3 scripts/check-research-docs.py` passes. |

## Minor notes (non-blocking)

- N1 (wording): §4 says "By mixed-window symmetry, ..." where the equality
  uses an index reparameterization (`sum_r P_{C^rA^{L-r}} = sum_r P_{A^{L-r}C^r}
  = sum_r P_{A^rC^{L-r}}`), not pointwise equality of the two mixed window
  types at the same `r`. The resulting `8*sum_{r=1}^{L-1}P_r` bound is
  mathematically correct; only the wording is slightly loose.
- N2 (scope of mechanical check): the singleton-fibre Eulerian-uniqueness
  argument is plausible and is mechanically checked on small same-family
  instances, but not Lean-checked; the note's "proved argument" label should be
  read as a proof sketch/argument, consistent with the note's own epistemic
  class.

No repairs applied.

## Verdict

**PASS.**

The target note's bounded claims are supported by the verifier and by
independent arithmetic recomputation: the g0=2 large-B construction is
structurally correct, the A-count Hoeffding/R1 lower bound is valid, the
crossing and near-twin gap arithmetic are correct, and the note makes no
closure/general-lower-bound/other-noise-rate claim. The near-twin inequality
for this large-B candidate remains undecided, as stated.

## Ledger

- Question: Independent audit of
  `research/506-s51-bl-neartwin-g02-largeB-20261229` commit
  `810c52d3f24314b5439e3c7771496cd6b8be2153`.
- Result: PASS. Verifiers pass (`OK`, `--mutate` -> `MUTATION FAIL`), research-doc
  check passes, and the construction/bounds/gap arithmetic recompute.
- Epistemic class: audit (independent arithmetic recomputation + verifier run);
  not a new proof, not a near-twin decision, not a residual member, not Lean.
- Assumptions: scope lock 506 / epsilon=1/20; target note's stated parameters
  (`L=3e9`, `B=2^63` primary; `2^64`,`2^20000` secondary); Hoeffding bound for
  Bernoulli sums as used.
- Evidence: `python3 -I docs/research/verify_506_bl_neartwin_g02_largeB.py` = OK;
  `--mutate` = MUTATION FAIL (exit 1);
  `python3 scripts/check-research-docs.py` pass; manual recomputation recorded in
  this audit.
- Failed approaches: none needed; no repairs required.
- Recommended next packet: (per target note, still open) channel-aware lower or
  upper bound on `D_B(q_S,q_g)` for this g0=2 two-block family above the
  crossing (or a general g0>=2 structural obstruction in the R2-admissible
  regime); do not treat the clean upper bound alone as a near-twin certificate.
- Branch: `research/506-s51-bl-neartwin-g02-largeB-audit-20261229`
- Commit: (this commit)
