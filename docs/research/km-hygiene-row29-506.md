# K_M / row-29 proof-hygiene follow-up (#506, M2, epsilon=1/20 only)

Status: small proof-hygiene note (no new math, no closure claim). 2026-12-28,
written against `origin/optimal-noisy`. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2
only, exactly `epsilon = 1/20`, primitive circular singleton own-length
`L`-spectrum fibre, unknown `h >= L >= 2`, common read length `L`, `n` iid
uniform-start oriented reads, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
No other noise rates. No milestone closure claim.

## Purpose

Resolve the proof-hygiene side of the row-29 / `K_M` dependency recorded in the
v2 completeness map (HANDOVER P5 follow-up). This note only restates/cites the
existing quantified `K_M` bound and makes the row-29 dependency, B-independence,
and word-RAM dependence explicit. No new mathematical claim is introduced.

## Row-29 / K_M dependency (restated)

Source map: [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md).

- **Row 29** is `monotone lap` (`(D)+(A)-(E)`, `R3`, `L >= 400`, `c_q` stated as
  `absolute`, `O(nL)`, source
  [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) §1, E11
  audited, state M). The source now gives an explicit sufficient `C = C_Q(Q)`
  via R-MLC-1 (`C_Q(Q)=160000*(8*Q^2*16^Q+2)`, Q-dependent, not claimed optimal;
  [monotone-lap-cq-506.md](monotone-lap-cq-506.md)); the v2 map row/§1.3 still
  carries the "sufficiently large fixed integer `C = C_Q`" / judgement wording
  (v2 line 312 and row 29 / §1.3).
- **`K_M`** is the Lemma M constant for the deterministic/exact membership test
  "`g in C_506(L)`" (primitivity + de Bruijn multigraph + CRT/BEST determinant
  test mod primes), source
  [tournament-bgl-506.md](tournament-bgl-506.md) Lemma M (audited PASS
  R-BG-1..R-BG-10). The tournament/Guard M uses it via the condition
  `C >= 17500 k K_M` (Proposition LC-K step 3 / LO-P first half, as cited in v2
  §5 step 2 and §3.6).
- **Dependency (map caveat, R-V2-5 / §1.3 / line 315):** v2 states the family
  constant equality `C = max(18 max_q c_q + 1, C_LO(k)) >= 18 * 2^4140 + 1` for
  every family containing `SHORT`, with equality unless one of the
  judgement-level constants of rows 17–24 and 29 exceeds `2^4140`, or
  `K_M > 2^4123` (v2 §1.3). v2 line 315 also records: "`K_M` is not quantified;
  `C_LO(k)` is quoted at `K_M = 10^9` (map §3.6)." Row 29 is therefore coupled
  to the same equality-caveat hygiene family as `K_M`: row 29 contributes a
  source-quantified but Q-dependent constant (R-MLC-1; v2 still records
  judgement/absolute wording); `K_M` contributes the Lemma-M/Guard-M side.

## Explicit quantified K_M (cited, no new math)

Source: [km-quantified-506.md](km-quantified-506.md) (audited PASS
R-KMQA-1..R-KMQA-4), with same bound in
[506-proof-hygiene-km-lemma-m-506.md](506-proof-hygiene-km-lemma-m-506.md).

For a candidate circular word `g` of length `h >= L >= 2`:

- `need(h) = 2h + h*ceil(log2 h) + 1 = 2h + h*max(1, bitlen(h-1)) + 1`.
- `X(h)` is the least prime with `S(X(h)) := sum_{p <= X(h)} floor(log2 p) >= need(h)`.
- `P(h) = pi(X(h))`.
- Conservative residue-op count:
  `K_M^{res}(h) <= X(h)*bitlen(X(h)) + P(h)*(h^3 + 3*h^2 + 4*h) + h^2 + h`.
- Explicit sufficient bound (not optimal): `K_M^{res}(h) <= 20*h^4` for all
  `h >= 2` (residue-arithmetic operations `+,-,*,inverse mod p`, `p <= X(h)`).
  Evidence: finite check `2 <= h <= 20000` (max `T/h^4 = 11.875` at `h=2`) and
  arithmetic implication for `h >= 20000` under the imported Rosser-Schoenfeld
  envelope cited by Lemma M (see km-quantified for the exact imported/cited
  assumptions).
- Word-RAM normalization (R-BG-1): `K_M_word(h) <= 20 * C_word(c0) * h^4`, so
  one may take `K_M^{res} := 20` and `K_M := 20 * C_word(c0)` (absolute in `h`
  for fixed word-model constant `c0`).

This makes the `K_M <= 2^4123` equality caveat vacuous on the Lemma-M side
(polynomial in `h`, not exponential in a 4123-bit sense); it does not change
Lemma M correctness, Guard M's logical role, row 29's constant, or any
milestone-2 closure claim.

## B-independence / word-RAM dependence (explicit)

- **B-independence (Lemma M / K_M):** The membership test and the
  `K_M^{res}(h) <= 20*h^4` bound depend on the candidate length `h = |g|` and on
  fixed arithmetic/model constants only; they do **not** depend on the ambient
  upper bound `B`. The Guard M condition used by the tournament is
  `C >= 17500 k K_M` (also B-independent). The estimator receives neither `h`
  nor `B` (scope lock); `B` enters the statistical target
  `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, not the Lemma-M arithmetic.
- **B-independence (row 29):** Row 29 (monotone lap) is stated in v2 as
  `absolute` constant, `O(nL)`, `R3`, `L >= 400`; no B dependence is stated or
  required by the map. The monotone-lap source now gives an explicit sufficient
  `C_Q(Q)=160000*(8*Q^2*16^Q+2)` (R-MLC-1, Q-dependent, not claimed optimal;
  [monotone-lap-cq-506.md](monotone-lap-cq-506.md)), while v2 still carries
  "sufficiently large absolute" / `C_Q` judgement wording (map-side hygiene).
  The constant is B-independent (depends on Q only, not on B).
- **Word-RAM dependence:** Per R-BG-1, residues are below `X(h)^2 <= poly(nL)`
  under Guard M, so each mod-`p` residue is `O(1/c0)` words in the
  `c0*log2(nL+2)`-bit word-RAM model. The count `K_M^{res}` is in mod-`p`
  residue-arithmetic operations; word operations are `K_M^{res} * C_word(c0)`.
  This does not introduce dependence on `B`; it depends on the word model and on
  `h`/`nL` through residue size. The scope-lock runtime target remains
  worst-case `O(nL)` for `n >= 1` including preprocessing and output.

## Remaining hygiene obligations (exact)

- [x] State explicit quantified `K_M` formula/value with source citation (this
      note; km-quantified-506.md).
- [x] Restate row-29 / `K_M` dependency and the v2 equality-caveat coupling
      (R-V2-5 / §1.3 / line 315).
- [x] Make B-independence explicit (K_M / Guard M / row 29).
- [x] Make word-RAM dependence explicit (R-BG-1, `C_word(c0)`, residue-op vs
      word-op normalization).
- [ ] **Row 29 constant: source explicit via R-MLC-1; v2 map wording still judgement.** The
      monotone-lap source now gives explicit sufficient `C_Q(Q)=160000*(8*Q^2*16^Q+2)`
      (Q-dependent, not claimed optimal;
      [monotone-lap-cq-506.md](monotone-lap-cq-506.md) R-MLC-1). The v2 row/§1.3
      still carries "sufficiently large fixed integer C=C_Q" / judgement wording;
      a map-hygiene packet can cite R-MLC-1 (separate map-hygiene packet).
- [ ] **Rows 17–24 constants still unquantified/absolute in source/map
      (judgement).** Same equality-caveat family as row 29 (v2 §1.3).
- [ ] **K_M asymptotic branch is imported-RS-envelope evidence.** The
      `h >= 20000` part is arithmetic under the imported Rosser-Schoenfeld
      envelope cited by Lemma M / km-quantified (not re-proved here); finite
      range `h <= 20000` is directly checked. This is already labeled in
      km-quantified; no new math added here.
- [ ] **Map-facing follow-up (optional hygiene):** if desired, update v2 map text
      to cite `K_M^{res} <= 20*h^4` (km-quantified) instead of "not quantified",
      while keeping the row-29/rows-17-24 judgement caveat separate. Not done
      here (map edit is a different packet; this note is the row-29/K_M hygiene
      artifact requested).

## Evidence

- Cited quantified source:
  `python3 -I docs/research/verify_506_km_quantified.py` (PASS, exit 0).
- Existing hygiene source:
  `python3 -I docs/research/verify_506_proof_hygiene_km_lemma_m.py` (PASS).
- This note's checker:
  `python3 -I docs/research/verify_506_km_hygiene_row29.py` (PASS).
- Docs integrity: `python3 scripts/check-research-docs.py` (PASS).

## Epistemic class

- [proved/cited]: Lemma M correctness and Guard M role as audited in
  tournament-bgl-506; finite/asymptotic arithmetic for the explicit `K_M` bound
  as recorded in km-quantified and checked by verifiers.
- [imported]: Rosser-Schoenfeld asymptotic envelope as cited by Lemma M /
  km-quantified (not re-proved here).
- [judgement/unchanged]: row 29 and rows 17–24 absolute constants remain
  unquantified in their source notes/map.
- No new theorem, no milestone-2 closure claim.
