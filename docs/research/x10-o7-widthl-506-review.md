# Independent audit: `x10-o7-widthl-506.md` (O7/E27 width-L / order-growing boundary)

Status: **independent audit review (no new theorem; O7 stays OPEN).** Session 50, 2026-12-23, branch
`research/506-s50-o7widthlaudit-20261223`, based on
`origin/research/506-s50-o7widthl-20261223` at `05981b1c` with
`origin/optimal-noisy` merged in. I wrote none of the audited material and
reused none of its code: my independent exact verifier is
[verify_506_x10_o7_widthl_audit.py](verify_506_x10_o7_widthl_audit.py)
(stdlib + `fractions.Fraction` only, no randomness, no floating point in any
decision).

Scope lock (unchanged): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).
No other noise rate considered. No general lower bound, no milestone
completion.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma 1: same-length distinct-rotation `S,g in C_506(L)` => `D_L(S)!=D_L(g)` and `q_S!=q_g`; uses singleton-fibre definition and invertible-`K` / `q_x`-determines-`D_L(x)` import; no hidden assumption | **PASS** |
| 2 | Corollary 2: FO-R/Span-R blindness mechanism does not extend to width-`L`/full-profile checks because the relevant equality would be `D_L(S)=D_L(g)` impossible on `C_506`; correctly stated as refutation of obstruction mechanism, not proof of soundness | **PASS** |
| 3 | Corollary 3: order-growing `R(L) <= floor(L/8)` remains FO-R-blind for large `L` (necessary condition only); quantifiers/constants `L>=128`, `floor(L/8)` correct | **PASS** |
| 4 | Proposition 4 (S1-S3): remaining obligation is a `B`-scaled statistical separation lemma uniform in `B,L,delta` at budget `C N*` with wrong-candidate quantification; matches Definition P/V interface; not supplied; no overclaim | **PASS** |
| 5 | Decision/scope: option (c) boundary lemma delivered; (a) not achieved; (b) no for the same blindness mechanism; O7 remains OPEN; no lower bound/milestone/Lean claim; exactly `epsilon=1/20` | **PASS** |
| 6 | Evidence hygiene: verifier claims (8367 checks) reproducible; count/what-it-checks matches note | **PASS** |
| 7 | Verifier: packet verifier rerun OK and non-vacuous/pinned; independent audit verifier provided and passes | **PASS** |

**No repairs (R-O7WL-none).** No wrong statement requiring narrowing was found in the note.

AUDIT-STATUS (o7widthl, independent): <<Independent audit `o7widthlaudit-20261223` (2026-12-23), [x10-o7-widthl-506-review.md](x10-o7-widthl-506-review.md) §0. Verdicts (packet verifier [verify_506_x10_o7_widthl.py](verify_506_x10_o7_widthl.py) rerun `OK x10-o7-widthl: 8367 checks`; independent verifier [verify_506_x10_o7_widthl_audit.py](verify_506_x10_o7_widthl_audit.py), `OK x10-o7-widthl-audit: 8366 checks`, stdlib only, no shared code): overall **PASS** (no repairs; O7 remains **OPEN**, E27 keeps its label): item 1 **PASS** (Lemma 1: singleton-fibre definition gives `D_L(S)=D_L(g)` => rotation for same-length `S,g in C_506(L)`, contradiction for distinct rotations; invertible `K`/`q_x`-determines-`D_L(x)` gives `D_L` difference => `q_S!=q_g`; no hidden assumption); item 2 **PASS** (Corollary 2 correctly refutes the FO-R/Span-R profile-collision blindness mechanism for width-`L`/full-profile checks and explicitly does NOT claim soundness); item 3 **PASS** (Corollary 3: `R(L)<=floor(L/8)`, `L>=128` implies FO-L/8/FO-R applies because identical order-`<=floor(L/8)` profiles imply identical order-`<=R(L)` profiles; necessary condition only); item 4 **PASS** (Proposition 4 S1-S3 matches the Definition P/V `(P-sound)` obligation: `O(nL)` computable test, `B`-scaled uniformity over `B>=L, 0<delta<=1/8` at `C N*`, wrong-candidate quantification; stated as not supplied); item 5 **PASS** (option (c) boundary lemma only; O7 OPEN; no lower bound/milestone/Lean claim; exactly `epsilon=1/20`); item 6 **PASS** (8367 checks reproduced; check bodies match the six concrete claims); item 7 **PASS** (independent verifier reproduces the concrete finite claims).>>

## 1. What was audited, and how

Target: [x10-o7-widthl-506.md](x10-o7-widthl-506.md) (session 50, 2026-12-23) at
`05981b1c` on `origin/research/506-s50-o7widthl-20261223` (note +
`verify_506_x10_o7_widthl.py` + gap-map E27 delimitation). The audit branch
merged `origin/optimal-noisy` first.

Read first on `origin/optimal-noisy` (merged tip `d4c19a87` context): the scope
lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O7/E27
gap-map entry in [m2-gap-map-506.md](m2-gap-map-506.md); the target note and
verifier; [x10-o7-foblind-506.md](x10-o7-foblind-506.md) and its review
[x10-o7-foblind-506-review.md](x10-o7-foblind-506-review.md) (PASS R-O7FOB-1);
[x10-o7-blind-506.md](x10-o7-blind-506.md) and its review
[x10-o7-blind-506-review.md](x10-o7-blind-506-review.md) (PASS R-O7BL-1--R-O7BL-3);
[b-gt-l-lemmaw2-reaudit-506.md](b-gt-l-lemmaw2-reaudit-506.md) §5 (item 4,
`K` invertible / `q` determines `D_L` in the read-law context); and
`x10-o7-fo-r-506.md` was not present (the foblind review
records that absence; the relevant FO-R source is x10-o7-blind).

Packet verifier rerun: `python3 docs/research/verify_506_x10_o7_widthl.py` ->
`OK x10-o7-widthl: 8367 checks`, `peak_rss_kb=11908` (under 1 s).

Independent audit verifier (new, no shared code):
`python3 docs/research/verify_506_x10_o7_widthl_audit.py` ->
`OK x10-o7-widthl-audit: 8366 checks`, `peak_rss_kb=12320`.

## 2. Item-by-item audit

### 1. Lemma 1 (same-length distinct-rotation C_506 pair has different D_L and q) - PASS

The lemma states: for `L>=2`, same-length `h>=L`, `S,g in C_506(L)` in distinct
rotation classes, `D_L(S) != D_L(g)` and therefore `q_S != q_g`.

- **Singleton-fibre use:** Fact 3 is the `C_506(L)` definition
  (`D_L`-fibre is the rotation class for `S in C_506(L)`). The proof uses the
  contrapositive on the same-length candidate `g in C_506(L)`: `D_L(S)=D_L(g)`
  would place `g` in `S`'s own-length fibre, hence `g` would be a rotation of
  `S`. This is exactly the definition; no hidden extension to different lengths
  or different `L`.
- **`K` invertible / `q_x` determines `D_L(x)`:** Fact 2 cites
  b-gt-l-lemmaw2-reaudit §5 / audit item 4 and x10-o7-blind §1.2. The read law
  is `q_x(y) = (1/h) sum_{r in Z_h} prod_{i=0}^{L-1} K(x_{r+i}, y_i)`, i.e. the
  `K^{⊗L}` image of the normalized window profile `D_L(x)/h`. Since `K` is
  invertible over the 4-letter symmetric channel (`M K = I`,
  `M(a,a)=59/56`, `M(a,b)=-1/56`, verified exactly by both verifiers), so is
  `K^{⊗L}` and the inverse recovers `D_L(x)/h` from `q_x`. The note's
  implication `D_L(S)!=D_L(g) => q_S!=q_g` is the contrapositive of this
  recovery (equality of `q` would force equality of recovered `D_L/h`, hence of
  `D_L`).
- **No hidden assumption:** same length `h` is explicit; both in `C_506(L)`;
  read length is the scope-lock `L`; alphabet/channel are the scope-lock
  `A={A,C,G,T}`, `epsilon=1/20`.

No repair.

### 2. Corollary 2 (obstruction mechanism does not extend) - PASS

The corollary correctly identifies the FO-R/Span-R mechanism as requiring an
in-class pair with identical order-`<=R` profiles and therefore identical
transcript/output law for union-`<=R` checks (Span-R / Lemma Joint, imported
audited R-O7BL-1--R-O7BL-3, R-O7FOB-1). It then observes that a width-`L` /
full-profile check would need the corresponding full-profile/read-law equality
`D_L(S)=D_L(g)` (equivalently `q_S=q_g` on same-length in-class words), which
Lemma 1 rules out.

The conclusion is explicitly limited: "refutation of the *obstruction
mechanism*, not a proof of soundness". The note also states "No claim that
width-`L` checks are sound; only that they are not blind by the FO-R collision
mechanism" (§5). This is the right boundary.

No repair.

### 3. Corollary 3 (order-growing necessary condition) - PASS

For `R(L) <= floor(L/8)` and `L >= 128`, Corollary FO-L/8 (fact 1, imported
audited) gives an in-class same-length pair with identical order-`<=floor(L/8)`
profiles. Since `R(L) <= floor(L/8)`, every order-`<=R(L)` profile is among
those equal profiles, so the pair has identical order-`<=R(L)` profiles; Span-R
then gives blindness for every union-`<=R(L)` check. The quantifiers and
constants match FO-L/8 (`L>=128`, `floor(L/8)`). The note correctly labels this
necessary only (`R(L)>L/8` does not imply `(P-sound)`).

No repair.

### 4. Proposition 4 (remaining obligation S1-S3) - PASS

S1-S3 are stated as the missing obligation, not as a proof. They match the
Definition P/V shared-self-check interface as used by composition3 /
shared-verify-composition and the #506 scope lock:

- S1 gives the soundness/completeness test shape with an `O(nL)` computable
  statistic and explicit wrong-candidate acceptance bound while preserving true
  acceptance.
- S2 gives the required `B`-scaled uniformity (`B >= L`, `0 < delta <= 1/8`,
  budget `n >= C N*(B,L,delta)`, unknown `h,B`) - the key scope-lock constraint.
- S3 requires wrong-candidate quantification (not only a fixed pair), or
  reduction to a certificate check with controlled false acceptance.

The proposition does not claim S1-S3 are sufficient by themselves outside the
Definition P/V interface, and does not claim they are met.

No repair.

### 5. Decision/scope - PASS

Section 4 gives (a) not found/proved, (b) no for the same blindness mechanism,
(c) yes as a sharp boundary lemma. Section 5 and the ledger keep O7/E27 OPEN,
make no lower-bound/milestone/Lean claim, and preserve exactly
`epsilon=1/20`.

No repair.

### 6. Evidence hygiene - PASS

Packet verifier rerun reproduced exactly `8367 checks` (peak RSS ~11.6 MB, <1 s),
matching the note's count. The note's "what it checks" list matches the verifier
blocks: [A] `M K = I`; [B] inverse recovery on small cases; [C] exhaustive
small `C_506` same-length `D_L` equality iff rotation; [D] AACACC/AACCAC
order-`<=2` equality but different `D_L` and different `q`, plus inverse
recovery; [E] FO-L/8 counting condition / failure at `R=L` for moderate `L`;
[F] full-order-union width-`L` sanity. The verifier is non-vacuous (concrete
equalities/disequalities and the small exhaustive `C_506` pair check).

No repair.

### 7. Independent audit verifier - PASS

[verify_506_x10_o7_widthl_audit.py](verify_506_x10_o7_widthl_audit.py) is new,
stdlib-only, no shared code, no randomness/floats in decisions. It independently
checks the concrete finite claims: `M K = I`; inverse-channel recovery
`q_x -> D_L(x)` on the same small cases; exhaustive small `C_506` same-length
`D_L` equality iff rotation; the audited AACACC/AACCAC order-2 pair
(order-`<=2` equal, `D_L` different, `q` different, recovery distinguishes);
FO-L/8 counting condition and `R=L` failure; full-union width-`L` sanity; and an
additional small exhaustive distinct-rotation `C_506` pair check that `D_L` and
recovered read laws differ. It passes with `8366 checks`, peak RSS ~12.0 MB.

## 3. Repairs made

None (R-O7WL-none). The gap-map E27/O7 label remains OPEN.

## 4. Required checks

- `python3 docs/research/verify_506_x10_o7_widthl.py` -> `OK x10-o7-widthl: 8367 checks`, `peak_rss_kb=11908`.
- `python3 docs/research/verify_506_x10_o7_widthl_audit.py` -> `OK x10-o7-widthl-audit: 8366 checks`, `peak_rss_kb=12320`.
- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK: 1634 gap-map checks passed`.
- `python3 scripts/check-research-docs.py` -> `OK (research docs check passed)`.

## 5. Scope / non-claims

This audit does not close O7/E27, does not construct or prove a shared
`(P-sound)` self-check, does not prove a `B`-scaled separation lemma, does not
prove any width-`L` lower bound or general lower bound, and does not claim
milestone 2 completion. It only audits the boundary/clarification note
`x10-o7-widthl-506.md`.

Overall for merge into `optimal-noisy`: **PASS (no repairs). O7 remains OPEN; E27 keeps its label; no milestone completion.**
