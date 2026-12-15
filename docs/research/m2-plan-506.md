# Milestone-2 plan and consistency pass at exactly `epsilon = 1/20` (#506)

Status: **planning and reconciliation note, no new mathematics.** Session 50,
2026-12-15, branch `research/506-s50-m2plan-20261215`, based on
`origin/optimal-noisy` at `941791e4` (the packet names `fea3fd86` or later;
`941791e4` is later). This note does not prove an estimator, a lower bound or
milestone completion, and it is not Lean. It reads the gap map
[m2-gap-map-506.md](m2-gap-map-506.md), the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), and the
notes cited by the open leaves `O1`-`O5`, `O7`, `O8` at their status and
verdict sections. Exactly `epsilon = 1/20` symmetric substitution; no other
noise rate is considered.

**How to read the labels.** I use the gap map's six labels unchanged:
**PROVED-AUDITED** (a complete argument at the stated scope plus an
independent audit PASS, repairs applied), **PROVED-UNAUDITED**, **CONDITIONAL**
(a named unsupplied hypothesis), **OPEN**, **REFUTED**. A sentence
"proved here" inside a cited note is that note's claim, not my verification;
the label records the audit state of the cited proof. Finite computations are
evidence only. Source facts, conjectures, finite computations and proofs are
kept distinct throughout.

## 0. Conventions

`C_506 = C_506(L)` is the scope-lock truth class: primitive circular DNA words
`S` of length `h = |S| >= L` whose own-length `L`-spectrum fibre is a
singleton. `N*(B,L,delta)` is the `B`-knowing minimax requirement
(comparator knows `B` but not `h`). `K`, `K4`, `U`, `G`, `ti`, `u` are as in
[composition3-promise-506.md](composition3-promise-506.md) §2.2; `t =
log_2(1/delta)` and `u >= 3` is an integer with `delta <= 2^-u` unless
stated. `R0-R4` are the regime partition `{h=L}`, `{L<h<6L/5}`,
`{6L/5<=h<K}`, `{K<=h<K4}`, `{h>=K4}` of `X4`.

The leaves below are quoted verbatim from the gap map, then annotated. The
annotations add no claim to the quoted statement.

## 1. Open leaves

### O1. `X7'` on the general dense-intermediate regime `R3` (E10)

**Statement (gap map, verbatim).**

> For every `L >= 2` and `S in H_7 = {S in C_506 : K <= |S| < K4}`
> (with `B >= |S|`), an `O(nL)` length-blind branch `out_7` with a certificate
> accepted by a fixed `VERIFY_u`, `(P-complete)` at `N_7(B,L,u) <= c_7 N*(B,L,2^-u)`
> and `(P-sound)` at `C_{0,7} N*(B,L,2^-u)` for every truth `|S| <= B`.

**Slice.** `R3 = {K <= h < K4}`, all `B >= h`; the source proofs are for
`L >= 400`. At `L < 400` the `SHORT` tag 10 is promise-certified on
`R0 u R1 u R2 u R3` ([short-read-shared-verify-506.md](short-read-shared-verify-506.md)
§2, Theorems 2.2/2.4/2.5), so the open content of O1 is `L >= 400`.

**Proved and audited toward it.**

- `X7'` on the `(D)+(A)-(E)` subclass: **PROVED-AUDITED** (E11),
  monotone-lap certificate [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md);
  [coverage-selector-audit-506.md](coverage-selector-audit-506.md) §2:
  `PASS (evidence label repaired, §2.1)`.
- `X7'` at `Q = 2`: `(P-sound)` **PROVED-AUDITED** (E12),
  [long-read-soundness-506.md](long-read-soundness-506.md) §0; audit
  [long-read-soundness-audit-506.md](long-read-soundness-audit-506.md) §0:
  `**PASS**: every numeral recomputes exactly`. `(P-complete)` and promise
  certification on `H7^2` (E28) in [x9-word-soundness-506.md](x9-word-soundness-506.md);
  audit `with the audited (P-sound) the branch is promise-certified on H7^2`.
- `X7'` at every fixed `Q >= 1`: `(P-sound)` **PROVED-AUDITED** (E31),
  [x7-q3-506.md](x7-q3-506.md) §3.2 Theorem 3.1; audit
  [x7-q3-audit-506.md](x7-q3-audit-506.md) §0: `**PASS with repairs**`.
  `(P-complete)` and promise certification on `H7^Q` (E32), Theorem 4.1;
  audit: `is correct modulo the audited imports at their stated scopes`.
  Constants `C_{0,7}(Q) = 52500 C_Q(Q)` and `c_7(Q) = 105000 C_Q(Q)`;
  `C_Q(2) = 626502316`, `C_Q(3) = 22548731222` exactly. Scheduling is by the
  `c_q` route: `Q <= 1021` fits `C = 2^4149` unchanged.
- Extended span-`p` arm: `(P-sound)` (E33) and `(P-complete)` on `H7''^Q`
  (E34), [x7-residual-506.md](x7-residual-506.md) §2.3 Theorems 2.3/2.4;
  audit [x7-residual-audit-506.md](x7-residual-audit-506.md) §0:
  `**PASS with repairs**` and `correct modulo the audited imports at their
  stated scopes`. `C' = 1252698796`, `C_eff = max(C_Q(Q),C')`.
- Strip arm (E35) and general single-cycle pair arm (E36),
  [x7-tail-506.md](x7-tail-506.md); audit
  [x7-tail-audit-506.md](x7-tail-audit-506.md) §0: `**PASS** (Sec. 2)` for
  the strip arm and `**PASS** (Sec. 3)` for the pair arm (PASS with repairs
  RA1-RA6 applied in the note).
- Multi-cycle separation arm: `(P-sound)` (E37) and `(P-complete)` on
  `H7M^Q` (E38), [x7-multi-506.md](x7-multi-506.md); audit
  [x7-multi-audit-506.md](x7-multi-audit-506.md) §0: `**PASS** (Sec. 2)` and
  `**PASS with repairs XA1-XA4`.
- Pair balance `gcd(p,h-mp) > 1` (E39), [x7-multi-506.md](x7-multi-506.md)
  §5.1 Theorem 5.1; audit `**PASS** (Sec. 6)`. [x7-balance-506.md](x7-balance-506.md)
  is independently audited in [x7-balance-audit-506.md](x7-balance-audit-506.md)
  §0 (PASS with repairs R1-R3): divisibility `p/gcd(p,w) | M_t(C)(a,b)` at every
  lag `t<L`, template-class exclusion of pair-balanced primitive singleton
  truths (Theorem 2.5), strengthened single-cycle arm (Theorems 4.2-4.3,
  Corollary 4.4 cutoffs `431969`/`8947844`), and the direct sparse-inversion
  cost bound (Proposition 5.1).
- [x7-sparse-506.md](x7-sparse-506.md) is independently audited in
  [x7-sparse-audit-506.md](x7-sparse-audit-506.md) §0: PASS with repairs
  R1-R3 and scope finding F1. It obstructs the class `S` of coarse stages
  that generate arbitrary candidates but evaluate each by an exact full-scan
  inversion: cost `>= s n1 L` with probability `>= 127/128`, on the explicit
  family `S_L = B B G^{L-1}` in `C_506 cap R3` with `not-(D)`.
- Current constants: `C_{0,7}^{eff} = 52500 C_eff`, `c_eff = 105000 C_eff`;
  tag 0; no new selector call; `Q <= 1021`; `C = 2^4149`.

**Impossible or refuted (method classes only).**

- The monotone-lap certificate is `h`-correct only on `(D)+(A)-(E)` (E11).
- At `Q >= 3` the old `G`-envelope sufficient condition fails (historical;
  superseded for fixed `Q` by E31/E32). Growing `Q` through `(C_Q)` admits no
  absolute constant because constants grow like `Q^2 16^Q`; this is a route
  obstruction, not a lower bound.
- Under the old Definition 3.1 interface the regime is refuted modulo the
  `R2` existence repair (composition3 §6.1).
- Named-method obstructions in [x7-residual-506.md](x7-residual-506.md):
  `(C_Q)` construction at `p > L/2`, the `(E)` large-gap argument at
  `p^2 < L V^L`, count-one pinning, the full-window pattern at `p >= L`, and
  the deterministic-`z` interface.
- Pair balance: the period-`p/q` descent from divisibility alone is
  obstructed by a length-14 word (Proposition 2.2); the template class has no
  pair-balanced primitive singleton-fibre truth with `h>p` (Theorem 2.5); an
  explicit pair-balanced `L = 400` word has a second fibre element
  `(A^400 T)^3`, so it is not in `C_506`; the extended census (697690 tuples,
  216 pair-balanced, all `L = 3`, 156 template, 0 singleton) is finite
  evidence only.
- Sparse stage: inside `S`, pruning to `O(1)` candidates before inversion is
  impossible; subset-truncation shared evaluators have error `> tol` at the
  constant input for `k <= L/16` (all-input evaluators only; no read-model
  obstruction).

**Smallest remaining statement.** One fixed tag-0 arm union (the audited
strip, degree-`<=2` and multi-cycle arms) that is `(P-complete)` at
`n <= c_eff N*` on the exact residual

```
Res* = {S in C_506 cap R3 : L >= 400, D <= n/4, and
        (J >= 2 with lcm(varying) >= L)
     or (J >= 2 with L0 <= L-1 and Delta <= 127L/128)
     or (J = 1 with p >= L and every degree-<=2 numerator sub-threshold)
     or (J = 1, p >= L, pair-balanced with gcd(p,h-mp) > 1)
     or (J = 1 sub-threshold at L > 87381)}
```

together with an `O(nL)` coarse stage on `not-(D)` with `D > n/4`. The
`(P-sound)` half on the whole home class is already proved at `52500 C_eff`
by the arm union; only `(P-complete)` on `Res*` and the part-(iv) stage are
missing. (The residual is the union of the lists in the x7-tail, x7-balance
and x7-sparse entries of the gap map.)

### O2. `X8'` on the residual middle band `R2_open` (E13)

**Statement (gap map, verbatim).**

> The same promise-certified-branch statement on
> `R2 = {6L/5 <= h < K}` outside the audited positives, i.e. on
> `R2_open = R2 \ (W_band u H_gamma3)`, with `(P-complete)`, `(P-sound)` and a
> certificate.

**Slice.** `R2`, `L >= 400` (`W_band` needs `L >= 400`).

**Proved and audited toward it.**

- `X8'` on `W_band`: **PROVED-AUDITED** (E14),
  [middle-band3-audit-506.md](middle-band3-audit-506.md) §Summary:
  `(O0) main theorem: two-pass clustering, m <= n/U, O(nL) work, error 2^-t
  on WinSep | PASS with stated repairs`.
- `X8'` on `H_gamma3`: **PROVED-AUDITED** (E15),
  [shared-verify-composition-506.md](shared-verify-composition-506.md) §0:
  `**PROVED with C = 2 x 10^15** (Theorem 4.4) on R4 u W_R1 u H_gamma3`;
  audit [shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)
  §0: `**PASS with minor caveats**: every constant recomputes`.
- `R2_open` is nonempty for every `h in R2` at every `L >= 400`: the family
  `A^{h-1}C` lies in `C_506 cap R2_open` ([r2-open-506.md](r2-open-506.md)
  Theorem 2.2). At `L = 400` it contains the explicit pair `S,T` of
  [r2-mass-506.md](r2-mass-506.md) Theorem 4.2 with `N_{L-1}(S) = N_{L-1}(T)`.

**Impossible or refuted (method classes only).**

- No branch whose producer and verifier are both sub-read (union of inspected
  positions has extent `<= L-1` on every read) is promise-certified on a home
  class containing `S` or `T` ([r2-open-506.md](r2-open-506.md) Theorem 3.2,
  audited PASS with repair R1 in [r2-open-audit-506.md](r2-open-audit-506.md)).
  Read-local content confined to one interval of length `L-1` per read cannot
  certify (Corollary 3.3). A certified `m`-full-read branch needs `m >= 345`
  at `u = 3` (Proposition 4.2; necessary, not tight).
- Every branch, full-read or not: if it is complete on `g` and sound against
  `S` at `n` reads, then `TV(q_S^n,q_g^n) >= 1 - 2^{1-u}`, hence
  `n D_B(q_S,q_g) >= Lambda_u` ([r2-full-506.md](r2-full-506.md) Theorem 3.1,
  corrected form). At the explicit pair this gives `190/333/485` reads at
  `u = 3/4/5` ([r2-full-audit-506.md](r2-full-audit-506.md) item 1 was
  `FAIL as written`: the originally claimed `(u-1) ln 2` frontier used a
  false `TV <= 1-A^n` step and is withdrawn).
- The exact-window multiplicity kind needs `>= 1.1 x 10^11` reads at `u = 3`
  at `L = 400` where `880000` suffice for the optimal test (audited KL
  brackets); at `L = 1000`, `max(c_q,C_0) >= 6.7 x 10^6` against `(Upoly)`.
  The `L`-growth is an estimate, not proved; the kind is not refuted at
  `L = 400`.
- The fixed-point contraction is refuted and its `N*` comparison FAILS
  (r2-mass-fp-audit §3.2); the mass interface fails for every constant cap
  ([r2-budget-506.md](r2-budget-506.md)); two non-search interfaces miss the
  target ([r2-route2-506.md](r2-route2-506.md)); the finite `Clust`
  obstruction is not an obstruction (r2-residual-band-audit-506.md). Under
  Definition 3.1 the regime is refuted at `L >= 400` (composition3 §6.1).

**Smallest remaining statement.** One fixed `O(nL)` full-read branch (its
interface inspects extent at least `L` on some read, so it is outside the
sub-read obstruction) whose home class is a nonempty subset of `R2_open` and
which has both `(P-complete)` and `(P-sound)` at `C_0,c_q` uniform in
`B >= L`, `0 < delta <= 1/8`, with a `VERIFY_u` certificate. No half of this
is proved on `R2_open` today.

### O3. `X9'` on the full near-full band `R1` (E16)

**Statement (gap map, verbatim).**

> The same promise-certified-branch statement on
> `R1 = {L < h < 6L/5}` for the full class; currently only `(P-complete)` on
> `W_R1` is proved (E17), with no `(P-sound)`.

**Slice.** `R1 = {L < h < 6L/5}`; the remaining hard range is `L >= 400`,
since at `L < 400` the `SHORT` tag 10 covers `R0-R3` under Definition P.
`R1reg` denotes this regime; it is disjoint from the word family `R1 (3C)`
(`h = L`, primitive `A`-else three-`C`) used by the bounded-class notes.

**Proved and audited toward it.**

- `(P-complete)` on `W_R1`: **PROVED-AUDITED** (E17),
  [regime-r1-cover-506.md](regime-r1-cover-506.md);
  [regime-r1-cover-audit-506.md](regime-r1-cover-audit-506.md) §0:
  `**PASS with stated repairs** (same amplification repair; state the
  VERIFY_u interface)`.
- On the disjoint `h = L` word family `R1 (3C)`: exact-argmax `GROW` is
  refuted at `b_max = Theta(log L)` with success `<= 5/16`
  ([x10-r1-argmax-506.md](x10-r1-argmax-506.md), audited in
  [x10-r1-argmax-audit-506.md](x10-r1-argmax-audit-506.md)), and with
  Theorem G of [x10-cand3-r1-growing-506.md](x10-cand3-r1-growing-506.md) it
  covers every `b_max -> infinity`. Bounded `GROW` succeeds statistically at
  `u = 3` (`>= 7/8`, `C_s = 10^7 b^2`, gate `2 x 10^15 b^2`) and the named
  kinds are obstructed ([x10-r1-bounded-506.md](x10-r1-bounded-506.md),
  audited in [x10-r1-bounded-audit-506.md](x10-r1-bounded-audit-506.md),
  PASS with repairs R-B1-R-B8). `ANCHOR-POS` is refuted (`95/144`, `19/32`
  at `K=1`). `A^{h-1}C` at `h = L+1` has BA6 ambiguity order `h`, is outside
  `W_R1`, and is covered by `MARK9` at the `h`-correct level (Theorem REG).
- [x10-r1-fast-506.md](x10-r1-fast-506.md) (audited PASS with R-F1-R-F5):
  Theorem LOC obstructs any `STAGE1-BLOCK(n1)` with `n1 <= 2^-27 L ln L`;
  `CHI_u` is `(P-sound)` at `2^203`/`2^206` for every truth `|S| <= B` and
  every read-dependent wrong candidate, and complete on every `R1 (3C)`
  truth at `h = L`; `ASM-COND` is conditional on `H_SUM`.
- [x10-r1-pass-506.md](x10-r1-pass-506.md) (audited mixed): `KLREF'` exact
  orthogonal variance, `LOC'` with `n1 <= 2^-20 L ln L`, Lemma THIN exact;
  Theorem PSK's Gaussian-tail proof was **withdrawn** after the audit's
  `Bin(1,1/100)` counterexample and restated as PSK* on an explicit
  sub-range.
- `H_SUM` and its refinements: [x10-r1-hsum-506.md](x10-r1-hsum-506.md)
  proves `H_SUM(b,B0)` is equivalent to worst-case linear-time binary
  cross-correlation for every fixed `b` (Theorem EQUIV); `H_SUM^eta` suffices
  for `BRANCH-CHI` (Theorem ETA-SUFF). [x10-r1-blocksum-506.md](x10-r1-blocksum-506.md)
  proves `BLOCK-SUM(b)` is EQUIV-strength to `BIN-CORR` for every fixed
  `b >= 1` (Theorem EQUIV-BLOCK), audited in
  [x10-r1-blocksum-audit-506.md](x10-r1-blocksum-audit-506.md) and
  [x10-r1-blocksum-reaudit-506.md](x10-r1-blocksum-reaudit-506.md).
  [x10-r1-hsum-branch-506.md](x10-r1-hsum-branch-506.md) reduces `H_SUM^eta`
  to per-read `BLOCK-SUM` up to the `n0` factor (audited PASS with
  R-B1-R-B4); the positive `M = O(1)` regime is proved.
  [x10-r1-hsum-n0-506.md](x10-r1-hsum-n0-506.md) (audited) refutes
  aggregate-then-correlate and read subsampling, and proves only a
  bounded-`L` FFT statement for `H_SUM^eta-avg`.
  [x10-r1-hsum-avg-506.md](x10-r1-hsum-avg-506.md) (audited) obstructs the
  local, Fourier, spectrum and residue screens over the read law.

**Impossible or refuted (method classes only).**

- No branch covers all of `R1`; only `(P-complete)` on `W_R1` is proved.
- The length stages are defeated by `S* = A^83 C` at `L = 71`; two abstaining
  long-read branches are refuted as defined
  ([x9-certified-length-frontier2-506.md](x9-certified-length-frontier2-506.md));
  the gap-marker route has an open survivor; partial rotation ambiguity gives
  only a candidate list; the filtered-spectrum `(C)` route has no independent
  audit ([filtered-spectrum-506.md](filtered-spectrum-506.md)).
- Under Definition 3.1 the regime is refuted modulo `R2` (composition3 §6.1).
- `H_SUM` is not proved in `O(nL)`, and no general word-RAM lower bound for
  convolution is known; EQUIV-BLOCK is an equivalence, not an obstruction.
- Aggregate-then-correlate is refuted exactly; read subsampling for the
  empirical `X_J` needs `s >= m(1 - O((u+ln L)/L))`; the sign-per-read sketch
  fails with probability `>= 1/544`; replication needs `> 3m/10` copies.

**Smallest remaining statement.** For `O3` proper (`R1reg`): a fixed `O(nL)`
branch with `(P-complete)` and `(P-sound)` on `R1reg \ W_R1`, extending the
audited `W_R1` cover. For the disjoint `h = L` word family: an `O(nL)`
algorithm for `BLOCK-SUM(b,B0)` at one fixed `b` (equivalently `BIN-CORR`, or
`H_SUM^eta` at the `n0` replication scale), or a `(P-complete)` certificate
for an `R1 (3C)` branch that avoids class sums. The two are independent: O3
proper does not need `H_SUM`.

### O4. `X10'` decoder remainder at `B = L` (E22)

**Statement (gap map, verbatim, display included).**

> An `O(nL)` slice decoder with a `VERIFY_u` certificate on the
> three pieces of x10-decoder §6.2, plus the full `(P-sound)` (`B > L`) for the
> new slice branches (the guard half is E20, the slice half is O5).
> Precisely, `H_10 \ VC` is the disjoint union
>
> ```
> (RES \ H_R1)
> u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1))
> u (NP1-home \ VC),
> ```
>
> and each piece needs `(P-complete)` plus a slice certificate; the guard half
> of `(P-sound)` for `|S| > L` is already supplied by `Psi_long` (E20).

**Slice.** `R0 = {h = L}`, `L >= 400`; `L < 400` is covered by the `SHORT`
tag 10.

**Proved and audited toward it.**

- `H_R1` slice branch: **PROVED-AUDITED** (E19),
  [x10-decoder-506.md](x10-decoder-506.md) §0 Theorem R12-C;
  [x10-decoder-audit-506.md](x10-decoder-audit-506.md) §0:
  `uniform in B >= L, delta | **PASS**`.
- `H_R1` slice `(P-sound)`: **PROVED-AUDITED** (E29), Theorem R12-S; audit:
  `including outside H_R1; exact search for a wrongly accepted certificate |
  **PASS**`.
- `{k* = 15}` closed by `out_inv16` (E30) is labelled **PROVED-UNAUDITED**
  although its audit-status field records
  `Theorem I16: order-16 channel inversion at exactly 1/20 | **PASS**`
  ([x10-decoder-half-audit-506.md](x10-decoder-half-audit-506.md) §0); the
  repaired note is not re-audited. I leave the label as a deliberate
  epistemic choice (see §3.2).
- Guard half `Psi_long` for `|S| > L`: **PROVED-AUDITED** (E20),
  [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md);
  audit [full-read-bl-guard-long-audit-506.md](full-read-bl-guard-long-audit-506.md)
  §Status: `Overall verdict: PASS with repairs (R-1, R-2, R-3 and the
  verifier items V-1, V-2); no FAIL`.
- `(H_conn)` (E24) and the `E_15` Euler branch (E25): **PROVED-AUDITED**,
  [x10-euler-conn2-506.md](x10-euler-conn2-506.md) Theorem C;
  [x10-euler-conn2-audit-506.md](x10-euler-conn2-audit-506.md) §0:
  `**PASS with minor textual repair.**`.
- Shared verifier `VERIFY_u` (E26): **PROVED-AUDITED**,
  [shared-verify-composition-506.md](shared-verify-composition-506.md) §0;
  audit [shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)
  §0: `**PASS**: the ten tag checks and the (g,c) core are each O(nL) under
  the shared envelope`.
- `Psi_U` accept-side `(Q)` chain (E40) and `h = L` exact `2^-u`
  completeness (E41): **PROVED-AUDITED** in
  [lean-506-guard-q5-506.md](lean-506-guard-q5-506.md) /
  [lean-506-guard-q6-506.md](lean-506-guard-q6-506.md), audits
  [lean-506-guard-q5-review-506.md](lean-506-guard-q5-review-506.md) and
  [lean-506-guard-q6-review-506.md](lean-506-guard-q6-review-506.md)
  (`PASS with repairs R1-R3`, `PASS with repairs R1-R2, documentation only`).
- `(S)` conjunct at `L <= 17` is **CONDITIONAL** (E42) on
  `hS : 1 - 2^-(u+34) <= Pr[Sconj]`, because the concrete small-`L` test is
  not formalized. `Psi_U` worst-case `O(nL)` runtime is **OPEN** (E43): no
  cost model in Lean.
- Progress on the remainder: `P \ E_16` gains both halves at `B = L` from
  [x10-pe16-506.md](x10-pe16-506.md) (audited [x10-pe16-audit-506.md](x10-pe16-audit-506.md)
  PASS with R-A1-R-A6; re-audited [x10-pe16-reaudit-506.md](x10-pe16-reaudit-506.md)
  PASS with R-B1-R-B2), but the branch is not composed into the selector.
  `ANCHOR` is `(P-complete)` on `SING cap H^(16)` for every `L >= 17` with
  `N_q = 4L(u+2) <= 6 x 10^8 N*`, `O(nL)` ([x10-anchor-506.md](x10-anchor-506.md),
  repaired; audit [x10-anchor-audit-506.md](x10-anchor-audit-506.md)).
  The orient verifier gives `(P-complete)` on `H_SING16` with `C = 2 x 10^10`
  ([x10-orient-506.md](x10-orient-506.md), audited PASS with R-O1-R-O9 in
  [x10-orient-audit-506.md](x10-orient-audit-506.md), repairs re-audited in
  [x10-orient-reaudit-506.md](x10-orient-reaudit-506.md)).
  `U cap H_SING16 cap E_16^c` is nonempty at `L = 435` and `441`
  ([x10-big-e16-506.md](x10-big-e16-506.md), audited PASS in
  [x10-big-e16-audit-506.md](x10-big-e16-audit-506.md)).

**Impossible or refuted (method classes only).**

- The fixed-width `k`-mer spectrum cannot determine every primitive truth
  ([linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
  Theorem B, audited). The joint 9-mer spectrum is obstructed on two pieces
  at once ([x10-np1-506.md](x10-np1-506.md), audited). Spectrum plus pair
  data is not complete (reflection mates at `L = 15`).
- The all-lag FFT front end is `O(nL log L)` under a labelled convolution
  conjecture (composition3 §7.3).
- The `Psi_U` guard route is **REFUTED** (E21,
  [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md) §0:
  `the note's C_506 version is refuted too`). The ungated Euler branch is
  refuted in full by `(I-REF)` (x10-decoder §1.3), and the dispatch ACAG
  branch is refuted in full (shared-verify-composition §5).
- `H_inv = H_10 cap {k* <= 15}` is refuted (kernel-checked counterexample
  `0^15 1` at `L = 16`); the exact order-16 spectrum family is blind on
  `P \ E_16` and `U \ E_16` ([x10-pu-remainder-506.md](x10-pu-remainder-506.md),
  audited R-A1-R-A7); the circuit-list likelihood family is obstructed
  ([x10-circuit-likelihood-506.md](x10-circuit-likelihood-506.md), audited
  R-1-R-7); the alignment statistic fails `(H)` on the four-marker family.
- `H_SING16 cap U subset E_16` and `subset E_16 u A_dag` are refuted by the
  explicit `L = 435` witness.
- Off-home `ANCHOR` cannot be `(P-complete)` on `SING \ H^(16)`
  ([x10-anchor-off-506.md](x10-anchor-off-506.md), audited PASS with
  R-AO1-R-AO5 in [x10-anchor-off-audit-506.md](x10-anchor-off-audit-506.md));
  the repaired Theorem A is not `(P-complete)` at `L = 16` (`A^15 C`
  located probability `0.442158... < 1/2`, so `ANCHOR` abstains).
- Bounded candidate-derived triple pattern rules cannot close the
  `SING \ H^(16)` `(P-sound)` residual ([x10-triple-506.md](x10-triple-506.md),
  audited PASS with R-T1-R-T2).

**Smallest remaining statement.** A slice decoder with certificate for one
of the two still-open pieces `T_16 \ E_16` or `U \ E_16` at `B = L`,
`L >= 400`, with `(P-complete)` and slice `(P-sound)` at `C N*`, plus the
composition of the audited `P \ E_16` branch into the selector; and the full
`(P-sound)` for `B > L` (the guard half is E20; the slice half is O5). The
most concrete currently nonempty target is `U cap H_SING16 cap E_16^c`, where
the wrapped `ANCHOR` is `(P-complete)` and only the universal `(P-sound)`
residual remains.

### O5. `X10'` slice `(P-sound)` at `B = L` (E23)

**Statement (gap map, verbatim).**

> `(P-sound)` at `B = L` for `X10'`: for every `S in C_506` with
> `|S| <= L` (hence `h = L`) and `n >= C_0 N*(L,L,2^-u)`, a verified output is a
> rotation of `S` with probability `>= 1 - 2^-u`.

**Slice.** `B = L`, i.e. `h = L`; open range `L >= 400` (below, the `SHORT`
tag 10 supplies both halves).

**Proved and audited toward it.**

- The five-branch selector `{V, ACAG, ANCHOR, out12, out_inv16}` has slice
  `(P-sound)` at `B = L` with `C_slice = 2.5 x 10^19` on `H^(15) = {k* <= 15}`
  ([x10-decoder-half-506.md](x10-decoder-half-506.md) §5.2;
  [x10-decoder-half-audit-506.md](x10-decoder-half-audit-506.md) §5 passes
  the selector value with a displayed-formula repair).
- `ANCHOR` Theorem A' gives slice `(P-sound)` on `H^(16) = {k* <= 16}`
  ([x10-anchor-506.md](x10-anchor-506.md); audit
  [x10-anchor-audit-506.md](x10-anchor-audit-506.md) PASS with R-A5).
- `P \ E_16`: slice `(P-sound)` by the break-rate branch
  [x10-pe16-506.md](x10-pe16-506.md), `C_0 = 1.575 x 10^12`, `L >= 2000`,
  `O(nL)`; audited ([x10-pe16-audit-506.md](x10-pe16-audit-506.md) PASS with
  R-A1-R-A6) and re-audited
  ([x10-pe16-reaudit-506.md](x10-pe16-reaudit-506.md) PASS with R-B1-R-B2).
- Orient packet: non-`SING` force rejection and reversal rejection under the
  explicit gap `Gamma(S) >= 1`; `(P-complete)` on `H_SING16` at
  `C = 2 x 10^10`; audited with R-O1-R-O9 and re-audited
  ([x10-orient-506.md](x10-orient-506.md),
  [x10-orient-audit-506.md](x10-orient-audit-506.md),
  [x10-orient-reaudit-506.md](x10-orient-reaudit-506.md)).
- Anchor-off packet: chain rigidity, hit spans, and `(P-sound)` at the
  displayed `C_0 <= 6 x 10^8` for every truth with spurious-hit mass
  `R(S) <= 1/4` (the audit rejects the composition `N_A <= 6 x 10^8 N*`);
  audited ([x10-anchor-off-506.md](x10-anchor-off-506.md),
  [x10-anchor-off-audit-506.md](x10-anchor-off-audit-506.md) PASS with
  R-AO1-R-AO5).
- Anchor-su packet: closes the `S_U` second-word threshold step and the
  exact shift-mass reduction `R = sum_{d != 0} r_d`, `P[located at d] <=
  r_d`; audited PASS with R-1-R-4
  ([x10-anchor-su-506.md](x10-anchor-su-506.md),
  [x10-anchor-su-audit-506.md](x10-anchor-su-audit-506.md)). Item (a)
  (`{S in SING \ H^(16) : R(S) > 1/4}`) is not closed; item (c) (the
  conditional `19/20` inequality) is open with exact values at `L = 17..20`
  and no counterexample.

**Impossible or refuted (method classes only).**

- The score self-check of Proposition 5.4 fails on four independent counts
  (composition3 §6.3 `(F4)`); the shared `STRUCT` tag alone accepts every
  spectrum-consistent word ([shared-verify-composition-506.md](shared-verify-composition-506.md)
  §5); ungated spectrum branches are refuted in full by `(I-REF)`.
- `Psi_Z` noncentrality is refuted by the `L = 10` both-in-class pair
  ([psound-noncentral-506.md](psound-noncentral-506.md), audited
  [psound-noncentral-audit-506.md](psound-noncentral-audit-506.md) PASS with
  R-1-R-4); width-`L` studentised checks are obstructed at `C N*`
  ([psound-wide-506.md](psound-wide-506.md), audited
  [psound-wide-audit-506.md](psound-wide-audit-506.md) PASS with R-W1-R-W8);
  lag-pair uniform soundness is obstructed at order 3
  ([psound-lag-506.md](psound-lag-506.md), audited
  [psound-lag-audit-506.md](psound-lag-audit-506.md) PASS with R-L1-R-L4);
  triple marginals are obstructed at order 4
  ([psound-triple-506.md](psound-triple-506.md), audited
  [psound-triple-audit-506.md](psound-triple-audit-506.md) PASS with R1-R7).
- Bounded candidate-derived pattern rules cannot close the `SING \ H^(16)`
  residual (`L >= 400`; [x10-triple-506.md](x10-triple-506.md), audited
  R-T1-R-T2).
- `ANCHOR` off-home cannot be `(P-complete)` on `SING \ H^(16)`; the `R`
  budget is unbounded (`S_U` 241.5, `L = 600` witness 5.69, `A^{L-1}C`
  linear). No wrong accepted output is known.

**Smallest remaining statement.** For the wrapped `ANCHOR`/orient branch, the
universal `(P-sound)` bound on the uncovered class
`{S in SING \ H^(16) : R(S) > 1/4}` (equivalently a bound on the bad-vote
shift mass `sum_{d in bad(r)} r_d` beyond the crude `R < 0.440443...`
threshold), together with the corresponding clauses on `U \ E_16` and
`T_16 \ E_16` and the `B > L` clause of O4. The exact remaining `S_U` items
are (a) and (c) above.

### O7. Shared `(P-sound)` certificate self-check (E27)

**Statement (gap map, verbatim).**

> One fixed `O(nL)` certificate self-check with a proved
> `B`-scaled separation lemma (for example spectrum-count goodness-of-fit at the
> candidate length, or a two-sided comparison against a computable reference
> law), which would make the `(P-sound)` half of every scheduled branch true at
> once, and would dispose of `(O3)` and `|g| <= B`.

**Slice.** All regimes, all `B >= L`.

**Proved and audited toward it.**

- [psound-selfcheck-506.md](psound-selfcheck-506.md) (audited
  [psound-selfcheck-audit-506.md](psound-selfcheck-audit-506.md), no FAIL;
  repairs R-1-R-4 applied): `Psi^sharp_u` (header `|g| = L` plus `V_{u+2}`
  plus `Psi_long_{u+2}`) is deterministic, length-blind, `O(nL)` worst case
  and `(O3)`-free; for every truth `|S| <= B`, every wrong candidate `g`
  (read-dependent included) is accepted with probability `<= 2^-u` at
  `n >= 2^203 N*(B,L,2^-u)` (`2^206` for general `delta`). It is complete only
  on the rigid `B = L` `R1` slice.
- Cross-length: the exact gap lemma `|D_w(S)/h - D_w(g)/m| in {0} u
  [1/lcm(h,m),1]`, the refutations of gap-only separation and read-only
  recovery of `h`, and Theorem D repaired with spread restored after
  re-audit R-8 (`G' = 2^23`, `C_0 = 2^60`, `U >= L`,
  [psound-crosslength-506.md](psound-crosslength-506.md),
  [psound-crosslength-audit-506.md](psound-crosslength-audit-506.md),
  [psound-crosslength-reaudit-506.md](psound-crosslength-reaudit-506.md)).
- [psound-nonspread-506.md](psound-nonspread-506.md) (audited
  [psound-nonspread-audit-506.md](psound-nonspread-audit-506.md) PASS with
  R-Z1-R-Z3, R-N1-R-N2, R-S1-R-S2): `Psi_Z` is complete for every truth with
  `h <= U`, sound under an explicit noncentrality condition, and the spread
  hypothesis implies that condition at `C N*`; an exact `L = 9` pair with
  identical read laws.
- [psound-noncentral-506.md](psound-noncentral-506.md) (audited PASS with
  R-1-R-4): characterizes identical-read-law pairs and proves the fibre-gate
  obstruction.
- [psound-wide-506.md](psound-wide-506.md) (audited PASS with R-W1-R-W8):
  `N*(B,L,2^-u) <= 4 B^4 (B+u)` (Lemma Upoly), `Psi_W`/`Psi_N` complete for
  `h <= U`, and their uniform `C N*` noncentrality is refuted.
- [psound-lag-506.md](psound-lag-506.md) (audited PASS with R-L1-R-L4):
  `Psi_lag` complete for `h <= U` and sound under noncentrality; exact
  blindness below span `L`; top-lag separation; order-3 obstruction.
- [psound-triple-506.md](psound-triple-506.md) (audited PASS with R1-R7):
  `Psi_tri` complete for `h <= U` and sound under noncentrality; top-triple
  separation; an explicit sound class; order-4 obstruction.
- [b-gt-l-width9-506.md](b-gt-l-width9-506.md) (audited
  [b-gt-l-audit-506.md](b-gt-l-audit-506.md) PASS with repairs): a length-`h`
  accepting certificate, exact normalized order-`k` spectrum recovery
  uniform in `h`, and reduction of the remaining span-`L` decision to
  Lemma W.
- Lemma W packets [b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) (audited
  [b-gt-l-lemmaw-audit-506.md](b-gt-l-lemmaw-audit-506.md) PASS with R1-R4),
  [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) (audited
  [b-gt-l-lemmaw2-audit-506.md](b-gt-l-lemmaw2-audit-506.md) PASS with R1-R3),
  and [lemmaw4-506.md](lemmaw4-506.md) (audited
  [lemmaw4-audit-506.md](lemmaw4-audit-506.md) PASS with R1-R6): exact
  second moment, the pair separated by order-2/order-3 span-`L` marginals,
  reflection identity, order-4 census injective at `L <= 4` in general and on
  the exhausted binary range for `L >= 5`, conditional same-length separation
  at `C = 3 x 10^6`, and runtime/cross-length obstructions.

**Impossible or refuted (method classes only).**

- Fixed order `<= 3` marginals are blind on explicit both-in-class pairs;
  no order-4-blind pair was found, but a fixed-order-`r` conjecture for all
  `r` is unproved.
- Width-9 and width-`L` studentised checks are obstructed at `C N*`;
  `Psi_Z` noncentrality is refuted; lag-pair uniform soundness is obstructed;
  triple marginals are obstructed at order 4.
- Cross-length candidates with identical `k`-spectra are not separated by
  these statistics (existence of primitive cross-length pairs at `L >= 9`
  for all `k <= 9` is open); `KEY-L` positivity at `|g| > L` is open; `U < L`
  completeness is open; the general Chernoff conversion is open.
- The full-family order-4 check is not `O(nL)` (`Theta(L^3)` shapes).

**Smallest remaining statement.** Lemma W in general: a length-blind
`O(nL)` span-`L` statistic (or an adaptive-order `>= 4` / global LLR
algorithm) with `(P-sound)` at `C N*` uniformly over truths `|S| <= B` and
wrong candidates `g` with `L <= |g| <= U`, and `(P-complete)` on the truth.
The named residuals after the audited parts are exactly: `U < L`
completeness beyond the rigid slice, `KEY-L` positivity at `|g| > L`, and
the general `delta` Chernoff conversion.

### O8. `X5(5)` uniform `B > L` upper bound (E08)

**Statement (gap map, verbatim).**

> `N*(B,L,delta) <= C B^4 t/L` uniformly in `B > L`.

**Slice.** The yardstick, `B > L`.

**Proved and audited toward it.** Nothing proves this inequality. One
audited unconditional upper bound is
`N*(B,L,2^-u) <= 4 B^4 (B+u)` for all `B >= L >= 2`, `u >= 3` (Lemma Upoly,
[psound-wide-506.md](psound-wide-506.md) §4.1, audited PASS with repair R-W4
in [psound-wide-audit-506.md](psound-wide-audit-506.md)); it is strictly
weaker than `X5(5)`. The lower bounds `N* >= c_B B^4 t/L` for `B > L`
(`X5(2)`) and the sharp `B = L` two-sided bounds
`10^-8 L(t+ln L) <= N* <= 15000 L(t+ln L)` (`X5(3)`) are audited.

**Impossible or refuted (method classes only).** Cross-length `(US)` alone
does not give it: a union bound over the `4^B` truths costs `2B` in the
exponent, giving `(t+2B) B^4/L` (composition3 §5.3,
[composition3-audit-506.md](composition3-audit-506.md) §4.2).

**Smallest remaining statement.** The displayed inequality itself; a
sufficient route would be a cross-length separation together with a union
bound over truth classes whose cost is `t`, not `t + 2B`. `X5(5)` is not on
the critical path: Theorem 3.1'' does not use it (composition3 §5.3).

## 2. Ranking by distance to closure

The ranking is a planning judgement, not a mathematical claim. Criteria:
how much of the leaf is already proved and audited, how explicitly the
residual is characterized, and whether the remaining step is a named lemma
rather than an entire missing interface.

| Rank | Leaf | Why |
|---|---|---|
| 1 | O5 | Many pieces already have slice `(P-sound)` (`H^(15)`, `H^(16)`, `P \ E_16`); the residual is an explicit class and two named inequalities. |
| 2 | O4 | `H_R1`, the guard half and `P \ E_16` have audited branches; the remainder is two named pieces plus `B > L` soundness. |
| 3 | O1 | The residual is exactly characterized and most arms have `(P-sound)` for every truth; what is missing is `(P-complete)` on `Res*` and the part-(iv) stage. |
| 4 | O3 | One audited half on `W_R1`; the rest of `R1reg` is untouched. The disjoint `h = L` work is extensive but its class-sum route is equivalent to a major open convolution problem. |
| 5 | O7 | Huge partial infrastructure, but every fixed-order candidate so far is obstructed and Lemma W remains open. Highest leverage if it closes. |
| 6 | O8 | A single yardstick inequality with only a weaker audited bound and no route; not on the critical path. |
| 7 | O2 | Strongest negative interface results and no positive branch on `R2_open`. |

**O2 looks least reachable within the current scope lock.** The audited
sub-read obstruction rules out the natural `O(nL)` interface, the full-read
frontier is necessary, `R2_open` contains an adversarial pair, and no
positive branch exists on it. It is not proved impossible: a genuinely
full-read certificate at `>= 345` reads at `u = 3` would be outside the
obstruction. But if such a certificate needs superlinear time, the owner's
fallback (fastest achievable superlinear algorithm with the precise
obstruction) is the only route; no lower bound proving that is known.
**O3** similarly needs either a convolution breakthrough or a non-class-sum
certificate; the plan can change route to the latter. **O8** is not needed
for milestone 2 and can be deferred.

## 3. Next packets for the top five

### 3.1 O5: universal anchor-off vote bound

**Statement to prove.** For every `L >= 400`, `u >= 3`, `S in SING \ H^(16)`
with `R(S) > 1/4`, and every read-dependent wrong candidate `g`, the wrapped
`ANCHOR`/orient branch rejects `g` with probability at least `1 - 2^-u` at
`n = O(L(u+2))`; equivalently `sum_{d in bad(r)} r_d <= 1/20` on the located
event, with `R = sum_{d != 0} r_d` and `P[located at d] <= r_d`.

**Route.** Combine chain rigidity and hit spans
([x10-anchor-off-506.md](x10-anchor-off-506.md)) with the audited
position-count Bernstein bound ([x10-anchor-su-506.md](x10-anchor-su-506.md)):
bound the located shift mass by the per-shift profile `r_d`, then bound the
bad-vote part by a second-moment or Paley-Zygmund argument on the vote
identity. The small-`L` conditional `19/20` inequality is the finite check to
guide the constant.

**Main risk.** The `R > 1/4` class may contain truths where the located mass
is genuinely above `1/20`; the exact values at `L = 17..20` show no
counterexample but do not prove the bound. If it is false, O5 needs a
different verifier for that class.

**Builds on.** [x10-anchor-off-audit-506.md](x10-anchor-off-audit-506.md)
(PASS with R-AO1-R-AO5), [x10-anchor-su-audit-506.md](x10-anchor-su-audit-506.md)
(PASS with R-1-R-4), and the audited `H^(16)` slice certificate
([x10-anchor-audit-506.md](x10-anchor-audit-506.md)).

**Correction (2026-12-15, independent O5 vote audit).** The `equivalently`
above is not an equivalence, and the displayed `r_d` condition is false on the
whole target class: for every `S` with `R(S) > 1/4` the counter `r = 0` has
`bad(0) = {d != 0}`, so its sum is `R(S) > 1/20`; for `S = A^{399}C` at
`r = 16` it is `15181127029874798299/122880000000000000000 > 1/20`, and the
min-corrected sums `min(r_d, 1/60)` are `6.636...` at `r = 0` and `3.736...`
for `A^{398}CG` at the `G` counter
([x10-o5-vote-review-506.md](x10-o5-vote-review-506.md) Section 1). The
condition is a sufficient route to the vote bound, not an equivalent form of
it, so this refutes the reduction and not the universal statement, which
stays **OPEN**; the displayed `R = sum_{d != 0} r_d` and
`P[located at d] <= r_d` remain correct.

### 3.2 O4: compose a decoder for `U \ E_16`

**Statement to prove.** A fixed `O(nL)` length-blind branch on
`U cap H_SING16 cap E_16^c` with `(P-complete)` and slice `(P-sound)` at
`C N*`, `B = L`; then the same on `U cap (H^(16))^c`.

**Route.** Use the audited `ANCHOR` `(P-complete)` on `H_SING16`
([x10-anchor-506.md](x10-anchor-506.md)) to produce the candidate, the
orient verifier ([x10-orient-506.md](x10-orient-506.md)) to reject reversal
and non-`SING` rivals, and the anchor-off/su vote analysis for the remaining
wrong candidates. For `(H^(16))^c`, a new estimator is needed (no `O(nL)`
estimator is known). Then compose the `P \ E_16` branch into the selector.

**Main risk.** Off-home `ANCHOR` cannot be `(P-complete)` on `SING \ H^(16)`
and `R` is unbounded; the `(H^(16))^c` piece has no candidate estimator.
The triple obstruction says bounded pattern rules cannot close it.

**Builds on.** [x10-anchor-audit-506.md](x10-anchor-audit-506.md) (PASS,
R-A5), [x10-orient-audit-506.md](x10-orient-audit-506.md) (PASS with
R-O1-R-O9), [x10-orient-reaudit-506.md](x10-orient-reaudit-506.md) (PASS with
repairs), [x10-big-e16-audit-506.md](x10-big-e16-audit-506.md) (finite
witnesses), [x10-pe16-reaudit-506.md](x10-pe16-reaudit-506.md) (PASS with
R-B1-R-B2).

### 3.3 O1: complete the arm union on the exact residual

**Statement to prove.** The tag-0 arm union (strip + degree-`<=2` +
multi-cycle) is `(P-complete)` at `n <= c_eff N*` on the residual `Res*` of
§O1, and an `O(nL)` coarse stage decodes `not-(D)` with `D > n/4`.

**Route.** For `J >= 2`, use multi-cycle separation
([x7-multi-506.md](x7-multi-506.md) Theorem 3.2 for `(P-complete)` on
`H7M^Q` and Theorem 2.2 for `(P-sound)`) and the
divisibility `p/gcd(p,w) | M_t(C)` of [x7-balance-506.md](x7-balance-506.md)
Theorem 2.1 to identify the varying cycles; for `J = 1`, use the
degree-`<=2` numerator threshold (x7-tail Theorems 3.3-3.4, x7-balance
Corollary 4.4). For part (iv), a shared-structure exact evaluator in
amortized `o(n1 L)` per candidate is outside the obstructed class `S` and is
not obstructed.

**Main risk.** Pair-balanced `J = 1` truths with `gcd > 1` may exist at
`L >= 400` (existence is open); sub-threshold truths at `L > 87381`; and the
part-(iv) coarse stage may be impossible in `O(nL)` for a wider class.

**Builds on.** [x7-multi-audit-506.md](x7-multi-audit-506.md) (PASS with
XA1-XA4), [x7-tail-audit-506.md](x7-tail-audit-506.md) (PASS with RA1-RA6),
[x7-balance-audit-506.md](x7-balance-audit-506.md) (PASS with R1-R3),
[x7-sparse-audit-506.md](x7-sparse-audit-506.md) (PASS with R1-R3, F1).

**Correction (2026-12-15, arm-union audit).** The first half is false for
the current arm union: an explicit pair-balanced `J = 1` truth in `Res*` at
`L = 400` defeats every tag-0 arm guard
([x7-o1-arm-506.md](x7-o1-arm-506.md), independently audited in
[x7-o1-arm-review-506.md](x7-o1-arm-review-506.md) §0. Verdicts). What is
needed is a new arm for pair-balanced single-cycle truths, not
completeness of the present union; the pair-balanced `gcd > 1` risk is
settled positively. O1 stays OPEN (part (iv) untouched).

### 3.4 O3: extend the `W_R1` cover to `R1reg \ W_R1`

**Statement to prove.** A fixed `O(nL)` branch with `(P-complete)` and
`(P-sound)` on `R1reg \ W_R1` at `C N*`, `B >= L`, with a `VERIFY_u`
certificate.

**Route.** The `h`-correct `MARK9` branch covers the explicit family
`A^{h-1}C` at `h = L+1` outside `W_R1` (Theorem REG of
[x10-r1-bounded-506.md](x10-r1-bounded-506.md)); the `H_V` Eulerian branch
covers the rigidity class; try to enlarge the rigidity certificate of
[regime-r1-cover-506.md](regime-r1-cover-506.md) by a marker-based argument
for the rest of the band. In parallel, the disjoint `h = L` class-sum route
needs an `O(nL)` `BLOCK-SUM` algorithm (or a non-class-sum certificate).

**Main risk.** The marker family may not cover general `R1reg`; `BLOCK-SUM`
is EQUIV-strength to linear-time convolution, so the class-sum route may
need a genuine algorithm breakthrough. If no branch covers all of `R1`, the
scope-lock fallback needs a rigorous lower bound, which is not known.

**Builds on.** [regime-r1-cover-audit-506.md](regime-r1-cover-audit-506.md)
(E17 PASS with repairs), [x7-q3-audit-506.md](x7-q3-audit-506.md), and for
the disjoint family [x10-r1-blocksum-audit-506.md](x10-r1-blocksum-audit-506.md)
/ [x10-r1-hsum-n0-audit-506.md](x10-r1-hsum-n0-audit-506.md).

### 3.5 O7: Lemma W with uniform `C N*` soundness

**Statement to prove.** A length-blind `O(nL)` check `Psi` that is complete
for every truth `|S| <= B` and satisfies `Pr[Psi accepts g] <= 2^-u` for every
wrong candidate `g` with `L <= |g| <= U` at `n >= C N*`; i.e. the
noncentrality condition of Lemma W uniformly, with a proved `O(nL)`
implementation.

**Route.** The order-4 census is injective at `L <= 4` in general and on the
exhausted binary range, so an adaptive order-`>= 4` statistic is the first
candidate. Two concrete routes: (a) a candidate-chosen `O(1)` set of order-4
shapes with an exact `O(nL)` evaluation; (b) a global likelihood-ratio
statistic against a best competitor, with a fast multipoint evaluation. The
width-`L` pair separation at order 2/3 gives a starting family.

**Main risk.** A fixed order `r` may fail for every `r` (the census is
evidence, not proof), and the LLR has no proved `O(nL)` implementation
(naive `O(nmL)`). Cross-length `KEY-L` positivity and `U < L` completeness
remain as separate named residuals.

**Builds on.** [b-gt-l-audit-506.md](b-gt-l-audit-506.md) (PASS with
repairs), [lemmaw4-audit-506.md](lemmaw4-audit-506.md) (PASS with R1-R6),
[psound-triple-audit-506.md](psound-triple-audit-506.md) (PASS with R1-R7),
[psound-wide-audit-506.md](psound-wide-audit-506.md) (PASS with R-W1-R-W8).

## 4. Consistency pass

### 4.1 Fixed in the gap map (bookkeeping only; commits on this branch)

- O1: removed stale `unmerged` labels on the x7 tail, multi-cycle and
  balance notes (later entries themselves build on those merges).
- O1: recorded the existing [x7-sparse-audit-506.md](x7-sparse-audit-506.md)
  (PASS with R1-R3, scope finding F1) instead of `not yet independently
  audited`.
- O1: removed `L < 400` from the residual; the `SHORT` tag 10 is
  promise-certified on `R0 u R1 u R2 u R3` at `L < 400`
  ([short-read-shared-verify-506.md](short-read-shared-verify-506.md) §2).
- O3: removed `unmerged` from the bounded-class note; moved the misplaced
  `Closes M2 if proved?` line to the end of the leaf.
- O4: removed `not merged` from the decoder-half entry (the map itself had
  already flagged it as stale); removed `unmerged` from the x10-pe16 entry;
  pointed the earlier anchor entry at the later repair that applies
  R-A8/R-A10-R-A12; recorded the existing
  [x10-anchor-su-audit-506.md](x10-anchor-su-audit-506.md).
- O5: recorded the existing [x10-big-e16-audit-506.md](x10-big-e16-audit-506.md)
  and [x10-anchor-su-audit-506.md](x10-anchor-su-audit-506.md) instead of
  calling those entries unaudited.
- O7: recorded the existing audits of the `B > L` width-9 note
  ([b-gt-l-audit-506.md](b-gt-l-audit-506.md)), the Lemma W packet
  ([b-gt-l-lemmaw-audit-506.md](b-gt-l-lemmaw-audit-506.md)), the
  reflection/order-4 census ([b-gt-l-lemmaw2-audit-506.md](b-gt-l-lemmaw2-audit-506.md))
  and the repeated-window order-4 census
  ([lemmaw4-audit-506.md](lemmaw4-audit-506.md)).

After these edits `python3 docs/research/verify_506_m2_gap_map.py` prints
`OK` (747 checks) and `python3 scripts/check-research-docs.py` passes. No
mathematical claim of any note was changed; the gap map's quoted `STATUS` /
`AUDIT-STATUS` strings are untouched.

### 4.2 Left unchanged, with reasons

- **E30 label.** `{k* = 15}` closed by `out_inv16` is labelled
  PROVED-UNAUDITED while its audit-status field records a PASS. The audit was
  of the pre-repair note and the repaired note is not re-audited, so this is
  a deliberate epistemic label, not bookkeeping. If the PASS is accepted
  after applied repairs, the label would be PROVED-AUDITED.
- **Section 4 item 1 (`X6'` stale in composition3).** Bookkeeping inside
  [composition3-promise-506.md](composition3-promise-506.md); the gap map
  already labels E09 PROVED-AUDITED. No mathematics.
- **Item 2 (nstar8/dispatch rows).** Bookkeeping inside composition3; its
  status line already records the correction. No mathematics.
- **Item 3 (same-length `(US)` constant).** Mathematical correction inside
  composition3: `KL >= 8 lambda^4 L/B^4` holds only for `k* >= 2`; `k* = 1`
  gives `2 lambda^2/h^2`. Needs a note edit, not a gap-map edit.
- **Item 4 (six vs seven dense repairs).** Bookkeeping inside
  [dense-long-read-sound-506.md](dense-long-read-sound-506.md); the audit
  lists seven.
- **Item 5 (alignment status line).** Bookkeeping inside
  [alignment-promise-check-506.md](alignment-promise-check-506.md); its
  status line still says `unaudited` and then records the audit.
- **Item 6 (shared-verify audit bullet).** Bookkeeping inside
  [shared-verify-composition-506.md](shared-verify-composition-506.md) §5.
- **Item 7 (`r2-mass-fp` `N*` comparison).** The audit's FAIL is already
  recorded in O2; the note's comparison stays unusable without `X5(5)`.
- **Item 8 (filtered-spectrum).** No independent audit exists; the note
  stays out of positive counts. Epistemic, not fixable by bookkeeping.
- **Item 9 (`R1`/`R2` overload).** Already qualified in §0 of the gap map.
- **Item 10 (dispatch Branch E).** Scoping correction in
  [full-read-dispatch-506.md](full-read-dispatch-506.md) and its audit;
  x10-decoder §1.3 refutes the ungated Euler branch at `h > L`.
- **Item 11 (x10-decoder §7 item 4).** Bookkeeping inside
  [x10-decoder-506.md](x10-decoder-506.md).
- **Item 12 (`L < 400` bullet).** Bookkeeping inside
  [shared-verify-composition-506.md](shared-verify-composition-506.md) §5;
  the gap map residual now states the `SHORT` coverage.
- **Audit citations not added.** The gap map cites a subset of the 210 audit
  files on `origin/optimal-noisy`. I added only citations needed to remove an
  explicit contradiction; listing every available audit would change the
  map's evidentiary claims and is outside a bookkeeping pass.

## 5. Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock, what is
the exact state of each open milestone-2 leaf `O1-O5`, `O7`, `O8`, which
bookkeeping inconsistencies in the gap map are repairable without new
mathematics, and what are the next concrete packets?

**Result.** All seven leaves remain OPEN; no milestone completion is claimed.
Each leaf's exact statement, audited progress, obstructions and smallest
remaining statement are recorded in §1. The five closest leaves, with one
packet each, are in §2-§3. The bookkeeping defects repaired in the gap map
are listed in §4.1; the remaining disagreements are note-internal or
mathematical and are listed in §4.2. `O2` is the least reachable under the
current interface; `O8` is off the critical path.

**Epistemic class.** Reconciliation and planning. The leaf statuses are
those of the cited audited notes, not my own verification. No new estimator,
no lower bound, no Lean result.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; oriented uniform-start reads of common length `L`;
singleton own-length `L`-spectrum fibre; branching allowed; `N*` with a
comparator that knows `B` but not `h`; Definition P with Definition V.

**Evidence.** [m2-gap-map-506.md](m2-gap-map-506.md) and the 82 notes it
cites in `O1-O5`, `O7`, `O8` (status and verdict sections), read on
`origin/optimal-noisy` at `941791e4`; `verify_506_m2_gap_map.py` (747
mechanical checks, OK); `scripts/check-research-docs.py` (passed).

**Failed approaches.** Treating a note's own "proved here" as audited;
treating a method obstruction as a lower bound; treating a finite census as
an all-parameter theorem; treating `BLOCK-SUM`/`H_SUM` as easier than
convolution; treating the `h = L` word family `R1 (3C)` as the regime
`R1reg`; treating the `[PROVED-UNAUDITED]` label of E30 as automatically
upgraded by its audit-status quote.

**Recommended next packet.** For leverage: O7 (Lemma W with uniform
`C N*` soundness) because it would supply `(P-sound)` to several branches at
once. For the best chance of a first new closure: O5's universal anchor-off
vote bound, then O4's `U \ E_16` decoder. For O3 proper: extend the `W_R1`
cover to `R1reg \ W_R1`. O2 should be replanned before more work.

**Branch and commit.** `research/506-s50-m2plan-20261215`, based on
`origin/optimal-noisy` at `941791e4`; the first gap-map bookkeeping commit is
`33813b42`, followed by a second bookkeeping commit and this note's commit.
The branch tip after this packet is the commit containing this note (see
`git log` on the branch); nothing is merged into `optimal-noisy` by this
packet.
