# M2 route review: where the promise composition stands at exactly 5% noise, and what most shortens the route (#506, milestone 2)

Status: **research reconciliation and judgement note, no new mathematics.**
Session 50, 2026-12-19, branch `research/506-s50-m2route-20261219`, based on
`origin/optimal-noisy`. It reads the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), all of
[m2-gap-map-506.md](m2-gap-map-506.md) (Sections 1-5), the composition
[composition3-promise-506.md](composition3-promise-506.md) with its Theorem
3.1'' and the audit [composition3-audit-506.md](composition3-audit-506.md),
the newer composition
[shared-verify-composition-506.md](shared-verify-composition-506.md), and the
three most recent notes and reviews of each open leaf (two for O2, whose
entry records two), in their repaired forms. It proves no estimator, no lower
bound and no branch, and it changes no label: every leaf it discusses stays
**OPEN** and milestone 2 is **not** claimed.

AUDIT-STATUS (2026-12-19): independently audited in
`docs/research/m2-route-review-506-audit.md` --
**PASS with repairs** R-M2R-1-R-M2R-5; no label changed, every leaf stays
**OPEN** and milestone 2 is not claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output). No other noise rate is considered anywhere below.

**Labels.** Every statement carries one of:
**PROVED-AUDITED** / **PROVED-UNAUDITED** / **CONDITIONAL** / **OPEN** /
**REFUTED** for the status of a cited note (the label records the audit state
of the cited proof, not my own verification);
**COMPUTED** for an exact finite computation (evidence for its finite
instances only);
**JUDGEMENT** for my assessment, which is not a mathematical claim;
**SOURCE FACT** for a definition or goal statement.
Where a note and its review disagree, I use the repaired form of the review
and say so.

## Plain-words summary

Milestone 2 asks for one reconstruction algorithm at five percent noise that
does not know how long the genome is, or any ceiling on it; that needs no
more than a constant multiple of the best possible number of reads; and that
runs in linear time in the total input. The plan splits the problem by how
long the genome is compared with the reads, and by whether the algorithm can
produce a certificate that a fixed checker accepts.

Most of the scaffolding is proved and independently checked. The way the
pieces combine is a valid conditional theorem; the dispatch arithmetic, the
confidence conversion, the regime split, the dense regime, and the
shortest-genome slice's guard half are done. Six pieces remain open: four
length bands, the soundness half at the shortest genome length, and one
shared certificate check that could replace all the soundness halves at
once. Only one small piece has closed in the last week of work.

The recurring pattern is that each open piece resists one natural method
after another. The dense-intermediate band has many proved arms and no
complete one; the middle band has no working branch at all; the near-full
band has one half on one slice and a long chain of partial lemmas; the
shortest-genome decoder has three undecoded pieces; the shortest-genome
soundness has a broad residual class; and the shared check is obstructed at
every fixed order tried so far.

The most likely route is the shared check plus completeness proofs in the
four bands, because the shared check would discharge the soundness half of
all of them at once. It is also the hardest single item. The main risk is
that the shortest-genome decoder needs a genuinely new idea, or that linear
time is not achievable there, in which case the owner's fallback to the
fastest achievable slower algorithm becomes the only route. No lower bound
proving that is known.

## 0. Sources and conventions

`C_506 = C_506(L)` is the scope-lock truth class. `N*(B,L,delta)` is the
minimax requirement with a comparator that knows `B` but not `h`. `K`, `K4`,
`U`, `R0`-`R4`, `G`, `ti`, `u` are those of
[composition3-promise-506.md](composition3-promise-506.md) §2.2 and §0.3.
The five labels of the gap map are used as defined there.

Read at `origin/optimal-noisy` (tip of this branch's base): the scope lock;
the whole gap map, including its Section 3 leaf entries and its Summary; the
composition3 note (Theorem 3.1'', Proposition 5.1'', Remark 3.3'') with its
audit; the shared-verify composition; and, per leaf, the latest notes and
reviews:

| Leaf | Latest notes (repaired form) | Reviews |
|---|---|---|
| O1 | [x10-o1-share-506.md](x10-o1-share-506.md), [x10-o1-fibre-506.md](x10-o1-fibre-506.md), [x10-o1-l5-506.md](x10-o1-l5-506.md) | [x10-o1-share-506-review.md](x10-o1-share-506-review.md) (R-S1-R-S8), [x10-o1-fibre-506-review.md](x10-o1-fibre-506-review.md) (R-F1-R-F2), [x10-o1-l5-506-review.md](x10-o1-l5-506-review.md) (R-L5-1-R-L5-4) |
| O2 | [r2-open-506.md](r2-open-506.md), [r2-full-506.md](r2-full-506.md) | [r2-open-audit-506.md](r2-open-audit-506.md) (R1-R4), [r2-full-audit-506.md](r2-full-audit-506.md) (R1-R10) |
| O3 | [x10-o3-limitz-506.md](x10-o3-limitz-506.md), [x10-o3-revz-506.md](x10-o3-revz-506.md), [x10-o3-s0-506.md](x10-o3-s0-506.md) | [x10-o3-limitz-506-review.md](x10-o3-limitz-506-review.md) (R-O3LZ-1-R-O3LZ-4), [x10-o3-revz-506-review.md](x10-o3-revz-506-review.md) (R-O3RZ-1-R-O3RZ-2), [x10-o3-s0-506-review.md](x10-o3-s0-506-review.md) (R-O3S0-1-R-O3S0-6) |
| O4 | [x10-o4-law11-506.md](x10-o4-law11-506.md), [x10-o4-law12-506.md](x10-o4-law12-506.md), [x10-o4-law13-506.md](x10-o4-law13-506.md) | [x10-o4-law11-506-review.md](x10-o4-law11-506-review.md) (R-O4L11-1-R-O4L11-5), [x10-o4-law12-506-review.md](x10-o4-law12-506-review.md) (R-O4L12-1-R-O4L12-4), [x10-o4-law13-506-review.md](x10-o4-law13-506-review.md) (R-O4L13-1-R-O4L13-7) |
| O5 | [x10-o5-res11-506.md](x10-o5-res11-506.md), [x10-o5-res12-506.md](x10-o5-res12-506.md), [x10-o5-res13-506.md](x10-o5-res13-506.md) | [x10-o5-res11-506-review.md](x10-o5-res11-506-review.md) (R-O5R11-1-R-O5R11-2), [x10-o5-res12-506-review.md](x10-o5-res12-506-review.md) (R-O5R12-1-R-O5R12-2), [x10-o5-res13-506-review.md](x10-o5-res13-506-review.md) (R-O5R13-1-R-O5R13-4) |
| O7 | [x10-o7-mw-506.md](x10-o7-mw-506.md), [x10-o7-be-506.md](x10-o7-be-506.md), [x10-o7-dense-506.md](x10-o7-dense-506.md) | [x10-o7-mw-506-review.md](x10-o7-mw-506-review.md) (R-O7MW-1-R-O7MW-6), [x10-o7-be-506-review.md](x10-o7-be-506-review.md) (R-O7BE-1-R-O7BE-4), [x10-o7-dense-506-review.md](x10-o7-dense-506-review.md) (R-O7D-1-R-O7D-5) |

Two notes are cited for O2 (its entry records two), both in their audited,
repaired form (the `r2-full` frontier is `190/333/485` total reads, not the
withdrawn `636/954/1272`).

## 1. The top-level statement and the state of the reduction

The target `T` (composition3 §1.3) is: one randomized length-blind estimator
`A` and an absolute `C` with `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`, in worst-case `O(nL)` word-RAM work. `T` is the
analytical core of milestone 2; the runtime clause is part of it.

**Theorem 3.1''** (composition3 §5.1; independently audited, PROVED-AUDITED as
a conditional implication): if `X1'`, `X2'`, `X4`, `X5` items 1-4 hold and
`X6'`-`X10'` are promise-certified on their full home classes with the
certificate interface of Definition P and V, then `T` holds with an explicit
absolute constant. The theorem is **CONDITIONAL** on the full home classes:
with a branch proved only on a subclass, a truth outside it can be silently
mis-decoded (Remark 3.3''). In the current record the tag-0 `X7'` branch has a
proved (P-sound) clause for every truth at `52500 C_eff` (§2.1), and several
other branches have slice (P-sound); what is missing is (P-sound) for the
branches without it and (P-complete) on the full home class everywhere.

What is settled and audited in the reduction itself:

- `X1'` dispatch, `X2'` confidence conversion, `X3'` selector, `X4` partition,
  `X5` items 1-4: PROVED-AUDITED (gap map E03-E07). `X5(5)` is OPEN and not
  needed by Theorem 3.1'' (Proposition 5.1'').
- `X6'` (dense, `R4`): PROVED-AUDITED on its full home class (E09), after the
  repairs, conditional on the audited `#550`/`#551`/`#553` imports.
- `VERIFY_u` shared certificate verifier: PROVED-AUDITED at `O(nL)` per tag
  and for the core (E26), but it is not sound by itself (the `STRUCT` tag
  accepts every spectrum-consistent word).
- `O6` `(H_conn)`: CLOSED (E24); it only feeds the `E_15` part of `X10'`.

What is not settled: `X7'`-`X10'`, i.e. the leaves `O1`, `O2`, `O3`, `O4`, and
the slice-soundness leaf `O5`, plus the optional shared self-check `O7`.
`O8 = X5(5)` is not on the critical path. No single leaf closes M2.

The newer composition [shared-verify-composition-506.md](shared-verify-composition-506.md)
states the same condition with an explicit constant `C = 2 x 10^15`
(Theorem 4.6, CONDITIONAL on `X7'`-`X10'`, the `R2` band below the audited
tiers, and the near-periodic marginal band and total `>= 2`; PROVED-AUDITED
for the unconditional part with `C = 2 x 10^15` on `R4 u W_R1 u H_gamma3`
and `C_BL = 3 x 10^14` on `H_V u H_ACAG^bal` at `B = L`). Theorem 4.6 is the
same conditional implication as Theorem 3.1'', with the verifier made
explicit.

## 2. The open leaves, one by one

Each leaf entry gives: the exact remaining statement; what is proved and
audited; which approaches are recorded as failed or refuted and why; whether
the evidence suggests the leaf itself may be false at this interface, with
the exact computation that would decide it; and a labelled judgement of the
distance to closure.

### 2.1 `O1`: `X7'` on the general dense-intermediate regime `R3` (E10)

**Exact remaining statement.** For every `L >= 2` and every `S in H_7 =
{S in C_506 : K <= |S| < K4}` (with `B >= |S|`), a length-blind branch
`out_7` in worst-case `O(nL)` work, emitting a certificate accepted by a
fixed `VERIFY_u`, that is (P-complete) at `N_7(B,L,u) <= c_7 N*(B,L,2^-u)`
and (P-sound) at `C_{0,7} N*(B,L,2^-u)` for every truth `|S| <= B`. The slice
is `R3 = {K <= h < K4}` for all `B >= h`; the source proofs are at `L >= 400`.

**Proved and audited.**
- (P-sound) of the tag-0 branch for every truth at `52500 C_eff` is
  PROVED-AUDITED (E35-E38 chain; `C_eff = max(C_Q(Q), C')`, `C' = 1252698796`).
- (P-complete) at every fixed `Q` on `H7^Q` is PROVED-AUDITED (E31/E32), and
  extended to `H7''^Q` by the span-`p` arm (E33/E34), plus the strip arm
  (E35), the general single-cycle pair arm (E36) and the multi-cycle arm
  (E37/E38). All of these are audited with repairs.
- The residual after the extended tag-0 branch is exactly characterized:
  inside `{L >= 400} cap R3`, `lcm(varying) > 127L/128` with no arm
  `(A),(B),(C_Q),(E)`, union `not (D)` with `D > n/4` (PROVED-AUDITED,
  x7-residual/x7-tail).
- The two-petal reduction is advanced: for edge-disjoint simple cycles with
  `k >= 2` shared vertices the fibre is `>= 2` at all multiplicities
  (PROVED-AUDITED, x10-o1-fibre Theorem 2.1, repairs R-F1-R-F2), so for
  edge-disjoint petals a two-petal singleton-fibre truth is not
  triple-balanced (Corollary 4.2 as repaired R-F1). The shared-one exclusion
  is PROVED at `L = 3, 4` (audited) and OPEN at `L >= 5`.

**Failed or refuted.**
- Under the old Definition 3.1 interface the regime is REFUTED modulo the
  `R2` existence repair (composition3 §6.1). This is a method/interface
  obstruction, not a statement about the leaf's promise interface.
- The monotone-lap certificate is `h`-correct only on `(D)+(A)-(E)` (E11).
- The tag-0 arm union is **not** (P-complete) on the residual: at
  `L = 400`, `p = 401`, an explicit pair-balanced `J = 1` truth
  `S = C^m W` (`m = 17921310237374902377966781967607865937338905871278056212439`,
  `h = (m+1)p`, the exact value of the gap map, pinned by
  `verify_506_m2_route.py`) is in `C_506 cap R3` with `(D)` and `D <= n/4` at
  `n = N_7`,
  and every tag-0 guard fails on it (PROVED-AUDITED refutation,
  x7-o1-arm-review). This is the sharpest evidence that the arm strategy, as
  a union of pattern arms with thresholds, cannot terminate by adding arms
  one at a time.
- Degree-4 marginals do not separate all words (COMPUTED); `r0 = 4` for every
  triple-balanced truth is a CONJECTURE (x7-o1-r0 Conjecture 5.1), and the
  shared-one exclusion `L >= 5` is a CONJECTURE (x10-o1-fibre Conjecture 3.1,
  which is Conjecture 5.1 of x10-o1-share).
- Part (iv) (`D > n/4`): direct per-candidate sparse inversion costs
  `>= (2L-1) n1 L` on the ring family (PROVED-AUDITED method obstruction);
  pruning to `O(1)` candidates before inversion is impossible inside the
  stated class `S`; subset-truncation shared evaluators have error above the
  tolerance (COMPUTED). Shared-structure exact evaluation in `o(n1L)` per
  candidate is not obstructed.

**Could the leaf itself be false?** The leaf is an existential over all
`O(nL)` branches, so no finite computation can refute it, and no general
lower bound is known. What can be false are its intermediate conjectures, and
each has an exact decider: a counterexample to the shared-one exclusion
(Conjecture 5.1) would be a complete pair census at `L = 5` (or a full
`B(2,k)` vertex universe at larger `k`); a counterexample to `r0 = 4` would be
a complete search over triple-balanced truths at larger `(L,q,nmax)`. Either
would change the two-petal reduction, not the leaf. Nothing suggests the leaf
is false; what the evidence suggests is that the *arm-union* route is not
closing.

**How far from closure (JUDGEMENT).** It has the most machinery of the six
and the best `(P-sound)` status, and its residual is exact. But the decisive
step is a combinatorial question (triple/quadruple balance and the degree
needed to separate arbitrary words) for which no fixed degree is proved
complete, and the audited arm-union refutation shows the enumeration approach
is not monotone. I judge it far: plausible only with a new structural arm
(using the divisibility of x7-balance Theorem 2.1) or a proof of the
shared-one/`r0` conjectures, and even then the part-(iv) stage is untouched.

### 2.2 `O2`: `X8'` on the residual middle band `R2_open` (E13)

**Exact remaining statement.** The promise-certified-branch statement on
`R2_open = R2 \ (W_band u H_gamma3)`, `R2 = {6L/5 <= h < K}`, with
(P-complete), (P-sound) and a certificate, `L >= 400`.

**Proved and audited.**
- `W_band` is `h`-correct at `L >= 400` (PROVED-AUDITED, E14).
- `H_gamma3` is covered by the composed selector (PROVED-AUDITED, E15).
- `R2_open` is nonempty for every `h in R2` at every `L >= 400`, e.g. by the
  family `A^{h-1}C` (PROVED-AUDITED with repair R3, r2-open Theorem 2.2), and
  it contains the explicit pair `S`, `T` of r2-mass Theorem 4.2.
- The sub-read obstruction (PROVED-AUDITED with repair R1, r2-open Theorem
  3.2): no branch whose producer and verifier together inspect, per read,
  positions whose union has extent at most `L-1` is promise-certified on a
  home class containing `S` or `T`.
- A necessary condition for every branch at that pair (PROVED, corrected
  form): `n D_B(q_S,q_T) >= Lambda_u`, i.e. `n >= 190`, `333`, `485` total
  reads at `u = 3`, `4`, `5` (r2-full Theorem 3.1, audited repairs R1-R3).
- The exact pair structure: the two `L`-spectra agree on `1197` of `1200`
  windows; the six differing windows are `(letter) v (letter)`; the signed
  difference is `(1/h) R (x) P_v` with `rank R = 2`, `max |R| = 196/225`
  (PROVED-AUDITED, r2-full Theorem 2.1).
- The `m`-full-read frontier: every certified `m`-full-read branch has
  `m >= 345` at `u = 3` (PROVED, r2-open Proposition 4.2; a necessary
  condition, not shown tight).

**Failed or refuted.**
- The score self-check of composition3 Proposition 5.4 fails as an interface
  (PROVED-AUDITED, `(F4)`).
- On the residual band the fixed-point contraction is REFUTED and its `N*`
  comparison FAILS (r2-mass-fp-audit §3.2; PROVED-AUDITED).
- The mass interface fails for every constant cap (r2-budget).
- Two non-search interfaces miss the target (r2-route2).
- The finite `Clust` obstruction is not an obstruction (r2-residual-band-audit).
- The exact-window multiplicity kind (reads hashed once as full `L`-mers,
  compared with the candidate's window multiset) has per-read `KL` bracketed
  in `(7.30, 7.31) x 10^-12` at `L = 400`, so it needs at least `1.1 x 10^11`
  reads where `880000` suffice for the optimal test: PROVED exponentially
  suboptimal, hence not competitive, at the pair (PROVED for the instance,
  r2-full Theorem 4.1; the note says the kind is not refuted at `L = 400`, its
  constant ratio being of order `10^-5`). A second
  pair at `L = 1000` gives `max(c_q,C_0) >= 6.7 x 10^6` against `(Upoly)`.
- Under Definition 3.1 the regime is REFUTED at `L >= 400` (composition3
  §6.1).

**Could the leaf itself be false?** Again an existential; no lower bound is
known. The strongest interface-level evidence is negative: the natural
`O(nL)` sub-read interface is impossible, and the exact-window kind is
provably far from `N*` at the pair. A computation that would decide a
strengthened form: a different explicit in-class pair with much smaller
Chernoff information, so that the frontier exceeds `(Upoly)` at `B = h` and
the exact-window kind is refuted at `L = 400` (the note's recommended packet
(a)). That would not refute `X8'`, only the natural full-read certificate.

**How far from closure (JUDGEMENT).** Farthest. There is no positive branch on
`R2_open` at all, the most natural interface is ruled out, and the full-read
frontier is a large necessary read count. I judge it very far: it needs a
genuinely new certificate idea, and if that needs superlinear time the
owner's fallback applies. No lower bound proving that is known.

### 2.3 `O3`: `X9'` on the full near-full band `R1` (E16)

**Exact remaining statement.** The promise-certified-branch statement on
`R1 = {L < h < 6L/5}` for the full class: a length-blind `O(nL)` branch with a
certificate, (P-complete) at `c_9 N*` and (P-sound) at `C_{0,9} N*`. Currently
only (P-complete) on `W_R1` is proved (E17), with no (P-sound).

**Proved and audited.**
- (P-complete) on `W_R1` (PROVED-AUDITED, E17).
- The `MARKext` deterministic structural decoder is (P-complete) on
  `H_mark = MARKext cap R1reg` at `c_q = 5.25 x 10^14`, `O(nL)`; its
  (P-sound) is not claimed (PROVED-AUDITED with minor repairs, x10-o3-reg
  Proposition 2.1).
- At `B = L` (the `R0` slice, not `R1` proper): `CHI_u` slice (P-sound) at
  `C_0 = 2^203` (PROVED-AUDITED, Theorem CHI) and (P-complete) conditional on
  `H_SUM`.
- The all-words lag route at `c = 2` has, in repaired form: `LIMIT-Z` PROVED
  for every `q, rho, k` (the zero set of the limit forms is exactly the
  shift-`gcd` locus; reverse inclusion x10-o3-revz, containment
  x10-o3-limitz, both independently audited); `E-FORCE` PROVED at every
  instance where `LIMIT-FORCE(q,rho,k,S0)` holds for some `S0 <= min(L-q-1,
  G-q-k)` (PROVED, from the audited `M-IND`, `L-IND`, TAIL-CUT and the
  junction split); `ROT-CLS-(1)` PROVED for `q | m`, and for `q ∤ m` with
  `h < 2d`; `Z-G-LOCUS` and `Z-UNION` COMPUTED exact and labelled
  CONJECTURES.
- Many exact method obstructions: length stages (`S* = A^83 C` at `L = 71`),
  two abstaining long-read branches refuted as defined, `SOUND_MARK`
  REFUTED as specified (the Arc Lemma is false in the bordered case: exact
  `L >= 400` pair with `|S| = 2L != |g|`), `VERIFY_ext*` REFUTED at `B = L`,
  the span statement REFUTED in general (`q = 4, d = 4, G = 21, k = 19`
  with `rank{E_s} = 3 < 4`), and the exact class-sum core `BLOCK-SUM(b,B_0)`
  is EQUIVALENT to `BIN-CORR`, hence to a linear-time convolution algorithm
  which is not known (PROVED-AUDITED EQUIV-BLOCK); the branch-scale
  approximation `H_SUM^eta` remains OPEN and is not settled by that
  equivalence.

**Failed or refuted (why).** The `h = L` class-sum route is equivalent to a
major open convolution problem, so it cannot be closed inside this milestone
without a breakthrough. The marker/extension certificate was refuted in its
bordered case. The `c = 2` chain shows that the lag conditions alone do not
force spectrum proportionality (explicit `L = 6` witness), so a proof must use
the fibre property or the arc structure; the E-system forcing is now the
remaining route, and the remainder `G-k in [1,q-1]` with `q ∤ k` is PROVED
unreachable by `LIMIT-REDUCTION` (x10-o3-s0 Proposition REMAINDER-UNREACHABLE,
repair R-O3S0-1).

**Could the leaf itself be false?** Existential; no finite computation
refutes an `O(nL)` algorithm class. The intermediate `Z-G-LOCUS` could be
false (a zero of the `E`-system at `L = G` outside `locus(g_12)`), and an
ideal-membership certificate `cut_{g_12} in (E_s) + (p_i^2 - p_i)` would
decide it; the linear span already fails. `E-FORCE` could be false (a
primitive common zero); none is found up to `m <= 50` for all `u`, and
`m <= 80` at `rho = 0` (COMPUTED).

**How far from closure (JUDGEMENT).** Far. One audited half exists on
`W_R1`, the rest of `R1reg` has no branch, the `(P-sound)` half is untouched,
and the `c = 2` chain is a long route to one piece of one arm, with `c >= 3`
not started. I judge it far, and the `h = L` convolution-equivalence part of
the work is a genuine open mathematical problem.

### 2.4 `O4`: `X10'` decoder remainder at `B = L` (E22)

**Exact remaining statement.** An `O(nL)` slice decoder with a `VERIFY_u`
certificate on the three pieces of x10-decoder §7:
`H_10 \ VC = (RES \ H_R1) u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1))
u (NP1-home \ VC)`, plus the full (P-sound) (`B > L`) for the new slice
branches; the guard half for `|S| > L` is already supplied by `Psi_long`
(E20), the slice (P-sound) is O5. Precisely (x10-decoder §7, PROVED-AUDITED
imports): (1) slice (P-complete) + slice certificate on `RES \ H_R1`;
(2) the same on `(SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)`;
(3) slice certificate on `NP1-home \ VC`; (4) full (P-sound) for every new
slice branch.

**Proved and audited.**
- `H_R1` slice: (P-complete) at `c_R1 = 3 x 10^12` and slice (P-sound) at
  `C_0 = 3 x 10^12` (PROVED-AUDITED, E19/E29).
- `E_15` Euler branch with `(H_conn)` (PROVED-AUDITED, E24/E25; O6 is closed).
- `out_inv16` on the slice `{k* = 15}` (PROVED-UNAUDITED, E30: the order-16
  inversion `I16` is audited PASS, but the note was repaired afterwards and is
  not re-audited).
- `Psi_long` guard half for `|S| > L` (PROVED-AUDITED, E20; `h >= 2L` plus
  Theorem SG-2L for `L < |S| < 2L`).
- `NP1-home \ VC`: (P-complete) by the audited folding amplification
  (`c_q = 3.15 x 10^11`), the slice (P-sound) certificate remains open
  (ALIGN/NOBIAS).
- The `WIDE` class (`H1000^TCG u H1000^TGC u H4_151,300`) is registered in the
  selector under tag 15 with (P-complete) at `10^18 N*` and full (P-sound) at
  `2^205`/`2^210` (PROVED-AUDITED, x10-o4-reg and its audit).
- At `L >= 2000` the residual of `U` is exactly characterized (x10-o4-next
  Theorem CHAR, PROVED-AUDITED with repairs).

**Failed or refuted.**
- The fixed-width `k`-mer spectrum cannot determine every primitive truth
  (PROVED-AUDITED, linear-time-full-read-decoder Theorem B).
- The joint 9-mer spectrum is obstructed on two open pieces at once
  (PROVED-AUDITED, x10-np1).
- The all-lag FFT front end is `O(nL log L)` under a labelled convolution
  conjecture (not a lower bound).
- Spectrum plus pair data is not complete (reflection mates at `L = 15`).
- The `Psi_U` guard route is REFUTED (E21; Lemma CV refuted), and the
  ungated Euler branch and the ACAG branch are refuted in full.
- The exact-window kind and the sub-read interface are far from `N*` (as for
  O2).
- The recent `(Info-Upper)` chain (law1-law13): every natural certificate was
  refuted or capped at a finite `N_max`; law13 finally proves the two-sided
  `(MI)` for every `N` on the `B = L`, `e = L/4` slice (PROVED-AUDITED), but
  `(Info-Upper)` itself stays a CONJECTURE and even its proof would only give
  a method obstruction for the SEQ-TC family (adaptive sequential
  elimination), not a decoder.

**Could the leaf itself be false?** This is the one leaf where the composition note §7.3 records that a linear-time obstruction is *plausible*: every currently known `O(nL)` route is blocked by an obstruction or by the sharp pair front end's `O(nL log L)` cost under a labelled conjecture. No lower bound is proved. A finite computation that would decide a strengthened form: an exact in-class pair with identical read laws (impossible by the audited Theorem R of psound-noncentral, which shows the longer word is never in `C_506`); or an in-class pair blind at every fixed order (exists: order-4 blind pairs for `L >= 32`, PROVED-AUDITED lemmaw-select Theorem Blind). The latter shows that no fixed-order marginal check decodes all truths, which is evidence against a whole method family, not against the leaf.

**How far from closure (JUDGEMENT).** Far, but with the richest audited infrastructure: the `H_R1` slice is closed both ways, the guard half is done, and the Euler branch is closed. What is missing is a decoder for three pieces, each with a named obstruction,
and the full (P-sound) for `B > L`. The thirteen `law` packets (law1-law13)
have all worked on `(Info-Upper)`, a conjecture whose proof would only rule
out one method family: they do not move the leaf. I judge it far, with the
owner's superlinear fallback the most plausible outcome if no new
certificate idea appears.

### 2.5 `O5`: `X10'` slice `(P-sound)` at `B = L` (E23)

**Exact remaining statement.** For every `S in C_506` with `|S| <= L` (hence
`h = L`) and `n >= C_0 N*(L,L,2^-u)`, a verified output of the `X10'` slice
branch is a rotation of `S` with probability `>= 1 - 2^-u`; the open range is
`L >= 400`.

**Proved and audited.**
- Slice (P-sound) on `H^(15) = {k* <= 15}` by the five-branch selector at
  `C_slice = 2.5 x 10^19` (PROVED-AUDITED with the displayed-formula repair).
- Slice (P-sound) on `H^(16) = {k* <= 16}` by `ANCHOR` Theorem A'
  (PROVED-AUDITED).
- `P \ E_16`: slice (P-sound) for the break-rate branch at `C_0 =
  1.575 x 10^12`, `L >= 2000` (PROVED-AUDITED with repairs R-A1-R-A6 and
  re-audit R-B1-R-B2).
- `H_SM` (shift-mass class): Theorem S with `N_q = 32L(u+2)`, after the
  repair and independent re-audit (PROVED-AUDITED).
- On `WIDE`, `PAIRWG` supplies full (P-sound) at the registered tag
  (PROVED-AUDITED).
- The residual `RES'''` work: `P` and `P_0` exact by CRT traces on many words;
  `RES''' <= {1/3 < P <= c+s}` with `c = 2 - 2 p_loc + 1/10` and
  `s = sqrt(ln 2/(2L)) = 0.0294352505...`; at `L = 400`, `c+s <=
  0.588991910282` (PROVED, res10; the inequality is rechecked exactly by
  `verify_506_m2_route.py`); every above-gate searched word has
  `Psi >= +0.046` (COMPUTED, res6-res13).

**Failed or refuted.**
- The score self-check (composition3 `(F4)`).
- The shared `STRUCT` tag alone accepts every spectrum-consistent word, so
  `VERIFY_u` is not sound by itself.
- The `ANCHOR` vote lemma's FKG step is unproved (FKG-free bound recovers it
  at `L >= 400`); the `N_A <= 6 x 10^8 N*` claim was rejected.
- The displayed sufficient condition `sum_{d in bad(r)} r_d <= 1/20` is
  REFUTED exactly at `A^{399}C` and `A^{398}CG` (PROVED-AUDITED, O5 vote).
- The gate hypothesis `P <= 1/3` is not proved for any class member; the
  conditional gate theorem therefore does not advance O5.
- The no-hit route is capped (`P[N=0] < z_need` on any `RES'''` word, PROVED);
  the tree-improved floor is too small (PROVED).

**Could the leaf itself be false?** An existential over branches with a fixed
verifier: no finite computation refutes it. The intermediate `RES''' = empty`
could be false; the exact decider is a word with `P > 1/3` and `Psi <= s`,
searched exactly (no member found on the scanned families; the margin crosses
zero only below the gate, `P ~ 0.26`). If `RES'''` were nonempty, the vote
route would fail; the leaf would not.

**How far from closure (JUDGEMENT).** Moderate-to-far. Many positive slices
exist and the residual is exactly defined, but the universal statement on
`RES'` has resisted thirteen packets, and every route to it is capped or
obstructed. I judge it moderate: closer than O2/O3/O4 in the sense that the
remaining class is explicit and small-margin, but with no proof route for
`Psi > s` on the band.

### 2.6 `O7`: shared (P-sound) certificate self-check (E27)

**Exact remaining statement.** One fixed `O(nL)` certificate self-check with
a proved `B`-scaled separation lemma (for example spectrum-count
goodness-of-fit at the candidate length, or a two-sided comparison against a
computable reference law), which would make the (P-sound) half of every
scheduled branch true at once and dispose of `(O3)` and `|g| <= B`.

**Proved and audited.**
- `Psi^sharp_u` (header `|g| = L` plus the spectrum-rigidity check `V_{u+2}`)
  is deterministic, length-blind, `O(nL)`, `(O3)`-free, and (P-sound) at
  `C_0 = 2^203` (`2^206` for general `delta`) for every truth `|S| <= B` and
  every read-dependent wrong candidate; complete only on the rigid `B = L`
  `R1` slice (PROVED-AUDITED, with repairs).
- Various width-`k` support checks are complete for every truth with `h <= U`
  and sound under explicit noncentrality conditions, but uniformly
  noncentral at `C N*` is REFUTED for the width-`L` studentised and
  noiseless checks on explicit families (PROVED-AUDITED).
- Lemma W's span-`L` piece: the deconvolved width-`L` second moment is
  exponential; the pair is separated by noisy order-2/3 span-`L` marginals;
  fixed-order and coordinatewise families are obstructed (PROVED-AUDITED
  where audited).
- At the two-run pair: `(6.1)` is PROVED on the exact range
  `[4,464] u [466,600]`, REFUTED at `L = 465`, and OPEN for `L >= 601` and in
  the dense regime. The maximal-witness lemma `(MW)` is proved on
  `[4,600]` except `465` by the Berry-Esseen/mgf certificate (PROVED-AUDITED
  with R-O7BE-1--R-O7BE-4); the dense certificate FAILS at every one of seven
  checked `L` in `[40000,46000]` (PROVED, o7dense, audited).
- `LIMIT-Z` (an O3 item) is proved; the multi-coordinate far-average criterion
  `(6.1)` on which the shared (P-sound) self-check depends is not decided for
  large `L` (PROVED-AUDITED delimitation, x10-o7-sparse).

**Failed or refuted.**
- The score self-check (composition3 §5.2).
- Fixed-order marginal checks: order `<= 2` and `<= 3` blind in-class pairs are exact; order `<= 4` blind in-class pairs exist for every `L >= 32` (Theorem Blind, PROVED-AUDITED); for shapes closed under reflection the blindness holds at every order for reversal-invariant statistics (Theorem R/Corollary R1).
- Candidate-only fixed-shape selection is obstructed at every fixed budget (PROVED-AUDITED).
- The `mu`-window route is exponentially below the window; the Hellinger certificate is closed as impossible for the two-run pair; the box comparison is obstructed at the pair; `(H-cov)` is refuted at `L >= 20000` as used.
- The quantile route: Theorem Q is false in general (exact `K = 20` counterexample) and open at the pair; `(M1) => (M0)` is not proved.
- The `[40000,46000]` negative decision of the m0 packet was withdrawn after the Theorem Q refutation.

**Could the leaf itself be false?** Possibly. The leaf asserts the existence
of one fixed check. The evidence is that every fixed-order check is blind on
some in-class pair, and for reversal-invariant statistics at every order. If
the order must grow with `L`, a fixed check with `O(nL)` shapes may not exist.
The exact computation that would decide a strengthened form: an order-`r`
blind in-class pair for `r = 5` at general `L` (currently open; the census at
`h <= 20` is injective for order 4, and the large-`L` blind pair is proved for
order `<= 4`). For the box criterion, deciding `(6.1)` at the two-run pair on
`L >= 601` would settle the only concretely pinned instance.

**How far from closure (JUDGEMENT).** Highest leverage, far in general. A
proof would remove the (P-sound) halves of O1-O5 in one stroke, but the only
broad positive is `Psi^sharp`'s soundness at `2^203`, which is incomplete
outside the rigid `B = L` slice. The recent chain works on the two-run pair,
one instance, and even there the box route fails at `L = 465` and dense
`L`. I judge it far, with a real chance that the fixed-check formulation
itself is false (in which case the honest outcome is a per-regime soundness
proof, i.e. back to O1-O5).

## 3. The dependency picture

### 3.1 The two admitted combinations

The gap map Summary (PROVED-AUDITED bookkeeping, and the only combinations
the tree supports) gives:

| Combination | Leaves needed | What each supplies | What is left |
|---|---|---|---|
| **A** | `O1`, `O2`, `O3`, `O4`, `O5` | both halves and the certificate of each branch on its full home class | nothing else on the critical path: `X6'` is proved, `X1'`-`X5(1-4)` are proved, `Theorem 3.1''` gives `T`. `O6` only helps `E_15`; `O8` is not needed |
| **B** | `O7` plus the (P-complete) halves of `O1`, `O2`, `O3`, `O4` | `O7` supplies the (P-sound) half of every branch, hence also `O5`; `O1`-`O4` supply (P-complete) on their home classes | `O7` itself; the (P-complete) halves of `O1`-`O4` (for `O4`: the three decoder pieces, the guard half being done; for `O2`: on `R2_open`; for `O3`: on `R1`; for `O1`: on `H_7`) |

Both are CONDITIONAL: neither combination is proved. Combination B needs one
leaf (`O7`) that is itself a shared obligation instead of `O5`, so it trades
`O5` for `O7` and halves `O1`-`O4`. If `O7` is proved, `O5` disappears and
`O4` loses its slice-soundness clause. If `O7` is not proved, combination A is
the only route, and it needs all five leaves in full.

`O8 = X5(5)` appears in neither: Theorem 3.1'' does not use it.

### 3.2 Alternative top-level decompositions

The question is whether a different decomposition inside the scope lock
removes leaves. I checked the named alternatives against the tree.

- **A single uniform certificate.** This is exactly `O7`; it is already in
  the tree (E27). It does not remove a leaf by itself, but it changes
  combination A into combination B. No other single-certificate idea is on
  record, and the shared verifier `VERIFY_u` is explicitly not sound by
  itself.
- **A different branch split.** The five home classes `R0`-`R4` are forced by
  the dispatch thresholds `K`, `K4` and `U`, but the *branch* split is a
  design choice. Merging adjacent regimes into one promise-certified branch
  would shrink the leaf set (composition3 §7.1 says exactly this: "If a
  single promise-certified branch covering several adjacent regimes were
  constructed, the set would shrink, but none is known"). The natural merge
  candidates are `R1 u R2` (both are short-of-dense bands, `L < h < K`) and
  `R0` with the `h = L` part of `R1`. No branch covers two regimes today, and
  the `H_R1` slice branch is the only one that even sits at a regime boundary.
  JUDGEMENT: this would remove a leaf only if a new branch is proved, i.e. it
  is at least as hard as one of the leaves; it is not a shortcut.
- **Changing which half each leaf supplies.** `O4` and `O5` are the two halves
  of `X10'`; if one branch proved both, they would merge into one leaf. The
  registered `WIDE` branch does supply both halves on `WIDE`, so the mechanism
  is real, but `WIDE` is a thin class. `O1`-`O3` each still need both halves.
  JUDGEMENT: this removes a leaf only by proving more, not by reorganizing.
- **Using `O8` or cross-length `(US)`.** Would not remove a leaf: Theorem
  3.1'' uses neither.
- **A different verifier.** The verifier is an interface parameter: a stricter
  `VERIFY_u` makes (P-sound) easier and (P-complete) harder (composition3
  §3.2). The only proposed generic choice is `O7`.

Conclusion: inside the scope lock, no reorganization removes a leaf without
proving something at least as hard as a leaf; `O7` is the one structural
shortcut and it is already in the tree. The leaf count (five, or four plus
`O7`) is the honest one.

## 4. Ranked next packets

The ranking is a JUDGEMENT, using: how much of the leaf is already proved and
audited, whether the next step is a named statement rather than a missing
interface, and how many leaves a success shortens. Each packet is one
paragraph.

**1. `O7`: a `B`-scaled certificate tag beyond fixed-order marginals.**
Design and prove one `VERIFY_u` tag whose acceptance implies a two-sided
comparison of the candidate's length-`L` spectrum with a computable reference
law at the `C N*` scale, in `O(nL)` worst case, disposing of `(O3)` and
`|g| <= B`; test it first on the two-run pair and on the Theorem Blind pair.
It serves `O7`. It ranks first because it is the only packet whose success
would discharge the (P-sound) half of all of `O1`-`O5` at once, and because
the fixed-order families are now obstructed at every order for
reversal-invariant statistics, so a genuinely different tag is the only way
forward.

**2. `O7`: decide the box criterion at the two-run pair on the remaining
range (refutation-leaning).** Attempt to REFUTE the box route by proving
`(6.1)` false at the two-run pair for all large `L` (the sparse-regime
compound-Poisson heuristic of anti7/o7sparse points that way), or decide
`L = 465`/`[40000,46000]`/`L >= 601` exactly; a negative result would retire
the pair as a target rather than refute `O7`. It serves `O7` (and stops a
chain that has consumed a dozen packets on one instance). It ranks second
because it is the only packet here that can end a long line of work, and
because the evidence points to a negative answer that should be recorded.

**3. `O1`: an arm for pair-balanced single-cycle truths.** Use the audited
divisibility `p/gcd(p,w) | M_t(C)(a,b)` of the balance note to build a
degree-`>= 3` or divisibility-based arm that certifies the explicit
pair-balanced `J = 1` truth at `L = 400` where every tag-0 guard currently
fails, or prove that no pair-balanced single-cycle truth lies in `C_506` at
`L >= 400`. It serves `O1`. It ranks third because `O1` has the most audited
machinery, its residual is exact, and this is the one named gap that the
audited arm-union refutation isolates; a success would close the remaining
`J = 1` part of the residual.

**4. `O4`: a slice decoder and certificate for `RES \ H_R1`.**
Produce an `O(nL)` candidate-generation-plus-separation method on non-`R1`
spectra for the first remainder piece, or prove `(H-List)` with `M = O(1)`
(polynomial pair-class lister), and give the tag that certifies the output.
It serves `O4`. It ranks fourth because it is the actual leaf statement, the piece is explicitly characterized, and the last thirteen O4 packets have
not touched it; a success would be the first decoder of a remainder piece.

**5. `O5`: the far-singleton subclass of `RES'''`.** There `RES'''` is
exactly `{P > 1/3, Psi_0 <= s}` (audited res8 Theorem 3.2), so the task is
the single exact inequality `Psi_0 > s`; prove it for the far-singleton class
by a structural lower bound on the good mass, or exhibit a counterexample by
an exact CRT trace. It serves `O5`. It ranks fifth because it is the most
concrete remaining piece of the vote route, and either outcome is decisive
for that subclass.

**6. `O3`: `Z-G-LOCUS` by ideal membership, then the `k <-> G-k` symmetry.**
Prove `cut_{g_12} in (E_s) + (p_i^2 - p_i)` with explicit polynomial
multipliers at `L = G`, which upgrades `Z-G-LOCUS` from COMPUTED to PROVED and
gives the `k <-> G-k` symmetry at `L = G`; then attack `L < G` via `Z-UNION`.
It serves `O3`. It ranks sixth because it is a concrete algebraic certificate
on an exactly defined object, but it is one piece of one arm of one route.

**7. `O2`: refute the exact-window kind at `L = 400` by a second pair.**
Find a different explicit in-class pair with much smaller Chernoff
information, so that the frontier `Lambda_u/D_B` exceeds `(Upoly)` at `B = h`
and the exact-window multiplicity kind is REFUTED at `L = 400`; or construct
the full-read tag that passes the existing pair at `>= 345` reads. It serves
`O2`. It ranks seventh because `O2` is the least reachable leaf: a refutation
of the natural kind only narrows the route, but it is cheap and would stop
further work on that kind, while a positive certificate would be a genuine
first on `R2_open`.

**8. `O4`: the `NP1-home \ VC` certificate.** Build a tag whose recomputation
certifies the audited folding output on the slice `NP1-home \ VC` (the
(P-complete) half is closed at `c_q = 3.15 x 10^11`); the missing piece is the
slice (P-sound) certificate (ALIGN/NOBIAS). It serves `O4`. It ranks eighth
because it is the second of the three decoder pieces and has the most
audited positive input, but it shares the (P-sound) uncertainty of `O5`.

A ninth packet that the owner may prefer to any single leaf: a **route
freeze** of the `(Info-Upper)` chain (`O4`) and of the `c = 2` chain (`O3`)
until the shared certificate question is settled. JUDGEMENT: both chains are
deep intermediate reductions whose full success would not close their leaf;
freezing them would redirect effort to ranks 1-5. It serves the route, not a
leaf.

## Ledger

**Question.** At exactly `epsilon = 1/20` and under the #506 scope lock, can
 the current decomposition close milestone 2, what is the exact remaining
content of each open leaf `O1`, `O2`, `O3`, `O4`, `O5`, `O7`, and what is the
shortest credible route?

**Result.** The decomposition can close M2 in principle, by two conditional
combinations only: `O1`-`O5` all proved, or `O7` plus the (P-complete) halves
of `O1`-`O4`. No leaf is closed and no combination is proved. `O1` has the
most machinery (audited (P-sound) for the tag-0 branch, (P-complete) on
`H7''^Q` at every fixed `Q`, and an exact residual) but needs a new arm for
pair-balanced single-cycle truths. `O2` has no positive branch on `R2_open`;
its natural sub-read interface is ruled out. `O3` has one audited half on
`W_R1` and a long `c = 2` chain in which `LIMIT-Z` is now proved but
`E-FORCE` stays open at the remainder and `c >= 3` is not started. `O4` has
the `H_R1` slice and the guard half but no decoder for its three remainder
pieces; its recent packets are on an orthogonal conjecture. `O5` has many
positive slices but the universal vote bound on `RES'''` is unproved and
every route is capped. `O7` is the highest-leverage item; every fixed-order
check is obstructed, and the box criterion at the two-run pair is proved on
`[4,464] u [466,600]`, false at `465`, and open outside. The shortest
credible route is `O7` first (rank 1-2), with `O1`'s pair-balanced arm as the
best parallel bet; the main risk is that `O7`'s fixed-check formulation is
false and the per-regime soundness proofs must be done leaf by leaf.

**Epistemic class.** Reconciliation of audited notes plus JUDGEMENTS about
distance and ranking. The leaf statuses are imported from the gap map and its
cited notes/reviews (PROVED-AUDITED or OPEN as marked); the ranking and the
"how far" assessments are judgements, not claims. No new estimator, no lower
bound, no Lean.

**Assumptions.** The scope lock; exactly `epsilon = 1/20`; the gap map's
labels as of `origin/optimal-noisy` at this branch's base; the repaired forms
of the cited reviews; `t >= 3`.

**Evidence.** The notes and reviews of the table in Section 0, the gap map
Sections 1-5, composition3 with its audit, shared-verify-composition, and
`verify_506_m2_route.py` (mechanical citation and exact-arithmetic checks
only).

**Failed approaches.** Treating a leaf's long chain of partial lemmas as
progress toward the leaf (O3's `c = 2` chain, O4's `(Info-Upper)` chain):
both are deep intermediate reductions whose success would not close the
leaf. Treating a method obstruction as a lower bound. Reading the old
Definition 3.1 refutations as statements about the promise interface.
Expecting the tag-0 arm union to become complete by adding arms (refuted by
an explicit pair-balanced truth). Expecting a fixed-order marginal check to
give the shared (P-sound) certificate (blind pairs at every order for
reversal-invariant statistics).

**Recommended next packet.** Rank 1: a `B`-scaled `VERIFY_u` tag beyond
fixed-order marginals, with a two-sided comparison against a computable
reference law at the `C N*` scale in `O(nL)`; test it on the two-run pair and
the Theorem Blind pair. In parallel rank 2: decide the box criterion at the
two-run pair on the remaining range, refutation-leaning.

**Branch and commit.**
`research/506-s50-m2route-20261219`, based on `origin/optimal-noisy`; this
note and `verify_506_m2_route.py` are committed there (signed commit,
`Co-authored-by` per `AGENTS.md`).
