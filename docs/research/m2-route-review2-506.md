# M2 route review II: where the promise composition stands after the first eight packets, and what most shortens the route now (#506, milestone 2)

Status: **research reconciliation and judgement note, no new mathematics.**
Session 50, 2026-12-20, branch `research/506-s50-m2route2-20261220`, based on
`origin/optimal-noisy`. It reads the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), all of
[m2-gap-map-506.md](m2-gap-map-506.md) (Sections 1-5), the composition
[composition3-promise-506.md](composition3-promise-506.md) with Theorem 3.1''
and its audit [composition3-audit-506.md](composition3-audit-506.md), the
newer composition [shared-verify-composition-506.md](shared-verify-composition-506.md),
the first review [m2-route-review-506.md](m2-route-review-506.md) with its
audit [m2-route-review-506-audit.md](m2-route-review-506-audit.md), and the
latest two or three notes and reviews of each open leaf in their repaired
forms. It proves no estimator, no lower bound and no branch, and it changes
no label: every leaf discussed stays **OPEN** and milestone 2 is **NOT
CLAIMED**. It is the second holistic review, not a hunt for small mistakes.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented
reads of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output). No other noise rate is considered anywhere below.

**Labels.** Every statement carries one of: **PROVED-AUDITED** /
**PROVED-UNAUDITED** / **CONDITIONAL** / **OPEN** / **REFUTED** for the
status of a cited note (the label records the audit state of the cited
proof, not my own verification); **COMPUTED** for an exact finite
computation (evidence for its finite instances only); **JUDGEMENT** for my
assessment, which is not a mathematical claim; **SOURCE FACT** for a
definition or goal statement; **RECORD** for a check of what the merged
notes do or do not say. Where a note and its review disagree, I use the
repaired form of the review.

## Plain-words summary

Milestone 2 asks for one reconstruction algorithm at five percent noise
that does not know how long the genome is, or any ceiling on it; that needs
no more than a constant multiple of the best possible number of reads; and
that runs in linear time in the total input. The plan splits the problem by
how the genome length compares with the read length, and by whether a
branch can produce a certificate that one fixed checker accepts.

Where it stands: none of the six remaining pieces is closed. The way the
pieces combine is a valid conditional theorem, and most of the scaffolding
around it is proved and independently checked. The shared-check piece has
lost ground overall: the concrete box criterion it depends on is proved
only on a finite range, is false at one length, and is open outside that
range; a general quantile step it used was refuted. (The first review
already recorded these losses; nothing since has reversed them.) The
near-full band made real structural progress - the whole lag chain for one
case is now reduced to a few remaining inputs - but it still has no general
branch and no soundness proof. The shortest-genome decoder has three
undecoded kinds, and one proposed certificate was refuted at a concrete
length. The middle band still has no working branch at all. The
shortest-genome soundness has many positive special classes but no
universal proof.

The most likely route is still one of two: all five band/slice pieces
proved, or the shared check plus the four "find the right word" halves.
The main risk is that the shared check may not exist in fixed form; then
every band needs its own soundness proof, and the shortest-genome decoder
may need a genuinely new idea - in which case the owner's fallback to the
fastest achievable slower algorithm is the only route. No lower bound
proving that is known.

## 0. The reduction at this base

**SOURCE FACT.** The target `T` is the statement of composition3 §1.3: one
randomized length-blind estimator `A` and an absolute `C` with
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`, in
worst-case `O(nL)` word-RAM work including preprocessing, guards,
confidence decoding and output.

**PROVED-AUDITED (Theorem 3.1'', conditional implication).** If `X1'`,
`X2'`, `X4`, `X5` items 1-4 hold, and `X6'`-`X10'` are promise-certified on
their full home classes with the certificate interface of Definitions P and
V, then `T` holds with an explicit absolute constant. The theorem is
**CONDITIONAL** on the full home classes: a branch proved only on a
subclass leaves truths outside every proved class, and the selector can
mis-decode them silently (Remark 3.3'').

**PROVED-AUDITED (scaffolding).** `X1'` dispatch, `X2'` confidence
conversion, `X3'` selector, `X4` partition and `X5` items 1-4 are proved and
audited (gap map E03-E07). `X5(5) = O8` is open and is used by neither
composition (Proposition 5.1''). `X6'` is proved on its full home class
(E09) and composed. `VERIFY_u` is a fixed `O(nL)` shared verifier (E26) but
is not sound by itself. `O6` `(H_conn)` is closed (E24) and only feeds the
`E_15` part of `X10'`.

**CONDITIONAL (shared-verify composition).** The newer composition proves
the same implication with an explicit `C = 2 x 10^15`, conditional on
`X7'`-`X10'`, the `R2` band below the audited tiers, and the near-periodic
marginal band and total `>= 2` (Theorem 4.6); its audited unconditional part
is `C = 2 x 10^15` on `R4 u W_R1 u H_gamma3` and `C_BL = 3 x 10^14` on
`H_V u H_ACAG^bal` at `B = L`.

**RECORD.** Two figures that circulate in the second-review brief are not
supported by the merged record at this base. First, the maximal-witness
lemma `(MW)` is proved on `[4,600]` **except** `L = 465`, not including it:
item 8 of [x10-o7-btag-506-review.md](x10-o7-btag-506-review.md) confirms
only "`L != 465`" and explicitly narrows any wording saying "465 included";
`465` and `L >= 601` stay OPEN. Second, the merged E43 record has the guard
cost `800008 (nL + 1)` ([lean-506-guard-q41-506.md](lean-506-guard-q41-506.md))
and the kernel-checked preprocessing pass `30 L + 43`
([lean-506-guard-q42-506.md](lean-506-guard-q42-506.md)), but no explicit
total `C` for preprocessing plus guard: q41 and q42 both say the total needs
the assembled `GuardIn20W` bundle. If a newer branch carries a total value,
it is not merged and is not used here.

## 1. The open leaves

Each leaf entry gives: the exact remaining statement; what is proved and
audited; which approaches are recorded as failed or refuted and why;
whether the evidence suggests the leaf statement itself may be false at
this interface, with the exact computation that would decide it; and a
labelled judgement of the distance to closure. `O6` is closed and appears
only through `O4`. `O8 = X5(5)` is not on the critical path and is not a
milestone leaf; it is summarised at the end.

### O1. `X7'` on the general dense-intermediate regime `R3` (E10)

**Exact remaining statement (SOURCE FACT, gap map E10).** For every
`L >= 2` and every `S in H_7 = {S in C_506 : K <= |S| < K4}` with
`B >= |S|`, a length-blind branch `out_7` in worst-case `O(nL)` word-RAM
work, emitting a certificate accepted by the fixed `VERIFY_u`, with
`(P-complete)` at `N_7(B,L,u) <= c_7 N*(B,L,2^-u)` and `(P-sound)` at
`C_{0,7} N*(B,L,2^-u)` for every truth `|S| <= B`. The slice is all
`B >= h`; source proofs are at `L >= 400`; `L < 400` is covered by the
`SHORT` tag 10.

**Proved and audited.**
- **PROVED-AUDITED.** `(P-sound)` of the tag-0 branch for every truth at
  `52500 C_eff`, `C_eff = max(C_Q(Q), C')`, `C' = 1252698796` (chain
  E35-E38). `(P-complete)` at every fixed `Q` on `H7^Q` (E31/E32),
  extended to `H7''^Q` by the span-`p` arm (E33/E34), and by the strip
  (E35), general single-cycle pair (E36) and multi-cycle (E37/E38) arms.
- **PROVED-AUDITED.** The residual after the extended tag-0 branch is exact
  inside `{L >= 400} cap R3`: `lcm(varying) > 127L/128` with no arm
  `(A),(B),(C_Q),(E)`, union `not (D)` with `D > n/4` (x7-residual and
  x7-tail, independently audited).
- **PROVED-AUDITED (2026-12-20).** The latest pair and joint-pattern notes
  add: general-degree balance divisibility (`p' | e_P`, support equality,
  support `<= g`, and `g | N_P` at every pattern); a costed vertex arm at
  degree `L-1` with `(P-sound)` at the unchanged scale and `(P-complete)` on
  `A_{L-1}*`; and an exact joint-pattern covariance whose chain maximum is
  computed in `O(1)` exact operations, giving `V = 3307/3136` (not
  `alpha^2 = 3481/3136`) and a joint arm `(P-sound)` at `52500 C_eff`,
  `(P-complete)` on `J*`.

**Failed or refuted.**
- **PROVED-AUDITED / REFUTED (method).** The monotone-lap certificate is
  `h`-correct only on `(D)+(A)-(E)` (E11). Under the old Definition 3.1 the
  regime is refuted modulo the `R2` existence repair (composition3 §6.1);
  that is an interface obstruction, not a statement about the promise
  interface.
- **PROVED-AUDITED (record correction).** The explicit pair-balanced
  `J = 1` truth `S_401` of the x7-o1-arm note, which was the sharpest
  witness that "every tag-0 guard fails", is in `A3_ann`: the triple arm
  already certifies it. The "every tag-0 guard fails" premise is
  **SUPERSEDED** (x10-o1-pair, audited R-O1P-3). The claim "no pair-balanced
  single-cycle truth lies in `C_506` at `L >= 400`" is **REFUTED** by the
  same truth.
- **OPEN.** `r0 <= L-1` was claimed in the pair note and is **not proved**:
  the audit found the circulation step invalid (a nonzero circulation can
  have zero out-degree everywhere), so `r0 in [4,L]` stands (R-O1P-1).
- **PROVED-AUDITED (method).** Direct per-candidate sparse inversion costs
  `>= (2L-1) n1 L` on the ring family; pruning to `O(1)` candidates before
  inversion is impossible inside the stated class; subset-truncation shared
  evaluators have error above tolerance. Shared-structure exact evaluation
  in `o(n1L)` per candidate is not obstructed.

**Could the leaf itself be false? (JUDGEMENT)** The leaf is an existential
over all `O(nL)` branches, so no finite computation can refute it, and no
general lower bound is known. What can be false are its intermediate
conjectures, and each has an exact decider: a counterexample to the
shared-one exclusion would be a complete pair census at the next open
length (the complete binary universes are done through `B(2,5)`, `L = 6`)
or a full `B(2,k)` vertex universe at larger `k`; a counterexample to length rigidity
would be an equal-`(2,3)` unequal-length simple pair at `L >= 7`; a
counterexample to `r0 = 4` would be a complete search over triple-balanced
truths at larger `(L,q,nmax)`; and a `TB` truth in `C_506` would refute the
product-weight margin route. Nothing suggests the leaf is false; what the
evidence suggests is that the *arm-union* route is not closing.

**How far from closure (JUDGEMENT).** Far. It has the most audited
machinery and the best `(P-sound)` status, and its residual is exact. But
the decisive step is a combinatorial question - how many balance degrees
separate arbitrary words - for which no fixed degree is proved complete,
and part (iv) is untouched. The pair note's own recommended packets are
(a) a high-degree joint arm or `O(nL)` search outside the offset family,
(b) the shared-one exclusion and length rigidity, (c) an explicit `TB`
truth, (d) repair/refute `r0 <= L-1`. I judge it plausible only with a new
structural arm or with (b) proved; even then part (iv) remains.

**Closes M2 if proved?** It closes one of the four remaining branch
obligations; alone it does not close M2.

### O2. `X8'` on the residual middle band `R2_open` (E13)

**Exact remaining statement (SOURCE FACT, gap map E13).** The same
promise-certified-branch statement on
`R2_open = R2 \ (W_band u H_gamma3)`, `R2 = {6L/5 <= h < K}`, with
`(P-complete)`, `(P-sound)` and a certificate, `L >= 400`.

**Proved and audited.**
- **PROVED-AUDITED.** `W_band` is `h`-correct at `L >= 400` (E14);
  `H_gamma3` is covered by the composed selector (E15).
- **PROVED-AUDITED.** `R2_open` is nonempty for every `h in R2` at every
  `L >= 400` (family `A^{h-1}C`, r2-open Theorem 2.2 with repair R3), and
  contains the explicit pair `S`, `T` of r2-mass Theorem 4.2.
- **PROVED-AUDITED (interface obstruction).** No branch whose producer and
  verifier are *sub-read* - the union of inspected positions per read has
  extent at most `L-1` - is promise-certified on a home class containing
  `S` or `T` (r2-open Theorem 3.2, repair R1).
- **PROVED-AUDITED (corrected form).** Every complete-and-sound branch at the pair needs
  `n D_B(q_S,q_T) >= Lambda_u`, i.e. `190`, `333`, `485` total reads at
  `u = 3,4,5` (r2-full Theorem 3.1). The pair's exact structure: the
  `L`-spectra agree on `1197` of `1200` windows, the signed difference is
  `(1/h) R (x) P_v` with `rank R = 2`, `max |R| = 196/225`.
- **PROVED (necessary).** Every certified `m`-full-read branch has
  `m >= 345` at `u = 3` (r2-open Proposition 4.2; not shown tight).
- **PROVED-AUDITED (r2-pos).** The two-point test at the pair needs
  `ceil(2u ln 2/TV^2)` reads, below `3 N*` for every `u >= 3`, so the pair
  does not obstruct `c_8 = 3`; the exact `(L-1)`-profile has `6` unit
  circulations of which exactly two are single-cycle words, `S` and `T`, so
  the exact-oracle marginal-Eulerian interface cannot be correct on both;
  `Psi^sharp` cannot supply `(P-complete)` for `R2` (its `|g| = L` gate
  rejects every `R2` rotation) while it supplies `(P-sound)` at `2^203`.

**Failed or refuted.**
- **PROVED-AUDITED / REFUTED (method).** The score self-check fails as an
  interface (composition3 `(F4)`); on the residual band the fixed-point
  contraction is refuted and its `N*` comparison fails (r2-mass-fp-audit
  §3.2); the mass interface fails for every constant cap (r2-budget); two
  non-search interfaces miss the target (r2-route2); the finite `Clust`
  obstruction is not an obstruction (r2-residual-band-audit). Under
  Definition 3.1 the regime is refuted at `L >= 400` (composition3 §6.1).
- **PROVED (instance).** The exact-window multiplicity kind has per-read
  `KL` bracketed in `(7.30, 7.31) x 10^-12` at `L = 400`, so it needs at
  least `1.1 x 10^11` reads where `880000` suffice for the optimal test: it
  is exponentially suboptimal at the pair (not refuted at `L = 400`; its
  constant ratio there is of order `10^-5`).
- **PROVED-AUDITED with repairs (x10-o2-win).** No computed
  second pair of the A-family refutes the exact-window kind: the smallest
  exact-window `KL` is `3.93335e-16` (`h_T = 1200`, `d = 1`), while the
  refutation threshold shrinks faster (closest pair about `4.05` times its
  threshold); no tag passing the existing pair at `345` reads is
  constructed (needed read-law Chernoff `C >= 1.19808e-3`; the exact-window
  kind has `D_B <= KL/2 < 3.66e-12` and is excluded).

**Could the leaf itself be false? (JUDGEMENT)** Again an existential; no
lower bound is known. The strongest interface-level evidence is negative:
the natural sub-read interface is impossible, and the exact-window kind is
provably far from `N*` at the pair. A computation that would decide a
strengthened form is a different explicit in-class pair with much smaller
Chernoff information, so that the frontier `Lambda_u/D_B` exceeds
`(Upoly)` at `B = h` and the exact-window kind is refuted at `L = 400`; or
the exact Chernoff information of the present pair, deciding whether `345`
reads is enough. That would not refute `X8'`, only a natural certificate
kind.

**How far from closure (JUDGEMENT).** Farthest. There is no positive branch
on `R2_open` at all, the most natural interface is ruled out, and the
full-read frontier is a large necessary read count. It needs a genuinely
new certificate idea; if that needs superlinear time, the owner's fallback
applies. No lower bound proving that is known.

**Closes M2 if proved?** One of the four; see O1.

### O3. `X9'` on the full near-full band `R1` (E16)

**Exact remaining statement (SOURCE FACT, gap map E16).** The
promise-certified-branch statement on `R1 = {L < h < 6L/5}` for the full
class: a length-blind `O(nL)` branch with a certificate, `(P-complete)` at
`c_9 N*` and `(P-sound)` at `C_{0,9} N*`. Currently only `(P-complete)` on
`W_R1` is proved (E17), with no `(P-sound)`. The hard range is `L >= 400`
(at `L < 400` the `SHORT` tag 10 covers `R0`-`R3`).

**Proved and audited.**
- **PROVED-AUDITED.** `(P-complete)` on `W_R1` (E17). The `MARKext`
  structural decoder is `(P-complete)` on `H_mark` at `c_q = 5.25 x 10^14`,
  `O(nL)`, with no `(P-sound)` claimed (x10-o3-reg Proposition 2.1).
- **PROVED-AUDITED.** At `B = L` (the `R0` slice, not `R1` proper): `CHI_u`
  slice `(P-sound)` at `C_0 = 2^203`; `(P-complete)` is conditional on
  `H_SUM`, and `H_SUM`'s exact per-read core `BLOCK-SUM(b,B_0)` is
  equivalent to `BIN-CORR`, i.e. to a linear-time convolution algorithm
  that is not known (EQUIV-BLOCK, audited). The branch-scale approximate
  hypothesis `H_SUM^eta` remains OPEN.
- **PROVED-AUDITED (all-words lag chain, `c = 2`).** `LIMIT-Z` is proved for
  every `q, rho, k`: the common zero set of the limit forms is exactly the
  shift-`gcd` locus (containment x10-o3-limitz, reverse inclusion
  x10-o3-revz, both independently audited). `E-FORCE` is proved at every
  instance where `LIMIT-FORCE(q,rho,k,S0)` holds for some `S0` fitting the
  instance (`M-IND` and `L-IND` are proved, and the reduction is `d`-free);
  `ROT-CLS-(1)` is proved for `q | m`, and for `q ∤ m` with `h < 2d`.
- **PROVED-AUDITED (2026-12-20, x10-o3-sym).** `D = b b^-` in
  `Z[x,x^-1]/(x^m+1)`; the full `D`-system's zero set is exactly
  `locus(g12)` independent of `L`; complement invariance holds; rotation
  closure is **REFUTED** exactly at `q = 6` (it held at `q <= 5`); the
  `k <-> G-k` symmetry at `L = G` reduces to `E => D` at `L = G`.
  `Z-G-LOCUS` and `Z-UNION` remain COMPUTED exact conjectures
  (`1080/1080`, `1780/1780`, `2699/2699`, `4941/4941`).

**Failed or refuted.**
- **PROVED-AUDITED / REFUTED (method).** Length stages are defeated
  deterministically by `S* = A^83 C` at `L = 71`; two abstaining long-read
  branches are refuted as defined; `SOUND_MARK` is refuted as specified
  (the Arc Lemma is false in the bordered case: exact `L >= 400` pair with
  `|S| = 2L != |g|`); `VERIFY_ext*` is refuted at `B = L`; the general span
  statement is refuted (`q = 4, d = 4, G = 21, k = 19` with
  `rank{E_s} = 3 < 4`); both steps of the earlier `C2-ROT` reduction are
  refuted by exact instances.
- **OPEN.** `E-FORCE` at the remainder `G-k in [1,q-1]`, `q ∤ k`; the
  `h >= 2d` case of `ROT-CLS-(1)`; `(S-spectrum)`/`(BAD-FIBRE)` for
  `LAG-FIBRE` at `c = 2`; `c = 3` not started.

**Could the leaf itself be false? (JUDGEMENT)** Existential; no finite
computation refutes an `O(nL)` algorithm class. Intermediate `Z-G-LOCUS`
could be false (a zero of the `E`-system at `L = G` outside `locus(g12)`);
an ideal-membership certificate `cut_g12 in (E_s) + (p_i^2 - p_i)` would
decide it, and the linear span already fails. `E-FORCE` could be false (a
primitive common zero); none is found up to `m <= 50` for all `u` and
`m <= 80` at `rho = 0` (COMPUTED).

**How far from closure (JUDGEMENT).** Far. One audited half exists on
`W_R1`, the rest of `R1reg` has no branch, the `(P-sound)` half is
untouched, and the `c = 2` chain is a long route to one piece of one arm
with `c >= 3` not started. The `h = L` convolution-equivalence part is a
genuine open mathematical problem.

**Closes M2 if proved?** One of the four; see O1.

### O4. `X10'` decoder remainder at `B = L` (E22)

**Exact remaining statement (SOURCE FACT, gap map E22).** An `O(nL)`
slice decoder with a `VERIFY_u` certificate on the three pieces of
x10-decoder §6.2, plus the full `(P-sound)` for `B > L` for the new slice
branches (the guard half for `|S| > L` is E20; the slice half is O5).
Precisely, `H_10 \ VC` is the disjoint union

```
(RES \ H_R1)
u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1))
u (NP1-home \ VC),
```

and each piece needs `(P-complete)` plus a slice certificate.

**Proved and audited.**
- **PROVED-AUDITED.** `H_R1` slice: `(P-complete)` at `c_R1 = 3 x 10^12`
  and slice `(P-sound)` at `C_0 = 3 x 10^12` (E19/E29). `E_15` Euler branch
  with `(H_conn)` (E24/E25; O6 closed). `Psi_long` guard half for
  `|S| > L` (E20). `NP1-home \ VC`: `(P-complete)` by folding
  amplification at `c_q = 3.15 x 10^11`, slice `(P-sound)` open
  (ALIGN/NOBIAS). `WIDE` (tag 15) both halves at `10^18 N*` and
  `2^205`/`2^210`.
- **PROVED-UNAUDITED.** `out_inv16` on the slice `{k* = 15}` (E30): the
  order-16 inversion `I16` is audited PASS, but the repaired note is not
  re-audited.
- **PROVED-AUDITED (2026-12-19/20, decoder-remainder and slice packets).**
  `ADM` on `H_adm(D)` (which strictly contains `WIDE2` for `L >= 2000`):
  `(P-complete)` at `10^13 N*`, slice `(P-sound)` for every length-`L`
  truth, full `(P-sound)` through `Psi_long` at `2^205`/`2^210`, registered
  at tag 21. For `RES \ H_R1`: the excess bound `|C(T)| <= E! 2^E` with
  `E = L - |supp D_9|`, the `E <= 1` class decoded by the `10`-mer front
  end, and an exact collision at `L = 2000`: two primitive words of the
  piece with identical `9`-mer spectra, identical `10`-mer multisets and
  identical labelled pair counts at **every** lag, in distinct rotation
  classes. Hence no method using those data at any set of lags can be
  `(P-complete)` on the piece. Tag 22's interface is fixed and `O(nL)`.
- **PROVED-AUDITED (2026-12-19, law13).** The two-sided `(MI)` holds for
  every `N >= 3`, every pair `0 <= j, j' <= 9` and both bulk laws on the
  `B = L`, `e = L/4` slice (with the exact base range `[3,199]` and the
  analytic range `[200,infinity)`), after
  laws 1-12 capped or refuted the natural certificates. This is a method
  result on a slice: `(Info-Upper)` itself remains a **CONJECTURE**.

**Failed or refuted.**
- **PROVED-AUDITED / REFUTED (method).** The fixed-width `k`-mer spectrum
  cannot determine every primitive truth (Theorem B); the joint 9-mer
  spectrum is obstructed on two open pieces at once (x10-np1); spectrum
  plus pair data is not complete (reflection mates at `L = 15`); the
  `Psi_U` guard route is refuted (E21); the ungated Euler branch and the
  ACAG branch are refuted in full; the all-lag FFT front end is
  `O(nL log L)` under a labelled convolution conjecture (not a lower
  bound).
- **PROVED-AUDITED (2026-12-20, NP1-home tag).** Tag 23's profile check is
  fixed, deterministic, length-blind and `O(nL)`, and acceptance implies
  the exact folding profile; but tag-level soundness is exactly the profile
  rigidity `RIG`, and `RIG` is **REFUTED** at `L = 2000` by an exact pair
  with equal `9`-mer spectra and letter counts in distinct classes (their
  `10`-mer multisets differ). The tag is not certified at the selector
  interface, and a sound tag needs a statistic beyond those.

**Could the leaf itself be false? (JUDGEMENT)** This is the one leaf where
composition3 §7.3 records that a linear-time obstruction is *plausible*:
every currently known `O(nL)` route is blocked by an obstruction or by the
sharp pair front end's `O(nL log L)` cost under a labelled conjecture. No
lower bound is proved. An exact in-class pair with identical read laws is
impossible (audited Theorem R of psound-noncentral shows the longer word is
never in `C_506`). Fixed-order blind in-class pairs exist: order `<= 4` for
every `L >= 32` (Theorem Blind, audited). That shows no fixed-order
marginal check decodes all truths - evidence against a whole method family,
not against the leaf. The exact computation that would decide a stronger
form: an order-`r` blind in-class pair for `r = 5` at general `L`, or a proof
that for every fixed `r` such a pair exists.

**How far from closure (JUDGEMENT).** Far, but with the richest audited
infrastructure: the `H_R1` slice is closed both ways, the guard half is
done, and the Euler branch is closed. What is missing is a decoder for
three pieces, each with a named obstruction, and the full `(P-sound)` for
`B > L`. The `(MI)` chain does not move the leaf. I judge it far, with the
owner's superlinear fallback the most plausible outcome if no new
certificate idea appears.

**Closes M2 if proved?** One of the four; it is the obligation where the
owner's fallback might eventually be needed (composition3 §7.3), though no
lower bound is proved.

### O5. `X10'` slice `(P-sound)` at `B = L` (E23)

**Exact remaining statement (SOURCE FACT, gap map E23).** For every
`S in C_506` with `|S| <= L` (hence `h = L`) and
`n >= C_0 N*(L,L,2^-u)`, a verified output of the `X10'` slice branch is a
rotation of `S` with probability `>= 1 - 2^-u`. The open range is `L >= 400`
(at `L < 400` the `SHORT` tag 10 supplies both halves).

**Proved and audited.**
- **PROVED-AUDITED.** Slice `(P-sound)` on `H^(15)` by the five-branch
  selector at `C_slice = 2.5 x 10^19`; on `H^(16)` by `ANCHOR` Theorem A';
  on `P \ E_16` by the break-rate branch at `C_0 = 1.575 x 10^12`,
  `L >= 2000`; on `H_SM` by Theorem S with `N_q = 32L(u+2)`; on `WIDE` by
  `PAIRWG`.
- **PROVED-AUDITED.** The residual `RES''' = RES'' \ RED_exact` satisfies
  `RES''' subseteq {1/3 < P <= c - 2 z_0(L) + s}` with
  `c = 2 - 2 p_loc + 1/10 = 0.559556659718820...`,
  `p_loc = 0.770221670140...`, `s = sqrt(ln 2/(2L)) <= 0.029435250...`,
  so at `L = 400` it is `{P <= 0.588869560347...}` (res10-res12), and
  `P[N = 0] >= z_0(L) = (1/20)(59/60)^{L-1}` with the no-hit route capped:
  on `RES'''`, `P[N = 0] < z_need = 0.127829288...`, so no no-hit floor can
  empty the band. The box of recorded inequalities is satisfiable (exact
  rational tuple, res14): no combination of the recorded inputs proves
  `RES'''` empty. Exact CRT searches over many three-word families find no
  `RES'''` member and no above-gate word with `Psi <= s`.

**Failed or refuted.**
- **PROVED-AUDITED / REFUTED (method).** The score self-check; the shared
  `STRUCT` tag alone accepts every spectrum-consistent word, so `VERIFY_u`
  is not sound by itself; the `ANCHOR` vote lemma's FKG step is unproved
  (an FKG-free bound recovers it at `L >= 400`) and the `6 x 10^8 N*`
  claim was rejected; the displayed sufficient condition
  `sum_{d in bad(r)} r_d <= 1/20` is refuted exactly at `A^{399}C` and
  `A^{398}CG`; the gate hypothesis `P <= 1/3` is not proved for any class
  member, so the conditional gate theorem does not advance O5; the tree
  floor is too small; the no-hit route is capped.

**Could the leaf itself be false? (JUDGEMENT)** An existential over
branches with a fixed verifier: no finite computation refutes it. The
intermediate `RES''' = empty` could be false; the exact decider is a word
with `P > 1/3` and `Psi <= s`, searched exactly (no member found on the
scanned families; the margin crosses zero only below the gate, `P ~ 0.26`).
If `RES'''` were nonempty the vote route would fail; the leaf would not.
No wrong accepted output is known.

**How far from closure (JUDGEMENT).** Moderate-to-far. Many positive slices
exist and the residual is exactly defined, but the universal statement on
`RES'` has resisted fourteen packets, and every route to it is capped or
obstructed. I judge it moderate: closer than O2/O3/O4 in the sense that the
remaining class is explicit and small-margin, but with no proof route for
`Psi > s` on the band.

**Closes M2 if proved?** It is needed for `X10'`; alone it does not close
M2.

### O7. Shared `(P-sound)` certificate self-check (E27)

**Exact remaining statement (SOURCE FACT, gap map E27).** One fixed
`O(nL)` certificate self-check with a proved `B`-scaled separation lemma
(for example spectrum-count goodness-of-fit at the candidate length, or a
two-sided comparison against a computable reference law), which would make
the `(P-sound)` half of every scheduled branch true at once, and would
dispose of `(O3)` and `|g| <= B`.

**Proved and audited.**
- **PROVED-AUDITED.** `Psi^sharp_u` (header `|g| = L` plus the
  spectrum-rigidity check `V_{u+2}`) is deterministic, length-blind,
  `O(nL)` worst case, `(O3)`-free, and `(P-sound)` at `C_0 = 2^203`
  (`2^206` for general `delta`) for every truth `|S| <= B` and every
  read-dependent wrong candidate; it is complete only on the rigid `B = L`
  `R1` slice.
- **PROVED-AUDITED.** Width-`k` support checks are complete for every truth
  with `h <= U` and sound under explicit noncentrality conditions, but
  uniform `C N*` noncentrality is refuted for the width-`L` studentised and
  noiseless checks on explicit families.
- **PROVED-AUDITED (2026-12-19/20, `MW` and `(6.1)` at the two-run pair).**
  `(MW)` is proved at `n_L` for every `L in [4,600]` except `465`, and at
  `[601,640]` and `L = 5000` (not at `465`; not for `L >= 601` generally).
  `(6.1)` is proved on `[4,464] u [466,600]`, **REFUTED** at `L = 465`, and
  **OPEN** for `L >= 601` and in the dense regime. The dense Berry-Esseen
  certificate fails at all seven checked `L` in `[40000,46000]`.
- **PROVED-AUDITED (with the R-O7Q-2 caveat).** `(H-cov)` in its universal
  form is **REFUTED** for every `L >= 20000` (Theorem HC:
  `lambda_min(M_g/eta_L^2) <= (103/100) T_L <= (103/100) exp(-L/1000) <
  1/(24L)`), verified finite at `L = 4..10` and undecided on `11..19999`.
  The caveat: the trace step for middle windows with `d > 3` is not covered
  by an audited import, only empirically supported; the audit accepts the
  conclusion with that repair.
- **PROVED-AUDITED (audit) and REFUTED (statement).** Theorem Q
  (`E[Psi_Z(|Z-Z'|)] < 3/8` implies a negative decision) is **false as a
  general statement**: its marginal step is invalid (x10-o7-tq). At the
  two-run pair it stays OPEN.
- **PROVED-AUDITED.** Fixed-order marginal checks are blind on in-class
  pairs: order `<= 2` and `<= 3` exact pairs, order `<= 4` for every
  `L >= 32` (Theorem Blind), and for shapes closed under reflection the
  blindness holds at every order for reversal-invariant statistics.
- **PROVED-AUDITED (2026-12-20, btag leaf audit).** The O7 leaf audit passes
  with repairs. It confirms the two-run shift identities, the signed
  spectral identity, the mean structure and the shift scan, and records:
  Lemma W restricted to the support projection is stated exactly and is not
  proved; no "Lemma SEP" is claimed anywhere in the leaf notes at this
  scope; `(MW)` holds only as `L != 465`; O7 stays OPEN.

**Failed or refuted.**
- **PROVED-AUDITED / REFUTED (method).** The score self-check; product-of-
  marginals comparison; Hellinger/TV from Hellinger; single-coordinate
  Bernstein/Chernoff at large `L`; projection plus union bound; the
  band/min-statistic shortcut; the two-coordinate reduction as a decision
  procedure; the circulant symbol reduction for `M_g` (withdrawn); the
  Markov containment step of Theorem P (withdrawn); the mean-shift
  `mu`-window route; the box comparison at the pair.

**Could the leaf itself be false? (JUDGEMENT)** Possibly. The leaf asserts
the existence of one fixed check. The evidence is that every fixed-order
check is blind on some in-class pair, and for reversal-invariant statistics
at every order. If the order must grow with `L`, a fixed check with
`O(nL)` shapes may not exist. The exact computation that would decide a
strengthened form: an order-`r` blind in-class pair for `r = 5` at general
`L` (currently open), or a proof that for every fixed `r` such a pair exists
(which would refute the whole fixed-order family). For the box criterion,
deciding `(6.1)` at the two-run pair on `L >= 601` would settle the only
concretely pinned instance.

**How far from closure (JUDGEMENT).** Highest leverage, far in general. A
proof would remove the `(P-sound)` halves of O1-O5 in one stroke, but the
only broad positive is `Psi^sharp`'s soundness at `2^203`, incomplete
outside the rigid `B = L` slice. The recent chain works on one pair, and
even there the box route fails at `465` and in the dense regime. I judge it
far, with a real chance that the fixed-check formulation itself is false
(in which case the honest outcome is per-regime soundness, i.e. back to
O1-O5).

**Closes M2 if proved?** It would discharge the `(P-sound)` halves of
O1-O5 at once, but each branch still needs its `(P-complete)` half; it does
not by itself close M2.

### E43. `Psi_U` worst-case `O(nL)` runtime in a cost model (M3)

**Exact remaining statement (SOURCE FACT, gap map E43).** A worst-case
`O(nL)` word-RAM cost theorem for the whole guard assembly `Psi_U`,
covering preprocessing and output in the explicit cost model.

**Proved and audited.**
- **PROVED-AUDITED (kernel-checked Lean plus q42 audit).** The guard
  program's own cost is `K <= 800008 (nL + 1)` and the composition
  `e43_after_pre_runs` adds a preprocessing prefix's cost `Kpre`
  ([lean-506-guard-q41-506.md](lean-506-guard-q41-506.md)).
- **PROVED-AUDITED (2026-12-20, q42).** The preprocessing pass
  `preCodeW n L` runs a real genome pass in `30 L + 43` steps:
  `preSetupW_runs` 35, the copy loop `copyLoop_runs = 14 (L-k) + 1`,
  `preCopy_step` 13, and the counting loop `innerCode_runs = 16 L + 1`.
  It leaves the genome copy at `gBase`, the count table at `cb`, and
  changes nothing outside `[gBase, gBase+L)` and `[cb, cb+4)`.

**Failed or refuted.**
- **OPEN.** The letter accumulators, the `(Q)` table and the scratch
  constants are still prepared inputs; the `GuardIn20W` bundle is not
  assembled after the pass; hence the E43 theorem covering preprocessing and
  output is not proved. The earlier q39-q41 attempts failed to build the
  derived tables in-program; q42 builds two of them.

**Could the statement be false? (JUDGEMENT)** It is a runtime claim in a
cost model, not a mathematical truth about noise. The guard's own bound is
already `O(nL)`, and the preprocessing pass is linear too, so nothing in the
record suggests the target is unattainable; what is missing is the
assembly and the remaining table constructions. No counterexample exists.

**How far from closure (JUDGEMENT).** Closer than any M2 leaf: one
field-by-field assembly lemma `GuardIn20W.of_tables` from the frame of
`preCodeW_runs`, then `e43_after_pre_runs` with `pre := preCodeW`, then the
accumulators, `(Q)` and the scratch constants (including the `56^(L-1)`
exponentiation loop). It serves milestone 3 only, not the M2 route.

### O8. `X5(5)` uniform `B > L` upper bound (E08)

**Exact remaining statement (SOURCE FACT).** `N*(B,L,delta) <= C B^4 t/L`
uniformly in `B > L`. **OPEN**, not on the critical path: Theorem 3.1''
uses only items 1-4 (Proposition 5.1''). **PROVED-AUDITED** context: a
polynomial upper bound `N* <= 4 B^4 (B+u)` and the `X5(3)` sandwich.

## 2. The dependency picture

### 2.1 The only two admitted combinations

**PROVED-AUDITED bookkeeping (gap map Summary; the tree supports no
other combination).**

| Combination | Leaves needed | What each supplies | What is left |
|---|---|---|---|
| **A** | `O1`, `O2`, `O3`, `O4`, `O5` | both halves and the certificate of each branch on its full home class | each leaf's exact remaining statement of §1. `X6'` is proved, `X1'`-`X5(1-4)` are proved, Theorem 3.1'' gives `T`. `O6` only helps `E_15`; `O8` is not needed |
| **B** | `O7` plus the `(P-complete)` halves of `O1`, `O2`, `O3`, `O4` | `O7` supplies the `(P-sound)` half of every branch, hence also `O5`; `O1`-`O4` supply `(P-complete)` on their home classes | `O7` itself; the `(P-complete)` halves of `O1`-`O4` (for `O4`: the three decoder pieces, the guard half being done; for `O2`: on `R2_open`; for `O3`: on `R1`; for `O1`: on `H_7`) |

**CONDITIONAL.** Both are conditional: neither combination is proved. If
`O7` is proved, `O5` disappears and `O4` loses its slice-soundness clause.
If `O7` is not proved, combination A is the only route, and it needs all
five leaves in full.

### 2.2 What changed in the picture since the first review

**JUDGEMENT, with the facts of §1.** The leaf set is unchanged. The balance
of difficulty moved slightly:

- towards A for the `(P-sound)` side, because `O7`'s fixed-check
  formulation accumulated exact obstructions (blind pairs at every fixed
  order for reversal-invariant statistics; `(H-cov)` refuted in the range
  where it is used; Theorem Q false in general), while `O5` accumulated
  positive slices and an exact residual;
- towards nothing for the `(P-complete)` side: `O2` still has no branch on
  `R2_open`, `O3` has only `W_R1`, `O1` has an exact residual but no fixed
  degree proved complete, and `O4` still has three undecoded pieces;
- `O4`'s `(MI)` chain is now a completed *method* story on one slice, not a
  decoder: it should not be ranked as if it were progress on E22.

### 2.3 Would a different top-level decomposition remove a leaf?

**JUDGEMENT (re-checked against the new notes).** No. The five home classes
`R0`-`R4` are forced by the dispatch thresholds, but the *branch* split is
a design choice. Merging adjacent regimes into one promise-certified branch
would shrink the leaf set (composition3 §7.1 says exactly this), but no
branch covers two regimes today. The new positives are subclasses, not
regimes: `H_adm(D)`, `WIDE2`, `H^(16)`, `H_SM`, `W_R1`, `H_gamma3` all sit
inside one home class. Changing which half each leaf supplies would merge
`O4` and `O5` into one leaf only if one branch proved both; `WIDE` does on a
thin class, but nothing else. Using `O8` or cross-length `(US)` removes no
leaf, since Theorem 3.1'' uses neither. A different verifier is an interface
parameter, and the only proposed generic choice is `O7`. Inside the scope
lock, no reorganization removes a leaf without proving something at least
as hard as a leaf; `O7` is the one structural shortcut and it is already in
the tree.

## 3. Ranked next packets

### 3.1 What the first ranking produced

**PROVED-AUDITED / COMPUTED / RECORD, as cited in §1.** The first review
([m2-route-review-506.md](m2-route-review-506.md), audited with repairs
R-M2R-1-R-M2R-5) ranked eight packets. Every rank has had at least one
packet in the 2026-12-19/20 round, several with audits and merges:

| First rank | Packet(s) served in this round (some were already read by the first review) | What was achieved | Where it leaves the ranking |
|---|---|---|---|
| 1. `O7`: `B`-scaled tag beyond fixed-order marginals | o7 btag leaf audit; be/mw/dense moment chain | No new tag is proved. The audit confirms `Psi^sharp` is the only broad positive and that Lemma W restricted to the support projection is not proved; no Lemma SEP is claimed at this scope. `(MW)` is `[4,600] \ {465}` | Stays the top question, but the next step is now to decide whether *any* fixed order can work |
| 2. `O7`: box criterion at the two-run pair | quant, tq, qpair, m1, dense | `(H-cov)` refuted for `L >= 20000`; Theorem Q refuted in general (marginal step); pair form still open at `[40000,46000]`; dense certificate fails at seven `L`; `(MW)` proved on `[4,600] \ {465}`, `[601,640]`, `5000` | Remains high, but only the exact `(M0)` at `L >= 601` or a new pair can decide it |
| 3. `O1`: arm for pair-balanced single-cycle truths | x10-o1-pair + audit; x10-o1-jp + audit | `S_401` is already in `A3_ann`, so the old arm-union witness is superseded; general-degree divisibility; costed vertex arm; joint-pattern arm. `r0 <= L-1` not proved; `TB` remains | The specific target is settled; the next O1 packet is exactly `TB` |
| 4. `O4`: decoder for `RES \ H_R1` | x10-o4-slice + audit | Excess bound `E! 2^E`; `E <= 1` class decoded; exact collision at every lag for 9-mer/10-mer/pair data; tag 22 interface | Still rank-worthy; the next step is now a non-pair separating family |
| 5. `O5`: far-singleton subclass of `RES'''` | res12, res13, res14 + audits | Covering sharpened to `0.588869560347`; no-hit route capped; constraint box proved satisfiable; no `RES'''` member found; far-singleton `Psi_0 > s` still undecided | Drops slightly: no route to `Psi > s` emerged |
| 6. `O3`: `Z-G-LOCUS` by ideal membership, then symmetry | zglocus + audit; sym + audit; the LIMIT-Z chain | Ideal membership is exactly the zero-set conjecture; `rho = 0` proved; full `D`-system zero set `= locus(g12)`; rotation closure refuted at `q = 6`; symmetry at `L = G` reduces to `E => D`. `Z-G-LOCUS` still a conjecture | Holds: the next step is `E => D` at `L = G`, or the `E-FORCE` remainder |
| 7. `O2`: refute the exact-window kind by a second pair | x10-o2-win + audit | Neither goal decided: no computed pair refutes the kind (smallest `KL = 3.93335e-16`, threshold shrinks faster), no `345`-read tag. `O2` stays OPEN | Stays last: `O2` remains the least reachable leaf |
| 8. `O4`: `NP1-home \ VC` certificate | x10-o4-np1 + audit | Tag 23 profile tag is `O(nL)`; tag-level soundness is exactly `RIG`, and `RIG` is refuted at `L = 2000` | This route failed; a higher-order statistic is needed |
| 9 (option). Route freeze of the `(Info-Upper)` and `c = 2` chains | not taken | Both chains continued: `(MI)` completed on the slice; the `c = 2` chain reached the `E-FORCE` remainder | A partial freeze of the `(MI)` chain is still sensible |

**RECORD.** No merged note contains a separate BTAG packet: the only BTAG item is the O7 leaf audit above. If a BTAG note exists on another branch, it is not merged at this base and is not used.

### 3.2 The new ranking

The ranking is a **JUDGEMENT**, using: whether the next step is a named
statement rather than a missing interface; how many leaves a success
shortens; and whether a negative outcome would retire a long chain. Each
packet is one paragraph.

**1. `O7`: fixed-order blindness at every order (refutation-leaning).**
Prove that for every fixed `r` there are `L` and a same-length in-class pair
`S, g` with identical normalised order-`<= r` profiles, extending the
lemmaw-select construction (prime `h` in `(2^{L-2},2^{L-1})`, distinct
`(L-1)`-windows) from `r = 4` to general `r`. It serves `O7`. It ranks
first because it is the cheapest decisive statement about the
highest-leverage leaf: the first rank-1 packet confirmed that no
fixed-order tag is proved, so the next useful information is whether any
fixed order can work at all. A success retires the whole fixed-order
family (not `O7`); a failure at `r = 5` is positive evidence for an
order-5 tag and should be recorded as such.

**2. `O3`: close the short-end remainder of `E-FORCE`.** For
`G-k in [1,q-1]` and `q ∤ k`, prove that the `E`-system forces the
shift-`gcd` locus (or prove the `k <-> G-k` symmetry of its zero set), making
`E-FORCE` unconditional for every non-orbit `k`, hence `ROT-CLS-(1)` for
every `h` in the `c = 2` all-words case by `EFORCE-ROTCLS`. It serves `O3`.
It ranks second because it is the last explicit gap in a chain that is
otherwise proved and audited (`LIMIT-Z` both inclusions, `M-IND`, `L-IND`,
the `d`-free reduction), and it would convert a large block of conditional
O3 progress into an unconditional `c = 2` result. It does not close `O3`:
`c >= 3` is not started and `LAG-FIBRE` still needs `(S-spectrum)` and
`(BAD-FIBRE)`.

**3. `O1`: decide `TB`.** Prove that some product weight separates every
triple-balanced truth (`J* = TB`), or exhibit a `TB` truth in `C_506`. The
first would complete the `J = 1` clause on the product-weight arm; the
second would refute the margin route and force a non-marginal method. It
serves `O1`. It ranks third because after the pair packet `TB` is exactly
the remaining `J = 1` gap, both outcomes are decisive, and the quest is
well posed (`r0 in [4,L]`; no `TB` truth is known or excluded). The
recommended companions are a complete pair census at the next open length
for the shared-one exclusion and a length-rigidity search, which together
would empty the two-petal part of `TB`.

**4. `O4`: a separating family beyond pair statistics on `RES \ H_R1`.**
On the exact collision pair of x10-o4-slice (identical 9-mer spectra,
10-mer multisets and all labelled pair counts), find an `O(1)` family of
higher-order tests with exact `O(nL)` estimation cost that separates it, or
prove that a stated class cannot separate it. It serves `O4`. It ranks
fourth because the first rank-4 packet was served and produced the
collision, so the next step is now exact; a success would be the first
decoder of a remainder piece, and a failure would name the obstruction
precisely.

**5. `O7`: decide `(M0)` at the two-run pair for `L >= 601`
(refutation-leaning).** Decide `u_g(7/8) < v_S(1/8)` for `L >= 601` (at the
pair's inert upper side `(M0)` is equivalent to `(6.1)` being false),
preferably by certifying it with a multi-coordinate orthant lower bound
(which would prove `(6.1)` false and retire the pair), or by refuting it
with a joint anti-concentration input beyond the refuted `(H-cov)`. It serves `O7`. It
ranks fifth because the evidence points to false (sparse-regime heuristics,
`(H-cov)` refuted, Theorem Q false in general), and a refutation would end a
long chain; but it decides only one pair, so it is below the general
blindness question.

**6. `O5`: `Psi_0 > s` on the far-singleton subclass.** There `T_exact = 0`
and `Psi = Psi_0`, so the problem is the single exact inequality. Prove it
by a structural lower bound on the good mass, or exhibit a counterexample by
an exact CRT trace. It serves `O5`. It ranks sixth because res14 proved that
the recorded box is satisfiable, so only a new input can close the band, and
far-singleton is the simplest place where the universal statement reduces
to one inequality. It adds a subclass, not the leaf.

**7. `O3`: `E => D` at `L = G`.** Prove that every zero of the `E`-system at
`L = G` is a zero of the full `D`-system, using the positivity of
`|b(omega)|^2` (a cone argument) or the `q`-periodicity at the boundary.
This upgrades `Z-G-LOCUS` at `L = G` from COMPUTED to PROVED and gives the
`k <-> G-k` symmetry there (Corollary SYM-RED). It serves `O3`. It ranks
seventh because it is a concrete algebraic certificate on an exactly
defined object and the only named missing step between the audited `D-ZERO`
and the `Z-G-LOCUS` conjecture, but it is one piece of one arm.

**8. `O4`: compose `ADM` (tag 21) and audit its slice `(P-sound)`.**
Register the audited `ADM` branch in the selector and prove the slice
`(P-sound)` at `B = L` for all length-`L` truths (the general `H_10` clause
stays open, R-O4SL-3), or find the exact obstruction; it enlarges the
decoded set at `R0` and tests the selector interface. It serves `O4`. It
ranks eighth because it is a concrete integration step with audited input,
but the leaf still needs the other pieces and `B > L`.

**9. `O2`: exact Chernoff information of the pair.** Compute the read-law
Chernoff information `C` exactly (or bracket it enough to decide whether
`345` reads suffice), deciding whether the exact-window kind is refuted at
`L = 400` or whether a `345`-read tag is possible. It serves `O2`. It ranks
ninth because `O2` is the least reachable leaf; a cheap exact computation is
the only decisive move available, but it only narrows a kind.

**10. `E43` (M3): assemble `GuardIn20W`.** Prove `GuardIn20W.of_tables`
field by field from the frame of `preCodeW_runs`, apply
`e43_after_pre_runs` with `pre := preCodeW`, then build the accumulators,
the `(Q)` table and the scratch constants (including the `56^(L-1)`
exponentiation loop), obtaining the explicit total `C`. It serves `E43`
(milestone 3). It ranks tenth because it is the most concrete remaining
formalization and likely close, but it does not shorten the M2 route.

## 4. Ledger

**Question.** At exactly `epsilon = 1/20` and under the #506 scope lock,
after the first route review's ranks 1-8 have each been served, what is the
exact remaining content of O1, O2, O3, O4, O5, O7 (and E43 for M3), which
combinations of leaves close M2, and what most shortens the route now?

**Result.** No leaf is closed and M2 is not complete. The only combinations
are A (`O1`-`O5` all proved) and B (`O7` plus the `(P-complete)` halves of
`O1`-`O4`), both CONDITIONAL. Since the first review: `O7`'s fixed-check
formulation lost ground (`(H-cov)` refuted for `L >= 20000`, Theorem Q false
in general, the box criterion decided only on `[4,464] u [466,600]` and
false at `465`, `(MW)` proved on `[4,600]` except `465`, dense certificate
failing); `O3` proved `LIMIT-Z` and the `D`-system symmetry facts while
`E-FORCE` remains at the short-end remainder; `O1` corrected its
pair-balanced record and added audited arms while `TB` remains; `O4`
completed the `(MI)` slice story and refuted `RIG` at `L = 2000` while its
three decoder pieces remain; `O5` sharpened its covering, capped the
no-hit route and proved its constraint box satisfiable while the universal
statement remains open; `O2` decided neither of its two goals; `E43` built
the genome/count pass in `30 L + 43` steps but has no assembled guard
bundle or total cost. The most shortening next packets are (1) general
fixed-order blindness for `O7`, (2) the `E-FORCE` short-end remainder for
`O3`, (3) deciding `TB` for `O1`, and (4) a beyond-pair separating family for
`O4`.

**Epistemic class.** Reconciliation of audited notes plus JUDGEMENTS about
distance and ranking. The leaf statuses are imported from the gap map and
its cited notes/reviews (PROVED-AUDITED or OPEN as marked); the ranking and
the "how far" assessments are judgements, not claims. No new estimator, no
lower bound, no Lean.

**Assumptions.** The scope lock; exactly `epsilon = 1/20`; the gap map's
labels as of `origin/optimal-noisy` at this branch's base; the repaired
forms of the cited reviews; `t >= 3`.

**Evidence.** The notes and reviews cited in §1 and the table of §3.1; the
gap map Sections 1-5; composition3 with its audit;
shared-verify-composition; the first review and its audit; and
`verify_506_m2_route2.py` (mechanical citation and exact-arithmetic checks
only).

**Failed approaches.** Treating a long partial chain as progress toward a
leaf (`O3`'s `c = 2` chain, `O4`'s `(MI)` chain): both are deep intermediate
reductions whose success would not close the leaf. Treating a method
obstruction as a lower bound. Reading the old Definition 3.1 refutations as
statements about the promise interface. Expecting the tag-0 arm union to
become complete by adding arms: the explicit witness is covered by the
triple arm, and the remaining gap is `TB`. Expecting a fixed-order marginal
check to give the shared `(P-sound)` certificate: blind pairs exist at every
fixed order for reversal-invariant statistics, and at order 4 for every
`L >= 32`. Using `(H-cov)` outside the range where it is verified. Quoting
`(MW)` at `465` or a total E43 constant that the merged record does not
contain.

**Recommended next packet.** Rank 1: general fixed-order blindness for
`O7` (a refutation-leaning packet that decides whether any fixed-order tag
can be the shared self-check), with rank 2 the `E-FORCE` short-end remainder
for `O3` and rank 3 deciding `TB` for `O1` as the best parallel bets.

**Branch and commit.** `research/506-s50-m2route2-20261220`, based on
`origin/optimal-noisy`; this note and `verify_506_m2_route2.py` are
committed there (signed commit, `Co-authored-by` per `AGENTS.md`).
