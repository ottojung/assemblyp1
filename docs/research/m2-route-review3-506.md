# M2 route review 3: reconciliation after the second route review's ranks 1-8 settled (#506, milestone 2)

Status: **research reconciliation and judgement note, no new mathematics.**
Session 50, 2026-12-21, branch `research/506-s50-m2route3-20261221`, based on
`origin/optimal-noisy` at `1a11698e`. It reads the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), all of
[m2-gap-map-506.md](m2-gap-map-506.md) (Sections 1-5, every AUDIT-STATUS
paragraph),
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md),
the first route review [m2-route-review-506.md](m2-route-review-506.md) with
[m2-route-review-506-audit.md](m2-route-review-506-audit.md), the second route
review [m2-route-review2-506.md](m2-route-review2-506.md) with
[m2-route-review2-506-audit.md](m2-route-review2-506-audit.md), the balance note
[x7-balance-506.md](x7-balance-506.md) with
[x7-balance-audit-506.md](x7-balance-audit-506.md), the latest notes and reviews
of each open leaf in their repaired forms (O1: x10-o1-d0, x10-o1-tbdec,
x10-o1-jp, x10-o1-pair, x10-o1-rig, x10-o1-lens, x10-o1-rig2 and their reviews;
O2: x10-o2-win, x10-o2-sup, x10-o2-agg, x10-o2-mid and their reviews; O3:
x10-o3-s0bound, x10-o3-sym and their reviews; O4: x10-o4-ho, x10-o4-law11,
x10-o4-law12, x10-o4-law13 and their reviews; O5: x10-o5-fs, x10-o5-front,
x10-o5-res14 and their reviews; O7: x10-o7-prof, x10-o7-spec, x10-o7-m1,
x10-o7-mw and their reviews; E43: lean-506-guard-q47-review-506.md and the
q41-q48 notes). O8 is off the critical path; it is mentioned only as out of
scope.

**Provenance of two cited notes (RECORD).** Two notes named in the packet
brief are **not merged at this base** (`origin/optimal-noisy` at
`1a11698e`) and are read with that caveat: x10-o1-rig2-506.md on
`research/506-s50-o1rig2-20261220` (PROVED-UNAUDITED) and x10-o5-front-506.md
on `research/506-s50-o5front-20261220`, PROVED-AUDITED with repairs
R-O5FR-1--R-O5FR-5 (its repaired form is on
`research/506-s50-o5frontfix-20261220`). Neither changes a label, and nothing
below rests on them alone.

It proves no estimator, no lower bound and no branch, and it changes no label:
every leaf stays **OPEN**, milestone 2 is **NOT CLAIMED**, E43 stays **OPEN**.
Where a note and its review disagree, the repaired form is used.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).
No other noise rate is considered anywhere below.

**Labels.** Every statement carries one of: **PROVED-AUDITED** /
**PROVED-UNAUDITED** / **CONDITIONAL** / **OPEN** / **REFUTED** for the status
of a cited note (the label records the audit state of the cited proof, not my
own verification); **COMPUTED** for an exact finite computation (evidence for
its finite instances only); **JUDGEMENT** for my assessment, which is not a
mathematical claim; **SOURCE FACT** for a definition or goal statement;
**RECORD** for a check of what the merged notes do or do not say.

Companion finite verifier:
[`verify_506_m2_route3.py`](verify_506_m2_route3.py) (standard library only;
exact integers and `Fraction`s; no floating point in any decision). It pins
every quotation verbatim against the cited file after whitespace normalisation,
asserts the counts of the ranking and dependency tables, makes every block
failure fatal, and carries a real semantic-mutation suite (at least 10,
including statement-level ones). It modifies no file.

## 0. Where the promise composition stands now

**SOURCE FACT (the target).** `T` (composition3 §1.3): one randomized
length-blind estimator `A` and an absolute `C` with
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, in
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output.

**PROVED-AUDITED (Theorem 3.1'', conditional implication).** If `X1'`,
`X2'`, `X4`, `X5` items 1-4 hold, and `X6'`-`X10'` are promise-certified on
their full home classes with the certificate interface of Definitions P and V,
then `T` holds with an explicit absolute constant. `T` is **CONDITIONAL** on
the full home classes.

**PROVED-AUDITED (scaffolding).** `X1'` dispatch, `X2'` confidence conversion,
`X3'` selector, `X4` partition, `X5` items 1-4 (gap map E03-E07). `X5(5) = O8`
is **OPEN** and is used by neither composition (Proposition 5.1''). `X6'` is
proved on its full home class (E09) and composed. `VERIFY_u` is a fixed `O(nL)`
shared verifier (E26) but is not sound by itself. `O6 = (H_conn)` is **CLOSED**
(E24) and only feeds the `E_15` part of `X10'`.

**CONDITIONAL (shared-verify composition).** `C = 2 x 10^15` on
`R4 u W_R1 u H_gamma3` and `C_BL = 3 x 10^14` on `H_V u H_ACAG^bal` at `B = L`
(Theorem 4.4 / Corollary 4.5); the all-truth composition is conditional on
`X7'`-`X10'`, the `R2` band below the audited tiers, and the near-periodic
marginal band, total `>= 2`, `R2` concentration/bias control and full
`(P-sound)` (Theorem 4.6 completed by §5 of its note).

The two admitted combinations (gap map Summary) are unchanged:

| Combination | Leaves needed | What each supplies | What is left |
|---|---|---|---|
| **A** | O1, O2, O3, O4, O5 | both halves + certificate of each branch on its full home class | each leaf's exact remaining statement (§1) |
| **B** | O7 + the `(P-complete)` halves of O1, O2, O3, O4 | O7 supplies `(P-sound)` of every branch (hence O5); O1-O4 supply `(P-complete)` | O7 itself; the `(P-complete)` halves of O1-O4 |

Both are **CONDITIONAL**: neither is proved. If O7 is proved, O5 disappears and
O4 loses its slice-soundness clause. If O7 is not proved, combination A is the
only route and needs all five leaves in full. `O8` appears in neither.

## 1. Plain-words statement per leaf (strongest audited fact + exact missing input)

**RECORD.** This section is one page of plain words. Each entry gives the
strongest audited fact and the exact input still missing. Every leaf discussed
here stays OPEN (O6 is the one closed node, §0); none closes M2 by itself.

### O1. `X7'` on `R3` = `{K <= h < K4}` (E10) — OPEN

**Plain words.** The dense-intermediate band has the most audited machinery of
any leaf and an exact residual, but no complete arm. The tag-0 arm union is not
proved complete: the old "every guard fails" witness `S_401` is now covered by
the triple arm, and the remaining `J = 1` gap is exactly `TB = PB1 \ A3*`
(triple-balanced exactly at `L = 400`), whose existence in `C_506` is open.
Part (iv) (`D > n/4`) is untouched.

**Strongest audited fact (RECORD).** Tag-0 branch `(P-sound)` for every truth at
`52500 C_eff`, `C_eff = max(C_Q(Q), C')`, `C' = 1252698796` (E35-E38 chain,
audited). `(P-complete)` at every fixed `Q` on `H7^Q` (E32; E31 is the
`(P-sound)` entry), extended to `H7''^Q` by the span-`p` arm (E33/E34), the
strip arm (E35), the general single-cycle pair arm (E36), the multi-cycle arm
(E37/E38), the vertex arm at degree `L-1` (x10-o1-pair), and the
joint-pattern arm (x10-o1-jp), both audited. Exact
residual inside `{L >= 400} cap R3`: `lcm(varying) > 127L/128` with no arm
`(A),(B),(C_Q),(E)`, union `not (D)` with `D > n/4` (x7-residual/x7-tail,
audited). Pair-balanced `J=1` witness `S_401` is covered by the triple arm
(x10-o1-pair audit, item 1; `S_401 in A3_ann`); `r0 <= L-1` is **not proved**
(`r0 in [3,L]` stands in general and `[4,L]` for triple-balanced truths,
R-O1P-1 and R-O1JP-4).

**Exact missing input (JUDGEMENT).** A new arm that certifies every
pair-balanced single-cycle truth (i.e. decides `TB = triple-balanced`:
either `J* = TB` or exhibits a `TB` truth in `C_506`), plus a part-(iv)
sparse stage for `D > n/4`. Length rigidity and the shared-one exclusion at
`L >= 5` are open conjectures with exact deciders (complete census at the next
open length). Neither alone closes O1: part (iv) is independent.

### O2. `X8'` on `R2_open` = `R2 \ (W_band u H_gamma3)` (E13) — OPEN

**Plain words.** The middle band has no working branch at all on the residual.
The natural sub-read interface is provably impossible, and the full-read
frontier needs hundreds of reads where fewer should suffice.

**Strongest audited fact (RECORD).** `W_band` is `h`-correct at `L >= 400`
(E14, audited); `H_gamma3` is covered by the composed selector (E15, audited).
`R2_open` is nonempty for every `h in R2` at every `L >= 400` (family
`A^{h-1}C`, r2-open Theorem 2.2 with repair R3, audited) and contains the
explicit pair `S`, `T` of r2-mass Theorem 4.2. The sub-read obstruction
(r2-open Theorem 3.2, repair R1, audited): no branch whose producer and
verifier inspect per read positions whose union has extent at most `L-1` is
promise-certified on a home class containing `S` or `T`. Necessary condition at
the pair (r2-full Theorem 3.1, audited repairs R1-R3): `n D_B(q_S,q_T) >=
Lambda_u`, i.e. `190`, `333`, `485` total reads at `u = 3, 4, 5`. Pair
structure (PROVED-AUDITED): `L`-spectra agree on `1197` of `1200` windows; the
signed difference is `(1/h) R (x) P_v` with `rank R = 2`, `max |R| = 196/225`.

**Exact missing input (JUDGEMENT).** A correct `O(nL)` branch on `R2_open` with
a certificate and `(P-sound)` — none exists on record. This is the farthest
leaf; it needs a genuinely new certificate idea, and if it needs superlinear
time the owner's fallback applies. No lower bound is known.

### O3. `X9'` on `R1` = `{L < h < 6L/5}` (E16) — OPEN

**Plain words.** The near-full band has one audited half (`W_R1`) and a long
conditional `c = 2` lag chain, but no general branch and no soundness proof.

**Strongest audited fact (RECORD).** `(P-complete)` on `W_R1` (E17, audited).
The `MARKext` structural decoder is `(P-complete)` on `H_mark` at
`c_q = 5.25 x 10^14`, `O(nL)`, no `(P-sound)` claimed (x10-o3-reg Proposition
2.1, audited with minor repairs). `LIMIT-Z` is proved for every `q, rho, k`
(x10-o3-limitz/x10-o3-revz, audited). `E-FORCE` is proved in the `S0`-conditioned
form (`M-IND`, `L-IND`, TAIL-CUT, audited); `ROT-CLS-(1)` for `q | m` and for
`q ∤ m` with `h < 2d`; `D = b b^-`, the full `D`-system zero set `= locus(g12)`,
complement invariance; rotation closure refuted at `q = 6` (x10-o3-sym, audited).
`Z-G-LOCUS` and `Z-UNION` remain COMPUTED exact conjectures
(`1080/1080`, `1780/1780`, `2699/2699`, `4941/4941`).

**Exact missing input (JUDGEMENT).** A branch covering all of `R1` (none
exists), a certificate, and `(P-sound)`. The `E-FORCE` short-end remainder
(`G-k in [1,q-1]`, `q ∤ k`) is the last explicit gap in the audited `c = 2`
chain; `c >= 3` is not started. The `h = L` convolution-equivalence
(`BLOCK-SUM` <=> `BIN-CORR`) is a genuine open mathematical problem.

### O4. `X10'` decoder remainder at `B = L` (E22) — OPEN

**Plain words.** The shortest-genome decoder has three undecoded pieces, each
with a named obstruction. The `H_R1` slice and the guard half are done; the
Euler branch is closed. A located-vote decoder was refuted at a concrete
length (`PAIRWG` covers only `WIDE`, a thin class).

**Strongest audited fact (RECORD).** `H_R1` slice: `(P-complete)` at
`c_R1 = 3 x 10^12` and slice `(P-sound)` at `C_0 = 3 x 10^12` (E19/E29,
audited). `E_15` Euler branch with `(H_conn)` closed (E24/E25, O6 closed).
`Psi_long` guard half for `|S| > L` done (E20, audited; `h >= 2L` plus
Theorem SG-2L for `L < |S| < 2L`). `NP1-home \ VC`: `(P-complete)` by folding
amplification at `c_q = 3.15 x 10^11`; the branch-level slice `(P-sound)` at
`C_0 = 1.575 x 10^12` uses neither `(ALIGN)` nor `(NOBIAS)`, but the tag-level
certificate is exactly `RIG`, **REFUTED** at `L = 2000`.
`WIDE` (tag 15) both halves at `10^18 N*` and `2^205`/`2^210` (audited).
`ADM` at tag 21 `(P-complete)` at `10^13 N*`, slice `(P-sound)` for every
length-`L` truth, full `(P-sound)` through `Psi_long` at `2^205`/`2^210`.
Exact collision at `L = 2000`: two primitive words of `RES \ H_R1` with
identical 9-mer spectra, 10-mer multisets and all labelled pair counts at every
lag, in distinct rotation classes (x10-o4-slice, audited) — no method using
those data can be `(P-complete)` on that piece. Tag 22 interface fixed and
`O(nL)`.

**Exact missing input (JUDGEMENT).** Decoders for three pieces:
`(RES \ H_R1)`, `((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1))`, and
`(NP1-home \ VC)` slice certificate; plus full `(P-sound)` for `B > L`. The
natural separating statistic is higher-order (order >= 4 / non-pair), since
order <= 4 blind pairs exist for every `L >= 32` (Theorem Blind, audited).

### O5. `X10'` slice `(P-sound)` at `B = L` (E23) — OPEN

**Plain words.** Shortest-genome soundness has many positive special classes
(H^(15), H^(16), P\E_16, H_SM for completeness, WIDE) but no universal proof.
The residual `RES'''` is exactly boxed, every route is capped or obstructed,
and `Psi > s` on the band is unproved.

**Strongest audited fact (RECORD).** Slice `(P-sound)` on `H^(15)` at
`C_slice = 2.5 x 10^19`; on `H^(16)` by `ANCHOR` Theorem A'; on `P \ E_16` by
the break-rate branch at `C_0 = 1.575 x 10^12`, `L >= 2000`; on `WIDE` by
`PAIRWG` (all audited). (Theorem S gives `(P-complete)` on `H_SM` at
`N_q = 32L(u+2)`, not a slice `(P-sound)`, x10-shiftmass.)
Residual (res10-res14, audited): `RES''' <= {1/3 < P <= c - 2 z_0(L) + s}`
with `c = 2 - 2 p_loc + 1/10`, `s = sqrt(ln 2/(2L))`, at `L = 400`
`c - 2 z_0 + s <= 0.588869560347`; `P[N=0] >= z_0(L) = (1/20)(59/60)^(L-1)`
with the no-hit route capped (`P[N=0] < z_need = 0.127829288...` on `RES'''`);
the exact constraint box (res14) is satisfiable, so no combination of recorded
inputs proves `RES'''` empty. Far-singleton: `RES''' = {P > 1/3, Psi_0 <= s}`
(res8 Theorem 3.2, audited), `Psi_0 > s` undecided; the frontier note
x10-o5-front-506.md brackets `ACA_b` at `b = 136/140` (`Psi_0 = +0.050325`
above the gate, `+0.041933` below it but `> s`), PROVED-AUDITED with
R-O5FR-1--R-O5FR-5 but not merged at this base.

**Exact missing input (JUDGEMENT).** A `P_0` lower bound above
`(P + 1/10 + s)/2 - T_exact` on `{1/3 < P <= c + s} cap RES'`, or `Psi_0 > s`
on the far-singleton subclass by a structural lower bound on the good mass, or
a counterexample by exact CRT trace. The universal vote bound on `RES'` stays
open.

### O7. Shared `(P-sound)` certificate self-check (E27) — OPEN

**Plain words.** The shared check is the highest-leverage item: one proof would
discharge the remaining `(P-sound)` halves of O2-O5 at once (O1's is already
proved). But every fixed-order check is blind on some in-class pair, at every
order for reversal-invariant statistics, and the box criterion it depends on is
proved only on a finite range, false at one length, and open outside.

**Strongest audited fact (RECORD).** `Psi^sharp_u` (saturated header
`|g| = L`, `spectrum-rigidity` `V_{u+2}` and `Psi_long_{u+2}`): deterministic,
length-blind, `O(nL)`, `(O3)`-free, `(P-sound)` at `C_0 = 2^203` (`2^206` for
general `delta`) for every truth `|S| <= B` and every read-dependent wrong
candidate; complete only on the rigid `B = L` R1 slice (audited). Width-`k`
support checks complete for every truth with `h <= U` but uniformly noncentral
at `C N*` is refuted for the width-`L` studentised and noisy
support-restricted checks on explicit families (audited).
`(MW)` proved on `[4,600] \ {465}`, `[601,640]`, `L = 5000`; `(6.1)` proved on
`[4,464] u [466,600]` (596 values), **REFUTED** at `L = 465`, OPEN for `L >= 601` and the
dense regime (x10-o7-be audit R-O7BE-1--R-O7BE-4; x10-o7-qpair). `(H-cov)`
refuted for `L >= 20000` (Theorem HC); Theorem Q false in general, open at the
pair (x10-o7-tq). Fixed-order blind pairs: order `<= 2` and `<= 3` exact
pairs, order `<= 4` for every `L >= 32` (Theorem Blind, audited), generalised
to every fixed order by Theorem FO-R (`R = floor(L/8)` at every `L >= 128`,
hence every fixed `r` at every `L >= max(128, 8r)`; x10-o7-blind, audited with
R-O7BL-1--R-O7BL-3), and for
reflection-closed shapes at every order for reversal-invariant statistics
(Theorem R/Corollary R1).

**Exact missing input (JUDGEMENT).** A `VERIFY_u` tag beyond fixed-order
marginals with a two-sided `B`-scaled separation against a computable
reference law at `C N*` in `O(nL)`; the aggregated-spectrum question at the
FO-R pair is the next exact step (see rank 1). `(O3)` and `|g| <= B` must be
disposed of.

### E43. `Psi_U` worst-case `O(nL)` runtime in a cost model (M3) — OPEN

**Plain words.** Milestone 3, not M2. The guard program's own cost and the
genome/count pass are kernel-checked in Lean; the `(Q)` table preprocessing is
not yet in-program, so the total cost is unknown.

**Strongest audited fact (RECORD).** The guard program's own cost is
`K <= 800008 (nL + 1)` (q41, audited), and the genome/count pass
`preCodeW` runs `30 L + 43` steps (q42, audited). In Lean,
`b2Loop_runs` (`6 k + 1` steps, `rAccB = a * 56 ^ k`), `b2Code_runs`
(`6 L + 11` steps, stores `2 * 56 ^ (L-1)` in cell 2), `b2Code_runs_small`
(`L <= 17`), `readLoop_runs` (`(16 L + 136) * full.length + 1` steps),
`qCardBlock_runs` (15 steps), all kernel-checked with only
`[propext, Classical.choice, Quot.sound]` axioms
(lean-506-guard-q47-review-506.md). The same note records that the reference
build here stops at `Noisy5BLGuardRAM38`, so the root registration is not
exercised by a root build; the declarations are checked individually.

**Exact missing input (JUDGEMENT).** The `(Q)` group loop (register setup,
eight-word zeroing, cardinality store, pointer advance, invariant
`memVal (qbase + k) = qOff u rr k`), the `QTabMem` assembly, `B2` fed into the
bundle, and `hAcc`/`hQTab` dropped — then the explicit total `C`. E43 is the
most concrete remaining formalization and likely close.

### O8. `X5(5)` uniform `B > L` upper bound (E08) — OUT OF SCOPE

**RECORD.** `N*(B,L,delta) <= C B^4 t/L` uniformly in `B > L` is **OPEN** but
**not on the critical path**: Theorem 3.1'' uses only `X5` items 1-4
(Proposition 5.1''). Mentioned only as out of scope; a polynomial upper bound
`N* <= 4 B^4 (B+u)` is proved (psound-wide Lemma Upoly).

## 2. Dependency table

**RECORD.** Each leaf closure needs the inputs below; leaves not listed as
needing another are independent at the interface level. The shared-check piece
(E27/O7) and the Lean E43 work are shown as dependencies where relevant.

| Leaf closure needs | From O1 | From O2 | From O3 | From O4 | From O5 | From O7 (shared check) | From E43 (Lean) | Independent? |
|---|---|---|---|---|---|---|---|---|
| O1 (`X7'` on `R3`) | — | — | — | — | — | optional `(P-sound)` half (own tag-0 `(P-sound)` already proved at `52500 C_eff`) | no | **Yes** for closure (no other leaf needed; its own `(P-complete)` and part (iv) remain) |
| O2 (`X8'` on `R2_open`) | — | — | — | — | — | `(P-sound)` half | no | **No** (no positive branch exists; needs a new certificate) |
| O3 (`X9'` on `R1`) | — | — | — | — | — | `(P-sound)` half | no | **No** (needs branch covering all of `R1` + `(P-sound)`) |
| O4 (`X10'` decoder) | — | — | — | — | `(P-sound)` slice (E23) | `(P-sound)` half for `B > L` | no | **Partially** (`H_R1`, guard, Euler closed; 3 pieces open) |
| O5 (`X10'` slice `(P-sound)`) | — | — | — | — | — | `(P-sound)` half (would close universal vote bound) | no | **No** (universal vote bound on `RES'`) |
| O7 (shared `(P-sound)`) | — | — | — | — | — | — | no | **Yes** (self-contained: one fixed `O(nL)` check + `B`-scaled separation lemma) |
| E43 (Lean guard runtime) | no | no | no | no | no | no | — | **Yes** (Lean formalization of the guard assembly, independent of M2 leaves) |

**Dependency summary (JUDGEMENT).** O7 and O1 are independent of the other
leaves (O1's `(P-sound)` is its own; O7 needs none). O4 is partially independent
(its `H_R1` slice, guard half and Euler branch are closed). O2, O3 and O5 each
need either the shared `(P-sound)` check (O7) or a per-leaf proof. E43 is
independent but is M3. No leaf closure depends on E43 (E43 is M3, not M2). The
two admitted combinations (A: O1-O5 all;
B: O7 + P-complete halves of O1-O4) are the only routes the tree supports.

## 3. Ranked list of the next packets

**JUDGEMENT.** Ranking by expected progress toward closing leaves, not novelty.
Each packet names the exact statement to attack, why it is the shortest route,
what it needs from other leaves, the known obstructions and refutations, and an
honest feasibility judgement.

**RECORD.** No single packet would close or refute a whole leaf if it succeeds:
every leaf has multiple independent obstructions (O1: part (iv) independent of
TB; O2: no branch at all; O3: `c >= 3` not started; O4: three pieces + `B > L`;
O5: universal vote bound; O7: aggregated-spectrum checks remain even now that
fixed-order profiles are refuted). The highest-leverage packet is rank 1 (O7),
whose success would discharge the remaining `(P-sound)` halves at once (O1's is
already proved) — but it closes no leaf by itself.

### Rank 1. `O7`: aggregated spectrum after general fixed-order blindness (refutation-leaning)

**Exact statement to attack.** Decide the aggregated-spectrum question at the
FO-R pair for `1 <= r <= L-1` (R-O7SA-2, open): is the aggregated `r`-mer
spectrum of the FO-R pair blind (same law under `S` and `g`) or separating, and
at what exact distance? The blind pair itself is settled for every fixed order:
FO-R gives identical order-`<= R` profiles with `R = floor(L/8)` at every
`L >= 128` (x10-o7-blind, audited), so the earlier packet statement ("extend
lemmaw-select from `r = 4` to general `r`") is already served and is removed.

**Why shortest route to closing a leaf.** It serves O7 (the highest-leverage
leaf). Rank 1 of the first review confirmed no fixed-order tag is proved; FO-R
then showed that no fixed-order profile check can work, so the next useful
information is whether an aggregated spectrum at fixed order can. The
aggregated `1`-mer spectrum is blind under order-`L` profile equality and the
`L`-mer spectrum separates (o7spec Theorems Spec-1 as repaired by R-O7SA-1 and
Spec-2), but at the FO-R pair even `r = 1` is open (R-O7SA-2) and the middle
range is open; a success retires or revives the whole aggregated fixed-order
family (not O7 itself).

**Needs from other leaves.** None (self-contained; uses only `C_506`, `L`,
`spectrum` definitions).

**Known obstructions and refutations.** Order `<= 4` blind in-class pairs exist
for every `L >= 32` (Theorem Blind, audited) and FO-R extends this to every
fixed order (audited); for reflection-closed shapes, blindness at every order
for reversal-invariant statistics (Theorem R/Corollary R1); order-4 census
injective for `h <= 20`, `L = 5..12` (binary, audited); candidate-only
fixed-shape selection obstructed at every fixed budget (lemmaw-shapes audit,
audited). `O(1)` candidate-chosen shapes obstructed at every fixed budget.

**Feasibility judgement (JUDGEMENT).** Moderate: the profile question is now
settled (FO-R, audited); the aggregated question is an exact computation at an
explicitly defined (though nonconstructive) pair, with the two endpoints proved
and no method for the middle range yet. It refutes or revives an approach rather
than closing O7, but it is the cheapest decisive statement about the
highest-leverage leaf.

### Rank 2. `O3`: close the short-end remainder of `E-FORCE`

**Exact statement to attack.** For `G-k in [1, q-1]` and `q ∤ k`, prove that
the `E`-system forces the shift-`gcd` locus (or prove the `k <-> G-k` symmetry
of its zero set), making `E-FORCE` unconditional for every non-orbit `k`,
hence `ROT-CLS-(1)` for every `h` in the `c = 2` all-words case by
`EFORCE-ROTCLS`.

**Why shortest route to closing a leaf.** It serves O3. `LIMIT-Z` is already
proved both inclusions (audited); `M-IND`, `L-IND`, the `d`-free reduction are
proved; `E-FORCE` is proved in the `S0`-conditioned form. This is the last
explicit gap in an otherwise audited chain; success converts a large block of
conditional O3 progress into an unconditional `c = 2` result.

**Needs from other leaves.** None (self-contained algebraic certificate on the
exactly defined `E`-system / `D`-system).

**Known obstructions and refutations.** `Z-G-LOCUS` and `Z-UNION` remain COMPUTED
exact conjectures; rotation closure refuted at `q = 6`; `c >= 3` not started;
`LAG-FIBRE` still needs `(S-spectrum)` and `(BAD-FIBRE)`. `E-FORCE` could be
false (a primitive common zero); none found up to `m <= 50` for all `u` and
`m <= 80` at `rho = 0` (COMPUTED).

**Feasibility judgement (JUDGEMENT).** Moderate-high: it is a concrete ideal-membership
certificate `cut_g12 in (E_s) + (p_i^2 - p_i)` with explicit polynomial
multipliers at `L = G`, and the linear span already fails. But it does not close
O3 (`c >= 3` untouched).

### Rank 3. `O1`: decide `TB` (triple-balanced)

**Exact statement to attack.** Prove that some product weight separates every
truth of `TB = PB1 \ A3*` (triple-balanced exactly at `L = 400`)
(`J* = TB`, completing the `J = 1` clause on the
product-weight arm), or exhibit a `TB` truth in `C_506` (refuting the margin
route and forcing a non-marginal method).

**Why shortest route to closing a leaf.** It serves O1. After the pair packet
(x10-o1-pair, audited R-O1P-3), `TB` is exactly the remaining `J = 1` gap: the
`S_401` witness is covered by the triple arm, `r0 <= L-1` is not proved
(`r0 in [3,L]`, and `[4,L]` for triple-balanced truths), and the product-weight
arm is `(P-complete)` on `J*`.
Both outcomes are decisive for that clause; the quest is well posed (no `TB`
truth is known or excluded).

**Needs from other leaves.** None directly; uses O1's balance/divisibility
machinery (Theorems 2.1, 4.2-4.3 of x7-balance, audited).

**Known obstructions and refutations.** `r0 = 4` for every triple-balanced truth
is Conjecture 5.1 (x7-o1-r0); the shared-one exclusion is open at `L >= 5`;
degree-4 marginals do not separate all words (COMPUTED); joint-pattern arm
`(P-complete)` on `J*` but `TB subset J*` not proved; vertex arm at degree
`L-1` covers `A_{L-1}*` only.

**Feasibility judgement (JUDGEMENT).** Moderate: `TB` is finite-searchable at
small `(L,q,nmax)` and structurally constrained (`r0 in [3,L]`, `[4,L]` for
triple-balanced truths, `p' | e_P`, support equality). But even success closes only the `J = 1` part of O1; part
(iv) (`D > n/4`) is independent and untouched.

### Rank 4. `O4`: a beyond-pair separating family on `RES \ H_R1`

**Exact statement to attack.** On the exact collision pair of x10-o4-slice
(identical 9-mer spectra, 10-mer multisets and all labelled pair counts at
every lag, distinct rotation classes, `L = 2000`), find an `O(1)` family of
higher-order tests with exact `O(nL)` estimation cost that separates it, or
prove that a stated class cannot separate it.

**Why shortest route to closing a leaf.** It serves O4. Rank 4 of the first
review was served and produced the collision; the next step is exact. A success
would be the first decoder of a remainder piece; a failure would name the
obstruction precisely. `ADM` (tag 21) and `WIDE2` already cover classes
strictly containing `WIDE`, but `RES \ H_R1` itself is undecoded.

**Needs from other leaves.** None directly; uses x10-o4-slice audited imports
and tag 22's fixed `O(nL)` interface.

**Known obstructions and refutations.** Order `<= 4` blind pairs for every
`L >= 32` (Theorem Blind); spectrum plus pair data not complete (reflection
mates at `L = 15`); fixed-lag bounds defeated by gaps `(D+1, 1, ...)`
(x10-o4-next Theorem OBS); `RIG` refuted at `L = 2000` (tag 23, audited);
`(Info-Upper)` remains a conjecture.

**Feasibility judgement (JUDGEMENT).** Moderate: order-5+ marginals or
non-marginal statistics are the named remaining routes; the collision pair is
explicitly defined, so a separating family is checkable exactly. But O4 still
needs two other pieces and `B > L` even if this succeeds.

### Rank 5. `O7`: decide `(M0)` at the two-run pair for `L >= 601` (refutation-leaning)

**Exact statement to attack.** Decide `u_g(7/8) < v_S(1/8)` for `L >= 601` at
the pair's inert upper side (where `(M0)` is equivalent to `(6.1)` being false),
preferably by certifying `(M0)` with a multi-coordinate orthant lower bound
(which would prove `(6.1)` false and retire the pair), or by refuting `(M0)`
with a joint anti-concentration input beyond the refuted `(H-cov)`.

**Why shortest route to closing a leaf.** It serves O7. The evidence points to
false (sparse-regime heuristics, `(H-cov)` refuted for `L >= 20000`, Theorem Q
false in general); a refutation would end a long chain consumed on one pair.
But it decides only one pair, so it is below the general blindness question
(rank 1).

**Needs from other leaves.** None (uses x10-o7-qpair/x10-o7-quant audited
framework).

**Known obstructions and refutations.** `(6.1)` proved on `[4,464] u [466,600]`,
**REFUTED** at `L = 465`; `(MW)` proved on `[4,600] \ {465}`, `[601,640]`,
`L = 5000`; dense Berry-Esseen certificate fails at seven `L` in
`[40000,46000]`; `(H-cov)` refuted for `L >= 20000`; Theorem Q false in
general.

**Feasibility judgement (JUDGEMENT).** Moderate: the two-run pair is pinned
exactly and the `L >= 601` range is open; but the box route already fails at
`465` and dense `L`, so a new input (multi-coordinate orthant lower bound) is
needed.

### Rank 6. `O5`: `Psi_0 > s` on the far-singleton subclass

**Exact statement to attack.** On `RES''' = {P > 1/3, Psi_0 <= s}` (res8
Theorem 3.2), prove `Psi_0 > s` by a structural lower bound on the good mass,
or exhibit a counterexample by exact CRT trace. Equivalently `Q <
(P - 1/10 - s)/2`.

**Why shortest route to closing a leaf.** It serves O5. res14 proved the
recorded box satisfiable, so only a new input can close the band; far-singleton
is the simplest place where the universal statement reduces to one inequality
(`T_exact = 0`, `Psi = Psi_0`). The frontier is bracketed (`ACA_b136` above the
gate with `Psi_0 = +0.050325`; `ACA_b140` below it with `Psi_0 = +0.041933`,
still `> s`).

**Needs from other leaves.** None directly; uses the audited x10-o5-fs
imports and the audited-but-unmerged x10-o5-front (`p_loc`, `s`, `c`, `Q`,
`Psi_0`).

**Known obstructions and refutations.** Best recorded floor
`P + P[N=0] - (1 - p_loc)` is `0.0555` below the threshold
`(P + 1/10 + s)/2` at `L = 400`; the joint-law floor is weakest above the
gate; the res13 tree adds only `0.006`; `S1 <= 1 - p_loc` refuted on `X6080`,
`XGEN`, `V_02_151`. No `RES'''` member found on scanned families.

**Feasibility judgement (JUDGEMENT).** Moderate: the far-singleton reduction
is exact (res8 Theorem 3.2), but `Psi_0 = s` crossing is below the gate and
no structural lower bound on the good mass is known. Adds a subclass, not the
whole leaf.

### Rank 7. `O3`: `E => D` at `L = G`

**Exact statement to attack.** Prove that every zero of the `E`-system at
`L = G` is a zero of the full `D`-system, using positivity of `|b(omega)|^2`
(a cone argument) or the `q`-periodicity at the boundary. Upgrades `Z-G-LOCUS`
at `L = G` from COMPUTED to PROVED and gives the `k <-> G-k` symmetry there
(Corollary SYM-RED).

**Why shortest route to closing a leaf.** It serves O3. It is a concrete
algebraic certificate on an exactly defined object and the only named missing
step between the audited `D-ZERO` and the `Z-G-LOCUS` conjecture.

**Needs from other leaves.** None (self-contained algebraic certificate).

**Known obstructions and refutations.** `Z-G-LOCUS` and `Z-UNION` remain
computed conjectures; rotation closure refuted at `q = 6`; complement
invariance holds.

**Feasibility judgement (JUDGEMENT).** Moderate-low: one piece of one arm of
O3; `c >= 3` untouched even if this succeeds.

### Rank 8. `O4`: compose `ADM` (tag 21) and audit its slice `(P-sound)`

**Exact statement to attack.** Register the audited `ADM` branch in the selector
and prove the slice `(P-sound)` at `B = L` for all length-`L` truths (the
general `H_10` clause stays open); or find the exact obstruction.

**Why shortest route to closing a leaf.** It serves O4. It is a concrete
integration step with audited input (`ADM` at `10^13 N*`, tag 21) that enlarges
the decoded set at `R0` and tests the selector interface (tag 22 fixed and
`O(nL)`).

**Needs from other leaves.** The selector composition (shared-verify
composition, audited) and `Psi_long` guard (E20, audited).

**Known obstructions and refutations.** The general `H_10` clause stays open
(R-O4SL-3); `B > L` full `(P-sound)` open; order `<= 4` blind pairs.

**Feasibility judgement (JUDGEMENT).** Moderate-low: integration step, not a
decoder for `RES \ H_R1`; O4 still needs two other pieces.

### Rank 9. `O2`: exact Chernoff information of the pair

**Exact statement to attack.** Compute the read-law Chernoff information `C`
exactly (or bracket it enough to decide whether `345` reads suffice) for the
explicit pair `S`, `T` of r2-mass Theorem 4.2, deciding whether the exact-window
multiplicity kind is refuted at `L = 400` or whether a `345`-read tag is
possible.

**Why shortest route to closing a leaf.** It serves O2 (the farthest leaf).
`O2` is the least reachable; a cheap exact computation is the only decisive
move available (the `m >= 345` frontier is necessary, not shown tight; the
two-point test needs `ceil(2u ln 2 / TV^2)` reads, below `3 N*` for every
`u >= 3`).

**Needs from other leaves.** None (uses r2-open/r2-full audited pair data:
`TV = 49/22500`, spectra agree on `1197` of `1200` windows).

**Known obstructions and refutations.** Exact-window kind has per-read `KL`
bracketed in `(7.30, 7.31) x 10^-12` at `L = 400` (needs `1.1 x 10^11` reads
where `880000` suffice for the optimal test); no computed second pair refutes
the kind; no tag passing the existing pair at `345` reads is constructed.

**Feasibility judgement (JUDGEMENT).** Low-moderate: exact rational computation
on an explicitly defined pair, but only narrows one kind; O2 needs a genuinely
new certificate idea regardless.

### Rank 10. `E43` (M3): assemble `GuardIn20W`

**Exact statement to attack.** Prove `GuardIn20W.of_tables` field by field from
the frame of `preCodeW_runs` (30 L + 43 steps, audited q42), apply
`e43_after_pre_runs` with `pre := preCodeW`, then build the accumulators, the
`(Q)` table and the scratch constants (including the `56^(L-1)` exponentiation
loop, `6 L + 11` steps, audited q41), obtaining the explicit total `C`.

**Why shortest route to closing a leaf.** It serves E43 (milestone 3), not M2.
It is the most concrete remaining formalization and likely close; it does not
shorten the M2 route.

**Needs from other leaves.** None (Lean formalization of the guard assembly).

**Known obstructions and refutations.** The `(Q)` group loop and `QTabMem`
assembly are not done; `hAcc`/`hQTab` are still fields of the input bundle;
`B2` is not yet fed from the `56^(L-1)` loop. E43 stays OPEN.

**Feasibility judgement (JUDGEMENT).** High: all pieces are kernel-checked
individually; assembly is engineering, not a mathematical obstruction. Ranked
last because it does not close any M2 leaf.

## 4. Slot plan

**RECORD (fair-rotation rule).** The fair-rotation rule rotates work across
leaves so no leaf is starved and the most blocked leaves get fresh attention.
The cap is 5 helpers (research slots) and 2 Lean slots per rotation cycle;
no slot may repeat the same leaf within a cycle unless that leaf is the only
one with actionable work. E43 is M3 and occupies a Lean slot, not a research
slot.

### Next eight research slots (two rotation cycles)

| Slot | Cycle | Leaf | Packet (from §3) | Action |
|---|---|---|---|---|
| 1 | 1 | O7 | Rank 1 | Aggregated spectrum at the FO-R pair (the profile question is proved, FO-R) |
| 2 | 1 | O3 | Rank 2 | Close the short-end remainder of `E-FORCE` (`G-k in [1,q-1]`, `q ∤ k`) |
| 3 | 1 | O1 | Rank 3 | Decide `TB` (product weight separates all `TB` truths, or exhibit one) |
| 4 | 1 | O4 | Rank 4 | Beyond-pair separating family on `RES \ H_R1` (order-5+ or non-marginal tests) |
| 5 | 1 | O5 | Rank 6 | `Psi_0 > s` on the far-singleton subclass (structural lower bound on good mass) |
| 6 | 2 | O7 | Rank 5 | Decide `(M0)` at the two-run pair for `L >= 601` (refutation-leaning) |
| 7 | 2 | O3 | Rank 7 | `E => D` at `L = G` (cone argument / `q`-periodicity) |
| 8 | 2 | O4 | Rank 8 | Compose `ADM` (tag 21) and audit its slice `(P-sound)` |

**Rotation check.** Cycle 1 (slots 1-5) serves five distinct leaves: O7, O3, O1,
O4, O5. Cycle 2 (slots 6-8) serves O7, O3, O4, again distinct. No leaf repeats
within a cycle; O7, O3 and O4 appear once per cycle. O2 is not scheduled because
its only rated move (rank 9) is low-yield and it needs a new certificate idea
first — O2's slot is reserved for when a candidate branch emerges, at slot 9 of
the next cycle.

### Next four Lean slots (two cycles of two)

| Slot | Cycle | Task | Deliverable |
|---|---|---|---|
| 1 | 1 | Finish the `(Q)` group loop: register setup, eight-word zeroing, cardinality store, pointer advance, invariant `memVal (qbase + k) = qOff u rr k` | Lean proof |
| 2 | 1 | Assemble `QTabMem` with `qOff_card`/`qOff_sum`/`qOff_sq` | Lean proof |
| 3 | 2 | Feed `B2` from the `56^(L-1)` loop into the bundle | Lean proof |
| 4 | 2 | Drop `hAcc`/`hQTab`; obtain the explicit total `C` for E43 | Lean proof |

**Cap check.** Cycle 1: 5 research helpers = cap 5; cycle 2: 3 <= 5. Lean cycle 1:
2 slots = cap 2, but `leanq48` is already running one of these four steps, so it
occupies one of cycle 1's two Lean slots and at most one new Lean slot may start
until it lands; Lean cycle 2: 2 slots. E43 occupies Lean slots, not research
slots, per the cap rule.

## 5. Merged claims not to reuse in unrepaired form, and at-risk claims

**RECORD (cross-checked against the gap map Section 4 "WRONG MERGED CLAIMS"
equivalents and the reviews).** These merged claims must not be reused in their
unrepaired form:

1. **`X6'` row in composition3 §6.4.** Says `(P-sound) OPEN` for `X6'`; dense-long-read-sound-506.md §0 proves both halves at every `L >= 2`, audited. **Repair:** treat `X6'` as PROVED-AUDITED (conditional on `#550`/`#551`/`#553` imports). Do not re-litigate `(P-sound)` for `X6'`.

2. **nstar8 / `B = L` dispatch labels.** composition3 §6.2 labels them UNAUDITED; both are now audited (composition3-audit §5.1/§5.2). **Repair:** treat as AUDITED with qualifications (nstar8: uniform cross-length `(US)` still OPEN; dispatch: does not discharge `X10'`).

3. **Same-length `(US)` constant.** composition3 §6.2 says `KL >= 8 lambda^4 L/B^4` for every `k*`; nstar6 gives `8 lambda^4/h^2` only for `k* >= 2`, `k* = 1` gives `2 lambda^2/h^2`. **Repair:** split the row at `k* = 1`.

4. **Dense repair count.** dense-long-read-sound-506.md §Status says six repairs; the audit lists seven. **Repair:** say seven. Repair 5's replacement `F*` witness at `n = 4D` is not established (`K4 > U` for `L = 2..100`, shared-verify-composition-audit §1.5); the divergence conclusion stands independently, so do not reuse the witness.

5. **alignment-promise-check-506.md status line.** Says "research note, unaudited" then records "Independently audited ... PASS". **Repair:** replace `unaudited` by the audit's actual scope and verdict.

6. **shared-verify-composition §5 audit bullet.** Says the note and verifier have not been independently audited; the status line records shared-verify-composition-audit-506.md at `ccfa6fa`. **Repair:** delete or update the bullet. Its §5 also lists the near-periodic `R2` concentration/bias control and full `(P-sound)`, which Theorem 4.6's inline list omits (audit §5).

7. **`r2-mass-fp` `N*` comparison.** r2-mass-fp-audit §3.2 marks the `N*` comparison FAIL (dense-split `4^L` term dominates). **Repair:** record the FAIL; do not use the comparison (needs `X5(5)`).

8. **filtered-spectrum-506.md.** Unreviewed analytical proof candidate; composition3 §6.4 counts `(C)` among X9'/X10' positive subclasses. **Repair:** keep it out of positive counts until an independent audit exists.

9. **`R1`/`R2` overloading.** `R1` is both the `X9'` regime and the word class `H_R1`; `R2` is both the middle-band regime and a repair label. **Repair:** always qualify (`R1` regime / `H_R1` / repair `R2`).

10. **full-read-dispatch Branch E.** Audited PASS but valid only on slice `|S| = L`; the ungated Euler branch is refuted at `h > L`. **Repair:** scope the Branch E verdict to the slice.

11. **x10-decoder §7 item 4.** Requires `(P-sound)` for new slice branches conditionally on `(I-SG)` with `Psi_U`; the guard half is supplied for all `|S| > L` by `Psi_long`. **Repair:** replace `Psi_U` by `Psi_long` and drop `(I-SG)`.

12. **`L < 400` bullet in shared-verify-composition §5.** Says `R0`-`R3` at `L < 400` covered only conditionally; short-read-shared-verify-506.md §0 proves `SHORT` tag 10 is `O(nL)` with an absolute constant, audited. **Repair:** reconcile (the bullet predates tag 10).

**Claims at risk of being over-read in the gap map:**

- **O1 `(P-sound)` at `52500 C_eff`.** This is the tag-0 branch's `(P-sound)` for every truth; it does NOT give `(P-complete)` on `H_7` or close the residual `lcm(varying) > 127L/128`, `not (D)`, `D > n/4`.

- **O2 `Psi^sharp` supplies `(P-sound)` at `2^203` for `R2`.** Its `|g| = L` gate rejects every `R2` rotation (`h >= 6L/5 > L`), so it cannot supply `(P-complete)` for `R2`; it only supplies `(P-sound)`.

- **O3 `(P-complete)` on `W_R1`.** Only `(P-complete)`; no `(P-sound)`; only on `W_R1`, not all of `R1`.

- **O4 `H_R1` slice both halves.** Only the slice; `RES \ H_R1`, `((SUPERLIN \ COVER) \ (A_dag u H_R1))`, `(NP1-home \ VC)` are open; `B > L` full `(P-sound)` open.

- **O5 slice `(P-sound)` on named classes.** Holds on `H^(15)`, `H^(16)`, `P \ E_16` (`L >= 2000`), `H_SM`, `WIDE`; the universal statement on `RES'` is open; `RES'''` may be nonempty.

- **O7 `(MW)` on `[4,600]`.** Proved on `[4,600] \ {465}`, NOT including `465`; `465` and `L >= 601` open. Item 8 of the btag audit is confirmed only as `L != 465`, and any wording saying "465 included" is narrowed.

- **O7 `(6.1)`.** Proved on `[4,464] u [466,600]`, refuted at `465`, open elsewhere; not proved for `L >= 601` or dense `L`.

- **E43 `readLoop_runs` cost.** Proven for the read loop alone; does NOT include the `(Q)` table preprocessing; E43 stays OPEN.

## Ledger

**Question.** At exactly `epsilon = 1/20` and under the #506 scope lock, after
the second route review's ranks 1-8 have each been served, what is the exact
remaining content of O1, O2, O3, O4, O5, O7 (and E43 for M3), which
combinations close M2, and what most shortens the route now?

**Result.** No leaf is closed and M2 is not complete. The only combinations are
A (O1-O5 all proved) and B (O7 plus the `(P-complete)` halves of O1-O4), both
CONDITIONAL. Since the second review: `O7`'s fixed-check formulation lost
ground (`(H-cov)` refuted for `L >= 20000`, Theorem Q false in general, the box
criterion decided only on `[4,464] u [466,600]` and false at `465`, `(MW)` proved
on `[4,600]` except `465`, dense certificate failing); `O3` proved `LIMIT-Z` and
the `D`-system symmetry facts while `E-FORCE` remains at the short-end
remainder; `O1` corrected its pair-balanced record and added audited arms while
`TB` remains; `O4` completed the `(MI)` slice story and refuted `RIG` at
`L = 2000` while its three decoder pieces remain; `O5` sharpened its covering,
capped the no-hit route and proved its constraint box satisfiable while the
universal statement remains open; `O2` decided neither of its two goals;
`E43` built the genome/count pass in `30 L + 43` steps but has no assembled
guard bundle or total cost. The most shortening next packets are rank 1
(general fixed-order blindness for O7), rank 2 (`E-FORCE` short-end remainder
for O3) and rank 3 (deciding `TB` for O1) as the best parallel bets. No single
packet closes or refutes a whole leaf.

**Epistemic class.** Reconciliation of audited notes plus JUDGEMENTS about
distance and ranking. Leaf statuses are imported from the gap map and its cited
notes/reviews (PROVED-AUDITED or OPEN as marked); rankings and "how far"
assessments are judgements, not claims. No new estimator, no lower bound, no
Lean, no milestone completion.

**Assumptions.** The scope lock; exactly `epsilon = 1/20`; the gap map's labels
as of `origin/optimal-noisy` at this branch's base; the repaired forms of the
cited reviews; `t >= 3`; `k <= 16` design cap with every scheduled call counted.

**Evidence.** The notes and reviews cited in §0 and §1; the gap map Sections
1-5; composition3 with its audit; shared-verify-composition with its audit; the
first and second route reviews with their audits; `verify_506_m2_route3.py`
(mechanical citation and exact-arithmetic checks only).

**Failed approaches.** Treating a long partial chain as progress toward a leaf
(O3's `c = 2` chain, O4's `(MI)` chain); treating a method obstruction as a
lower bound; reading old Definition 3.1 refutations as statements about the
promise interface; expecting the tag-0 arm union to become complete by adding
arms (the explicit witness is covered by the triple arm; the remaining gap is
`TB`); expecting a fixed-order marginal check to give the shared `(P-sound)`
certificate (blind pairs at every fixed order for reversal-invariant statistics);
using `(H-cov)` outside its verified range; quoting `(MW)` at `465` or a total
E43 constant the merged record does not contain.

**Recommended next packet.** Rank 1: general fixed-order blindness for O7 (a
refutation-leaning packet that decides whether any fixed-order tag can be the
shared self-check), with rank 2 the `E-FORCE` short-end remainder for O3 and
rank 3 deciding `TB` for O1 as the best parallel bets.

**Branch and commit.** `research/506-s50-m2route3-20261221`, based on
`origin/optimal-noisy` at `1a11698e`; this note and
`verify_506_m2_route3.py` are committed on it (signed commit,
`Co-authored-by` per `AGENTS.md`).
