# Independent audit of Theorem OBS (`O(1)` candidate-chosen order-4 shapes):
PASS with repairs R-A1–R-A5 (#506, milestone 2, leaf O7)

Status: **independent audit, PASS with repairs R-A1–R-A5; not a new result.**
Session 50, 2026-12-15, branch `research/506-s50-lemmawaaudit-20261215`,
based on `origin/research/506-s50-lemmawa-20261215` at `0c5a8193` (which
already contains `origin/optimal-noisy` at `fea3fd86`, including the audited
[lemmaw4-506.md](lemmaw4-506.md) packet). The note under audit is
[lemmaw-shapes-506.md](lemmaw-shapes-506.md) (Theorem OBS); repairs R-A1–R-A5
below have been applied to it, to its verifier
`verify_506_lemmaw_shapes.py`, and to the §O7 entry of
[m2-gap-map-506.md](m2-gap-map-506.md) on this branch. Companion checker:
[`verify_506_lemmaw_shapes_audit.py`](verify_506_lemmaw_shapes_audit.py)
(11,433 exact checks, about 6 s; exact integer/Fraction arithmetic only),
written independently of the author's verifier (Eulerian-circuit fibre tests
instead of Parikh enumeration; union-find rank computation; full-enumeration
per-read joint laws).

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution,
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start
oriented reads of common length `L`, the estimator gets neither `h` nor
`B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`).
I audited the note from its definitions and the audited imports it cites,
recomputing every finite claim with my own code; the author's verifier was
re-run only as a consistency check (350 exact checks pass after repair
R-A2, thresholds unchanged).

Labels: **PASS**, **PASS with repair**, **FAIL**; repairs are R-A1–R-A5.
For each repair I state whether the statement was false as written.

## 0. Verdicts

Summary: items 1, 2 and 4 **PASS with repairs**; item 3 **FAIL as written, repaired** (identical-law step false; factored function-identity repair applied).

| # | Item | Verdict |
|---|---|---|
| 1 | Objects match the gap map: candidate class `C_506(L)`, class truth, order-`<=4` shape, pattern profile, complete check; binary sub-alphabet; simple-necklace Lemma S | **PASS with repair R-A1** (the `q`-shape check definition is now the factored form of §3 below; the objects themselves are the gap map's) |
| 2 | Counting argument, rank bound `>= (L-1)/2`, union bound, thresholds `L = 53, 104, 154, 205, 255, 306` (`q = 1..6`, `m = L^2`), ratio persistence to all larger `L` | **PASS with repairs R-A2, R-A3, R-A4** (all thresholds recompute exactly; persistence proved with the corrected ratio step) |
| 3 | Identical profiles `=>` identical acceptance laws (incl. binary-to-DNA fibre step) | **FAIL as written, repaired by R-A1** (per-shape marginals agree, per-read joint laws need not — exact counterexample, block [F]; the acceptance conclusion is restored for factored checks by function identity; randomized-shape claim restricted to deterministic rules) |
| 4 | Scope honesty: what is and is not ruled out; nothing in the gap map closed or upgraded beyond route (a) candidate-only | **PASS with repair R-A5** (Lemma W and O7 stay OPEN, E27 label unchanged; two overclaiming phrases in the gap-map entry corrected) |

Overall: **PASS with repairs R-A1–R-A5.** Theorem OBS's existence statement
(a same-length class partner with identical pattern profiles at every shape
of every `<= q`-shape set, for large `L`) stands as proved after the repairs;
its consequence for factored deterministic candidate-only checks stands via
function identity. Lemma W is not claimed by the note and O7 stays OPEN;
that status is honest.

## 1. Item (1): the objects are the gap map's — PASS with repair R-A1

Candidate class and class truth. `C_506(L)` in the note is the gap map's
class (§0 of [m2-gap-map-506.md](m2-gap-map-506.md)): primitive circular DNA
words of length `h >= L` with singleton own-length `L`-spectrum fibre. The
note works on the binary sub-alphabet `{A,C}`; a binary word is a DNA word,
and by the audited binary-fibre = DNA-fibre reduction
([lemmaw4-506.md](lemmaw4-506.md) §1, independently re-derived in
[lemmaw4-audit-506.md](lemmaw4-audit-506.md) §1) its class membership is
exact. Restricting the obstruction to binary truths and candidates is a
strengthening, not a narrowing of what is defeated: a rule that must work
for all DNA truths fails if it fails on binary ones. Same length
`|S| = |g| = m = L^2` with `B = m > L` is inside Lemma W's `B > L` slice
([b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0).

Shapes and profiles. A shape `J subset [0,L-1]`, `0 in J`, `1 <= |J| <= 4`,
is the same anchored order-`<=4` shape family as in
[lemmaw4-506.md](lemmaw4-506.md) §0/§4 (translation invariance identifies all
unanchored subsets). The pattern profile `counts_J(w)` determines both the
clean `J`-marginal `(1/m) counts_J(w)` and the moment `mu_J(w)` used by
Theorem S, so profile equality is at least as strong as the marginal/moment
equality the audited separation statements use — it is not a wider or
narrower substitute. The gap map itself does not define a separate
"profile" object; the note's usage is the counts form of the order-`<=4`
marginals of [b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §5.2.

Complete check. The note's "(P-complete)/(P-sound)" usage is Lemma W's
(i)/(ii) ([b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0): acceptance
`>= 1 - 2^-u` for a rotation of the truth and `<= 2^-u` otherwise, at
`n >= C N*(B,L,2^-u)`, `u >= 3`, over all truths `|S| <= B` — the same
quantifiers as Definition P/V of [composition3-promise-506.md](composition3-promise-506.md)
§3.2, which the gap map's E27 entry cites. One definitional repair was
needed (R-A1): the note's original "from the reads only through the
empirical pattern profiles at the shapes in `F(g)` (and the candidate `g`
itself)" left the candidate's permitted extra influence unspecified. The
repaired definition — acceptance a fixed function of the empirical
`F`-profiles, the candidate's predicted `F`-profiles, and fixed parameters,
candidate entering only through predicted profiles plus length header — is
exactly the route-(a) check class of [lemmaw4-506.md](lemmaw4-506.md) §4.5
(`O(1)` candidate-chosen shapes, Theorem S restricted to `F(g)`), and is
what §3 below proves the obstruction for. Checks using the candidate beyond
its `F`-profiles are outside route (a) as posed and are not claimed
defeated.

Lemma S (simple implies in class). Re-derived: distinct `(L-1)`-windows
give every support vertex out-degree and in-degree exactly `1` in the de
Bruijn graph whose edges are the `L`-windows; the support is the single
directed cycle traced by `w`; any binary word with the same `D_L` traces an
Eulerian circuit on that cycle, i.e. a rotation. Primitivity follows (a
period would repeat windows). My Eulerian-circuit enumeration (block [B])
confirms singleton fibres for every word used in the finite instances, and
the `CAACAAACAAAA` consistency instance has exactly 10 distinct 6-windows
(not simple), as stated. PASS.

## 2. Item (2): counting, rank bound, union bound, thresholds — PASS with repairs R-A2, R-A3, R-A4

Rank bound (Step 1). For a uniform linear word and `d != 0`, the event
`window_s = window_{s+d}` imposes the `L-1` equalities on `Z_m`. My
independent union-find computation (block [D], exhaustive at `(m,L) = (12,7)`
and `(10,5)`, all `d`) confirms `#{words} = 2^{m-rank}` with
`2*rank >= L-1` in every case. The algebra is the note's: `g_0 = gcd(d,m)`
cosets, each contributing `e_r` (forest) or `c-1` (full cycle), total rank
`(L-1) - #{r : e_r = c}`, and `#{r : e_r = c} * c <= L-1` with `c >= 2`
gives rank `>= (L-1)/2`, hence probability `<= 2^{-(L-1)/2}`. One missing
justification, now added (R-A4): the `L-1` edges must be distinct for
`sum_r e_r = L-1`; a repeated unordered edge needs `2d = 0 (mod m)` with
both endpoints in the interval, excluded by `L-1 < m/2 = L^2/2` (`L >= 5`).
Union bound over `< m^2` pairs gives non-simple fraction
`<= L^4 2^{-(L-1)/2}`.

Condition (i) (repair R-A2). The note originally stated (i) as
`L^8 <= 2^{L-2}` "makes this `<= 1/2`". That implication is false as
written: `L^8 <= 2^{L-2}` gives `L^4 2^{-(L-1)/2} <= 2^{-1/2}`, i.e. simple
fraction only `>= 1 - 2^{-1/2} ≈ 0.293`, not `>= 1/2` as inequality (1)
needs. Witness: `L = 47` satisfies the old (i) but not the repaired
`L^8 <= 2^{L-3}` (block [E], exact integers). The repair strengthens (i) to
`L^8 <= 2^{L-3}`, which does give `<= 1/2`; persistence is unchanged (same
ratio `2L^8/(L+1)^8`). *False as written?* The displayed implication was
false; the estimate (1) is true under the repaired (i), and no threshold
moves (see below). This is a proof-step falsehood, not a counterexample to
Theorem OBS.

Steps 2–3. Profile values per shape set `<= (m+1)^{16q}` (each of
`2^{|J|} <= 16` cells per shape in `[0,m]`, at most `q` shapes);
`|Bad_F| <= (m+1)^{16q}`; number of shape sets
`<= (q+1) N_sh^q <= (q+1)(4L^3)^q` with `N_sh <= 4L^3` (block [G] rechecks
`N_sh = sum_{s<=4} C(L-1,s-1) <= 4L^3` for `L = 2..100`); each simple
necklace has exactly `m` linear representatives (primitive), giving (1).
If (3) holds, some `g` lies outside every `Bad_F`, hence has a distinct
same-profile partner in `G`, in class by Lemma S. PASS as written, modulo
R-A2.

Thresholds and persistence (repair R-A3). I recomputed `L_0(q)` exactly
(block [E]) under the repaired (i') with both the note's form of (ii)
(`... (2L^2) < 2^{L^2-1}`, which is stronger than (3) by a factor 2) and
the exact form (3): both give `53, 104, 154, 205, 255, 306` for
`q = 1..6`, with failure at `L_0 - 1` in each case, and all four conditions
verified for `L_0 .. L_0+299` (the author checks 50 values). Persistence
for all larger `L` is the note's ratio argument, with one displayed step
reversed as written (R-A3): the note claimed
`(L^2+1)/((L+1)^2+1) <= (L/(L+1))^2` "by cross-multiplying
`L^2 <= (L+1)^2`", but cross-multiplication gives the equivalent of
`(L+1)^2 <= L^2`, which is false; the displayed comparison is reversed
(block [E] checks the strict reverse inequality for `L = 50..399`).
The needed bound nevertheless holds, in stronger form: the middle factor
`((L+1)^2+1)/(L^2+1) < 1`, so
`A(L+1)/A(L) <= ((L+1)/L)^{3q+2} <= ((L+1)/L)^{35q+2}` (exact cross-multiplied
checks in block [E]), and with `B(L+1)/B(L) = 2^{2L+1}` condition (iii)
`((L+1)/L)^{35q+2} <= 2` makes `A/B` nonincreasing; (iii) and (iv) persist
by monotonicity of `((L+1)/L)^k`, (i') persists under (iv), (ii) under
(iii). *False as written?* The displayed comparison was false; the
persistence conclusion is true with the corrected step. No threshold
changes.

## 3. Item (3): identical profiles and acceptance laws — FAIL as written, repaired by R-A1

What is correct. Equal clean profiles at `J` give equal noisy `J`-marginals
(pushforward under `K^{⊗|J|}`, binary letters embedded in DNA — the
fibre step of item 1 makes the binary computation exact for DNA reads),
hence per-shape noisy moment gap exactly
`(14/15)^{|J|} (mu_J(S) - mu_J(g))/m = 0` with the audited eigenvalue
`14/15` ([lemmaw4-audit-506.md](lemmaw4-audit-506.md) §4). Blocks [C] and
[F] recompute this exactly on the finite instances. This part PASSes.

What is false as written. §3 originally claimed more: "the per-read vectors
of `J`-marginals over `J in F` are iid with identical laws under `g` and
`S` ... hence every `q`-shape check statistic and acceptance event have
identical law under both truths." Per-shape marginal equality does not
imply joint equality across shapes within a read. Exact counterexample
(block [F], my own full enumeration): at `L = 5`, `m = 10`,
`w_1 = AAAACCACCC` and `w_2 = AAACAACCCC` are simple and primitive, in
`C_506(5)` by the Eulerian test, with equal profiles at `J_1 = (0,1)` and
`J_2 = (0,2)` (and equal per-shape noisy marginals), but different
`(0,1,2)`-profiles, and their per-read joint laws of `(Y_{J_1}, Y_{J_2})`
differ with total variation exactly `5488/16875 > 0`. So the identical-law
sentence is false as written (false statement, with counterexample — not
merely a gap), and any check statistic using within-read cross-shape joint
empiricals or cross-shape correlations is not covered by that sentence.
The companion claim that read-independent randomized shape draws are
included because "every realization is a deterministic rule" is likewise
unsupported as written: the defeating truth may depend on the realized
shape set, so no single truth is exhibited for the averaged randomized
check.

Repair (applied). The acceptance conclusion is restored for the factored
deterministic check class by function identity, which needs no joint-law
equality: equal profiles make the acceptance *functions* for candidates
`g` and `S` identical, so
`Pr_S[accept g] = Pr_S[accept S] >= 1 - 2^-u` by `(P-complete)` for the
truth `S` (headers agree, `|g| = |S| = m <= U` at the promise scale),
contradicting `(P-sound)`. This is the same transfer argument used for the
order-2/order-3 obstructions in [b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md)
§5.2, now with the factorization hypothesis stated (R-A1). Randomized
rules are excluded from the defeated class; this loses nothing for Lemma W,
whose predicate `W(g, reads, L, u)` is deterministic
([b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0). After repair the item's
conclusion (every complete factored deterministic `q`-shape check accepts
`g` under `S` with probability `>= 1 - 2^-u`) is correct; the original
identical-law justification and the randomized inclusion were false as
written.

## 4. Item (4): scope honesty — PASS with repair R-A5

The note states Lemma W and O7 remain OPEN, disclaims any general lower
bound, lists exactly what is not defeated (growing shape counts,
read-dependent selection, order `>= 5`, span-`L` statistics, `L < L_0(q)`),
and does not close or upgrade any gap-map leaf beyond closing route (a)
candidate-only factored checks negatively inside O7. Imports are at their
audited scopes: binary fibre and Theorem S context
([lemmaw4-506.md](lemmaw4-506.md) with [lemmaw4-audit-506.md](lemmaw4-audit-506.md)
PASS R1–R6), the `14/15` eigenvalue (same audit §4), the interface
([psound-selfcheck-506.md](psound-selfcheck-506.md) §§1–2, audited), and the
cross-length factor-`L` obstruction (§4.4 of lemmaw4, audited) with the
`h_min | h` algebra explicitly flagged as an unaudited import used only
through the algebra, matching repair R5 of the lemmaw4 audit. Theorem OBS
does not contradict Theorem S (full-family separation at `C = 3x10^6`
conditional on injectivity): partners differ outside `F`.

Two phrases in the gap-map §O7 lemmawa paragraph overstated the result
("identical acceptance law"; "deterministic or independent-randomized");
both are corrected on this branch together with the paragraph's
"not audited" heading, an audit paragraph has been added after it, and
entry E27 now carries the AUDIT/AUDIT-STATUS fields quoting §0 above
(label OPEN unchanged, supported by its STATUS). *False as written?* The
two phrases were false/unsupported as written for the reasons in item 3;
the entry's OPEN status and "Lemma W route (a) candidate-only closed
negatively (for this check class)" scope were and remain correct. No other
leaf changes status.

## 5. Repairs applied

| # | Location in [lemmaw-shapes-506.md](lemmaw-shapes-506.md) (and verifier / gap map) | Change | Statement false as written? |
|---|---|---|---|
| R-A1 | §0 check definition; Theorem OBS consequence; §3 heading and second paragraph; §3 remark; §7 ledger | Factored-check definition (candidate only via predicted `F`-profiles + header); identical-law argument replaced by function-identity transfer; randomized-shape inclusion removed (deterministic rules, as in Lemma W) | §3 identical-joint-law sentence **false** (counterexample block [F]); randomized inclusion unsupported as written; Theorem OBS existence statement true |
| R-A2 | §2 condition (i) and threshold persistence `(i)`; `verify_506_lemmaw_shapes.py` conds (i) | `L^8 <= 2^{L-2}` strengthened to `L^8 <= 2^{L-3}` so the simple fraction is `>= 1/2` | Implication "(i) makes this `<= 1/2`" **false** as written (gives `<= 2^{-1/2}`; witness `L = 47`); thresholds unchanged |
| R-A3 | §2 threshold ratio step (ii) | Reversed `(L^2+1)` comparison replaced by middle factor `< 1`, giving the stronger ratio bound `((L+1)/L)^{3q+2}` | Displayed comparison **false** as written (reversed); persistence conclusion true |
| R-A4 | §2 Step 1 equality graph | Distinctness of the `L-1` edges added (`L-1 < m/2`) | Missing justification only; bound true in range |
| R-A5 | [m2-gap-map-506.md](m2-gap-map-506.md) §O7 lemmawa paragraph; entry E27 | "identical acceptance law" / "independent-randomized" corrected; heading updated to audited-with-repairs; audit paragraph added; E27 AUDIT/AUDIT-STATUS fields added (label OPEN unchanged) | Two phrases false/unsupported as written (item 3 reasons); statuses correct |

## 6. Finite verifier

`python3 docs/research/verify_506_lemmaw_shapes_audit.py` — 11,433 exact
checks, about 6 s: [A] own rotation-minimum necklace enumeration at
`m = 16` (4080) vs own Lyndon count, simple pool 2638 at `L = 8`;
[B] Eulerian-circuit singleton fibres (5 instance words at `L = 8`,
counterexample pair at `L = 5`) and the repeated-window instance;
[C] the four printed named-rule instances recomputed (profiles and noisy
marginals exactly equal); [D] union-find rank bound exhaustive at
`(12,7)` and `(10,5)`; [E] thresholds under repaired (i') in both forms
of (ii), failure at `L_0 - 1`, persistence to `L_0 + 299`, the `L = 47`
witness separating old (i) from (i′), and exact ratio-step checks
including the reversed comparison; [F] joint-law counterexample
(per-read joint TV exactly `5488/16875`); [G] `(15/14)^8 < 2` and
`N_sh <= 4L^3`. No floating point in any decision; no code reused from
`verify_506_lemmaw_shapes.py`. On the merged tree,
`python3 docs/research/verify_506_m2_gap_map.py` prints `OK` (see ledger).

## 7. Ledger

**Question.** Independent audit of the #506 milestone-2 O7 packet at
exactly `epsilon = 1/20`, Lemma W route (a): (1) do the objects
(`C_506(L)`, class truth, order-`<=4` shape, pattern profile, complete
check) match the gap map's; (2) is the counting/rank/union-bound threshold
argument exact, independently recomputed, with valid persistence;
(3) do identical profiles give identical acceptance laws for the noisy
reads, including the binary-to-DNA fibre step; (4) is the obstruction's
scope stated honestly with nothing upgraded?

**Result.** PASS with repairs R-A1–R-A5 (applied on this branch). The
objects match (item 1, factored-check definition repaired); the counting
argument, rank bound and union bound are correct after the (i) exponent
and ratio-step repairs, with thresholds `53/104/154/205/255/306`
recomputed exactly and persistence to all larger `L` proved (item 2);
the identical-joint-law sentence is false as written — exact
counterexample with per-read joint TV `5488/16875` at equal per-shape
marginals — and the acceptance conclusion is restored for factored
deterministic checks by function identity, with randomized draws excluded
(item 3); the scope is otherwise honest, Lemma W and O7 remain OPEN, and
E27 keeps its OPEN label (item 4).

**Epistemic class.** Independent audit: re-derived proofs (§§1–4) plus
verified-finite recomputation with independent implementations. Not Lean.
No general lower bound claimed; Lemma W route (a) candidate-only factored
checks closed negatively only.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
imports at their audited scopes as itemised in §4 (binary fibre = DNA
fibre and Theorem S context from lemmaw4 with its audit; `14/15`
eigenvalue; `Psi^sharp` interface; width-9 dispatch for `U >= B` at the
promise scale; `h_min | h` algebra only, unaudited import flagged).

**Evidence.** This note (§§1–6); `verify_506_lemmaw_shapes_audit.py`
(11,433 checks); author's `verify_506_lemmaw_shapes.py` re-run after
R-A2 (350 checks, thresholds unchanged);
`verify_506_m2_gap_map.py` prints `OK` on the merged tree;
`scripts/check-research-docs.py` passes.

**Failed approaches.** None in the audit itself beyond the repairs:
the joint counting bound `(m+1)^{16^q}` was considered and rejected as
unnecessary — the factored function-identity argument repairs §3 without
changing any threshold. (Recorded here because the joint-law route is the
tempting first fix; it would need much larger thresholds, e.g. `L_0(2)`
from 104 to the ratio-monotonicity range, for no gain in scope.)

**Recommended next packet.** Route (a) candidate-only factored checks are
closed negatively; the live Lemma W routes remain those named in the note
§6: (i) data-adaptive shape selection with a proved `O(nL)` sketch,
(ii) span-`L`/growing-order variance-efficient functionals, or
(iii) an `O(nL)` likelihood-ratio implementation — any of which must also
face the cross-length `lcm`/`h_min` threshold problem. A read-independent
randomized shape-selection variant would need a new averaging argument
(single-truth defeat), not covered here.

**Branch and commit.** `research/506-s50-lemmawaaudit-20261215`, based on
`origin/research/506-s50-lemmawa-20261215` at `0c5a8193` (already containing
`origin/optimal-noisy` at `fea3fd86`); this audit note,
`verify_506_lemmaw_shapes_audit.py`, repairs R-A1–R-A5 in
`lemmaw-shapes-506.md` and its verifier, and the §O7/E27 gap-map updates
are committed on it (signed; see branch history). Not merged into
`optimal-noisy` or `main` by this packet.

Overall for merge into `optimal-noisy`: **PASS with repairs**
