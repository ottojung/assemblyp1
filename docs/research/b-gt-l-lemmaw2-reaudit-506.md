# Re-audit of the R1-R3 repairs: the repaired Corollary R1 is true, R2 and R3 land, and three residual sentences needed repair (#506, milestone 2)

Status: **independent re-audit, PASS after repairs R-R1/R-R2; not a new result.**
Session 50, 2026-12-15, branch `research/506-s50-bgtlw4reaudit-20261215`,
based on `origin/research/506-s50-bgtlw4audit-20261215` at `094190c5`. This
re-audit covers only the repairs R1-R3 that
[b-gt-l-lemmaw2-audit-506.md](b-gt-l-lemmaw2-audit-506.md) made to
[b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md), its verifier
[verify_506_b_gt_l_lemmaw2.py](verify_506_b_gt_l_lemmaw2.py) and the O7
progress entry of [m2-gap-map-506.md](m2-gap-map-506.md), plus the audit's
read-law item. I wrote none of that material and reused none of its code: my
independent checker is
[verify_506_b_gt_l_lemmaw2_reaudit.py](verify_506_b_gt_l_lemmaw2_reaudit.py)
(55,155 exact checks, standard library and `fractions.Fraction` only, no
randomness, no floating point in any decision).

Scope lock and benchmark: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
and issue #506, milestone 2 - exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`, branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case
word-RAM `O(nL)`. No other noise rate is considered. This re-audit does not
close Lemma W or O7 and proves no general lower bound; nothing here is Lean.

Labels: **PASS**, **PASS with repair**, **FAIL**; my repairs are R-R1/R-R2.

## 0. Verdict

| # | Item | Verdict |
|---|---|---|
| 1 | R1: Corollary R1 stated only for reversal-invariant statistics over reflection-closed families; true in that form; the original form refuted | **PASS** on the repaired statement (my own counterexample, §2), with a residual text repair (§6) |
| 2 | R2: the "not evidence that the order must grow" inference is labelled heuristic; the self-symmetry `counts_J(S)[p] = counts_{J'}(S)[rev p]` is stated correctly and holds | **PASS** (§3) |
| 3 | R3: distinct `(L-1)`-windows labelled sufficient, not necessary; verifier docstring matches the code (`L = 7`, `CAACAAACAAAA`) | **PASS** (§4) |
| 4 | Audit item 5: reversal is not a symmetry of the read law for chiral `S`; `q_S != q_{rev S}`, differing on 40 of 256 reads at `L = 4` | **PASS** (§5) |
| 5 | No sentence in the note, the audit or the gap map still states the unrepaired corollary or an overclaim; Lemma W and O7 stay OPEN | **FAIL before repair, PASS after** (repairs R-R1/R-R2, §6) |

## 1. What was re-audited, and how

The audit [b-gt-l-lemmaw2-audit-506.md](b-gt-l-lemmaw2-audit-506.md)
recomputed the packet's claims and applied three repairs. R1 added the
reversal-invariance hypothesis to Corollary R1 (the statement that a
reflection-closed family is blind on `(w, rev w)`); R2 relabelled the
inference from the accepted order-2/3 pairs as a heuristic and named the
extra self-symmetry; R3 corrected two verifier/docstring labels and one `§3.1`
phrase. I re-derived each repaired statement from the definitions, wrote my
own exact checker (blocks `[A]`-`[F]`), and read the note, the audit and the
O7 entry for residual unrepaired sentences. I ran the branch's verifier once
to confirm its reported count: it prints `ALL CHECKS PASSED: 544211` in about
ten seconds, as the note says.

## 2. Item 1 - R1

**The repaired statement.** Note §0 and the O7 entry now state: if a check
uses only moments (or profiles) at a family `F` closed under `J -> J'` and
its statistic is invariant under `(J,u) -> (J', rev u)` (resp.
`(J,p) -> (J', rev p)`), then its acceptance event is the same under `w` and
`rev w`, at every order and sample size. This is **true**, and the proof is
elementary: by Theorem R the `F`-marginals of `rev w` are the image of those
of `w` under that map; for `F` closed an invariant statistic has
`T(y) = T(rev y)` on every read tuple; and the literal read law satisfies
`q_{rev w}(y) = q_w(rev y)` because `K` is symmetric, so reindexing gives
equal acceptance probability for every candidate and every `n` (the
acceptance set is reversal-invariant). This is the shape of Lemma Rev of
[psound-lag-506.md](psound-lag-506.md) §5.1. I verified the ingredients
exactly: `K(a,b) = K(b,a)` and `M K = I` on the 4-letter alphabet; and, for
`w = AACACC` at `L = 3` and `L = 4` with `F` all subsets and the invariant
aggregate `T = sum_{J in F} sum_p (c_{J,p} - c_{J,rev p})^2`, that `T` is
invariant under read reversal on every read and that the exact distribution
of `T` under `q_w` and under `q_{rev w}` agrees at `n = 1` and `n = 2`
computed with `Fraction`s over all reads resp. all read pairs.

**The original form is false; my own exact example.** An exhaustive search
over binary primitive necklaces `h <= 6` and every symmetric shape `J = J'`
finds 20 pairs `(w, L, J)` with `profile_J(w) != reversed(profile_J(w))`.
The audit's `(AACACC, L = 4, J = [0,3])` is one. Mine is different:
`w = AACCAC`, `L = 4`, `F = {[0,3]}` (a single symmetric shape, so `F` is
reflection-closed). `w` is primitive, chiral (`w not in rot(rev w)`) and in
`C_506(4)` (singleton own-length fibre, exhaustive Parikh enumeration). The
check "accept `g` iff `g`'s clean `[0,3]`-profile equals `w`'s" uses only the
profile at `F`; under truth `w` it accepts `w` and rejects `rev w`, because
`D_4(AACCAC) != D_4(CACCAA)` exactly. So a reflection-closed family alone does
not give blindness, as the audit says.

**Residual.** The note's ledger still had the unqualified corollary
(§6, repaired in §6 below). The mathematical content of R1 is otherwise
correct and the repair is applied in the note and the O7 entry.

## 3. Item 2 - R2

The inference is now labelled a heuristic in both places: the note §0 says
"That the same self-symmetry recurs at higher orders is a heuristic
extrapolation, not a theorem ... they neither support nor refute the
order-must-grow conjecture", and the O7 entry says "Whether that recurs at
higher orders is a heuristic". That is the correct label.

The self-symmetry is stated correctly: for both accepted pairs and every
quoted `L`, `counts_J(S)[p] = counts_{J'}(S)[rev p]` for every `J` with
`|J| <= r`. I checked both sides independently: all order-`<= r` marginals of
`S` and `g` agree (exhaustively over subsets of `[0,L-1]`), and equivalently
the profile identity above holds; in particular every lag matrix of `S` is
symmetric for `k = 0..L-1`, which is Lemma Rev's form of the same condition.
I also confirmed the supporting facts by my own computation: `g in rot(rev S)`
and `S` chiral, both primitive, `S` in `C_506(L)` (singleton fibre by
exhaustive Parikh enumeration: 20 words for the length-6 pair, 924 for the
length-12 pair), and the first difference at order `r+1` exactly at
`J = (0,1,3)` with the `AAA` cell `1` vs `0`, and at `J = (0,1,2,4)` with the
`AAAA` cell `1` vs `0`, at both quoted `L` each.

## 4. Item 3 - R3

"Distinct `(L-1)`-windows" is now labelled a sufficient condition in the note
(census paragraph, §3.3) and in the shipped verifier docstring, which adds
"not necessary, e.g. `AAC` at `L = 2`". Both labels are correct: I verified
exhaustively for `h <= 8`, `L <= 5` that every primitive necklace with
distinct `(L-1)`-windows has a singleton own-length fibre (the simple de
Bruijn cycle argument of §3.3), and that `AAC` at `L = 2` has a singleton
fibre although its 1-windows repeat.

The `[D]` docstring now matches the code: it says "at `h = 12, L = 7` the
width-7 spectrum fibre of `CAACAAACAAAA` has exactly two classes, `[S]` and
`[reverse S]`", and the code has `S = "CAACAAACAAAA"`, `L = 7`. My
independent exhaustive computation over the 220 words with that Parikh
vector gives exactly the two classes `[S]` and `[rev S]` (`S` chiral), so the
instance is not in `C_506(7)`, as the note says.

## 5. Item 4 - reversal is not a symmetry of the read law

Recomputed exactly with the literal 4-letter law `q_W(y) = (1/h) sum_r
prod_i K(W_{r+i}, y_i)`, `K(a,a) = 19/20`, `K(a,b) = 1/60`:

* `K` is symmetric and invertible (`M(a,a) = 59/56`, `M(a,b) = -1/56`,
  `M K = I`).
* `q_{rev W}(y) = q_W(rev y)` for every read `y` (all 256, 1024, 4096 and
  16384 reads at the four quoted lengths). So reversal is a *pushforward*
  symmetry, not an equality of laws.
* For `S = AACACC` at `L = 4`, `q_S` and `q_{rev S}` differ on **exactly 40
  of the 256 reads**, as the audit says. At the other quoted lengths:
  288 of 1024 (`L = 5`), 600 of 4096 (`L = 6`) and 2760 of 16384 (`L = 7`)
  for the two pairs.
* The own-length spectrum is recovered from `q` exactly by the inverse
  channel, and `D_4(AACACC) != D_4(rev AACACC)`, so `rev S` is a genuine
  wrong candidate. For an achiral word the laws agree (`AACC` vs its
  reversal at `L = 3`).

The precise general statement is `q_W = q_{rev W}` iff `D_L(W)` is
reversal-invariant (since `q` determines `D_L`, and `D_L(rev W)` is the
reversed multiset). The quoted pairs are chiral and fail this, with the
counts above.

## 6. Item 5 - residual sentences, and repairs

Three sentences in the note still stated the unrepaired corollary or an
overclaim that the audit missed:

1. §0: "the two accepted pairs happen to be blind everywhere (verified
   finite)". This is false: the pairs differ from each other already at order
   `r+1`. I checked the three charitable readings (equality at every shape,
   equality at every shape up to pattern reversal, self-symmetry at every
   shape): none holds for either pair. **R-R2:** replaced by "blind at every
   shape of order `<= r` (verified finite; the first difference is at order
   `r+1`)".
2. §6 ledger Result: "reversal pairs are blind at every reflection-closed
   family, at every fixed order" - the unqualified corollary. **R-R1:**
   qualified by "for statistics invariant under pattern reversal".
3. §6 ledger Result: "Both accepted blind pairs ... are reversal pairs and
   blind at all shapes". **R-R2:** "blind at every shape of order `<= r`
   ... with the first difference at order `r+1`".

I also qualified the audit's ledger summary of the question
("reflection-closed families are blind" -> "with reversal-invariant
statistics are blind"). Attributed quotations of the original claim (for
example the audit §1 "It claims four things: ... Corollary R1
(reflection-closed families are blind ...)") are left as records of what was
claimed and refuted, not as assertions.

After these repairs, no assertion in the note, the audit or the O7 entry
states the unrepaired corollary or an overclaim; Lemma W and O7 stay
**OPEN** in all three documents, and the `r = 4` question is neither proved
nor refuted there.

## 7. What remains

Nothing here changes a mathematical verdict of the audited note: R1's
repaired form, R2 and R3 are correct, and the audit's read-law item is exact.
The residual repairs are textual. Lemma W and O7 remain **OPEN**; the
fixed-order-`r = 4` question remains open in both directions. The note and
the audit are not merged into `optimal-noisy`, so the gap map keeps its
labels.

## 8. Ledger

**Question.** Re-audit only the repairs R1-R3 of
[b-gt-l-lemmaw2-audit-506.md](b-gt-l-lemmaw2-audit-506.md) (branch
`research/506-s50-bgtlw4audit-20261215`, `094190c5`), and re-check the
read-law item (reversal not a symmetry, `40` of `256` reads at `L = 4`), with
my own proof and my own exact computation.

**Result.** PASS after repairs R-R1/R-R2. The repaired Corollary R1
(reflection-closed family plus statistic invariant under pattern reversal)
is true, proved by reindexing and checked exactly with the read law at
`n = 1, 2`; the unrepaired form is false also on my own example
`AACCAC`, `L = 4`, `F = {[0,3]}`, with `AACCAC` an in-class truth. The self-
symmetry of both accepted pairs holds for every `J` of size `<= r`, all lag
matrices are symmetric, `g in rot(rev S)`, the fibres are singleton, and the
first difference is at order `r+1` at the stated `J` with the stated cells.
Distinct `(L-1)`-windows is sufficient (checked exhaustively) and not
necessary (`AAC` at `L = 2`); the `[D]` docstring matches the code
(`CAACAAACAAAA`, `L = 7`). `q_{rev W} = q_W(rev y)` exactly, `q_S` and
`q_{rev S}` differ on exactly 40 of 256 reads at `L = 4`, and `q` determines
`D_L`, so `rev S` is a genuine wrong candidate. Three residual sentences
("blind everywhere", the unqualified ledger corollary, "blind at all
shapes") were repaired. Lemma W and O7 stay OPEN.

**Epistemic class.** Independent re-audit of a research note's repairs: exact
finite computation (my checker) plus a hand-checked elementary proof of the
repaired corollary. No new general theorem beyond that confirmation, no Lean,
no general lower bound, no milestone completion. The audited note's claims
remain labelled un-audited in the gap map until the audit (and this
re-audit) are merged and accepted.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; circular words; single-strand oriented uniform-start reads;
`C_506`, `N*` and Definition P/V of composition3; Theorem R and Lemma Rev as
merged statements.

**Evidence.** [verify_506_b_gt_l_lemmaw2_reaudit.py](verify_506_b_gt_l_lemmaw2_reaudit.py)
(55,155 exact checks, blocks `[A]`-`[F]`, no shared code); the branch
verifier run once to confirm `544,211`; the note, the audit and the O7 entry
read in full.

**Failed approaches.** A search for a counterexample to the unrepaired
Corollary R1 at `h <= 5` found none (the first hits are at `h = 6`), so the
example cannot be pushed to smaller words in the binary alphabet. Reading
"blind everywhere" charitably under three interpretations all failed (§6),
which is why it was repaired rather than reinterpreted.

**Recommended next packet.** As before: attack Lemma W outside the
obstructed families - an adaptive-order `O(nL)` statistic at order `>= 4`
with uniform `C N*` noncentrality, an exact `O(nL)` word-RAM algorithm for a
global LLR-type statistic, or a span-`L` functional with per-read variance
`o(V^L)`. Separately, extend the repeated-window order-4 search beyond
`h <= 14`, `L <= 8`, or prove order-4 determination on a regime. Formalising
the repaired Corollary R1 as the exact limitation of reversal-invariant
checks would also be a small, self-contained Lean target.

**Branch and commit.** `research/506-s50-bgtlw4reaudit-20261215`, based on
`origin/research/506-s50-bgtlw4audit-20261215` at `094190c5`; merging it into
`origin/optimal-noisy` is clean (`git merge-tree --write-tree` exits `0` with
no conflicts). This note, the checker and the repairs are committed on it
(signed; see branch history). Not merged into `optimal-noisy` or `main` by
this packet.
