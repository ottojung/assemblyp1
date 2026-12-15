# Focused re-audit of the R-QS and R-IM repairs (BLOCK-SUM note, #506 milestone 2, exactly `eps = 1/20`)

Status: **research re-audit note.** Packet `blocksumreaudit` (issue
#506, milestone 2), branch
`research/506-s50-blocksumreaudit-20261215`, based on
`origin/research/506-s50-blocksumaudit-20261215` (`c93f1fa3`), which
is the repaired note commit `3a53a18a` on top of `8e460b0b`
(`origin/optimal-noisy` at `6e26fab9`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) —
exactly `eps = 1/20` symmetric substitution, primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads
of common length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output. No other noise rate is considered; no general lower bound and
no milestone completion is claimed.

Re-audited: **only** the repairs R-QS and R-IM that
[x10-r1-blocksum-audit-506.md](x10-r1-blocksum-audit-506.md) applied to
[x10-r1-blocksum-506.md](x10-r1-blocksum-506.md), plus their citations
(including [m2-gap-map-506.md](m2-gap-map-506.md)) and the invariance
of Theorem EQUIV-BLOCK.

Independent checker:
[verify_506_x10_r1_blocksum_reaudit.py](verify_506_x10_r1_blocksum_reaudit.py)
(written from the definitions; shares no code with
`verify_506_x10_r1_blocksum.py` or
`verify_506_x10_r1_blocksum_audit.py`; standard library only; exact
integers and `Fraction`; no randomness; no floating point in any
decision; **907,078 exact checks**, all pass).

## 0. Verdicts

| Item | Verdict | Summary |
|---|---|---|
| 1. R-QS: Lemma QS in repaired form; expectation form gone | **PASS** | The worst-case-query bound `q >= (1-delta)M - 1` is true; the all-background-path proof is re-derived and checked per seed on every small decision tree. The note records the expectation form only as refuted (permutation search, `(M+1)/2` expected queries at `delta = 0`). |
| 2. R-IM: Lemma IM non-adaptive; adaptive no longer claimed; `O(nL log L)` remark | **PASS** | `q >= (M-1)/2` is true (the bound is not tight: the exact threshold is `ceil(M/2)`, proved and enumerated below). Adaptive intervals appear only in the remark; binary search takes `ceil(log2 M)` measurements; the `O(nL log L)` cost from reads is correct. |
| 3. Citations of QS/IM in note, audit and gap map; no conclusion on refuted forms | **PASS with one wording repair** | The note and audit cite only the repaired forms (the audit records the refuted forms as refuted). One gap-map sentence was repaired to say `non-adaptive`. `H_SUM^eta` openness and O3 OPEN do not depend on QS/IM at all. |
| 4. Theorem EQUIV-BLOCK and its corollary unchanged | **PASS** | Sections 2 and 3 are byte-identical between `8e460b0b` and the repaired note; both directions are re-brute-forced independently (45,720 + 6,584 exact checks). |

## 1. Item 1: R-QS

Repaired statement (note §5.1): *Deterministically every certificate
makes at least `M-1` queries in the worst case. Randomized form: an
algorithm making at most `q` queries on every run (every `a0`, every
seed) and correct with probability `>= 1-delta` for every `a0`
satisfies `q >= (1-delta)M - 1`.*

**Own proof.** Fix a seed and let `Q_bg` be the query set on the
all-background path (every answer `B_J`). Every `a0` outside `Q_bg`
produces exactly that transcript, so this seed outputs one fixed class
and is correct for at most one `a0` outside `Q_bg`, plus the queried
classes: `|correct(seed)| <= |Q_bg| + 1 <= q + 1`. Summing
`Pr[correct | a0] >= 1-delta` over all `M` values gives
`M(1-delta) <= E|correct| <= q + 1`, i.e. `q >= (1-delta)M - 1`. The
deterministic case is the same argument at `delta = 0` on the
all-background path. `[]`

**Checks** (checker [C]). Exhaustive enumeration of every
deterministic equality-query decision tree for `M <= 4` (including
unreachable yes-branches): the per-seed bound `|correct| <= |Q_bg|+1`
holds for every tree, every tree correct for all `a0` has worst-case
depth `>= M-1`, and the minimum is exactly `M-1`. The recurrence
`best(S) = 1 + min_{J in S} best(S \ {J}) = |S| - 1` is checked for
`M <= 8`, the algebra `M(1-delta) <= q+1 => q >= (1-delta)M-1` for
`M <= 12` and `delta` in eighths, and the counterexample
`E[queries] = (M+1)/2` by enumerating all permutations for `M <= 7`
(exact `Fraction`; `(M+1)/2 < M-1` exactly for `M >= 4`).

**Expectation form.** The note states it only as false (checked
textually: no "expected number of queries" claim survives; the
refutation is recorded). PASS.

## 2. Item 2: R-IM

Repaired statement (note §5.2): *For a fixed set of `q` interval
measurements to identify `a0` for every `a0`, `q >= (M-1)/2`;
evaluated one by one from `R`, this is `Omega(ML) = Omega(L^2/b)`
operations.* Remark: adaptive binary search locates `a0` in
`ceil(log2 M)` idealized measurements, but presupposes `R`; from reads
this is `O(nL log L)`.

**Own proof of the counting bound.** A fixed set of `q` intervals has
at most `2q+1` atoms, and the answers depend on `a0` only through its
atom, so identifying `a0` among `M` classes needs `2q+1 >= M`, i.e.
`q >= (M-1)/2`. `[]`

**The bound is not tight (observation, proved here).** For `q >= 1`
the two extreme atoms `(-inf, ...)` and `(..., +inf)` both carry the
empty membership pattern, so at most `2q` distinct patterns are
realizable; hence `M <= 2q`, i.e. `q >= ceil(M/2)`. Exhaustive search
over interval multisets confirms the exact minimum is `ceil(M/2)` for
`M <= 8`. This sharpens, but does not contradict, the note's weaker
claimed bound `(M-1)/2`.

**Checks** (checker [D]). The `2q+1` atom bound for all interval
multisets with `M <= 8`, `q <= 3` (realized maximum `min(M, 2q)`);
no separating set with `2q+1 < M` for `M <= 9`; the arithmetic
identity `min{q : 2q+1 >= M} = ceil((M-1)/2)` for `M <= 1000`; exact
minimum `ceil(M/2)` for `M <= 8`; binary search identifies every `a0`
with worst case exactly `ceil(log2 M)` for every `M <= 1024`.

**Adaptive form.** It is no longer claimed as a lower bound: the note
says explicitly that the atom bound does not cover adaptive choice and
records the `ceil(log2 M)` binary search. Checked: every occurrence of
"adaptive" in the note is either the remark, the §5.3 clarification
("adaptive case ... only in the idealized model and only given `R`"),
or the §0/§6/§8 summaries that say adaptive measurements presuppose
`R`.

**The `O(nL log L)` remark.** An interval measurement is a contiguous
sum of `R`, computable from a read by prefix sums in `O(L)`
(BOUNDARY); `log2 M = O(log L)` measurements per read give
`O(nL log L)` for `n` reads, the same order as the FFT upper bound. No
`O(nL)` branch algorithm follows. Correct as stated.

*Precision note on the cost clause.* "Evaluated one by one from `R`,
this is `Omega(ML)`" is correct for the evaluation mode with one
prefix scan per measurement. It is not a lower bound once prefix sums
of `R` are shared: `O(L)` preprocessing answers every interval in
`O(1)`, which is exactly the note's own next sentence ("`BLOCK-SUM`
evaluates the `M` disjoint block intervals in `O(L)` from one prefix
scan of `R`"). The counting bound is unaffected.

## 3. Item 3: citations and dependencies

- **Note.** QS/IM are cited in §0, §5.1-§5.4, §6 and §8. Every
  citation is the repaired form: worst-case query count for QS;
  non-adaptive intervals for IM; adaptive intervals only as
  presupposing `R`. Checked textually and by reading all occurrences.
- **Audit.** The audit cites the refuted forms only as refuted
  ("FAIL as written → PASS with repair R-QS/R-IM"), and the repaired
  forms as the verdicts. That is the correct audit record.
- **Gap map.** The `BLOCK-SUM` progress paragraph said "`q` interval
  measurements have at most `2q+1` atoms", which is false for
  adaptive intervals. Repaired by one word to "`q` non-adaptive
  interval measurements" (this branch). Everything else in that
  paragraph already cites the repaired forms.
- **No conclusion depends on the refuted forms.** `H_SUM^eta`
  openness comes from §3 (sandwich + `Theta(n0)` replication), which
  cites neither QS nor IM. O3 OPEN is a leaf-status statement of the
  gap map that does not derive from QS/IM. The `O(1)`-class
  insufficiency follows from the deterministic (and worst-case
  randomized) QS form; the interval route is ruled out only in the
  non-adaptive model, and the adaptive route is explicitly not ruled
  out but presupposes `R`. "No avoidance proved" still holds.

## 4. Item 4: Theorem EQUIV-BLOCK and Corollary EQUIV-ALL-B unchanged

Textual: the repair commit `3a53a18a` touches only §0, §5, §6 and §8;
§2 (Theorem EQUIV-BLOCK, both directions, Corollary EQUIV-ALL-B, the
average-case caveat) and §3 are byte-identical between `8e460b0b` and
the repaired note.

Independent brute force (checker [A], [B], written from the
definitions):

- [A] forward: for `L <= 4` all `p, q`, `b = 1..4`, both balanced
  placements, and patterned `L = 5, 6`, the encoded read is built by
  the §2.1 formula, `F_a` and the class sums are computed cyclically
  from the triple definition, and the isolation claim is checked:
  `S_{J_k} = c_k` and `F_{a'} = 0` for every other `a' in J_k`
  (45,720 checks).
- [B] reverse: for `L = 2..6` all reads `u`, `x in {1,2,3}`,
  `b = 1..3`, both placements, the split identity
  `R(s) = lin(v,u,s) + lin(u,v,L-s)` and `S_J = sum_{a in J} R(x+a)`
  against the triple definition (6,584 checks).

Both pass, so the repairs did not change the theorem or its corollary.

## 5. Finite evidence

`python3 docs/research/verify_506_x10_r1_blocksum_reaudit.py`
(standard library, exact integers and `Fraction`, no randomness;
**907,078 exact checks**, all pass):

| Section | Checks |
|---|---|
| [A] EQUIV-BLOCK forward isolation | 45,720 |
| [B] EQUIV-BLOCK reverse split and class sums | 6,584 |
| [C] QS: tree enumeration, recurrence, algebra, permutation search | 267,019 |
| [D] IM: atom bound, separation, binary search | 587,749 |
| [T] textual: only repaired forms cited | 6 |

Finite checks are evidence for the listed instances only; the
universal statements are proved in §§1-2 above and in the note.

## 6. Ledger

- **Question.** Re-audit at exactly `eps = 1/20` the repairs R-QS and
  R-IM applied by the audit of the `BLOCK-SUM(b)` EQUIV note: are the
  repaired lemmas true, is the refuted expectation/adaptive form gone
  everywhere, do any conclusions depend on it, and is EQUIV-BLOCK
  unchanged?
- **Result.** R-QS **PASS** (worst-case bound proved and checked;
  expectation form only recorded as false). R-IM **PASS**
  (non-adaptive bound proved; exact threshold `ceil(M/2)` observed;
  adaptive form only a remark; `O(nL log L)` remark correct).
  Citations **PASS** with one gap-map wording repair. EQUIV-BLOCK and
  its corollary **PASS** (byte-identical sections, independent brute
  force). `H_SUM^eta` stays **OPEN**, O3 stays **OPEN**, no milestone
  completion.
- **Epistemic class.** Research re-audit. The repaired lemmas are
  proved here again and in the note; finite checks are verified-finite
  evidence for the listed instances; the `ceil(M/2)` sharpening is a
  proved observation, not a change to the note's claims. No
  Lean/kernel check.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; `R1 (3C)`
  at `h = L = B`, `L > L1`, `x in [1,B0]`; fixed `b`; the answer-oracle
  models QS/IM as stated (not word-RAM lower bounds); word size
  `Theta(log(nL))`.
- **Evidence.** §§1-4; checker
  [verify_506_x10_r1_blocksum_reaudit.py](verify_506_x10_r1_blocksum_reaudit.py)
  (907,078 exact checks); `python3 scripts/check-research-docs.py`;
  `git merge-tree` into `origin/optimal-noisy` (recorded at commit
  time).
- **Failed approaches.** None of the re-audited claims failed. One
  self-inflicted checker error (partition by class count vs. block
  size) and one over-strong verifier assertion (exact achievability at
  `ceil((M-1)/2)`) were corrected during the re-audit; the latter
  produced the `ceil(M/2)` sharpening.
- **Recommended next packet.** (a) `H_SUM^eta` at exactly `n0` reads:
  `O(nL)` or EQUIV-strength; (b) the average-case route within the
  read law; (c) a length-`h` accepting certificate for `B > L`;
  (d) `X9'` on `R1reg \ W_R1`. Merge the repaired blocksum note into
  `optimal-noisy` once reviewed.
- **Branch and commit.**
  `research/506-s50-blocksumreaudit-20261215`, based on
  `origin/research/506-s50-blocksumaudit-20261215`; signed commit
  (Otto Jung, GPG `-S`, co-authored by the managed agent identity);
  pushed to origin (verified with `git ls-remote`); no merge into
  `main`; no GitHub post.
