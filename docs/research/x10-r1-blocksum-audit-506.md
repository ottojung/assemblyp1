# Independent audit of the `BLOCK-SUM(b)` EQUIV note (x10-r1-blocksum-506.md, #506 milestone 2)

Audited note: [x10-r1-blocksum-506.md](x10-r1-blocksum-506.md) on branch
`research/506-s50-blocksum-20261215` at `8e460b0b` (base
`origin/optimal-noisy` at `6e26fab9`). The author of this audit wrote
none of the audited note.
Audit branch: `research/506-s50-blocksumaudit-20261215`, based on
`8e460b0b` (the merge of `origin/optimal-noisy` is a no-op: the audited
branch is already based on its tip).
Independent checker: [verify_506_x10_r1_blocksum_audit.py](verify_506_x10_r1_blocksum_audit.py)
(written from the definitions; shares no code with
`verify_506_x10_r1_blocksum.py`; arithmetic class indices cross-checked
against the materialized partition; both balanced placements tested).

Scope lock honored: exactly `eps = 1/20`, the `R1 (3C)` slice
`h = L = B`, common read length `L`, estimator gets neither `h` nor
`B`, worst-case word-RAM `O(nL)`. No general lower bound and no
milestone completion is claimed; `H_SUM^eta` computability remains
open.

## 0. Verdicts

| Item | Verdict | Summary |
|---|---|---|
| (0) Merged definitions and imports at audited scope | **PASS** | `BLOCK-SUM(b,B0)`, `BIN-CORR`, `H_SUM^eta` (branch scale, R-H1), `n0`, `F_a`, `A_x`, the spaced encoding (§2.1 of [x10-r1-hsum-506.md](x10-r1-hsum-506.md)), BOUNDARY/SANDWICH, `CHI_u`, `(P-sound)`/`(P-complete)` all agree with the merged notes and their audits/re-audits (§1). |
| (1) Theorem EQUIV-BLOCK, forward: legal `BLOCK-SUM` instance, one read suffices, `O(L)` reduction | **PASS** | Re-derived by hand (§2) and brute-forced independently (checker [A]: exhaustive `L <= 4`, patterned to 8, `b = 1..7`, both placements, `S = 2` residual included; [A2] branch scale `L = 5001`; [A3] `L = 60, 120`). The encoded string is a legal binary read, `v` is by definition `u & shift_1(u)`, `Lambda = O(bL)`, values fit one word under the audited convention. |
| (2) Theorem EQUIV-BLOCK, reverse: profile split + prefix sums | **PASS** | Split identity and `S_J = sum_{a in J} R(x+a)` re-derived and brute-forced (checker [B]: 17,408 instances; BOUNDARY (i)-(iii) including hole correction). Two `BIN-CORR` calls + `O(L)` scan + `O(L)` prefix sums. |
| (3) Corollary EQUIV-ALL-B: `b >= 2` no easier than `b = 1` | **PASS** | Immediate from (1)+(2) for every fixed `b >= 1`; the forward direction uses only anchor `x = 1`. |
| (4) Restricted model QS: `Omega(M)` class-sum queries | **Deterministic PASS; randomized FAIL as written → PASS with repair R-QS** | The expected-query claim is false: random-permutation search uses `(M+1)/2` queries in expectation at `delta = 0` (checker [D6]). Repaired to the worst-case-query bound `q >= (1-delta)M - 1` with the all-background-path proof (§4). `O(1)`-class insufficiency conclusion unchanged. |
| (5) Restricted model IM: `q >= (M-1)/2` interval measurements | **Non-adaptive PASS; adaptive FAIL as written → PASS with repair R-IM** | The `2q+1` atom bound holds for fixed interval sets (checker [D7b], enumerated). Adaptively the claim is false: binary search locates the spike in `ceil(log2 M)` idealized measurements (checker [D7a]). Repaired: non-adaptive statement kept, adaptive remark added — measurements presuppose `R`; from reads each costs `O(L)`/read via BOUNDARY, total `O(nL log L)`, no better than FFT (§5). |
| (6) `H_SUM^eta` stays open; no lower bound or closure claimed | **PASS** | §3 sandwich reasoning re-checked against Theorem SANDWICH (re-audit PASS): `H_SUM^eta` solves `BLOCK-SUM` only at the `Theta(n0)` replication factor; EQUIV-BLOCK neither proves nor refutes it. No word-RAM lower bound is claimed anywhere (repairs now also note the `§2.1`-transfer needs a model closed under the encoding). |
| (7) Avoidance on `R1 (3C)`; `CHI_u` role | **PASS (no avoidance proved, as stated)** | `CHI_u` gives `(P-sound)` unconditionally in `O(nL)` but does not supply the stage-1 `argmax` for `(P-complete)` (sound note Theorem CHI, §0.2). No other `O(nL)` certificate for `(3C)` is proved in the merged notes. See §7 for the precise milestone-2 consequence. |
| (8) Branch verifier | **PASS (re-run)** | `verify_506_x10_r1_blocksum.py`: 1,000,093 exact checks pass, as claimed in the note §7. My independent checker passes 22,611,943 exact checks (§8), including counterexamples to the two flawed as-written claims. |

Two load-bearing-in-their-own-lemmas flaws were found, both confined
to `§5`: the randomized half of Lemma QS (expectation form) and the
adaptive half of Lemma IM. Neither is used by Theorem EQUIV-BLOCK,
and both downstream conclusions (`O(1)` classes insufficient;
no avoidance proved) survive the repairs. Repairs R-QS and R-IM are
applied to the audited note on this branch (signed commit above).

## 1. Item (0): merged definitions and imports — PASS

Checked against the merged notes on `origin/optimal-noisy`:

- **`BLOCK-SUM(b,B0)`** ([x10-r1-hsum-branch-506.md](x10-r1-hsum-branch-506.md) §5, verbatim in the audited note §1.2): given `L`, `x in [1,B0]`, `b >= 1`, binary read `u` of length `L`, output all `M = ceil((L-2)/b)` exact class sums `S_J` in worst-case `O(L)` time and `O(L)` extra space. Objects `v_t = u_t u_{t+x}`, `R(s)`, `A_x = Z_L \ {0,-x}`, `F_a(u) = R(x+a)`, balanced consecutive partition (I-PART, both placements) agree with the branch note §§1.2-1.3 and its audit/re-audit (BOUNDARY, SANDWICH, M-CONST PASS with repairs R-B1..R-B4, R-R1..R-R3).
- **`BIN-CORR`** ([x10-r1-hsum-506.md](x10-r1-hsum-506.md) §1.3): given `p,q in {0,1}^L`, compute `c_k = sum_{i=0}^{L-1-k} p_i q_{i+k}` for all `k`. Linear-time BIN-CORR `=` linear-time binary cyclic correlation `=` linear-time binary polynomial multiplication (standard; imports r1sound §3.0: no linear algorithm known, no general word-RAM lower bound known).
- **`H_SUM^eta(b,B0)`** (branch scale, audit repair R-H1): `m = n0(L,u) = ceil(C_s L (u + ln L))`, `C_s = 10^7 b^2`, `eta = 3/(20b)`, `O(mL)` time, `O(L)` extra words, inputs `(reads, L, x, b)`. Agrees with hsum §1.3, branch §1.2, and the hsum-eta note/audit (sampling counts are sufficient-condition counts, not lower bounds — imported at exactly that scope in the audited note §6).
- **Spaced encoding** (hsum §2.1, audited PASS in [x10-r1-hsum-audit-506.md](x10-r1-hsum-audit-506.md) items (2a)/(2b)): `S(b)` smallest even `> b`, `beta = SL + S + 2`, `Lambda = max(beta + 2SL + b + 16, L1 + 2)`, block `A` spacing `S`, block `B` at `beta`, anchor `x = 1`, targets `a_k = beta - 1 + Sk`. The audited note's §2.1 re-derives it for block sums; placement-independence (R-H2) is used correctly — isolation needs only consecutiveness and `|J| <= b`.
- **`R1 (3C)`** (sound note §0.0): primitive three-`C` word family at the slice `B = L`, `h = L`, gaps `(x, a, L-x-a)`, `1 <= x <= B0`, `B0 < a, L-x-a < L-B0`; distinct from `R1reg` (O3 proper). The audited note's `§§1.4, 6` use it at exactly this scope.
- **`CHI_u` / Definition P** (sound note §0.2, Theorem CHI): deterministic `O(nL)` verifier; `(P-sound)` unconditional; completeness on `R1` at `h = L`. The audited note's §6 cites it correctly (soundness only, no `argmax`).
- **Imports (I-EQUIV, I-BOUNDARY, I-SANDWICH, I-KINDS, I-PART)**: each used at its audited scope. I-EQUIV's forward direction is the encoding above; I-BOUNDARY (iii) `S_J = sum_{a in J} R(x+a)` is what the reverse direction consumes; I-SANDWICH supplies the `Theta(B0 n0)` factor in §3; I-KINDS supplies the named upper-bound shapes in §4. No import is stretched.

## 2. Item (1): EQUIV-BLOCK forward — PASS

Claim: assuming `BLOCK-SUM(b,B0)` in worst-case `O(L)` (fixed `b,B0`),
`BIN-CORR` is in worst-case `O(L)`. Hand re-derivation (audited note
§2.1), point by point against the audit questions:

- **Legal instance.** The encoding outputs one binary word
  `u in {0,1}^Lambda` with `Lambda > L1` (for `L > L1`; the
  `L <= L1` case is naive `O(L^2) <= L1 * L`). `BLOCK-SUM`'s input
  spec is any binary read of length `Lambda` with anchor
  `x = 1 in [1,B0]` (`B0 >= 1`); no membership in `R1 (3C)` is
  required, exactly as in the audited hsum §2.1 scope argument.
  `v_t = u_t u_{t+1}` is then by definition `u & shift_1(u)` for
  this legal read and `x = 1` — there is no extra constraint to
  satisfy. Checker [A] verifies the support of `v` exactly:
  `{S i : p_i = 1}`, plus `{S i + 1 : p_{i+1} = 1}` when `S = 2`.
- **One read suffices.** `BLOCK-SUM` is per-read by definition; all
  `L` targets `a_k` lie in the single encoded read's lag set
  `A_1 = {1, ..., Lambda-2}` (checker [A2] at branch scale,
  all `k`). No replication is used in this direction (contrast
  the `Theta(n0)` replication in the `H_SUM^eta` sandwich).
- **Isolation.** Targets differ by `S > b >= |J|`, classes are
  consecutive, so at most one target per class [A]/[A2].
  For `a' in J_k`, `|a' - a_k| <= b-1 < S`; the third position
  `s = Si + 1 + a'` satisfies `s >= beta - b + 1 > SL + 1`
  (outside block `A`) and `s <= S(L-1) + a_k + b < Lambda` (no
  wrap) — both inequalities checked exactly at `L = 5001` for
  `b in {1,2,3,7,100,5001}` in [A2], and the conclusion
  `F_{a_k} = c_k`, `F_{a'} = 0` (`a' != a_k` in class) brute-forced
  from the triple definition in [A]/[A3]. The `S = 2` (`b = 1`)
  residual terms land at odd `B`-offsets where `u = 0`; classes
  are then singletons. `S_{J_k} = c_k` follows.
- **Cost `O(L)`.** Building `u` is `O(Lambda)`; `Lambda = O(bL)`
  with `S <= b+2` (checker [F]: `Lambda <= 8bL` on samples;
  analytically `3SL + S + b + 18`); partition boundaries and the
  monotone target sweep are `O(Lambda)`; `c_k <= L` and class
  sums `<= bL` fit one word under the audited word convention
  (`w = Theta(log(nL))`, polynomial values), and under any
  convention a constant number of words. Total `O(Lambda) = O(L)`
  worst case, `b` fixed. The reduction is clean.

## 3. Item (2): EQUIV-BLOCK reverse — PASS

Given `u, x, b`: form `v_t = u_t u_{t+x}` in `O(L)`. The cyclic
profile splits as
`R(s) = lin(v,u,s) + lin(u,v,L-s)` (`s >= 1`; second term empty at
`s = 0`): the first sum is `t <= L-1-s`, the second reindexes
`t = L-s + j` to `sum_j u_j v_{j+L-s}`. Each is a `BIN-CORR` call on
length-`L` binary inputs, `O(L)` by assumption (ii). Class sums are
then `S_J = sum_{a in J} R(x+a)` (BOUNDARY (iii), re-audited PASS
and re-verified here in [B], including the hole correction in (ii)
and both partition placements). Total `O(L)` time and space.
Checker [B] verifies the split, (i)-(iii), and block sums against
the direct triple definition on 17,408 instances.

Corollary EQUIV-ALL-B (§2.3) follows immediately: every fixed
`b >= 1` is EQUIV-strength. §2.4's average-case caveat is honest
and correctly scoped: EQUIV-BLOCK governs the all-inputs problem;
a hypothetical `O(L)`-time algorithm exact only on
high-probability reads is not excluded and none is constructed.

## 4. Item (4): Model QS — deterministic PASS, randomized repaired (R-QS)

Deterministic part: correct. Singleton yes/no queries, adaptive:
after `M-2` background answers two unqueried classes remain with
identical transcripts; `M-1` worst-case queries are necessary and
sufficient.

Randomized part **as first written** ("expected number of queries
`>= (1-delta)M - 1`") is **false**: query classes in uniformly
random order until the spike appears. Error is `0`, and for every
`a0` the expected number of queries is `(M+1)/2`, which is
`< M - 1 = (1-0)M - 1` for all `M >= 4` (checker [D6] enumerates
permutations for `M <= 7`). The proof's flaw: it bounds the number
of correct `a0` values along a *path* by `|Q|+1` with `Q` the
queried set *on that path*, then averages as if `E|Q|` were the
expected query count under uniform `a0`; the two differ
(permutation search: all-background path queries all `M` classes,
expected queries `(M+1)/2`).

**Repair R-QS** (applied to the note): the randomized claim now
bounds the worst-case query count: an algorithm making at most
`q` queries on every run, correct with probability `>= 1-delta`
for every `a0`, satisfies `q >= (1-delta)M - 1`. Proof via the
all-background path `Q_bg` (per seed at most `|Q_bg|+1 <= q+1`
values of `a0` correct; sum over `a0`). Checker [D3] verifies the
bound algebra exactly; [D6] certifies the counterexample. The
consequence used downstream — `O(1)` chosen class sums (worst-case
query count `O(1)`) succeed with probability at most
`(O(1)+1)/M` for uniform `a0`, hence cannot locate the spike —
is unchanged.

## 5. Item (5): Model IM — non-adaptive PASS, adaptive repaired (R-IM)

Non-adaptive part: correct. A fixed set of `q` intervals induces
at most `2q+1` atoms (membership patterns) on the lag line;
identifying `a0` among `M` classes for every `a0` needs distinct
atoms for distinct classes, so `2q+1 >= M`, `q >= (M-1)/2`
(checker [D7b] enumerates interval multisets for `M <= 8`,
`q <= 3`: atom counts `<= min(M, 2q+1)`; [D1] checks
`min q = ceil((M-1)/2)`).

Adaptive part **as first written** ("`q` intervals (adaptive) have
an arrangement with at most `2q+1` atoms … `q >= (M-1)/2`") is
**false**: there is no single arrangement when intervals are
chosen adaptively. Binary search — query `[lo,mid)`, recurse —
locates `a0` in `ceil(log2 M)` idealized measurements
(checker [D7a], verified for `M` up to 1024, every `a0`).

**Repair R-IM** (applied to the note): Lemma IM is now stated for
fixed (non-adaptive) sets, with an adaptive remark: adaptive
idealized measurements presuppose `R`; computed from the reads,
each interval sum costs `O(L)` per read by BOUNDARY (ii), so
adaptive search over `n` reads costs `O(nL log L)` — no better
than the FFT upper bound — and the idealized background-plus-spike
model is first-order, so no `O(nL)` branch algorithm follows.
`§5.3` is clarified likewise (per-path support count; interval
measurements are the `§5.2` adaptive case). The note's closing
point in §5.2 — the obstruction is producing `R`, not the interval
sums — stands, now without the false adaptive lower bound.

## 6. Item (6): `H_SUM^eta` openness, no lower bound, no closure — PASS

Re-checked against Theorem SANDWICH (branch note §3, re-audit
PASS): `BLOCK-SUM => H_SUM^eta` (exact per-read sums, `O(mL)`);
`H_SUM^eta => BLOCK-SUM` only at `O(n0 L)` per read via equal-reads
rounding (`|J| eta <= 3/20 < 1/2`; checker [G] re-verifies rounding
recovery at worst-case `±eta` for `b < 400`, including the `m = 1`
collapse that R-H1 excludes by the branch-scale restriction).
Hence an `O(nL)` `H_SUM^eta` algorithm would give `BLOCK-SUM` in
`O(n0 L) = O(b^2 L^2 (u + ln L))`, which does not contradict the
known `O(L log L)` FFT bound and does not prove EQUIV-strength;
the `Theta(n0)` replication factor is the only slack, and whether
it is real is open. The note claims no word-RAM lower bound, no
`H_SUM^eta` algorithm, and no milestone completion; the gap-map
O3 entry is progress-only ("no leaf changes status; O3 stays
OPEN"), consistent with all of the above. (Minor wording repair
in §5.4: the "`§2.1` transfer" sentence now requires a model
closed under the encoding.)

## 7. Item (7) and the milestone-2 consequence, plainly

`CHI_u` gives `(P-sound)` unconditionally in `O(nL)` and nothing
toward `(P-complete)`: it verifies a produced candidate; it does
not produce the stage-1 `argmax_J X_J`. The audited note's §6 is
correct that no avoidance of `BLOCK-SUM` on `R1 (3C)` is proved:
`O(1)`-class certificates fail in Model QS (R-QS); non-adaptive
interval certificates fail in Model IM (R-IM); adaptive idealized
intervals presuppose `R` and cost `O(nL log L)` from reads;
randomized sketches with proved branch-scale error would
themselves be `H_SUM^eta` algorithms (open).

**Does the `R1 (3C)` branch, as currently designed, now require an
`O(L)` binary cross-correlation?** Precisely: the branch as
designed (BRANCH-CHI stage 1: class sums at the peak anchor on
`n0` reads, then `argmax`, then exact in-class refinement) rests
on `H_SUM^eta`. By SANDWICH + EQUIV-BLOCK, `H_SUM^eta` is implied
by an `O(L)` `BLOCK-SUM(b)` algorithm, which is *equivalent* to
an `O(L)` `BIN-CORR` algorithm — not known, with known bounds
`O(min(L^2/b, L log L))` per read. So the exact-sums route to the
branch is now provably EQUIV-strength for every fixed `b`: there
is no `O(L)` exact per-read core to be found short of linear-time
binary convolution. What is **not** proved is that the branch is
impossible: `H_SUM^eta` at exactly `n0` reads (approximate,
averaged, probabilistic correctness) is strictly weaker in
formulation, equivalent to `BLOCK-SUM` only through `n0`-fold
replication, and remains open.

Routes that remain open for milestone 2 (none proved here):
(a) `H_SUM^eta` at branch scale — prove an `O(nL)` algorithm, or
prove the `n0` replication slack is illusory (EQUIV-strength);
(b) an average-case `O(nL)`-time algorithm exact with probability
`1-delta` on the read law but not on all inputs (not excluded by
EQUIV-BLOCK; none constructed);
(c) a `(P-complete)` certificate for `R1 (3C)` avoiding class
sums entirely (none proved; `CHI_u` is soundness-only);
(d) other branches/home classes (e.g. length-`h` certificate for
`B > L`; `X9'` on `R1reg \ W_R1`) — outside this audit's scope.

## 8. Independent checker and branch verifier re-run

`verify_506_x10_r1_blocksum_audit.py` (no shared code; standard
library + `Fraction` only): **22,611,943 exact checks pass** —
[A] forward encoding through block sums (5,488 instances, 22,260
targets, exhaustive `L <= 4`, patterned `L = 5..8`, `b = 1..7`,
both placements; sparse `F` cross-checked against the triple
definition on every target class), [A2] branch-scale no-wrap
structure at `L = 5001` (`b` up to `L`, arithmetic class indices),
[A3] larger-`L` isolation from the triple definition,
[B] reverse split + BOUNDARY (17,408 instances),
[C] balanced partition + arithmetic indices (67,036 instances),
[D] restricted models incl. the two counterexamples [D6]/[D7a] and
the non-adaptive atom bound [D7b],
[E] spacing, [F] op-count shapes, [G] sandwich rounding,
[H] polyphase identity of §4.1 (9,802 instances).
Finite checks are evidence for listed instances; the universal
statements are proved in §§2-6 above and in the audited note.

Branch verifier re-run: `verify_506_x10_r1_blocksum.py` —
1,000,093 exact checks pass, confirming the note's §7 counts
(instances/targets per section agree).

## 9. Repairs applied (signed commits on this branch)

- **R-QS** (`x10-r1-blocksum-506.md` §5.1, §0, §6, §8): Lemma QS
  randomized form restated as a worst-case-query bound with the
  all-background-path proof; expectation form explicitly recorded
  as false (permutation-search witness [D6]).
- **R-IM** (`§5.2`, §0, §6, §8): Lemma IM restricted to
  non-adaptive interval sets; adaptive binary-search remark added
  (measurements presuppose `R`; `O(nL log L)` from reads).
- **Clarifications** (`§5.3` per-path support count; `§5.4`
  encoding-closed-model qualifier).

Not repaired (not small edits, and not claimed): an `O(L)`
algorithm for `BIN-CORR`/`BLOCK-SUM`; `H_SUM^eta` computability;
any `O(nL)` certificate for `(P-complete)` on `R1 (3C)`; leaf O3
status (unchanged, OPEN).

## 10. Ledger

- **Question.** Independent audit, before merging into
  `optimal-noisy`, of the #506 milestone-2 `BLOCK-SUM(b)` result
  at exactly `eps = 1/20`: merged definitions, both directions of
  Theorem EQUIV-BLOCK, the two restricted-model lemmas,
  `H_SUM^eta` openness, and the consequence for the `R1 (3C)`
  branch.
- **Result.** Definitions/imports **PASS**. EQUIV-BLOCK forward
  and reverse **PASS** (exact `BLOCK-SUM(b,B0)` `O(L)` iff
  `BIN-CORR` `O(L)`, every fixed `b`; neither proved nor refuted);
  hence `b >= 2` is no easier than `b = 1`. Lemma QS deterministic
  **PASS**, randomized expectation form **FAIL as written → PASS
  with repair R-QS** (worst-case-query bound). Lemma IM
  non-adaptive **PASS**, adaptive **FAIL as written → PASS with
  repair R-IM** (binary search; measurements presuppose `R`).
  `H_SUM^eta` remains **open** with the `Theta(n0)` replication
  factor as the only slack; no lower bound, no avoidance of
  `BLOCK-SUM` on `R1 (3C)`, no milestone completion (O3 stays
  OPEN). Plainly: the branch as designed now rests on `H_SUM^eta`
  or, via exact sums, on linear-time binary cross-correlation
  (unknown); see §7 for the surviving routes.
- **Epistemic class.** Research audit. Theorem EQUIV-BLOCK is
  proved in the audited note from the audited spaced encoding
  plus elementary reductions, re-derived here; restricted-model
  lemmas are proved here in their (repaired) stated models;
  finite checks are verified-finite evidence only (listed
  instances; counterexamples are exact on their enumerated
  domains). No Lean/kernel check.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; `R1 (3C)`
  at `h = L = B`, `L > L1`, `x in [1,B0]`; fixed `b`; word size
  `Theta(log(nL))` with the audited polynomial-values convention;
  imports of §1 at their audited scopes.
- **Evidence.** Hand re-derivations (§§1-7);
  `verify_506_x10_r1_blocksum_audit.py` (22,611,943 independent
  exact checks, incl. counterexamples [D6]/[D7a] and branch-scale
  structure [A2] at `L = 5001`); branch verifier re-run (1,000,093
  checks); `git merge-tree` into `origin/optimal-noisy` clean;
  `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** The note's original §5 arguments (QS
  expectation averaging; IM "adaptive arrangement") refuted by
  explicit algorithms (permutation search; binary search) and
  replaced by R-QS/R-IM. No `O(L)` `BIN-CORR`/`BLOCK-SUM`
  algorithm found or claimed; no avoidance certificate for
  `(P-complete)` on `R1 (3C)` found.
- **Recommended next packet.** (a) `H_SUM^eta` at exactly `n0`
  reads: prove it `O(nL)` or EQUIV-strength — the `n0`-factor
  reduction is the only known route, so a sharper reduction (or a
  proof none exists) is the remaining mathematical content for
  this branch shape; (b) average-case `O(nL)` route within the
  read law (the gap EQUIV-BLOCK explicitly leaves open); (c) a
  length-`h` accepting certificate for `B > L`; (d) `X9'` on
  `R1reg \ W_R1`. Merge the repaired blocksum note into
  `optimal-noisy` once this audit is reviewed.
- **Branch and commit.** `research/506-s50-blocksumaudit-20261215`,
  based on `8e460b0b` (`origin/research/506-s50-blocksum-20261215`,
  itself on `origin/optimal-noisy`); signed commits (Otto Jung,
  GPG `-S`), co-authored by the managed audit agent identity;
  pushed to origin (verified with `git ls-remote`); no merge into
  `main`; no GitHub post.
