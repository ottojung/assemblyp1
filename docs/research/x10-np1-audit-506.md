# Independent audit: X10' NP1-home spectrum obstruction note (#506 milestone 2, `eps = 1/20`)

Status: **independent audit, not the author's note.** Session 50,
2026-12-13, branch `research/506-s50-np1audit-20261213`, based on
`origin/optimal-noisy` at `9bb41a85`. Audited packet:
`docs/research/x10-np1-506.md` and its companion
`docs/research/verify_506_x10_np1.py` (both live on the unmerged branch
`research/506-s50-x10np1-20261212`, tip `e0016114`; they are **not** on
`origin/optimal-noisy` and are referenced here without links). Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered.
No Lean, no manuscript change, no milestone completion is claimed or
discharged. This audit does not merge into `main`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).

Companion finite verifier (this audit, standard library only; exact
integer and `Fraction` arithmetic; no randomness; no floating point in
any decision; does not import the shipped verifier):
[`verify_506_x10_np1_audit.py`](verify_506_x10_np1_audit.py).

Labels: **proved here** (argument in this audit), **imported audited**
(proved in a named note with an independent audit PASS, at that scope;
repairs noted), **verified finite** (exact bounded computation;
evidence only), **open**, **conjecture** (labelled, one-way where
stated).

## 0. Verdicts

| # | Audited item | Verdict |
|---|---|---|
| 1 | Obstruction pair `S`, `S'` at `L = 2000`: lengths, primitivity, class membership by the exact anchor-note definitions, `D(S) = D(S')`, non-rotation; meaning of "spectrum-based" and what it excludes | **PASS with repair** (pair verified exactly; the conclusion overstates individual obstruction of pieces 2 and 3 -- only the joint obstruction follows; see Repair R-1) |
| 2 | `(P-complete)` on `NP1-home \ VC` via imported audited folding amplification: import scope, repairs `u_0 = min(u, 15L-2)` and the `m` convention, `c_q = 3.15e11`, `O(nL)`, length-blind, `B`-blind | **PASS** |
| 3 | Honesty of open claims: slice `(P-sound)` on `NP1-home \ VC` open (ALIGN/NOBIAS); `RES \ H_R1` open; Section 9 weaker statement | **PASS** |
| 4 | Status labels, imports, finite-checks evidence only; reproduction of the shipped verifier's output | **PASS with repair** ((I-FE) is used in Theorem 5.2 but is not listed in the imports table; label it) |

## 1. The obstruction pair (`L = 2000`) -- verified finite, conclusion repaired

### 1.1 What was checked independently

My companion verifier `verify_506_x10_np1_audit.py` rebuilds the pair from
first principles (standard library and `Fraction` only; no import of the
shipped script) and checks every block:

**Construction (block [1]).** `W = (A,C,G,A,C,G,A,A,C,G,A,C,G,A,A,A)` is
primitive of length 16; `T` is absent from `W`; `S = W^125` with position
0 changed `A -> T`; `S` is primitive, `|S| = 2000`, exactly one defect,
letter counts `(A,C,G,T) = (999,500,500,1)`, spectrum has `L` entries.
All ok.

**`S` in `NP1-home` (block [2]).** `p = 16 | 2000`, `2p <= L`, `V = W`
minimal period 16, `r = 1 <= M/4 = 31.25`, `L >= 2000`, and the rigorous
bound `p <= H_max = sqrt(L/ln L)`: `ln 1000 < 7` (exact `e^7 > 1000`
partial sum) and `ln 2 < 7/10` (exact `atanh(1/3)`), so `ln 2000 < 7.7`
and `256 * 7.7 = 1971.2 < 2000`. Hence `S` in `NP1-home(2000)` (= `H_q`).
All ok.

**`S'` (block [3]).** `G9(D(S))` balanced and strongly connected; Hierholzer
with reversed edge order yields an Euler circuit spelling `S'`, `|S'| =
2000`, circuit edges match `D(S)` exactly, consecutive edges compatible,
`D(S') = D(S)`, `S'` primitive, `canon(S') != canon(S)`. All ok. This also
exhibits `S` as **non-rigid** (a distinct realization `S'` of the same
spectrum in a different rotation class).

**Not `R1mult` (block [4]).** The 8-mer `v = W[0:8] = W[7:15]` occurs at
two shifts; at vertex `v` there are two distinct non-loop out-edges
`v -> W[1:9]` (multiplicity 124) and `v -> W[8:16]` (multiplicity 125),
total non-loop out-multiplicity `249 > 1`. Hence `R1mult` fails for `S`
and `S'` (same graph), so `S, S' notin H_R1`. All ok.

**Not `A_dag` (block [5]).** Exactly 9 unique 9-mers in `S`, all contain
`T`, and the same 9 types are unique in `S'`; exact `Fraction`
false-match weights `W(a) >= 31/15 > 1/20` (min
`347120775516851/167961600000000`) for every unique 9-mer of both `S` and
`S'`. Hence `S, S' notin A_dag`. All ok. (This matches the shipped
verifier's recorded minimum exactly.)

**`SUPERLIN`, not `H_ACAG^bal` (block [6]).** Letter counts identical, so
`T` has multiplicity 1 in both: `S, S' in SING c SUPERLIN`. Max cyclic
`G`-run is 1 in both `< ceil(2000/8) = 250`, so neither is in
`H_ACAG^bal`. All ok.

**`S'` not `NP1-home` (block [7]).** Divisors `p | 2000`, `p <= 16` are
`{1,2,4,5,8,10,16}`; `D_p(S') = {1:1501, 2:1751, 4:1250, 5:1750,
8:1500, 10:1128, 16:1736}`, none equal to 2. A near-periodic total-1 word
has `D_p = 2` at its period, so `S' notin NP1-home`. Sanity `D_16(S) = 2`.
All ok.

**Membership conclusions (block [8]).** Using the exact anchor-note
definitions:
- `VC(L) = (H_V u H_ACAG^bal) u A_dag(L) u H_R1(L)`;
- `COVER_anchor(L) = (H_V u H_ACAG^bal) u NP1-home`;
- `H_V = ((H) cap R1 cap {L >= 100}) u {L <= 9}`, and **`R1 => rigidity`**
  (at most one rotation-class realization), so the exhibited non-rigidity of
  `S` (`S'` is a distinct realization) gives `S notin R1`, hence `S notin
  H_V` (`L = 2000 >= 100`).

  `S`: not in `H_V` (non-rigid), not in `H_ACAG^bal`, not in `A_dag`,
  not in `H_R1` -> **`S in NP1-home \ VC`** (piece 3).
  `S'`: in `SUPERLIN` (SING); not in `H_V`, not in `H_ACAG^bal`, not in
  `NP1-home` -> not in `COVER_anchor`; not in `A_dag`, not in `H_R1` ->
  **`S' in (SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)`** (piece 2).

All ok. The set identity
`H_10 \ VC = (RES \ H_R1) u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1))
u (NP1-home \ VC)` holds as a (disjoint for `L >= 400`) union of these
three buckets by the definitions of `RES`, `COVER_anchor`, `VC`.

`D(S) = D(S')` and `[S] != [S']` are verified exactly. **The obstruction
pair itself is certified correct.**

### 1.2 What "spectrum-based" means precisely, and what the exclusion shows

"Spectrum-based" = a decoder whose output word is a function of
`(L, n, u)` and the 9-mer spectrum only -- the `(I-FE)` front end and
every tag-8/tag-12-style spectrum branch (graph checks on `Dhat` and the
forced traversal are functions of `Dhat`). Since `D(S) = D(S')`, any such
decoder returns the same word `g` on `S` and `S'` (on the front-end good
event `Dhat = D`, which holds at
`n >= 14000 L(u + 1 + ln L)` with probability `>= 1 - 2^{-(u+1)}` under
either truth). Because `[S] != [S']`, `g` is a rotation of at most one of
them, so the decoder errs on at least one of `{S, S'}` with probability
`>= 1 - 2^{-(u+1)} > 2^{-u}`.

**Definition P's `(P-complete)` quantifies over every `n >= N_q`** (not
just at the budget `C N*`), and `n_front = 14000 L(u+1+ln L) >= N_q =
3150 L(u+ln L)` for all `u >= 3`, so the failure at `n_front` refutes
`(P-complete)` at any constant `C`. `N*` is a **class-level** minimax
quantity (`N*(B,L,delta) >= N*(L,L,delta) >= 10^-8 L(u + ln L)`), not a
per-word quantity; "given the N* of each word" is a category error -- the
obstruction works because `(P-complete)` requires success on **every**
`S` in the home class, and `S in NP1-home = H_q`.

**Correct scope of the conclusion:** no single spectrum-based `O(nL)`
decoder is `(P-complete)` on **both** piece 3 (`NP1-home \ VC`) and piece 2
simultaneously, at any `C`. The pair does **not** individually exclude a
decoder from being `(P-complete)` on piece 3 alone (a decoder could output
`rot(S)` for this spectrum and succeed on the known piece-3 witness `S`;
piece 3 has other words this pair does not address) nor on piece 2 alone
(a decoder could output `rot(S')` and succeed on `S'`). It is an
information-theoretic (same-spectrum) obstruction limited to
spectrum-based decoders; it is **not** a general word-RAM lower bound, and
none is claimed (scope lock).

### 1.3 Rigidity lemma re-derived

Lemma 3.1 (`R1mult => rigid`) and Corollary 3.2 are re-derived here because
they appear only in the unaudited, unmerged `x10-decoder-506.md` (Theorem
A12). The proof is sound: the support graph is strongly connected and
balanced; `R1mult` plus balance forces exactly one non-loop out-edge per
vertex; the non-loop edges form one directed cycle by strong connectivity;
all loops at a vertex `a^8` have label `a^9`; hence every Euler circuit is
forced and every realization shares `S`'s rotation class. Corollary 3.2
(contraposition) is valid. This lemma is not load-bearing for the main
result (non-`R1mult` is shown directly; non-rigidity is exhibited by `S'`).

### 1.4 Definitional note

`H_V` uses predicate `R1` (the rigidity certificate / block test), while
`H_R1` uses `R1mult`; they are **not** the same predicate (`R1mult =>
rigidity` is one direction only). The verifier's block [4] only disproves
`R1mult`; the sound justification for `S notin H_V` is the exhibited
non-rigidity (`S'`) plus `R1 => rigidity` (contrapositive: not rigid =>
not `R1`), which this audit confirms. The conclusion `S notin H_V` stands;
the verification path should cite non-rigidity rather than `R1mult`
failure. (See Repair R-2.)

## 2. `(P-complete)` on `NP1-home \ VC` via folding amplification -- PASS

**Import (I-NP) scope and repairs.** Theorem 2.1 of
`near-periodic-open-pieces-506.md` (audited: "(P-complete) by amplification
PASS with repairs", audit `near-periodic-open-pieces-audit-506.md`) gives
on `H_q = NP1-home` (`L >= 2000`, every `B >= L`, every integer `u >= 3`)
`N_q = 3150 L(u + ln L)`, worst-case `O(nL)`, error `<= 2^{-u}`. Its
audit records two repairs, both applied here:
- `u_0 = min(u, 15L - 2)` (not `16L - 3`: the base branch requires
  `u_0 + ln L <= 16L - 3`, and `u_0 = 16L - 3` would violate it by `ln L`;
  `15L - 2 + ln L <= 16L - 3` holds since `ln L <= L - 1`);
- `m = 1` for `u <= u_0`, `m = 3 ceil(u/u_0)` for `u > u_0` (the
  unconditional `m = 3 ceil(u/u_0)` miscounts at `u = u_0`).

**`c_q = 3.15e11`.** `c_q = 3150 / 10^-8 = 315,000,000,000 = 3.15 x 10^11`,
exact (verified by exact `Fraction` arithmetic in both verifiers). With
`N*(B,L,2^-u) >= N*(L,L,2^-u) >= 10^-8 L(u + ln L)` (import (I-YARD),
`N*` nondecreasing in `B`; sharp `B=L` lower bound) and `N_q = 3150
L(u + ln L)`, we get `N_q <= c_q N*(B,L,2^-u)`. Re-deriving Lemma 2.1's
bound with `u_0 = 15L - 2` and the repaired `m` convention confirms
`m N_base(u_0) <= 3150 L(u + ln L)` still holds (case `u <= u_0`: `m = 1`,
`350 <= 3150`; case `u > u_0`: `u_0 <= u` so `u_0 <= u` and
`u ln L/u_0 + u_0 <= 2u + 2 ln L` for `L >= 2000`, giving the same bound).
So `c_q = 3.15e11` is right and unchanged by the repairs. **PASS.**

**Decoder properties.** The amplified folding branch is worst-case `O(nL)`
word-RAM (Lemma 2.3: `m` base runs plus `m` canonicalizations), knows `L`
and `u` but neither `h` nor `B`, and works for every `B >= L` -- so it is
length-blind (does not know `h`; here `h = L`) and `B`-blind. Restricting
`(P-complete)` from `NP1-home = H_q` to the subset `NP1-home \ VC`
preserves it at the same constant (`(P-complete)` quantifies over `S in
H_q`; a subset is easier). **PASS.**

## 3. Honesty of open claims -- PASS

**Slice `(P-sound)` on `NP1-home \ VC` is open.** Correctly stated. The
`near-periodic-open-pieces` audit records (ALIGN) exact-open and (NOBIAS)
"not a quantified event"; the reduction is only in outline with an
explicit `C_0` missing; no wrong verified output for the folding branch is
exhibited, so the clause is open, not refuted. Goal A (a slice-sound
certificate for `NP1-home \ VC`) is not achieved by the note, and the note
says so. Honest. **PASS.**

**`RES \ H_R1` is open.** Correctly stated (Section 8: "`RES \ H_R1` ...
(P-complete) none proved ... open"). The anchor note confirms `O(nL)` on
`RES` and full `(P-sound)` at `|S| > L` remain open. Honest. **PASS.**

**Section 9 weaker statement.** Correctly stated as conditional/weaker:
slice-plus-guard via Theorem F12 template conjoined with the strong length
guard `Psi_U` (`C0 <= 2^208`, `c <= 2^56`, worst-case `O(nL)`),
conditional on import (I-SG) (`Theorem SG` for `Psi_U`, unaudited, audit
running); covered slice `VC` at `n >= 4 x 10^15 N*`; weaker promise class
(spectrum-rigid/covered subclass or `O(nL log L)` pair decoding for
`SUPERLIN` subclasses). No milestone completion claimed. Honest. **PASS.**

## 4. Status labels, imports, reproduction -- PASS with repair

**Reproduction of the shipped verifier.** The shipped
`verify_506_x10_np1.py` (standard library, exact `Fraction`/integer, no
randomness, no floating point in decisions) runs in a few seconds and its
recorded output (41 checks, all `[ok]`, ending
"OBSTRUCTION VERIFICATION PASSED") is reproduced exactly by my independent
verifier `verify_506_x10_np1_audit.py`, including the minimum false-match
weight `347120775516851/167961600000000` and all `[ok]` lines. Finite
checks are evidence only; the all-parameter statements rest on the proofs
and imports. **PASS.**

**Status labels.** (I-NP) "PASS with repairs" matches its audit; anchor
definitions (I-DEF) "anchor audited" via `full-read-bl-anchor-reaudit-506.md`
PASS; (I-PV), (I-YARD) imported audited; (I-OPEN) treated as context from
the unaudited `x10-decoder-506.md`, not used as an axiom. The label
discipline is consistent with the evidence levels. **PASS.**

**Repair R-4 (labeling).** Theorem 5.2 invokes "(I-FE), as restated in
`x10-decoder-506.md` Section 4" for the front-end good event, but **(I-FE)
is not listed in the imports table** (Section 1.1 lists only (I-PV),
(I-YARD), (I-NP), (I-DEF), (I-OPEN)). Either add (I-FE) to the table with
its source/scope, or restate the obstruction as purely information-theoretic
(same true 9-mer spectrum implies identical output for any spectrum-based
decoder), which does not actually require the front-end guarantee. The
obstruction's core does not depend on (I-FE). **PASS with repair.**

## 5. Repairs

- **R-1 (Theorem 5.2 scope).** Restate the obstruction conclusion as the
  **joint** statement: no single spectrum-based `O(nL)` decoder is
  `(P-complete)` at scale `C N*` (any `C`) on **both** piece 3 and piece 2
  simultaneously. Remove the claim that each piece is individually
  excluded; the pair only establishes that any such decoder errs on at
  least one of `{S, S'}`, and `N*` is class-level, not per-word. The
  obstruction remains valid, limited to spectrum-based decoders, not a
  word-RAM lower bound.
- **R-2 (H_V justification).** In block [4]/Theorem 5.1, justify `S notin
  H_V` via non-rigidity (`S'` distinct realization, same spectrum) plus
  `R1 => rigidity` (contrapositive), not via `R1mult` failure (`R1` and
  `R1mult` are distinct predicates). Conclusion `S notin H_V` stands.
- **R-4 (imports table).** Add (I-FE) to the imports table with source and
  scope, or drop the (I-FE) citation and state the obstruction
  information-theoretically.

## 6. Ledger

- **Question.** Independently audit the X10' NP1-home obstruction note
  (Goal C of #506 milestone 2, exactly `eps = 1/20`): verify the
  obstruction pair exactly, pin down what "spectrum-based" excludes, check
  the folding-amplification import/`c_q`, judge honesty of the open
  claims, and reproduce the verifier output.
- **Result.** All four items checked with an independent exact verifier
  (`verify_506_x10_np1_audit.py`, all checks passing, matching the shipped
  verifier's 41 `[ok]` output). The obstruction pair is certified correct
  (`S` primitive, `|S| = 2000`, `S in NP1-home \ VC`; `S'` primitive,
  `|S'| = 2000`, `D(S') = D(S)`, `[S'] != [S]`,
  `S' in (SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)`). `c_q = 3.15e11`
  verified; import (I-NP) within repaired scope; decoder `O(nL)`,
  length-blind, `B`-blind; open claims honestly stated. Two genuine
  limitations found: Theorem 5.2 overstates individual obstruction (only
  joint follows -- Repair R-1), and (I-FE) is uncited in the imports table
  (Repair R-4). No general lower bound claimed.
- **Epistemic class.** Independent analytical audit with certified finite
  verification. Finite instance verified exactly (evidence level: verified
  finite); all-parameter statements analytical, built from labelled imports
  at their (repaired) scopes.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; oriented
  uniform-start common-length reads; `N*` as in composition3; Definitions
  P/V; imported audited statements at their repaired scopes; `R1 =>
  rigidity` from the alignment/dispatch notes for the `H_V` step.
- **Evidence.** `verify_506_x10_np1_audit.py` output (all ok); exact
  recomputation of `c_q`, `N_q`, false-match weights; source notes and
  audits on `origin/optimal-noisy`.
- **Failed approaches.** None blocking; attempting to prove individual
  obstruction of each piece from the pair fails (a decoder correct on `S`
  need not be correct on `S'`, and vice versa) -- recorded as Repair R-1
  rather than a FAIL.
- **Recommended next packet.** (i) Apply repairs R-1, R-2, R-4 to
  `x10-np1-506.md`; (ii) audit `Theorem SG` (`full-read-bl-guard-strong-506.md`)
  to make the Section 9 slice-plus-guard statement unconditional; (iii)
  close the slice `(P-sound)` certificate for `NP1-home \ VC` (resolve
  ALIGN/NOBIAS) so Goal A follows from Theorem 6.1; (iv) `O(nL)` all-lag
  estimation or a promise-class restriction for piece 2; (v) an `O(nL)`
  decoder or certified barrier for `RES \ H_R1` (piece 1).
- **Branch and commit.** Branch `research/506-s50-np1audit-20261213`, based
  on `origin/optimal-noisy` at `9bb41a85`. Adds only
  `docs/research/x10-np1-audit-506.md` and
  `docs/research/verify_506_x10_np1_audit.py`. Signed commit (Otto Jung);
  not merged into `main`; pushed to `origin`.
