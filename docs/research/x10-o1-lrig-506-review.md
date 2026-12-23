# Independent audit: `x10-o1-lrig-506.md` (O1/E10 length-rigidity obstruction, #506 milestone 2)

Status: **independent audit review** (session 50, 2026-12-23). Branch
`research/506-s50-o1lrigaudit-20261223`, based on
`origin/research/506-s50-o1lrig-20261223` at `f40e6ed` (note
`docs/research/x10-o1-lrig-506.md`, verifier
`docs/research/verify_506_x10_o1_lrig.py`), with
`origin/optimal-noisy` merged in first (already up to date). This audit does
not prove length rigidity, does not construct a counterexample, does not close
O1, does not change TB, does not claim `TB cap C_506` empty, and does not make
any milestone-2/Lean/manuscript claim. Exactly `epsilon = 1/20` throughout.

Controlling scope (read first, on `origin/optimal-noisy` current tip):
`docs/research/joint-input-linear-goal-506.md` (goal/scope lock). O1/E10
entry of `docs/research/m2-gap-map-506.md`.

Target audited:
`docs/research/x10-o1-lrig-506.md` and
`docs/research/verify_506_x10_o1_lrig.py` (branch
`origin/research/506-s50-o1lrig-20261223`, `f40e6ed`).

Imports consulted in repaired/audited form (as cited by the target):
`x10-o1-sharelen-506.md` + review (R-O1SLN-1, PASS);
`x10-o1-rig-506.md` + review (R-O1R-1..6, PASS);
`x10-o1-rig2-506.md` + review (R-O1R2-1..3, PASS);
`x10-o1-lens-506.md` + review (R-O1L-1..7);
`x10-o1-share-506.md` + review (R-S1..8);
`x10-o1-pair-506.md` + review (R-O1P-1..3);
`x7-o1-tb-506.md` + review (R-TB1..7). The target does not use `r0 <= L-1` as a
general theorem (R-O1P-1) and keeps `TB = PB1 \ A3*`.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem 2.2 obstruction characterization: any unequal-length simple-simple equal-`(2,3)` pair with `p,q>=L` must separate at contiguous degree `L-1` while agreeing at degrees `2,3`, satisfy divisibility/branching constraints, and lies outside diagonal-period method; each sub-claim checked against cited imports; no hidden assumption | **PASS with repair** R-O1LRIG-2 (unused "assume for contradiction" framing removed; conclusion/logic unchanged) |
| 2 | Proposition 2.3 (divisible `q=k p` shape survives lower-degree necessary conditions): stated necessary conditions verified; not presented as existence/witness | **PASS with repair** R-O1LRIG-1 (false equivalence "`q'|T_A(Y)` iff `T_A(Y)=kT_A(C)`" narrowed to the correct forward implication/weaker-than-equality statement) |
| 3 | Boundary/range claims (Sec. 3): recorded exact ranges contain no witness; claims correctly scoped to cited ranges | **PASS** (numbers match cited audited sources; note states no new large search; verifier pins recorded values only) |
| 4 | "No proof/no counterexample/O1 OPEN" status is consistent throughout | **PASS** |
| 5 | Scope/hygiene: exactly `epsilon=1/20`; no `r0<=L-1` used as general theorem (R-O1P-1); `TB=PB1\A3*` kept; no `TB cap C_506` closure; no label/milestone/Lean/manuscript upgrade | **PASS** |
| 6 | Verifier: target reruns green; pinned/non-vacuous checks and semantic mutations confirmed; independent audit verifier added | **PASS** (target 132 checks green; audit verifier 340 checks green) |

Repairs applied on this audit branch (note narrowed only; no mathematical claim
strengthened):

- **R-O1LRIG-1 (2026-12-23, Prop. 2.3 item 2).** Replaced the false
  equivalence "the divisibility conditions `p'|T_A(C)` are automatic and
  `q'|T_A(Y)` is equivalent to `T_A(Y)=k T_A(C)`..." with: `p'|T_A(C)` is
  automatic (`p'=1`), and `q'|T_A(Y)` (i.e. `k | T_A(Y)`) follows from
  `T_A(Y)=k T_A(C)` (which is exactly the normalized equality); this is weaker
  than the equality, so divisibility gives no extra constraint. The original
  "equivalent" was false as stated (`k | T_A(Y)` does not imply
  `T_A(Y)=k T_A(C)` without the equality hypothesis).
- **R-O1LRIG-2 (2026-12-23, Thm. 2.2 framing).** Replaced "Assume for
  contradiction..." with "Let `(C,Y)` be ... if such a pair exists. Then all of
  the following hold." The theorem derives necessary conditions on a
  hypothetical counterexample and does not itself produce a contradiction; the
  proof/content is unchanged.

## 1. Item-by-item audit

### 1.1 Item 1: Theorem 2.2

**Hypotheses/scope.** `(C,Y)` simple equal-`(2,3)` pair, `p!=q`, `p,q >= L`
(swap to `p<q` harmless). "Simple" means all `(L-1)`-mers distinct
(equivalently contiguous degree `L-1` count is 0 or 1 on every vertex pattern),
as in Sec. 1.1 and rig Def./Sec. 1.1. Equal-`(2,3)` means normalized degree-2
and degree-3 marginals agree pattern by pattern. No hidden assumption found.

**(1) Global/local separation.** Uses `A_*=(0,...,L-2)` (size `L-1`, inside
`[0,L-1]`, so an admissible offset set). Simplicity of `C` gives
`T_{A_*}(C)(phi) in {0,1}` and sum `p`; simplicity of `Y` gives the symmetric
0/1 property. If normalized equality held at `A_*`, then for every supported
vertex `phi` of `C`, `T_{A_*}(Y)(phi)=q/p` is a positive integer, hence
`p | q`; symmetry using simplicity of `Y` gives `q | p`; hence `p=q`,
contradiction. This is exactly the 0/1-vertex argument in rig Thm. 2.2 (`L=4`
case) / pair-note Cor. 3.3, generalized to contiguous degree `L-1`. Checked
against rig Thm. 2.1/2.2 and Lemma 2.4 context. Correct.

**(2) Diagonal period unavailable.** Degree-2 marginals are available only for
offset sets inside `[0,L-1]` (equivalently lags `1 <= t <= L-1` for the
difference/matrix form). For `p,q >= L`, lags `p,q` are not admissible, so the
rig Thm. 2.1 diagonal-period argument cannot be applied. Correct as a method
obstruction (the note labels it so).

**(3) Divisibility.** `d=gcd(p,q)`, `p=d p'`, `q=d q'`, `gcd(p',q')=1`;
normalized equality `q T_A(C)=p T_A(Y)` gives `q' T_A(C)=p' T_A(Y)`, hence
`p'|T_A(C)`, `q'|T_A(Y)`, and support `<=d` since positive counts are
multiples of `p'`/`q'` and sum to `p`/`q`. Matches rig Lemma 2.4 and lens
Lemma 3.3 (R-O1R-*, R-O1L-3) exactly.

**(4) Branching.** By rig2 Corollary 2.2 (contrapositive of Lemma 2.1), if
`p!=q` for a simple pair with equal normalized degree-2/3 marginals, then the
common pair support carries a bigram with at least two continuations. The
note's use is correct.

**(5) Count-one transfer.** With the incomparable hypothesis `p not| q` and
`q not| p`, we get `p'>1` and `q'>1`, hence every positive degree-2/3 count is
`>=2` on both sides. This matches lens Cor. 3.4 including the R-O1L-3
"positive" repair (the note says "positive"). Correct.

**(6) No recorded witness.** A pointer to Sec. 3; see Item 3.

No hidden assumption found. The argument uses simplicity of both cycles for
(1)/(4) and the imported lemmas for (3)-(5); no `r0<=L-1` general theorem, no
PB1/TB closure, no singleton-fibre assumption is used.

### 1.2 Item 2: Proposition 2.3

Hypothesis states simple cycles with `q=k p`, `k>=2`, `p>=L`, equal normalized
degree-`2,3` marginals. Not presented as existence/witness (point 5 says none
known; note states "does not construct such a pair and does not exclude it").

- Point 1: arithmetic, correct.
- Point 2: repaired by R-O1LRIG-1. After repair it correctly states that
  `p'|T_A(C)` is automatic and `k|T_A(Y)` follows from the normalized equality
  `T_A(Y)=kT_A(C)` but is weaker, so divisibility gives no extra constraint.
  This is the intended obstruction statement.
- Point 3: Cor. 3.4 requires incomparable lengths; `p|q` means not
  incomparable. Correct.
- Point 4: Thm 2.2(1),(4) still apply (they need only `p!=q`, `p,q>=L`,
  simple, equal-`(2,3)`). Correct. "Branching alone does not force `p=q`" is
  consistent with rig2 (Cor. 2.2 gives only the contrapositive direction used
  in (4)).
- Point 5: boundary claim, see Item 3.

### 1.3 Item 3: Boundary/range claims

Sec. 3 table values match the cited sources checked:
- `B(2,4)`, `L=5`: 179 cycles, 353 degree-2 pairs, 12 equal-`(2,3)` pairs, 0
  unequal-length groups (rig Prop. 2.6 / R-O1R-4) — matches.
- `B(2,5)`, `L=6`: 30176 cycles, 29384 equal-`(2,3)` pairs, all equal length
  (rig Prop. 2.6 / R-O1R-4) — matches (3727830 degree-2 pairs also in source,
  omitted but not misstated).
- `B(2,6)`, `L=7`, to length 38: 22696729 cycles, 1535363 equal-`(2,3)` pairs,
  0 mixed-length groups, 0 shared-one (rig2 Sec. 2.5 / R-O1R2-3) — matches.
- Primitive binary necklace censuses `L=5,6,7` up to 16/14: counts and
  histograms match rig2 Sec. 2.4 / lens Sec. 4.2 as cited. The independent
  audit verifier recomputed all four census rows from scratch (Lyndon-word
  enumeration + normalized degree-2 grouping + exact degree-2/3 comparison),
  confirming 8800/4032/38/(6,12):2,(7,14):12,(8,16):24, 8800/830/18/(7,14):6,(8,16):12,
  2538/29/0, 8800/208/4/(8,16):4, all with no two-simple / no one-simple / no
  shared-one unequal-length equal-`(2,3)` pair.

The note correctly scopes these as recorded/imported ranges and states "this
note adds no new counterexample" / "does not re-run the large searches".
The target verifier pins boundary numbers; the audit verifier independently
recomputes B(2,4) completely and the four primitive-census rows.

### 1.4 Item 4: Status consistency

The note consistently states no proof, no counterexample, O1 OPEN, not
independently audited (before this audit), no Lean, no manuscript change,
milestone 2 not claimed. The summary/verdict/ledger/scope boundary agree.

### 1.5 Item 5: Scope/hygiene

`epsilon = 1/20` is explicit throughout. No `r0 <= L-1` general theorem used
(R-O1P-1 stated in inputs/scope boundary). `TB = PB1 \ A3*` is preserved by
import discipline and scope boundary. No `TB cap C_506` empty claim. No label,
milestone, Lean, or manuscript upgrade.

### 1.6 Item 6: Verifiers

Target verifier rerun on this audit branch:
- `python3 docs/research/verify_506_x10_o1_lrig.py` -> `OK (x10-o1-lrig-506: 132 checks, peak RSS 10968 kB)`.

Confirmed pinned/non-vacuous/semantic-mutation properties by source inspection:
- pinned total (`expected = 132`, fails on mismatch);
- every check is fatal (`check` raises on false);
- no floats in decisions (exact ints/tuples/strings only);
- block A checks diagonal-lag unavailability in the `p,q>=L` regime and
  boundary contrast;
- block B checks 0/1 contiguous-vertex counts on concrete simple cycles and
  the divisibility/counting obstruction logic, plus the non-simple unequal
  equal-`(2,3)` example;
- block C checks divisibility/count-one arithmetic including the divisible
  `q=k p` case where count-one transfer does not apply;
- block D checks a concrete branching witness;
- block E pins recorded boundary numbers (scoped as recorded values);
- block F performs semantic mutations (wrong lag availability, dropped
  simplicity, impossible count-one, wrongly applying incomparable transfer to
  divisible case, mutated boundary numbers, false simple-simple claim, bad
  `q=2p`).

Independent audit verifier (no code reuse, stdlib only):
- `python3 docs/research/verify_506_x10_o1_lrig_audit.py` -> `OK (x10-o1-lrig-506 audit: 340 checks, peak RSS 18348 kB)`.

The audit verifier independently checks: diagonal-lag method obstruction;
0/1 contiguous-degree-`(L-1)` property on explicit simple cycles;
divisibility/count-one arithmetic and the divisible `q=k p` shape; complete
`B(2,4)` recomputation (179 cycles, 353 degree-2 pairs, 12 equal-`(2,3)` pairs,
0 unequal-length groups); primitive binary necklace censuses for
`L=5 <=16`, `L=6 <=16`, `L=7 <=14`, `L=7 <=16` from scratch (Lyndon words,
normalized signatures, exact equal-`(2,3)` comparison); the `X6/X12`
non-simple unequal-length equal-`(2,3)` example; pinned B(2,5)/B(2,6) recorded
numbers; and semantic mutations.

## 2. Merge/hygiene checks

- `git merge origin/optimal-noisy` on this branch: already up to date.
- `git merge-tree $(git merge-base origin/optimal-noisy HEAD) origin/optimal-noisy HEAD`:
  no conflict markers.
- Branch is based on `origin/research/506-s50-o1lrig-20261223` (which includes
  `origin/optimal-noisy`) and is an ancestor-descendant chain from
  `origin/optimal-noisy` (`origin/optimal-noisy` is an ancestor of HEAD).
- `python3 docs/research/verify_506_m2_gap_map.py` passes (`OK (m2-gap-map-506: 1226 checks)` after the audit-status entry addition).
- `python3 scripts/check-research-docs.py` passes (`OK (9 files)`).

## 3. Remaining scope note

This audit does not make length rigidity proved. It does not provide a
counterexample. It does not upgrade O1/E10 or any other gap-map label. The
smallest decisive next step remains the one in the note: rule out or construct
the divisible `q=k p` simple-simple equal-`(2,3)` candidate at `p,q>=L` using
vertex-distinctness/de-Bruijn constraints; if constructed, verify
singleton-fibre/two-petal TB membership.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O1LRIG-1..2 (repairs applied on this audit branch); every packet item passes after the repairs and O1 stays OPEN.**
