# Audit: O3 end-extremes / left-captured-right-interior end-sweep certificate/obstruction note (#506 M2)

**Target (audited as-is):** commit `ad011e3ebd742fbf3a62e198a4efa401afab6d94` (`research/506-s51-o3-family7-20261231`, worktree `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_o3_family7_506`), message "Add O3 end-extremes three-block certificate/obstruction note (#506 M2)".  
**Audit branch:** `research/506-s51-o3-family7-audit-20261231` (this worktree, based on `origin/optimal-noisy`).  
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (M2, exactly `epsilon=1/20`, primitive circular singleton own-length L-spectrum fibre, unknown `h>=L>=2`, common `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N^*(B,L,delta)`, worst-case `O(nL)`). No closure/milestone claim.

## Files reviewed

- `docs/research/o3-end-extremes-cert-506.md` (at ad011e3eb)
- `docs/research/verify_506_o3_end_extremes_cert.py` (at ad011e3eb)
- Cited context (local, audited/original): `docs/research/three-block-o3-506.md` (Lemma 2(1), O3 witness; audited PASS R-3BO3-1..3), `docs/research/three-block-o3-506-review.md`, `docs/research/two-block-certificates-506.md` (Lemma C2 conventions), `docs/research/list-completeness-map-v2-506.md`, `docs/research/joint-input-linear-goal-506.md`.

## Reruns (independent)

Commands run against the source commit's files:

| Command | Result |
| --- | --- |
| `python3 -I docs/research/verify_506_o3_end_extremes_cert.py` (in source worktree) | `OK: o3-end-extremes-cert verifier passed` (`[A] 200 random...`, `[B] cols=(5,450,993) b=13 end2=2 covers=13 certs=13 da=1`, `[C] cols=(5,300,700) b=13 end2=3 covers=0 certs=0 da=1`, `[L] all links present`) |
| `python3 -I docs/research/verify_506_o3_end_extremes_cert.py --mutate` (in source worktree) | `FAIL... EXIT:1` (all 4 blocks caught) |
| `python3 scripts/check-research-docs.py` (this worktree, after adding audit files) | `OK: research docs look consistent` |

Independent audit verifier (this audit):

| Command | Result |
| --- | --- |
| `python3 -I docs/research/verify_506_o3_end_extremes_cert_audit.py` | `OK: 8 checks passed` |
| `python3 -I docs/research/verify_506_o3_end_extremes_cert_audit.py --mutate` | `MUTATION: 8/8 blocks caught` (exit 1) |

## Item-by-item audit

### 1. Scope / cost / no-closure

PASS. The note is scoped to M2, exactly `epsilon=1/20`, with the full scope lock repeated in the ledger. It states "not independently audited; not Lean-checked" and "No M2 closure claim is made." The cost paragraph correctly gives `O(L)` members per window as a counting fact and explicitly disclaims an `O(nL)` per-vertex/row-inheritance accounting proof and disclaims that end-sweep certifies every O3-end-extremes truth without the no-other-matching-window condition. No leaf label changed, no merged note edited.

### 2. Definitions

PASS with a naming caveat. `O3-end-extremes` (`a_1 < b`, `a_3 >= lambda-b`) is clear. `O3-left-captured-right-interior` (`a_1 < b`, `b <= a_3 < lambda-b`) captures the intended left-end/right-interior split but leaves `a_2` unconstrained (it may lie in `[0,b)`, in `[b,lambda-b)`, or nowhere forbidden except by `a_1<a_2<a_3`). This under-specification is the source of the Lemma 2 defect below; the definition is not wrong by itself but its name is easy to read as "middle/right are interior", which is stronger than stated.

The end-sweep family `E3(F;m,b)` is well-defined; `lambda-b+1` members is exact (`m=0,...,lambda-b`).

### 3. Lemma 1 (end-extremes cover / certificate criterion)

PASS. (1) `a_1 < b` puts `a_1` in `[0,b)`; `a_3 >= lambda-b` puts `a_3` in `[lambda-b,lambda)`. For `m = clamp(a_2-floor(b/2),0,lambda-b)` and `s=a_2-floor(b/2)`: if `s<0` then `m=0` and `a_2 <= floor(b/2)-1 < b`; if `0 <= s <= lambda-b` then `m=s <= a_2 < s+b`; if `s > lambda-b` then `m=lambda-b <= a_2` (since `a_2 > lambda-b+floor(b/2)`) and `a_2 < lambda = m+b`. Thus `a_2` lies in `[m,m+b)` in all cases. (2) is an exact application of the audited three-block Lemma 2(1) to a sub-pattern containing all three variant columns; the "iff no other lambda-window anchor agrees at a_1,a_2,a_3` condition is stated, not assumed. Correct.

### 4. Lemma 2 (left-captured-right-interior end-sweep obstruction) — DEFECT

FAIL (overbroad hypothesis / false as stated).

The lemma states: for O3-left-captured-right-interior `F` at block length `b` with `a_3-a_2 >= b`, no member of `E3_b(F)` is a certificate of `F`.

Counterexample (satisfies every stated hypothesis): `lambda=999`, `b=13`, `(a_1,a_2,a_3)=(1,5,700)`. Then `a_1=1 < 13` (left-captured), `b <= a_3=700 < 986` (right-interior), and `a_3-a_2=695 >= 13`. But the end-sweep member `m=688` gives blocks `[0,13)`, `[688,701)`, `[986,999)`, which cover `a_1=1`, `a_2=5` (both in left end block) and `a_3=700` (in middle block). Therefore this member covers all three variant columns and is not obstructed by the missed-column argument; the lemma's conclusion is false for this case.

Proof gap: the proof observes that the right end block covers neither `a_2` nor `a_3` (correct, since `a_2 < a_3 < lambda-b`) and that one contiguous middle block cannot cover both `a_2` and `a_3` when `a_3-a_2 >= b` (correct), but it concludes "every end-sweep member misses `a_2` or misses `a_3`" without excluding the case where `a_2` is already covered by the left end block `[0,b)`. That case is allowed by the definition (`a_2` may be `< b`).

**Repair (minimal).** Strengthen Lemma 2 to require `a_2 >= b` (middle variant column also outside the left end block), i.e.:

> Let `F` be an O3 window at block length `b` with `a_1 < b`, `b <= a_2 < a_3 < lambda-b`, and `a_3-a_2 >= b`. Then no member of `E3_b(F)` is a certificate of `F`.

Proof: `[0,b)` misses `a_2,a_3` (both `>=b`); `[lambda-b,lambda)` misses `a_2,a_3` (both `< lambda-b`); no length-`b` block covers both `a_2,a_3` (`a_3-a_2>=b`); hence every end-sweep member misses `a_2` or `a_3`, and the named near-copy `F^(i)` for the missed column is an anchor, so count `>=2 > c(F)=1`. This repaired statement is what the witness and the intended "left-captured, two interior separated" picture support. The definition/name should be aligned (either rename or add `a_2 >= b` to the definition).

The source verifier's block [A] does not catch this because its random generator almost never produces `a_2 < b` (gap is `max(b,(a_3-a_1)//3)`), and in 200 trials no `a_2 < b` cover occurred by luck; the counterexample is nevertheless valid.

### 5. Proposition 3 (end-extremes witness)

PASS (numerical claims reproduced). Independently recomputed: `S` primitive, `h=7000`, `L=1000`, `lambda=999`, `k_S=klog(7000)=39` (`5^39 <= 4^39*7000 < 5^40`), `b_3=13`. `c(F)=1`. Variant columns of the three near-copies are exactly `(5,450,993)`. `5<13` and `993>=986`, so O3-end-extremes. Two-block end pattern `F[0,20) union F[980,999)` has count 2. Every end-sweep covering member (13 members) has count 1 in this witness; data-anchored 3-block has count 1. The note's weaker "at least one such member has count 1" is conservative and correct.

### 6. Proposition 4 (left-captured-right-interior witness)

PASS for the witness itself; the label inherits the definition caveat. Independently recomputed: cols `(5,300,700)`, `c(F)=1`, primitive, exact one-column diffs. `5<13`, `13 <= 700 < 986`, `a_3-a_2=400>=13`. Also `a_2=300 >= 13`, so this witness satisfies the repaired Lemma 2 hypothesis. No end-sweep member covers all three and none certifies (0 covers, 0 certs); data-anchored 3-block count 1; end pattern count 3 (not a certificate). The witness is a valid obstruction witness for the repaired statement.

### 7. Verifier quality

PASS for executed checks / FAIL for coverage. The verifier is stdlib-only, exits 0 on pass and exits 1 on `--mutate` (all four blocks caught). It checks the concrete witnesses and a random obstruction family, but block [A] is too narrow for the stated Lemma 2 (it can miss the `a_2 < b` case and did miss it). Block [B]/[C] do not check that `a_2 >= b` in the "interior" witness description except implicitly through the chosen numbers. The mutation harness is the in-file forced-failure pattern (self-mutation), not an independent semantic mutation harness; adequate for the repo convention but weaker than an external adversarial mutator.

## Verdict

**FAIL (defensible repair identified; no M2 closure claim).**

The O3-end-extremes cover/certificate side (Lemma 1) and both concrete witnesses (Propositions 3-4) are correct and reproducible. The obstruction side (Lemma 2) is false as stated because the definition permits `a_2 < b`; a concrete counterexample is `(a_1,a_2,a_3,b,lambda)=(1,5,700,13,999)`, where an end-sweep member covers all three variant columns. The intended obstruction is real under the repaired hypothesis `a_1 < b <= a_2 < a_3 < lambda-b` and `a_3-a_2 >= b`, which Proposition 4 satisfies.

## Required repair before any PASS/integration of the source note

- **R-O3EE-1 (blocking).** Repair Lemma 2 / definition / summary: require `a_2 >= b` (and keep `a_3 < lambda-b`, `a_3-a_2 >= b`). Update the proof to use `a_2,a_3` both outside both end blocks. Update the plain-words summary/commit-text claim to match. Strengthen verifier block [A] to include `a_2 >= b` in the hypothesis and/or add a negative test showing the old hypothesis is insufficient.
- **R-O3EE-2 (minor).** Consider renaming `O3-left-captured-right-interior` or stating explicitly that `a_2` is interior in the obstructed subclass; as written the name is broader than the repaired obstruction condition.
- **R-O3EE-3 (minor).** In block [C] comment/docstring, state `a_2 >= b` explicitly (it holds for the witness but is not named).

No M2 closure claim is made or supported.
