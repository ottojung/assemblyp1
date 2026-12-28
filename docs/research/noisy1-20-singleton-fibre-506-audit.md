# Audit: `noisy1-20-singleton-fibre-506.md` / `verify_1-20-singleton-fibre.py` (#506 M2)

Status: **independent audit note; no Lean; no milestone 2 closure claim.** Session 51, 2026-12-28, branch `research/506-s51-singletonfibreaudit-20261228`, based on `origin/optimal-noisy` (690b7eaa). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Target (audited as-is, not authored here): `packet-branch` commit `abde627e8fa4ff45b11479ab89df22f8da6f95d0` (`docs/research/noisy1-20-singleton-fibre-506.md`, `docs/research/verify_1-20-singleton-fibre.py`). The target files were copied into this audit branch for inspection; no merge of `packet-branch` into `optimal-noisy` was performed.

## 1. Mathematical correctness

**Verdict: FAIL.**

The central claim is mathematically wrong under the stated #506 model (epsilon=1/20 symmetric substitution, iid uniform-start oriented reads of common length `L`, primitive circular singleton own-length `L`-spectrum fibre, estimator receives neither `h` nor `B`).

### 1a. Model/definition issues

- **Uniform-start mixture ignored.** The model states uniform start position. For candidate genome `X`, the read likelihood is `P(r | X) = (1/L) * sum_{j=0}^{L-1} P(r | X, j)`, a mixture over starts. The note's formula treats the likelihood/log-likelihood ratio as a per-position product without averaging over starts/rotations.
- **Wrong per-wrong-base probability.** Symmetric substitution with epsilon=1/20 gives `P(match)=19/20` and `P(specific wrong base)= (1/20)/3 = 1/60`. The note's formula uses `log(1/20)` where `log(1/60)` would be the per-wrong-base term, and the displayed "Lambda" ratio uses `(1/20)^{count_mismatches}` as if 1/20 were a per-base mismatch probability.
- **Ill-defined `b_i`.** The note defines `b_i = 1` if read position `i` matches `S` but not the corresponding position under `T`'s rotation, but it does not specify which rotation of `T` (or of `S`) is meant, and it does not condition on the read's true start. For a uniform-start read, no single fixed alignment is given.
- **Expectation identity has wrong sign/magnitude.** The note claims `E[ell(r)] = d_H(S,T) * log(19/20) + (L - d_H(S,T)) * log(1/20)`. Since `log(19/20) < 0` and `log(1/20) < 0`, this is negative for every `d_H >= 0` (e.g. `L=2,d_H=1` gives `-3.047`). The true expected log-likelihood ratio under reads generated from `S` must be non-negative (it is a KL-divergence-like quantity): for `S=AC, T=AG, L=2` the actual value is `+3.684963...` (uniform-start mixture) / `+3.773515...` (fixed alignment).

### 1b. Concrete counterexample (stated model, uniform-start)

`L=2, epsilon=1/20, S="AC", T="AG"` (primitive, not rotations of each other, `d_H(S,T)=1`, singleton own-length L-spectrum fibre in this small instance). Read `r="AC"`.

- `P(r|S) = (1/2)[P(r|S,start=0) + P(r|S,start=1)] = (1/2)[(19/20)^2 + (1/60)^2] = 65/144 = 0.451388...`
- `P(r|T) = (1/2)[P(r|T,start=0) + P(r|T,start=1)] = (1/2)[(19/20)(1/60) + (1/60)^2] = 29/3600 = 0.00805556...`
- Actual `log(P(r|S)/P(r|T)) = +4.025967...`

Note formula (best charitable fixed-T-rotation reading): `b_1=1, b_0=0` gives `1*log(19/20) + 1*log(1/20) = -3.047026...` (wrong sign and magnitude). The displayed Lambda ratio `(19/20)^{count_mismatches}*(1/20)^{count_mismatches}` gives the same wrong value. No T-rotation choice makes the note formula equal the actual uniform-start log-likelihood ratio for this read.

### 1c. Independent exhaustive recomputation (L=2,3,4,5)

Independent script `/tmp/opencode/indep34.py` (L=2-4) and compiled `/tmp/opencode/l5.c` (L=5), both written from scratch (not reusing target verifier), computed actual `P(r|X)=(1/L)sum_j P(r|X,j)` under epsilon=1/20 symmetric substitution and compared with the note formula over all canonical non-rotation-equivalent primitive pairs and all reads/starts.

| L | prim reps | pairs | reads/pair | total read checks | actual E[logLR]>0 | note E == actual E | note E sign wrong | per-read formula matches (any T-rotation) | max |noteE-actualE| |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 6 | 15 | 16 | 240 | 15/15 | 0/15 | 15/15 | 0/240 | 6.898736664827992 |
| 3 | 20 | 190 | 64 | 12160 | 190/190 | 0/190 | 190/190 | 0/12160 | 10.527950781084929 |
| 4 | 60 | 1770 | 256 | 453120 | 1770/1770 | 0/1770 | 1770/1770 | 0/453120 | 14.331368419485385 |
| 5 | 204 | 20706 | 1024 | 21202944 | 20706/20706 | 0/20706 | 20706/20706 | 0/21202944 | 18.1381329542 |

Worst L=5 pair by E-formula error: `S=ACCCC, T=AGGGG, dmin=4, actualE=14.9372275, noteE=-3.20090545`.

The actual expected log-likelihood ratio is positive for every tested pair (as required); the note's formula is never equal and has the wrong sign for every tested pair/read.

### 1d. Scope-lock / claim-boundary checks

- epsilon=1/20 only: **PASS** (note states epsilon=1/20; no other rates).
- No Lean claim: **PASS** (explicitly "not Lean-checked").
- No milestone completion claim: **PASS** (explicitly "no milestone 2 closure claim").
- No new label upgrade: **PASS** (labeled finite verifier / small exact research note).
- Scope lock referenced: **PASS** (links `joint-input-linear-goal-506.md`).

## 2. Verifier

**Verdict: FAIL.**

Command run (repo root, copied target verifier):

```text
$ python3 -I docs/research/verify_1-20-singleton-fibre.py
OK: 43332 checks passed
```

The count is reproducible, but the verifier is vacuous for the note's central claim:

- It never computes `P(r|S)` or `P(r|T)`, never averages over uniform starts, never computes a log-likelihood ratio, and never checks the stated formula or expectation identity.
- V1 checks only `total_prob > 0` for a fixed-genome read distribution (not `== 1`; the exact sum is 1 by construction but the verifier does not assert it).
- V2 loops over rotations but asserts nothing (only increments `checks`).
- V3 checks only `n_match + n_mismatch == L`.
- V4/V5 check only `0 <= d_H(S,T) <= L`.
- The note describes V1-V4 as checking decomposition/Hamming-count equality and the expectation identity by explicit summation over all 4^L reads; the code does not perform these checks.
- L=5 is not checked although the note states L<=5 / "L=2,3,4,5" for V1.

### 2a. Mutation/adversarial checks (10+)

Mutations applied to `/tmp/opencode/target_verify.py` (independent copies); result is whether the mutated verifier still printed `OK`:

| # | Mutation | Result |
|---|---|---|
| 1 | `Frac(19,20)` -> `Frac(1,10)` in V1 model | STILL PASSES (`OK: 43332`) |
| 2 | `Frac(1,60)` -> `Frac(1,20)` (wrong mismatch prob) | STILL PASSES (`OK: 43332`) |
| 3 | Add V2 assertion `matches_rot == matches_S` for arbitrary rotations | CAUGHT (AssertionError; this mutation is itself false) |
| 4 | Make `is_primitive` return True on period hit | STILL PASSES (`OK: 46944`) |
| 5 | Strengthen V1 to `total_prob == 1` | STILL PASSES (`OK: 43332`) |
| 6 | V1 wrong mismatch prob `1/20` instead of `1/60` (total prob becomes !=1) | STILL PASSES (`OK: 43332`) |
| 7 | Add real check of note's per-read formula | CAUGHT (`note formula wrong`, -3.047..., 4.026...) |
| 8 | `hamming_dist` always 0 | STILL PASSES (`OK: 43332`) |
| 9 | Add real check of note's E formula | CAUGHT (`note E wrong`, -3.047..., 3.685...) |
| 10 | Loosen Hamming range to `-1 <= d <= L+5` | STILL PASSES (`OK: 43332`) |
| 11 | Restrict to `L=2` only | STILL PASSES (`OK: 1212`) |
| 12 | `Frac(1,60)` -> `Frac(1,3)` | STILL PASSES (`OK: 43332`) |
| 13 | Swap `hamming_dist(T,S)` | STILL PASSES (`OK: 43332`) |

Only mutations 7 and 9 (which add an actual check of the note's claim) catch the bug. Mutation 3 catches an intentionally wrong assertion. All other statement-level mutations that break the model/coverage pass.

## 3. Independent recomputation

**Verdict: FAIL (confirms note claim is false).**

See §1c table. Independent recomputation tested the claimed per-read formula and claimed E identity against the actual uniform-start symmetric-substitution likelihood for all canonical primitive non-rotation-equivalent pairs and all reads/rotations for `L=2,3,4,5`. Result: 0 formula matches in 21,668,664 read checks; 0 E matches and 22,681/22,681 wrong-sign E values across 22,681 pairs.

## 4. Docs/scope/merge cleanliness

**Verdict: PASS with repairs needed (target-note issues).**

- `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed`.
- Relative links in the target note resolve (`joint-input-linear-goal-506.md`, self-name verifier reference).
- No unrelated files in target commit (`A docs/research/noisy1-20-singleton-fibre-506.md`, `A docs/research/verify_1-20-singleton-fibre.py`; the two `D` files are only relative to local `origin/optimal-noisy` diff view because packet-branch is behind/missing them, not part of the packet change itself).
- Scope lock explicit: epsilon=1/20, no Lean claim, no milestone completion claim, no new label upgrade.
- No `axiom`/`sorry`/`admit` in target note/verifier.
- Commit signature/trailers (target): `abde627e` is `gpg: Good signature from "Otto Jung (automation) <otto.jung@vauplace.com>" [ultimate]`, author/committer Otto Jung; trailer `Co-authored-by: Codex <223734131+codex@users.noreply.github.com>`. (Verified by `git log --show-signature -1 --format=fuller abde627e`.)
- Merge cleanliness: target changes are two new files only; copying them onto `origin/optimal-noisy` is mechanically clean. Mathematical/content merge is **not** clean because the claim is false and the verifier is vacuous.

## Repairs

No mathematical repair applied. The central claim is false under the stated model; a correct replacement would be a different claim (e.g. fixed-alignment single-read likelihood algebra, or the true uniform-start mixture log-likelihood ratio / KL computation) and must not be silently substituted here.

Recommended repair direction (for a follow-up packet, not applied): restate the per-position channel algebra for a *fixed* start/orientation as `log P(r|S,j) = m*log(19/20) + (L-m)*log(1/60)`, then derive the fixed-alignment expected log-likelihood ratio `E_{r~P(.|S,j)}[log P(r|S,j)/P(r|T,j)] = d_H(rot^j(S),rot^j(T)) * D_1/20` with the correct per-differing-position KL `D_1/20 = (19/20)log(57) + (1/60)log(1/57) = 3.7735145...`; separately handle the uniform-start mixture `P(r|S)=(1/L)sum_j P(r|S,j)` if needed. Any repaired verifier must assert the repaired formula against actual computed likelihoods.

## Final verdict

1. Mathematical correctness: **FAIL** (formula/E identity wrong under stated uniform-start model; sign/magnitude wrong; wrong per-base probability; rotation mixture ignored).
2. Verifier: **FAIL** (prints `OK: 43332 checks passed` but is vacuous for the claim; mutation tests confirm).
3. Independent recomputation: **FAIL for the note claim / PASS as counterexample evidence** (L=2-5 exhaustive counterevidence, 0/21,668,664 read matches, 0/22,681 E matches).
4. Docs/scope/merge cleanliness: **PASS** (docs check passes; scope lock/labels/signature/trailers clean; file-level merge clean).

Overall for merge into optimal-noisy: **FAIL. Do not merge as-is. The note's central formula and expectation identity are false under the stated #506 uniform-start model, and the verifier is vacuous (passes while the claim is false).**
