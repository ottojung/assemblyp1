# Audit: run-rich XREP witness family (TWO/BAL 1-mer meters) (#506)

Status: independent audit note. 2026-12-25.
Auditor: Iceman Free (OpenCode), read-only audit against target; did not write the target.

## Target

- Branch: `origin/research/506-s51-runrichwitness-20261225`
- Commit: `44a8c8810f8a163adb420da8b6e62ca2388d35bc` (`research: add run-rich XREP witness family (TWO/BAL 1-mer meters) (#506)`)
- Files: `docs/research/runrich-witness-506.md`, `docs/research/verify_506_runrich_witness.py`
- Base context at target: `42501c0d6` (optimal-noisy ancestor); target is ahead of `origin/optimal-noisy` merge-base `57b990cbd` and merges cleanly into `origin/optimal-noisy` (`git merge-tree` shows only the two added files, no conflict).

## Scope / non-claims

The note is within #506 scope (exactly `epsilon = 1/20`, primitive circular singleton own-length L-spectrum fibre truths, unknown length `h >= L >= 2`, common read length `L`). It states no closure claim, no general lower bound, no milestone-2 completion claim, and no C_506-membership claim. It labels claims `[proved]` / `[numerical]` and marks itself not audited / not Lean-checked. This is appropriate.

## Checks performed

1. Read the target note and verifier in full (from the target commit), plus the cited local notes on the current branch: `joint-input-linear-goal-506.md`, `medium-and-dominant-runs-506.md`, `periodic-run-counts-506.md`, `two-block-certificates-506.md`.
2. Recomputed the arithmetic/parameters independently:
   - `S_{L,m}=A^m G C^m T G^m A T^m C`, `h=4m+4 >= 4L+4 >= 1604 >= 2L` for `L>=400`.
   - `klog(1604)=33, klog(3204)=36, klog(3604)=36, klog(6004)=38, klog(12004)=42`.
   - Reference `L=1000,m=1500,h=6004,k=38`: `(5/4)^38 <= 6004 < (5/4)^39`; `Omega=(1500-38+1)/38=1463/38=38.5`; `Omega+1/(2k)=38.5+1/76=38.513... > 23`.
   - Small-L admissible `L=400,m=900,h=3604,k=36`: `Omega=24.0277...`, `Omega+1/(2k)=24.0416... > 23` (R4 fails).
   - Boundary `L=400,m=800,h=3204,k=36`: `Omega=21.25`, `Omega+1/(2k)=21.2638... <= 23` (R4 holds), as the note states.
   - Letter counts `f_A=f_C=f_G=f_T=m+1`, sum `4m+4=h`; `D'=h-4(m-k+1)=4k`.
3. Checked the structural arguments against the construction:
   - Maximal matches are exactly one length-`m` run and one singleton per letter (positions checked: A at `0..m-1` and `3m+2`, etc.), so no maximal match length lies in `[k,lambda-1]` (`1 < k` and `m >= L > L-2 = lambda-1`). GAP/ISO condition used is consistent.
   - The 8 cyclic cross-letter 2-grams are `AG,GC,CT,TG,GA,AT,TC,CA`, each occurring once; every non-run lambda-window contains such a boundary 2-gram, giving R1/R2. R5 witness `A^lambda G` has count 1. R6+ holds because only the four disjoint long runs have length >=k.
   - Winding-free 1-mer null space: constraints `v_0+v_{A/C/G/T}=0` force `v=t(1,-1,-1,-1,-1)` and `D_v=t(h-sum_b f_b)=0`. 2-mer remark is consistent (`AG` free, `f_AG=1`).
4. Reran the target verifier and mutation:
   - `python3 -I docs/research/verify_506_runrich_witness.py` -> `OK: 91 checks passed (instances=4, klog+arithmetic)`.
   - `python3 -I docs/research/verify_506_runrich_witness.py --mutate` -> `MUTATION: caught (boundary R4 does not fail)` (exit 1).
5. Checked scope/claim hygiene against the packet: no other noise rates, no closure/lower-bound/milestone-2 claim, no change of goal.

## Findings (repairs)

**R-RRW-1 (low, exposition).** Lemma 1(1)'s period argument is informally phrased ("forces a mismatch within distance at most max(p,q)+1...") and could be read as gappy. The conclusion is correct. A tighter argument: a lambda-window crossing a separator is `A^p X B^q` with `p,q>=1`, `p+q=lambda-1`, `X!=A,B`. A period `r <= tau` would require `X=s[p]=s[p-r]` or `s[p+r]` when in range, impossible because `s[p-r]=A` for `r<=p` and `s[p+r]=B` for `r<=q`; hence `r>p` and `r>q`, so `r >= max(p,q)+1 >= ceil((lambda+1)/2) >= floor(L/2)+1 > tau` (for `L>=400`, `tau<=100` while `max(p,q)+1 >= 200`). The verifier already brute-forces the consequence (only homopolymer run windows) on all listed instances.

**R-RRW-2 (low, verifier).** `--mutate` covers only one mutation (boundary R4 sign/direction). The positive checks are substantive (run decomposition, brute-force R1/R2 over all non-run windows, R5/R6+, D'/Omega arithmetic, null-space rank, 2-mer witness), but mutation coverage could be broadened (e.g. flip R4 for reference, break null-space signal, alter AG count). Non-blocking for this witness note.

No mathematical error found. No scope violation found.

## Item verdicts

1. **Witness/construction/math correct and scoped:** PASS with repair R-RRW-1 (low exposition tightening only; conclusion and checked consequences are correct).
2. **Rerun verifier + --mutate:** PASS (both pass/caught). R-RRW-2 notes thin mutation coverage.
3. **Parameters explicit and arithmetic checked:** PASS.
4. **No closure/milestone-2 claim:** PASS.

## Ledger

- Question: Independent audit of `origin/research/506-s51-runrichwitness-20261225` (44a8c88), run-rich XREP witness family defeating periodic-run-count / single-letter 1-mer meter styles on the stated `S_{L,m}` family.
- Result: Construction, parameter arithmetic, run structure, R1/R2/R5/R6+, Omega/R4 calculation, (L*) failure, and 1-mer winding-free null-space/signal collapse all check out; verifier passes and mutation is caught. No closure/general-lower-bound/milestone-2/C_506-membership claim made.
- Epistemic class: audit of target note claims + independent arithmetic recomputation + verifier rerun (`OK: 91 checks passed`) + mutation rerun (caught). Target note's own claims remain `[proved]`/`[numerical]` as labelled; C_506 membership is explicitly not checked.
- Assumptions: Scope lock `joint-input-linear-goal-506.md` (#506, epsilon=1/20); cited imported lemmas (TB/GI/FL/SC/LM/XR'/UNIT) taken as cited/audited per their notes; no Lean check performed.
- Evidence: `docs/research/runrich-witness-506.md` at 44a8c88; `docs/research/verify_506_runrich_witness.py` at 44a8c88; local reruns shown above; arithmetic recomputation in shell.
- Failed approaches: None needed; no counterexample found.
- Recommended next packet: Apply R-RRW-1 wording tightening in the target note (or carry as merge note) and optionally add 1-2 more `--mutate` cases (R-RRW-2). Then proceed with the actual next-step packets named by the source notes (2-mer/pair/weighted multi-run meters or two-block certificates) rather than revisiting this witness.
- Branch and commit: `research/506-s51-runrichwitnessaudit-20261225` (based on 44a8c88, merge-tree clean into `origin/optimal-noisy`), commit recorded below.

Overall for merge into `optimal-noisy`: **PASS with repairs R-RRW-1..R-RRW-2 (low; R-RRW-1 applied in place, R-RRW-2 mutation-coverage note only).**
