# Audit: `B = L` balanced `(2,3)`/`(3,3)` structural constraints and targeted search

Status: **independent audit note (PASS with repairs).** 2026-12-29, branch
`research/506-s51-bl-balanced-23struct-audit-20261229`, based on target commit
`45a8cea1d41e391adbc9742854f42077e78a8b37`
(`research/506-s51-bl-balanced-23struct-20261229`).

Target note: [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md) and
[verify_506_bl_balanced_23struct.py](verify_506_bl_balanced_23struct.py).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon=1/20`).

## Checklist

- **Scope lock (`epsilon=1/20`, `B=L`, primitive circular singleton own-length
  `L`-spectrum fibre, unknown length `h>=L>=2`, branching allowed, `n` iid
  uniform-start oriented reads of common length `L`, estimator gets neither
  `h` nor `B`, target `N_A <= C N*(B,L,delta)`, worst-case word-RAM `O(nL)`).**
  PASS. Header/body cite exactly `epsilon=1/20`, `B=L>=4`, `4|L`, balanced
  equal-composition primitive circular length-`L` words, singleton own-length
  `L`-spectrum fibre, scope-lock file. No other noise rate, no runtime-claim
  upgrade, no general lower bound.
- **No witness / closure / residual-membership claim.** PASS. Header says "no
  non-`SEP*` witness found; not Lean-checked; no milestone 2 closure claim".
  §5 says "No balanced non-`SEP*` witness for `(2,3)` or `(3,3)`", "No proof
  that `(2,3)` or `(3,3)` non-`SEP*` balanced pairs do not exist", "No proof
  of C-e2, BAL-BL-SEP, or milestone 2 closure", "No O1 resolution and no
  residual-membership claim", and explicitly states that a non-`SEP*` pair
  would still need `B=L` residual obligations and `L > L_cp(C,k)` to be
  relevant as an O1 witness.
- **Imported facts.** PASS. Balanced floor `D_w(h) notin {1,2,3}` /
  primitive `D_w(h)>=4` is cited to
  [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md) (Lemma 1). Triangle
  `D_g(delta) <= e1+e2` is standard Hamming/cyclic-rotation distance. The
  Phi-uncertified thresholds (`(2,2)` first at 20, `(2,3)` at 60, `(3,3)` at
  72) are cited to
  [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
  and recomputed in verifier [A].
- **Section 1 intersection-structure formula.** PASS. For mismatch sets
  `M_i={j : g[j+rho_i]!=S[j]}`, `|M_i|=e_{rho_i}`, `k=|M_1∩M_2|`,
  `s=|{j in M_1∩M_2 : g[j+rho_1]!=g[j+rho_2]}|`, positions outside `M_1∪M_2`
  contribute 0, positions in `M_1△M_2` contribute 1, and positions in
  `M_1∩M_2` contribute `s`; hence
  `D_g(delta)=|M_1△M_2|+s=(|M_1|+|M_2|-2|M_1∩M_2|)+s=e_{rho_1}+e_{rho_2}-2k+s`.
  Verifier [B] checks the formula on sampled/exhaustive-small balanced
  primitive pairs (`L=8` canonical pairs, `L=12` sampled).
- **Section 2 `(2,3)` / `(3,3)` feasible tables.** PASS. Recomputed:
  `(2,3)`, `D in {4,5}` gives only `(k,s,D) in {(0,0,5),(1,1,4)}` (excluded:
  `(1,0,3)`, `(2,0,1)`, `(2,1,2)`, `(2,2,3)`). `(3,3)`, `D in {4,5,6}` gives
  only `(0,0,6),(1,0,4),(1,1,5),(2,2,4)` (excluded: `(2,0,2)`, `(2,1,3)`,
  `(3,0,0)`, `(3,1,1)`, `(3,2,2)`, `(3,3,3)`). The note's exclusion prose is
  correct (it names the boundary cases). Verifier [B] checks both tables and
  the `(2,2)` sanity case `(0,0,4)`.
- **Section 3 `D=4` cycle decomposition.** PASS. Residue cycles of
  `i -> i+h (mod L)` have length `m=L/d`, `d=gcd(L,h)`; nonconstant cycles
  contribute at least 2 cyclic changes and constant cycles 0; total 4 gives
  partitions of 4 into parts >=2, i.e. `(4)` or `(2,2)`. (The even-change
  property of cycles is an additional standard fact but is not needed.)
  Verifier [C] exhaustively checks the cycle-sum identity and the
  `(4)/(2,2)` decomposition for `D=4` on all balanced words for `L=4,8` and
  on 3000 deterministic balanced samples for `L=12`; it also checks
  `D notin {1,2,3}` for balanced words and `D>=4` for primitive balanced
  words on the same ranges.
- **Section 3 balanced-composition consequence.** PASS as scoped structural
  remark. For a 2-change cycle the two-run form with run lengths `r,m-r`
  (`0<r<m`) is correct; constant cycles contribute `m*c_a`; the mod-`m`
  balance equation `m*c_a + delta_{a,1}+delta_{a,2}=L/4=d*m/4` is algebraically
  correct. The note correctly states this is not a contradiction and is
  consistent with the explicit `D=4` witness family (cited). Minor
  non-blocking: `delta_{a,p}` is stated as in `{0,r_p,m-r_p,m}` but `m` is
  impossible for a nonconstant 2-change cycle (the domain is `{0,r_p,m-r_p}`);
  this does not affect the conclusion.
- **Section 4 targeted search.** PASS as negative evidence, with scope
  caveat. The constructive single-swap family matches the code
  (`S_m="CGTA"+("TGCA")^(m-1)`, one transposition in a 36-position window,
  `m in {2..25} ∪ {26,28,...,60}`, `L` up to 240). The random search matches
  the code (2000 random balanced `g` samples for each `L in {60,72,80,120,160}`
  against two fixed balanced `S` choices = 20000 samples total). Reproduced
  run output: "0 (2,3)/(3,3) candidates examined" / "random search checked 0
  (2,3) balanced primitive non-rotation pairs". The note's "produced 0
  candidates..." / "found no (2,3) pair" is literally accurate, and §5
  correctly labels this negative evidence only.
- **Pinned `m=39` witness (E).** PASS. Recomputed: `L=156`, `S=CGTA+(TGCA)^38`,
  `g=S` with swap at positions 0/4, `D_g(4)=4`, cycle decomposition is
  `2,2,0,...,0` (two 2-change cycles), profile prefix `(2,2)`,
  `delta=rho2-rho1=4` (mod 156), mismatch sets disjoint `(k,s)=(0,0)`.
- **Verifier.** PASS. `python3 -I docs/research/verify_506_bl_balanced_23struct.py`
  => `OK (101264 checks)`. `--mutate` =>
  `MUTATION FAIL (2 bad cases): D<4 allowed for balanced (2,3)` (exit 1).
  `python3 scripts/check-research-docs.py` =>
  `research documentation integrity checks passed`.

## Repairs

- **R-001 (minor, note/verifier-output mismatch).** The note recorded the
  mutation output as `MUTATION FAIL (1 bad cases): D<4 allowed for balanced
  (2,3)`, but the verifier actually reports `2 bad cases` (the two `D=3`
  combinations for `(2,3)` under the weakened floor are `(k,s,D)=(1,0,3)` and
  `(2,2,3)`). Repaired the note's mutation line to match the actual script
  output. No script or mathematical claim changed.

## Non-blocking observations

- The random search's 20000 samples produced no `(2,3)` balanced primitive
  non-rotation pair at all (script reports "checked 0 ... pairs"), so it gives
  no evidence about `beta` among actual `(2,3)` pairs; it only shows `(2,3)`
  was not encountered in this narrow sampling regime. The note already states
  this as negative evidence and does not overclaim.
- The constructive search similarly reports 0 `(2,3)/(3,3)` candidates
  examined (none matched the profile prefix in the single-swap window), which
  is weaker than testing many such candidates.
- Verifier contains dead code (`canonical_balanced_words`,
  `targeted_search`/`targeted_search_real`) and `check_D` adds `+1` to the
  check count unconditionally; harmless.
- Section 3's lemma is stated for balanced `w` but the cycle-partition
  argument uses only `D_w(h)=4` and cycle structure; balance is used only in
  the composition-consequence paragraph. Not incorrect.

## Verdict

**PASS with repairs (R-001).** The mathematical claims audited here are
supported: the intersection-structure formula is correct and sample-checked,
the `(2,3)`/`(3,3)` feasible `(k,s,D)` tables follow from floor+triangle+formula,
and the `D=4` cycle decomposition / balanced mod-`m` consequence is correct
and finite-checked in the stated ranges. The targeted search is honestly
reported as limited negative evidence and no witness/closure/O1/residual
claim is made. R-001 aligns the note's recorded mutation output with the
script's actual output.

## Ledger

- Question: Independent audit of
  `research/506-s51-bl-balanced-23struct-20261229` at
  `45a8cea1d41e391adbc9742854f42077e78a8b37` (balanced `(2,3)/(3,3)`
  structural constraints and targeted search for #506 milestone 2).
- Result: PASS with repairs R-001 (note mutation-output count corrected from
  1 to 2 bad cases to match verifier). All scoped structural claims verified
  by argument and by verifier recomputation; no non-`SEP*` witness found; no
  closure/O1/residual claim.
- Epistemic class: audit of proved structural/combinatorial checks plus
  finite computations / limited negative search; no Lean proof; no
  witness, no C-e2/BAL-BL-SEP proof, no milestone-2 closure.
- Assumptions: exactly `epsilon=1/20`; `B=L>=4`, `4|L`; primitive circular
  singleton own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`;
  branching allowed; `n` iid uniform-start oriented reads of common length
  `L`; estimator gets neither `h` nor `B`; balanced equal-composition pairs;
  imported balanced-floor/triangle/Phi/O1 facts as cited in target note.
- Evidence: target commit inspected; `python3 -I docs/research/verify_506_bl_balanced_23struct.py`
  (`OK (101264 checks)`); `python3 -I docs/research/verify_506_bl_balanced_23struct.py --mutate`
  (`MUTATION FAIL (2 bad cases): D<4 allowed for balanced (2,3)`, exit 1);
  `python3 scripts/check-research-docs.py` pass; manual recomputation of
  `(2,3)/(3,3)` feasible tables, mutation cases, and `m=39` pinned witness.
- Failed approaches: none (audit only; R-001 was a direct note correction).
- Recommended next packet: if this front continues, attempt a constructive
  `(2,3)` family realizing `(k,s,D)=(1,1,4)` or `(0,0,5)` (per target note)
  and test beta / O1 / residual-menu obligations explicitly; do not treat
  non-`SEP*` alone as residual membership.
- Branch: `research/506-s51-bl-balanced-23struct-audit-20261229`
- Commit: (this audit commit)
