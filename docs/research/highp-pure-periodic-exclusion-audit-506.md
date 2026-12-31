# Audit: HIGH-P pure-periodic exclusion boundary note/verifier (#506, M2)

**Status.** Independent audit note (research only; not Lean-checked).
**Audit verdict:** PASS (defensible as a small exact boundary note; no M2 closure).
**Date:** 2026-12-31.
**Scope lock:** exactly `epsilon = 1/20`; unknown-length primitive circular
singleton own-length-`L` spectrum fibre truths; common read length `L`; no M2
closure claim.

Audited target (source worktree commit, not this audit branch):
- source worktree: `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_highp_followup4_506`
- commit: `437426784f72aefe84b903e4af0294f616aab628` ("Add HIGH-P pure-periodic exclusion boundary note/verifier (#506 M2)")
- files: `highp-pure-periodic-exclusion-506.md`, `verify_506_highp_pure_periodic_exclusion.py` (in the audited source commit/worktree; not present in this audit worktree base)

## What was checked

1. **Original verifier run (source commit/worktree).**
   `python3 -I docs/research/verify_506_highp_pure_periodic_exclusion.py` passed:
   `OK: 64 checks passed (4 blocks: A B C D)`.
2. **Original mutation test.**
   `python3 -I docs/research/verify_506_highp_pure_periodic_exclusion.py --mutate`
   exited 1 with `MUTATION: 4/4 blocks caught`.
3. **Proposition 1 (pure-periodic exclusion).** Algebraically correct.
   `S_pure = P^k` with integer `k>=2` is a proper power, hence non-primitive.
   For HIGH-P witness parameters (`L=1000, h=5100, p=300`) one has `p < h` and
   `p | h`, so `k=h/p=17>=2`; therefore a pure periodic `S=P^{h/p}` is excluded
   from `C_506(L)` (which requires primitivity). The codebase primitive test
   (`VPR.is_prim`, used by the HIGH-P witness verifier) agrees: `P^{17}` is
   non-primitive and the actual HIGH-P witness `S` is primitive.
4. **Lemma 2 / Corollary 2a (pair/letter delta identity).** Correct for circular
   words: `f_b = sum_c f_{bc} = sum_a f_{ab}` and likewise for `n_b(P)`, hence
   `delta_b = p f_b - n_b h = sum_c delta_{bc} = sum_a delta_{ab}`. Independently
   recomputed on HIGH-P witness, pure-periodic `S_pure`, and BHP-P analog.
5. **Proposition 3 (boundary partition).** The partition is exhaustive
   (some `delta_q != 0` or all zero). In the all-zero case Corollary 2a gives
   all letter deltas zero; route D is unavailable by its zero-signal condition
   (`delta_q != 0` is required by Lemma PM(6), [bal-meter-506.md](bal-meter-506.md)).
   Route A is also unavailable in that case: a pair absent from the run word has
   `n_q=0` and `delta_q=0 => f_q=0` (so Lemma PM(5)'s `f_q>=1` fails), while a
   pair present in the run word has `n_q>0` (so route A does not apply). The
   note's phrasing "route A is non-informative when a symbol is absent" is
   compressed but the conclusion is correct.
6. **HIGH-P witness numbers (independent recomputation).** For `S,P` from
   `verify_506_highp_witness.make_highp()`: `h=5100, p=300, L=1000, m=p*floor((L-1)/p)=900`,
   `f_CC=347, n_CC=29, delta_CC=p*f_CC-n_CC*h=-43800`. `V_CC` (Lemma PM
   definition) gives `m*V_CC = 0.162033... <= delta_CC^2`, and the Bernstein
   route-D read count at precision `|delta_CC|/(3h^2)` is `244896` (matching the
   note's imported `B_D(CC)=244896`).
7. **Scope/cost.** No M2 closure claim, no XREP-RM branch, no `c_RM`/family-size
   change, no Lean claim. Verifier is finite/local (standard library, no search,
   O(h^2) worst-case in the pair-delta/V recomputation over fixed witness size).
8. **Research-docs check.** `python3 scripts/check-research-docs.py` passed in
   the source worktree.

## Issues / caveats (non-blocking)

- The note cites "merged handover context" files
  `bl-balanced-highp-meter-506.md` and
  `highp-route-d-certified-subclass-506.md` (and names
  `verify_506_highp_route_d_certified_subclass.py` in Evidence), but these files
  are not present in the audited source worktree/base. The core claims audited
  here do not depend on them; the imported `B_D(CC)=244896` number is
  independently reproduced. The budget comparator `12,886,097.14` is not traced
  in-tree.
- The note's link-check block (D) whitelists those four absent names as "maybe
  missing context" and skips them. In this commit they are not markdown links, so
  no broken markdown link is masked; the whitelist is defensive but slightly
  misleading.
- The verifier does not re-check `C_506(L)` membership / the HIGH-P run-class
  conditions; it relies on the imported witness constructor and separate
  audited verifiers. This is acceptable for the stated boundary claim.
- The original mutation test is minimal (one injected failure per block).

## Audit verifier

[verify_506_highp_pure_periodic_exclusion_audit.py](verify_506_highp_pure_periodic_exclusion_audit.py)
independently rechecks Propositions 1-3's finite/algebraic witnesses:
pure-periodic non-primitivity, delta identity, HIGH-P `delta_CC`/`V_CC`/Bernstein
count, BHP-P residual-shape witness, and absence of M2-closure claim in the
note. It passes normally and exits 1 under `--mutate`.

## Bottom line

PASS. The commit is a defensible small exact #506 M2 boundary note: it proves
the pure-periodic HIGH-P exclusion and records the remaining all-delta-zero /
non-pure-periodic residual without claiming M2 closure. Imported budget/source
names for the route-D context should be made in-tree when those handover notes
are present.
