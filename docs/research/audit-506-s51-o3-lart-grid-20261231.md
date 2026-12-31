# Audit: O3 LART finite-gap grid note (#506 M2, exactly `epsilon=1/20`)

**Audited commit:** `2aaff7badbec7fd87c4e325e942a2202afd4666b` (`research: add LART finite-gap grid note for left-captured O3 subclass (#506 M2)`)
**Source worktree:** `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_o3_family6_506`
**Audit date:** 2026-12-31
**Auditor:** Iceman Free (OpenCode) (independent audit)
**Verdict:** PASS (defensible small exact packet; no M2 closure)

## Scope

Audited files (commit 2aaff7bad only):
- `docs/research/o3-lart-grid-506.md`
- `docs/research/verify_506_o3_lart_grid.py`

Scope lock respected: exactly `epsilon=1/20`, primitive circular singleton
own-length `L`-spectrum fibre, unknown `h>=L>=2`, common `L`, $n$ iid
uniform-start oriented reads, estimator gets neither $h$ nor $B$, target
$N_A <= C N^*(B,L,\delta)$, $0<\delta<=1/8$, worst-case $O(nL)$.
No merged note edited; no leaf label changed; no M2 closure claim.

## Checks run

- `python3 -I docs/research/verify_506_o3_lart_grid.py` (source worktree): `OK`.
- `python3 -I docs/research/verify_506_o3_lart_grid.py --mutate` (source worktree): exits 1 (`A: grid arithmetic failed ...`).
- `python3 -I docs/research/verify_506_audit_s51_o3_lart_grid.py`: `OK`.
- `python3 -I docs/research/verify_506_audit_s51_o3_lart_grid.py --mutate`: exits 1.
- `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed`.

## Claim verification

1. **Imported boundary (Lemma D(c) / LART Lemma 1).** The note's Lemma 1(a),(b)
   are the per-gap LART dichotomy (imported Lemma 1 of
   `o3-one-end-lart-506.md`) quantified/unioned over `g in G`; this is a
   sound lift (a certificate for any member certifies the union; obstruction
   for every member obstructs the union). [proved lift]
2. **Arithmetic window (Lemma 1(c)).** For intervals
   `[a2+1,a2+b2]` and `[a3+1-g,a3+b3-g]` (lengths `b2`,`b3`), nonempty iff
   `a2+1 <= a3+b3-g` and `a3+1-g <= a2+b2`, i.e.
   `D32-b2+1 <= g <= D32+b3-1` (`s=b2+b3-1` values). Interior conditions
   `a2>=b1+b2-1`, `a3+b3<=lambda` make admissibility bounds redundant. Checked
   algebraically and by exhaustive small cases in the audit verifier.
3. **Contiguous-grid coverage (Lemma 1(d)).** For `g_j=g0+j*s`,
   window `[g_j-b3+1, g_j+b2-1] = [g0-b3+1+j*s, g0-b3+1+(j+1)*s-1]` gives
   adjacent disjoint union `J_m(g_0)` of length `m*s`. Pigeonhole: each gap
   covers <= `s` D32 values, so `|G|` gaps cover <= `|G|*s` values of any
   interval. Correct.
4. **Cost.** `O(|G|*L)` candidates (one sliding `d` over an `O(L)` admissible
   range per fixed gap) is correct.
5. **Witnesses.** Constructed left-captured/right-avoiding O3 witnesses
   (`L=1000,h=7000,lambda=999`, split `(13,13,13)`, `s=25`) reproduce the
   stated count/coverage behavior: D32=350 obstructed at `g=100` and by
   `G_2(100)` but certified by `G_11(100)`; D32=70 incompatible with `g=100`
   but certified by `g=70`; D32 outside a chosen grid is obstructed on that
   grid and certified after extension. Original O3 is not left-captured (sanity).
6. **Epistemic discipline.** Labels [definition]/[proved]/[numerical]/[imported]
   are used; "certificate-form" / count-1 equivalence is correctly conditioned
   on "no other lambda-window anchor agrees at a1,a2,a3" (Lemma 2(1) import).
   No M2 closure claim.

## Caveats (non-blocking)

- **Feasibility definition is conservative.** The note defines feasible tail
  gap as `b3 <= g <= lambda-b3-(b1+b2)` (and the verifier matches). The actual
  nonempty LART admissible-d condition is `g <= lambda-(b1+b2)`. The extra
  `-b3` excludes 13 boundary values in the `L=1000,(13,13,13)` regime
  (961..973) that still admit a nonempty (sometimes singleton) `d` range.
  This narrows the stated class/cost envelope but does not make any stated
  certificate/obstruction claim false; all witnesses/grids lie well inside.
- **"Feasible interior D32-values"** in Lemma 1(d) is slightly informal (not
  separately defined), but the arithmetic pigeonhole argument is explicit and
  correct.

## Verdict

PASS. The finite-gap grid arithmetic, coverage/obstruction dichotomy,
witnesses, scope lock, and no-M2-closure discipline are defensible. The
feasibility-bound conservatism is recorded as a non-blocking caveat.
