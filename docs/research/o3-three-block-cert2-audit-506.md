# Independent audit: end-hit O3-type DA 3-block certificate followup2 (#506 M2, `epsilon = 1/20`)

Status: independent audit note (no merge, no M2 closure claim). 2026-12-31, on branch `audit/506-s51-o3-three-block-cert2-20261231` based on `origin/optimal-noisy` tip `6950bc2d8`. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Audited packet

- Source repo/path (read-only): `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/repo`
- Commit: `03343c97968180e5723788403fee3a2cc6c68fb6` (`research: O3 three-block cert followup2 (#506 M2)`)
- Files: `docs/research/o3-three-block-cert2-506.md`, `docs/research/verify_506_o3_three_block_cert2.py`
- Audit basis: `origin/optimal-noisy` (`6950bc2d8`) in this worktree.

## Checks performed

1. **Scope lock / non-overclaim.** The note is explicitly scoped to #506 milestone 2, exactly `epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator receives neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case word-RAM $O(nL)$. It states "not independently audited; not Lean-checked", "no leaf label is changed, no merged note is edited, and milestone 2 is not claimed". Section 4/ledger disclaim data-selection rule, universal end-hit coverage, band closure, lower bound, M2 completion, C_506 membership of Witness E1 beyond imported construction pattern, and any result outside `epsilon=1/20` / the stated class. No closure/overclaim found.
2. **Target verifier (from worktree root).** Copied the two audited files into `docs/research/` on the audit branch (temporary, not committed) and ran:
   - `python3 -I docs/research/verify_506_o3_three_block_cert2.py` -> `OK: 6 checks passed (A B B2 C D L)` (witness `h=7000 L=1000 kS=39 cols=(10,450,990) c(F)=1 prim=True`; `blocks=[(0,20),(447,6),(986,13)] c(P*)=1`; control `bad_mid=(20,6) c(bad)=2`; `union_fail=1.46484e-06 <=2^-12 m2=824439367772`; `fixed_end_cover_count=2 misses_by_fixed=[450]`).
   - `python3 -I docs/research/verify_506_o3_three_block_cert2.py --mutate` -> exit 1, `FAIL` with all blocks broken.
3. **Witness/constants (independent spot check).** Independently reconstructed `S` with `Random(50661)`, `h=7000`, copied `S[0:999)` to positions 2000/3500/5000 and advanced offsets 10/450/990 cyclically in `ACGT`. Confirmed: primitive, `c(F)=1` by direct cyclic scan, exact one-column differences at `[10]`, `[450]`, `[990]`, `klog(7000)=39`. Gaps are `440,540 >= 350` (note's `beta=350` is valid; actual min gap is 440).
4. **Lemma C arithmetic/proof.** Checked (1): `a1=10 < 20=b1`, `a3=990 >= 986=lambda-b3`; `a2=450` is outside `[0,20)` and outside `[986,999)` (and the general inequalities in the proof hold given `k<=beta`, spacing, end-hit). Checked (2): `d=a2+(b2-floor(b2/2))=453` gives middle block `[447,453)` containing `a2`, and admissibility `b1+b2=26 <= 453 <= 986=lambda-b3` holds; the proof's inequality chain is valid. Checked (3): block union covers all three variant columns, so Lemma 2(1) of [three-block-o3-506.md](three-block-o3-506.md) (imported) applies; `c(P*)=1` is confirmed by verifier. Checked (4): DA family size/cost is an imported Lemma A/Lemma 4 consequence, not re-proved here.
5. **Control/nontriviality.** Leftmost admissible middle block `[20,26)` misses `a2=450` and has count 2 (target verifier and independent audit verifier), consistent with Lemma B / the non-end-hit obstruction intuition.
6. **Imported references.** The cited claims match the referenced notes: Lemma 2(1) in `three-block-o3-506.md` gives the "covers all three variant columns => certificate iff no other window matches those three columns" criterion; Lemma A in `o3-three-block-affordable-obstruction-506.md` gives fixed-two-anchor $O(nL)$/Bernstein-union accounting; Lemma B gives the one-variant-column obstruction context.
7. **Docs/build hygiene.** `python3 scripts/check-research-docs.py` passes on the audit-branch worktree state (run after writing audit files).

## Non-blocking notes

- The target verifier contains an unused `cF` variable and a representative `H=8000` accounting sanity check (not tied to the witness) with `B_sample`/union formula matching imported convention; this does not affect the audited claim.
- The note states `beta=350`; the actual witness gaps are 440 and 540, so 350 is a conservative valid parameter.
- C_506 membership of Witness E1 is intentionally not claimed/rechecked; the audited result is the end-hit certificate/count statement.

## Verdict: PASS

The packet's scoped claim is supported: Lemma C is a correct small arithmetic/combinatorial consequence of the imported lemmas under the stated end-hit condition, the Witness E1 numerical certificate/control checks reproduce, the target verifier passes and mutates fail, and there is no scope/closure/overclaim violation.
