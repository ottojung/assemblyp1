# Independent audit: general `r`-block spread-near-copy boundary note (#506)

**Target (audited as-is):** `origin/research/506-s51-o3general-20261225` at `786847e17bd83c4191c2ed0ab281f227ee17172e` ("research: general r-block spread-near-copy counting obstruction (#506)", 2026-12-25).  
**Audit branch:** `research/506-s51-o3generalaudit-20261225` (based on target; `origin/optimal-noisy` already merged, merge-tree clean).  
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (M2, exactly `epsilon = 1/20`, primitive circular singleton own-length L-spectrum fibre, unknown `h >= L >= 2`, common `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N^*(B, L, delta)`, worst-case `O(nL)`). No closure/milestone claim.

## Files reviewed

- `docs/research/o3-general-506.md`
- `docs/research/verify_506_o3_general.py`
- Referenced context: `docs/research/three-block-o3-506.md` and its review; `docs/research/two-block-certificates-506.md` (Lemma C2, Proposition MB, Proposition COST, imported and audited); `docs/research/medium-and-dominant-runs-506.md` (conventions); `docs/research/periodic-run-counts-506.md` (read; no O3/general-r claim used); `docs/research/joint-input-linear-goal-506.md`.

## Reruns (independent)

Commands run in this worktree (`python3 -I`):

| Command | Result |
| --- | --- |
| `python3 -I docs/research/verify_506_o3_general.py` | `OK: 4 blocks passed` (`[A] 49 combinatorial cases, 49 word cases (r=1..4)`; `[B] 42 exact count cases (r=1..5)`; `[C] 10 ratio/monotonicity/asymptotic cases`; `[L] links/text OK`) |
| `python3 -I docs/research/verify_506_o3_general.py --mutate` | `MUTATE: caught 4/4` (exit 1) |
| `python3 scripts/check-research-docs.py` | `research documentation integrity checks passed` (exit 0) |

## Item (1): statement/proof/obstruction correctness and scoping

1. **Definition (spread near-copies, general `r`).** Matches the MB setup in `two-block-certificates-506.md` §7 and the three-block note: `c(F)=1`, `r+1` other `lambda`-windows each differing from `F` at exactly one column `a_i`, ordered `a_1 < ... < a_{r+1}`, with `a_{i+1}-a_i >= beta`. The definition does not assume these are the only nearby windows and does not assume `S in C_506(L)` except where stated; existence for `r>2` is not claimed. *Pass.*

2. **Lemma 1 (general block lower bound).** Correct. A contiguous block of at most `beta` letters has width at most `beta-1`, so it contains at most one variant column; `r` such blocks cover at most `r` of the `r+1` columns. The missed near-copy `F^(i)` agrees with `F` on the whole pattern, so `c(P) >= 2 > c(F)=1`. This is the MB argument specialized to `(r,beta)`-spread windows, reproduced locally. Scope is correctly limited to contiguous blocks of length at most `beta`. *Pass.*

3. **Corollary 1 (necessary block count).** The obstruction clause is proved by Lemma 1. The target correctly separates the proved obstruction from the `r=2` numerical witness (O3) and the unconstructed `r>2` case; no universal existence claim is made. *Pass.*

4. **Lemma 2 (contiguous `r`-block placement-count identity).** Correct under the note's stated convention `g_i >= 0` (adjacent blocks permitted). Stars-and-bars gives `P_r(lambda,k)=C(N+r,r)` total and `I_r(lambda,k)=C(N+r-1,r-1)` end-aligned, `N=lambda-k`; the asymptotics `Theta(L^r)` / `Theta(L^{r-1})` follow for fixed `r` with `N=Theta(L)`. The verifier checks the exact identities for `r=1..5` and the `r=2/r=3` note-matching cases. *Pass.*

5. **Proposition 3 (full-family inherited-row obstruction).** The counting part (items 1-3 and the counting part of item 4) follows from Lemma 2. The affordability conclusion is correctly labelled as a judgement based on the imported two-block row-inheritance/`Full(H)` accounting, not a universal lower bound. It does not analyze pruned, data-chosen, band-specific, or non-block routes, and does not claim closure. *Pass.*

6. **Scoping.** The note stays inside the #506 M2 scope lock: it does not consider other noise rates, does not claim general lower bounds or milestone completion, keeps source facts, computations, and judgements distinct, and states no closure claim. *Pass.*

## Item (2): verifier and `--mutate`

- Default run passes (`OK: 4 blocks passed`).
- `--mutate` fails as required (`MUTATE: caught 4/4`, exit 1).
- `scripts/check-research-docs.py` passes.
- The mutation mechanism is the in-verifier forced-failure style (as in prior audited notes); it exercises every block's failure path. Not a correctness blocker.

No verifier defect found; no repair applied.

## Item (3): no closure/milestone-2 claim

The note repeatedly states it is not independently audited/Lean-checked at target time, carries "No closure claim", and its ledger/next-packet section recommends only a local follow-up (an affordable pruned/anchored family or a constructive `r>2` witness). It does not claim M2 completion, an affordable `r`-block proposer, or that O3-type truths are closed. *Pass.*

## Repairs applied

None. The note and verifier are internally consistent and match the cited audited notes; no mathematical, verifier, or scope repair was required.

## Residual risks / non-blocking

- `C_506(1000)` membership for the O3 witness is imported from the two-block note/verifier, not recomputed here; explicitly disclaimed in the note.
- Existence of `(r,beta)`-spread near-copy truths for `r>2` remains judgement/unconstructed, as stated.
- The affordability conclusion is an accounting obstruction for the imported full-regime model, not a universal lower bound.
- The placement count permits adjacent blocks (`g_i >= 0`) by the note's own definition; this is internally consistent with the verifier and with the cited three-block note's count convention.

Overall for merge into `optimal-noisy`: **PASS**