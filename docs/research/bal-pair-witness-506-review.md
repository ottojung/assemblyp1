# Independent audit: bal-pair-witness-506.md (BAL pair-meter obstruction witness on the run-rich family; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-25
**Audit target:** branch `origin/research/506-s51-balpairwitness-20261225` at `125d2a2269e5668d494ab523837ac8508ab4309f` —
`docs/research/bal-pair-witness-506.md` and `docs/research/verify_506_bal_pair_witness.py`.
Audited from scratch against `origin/optimal-noisy` (merged into this audit branch for merge cleanliness)
and the imported, audited results it cites:
[runrich-witness-506.md](runrich-witness-506.md) (audited-as-cited),
[bal-meter-506.md](bal-meter-506.md) (audited, PASS with repair R-BALM-1),
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (audited, PASS with repairs R-MD-1..R-MD-5),
[periodic-run-counts-506.md](periodic-run-counts-506.md) (audited, PASS with repairs R-PR-1..R-PR-5),
and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Verdict

**PASS with repair R-BPW-1 (low, applied).** The witness is correct and scoped: on
`S_{L,m} = A^m G C^m T G^m A T^m C` (`L=1000`, `m=1500`, `h=6004`) the only pairs absent
from all four homopolymer run words are the eight boundary cross-letter pairs, each occurring
once; Lemma PM (route A for pairs) applies to them but requires
`Bpair = 703,880,005,246,031` reads, far above the `c_B h^4/L` budget. A weighted
2-mer meter is not dimensionally obstructed on the same family (it has the nonzero
winding-free signal `D_v = 8`). The note makes no closure, lower-bound, or
milestone-2 claim. R-BPW-1 corrects one citation: the Bernstein count follows from
Lemma PM(5), not from Proposition BAL-PM(3) of [bal-meter-506.md](bal-meter-506.md),
which is the numeric instance for the `BAL` witness. No other repair was needed.

## 1. Statement / proof / obstruction correct and scoped — PASS with repair R-BPW-1

*Scope.* The note is explicitly scoped to #506 / exactly `epsilon = 1/20`, uses only the
imported definitions of the cited audited notes, does not consider other noise rates, does not
add an `XREP-RM` branch or leaf label, and does not claim a lower bound or milestone completion.
In scope.

*Witness construction.* `S_{L,m} = A^m G C^m T G^m A T^m C` is the run-rich family of
[runrich-witness-506.md](runrich-witness-506.md) §1: primitive, `h = 4m+4 >= 2L` for
`L >= 400`, `m >= L`, with four homopolymer run classes `A,C,G,T` of period `p_j = 1`
and `J = 4`. The reference instance (`L=1000`, `m=1500`, `h=6004`,
`k_S = 38`, `Omega = 38.500`) is the one used in [runrich-witness-506.md](runrich-witness-506.md) §5;
clauses (R1),(R2),(R3M),(R5),(R6+) hold and (R4) fails there (Theorem 1 of that note). Correct.

*Pair counts (§2).* Because every run is a homopolymer, `f_{aa} = m-1` for each letter
and the only cross-letter pairs are `AG, GC, CT, TG, GA, AT, TC, CA`, each occurring exactly
once; all other ordered pairs have count 0; the total is `4(m-1)+8 = 4m+4 = h`. Verified by
direct cyclic enumeration in block [A] of the verifier (99/100 checks; see §2 below). Correct.

*Lemma PM route A applies (§2-§3).* For each cross pair `q`, `n_{j,q} = 0` for all four
classes, and `f_q = 1 > 0`, so Lemma PM(5) of [bal-meter-506.md](bal-meter-506.md) applies:
`f_q` is a positive integer determined by the non-cycle arrows alone, and
`cnt_q(s,m) <= f_q`. The required rounding precision is `f_q/(3h^2) = 1/(3h^2)`. Correct.

*Budget obstruction (§3).* With `m = L-1 = 999` (Lemma PM's meter length for these
`p=1` classes; not the family parameter `m=1500`) and `f_q=1`, the variance bound of
Lemma PM(2),(5) is `3 rho^2/999 + 1^2/(6004*999)`, and the Bernstein count at failure
probability `2^-12` is `703,880,005,246,031`, i.e. about `7.04 x 10^14`, versus a budget
scale `c_B h^4/L ≈ 2.48 x 10^7` reads (ratio about `2.84 x 10^7`). The single-pair route A
therefore does not close this family at the current budget. Correct.

*R-BPW-1 (low, applied).* The note originally wrote "The Bernstein read count of
Proposition BAL-PM(3) is therefore ...". Proposition BAL-PM(3) of
[bal-meter-506.md](bal-meter-506.md) is the numeric instance for the `BAL` witness
(`f_{AA}=13`, `m=998`, `h=5000`), not the run-rich instance; the formula itself is the same
Bernstein form, but the attribution was imprecise. The text now reads "The Bernstein read
count from Lemma PM(5) (same form as Proposition BAL-PM(3) of bal-meter-506.md) is
therefore ...". This does not affect the verifier (which checks the arithmetic, not this
phrase).

*Weighted 2-mer meter (§4).* The winding-coefficient constraints for the four homopolymer
classes are `W_a(v) = v_0 + v_{aa} = 0` (rank 4), leaving the cross-pair weights free.
The vector `v_0 = 1`, `v_{aa} = -1`, `v_q = 0` for cross pairs satisfies them and has
signal `D_v = h - 4(m-1) = 8 != 0` on `S_{L,m}`. Correct: this shows the obstruction is
budgetary for the single-pair route A, not dimensional for a 2-mer meter. The note correctly
states that certifiability and budget for such a meter are not addressed.

*Non-claims (§5).* The note states that it does not show no `O(nL)` proposer lists the family,
does not integrate a pair meter into `XREP-RM`, adds no branch, changes no `c_RM`/family
size/open set, does not settle the weighted multi-pair meter, and does not claim milestone 2.
Correct.

## 2. Verifier rerun + `--mutate` — PASS

Reran from scratch in this worktree on the repaired note:

- `python3 -I docs/research/verify_506_bal_pair_witness.py`
  -> `OK: 100 checks passed (4 blocks: A B C D)`, exit 0.
- `python3 -I docs/research/verify_506_bal_pair_witness.py --mutate`
  -> `MUTATION: 4/4 blocks caught`, exit 1.

Block [A] checks the run-rich construction, primitivity, parameter range, the eight cross-pair
counts, the four same-letter counts, the total, the absence of cross pairs from every run word,
and positivity. Block [B] checks the same-letter total, the winding-free signal `D_v = 8`,
the four constraints, the null vector, `D_v = 8`, the null dimension 13, and freeness of the
cross-pair weights. Block [C] checks the Bernstein arithmetic `Bpair = 703,880,005,246,031`,
the budget comparison, and the precision `1/(3h^2)`. Block [D] checks that every relative
markdown link resolves, the presence of a no-closure-claim statement, the scope-lock epsilon,
and the stated `Bpair` value. Mutation coverage is 4/4 blocks. The verifier is stdlib-only.

## 3. Arithmetic checked — PASS

- `h = 4*1500 + 4 = 6004`; `m (meter) = L - 1 = 999`; `f_q = 1`; `rho = 3307/3136`;
  `R = 59/56`.
- `Bpair = ceil((54*rho^2*6004^4/(999*1^2) + 18*6004^3/999 + 2*(R^2+1)*6004^2/1)*ln(8192))
        = 703,880,005,246,031` (recomputed independently; matches the verifier).
- Budget scale: `(1/52500)*6004^4/1000 = 24,751,608.71...`; ratio
  `Bpair / scale ≈ 2.84 x 10^7 > 1000`.
- Precision: `1/(3*6004^2) = 1/108,144,012` (matches the note).
- Signal: `h - 4*(1500-1) = 6004 - 5996 = 8`.
- The same obstruction holds for every instance in [runrich-witness-506.md](runrich-witness-506.md) §5:
  the ratio is `≈ 2.84 x 10^7` in all four cases (counts scale as `h^4/(L-1)`).

## 4. No closure / milestone-2 claim — PASS

The note's status line states "research note; not audited; not Lean-checked" and it explicitly
disclaims any closure, lower bound, `XREP-RM` integration, branch addition, or milestone-2
completion. The ledger's recommended next packet is a budget-feasible multi-pair or combined-pair
statistic (or a proof that the rare-pair route cannot meet the budget), not a closure claim.
No overclaim found.

## 5. Evidence / residual risk

- The witness and obstruction rest on elementary finite combinatorics on the explicit word;
  the pair counts, the null-space dimension/signal, the Bernstein arithmetic, and the budget
  comparison are fully checked by the verifier (4/4 blocks, mutation 4/4).
- Residual (stated by the note): this is a statement about the BAL pair meter and its
  single-pair route A only. It does not settle whether a weighted multi-pair meter, or some other
  `O(nL)` proposer, can list `S_{L,m}`; that is the recommended next packet.

Overall for merge into `optimal-noisy`: **PASS with repairs** — R-BPW-1 (citation repair applied); witness and obstruction verified; verifier and mutation pass (4/4 blocks); arithmetic checked; no closure or milestone-2 claim.