# Audit: DA end-accessible-extremes O3 3-block cert note (#506 M2, exactly `epsilon=1/20`)

**Audit verdict: PASS (defensible). No milestone 2 closure claimed.**

Audited commit: `0db45b7dc0c18002aa1b07a10237fb5c8c5125a8` ("Add DA end-accessible-extremes O3 3-block cert note (#506 M2)") in `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_o3_family3_506` (branch `research/506-s51-bl-balanced-o3-family3-20261231`).

Audited artifacts:
- `docs/research/o3-da-end-extremes-cert-506.md`
- `docs/research/verify_506_o3_da_end_extremes_cert.py`

Audit artifacts (this note's packet):
- `docs/research/o3-da-end-extremes-cert-506-audit.md`
- `docs/research/verify_506_o3_da_end_extremes_cert_audit.py`

Scope lock (imported): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), exactly `epsilon=1/20`, primitive circular singleton own-length-`L` spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case $O(nL)$. This audit does not claim milestone 2 closure and does not introduce another noise rate.

## Claim-by-claim check

1. **Lemma 1(1), one-per-column iff end-accessible extremes (proved).** Defensible.
   - DA family is fixed `A1=[0,b1)`, sliding `A2(d)=[d-b2,d)`, fixed `A3=[lambda-b3,lambda)`, admissible `d in [b1+b2, lambda-b3]`.
   - Under `k=b1+b2+b3 <= beta < a_{i+1}-a_i`, a contiguous block of length `b_i` covers at most one variant column, so a one-per-column cover in left-to-right order is exactly `a1 in A1`, `a2 in A2(d)`, `a3 in A3` (matches imported O3 normal form / Lemma 1(3) of [o3-variant-column-coverage-constraint-506.md](o3-variant-column-coverage-constraint-506.md)).
   - Interval formula is exact: `a2 in [d-b2,d) <=> d in [a2+1,a2+b2]`. Intersection with admissible `d` range gives the stated set.
   - Nonemptiness under the lemma hypotheses is stronger than the note's informal "admissible middle range" wording: given end-accessible extremes and `k<=beta`, one has `a2 >= a1+beta >= beta >= b1+b2` and `a2 <= a3-beta <= lambda-1-beta <= lambda-b3-1`, so `d=a2+1` is admissible and covers `a2`. The note's conditional claim is therefore correct.

2. **Lemma 1(2), non-end-accessible obstruction (proved).** Defensible.
   - Core structural fact: `A1` can cover `a1` only (it cannot cover `a2,a3` because `a2 >= a1+beta >= beta >= b1`); `A3` can cover `a3` only (it cannot cover `a1,a2` because `a2 <= a3-beta <= lambda-1-b3`); `A2(d)` covers at most one variant column because `b2 <= beta < a_{i+1}-a_i`.
   - Therefore covering all three variant columns requires `a1 in A1` and `a3 in A3` and some `d` with `a2 in A2(d)`. If either extreme is not end-accessible, no one-per-column placement exists; equivalently every DA member misses at least one variant column (not necessarily the same-named fixed block, since `A2` could in principle sit on a missed extreme, but then another column is forced uncovered).
   - The uncovered-column consequence gives `c(P) >= 2 > c(F)` by imported Lemma 1(1)/C2 (named near-copy differs only at that column). Correct.
   - Exposition note (non-blocking): the parenthetical "the fixed miss is decisive because the other fixed anchor can cover at most its own extreme..." is compressed. The conclusion is correct by the block-capacity argument above.

3. **Lemma 1(3), end-accessible candidate/certificate split (proved/imported).** Defensible. One-per-column excludes named near-copies by imported Lemma 1(2) of the variant-column-coverage note; certification requires excluding all other windows and is not automatic. Correctly scoped.

4. **Corollary 2 negative O3 witness (numerical).** Reproduced independently.
   - `S=O3` with `L=1000,h=7000,cols=(100,450,800),copy_starts=(2000,3500,5000),seed=50661`: `c(F)=1`, `k_S=39`, primitive.
   - No split of `k_S=39` has `100 < b1` and `800 >= 999-b3` (impossible since `b1<=37`, `b3<=37`, `999-b3>=962`).
   - Exhaustive over all splits/positions: no DA placement covers all three variant columns. Matches note.

5. **Corollary 2 positive explicit witness (numerical).** Reproduced independently.
   - `S_W = O3(L=1000,h=7000,cols=(2,450,997),copy_starts=(2000,3500,5000),seed=20261227)`, `F_W=S_W[0,999)`: primitive, `c(F_W)=1`, named near-copies differ only at columns 2/450/997 respectively.
   - Split `(3,3,3)`, `k=9 <= beta=448`: end-accessible (`2 in [0,3)`, `997 in [996,999)`).
   - One-per-column DA positions are exactly `d in {451,452,453}` (`b2=3` positions), matching the formula.
   - `d=451` has count 1 (certificate), and is one-per-column. Independent check also found `d=452,453` have count 1; the note's claim "one of these is an actual DA certificate (d=451,c=1)" is true but weaker than observed (not a defect).
   - Every non-one-per-column DA member has count `>=2` (exhaustive over all 991 admissible positions).

6. **Cost/scope claims.** Defensible. DA has `O(L)` admissible middle positions per fixed split/head (`lambda-b3-(b1+b2)+1 <= L`), consistent with imported Lemma A. No data-chosen anchor rule, no all-O3-type claim, no M2 closure, no other noise rate.

## Verifier audit

Original verifier (`python3 -I docs/research/verify_506_o3_da_end_extremes_cert.py`): `OK` (blocks A-E/L pass). `--mutate`: exits 1 (`MUTATE: FAIL`).

Independent audit verifier (`python3 -I docs/research/verify_506_o3_da_end_extremes_cert_audit.py`): `OK`. `--mutate`: exits 1 (`MUTATE: FAIL`).

Audit verifier checks (independent implementation): negative O3 reproduction; positive witness reproduction including exact one-per-column set and `d=451` certificate; end-block exclusivity / formula / non-opc-count>=2 structural checks on the positive witness; random structural O3-type sanity (40 candidates, 40 checked with `cF==1`); note link/scope markers.

## Residual risk / non-claims

- Finite/numerical checks are evidence for the stated witnesses, not a Lean proof.
- The note does not claim an affordable data-dependent rule for O3-type truths, does not close #506 M2, and does not generalize beyond `epsilon=1/20`.
- The positive witness certifies only the explicit end-accessible-extremes instance/subclass witness stated.

## Verdict

**PASS.** The note's claims are mathematically defensible at the stated [proved]+[numerical]+[imported] scope, the original verifier passes and mutation fails, and the independent audit verifier passes and mutation fails. No milestone 2 closure.
