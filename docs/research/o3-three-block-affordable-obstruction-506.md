# Affordable 3-block families for O3-type windows in `C_506`: `O(nL)` accounting and a fixed-two-anchor obstruction (#506, exactly `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2026-12-27, written against `origin/optimal-noisy` at `f91c8183`. It builds on the merged notes [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2, O3 witness), [three-block-next-506.md](three-block-next-506.md) (Lemma 3, Proposition 3C, Lemma 4, Lemma 5), [twoblockcertsband-506.md](twoblockcertsband-506.md) (band/O3 cost summary) and [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, prefix-sum/Bernstein accounting conventions). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [judgement]. Links are relative to `docs/research/`.

## Question

Give one small exact result for O3-type candidate heads/windows in `C_506` (`epsilon = 1/20`): either an explicit affordable 3-block certificate family with an `O(nL)` accounting proof, or a precise obstruction showing why the obvious affordable families fail.

## 0. Imports

As in [three-block-o3-506.md](three-block-o3-506.md) and [three-block-next-506.md](three-block-next-506.md) [imported, audited where stated there]. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F` and `min_{P in T} c(P)=c(F)` when `T` contains a certificate. `k=k(H)=min(klog(H),floor(L/2))`, `V=2H`, `rho=3307/3136`, `e_2=1/(5H)`, `m_2=B(k,e_2,8192HL^2)`. The O3 witness is `S=O3` (`L=1000`, `h=7000`, `k_S=39`), primitive and in `C_506(1000)` [numerical, imported], with window `F=S[0,999)` of O3-type: `c(F)=1`, variant columns `(a_1,a_2,a_3)=(100,450,800)`, gap `beta=350>=k_S`, and an explicit 3-block certificate `P_3` of count 1 [numerical, imported].

## 1. Obvious affordable 3-block families

**Definition (fixed-two-anchor 3-block family).** [definition] Fix a split `k=b1+b2+b3`, `b_i>=1`, and two contiguous blocks at fixed window positions independent of the read/window content: `A1=[p1,p1+b1)`, `A3=[p3,p3+b3)`, `0 <= p1 < p1+b1 <= p3 < p3+b3 <= lambda`. Let the remaining middle block slide: `A2(d)=[d-b2,d)`, with `d` ranging over the admissible positions satisfying `p1+b1 <= d-b2` and `d <= p3`. For a `lambda`-window/head `F` define
`Fam_{A1,A3,b2}(F) := { F|_{A1 U A2(d) U A3} : d admissible }`.
The doubly-anchored family `DA_{k,b1,b2,b3}(F)` of [three-block-next-506.md](three-block-next-506.md) is the endpoint case `A1=[0,b1)`, `A3=[lambda-b3,lambda)`.

**Lemma A (O(nL) accounting for obvious O(L) 3-block families).** [proved] Let `Fam` be any fixed-two-anchor 3-block family with at most `M <= L` admissible middle positions per window/head, total block length `k`. Then:

1. `|Fam(F)| <= M <= L` for every `lambda`-window/head `F`.
2. (Prefix-sum cost) With one pass of per-read mismatch prefix sums over the whole window (`3L` word operations per read), the `k`-point mismatch total of every member of `Fam(F)` is obtained by `O(1)` prefix differences/additions, hence `O(L + M)` word operations per read per head; over `<= 3V` candidate heads this is `O(VL)` per read, and over the `m_2`-sample relay this is `O(m_2 * V * L)` word operations, which is within the XREP-2 `O(W_blk)`/`O(nL)` worst-case word-RAM accounting shape used by Proposition COST / Lemma 4 of the imported notes.
3. (Bernstein-union fixed-family soundness) For a fixed family of size `<= 3V*M <= 6HL` `k`-point patterns total (all candidate heads), the same sample `m_2=B(k,e_2,8192HL^2)` gives union failure `<= (6HL) * 2/(8192 H L^2) <= 2^-12` for the event "every family member's sample mean is within `e_2` of its true frequency" (Bernstein, as in Lemma EA-cost / Lemma 4). On that event a minimizer/refuter selected from `Fam` is a certificate/refutation by Lemma C2(4) [imported, audited].

*Proof.* (1) is the definition. (2) is the standard prefix-sum accounting already used by Lemma INH / Proposition COST / Lemma EA-cost / Lemma 4 [imported]: one `3L` pass gives prefix mismatch sums for the fixed placement; each `k`-point pattern needs a constant number of differences/additions and one comparison/update. The total `O(VL)` per read matches the 2-block end-anchored affordable regime (`M <= L-k+1 <= L`). (3) is identical to Lemma 4 of [three-block-next-506.md](three-block-next-506.md) with `M<=L`: the family is fixed before sampling, each member is a `k`-point pattern, and the union bound uses `m_2`'s denominator `8192HL^2`. The certificate/refutation consequence is Lemma C2. ∎

## 2. Obstruction on O3-type windows

**Lemma B (fixed-two-anchor obstruction for O3-type windows).** [proved] Let `F` be an `(r,beta)`-spread near-copy window of $S$ with $c(F)=1$ and variant columns $a_1 < ... < a_{r+1}$, $a_{i+1}-a_i >= beta$, $r>=2$. Let $P$ be any 3-block sub-pattern of $F$ whose three contiguous blocks $A1,A2,A3$ have total length $k<=beta$.

1. A near-copy $F^{(i)}$ matches $P$ (hence $c(P)>=2$) whenever $a_i$ lies outside $A1 U A2 U A3$.
2. If at least $r$ variant columns lie outside $A1 U A2 U A3$, or equivalently at most one variant column is covered by $A1 U A2 U A3$, then some $a_i$ is uncovered and $c(P)>=2>c(F)$.
3. For a fixed-two-anchor family $Fam_{A1,A3,b2}$, if the two fixed blocks $A1,A3$ together cover at most one of the three variant columns of an O3-type window ($r=2$), then for every admissible middle block $A2(d)$ (length $b2<=k<=beta$) at most one of the remaining variant columns can be covered, so at least one variant column is uncovered and $c(P)>=2$ for every $P in Fam_{A1,A3,b2}(F)$. In particular no member of $Fam_{A1,A3,b2}(F)$ is a certificate of $F$.

*Proof.* (1) is Lemma 5 / Lemma 1: $F^{(i)}$ differs from $F$ only at $a_i$. (2) is pigeonholing over $r+1$ variant columns. (3): let $U$ be the set of variant columns not covered by $A1 U A3$; by hypothesis $|U|>=2$. The middle block has width $b2-1 <= beta-1 < beta <= a_{i+1}-a_i$, so it contains at most one element of $U$. Therefore $U$ has an uncovered element and (1) applies. This uses only the spacing $a_{i+1}-a_i>=beta$ and $k<=beta$. ∎

**Corollary C (O3 witness obstruction and the remaining gap).** [proved + numerical] For the O3 witness ($L=1000,h=7000,k_S=39,\beta=350$, $F=S[0,999)$, $(a_1,a_2,a_3)=(100,450,800)$, $c(F)=1$, $F$ in $C_506(1000)$):

1. The full 3-block inherited-row family contains a certificate ($P_3$, Lemma 2) but is not affordable by the XREP-2 accounting: it needs $C(N+2,2)=\Theta(L^2)$ new placements per vertex/head and its `Full_3(H)` threshold is false far above `Full(H)` (Proposition 3C; at $L=1000$, `Full` first holds at $H=8000$ while `Full_3` first holds at $H=32,768,000$) [proved + numerical, imported].
2. Every fixed-two-anchor family whose two fixed blocks cover at most one of $100,450,800$ is `O(nL)`-affordable by Lemma A but has no certificate for $F$ by Lemma B(3). This includes every doubly-anchored endpoint family $DA_{39,b1,b2,b3}(F)$ (both end blocks miss all three variant columns for the O3 split window: $a_1>=b1$ requires only $b1<=100$, $a_3<lambda-b3$ requires $b3<=198$; the exhaustive all-split check is in [three-block-next-506.md](three-block-next-506.md)/its verifier) [proved + numerical].
3. Consequently the obvious affordable 3-block families fail on this O3-type truth: full row is unaffordable, fixed-two-anchor affordable families are obstructed unless a fixed block is placed on a variant column. No data-chosen affordable 3-block selection rule is constructed here.

*Proof.* (1) is Lemma 2 + Lemma 3 + Proposition 3C [imported]. (2) is Lemma A + Lemma B(3); the O3 endpoint condition is $100>=b1$ and $800<999-b3$, and the cited verifier exhaustively checks all splits/positions with count >=2. (3) is the conjunction; it is not a lower bound against non-obvious/data-chosen families. ∎

## 3. Scope and non-claims

[proved] This note gives only the accounting/obstruction result above. It does **not** claim:
- an affordable 3-block certificate family for all O3-type candidate heads/windows in `C_506`;
- that data-chosen 3-block anchors are impossible in `O(nL)` (open);
- any band closure, proposer row, lower bound, or milestone-2 completion;
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton own-length `L`-spectrum fibre class.

[judgement] The obstruction isolates the missing ingredient as a data-dependent choice of at least one anchor on a variant column (or an equivalent non-fixed placement rule) with an `O(L)` candidate bound and a fixed-family/sample-union proof.

## 4. Verifier

[verify_506_o3_three_block_affordable_obstruction.py](verify_506_o3_three_block_affordable_obstruction.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` flips one checked claim and exits 1.

Blocks:
- **[A]** O3 witness facts imported by finite check: $c(F)=1$, variant columns/spacing, $c(P_3)=1$, $k_S=39$.
- **[B]** Lemma A arithmetic: $m_2$ union bound for $6HL$ $k$-point patterns is <= $2^{-12}$; per-head prefix-sum op count $3L+3M <= 6L$ for $M<=L$.
- **[C]** Lemma B/Corollary C obstruction: for all doubly-anchored splits of $k_S=39$ on O3, both fixed end blocks miss all three variant columns and every middle position leaves a variant column uncovered (count >=2).
- **[D]** Full-family cost witness: $C(N+2,2)$ count at the O3 truth scale ($k_S=39$, $N=960$) and `Full`/`Full_3` threshold comparison at $L=1000$.
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

- **Question.** Either give an explicit 3-block certificate family for O3-type candidate heads/windows in `C_506` with an `O(nL)` accounting proof, or a precise obstruction showing why the obvious affordable families fail.
- **Result.** Obstruction (small exact). Lemma A: every fixed-two-anchor 3-block family with `M<=L` sliding positions per head/window is `O(nL)`-affordable by the same prefix-sum/Bernstein-union accounting (`m_2`, `<=2^-12`, `O(VL)` per read). Lemma B: such a family fails on any O3-type window whose two fixed blocks cover at most one of the three variant columns, because the one sliding block (length `<=beta`) can cover at most one remaining variant column. Corollary C: for the concrete O3 witness in `C_506(1000)` this blocks every endpoint-doubly-anchored family (exhaustively, all splits/positions), while the full 3-block row family contains a certificate but is unaffordable (`Full_3` first at `H=32,768,000` vs `Full` at `H=8000`, $C(N+2,2)=462241$ placements/head).
- **Epistemic class.** [proved] Lemmas A,B and the gap-pigeonhole argument. [numerical] O3 witness facts, exhaustive DA obstruction, `Full_3` arithmetic. [imported] Lemma C2, Lemma 3/4/5, Proposition 3C, O3 witness membership/certificate.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case $O(nL)$); O3 witness parameters $L=1000,h=7000$.
- **Evidence.** `python3 -I docs/research/verify_506_o3_three_block_affordable_obstruction.py` (`OK`, `--mutate` fails); cited merged notes/verifiers; `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** Full 3-block row family: certificate exists but not affordable. Fixed-two-anchor (including doubly-anchored endpoint) families: affordable but obstructed on O3-type windows unless a fixed block hits a variant column.
- **Recommended next packet.** A data-chosen 3-block anchor rule for O3-type candidate heads/windows that selects `O(L)` candidate anchor positions from read evidence with a proved fixed-family/sample-union event (or a proof/obstruction that no `O(L)`-candidate 3-block rule is complete for all O3-type truths in `C_506(L)`).
- **Branch/commit.** `research/506-s51-m2bandcertfollowup-20261226` (this commit).
