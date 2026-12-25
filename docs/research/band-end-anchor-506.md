# Band `L < h < 2L`: end-anchored data-chosen span for candidate heads, cost, and a B2 obstruction (#506, exactly `epsilon = 1/20`)

Status: small exact note; not independently audited; not Lean-checked. 2026-12-25, written against `origin/optimal-noisy` at `57b990cbd` (base). It uses [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2, Corollary B3), [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, Lemma RF, (R3X), XREP-2 parameters), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (run exits / candidate heads, Lemma TB), and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Every claim is labelled [proved], [numerical] or [judgement]. Links are relative to `docs/research/`.

## Question

In the band `L < h < 2L` (so `H_0(h)=2L`, end regime at truth scale by Lemma B1 of [band-two-block-506.md](band-two-block-506.md)), can a data-chosen end-anchor/span test on **candidate heads / run exits only** be made affordable, and does fixing the end anchor help? "Candidate heads" means run-exit heads `U = F_{j,phi}[1,lambda) b` created by XREP-2 step (d3) ([two-block-certificates-506.md](two-block-certificates-506.md) §4.2): a run window `F_{j,phi}` of class `P_j` whose two-block existence test passes for `b != P_j[phi+lambda]`.

## 0. Conventions

As in the two-block note §0 [imported, audited]. `L >= 400`, `lambda=L-1`, `H=2^j L >= h`, `k=k(H)=min(klog(H),floor(L/2))`, `b_1=ceil(k/2)`, `b_2=floor(k/2)`, `V=2H`, `e_2=1/(5H)`. A two-block pattern is at natural placement. `c(Q)` is the cyclic count. A run exit head is `U = P_j^inf[phi+1, phi+lambda) b` (Lemma RF notation). The end pattern of a window is the `(k,lambda)`-pattern at offset 0: `W|_{[0,b_1) ∪ [lambda-b_2,lambda)}`.

## 1. End-anchored and start-anchored families

**Definition (end-anchored family).** [definition] For a `lambda`-window `W`, let
`EA_k(W) := { W|_{[s,s+b_1) ∪ [lambda-b_2,lambda)} : 0 <= s <= lambda-k }`.
The right block is anchored at the window end; the left block is at offset `s`. The end pattern is the member `s=0`.

**Definition (start-anchored family).** [definition] Let
`SA_k(W) := { W|_{[0,b_1) ∪ [d-b_2,d)} : k < d <= lambda }`.
The left block is anchored at the window start; the right block has span `d`. The end pattern is the member `d=lambda`.

Both are subfamilies of the tested two-block family `T_k^{D_full}(W)` (offset `s`, span `lambda-s` for EA; offset `0`, span `d` for SA), and both have size `lambda-k+1 <= L-k` [proved].

## 2. Cost lemma for candidate heads only

**Lemma EA-cost (candidate-head end-anchored sample/work).** [proved] Fix a scale `H=2^j L >= h`, `k=k(H)`. Let `Q_EA(H)` be the set of end-anchored natural-placement patterns of all candidate heads that may be queried by XREP-2: at most `3V` heads total (at most 3 letters `b` per run vertex, at most `V=2H` discovered vertices), and at most `L-k` offsets per head, so `|Q_EA(H)| <= 3V(L-k) <= 6H L`. For the XREP-2 sample size `m_2 = B(k, e_2, 8192 H L^2)` (fixed by P_2(S), repair R-TBC-1), the uniform Bernstein event
`(G_EA): |mean_m(X_Q) - c(Q)/h| <= e_2` for every `Q in Q_EA(H)`
has failure probability at most `2^-12`. Moreover the per-read work to evaluate all `L-k` end-anchored patterns of one head is `3L + 3(L-k)` word operations (one prefix-sum pass of `3L` and 3 operations per span), so all candidate heads cost at most `3V(3L + 3L) = 36 H L` operations per read, which is below the XREP-2 full-regime `31VL+...` per-read head/vertex relay term (Proposition COST). For the band instance `L=1000, H=2000, k=34, h=1600, u=3` this gives `m_2 = 3.71 x 10^10` reads and `m_2 * 36 H L = 2.67 x 10^18 <= 5.62 x 10^19 = c_X2 c_B h^4 u` (a `0.048` share of the read-work budget) [numerical arithmetic; verifier [C]].

*Proof.* The family is fixed before the sample by `S` and the candidate-head rule (it is a subset of the natural-placement end-anchored patterns over all cyclic windows/heads; equivalently one may use the larger fixed family of all end-anchored patterns of all `h` windows, size `<= hL`, which gives a larger but still affordable `X`). Each member has exactly `k` points, so Bernstein (as in the XREP-2 note, with `X=8192 H L^2`) gives per-member failure `<= 2/X = 2/(8192 H L^2)`. By union bound, failure is at most `|Q_EA(H)| * 2/(8192 H L^2) <= 12 H L/(8192 H L^2) = 3/(2048 L) <= 3/(2048*400) < 2^-12` for `L>=400`. The work count is the same prefix-sum argument as Proposition COST(1) [imported, audited: two-block-certificates-506.md]: 3L operations per read for the two prefix sums of a head, and 3 operations per span (two block differences and one increment), over `L-k <= L` spans and `<=3V` heads. The arithmetic witness is in [verify_506_band_end_anchor.py](verify_506_band_end_anchor.py) [C]. ∎

[proved for the bound form; numerical for the `L=1000` band instance]

## 3. Data-chosen end-anchor selection

**Lemma EA-select (data-chosen end-anchor).** [proved] On event `(G_EA)`, for a candidate head `U`:
1. if some `Q in EA_k(U)` has `c(Q)=c(U)`, then `min_{Q in EA_k(U)} mean(Q) <= c(U)/h + e_2` and every minimizer has `c(Q) <= c(U) + 2H e_2 < c(U)+1`, hence `c(Q)=c(U)` by Lemma C2(1); that minimizer is a certificate in the sense of Lemma C2(2)-(3).
2. if some `Q in EA_k(U)` has `c(Q)=0`, then its mean is `<= e_2` and any selected pattern with mean `<= e_2` has true count `<= h e_2 < 1/2`, hence count 0 (a refutation).
3. if `U` is a false pass head with `c(U)=0` (Lemma RF(4)), then a refuting end-anchored pattern, if present, is detected by (2).

*Proof.* As Lemma C2(4): counts are integers, `e_2=1/(5H)<=1/(5h)`, and means are within `e_2`. For (1), no pattern has count below `c(U)` (C2(1)), and a true certificate has count `c(U)`. For (2), counts are nonnegative integers. (3) is RF(4) specialized to EA_k. ∎

This is the "data-chosen" span/anchor test: the selected `s` (equivalently span `lambda-s`) is the minimizer over the fixed end-anchored family, chosen from data but justified by the uniform event over the fixed family.

## 4. Band obstruction / witness

**Proposition B2-EA (end-anchored succeeds on B2; start-anchored fails).** [proved by explicit finite check; verifier [B]] Let `S, L,h,k,F` be Witness B2 of [band-two-block-506.md](band-two-block-506.md): `L=1000`, `h=1600`, `S=A^{1098} C A^{500} C`, `F=S[100,100+999)=A^{998}C` (a band run-exit head, the `C`-exit of the `A`-run). Then:
1. `EA_k(F)` contains certificates: exactly `s in {481,...,497}` (17 offsets, spans `502..518`) have cyclic count 1.
2. The end pattern (`s=0`, span 999) has cyclic count 2 (Witness B2).
3. `SA_k(F)` contains no certificate: every start-anchored pattern, including every span `d`, has cyclic count `>=2`.

*Proof (finite check).* Verifier [B] enumerates all `s in 0..lambda-k` and all `d in k+1..lambda` and computes cyclic counts by direct scan over all `h` positions. For (1) the shadowing occurrence of the end-anchored pattern is `y=601` (the medium-run shadow of B2): for `s<=480`, `S[601+s .. 601+s+b_1-1]` lies inside `A^{1098}` and the right block matches `A^{15}C` at `S[1584..1599]`, so count >=2; for `s>=498`, the left block lies inside the `A^{500}` run starting at 1099 and again count >=2; for `481<=s<=497` the left block straddles the separator `C` at position 1098, so the shadow at 601 fails and the only occurrence is 100. For (3) the left block at offset 0 is `A^{17}` and the shadow at 601 matches it for every `d` while the right block also matches for every `d<999` (and `d=999` is the end pattern, count 2). The verifier reports the exact counts. ∎

**Corollary (partial obstruction).** [proved] In the band, the fixed end pattern is not a complete certificate test for candidate heads (B2, `s=0` fails). The start-anchored data-chosen span family is also not complete for candidate heads (B2 gives no certificate). The end-anchored data-chosen span family is not ruled out by B2 and is affordable for candidate heads by Lemma EA-cost; however this note gives no general completeness theorem for `EA_k` on band candidate heads.

## 5. Scope / non-claims

- No closure claim for band `L<h<2L` and no milestone-2 completion claim.
- No claim that `EA_k` certifies every band candidate head; no claim that it refutes every false pass.
- No claim that B2 is outside every existing proposer row (not checked here).
- No lower bound.
- The cost lemma uses the XREP-2 Bernstein sample form and the stated fixed-family union bound; it does not re-audit XREP-2.

## Verifier

[verify_506_band_end_anchor.py](verify_506_band_end_anchor.py) (`python3 -I`, standard library) prints `OK` and exits 0. `--mutate` flips one checked claim, prints `MUTATE: FAIL`, exits 1.

Blocks: [A] band/regime arithmetic sanity (Lemma B1 numbers), [B] B2 end-anchored/start-anchored counts, [C] EA-cost arithmetic, [L] links.

## Ledger

- Question: one precisely stated partial lemma or obstruction for a data-chosen end-anchor/span test in the band `L<h<2L` (candidate heads / run exits only).
- Result: Lemma EA-cost (affordable uniform end-anchored test for candidate heads) + Lemma EA-select (data-chosen minimizer is sound) + Proposition B2-EA / Corollary (fixed end pattern and start-anchored family fail on B2; end-anchored family contains B2 certificates but no general completeness claim).
- Epistemic class: proved arithmetic/combinatorial lemmas; finite witness checked by exhaustive scan; no closure/completion.
- Assumptions: scope lock #506, `epsilon=1/20`, `L>=400`, band `L<h<2L`, XREP-2/RF/C2 definitions as imported.
- Evidence: verify_506_band_end_anchor.py OK and --mutate FAIL.
- Failed approaches: start-anchored (offset 0) data-chosen span is insufficient for B2.
- Recommended next packet: prove or refute end-anchored completeness for XREP-2 candidate heads in the band (or find a band candidate head with no end-anchored certificate/refutation, analogous to B2 but against EA_k).
- Branch/commit: see final ledger.
