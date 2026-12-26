# Primary regime next step (O2/dominant): single-right-shadow EA certification for band candidate heads (#506, exactly `epsilon = 1/20`)

Status: small exact note; not independently audited; not Lean-checked. 2026-12-26, written against `origin/optimal-noisy`. It uses [band-end-anchor-506.md](band-end-anchor-506.md) (EA/SA definitions, Lemma EA-select, Proposition B2-EA), [band-two-block-506.md](band-two-block-506.md) (Witness B2, band end regime), [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2 monotonicity), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (run-exit/candidate-head terminology) and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Every claim is labelled [proved], [numerical] or [judgement]. Links are relative to `docs/research/`.

## Question

The primary remaining O2 (two-block) dominant-run regime in the band `L < h < 2L` is the end-anchored/data-chosen span question left open by [band-end-anchor-506.md](band-end-anchor-506.md): can the affordable end-anchored family `EA_k` fail to certify a run-exit candidate head? This note gives one narrowing lemma: a single right-end shadow cannot block all `EA_k` offsets for a unique candidate head. As a consequence the two-separator dominant-run one-break band subcase is a clean dead-end for EA-obstruction search (EA certifies it). The remaining obstruction is narrowed to multi-shadow end anchors (`c(R) >= c(U)+2`).

## 0. Conventions

As in [band-end-anchor-506.md](band-end-anchor-506.md) and [two-block-certificates-506.md](two-block-certificates-506.md) [imported, audited]. `L >= 400`, `lambda=L-1`, `H_0(h)=2L` in the band `L < h < 2L`, `k=k(H_0)=min(klog(H_0), floor(L/2))`, `b_1=ceil(k/2)`, `b_2=floor(k/2)`, `k=b_1+b_2`. `S` is a primitive cyclic word of length `h` over `{A,C,G,T}`; `c(Q)` is the cyclic count of a sub-pattern `Q` in `S` (Lemma C2 convention). For a `lambda`-window `U`,
`EA_k(U) := { U|_{[s,s+b_1) union [lambda-b_2,lambda)} : 0 <= s <= lambda-k }`.
Write `P_s(U)` for the member at offset `s` and `R(U) := U|_{[lambda-b_2,lambda)}` for the fixed right end anchor. A run-exit candidate head is `U = F_{j,phi}[1,lambda) b` as in [band-end-anchor-506.md](band-end-anchor-506.md) §0 / [two-block-certificates-506.md](two-block-certificates-506.md) (R3X).

## 1. Single-right-shadow EA certification

**Lemma PR1 (EA cover and single-right-shadow certification).** [proved] Let `U` be a `lambda`-window with `c(U) >= 1`.

1. *Sandwich.* For every `s in {0,...,lambda-k}`, `R(U)` is a sub-pattern of `P_s(U)` and `P_s(U)` is a sub-pattern of `U`, hence by Lemma C2(1) [imported, audited]
   `c(R(U)) >= c(P_s(U)) >= c(U)`.
2. *Cover.* The supports of the EA patterns cover the whole window:
   `Union_{s=0}^{lambda-k} [s, s+b_1) union [lambda-b_2, lambda) = [0, lambda)`.
3. *No single shadow covers all EA offsets.* If `c(U)=1` and `y` is any position with `S|_{y+[lambda-b_2,lambda)} = R(U)` and `S|_{y+[s,s+b_1)} = U|_{[s,s+b_1)}` for every `s in {0,...,lambda-k}`, then `S|_{y+[0,lambda)} = U` and therefore `y` is a full occurrence of `U`.
4. *Single-right-shadow certification.* If `c(U)=1` and `c(R(U)) <= 2`, then some `P_s(U) in EA_k(U)` has `c(P_s(U)) = 1` (an EA certificate). Equivalently, EA can fail to certify a unique head only when the end anchor has at least two shadows: `c(R(U)) >= 3`.

*Proof.* (1) is C2(1) twice. (2): `[s,s+b_1)` ranges from `[0,b_1)` to `[lambda-k, lambda-k+b_1) = [lambda-k, lambda-b_2)`, so its union over integer `s` is `[0, lambda-b_2)`; together with `[lambda-b_2,lambda)` this is `[0,lambda)`. (3): by (2) every position `i in [0,lambda)` lies in `[lambda-b_2,lambda)` or in some `[s,s+b_1)`, so the hypothesis gives `S[y+i]=U[i]` for all `i in [0,lambda)`. (4): if `c(R(U))==1` then (1) gives `c(P_s(U))==1` for all `s`. If `c(R(U))==2`, let `y0` be the true occurrence of `U` and `y1 != y0` the only other occurrence of `R(U)`. Suppose for contradiction that no `P_s(U)` certifies, so `c(P_s(U)) >= 2` for every `s`; by (1) and `c(R(U))==2` the only possible other occurrence of any `P_s(U)` is `y1`, hence `y1` matches the left block at every `s` and also matches `R(U)`. By (3), `y1` is a full occurrence of `U`, contradicting `c(U)=1`. Therefore some `s` has `c(P_s(U))==1`. The equivalent form is the contrapositive. ∎

**Remark PR1a (duality).** [proved] The symmetric statement holds for the start-anchored family `SA_k(U)` with left anchor `L(U)=U|_{[0,b_1)}`: if `c(U)=1` and `c(L(U)) <= 2`, then some start-anchored pattern certifies `U`. The proof is identical after reflection `i |-> lambda-1-i`.

## 2. Two-separator dominant-run band corollary

This corollary targets the dominant-run one-break (O2 two-block, single run exit) subcase in a two-separator band word.

**Corollary PR2 (two-separator one-break dominant-run exits are EA-certified).** [proved] Let `L >= 400`, `L < h < 2L`, and let `S` be a primitive cyclic word of length `h` of the two-separator form
`S = A^m * sep1 * A^p * sep2`, with `m+p+2=h`, `sep1,sep2 in {C,G,T}`.
Let `U` be a one-break run-exit candidate head of the A-run, i.e. `U = A^{lambda-1} b` for some `b in {sep1,sep2}` such that `U` occurs in `S` at cyclic position `y0` and `c(U)=1`. Then `c(R(U)) <= 2`, and consequently `EA_k(U)` contains a certificate (some `P_s(U)` has count 1).

*Proof.* Here `R(U)=A^{b_2-1} b` (the last `b_2` letters of `U`). Any cyclic occurrence `y` of `R(U)` requires `S[(y+b_2-1) mod h] = b`. The letter `b` occurs in `S` only at the separator position(s) whose value is `b`: one position if `sep1 != sep2` and `b` is one of them, or two positions if `sep1 == sep2 == b`. Therefore the equation `S[(y+b_2-1) mod h] = b` has at most two solutions `y mod h`, and `c(R(U)) <= 2`. Since `c(U)=1`, Lemma PR1(4) gives an EA certificate. ∎

**Corollary PR3 (B2 consistency check).** [numerical, verifier [B]] For Witness B2 (`L=1000, h=1600, S=A^{1098} C A^{500} C, U=A^{998}C, k=33`), one has `c(U)=1`, `c(R(U))=2` (two shadow positions for `A^{15}C`), and `EA_k(U)` has exactly 17 certificates (`s=481..497`), while `SA_k(U)` has none. This matches Proposition B2-EA of [band-end-anchor-506.md](band-end-anchor-506.md) and confirms that the lemma is sharp in allowing a certificate despite a right-shadow: the shadow fails on the left blocks for `s=481..497`.

## 3. Narrowing consequence

**Narrowing (O2/dominant, band).** [proved + judgement] Lemma PR1 and Corollary PR2 narrow the O2 (two-block) dominant-run EA-obstruction search as follows.

- *Dead end (eliminated):* single-right-shadow end anchors (`c(R(U)) <= 2`) cannot obstruct EA_k for a unique candidate head. In particular every one-break dominant-run exit in a two-separator band word is EA-certified, regardless of where the shadow sits.
- *Remaining regime:* an EA obstruction for a unique band candidate head requires `c(R(U)) >= 3` (at least two distinct right-end shadows), and moreover those shadows must collectively cover every left offset `s in {0,...,lambda-k}` (a multi-shadow cover). No such witness is exhibited here.
- *Not claimed:* no completeness theorem for `EA_k` on all band candidate heads, no closure of band `L<h<2L`, no claim about multi-separator/multi-run/non-run-exit windows, no lower bound, no milestone-2 completion.

[judgement] This is a small structural narrowing, not a closure. It explains the failure to find an EA obstruction in the two-separator dominant-run family and isolates the next obstruction shape (multi-shadow cover with `c(R)>=3`).

## 4. Verifier

[verify_506_primary_regime_next.py](verify_506_primary_regime_next.py) (stdlib, `python3 -I`) prints `OK` and exits 0. `--mutate` flips one checked claim, prints `MUTATE: FAIL`, exits 1.

Blocks:
- **[A]** Lemma PR1 cover identity on representative `(lambda,k)` values.
- **[B]** B2 consistency: `c(U)=1`, `c(R)=2`, EA cert count 17 at `s=481..497`, SA cert count 0.
- **[C]** Corollary PR2 finite family: exhaustive check over all two-separator band words `S=A^m sep1 A^p sep2` in small band instances (`L in {20,24,28}`, `h` in the band) that every one-break A-run-exit head with `c(U)=1` has `c(R)<=2` and some EA certificate.
- **[D]** A synthetic multi-shadow-anchor sanity case: a constructed window with `c(R)>=3` is reported (not an EA obstruction claim; just shows the `c(R)<=2` hypothesis is necessary in form).
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

**Question.** Give one precisely stated lemma/obstruction narrowing the primary remaining O2/dominant regime (band `L<h<2L`, two-block end-anchored family on dominant-run candidate heads), or a clean dead-end elimination.

**Result.** Lemma PR1 [proved]: for a unique head (`c(U)=1`), EA supports cover the whole window and no single right-shadow can cover every left offset; hence `c(R(U))<=2` implies EA certification. Corollary PR2 [proved]: every one-break dominant-run exit head in a two-separator band word has `c(R(U))<=2` and is therefore EA-certified. Corollary PR3 [numerical]: B2 is the `c(R)=2` sharp witness (certified by EA, not by SA/end pattern). Dead end eliminated: single-shadow / two-separator dominant one-break EA obstruction. Remaining regime: multi-shadow end anchor (`c(R)>=3`) with a collective left-offset cover.

**Epistemic class.** [proved] Lemma PR1, Corollary PR2, Remark PR1a. [numerical] B2 consistency and small-family exhaustive check. [judgement] narrowing interpretation.

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length spectrum fibre, unknown `h>=L>=2`, common `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N^*(B,L,delta)`, worst-case `O(nL)`). Band `L<h<2L`; candidate heads/run-exit form as in XREP-2/R3X. B2 uses `L=1000,h=1600`.

**Evidence.** `docs/research/primary-regime-next-506.md`; `python3 -I docs/research/verify_506_primary_regime_next.py` (`OK`); `python3 -I docs/research/verify_506_primary_regime_next.py --mutate` (fails); `python3 scripts/check-research-docs.py` passes.

**Failed approaches.** Naive contiguous-string search for EA obstruction (bug: EA/SA patterns are non-contiguous two-block patterns, not concatenated contiguous strings). Simple two-separator dominant-run search found no EA obstruction, explained by Corollary PR2.

**Recommended next packet.** Either construct a band candidate head with `c(U)=1`, `c(R(U))>=3` and a multi-shadow cover blocking all EA offsets (a genuine EA obstruction), or prove that no multi-shadow cover is possible for XREP-2 candidate heads in the band; either outcome should be a small audited note with a finite verifier.

**Branch/commit.** `research/506-s51-primaryregimenext-20261226`.
