# BAL pair meter: one explicit contiguous-pair count meter (#506, M2, exactly `epsilon = 1/20`)

Status: small exact note; not audited; not Lean-checked. 2026-12-28, written against `origin/optimal-noisy`. It builds on [bal-meter-506.md](bal-meter-506.md) (Lemma PM / Proposition BAL-PM / Proposition BAL-OB, audit PASS with repair R-BALM-1; see bal-meter-506-review.md), [xreprm-remaining-506.md](xreprm-remaining-506.md) (Lemma RES), and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited, and milestone 2 is not claimed.

Scope lock: exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, the estimator gets neither `h` nor `B`, target `N_A <= C N*(B, L, delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Every claim carries one of the labels [proved] or [finite-checked]. [proved] means proved here or composed from cited audited results at their stated scope. [finite-checked] means checked by exhaustive/deterministic computation on a stated finite family by [verify_506_bal_meter_pair.py](verify_506_bal_meter_pair.py); it is not a general proof.

## 0. Noise model (exactly `epsilon = 1/20`)

[imported, scope lock] Alphabet `Sigma = {A,C,G,T}`. The symmetric substitution channel is

`K(a|a) = 19/20`, `K(b|a) = 1/60` for `b != a`, `epsilon = 1/20`.

The inverse channel used by the meter is

`M(w,y) := 59/56` if `w == y`, `M(w,y) := -1/56` if `w != y`.

It satisfies the unbiasedness identity `sum_y K(y|x) M(w,y) = 1[x==w]` for all `x,w in Sigma`, with second moment `rho := E[M(w,Y)^2 | X=w] = 3307/3136` and `E[M(w,Y)^2 | X!=w] = 59/3136 <= rho` [proved, finite algebra; finite-checked in [A]].

## 1. One explicit pair meter

Fix one contiguous pair `q = q1 q2 in Sigma^2` and a period parameter `p >= 1` (the run period used by the XREP-RM branch; for BAL, `p=2`). Let

`m := p * floor((L - 1) / p)`,

the largest multiple of `p` not exceeding `L-1` (so `m >= 2` when `L-1 >= p`). For an observed read `Y = Y[0]...Y[L-1]` (length `L`), define the observed/read pair indicator and the pair meter

`G_q(Y,c) := M(q1, Y[c]) * M(q2, Y[c+1])`, `c = 0, ..., m-1`,

`Z_q(Y) := (1/m) * sum_{c=0}^{m-1} G_q(Y,c)`.

This is the `r=2` specialization of Lemma PM in [bal-meter-506.md](bal-meter-506.md). It is "observed/read form" because it uses only the observed read symbols `Y[c]` through the fixed inverse channel `M`; it does not use the unknown genome `S`, length `h`, or block length `B`.

## 2. Mean identity and the balanced-vs-unbalanced condition

Let `S` be a circular genome of length `h > L`, let `f_q := #{i in Z_h : S[i]S[i+1] = q}` be the cyclic count of `q` in `S`, and let a read have uniform start `s in Z_h` with independent channel noise. Let `P` be a primitive run word of period `p`, let `n_q := #{phi in Z_p : P^inf[phi,phi+2)=q}` be the phase-occurrence count of `q` in `P`, and for the `J=1` dominant-run decomposition (Lemma GI' / Lemma PM(3) of [bal-meter-506.md](bal-meter-506.md)) write

`f_q = F_q + n_q * w`, `h = C + p*w`, `delta_q := p*f_q - n_q*h = p*F_q - n_q*C`,

where `F_q, C` are winding-invariant integers determined by the de Bruijn graph of `S` without the winding `w` [proved, bal-meter-506.md Lemma PM(3)].

**Proposition (pair-meter mean and balanced/unbalanced distinction).** [proved]

1. *(Mean.)* `E Z_q(Y) = f_q / h`.
2. *(Balanced on `q`.)* `delta_q == 0` iff `f_q/h == n_q/p` (when `n_q>0`) iff the pair `q` appears in `S` at exactly the run-word proportion. In this case `Z_q` carries no length information beyond the run-word ratio: `E Z_q` is the same for every winding `w` compatible with the same graph data.
3. *(Unbalanced on `q`, route D.)* If `delta_q != 0` (and `J=1`), then `p * E Z_q - n_q = delta_q / h != 0`, so the reciprocal estimator `h_hat := delta_q / (p * z_hat - n_q)` has the exact margin `|h_hat - h| <= 4p/11 < p/2` whenever `|z_hat - f_q/h| <= |delta_q|/(3h^2)` and `p <= h/4` (and `<= 2p/5 < p/2` when `p < h/2`) [proved, bal-meter-506.md Lemma PM(6)].
4. *(Unbalanced on `q`, route A special case.)* If `n_q == 0` but `f_q >= 1` (the pair is absent from the run word but present in the genome), then `delta_q = p*f_q != 0` and `f_q` is winding-invariant; the direct estimator `h_hat := f_q / z_hat` has margin `|h_hat-h| < 1/2` whenever `|z_hat - f_q/h| <= f_q/(3h^2)` and `h>=2` [proved, bal-meter-506.md Lemma PM(5)].

*Proof sketch.* For (1), condition on start `s`: by independence across read columns and inverse-channel unbiasedness, `E[G_q(Y,c)|S,s] = 1[S[s+c,s+c+2)=q]`, hence `E[Z_q|S,s] = cnt_q(s,m)/m` and averaging uniform `s` gives `f_q/h` because every cyclic `q`-occurrence lies in exactly `m` windows. (2)-(4) are algebraic consequences of `delta_q = p*f_q - n_q*h` and the rounding margins proved in Lemma PM(3)-(6) of [bal-meter-506.md](bal-meter-506.md). No new claim is made here beyond that specialization. QED.

**BAL distinction (the XREP-RM gap this meter targets).** [finite-checked witness; imported from bal-meter-506.md] For BAL (`L=1000, h=5000, P=AC, p=2, S=(AC)^2475 + shuffle(25*A,25*C)`, seed 50656): single letters are balanced (`f_A=f_C=2500`, `delta_A=delta_C=0`, so Lemma LM/route D is blind), but the pair `q=AA` is unbalanced and run-absent (`f_AA=13, n_AA=0, delta_AA=26 != 0`) and likewise `q=CC`. Thus this one pair meter certifies the balanced-vs-unbalanced pair-count distinction that defeats the single-letter meter on BAL. This is only a finite witness/certification in principle; it does not close XREP-RM or M2 and the explicit read count is far above the `c_B h^4/L` budget (see bal-meter-506.md §2).

## 3. O(L) per-read / O(nL) total cost

[proved]

Computing `Z_q(Y)` for one read `Y` of length `L`: compute `m = p*floor((L-1)/p)` in `O(1)` integer arithmetic; then loop `c = 0, ..., m-1` and accumulate `G_q(Y,c) = M(q1,Y[c]) * M(q2,Y[c+1])` using two table lookups and a constant number of arithmetic operations per position. This is `O(m) = O(L)` time and `O(1)` extra words (one accumulator, one counter, constant tables for `M`).

For `n` reads, repeat independently and average/accumulate: `O(nL)` total time, `O(1)` working memory beyond the current read (or `O(L)` if the read is buffered). No genome length `h`, no block length `B`, and no graph structure is stored; the estimator uses only `n,L,u` and the read stream, consistent with (B1)/(B3)-style cost discipline. This does not by itself give an XREP-RM branch or any closure claim.

## 4. Finite verification

[verify_506_bal_meter_pair.py](verify_506_bal_meter_pair.py) (stdlib-only, `python3 -I`) checks, deterministically:

- [A] noise-model identities: `M`/`K` tables, unbiasedness `sum_y K(y|x)M(w,y)=1[x==w]`, second moments `rho` and off-match bound.
- [B] exact mean identity `E Z_q = f_q/h` by exhaustive enumeration over all starts and all read strings for small finite cases (small `h,L`), including at least one balanced pair case and one unbalanced pair case.
- [C] balanced-vs-unbalanced condition on explicit finite cases: pure periodic `(AC)^3` (all pair deltas zero), a one-class unbalanced case with `n_q==0,f_q>=1` (route A), a one-class unbalanced case with `n_q!=0,delta_q!=0` (route D), and the BAL witness pair counts/deltas.
- [D] O(L) per-read arithmetic shape: the meter uses exactly `m` positions and `O(1)` work per position (checked by counting loop iterations on the finite family).

It prints `OK: ...` and exits 0 on success; exits 1 on failure. `--mutate` flips one checked claim per block and expects every block to catch it (exit 1, or exit 2 if a mutation is missed).

## Ledger

- **Question.** Give one explicit BAL pair meter for the balanced / unbalanced pair-count distinction used around XREP-RM (#506 M2, exactly `epsilon=1/20`).
- **Result.** Stated the contiguous-pair meter `Z_q(Y) = (1/m) sum_{c=0}^{m-1} M(q1,Y[c]) M(q2,Y[c+1])` (observed/read form), proved mean `E Z_q=f_q/h`, gave the exact balanced-vs-unbalanced condition `delta_q = p f_q - n_q h = 0` vs `!=0` (route D / route A), stated the `epsilon=1/20` inverse-channel model, and gave an `O(L)` per-read / `O(nL)` total cost argument. BAL is a finite witness where letters are balanced but pair `AA` is unbalanced.
- **Epistemic class.** [proved] mean identity, balanced/unbalanced algebra, cost argument (all small/specialized from audited Lemma PM). [finite-checked] noise-model identities and the stated formulas on a small finite family, including balanced and unbalanced cases.
- **Assumptions.** Scope lock of #506 M2; `epsilon=1/20` symmetric substitution; J=1 decomposition only where stated; uniform-start iid reads; `L>=2, h>L`.
- **Evidence.** This note; [verify_506_bal_meter_pair.py](verify_506_bal_meter_pair.py) (`python3 -I docs/research/verify_506_bal_meter_pair.py`, `--mutate`).
- **Failed approaches.** None (focused extraction/specialization of audited Lemma PM; no closure attempt).
- **What this does NOT claim.** No closure of XREP-RM, no closure of BAL inside the `c_B h^4/L` budget, no closure of TWO/SHADOW/SAMECTX/high-period cases, no new branch, no milestone-2 completion, no Lean proof.
- **Recommended next packet.** A budget-feasible BAL pair/combined-pair statistic with explicit certifiability (or a proof the rare-pair route cannot meet `c_B h^4/L`), kept separate from TWO and from unrelated fronts.
- **Branch and commit.** `research/506-s51-balmeterpair-20261228` (this packet), based on `origin/optimal-noisy`.
