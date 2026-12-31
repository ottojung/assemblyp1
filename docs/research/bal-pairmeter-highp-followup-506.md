# BAL pair-meter HIGH-P followup: letter-balanced high-period family (#506, M2)

**Status.** Small exact checked followup (research note, not audited, not Lean-checked). 2026-12-31, written on `origin/optimal-noisy` in a fresh worktree. Builds on [bal-meter-506.md](bal-meter-506.md) (Lemma PM; audited PASS with repair R-BALM-1), [bal-highp-506.md](bal-highp-506.md), [balanced-highp-period-506.md](balanced-highp-period-506.md), [bl-balanced-highp-meter-506.md](bl-balanced-highp-meter-506.md), [m2-highp-followup-506.md](m2-highp-followup-506.md), [highp-witness-506.md](highp-witness-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No new theorem, no new branch, no change to `c_RM`/`R_struct`/`R_meter`, no Lean proof, no milestone-2 completion claim.

## 0. Scope lock

Exactly `epsilon = 1/20` symmetric substitution, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of common length `L`, the estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. This note is M2 only and makes no closure claim.

## 1. Question

The BAL pair-meter notes certify the explicit HIGH-P witness (p=300) by route D ([bal-highp-506.md](bal-highp-506.md), [m2-highp-followup-506.md](m2-highp-followup-506.md)), and [balanced-highp-period-506.md](balanced-highp-period-506.md) leaves the pair-balanced case (`delta_q=0` for all pairs) open. The concrete case not yet certified by those merged BAL notes is the opposite "BAL-like" high-period case: **letter-balanced but pair-unbalanced** (`delta_b=0` for all letters `b`, but some pair delta `delta_q != 0`), so the single-letter (L*) meter is blind while the contiguous-pair route-D meter may still apply. This note gives one explicit small instance/family and an explicit fail-closed obstruction.

## 2. Definitions

Use Lemma PM notation [imported, bal-meter-506.md]. For a `J=1` run class of primitive period `p | h` with run word `P`, `n_q := c_P(q)`, `f_q := c_S(q)`, `delta_q := p f_q - n_q h`, and `delta_b := sum_c delta_{bc} = p f_b - n_b h` (letter delta; `n_b`/`f_b` cyclic letter counts). `S` is **letter-balanced** (LB) for this class if `delta_b=0` for all letters `b`; **pair-balanced** if `delta_q=0` for all pairs `q`. Letter balance is weaker than pair balance [proved: `delta_b = sum_c delta_{bc}`].

**HIGH-P-LB family (algebraic).** High-period range `p_R(L) < p <= p_high(L)`, `p_R(L)=floor((L-1-floor(L/2))/2)`, `p_high(L)=floor((L-1)/2)` [imported]. A HIGH-P-LB candidate is a `J=1` high-period truth/candidate with `delta_b=0` for all `b`.

## 3. Concrete instance W-LB-HP (finite, checked)

Parameters: `L=7`, `h=12`, `p=3`, `k=h/p=4`, `P=AAC` (primitive), `S=AACAACAAAACC` (primitive, length 12). [numerical/finite]

- Period range: `p_R(7)=1 < 3 <= p_high(7)=3` (high-period / high-threshold boundary). [proved finite]
- Letter counts: `f_A=8,f_C=4,f_G=f_T=0`, `n_A=2,n_C=1` (others 0), so `delta_A=3*8-2*12=0`, `delta_C=3*4-1*12=0`, `delta_G=delta_T=0`. Letter-balanced. [proved finite]
- Pair counts: `f_AA=5,f_AC=3,f_CA=3,f_CC=1` (others 0), `n_AA=n_AC=n_CA=1,n_CC=0`. Deltas `delta_AA=+3, delta_AC=-3, delta_CA=-3, delta_CC=+3` (others 0). Pair-unbalanced. [proved finite]
- Contiguous `P`-run from position 0 has length 8 `>= L-1=6`. [proved finite]
- `rr_analysis` (high threshold `tau_+=3`, audited verifier): `c506=True`, `J=1`, period-3 class present (`p=3, nwin=3, maxrun=2`), but `member=False` (`r1=False, gap=False, krmu_all=False`, while `r2,r5,r6,r7,dom` are true). Thus W-LB-HP is a C_506(7) HIGH-P-parameter truth with a detected period-3 class, but it fails XREP-RM/H_RR+ structural clauses (not a certified `H_RR+` member). [numerical, verifier]

**Pair-meter status for W-LB-HP.** The single-letter route D meter is blind (`delta_b=0` for all `b`). The contiguous-pair route D meter is algebraically live on `AA,AC,CA,CC` (`delta_q != 0`). For `m = p*floor((L-1)/p)=6`, the deterministic mean identity `(1/h)sum_s (1/m)sum_{c<m} 1[S[s+c,s+c+2)=q] = f_q/h` holds by exhaustive start/position check [proved finite]. The route-D margin condition `p <= h/4` holds (equality, `3<=3`) and `4p/11 < p/2`; the variance condition `m*V_q <= delta_q^2` holds for `AA,CC` in this instance (`V_q` exact spatial variance). The Lemma-PM(6) Bernstein formula gives explicit finite sufficient counts `B_D(AA), B_D(CC)` (small-h instance; see verifier output), with no budget comparison claimed against `c_B h^4/L` beyond the formula evaluation. [proved algebra/numerical; not a C_506-large-budget claim]

## 4. HIGH-P-parameter algebraic circulation family (fail-closed boundary)

Let `P` be the actual HIGH-P run word (`p=300`, `h=5100`, `k=17`, `L=1000`) [imported: highp-witness-506.md]. Define a vertex-preserving circulation `d` on `Sigma^2` with `sum_c d_{bc}=sum_a d_{ab}=0` and `sum_q d_q=0`; concretely
`d_{AA}=+1, d_{AC}=-1, d_{CA}=-1, d_{CC}=+1`, else `0`.
Set `f'_q := k*n_q + d_q`. Then [proved finite/algebraic]:

- `sum_q f'_q = h` and `f'_q >= 0` for all `q` (since all `n_q>0` for HIGH-P).
- `f'` is Eulerian (in=out at every vertex) and connected (all 16 pairs remain present).
- Letter balance is preserved: `delta'_b = p*sum_c f'_{bc} - (sum_c n_{bc})*h = k*p*sum_c n_{bc} - h*sum_c n_{bc} = 0`.
- Pair balance is broken: `delta'_q = p*d_q`, so `delta'_{AA}=delta'_{CC}=300`, `delta'_{AC}=delta'_{CA}=-300`, others 0.

**Fail-closed obstruction.** This is only a pair-count/Eulerian algebraic object. It does **not** construct a circular word realizing `f'` that (i) lies in `C_506(1000)`, (ii) contains a contiguous period-300 run of length `>= L-1`, (iii) satisfies XREP-RM/H_RR+ clauses, or (iv) satisfies any spatial-variance condition `m*V_q <= (delta'_q)^2` for a realized read process. The balanced-pair case (`d=0`, i.e. `f_q=k*n_q`) is realizable at the Eulerian count level but pure repetition `P^17` is non-primitive (not `C_506`); no balanced HIGH-P-parameter `C_506` instance is constructed and no impossibility is proved [imported/open: balanced-highp-period-506.md]. Therefore this note gives no HIGH-P-parameter C_506 LB-HP witness and no closure of the balanced/letter-balanced high-period class.

## 5. What this does not show

- No HIGH-P-parameter (`p=300,h=5100,L=1000`) C_506 instance in the LB-HP family is constructed.
- No proof that such an instance exists or does not exist.
- No XREP-RM branch, no change to `c_RM`, `R_struct`, `R_meter`, or family-size counts.
- No claim that the pair meter closes any balanced/letter-balanced high-period subclass.
- No general theorem for all high-period truths; only the small W-LB-HP finite instance and the algebraic circulation family are checked.
- No Lean proof. No milestone-2 completion claim.

## 6. Verifier

[verify_506_bal_pairmeter_highp_followup.py](verify_506_bal_pairmeter_highp_followup.py) (standard library, `python3 -I`, run from `docs/research/`) checks blocks [A]-[E]:
- **[A]** W-LB-HP parameters/counts/deltas/letter-balance/pair-unbalance/primitivity/run length and `rr_analysis` classification.
- **[B]** inverse-channel unbiasedness, deterministic mean identity, route-D margin/variance-condition and Bernstein formula evaluation for W-LB-HP.
- **[C]** HIGH-P circulation family: Eulerian/in-out preservation, nonnegativity, connectedness, letter balance, pair-unbalance, explicit deltas.
- **[D]** fail-closed: `P^17` non-primitive / not `C_506`; circulation family not claimed as realized C_506/run/variance witness.
- **[E]** local link targets resolve.

Run: `python3 -I docs/research/verify_506_bal_pairmeter_highp_followup.py`. Mutation: `python3 -I docs/research/verify_506_bal_pairmeter_highp_followup.py --mutate`.

## Ledger

**Question.** HANDOVER priority 4 (BAL pair-meter HIGH-P followup): identify a concrete HIGH-P BAL instance/family not yet certified by existing merged BAL notes, or give an explicit fail-closed obstruction.

**Result.** Identified the letter-balanced but pair-unbalanced high-period (HIGH-P-LB) family (`delta_b=0` all letters, some `delta_q!=0`), which is blind to the single-letter meter but not automatically blind to the pair route-D meter. Concrete small instance W-LB-HP (`L=7,h=12,p=3,P=AAC,S=AACAACAAAACC`) is primitive, in `C_506(7)`, has a detected period-3 run class, is letter-balanced and pair-unbalanced, and satisfies the pair route-D algebraic/variance conditions checked here; `rr_analysis` reports `member=False` (fails `r1/gap/krmu_all`), so it is not an `H_RR+` member. An explicit HIGH-P-parameter circulation family over the actual HIGH-P `P` gives Eulerian connected letter-balanced pair-unbalanced counts (`delta'_AA=300,...`) but is fail-closed: no C_506/run/variance realization is constructed. The fully pair-balanced HIGH-P-parameter case remains open (imported).

**Epistemic class.** [proved finite/algebraic]: count/delta identities, Eulerian/circulation identities, mean identity, margin/variance arithmetic. [numerical]: W-LB-HP rr_analysis output and HIGH-P P pair-count facts via audited verifiers. [judgement]: family relevance as a BAL-like high-period gap. No closure claim.

**Assumptions.** M2 scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited results cited above.

**Evidence.** [verify_506_bal_pairmeter_highp_followup.py](verify_506_bal_pairmeter_highp_followup.py) (`--mutate` fails every block); [verify_506_periodic_run_counts.py](verify_506_periodic_run_counts.py), [verify_506_highp_witness.py](verify_506_highp_witness.py).

**Failed approaches.** No closure attempt. The circulation family is left fail-closed because no C_506/run/variance realization is constructed.

**Recommended next packet.** Either realize a HIGH-P-parameter LB-HP C_506 instance (satisfying run-class and variance conditions) or prove an obstruction from run-class/C_506 constraints for letter-balanced pair-unbalanced high-period candidates; keep separate from balanced-pair (all `delta_q=0`) case.
