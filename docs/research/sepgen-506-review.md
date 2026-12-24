# Independent audit: separated-rotation generator threshold (sepgen-506)

**Audit target.** `origin/research/506-s51-sepgen-20261224` at `da75da8ccf6cf150cf430ed4358e036a1575ca0c` (note `docs/research/sepgen-506.md`, verifier `docs/research/verify_506_sepgen.py`), audited by Iceman Free (OpenCode managed agent) on 2026-12-24 in an isolated worktree.

**Scope lock (re-read).** `docs/research/joint-input-linear-goal-506.md` (#506 milestone 2): exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. No other noise rates, no fixed-`L` closure, no general lower bound or milestone completion.

**Read (on origin/optimal-noisy / merged base).** `joint-input-linear-goal-506.md`, `separated-alignment-506.md` §1, `tournament-bl-logsep-506.md`, `tournament-bl-sep-506.md`, `b-gt-l-map-506.md`, `tournament-composition-506.md`, `m2-gap-map-506.md`; cited X5(3) lower bound as used in `composition3-promise-506.md` §X5 / `tournament-bl-sep-506.md`.

## Item 1 — NO-at-`tau_*(L)` claim (Sidon-defect family / anchor-Hamming scope)

**Verdict: PASS with repairs (R-SEPG-1, R-SEPG-2).**

- **Construction.** Correct. Greedy cyclic Sidon set `Dset ⊆ Z_L`, `|Dset|=M`, all nonzero differences distinct, exists when `M(M-1) < L` (the note's `M^2 << L` asymptotic). `S(i)=C` on `Dset`, else `A`. For nonzero shift `s`, `Hamming(S, rot_s S)=|Dset △ (Dset+s)| = 2M - 2*delta_s` where `delta_s=1` iff `s` is a difference of `Dset`, else `0`; hence distances are `2M-2` (exactly `M(M-1)` shifts) and `2M` (the remaining `L-1-M(M-1) >= L-M^2` shifts). With `M=ceil((tau_*(L)+2)/2)=Theta(ln L)`, `D(S)=2M-2 >= tau_*(L)`. The audit verifier independently recomputed Sidon distinctness and the exact `2M-2/2M` split for `L=128,512,2048,256,4096`.
- **Breaks anchor-Hamming §1 generator / constant-factor variants?** The §1 Hoeffding/union certificate is indeed useless at `tau_*`: the exponent is `lambda^4 D^2/(2L)=O((ln L)^2/L) -> 0` (correct arithmetic), so the §1 bound gives no `o(1/L)` per-comparison guarantee. The note's quantitative failure argument had errors (R-SEPG-1): sign written as `E[Sc(0)-Sc(s)]=lambda^2 D` (should be `E[Sc(s)-Sc(0)]=lambda^2 D` for wrong-minus-correct), false "independent coordinates" for the difference (shared anchor/permuted other-read positions), wrong variance `p0(1-p0)+q1(1-q1)=2711/20250` (actual single-position difference variance is `59167/405000`), and inconsistent sd (`Theta(sqrt D)` then `Theta(sqrt(L))`). Repaired to a signal-to-noise calculation `lambda^2 D / sqrt(Var(Delta_s)) = O((ln L)/sqrt(L)) -> 0` with the CLT heuristic explicitly labeled non-rigorous. The Monte Carlo sanity check (19/320 wrong-shift-beats-correct at `L=16384,M=10`, seeded) supports the concern; the audit verifier observed 3/200 at `L=4096` (sanity only). The note does **not** give a rigorous per-comparison lower bound and does **not** prove global minimizer failure; repaired §6 states this.
- **Asymptotic/log-gap calculation.** Correct. `tau_0(L)^2 ~ (ln 2/0.4355) L b = 1.5918... * L b`, ratio to `64 L b` is `ln2/(64*0.4355)=0.02487...`; `tau_*(L)^2 = Theta((ln L)^2)=o(L b)`. Finite maxima: `tau_0(2)^2/(64*2*1)=49/128`, `tau_*(2)^2/128=1/8`. Verified on `L=2..4000` and sparse grid to `10^6` by audit verifier.
- **Scope (no "all O(nL) algorithms").** PASS. The note states "not a global lower bound on all algorithms" / "not a global impossibility claim..." and scopes failure to the §1 anchor-Hamming generator / fixed constant-factor variants.

## Item 2 — YES-at-`tau_0(L)` claim

**Verdict: PASS with repairs (R-SEPG-3, R-SEPG-4, R-SEPG-5).**

- **Parameters / threshold.** `p0=29/300`, `lambda=14/15`, `q1=871/900`, midpoint `T_th=p0 L + lambda^2 D/2` correct (correct mean `p0 L`, wrong mean `p0 L + lambda^2 D`).
- **Chernoff tails.** Correct tail: `Bin(L,p0)` KL bound `exp(-L*KL(p0 + lambda^2 D/(2L) || p0))`. Wrong tail: Chernoff/Markov with explicit `s0=lambda^2 D/(2L p0 (1-p0))>0` gives `exp(s0*T_th + D*log(1-q1+q1*e^{-s0}) + (L-D)*log(1-p0+p0*e^{-s0})) = exp(-Ew)`; valid for any `s0>0`. Independence is for a fixed alignment after conditioning on latent shifts (distinct read positions), as in separated-alignment §1.
- **Per-comparison bound.** `p_cmp <= exp(-Ec) + L*exp(-Ew) <= 1/(1000 L)` checked on `L=31..2000` and sparse grid to `10^12` by target verifier (worst `p_cmp*L=0.000266` at `L=35, D=25`); audit verifier independently reproduced on `L=31..2000,2500,3000,5000,10000,10^5,10^6` (worst `L=35`). R-SEPG-4: the note claimed monotonicity in `D` was "checked on the verifier grid" but the target verifier checks only `D=tau_0(L)`; repaired to state `D=tau_0(L)` is the checked binding case and the audit verifier sanity-checks sampled larger `D` (finite evidence). The theorem needs the bound for wrong shifts with `D(S,s)>=tau_0(L)`; the larger-separation direction is physically stronger and audit-sampled, but not promoted to a proved universal monotonicity lemma here.
- **Group failure.** Union bound over `m-1` comparisons: `(m-1)p_cmp <= m/(1000 L)`. Oracle-aligned plurality: `m=32b` independent Bernoulli(19/20) samples, Hoeffding `exp(-2m*(9/20)^2)=exp(-12.96*b) <= 2^{-12b} <= L^{-12}` (uses `12.96 >= 12 ln2`), union over `L` positions gives `L^{-11}`. Union of alignment-failure and oracle-consensus-failure events (no conditioning on alignment success): `p_group <= 32b/(1000 L) + L^{-11} <= 1/(16 sqrt(L))` for `L>=31` (`b/sqrt(L) <= 6/sqrt(33) <= 1.05`, `32*1.05/1000 < 1/24`, `L^{-11} <= 1/(48 sqrt(L))`). Correct.
- **Amplification.** `g=ceil(4t/b)`, `p <= 1/(16 sqrt(L))`, `L>=2^{b-1}` gives `log2(1/(2 sqrt(p))) >= (b+3)/4 >= b/4`, hence `2^g p^{g/2} <= 2^{-g*b/4} <= 2^{-t}`. Correct (R-SEPG-2 was a misread by this audit; the note's formula was already the correct one). Audit verifier checked `b<=60, t in {3,4,5,10,50,100}`.
- **Read count / guard / constant.** R-SEPG-3: the intermediate step `32b <= 32(t+ln L)` was false for large `L`, small `t` (e.g. `L=1000,t=3`), though the final bound is true. Repaired to `128t+32b <= 128t+32+46.2 ln L <= 320(t+ln L)`. Guard: `m*g*L <= 320 L(t+ln L) <= 320*10^8 N* <= C N*` for `C=10^11` by X5(3) `N*(L,L,2^-t) >= 10^-8 L(t+ln L)`. Arithmetic correct. R-SEPG-5: citation narrowed to the accepted X5(3) source usage (composition3 §X5 item 3 / tournament-bl-sep).
- **Work / word size.** `g*(m-1)*L^2 + O(g*m*L + g*L^2)=O(g m L^2)<=O(nL)` under the guard; counters/offsets/products saturated in `O(log(nL+2))` bits. Correct.

## Item 3 — Raw-completeness definition

**Verdict: PASS.** The §4 theorem gives correct output on the `tau_0`-separated home class (rotation of `S`) with probability `>=1-2^{-t}`, uses `m*g <= 320(t+ln L) <= C N*(L,L,2^{-t})/L` reads from the input prefix (hence `O(N*)` reads), worst-case `O(nL)`, and outputs no certificate. This matches the raw-completeness sense used by `tournament-composition-506.md` §1 specialized to `B=L`. It is not overclaimed beyond `tau_0`-separated words.

## Item 4 — Scope / honesty

**Verdict: PASS.** No leaf/milestone closure. No global impossibility claim beyond stated scope. O1/O2/O3/O5/O7/O8/E43 unchanged. Exactly `epsilon=1/20` only. No new axiom/sorry/admit. Non-dyadic delta handled only by the integer `t=ceil(log2(1/delta))` convention, as stated.

## Item 5 — Verifier

**Verdict: PASS.**

- Target verifier `docs/research/verify_506_sepgen.py`: `OK sepgen: 40582 checks; worst p_cmp L=0.000266 at L=35; family=[(128, 11, 7, 12, 85, 3.648), (512, 13, 8, 14, 455, 2.084), (2048, 15, 9, 16, 1975, 1.173)]; MC=(19, 320, 32, 32)`; `--mutate` caught `5/5` (`lambda`, `weak_separation`, `guard_constant`, `sidon_separation`, `amplification_count`).
- Independent audit verifier `docs/research/verify_506_sepgen_audit.py` (stdlib only, no code reuse, no imports from repo verifiers): passes (`OK sepgen audit`), checks constants, tau values, D^2-vs-64Lb gap, Sidon distinctness/exact distance split, Chernoff p_cmp and sampled D-monotonicity sanity, group/amplification/read-count/guard inequalities, and small brute-force/per-comparison sanity cases.
- Note pin check: MC line in note (`19/320`, `L=16384`, `M=10`) matches target verifier output; worst `p_cmp*L` and `L=35` match.

## Repairs made

- **R-SEPG-1 (note, §3.2/§6):** corrected the failure argument's sign/independence/variance/sd errors; removed the false "independent coordinates" / `2711/20250` / `Theta(sqrt D)` difference claim; stated the CLT signal-to-noise conclusion as heuristic + Monte Carlo sanity evidence, not a rigorous per-comparison lower bound or global minimizer lower bound. §6 downgraded from "proved ... failure" to proved Sidon family + asymptotic certificate failure + heuristic/finite evidence.
- **R-SEPG-2 (audit bookkeeping):** no note formula change required; the amplification formula was already the correct `log2(1/(2 sqrt(p))) >= b/4` form. Recorded here because the audit initially misread it against §1's old formula.
- **R-SEPG-3 (note, §4.3):** replaced false intermediate read-count step `32b <= 32(t+ln L)` / `b <= ... <= t+ln L` with a correct bound `128t+32b <= 128t+32+46.2 ln L <= 320(t+ln L)`.
- **R-SEPG-4 (note, §4.3):** removed the claim that D-monotonicity was "checked on the verifier grid" (target verifier checks only `D=tau_0(L)`); stated the binding checked case and added sampled-D sanity checks in the audit verifier.
- **R-SEPG-5 (note, §4.3):** narrowed the X5(3) citation to the accepted composition3/tournament-bl-sep usage.

## Files changed

- `docs/research/sepgen-506.md` (R-SEPG-1,3,4,5)
- `docs/research/sepgen-506-review.md` (this review)
- `docs/research/verify_506_sepgen_audit.py` (independent audit verifier)
- `docs/research/m2-gap-map-506.md` (NOTE line only; no label change)

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-SEPG-1, R-SEPG-3, R-SEPG-4, R-SEPG-5 applied on this audit branch; R-SEPG-2 recorded as audit bookkeeping only). The tau_0 raw-completeness theorem is proved within the note's stated scope after repairs; the tau_* anchor-Hamming failure is supported by an explicit Sidon-defect family and asymptotic certificate failure, but the per-comparison wrong-minimizer rate is only heuristic/finite-evidence (no rigorous lower bound, no global O(nL) impossibility claim). No leaf/milestone closure.
