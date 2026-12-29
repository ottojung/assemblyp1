# Re-audit: logdet-equalL-506.md (B = L equal-length log-det/geometric separation, #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-28
**Re-audit target:** `origin/research/506-logdet-equalL-repair-20261228` @ `2d17a75ee4bfcde6b107d8b26a2172534a9765f0` (repair commit on top of `c4892518`).
**Prior audit:** `audit/506-s51-logdet-equalL-20261228` @ `0fee4ffa3a31dcc6d539dfa807b55da0bf5d99f2` (PASS with minor non-blocking repairs R-LDEQ-1, R-LDEQ-2).
**Files audited:** [logdet-equalL-506.md](logdet-equalL-506.md), [verify_506_logdet_equalL.py](verify_506_logdet_equalL.py).
**Scope lock (read):** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2, exactly `epsilon = 1/20`, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`). No other noise rates. No milestone closure claim.
**Context read for consistency:** [near-twin-narrow-506.md](near-twin-narrow-506.md) (Lemma D / Lemma S / Corollary 1); [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) (Lemma 1 support, Lemma 2 collapse, Lemma 3 mass bound, Theorem).

## Method

* Diffed repair `2d17a75e` against the audited note; confirmed it touches only `docs/research/logdet-equalL-506.md` (Lemma G(4) wording/citations/proof text) and not the verifier or any other file.
* Checked R-LDEQ-1 and R-LDEQ-2 against the repaired text.
* Re-checked Lemma G / Proposition B / Corollary N against the cited audited lemmas (near-twin-narrow Lemma D/S/Corollary 1; nstar6 Lemmas 1-3/Theorem).
* Ran the packet verifier: `python3 -I docs/research/verify_506_logdet_equalL.py`.
* Ran `python3 scripts/check-research-docs.py`.
* Checked scope/closure language against the M2 lock.

## Repair application check

### R-LDEQ-1 (Lemma G(4) global-minimum wording): APPLIED CORRECTLY

Prior issue: "For every nonzero marginal D_J ... where m = |J| is the first order..." could be misread as allowing any nonzero marginal of its own size without the global-minimum hypothesis needed for nstar6 Lemma 1.

Repaired text (Lemma G(4)): "`m >= 1` is the first (global) nonzero marginal order of `D`: some marginal `D_J` with `|J|=m` is nonzero and all marginals of order `< m` vanish. For any such witness `D_J`, ..." Proof text: "Fix a witness marginal `D_J` at the global first nonzero order `m=|J|` (so lower-order marginals vanish, as required by Lemma 1) ...". This states the global-minimum hypothesis explicitly and names a witness marginal, exactly as required.

### R-LDEQ-2 (cite nstar6 Lemma 1 for support and Lemma 3 for mass bound): APPLIED CORRECTLY

Repaired text cites "Lemma 1 of [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) (audited, applicable because lower-order marginals vanish) gives `|supp(D_J)| >= 2^m`" and "Lemma 3 of nstar6 (audited, specialized to `h=L`) gives `||D_J||_1 >= 2^m/L`". The proof repeats the same decomposition. This matches nstar6: Lemma 1 gives the `2^m` support lower bound under the vanishing-lower-marginals hypothesis; Lemma 3 gives `||D_J||_1 >= 2^m/h` (quantized entries + Lemma 1 support), specialized here to `h=L`.

No remaining repair from R-LDEQ-1/2.

## Mathematical/consistency checks

* **Lemma G(1)-(3):** unchanged and correct. Same-length distinct non-rotation singleton-fibre members have `p_S != p_g` (near-twin-narrow Lemma D). `D=p_S-p_g` has total mass 0 and entries in `(1/L)Z`. For `B=L`, primitivity gives `L` distinct rotations, disjoint from the other word's rotations, so `D in {-1/L,0,1/L}` with support exactly `2L` and `||D||_1=2`.
* **Lemma G(4):** correct with repairs applied. The global-minimum witness makes Lemma 1 applicable; Lemma 1 gives `|supp(D_J)| >= 2^m`; entries are integer multiples of `1/L`, so nonzero entries have absolute value `>= 1/L`; combined with Lemma 3 (`h=L`) this gives `||D_J||_1 >= 2^m/L`.
* **Proposition B:** unchanged and correct. `lcm(|S|,|g|)=L`; near-twin-narrow Lemma S gives `TV(q_S,q_g) >= lambda/L` and `D_Bh(q_S,q_g) >= TV^2/2 >= lambda^2/(2L^2)=98/225/L^2`. nstar6 Theorem gives `KL(q_S||q_g) >= (1/2)(4 lambda^2)^m / h^2`, specialized to `h=L`; `m>=1` gives `2*lambda^2/L^2 = 392/225/L^2`; `m>=2` gives `8*lambda^4/L^2 = 307328/50625/L^2`.
* **Corollary N:** unchanged and correct. At `B=L`, `D_Bh >= 98/225/L^2` dominates the near-twin threshold `kappa L/B^3 = kappa/L^2` since `kappa < 1.1e-8` at the scope-locked constant. Consistent with near-twin-narrow Corollary 1.
* **Consistency with near-twin-narrow-506 / nstar6:** the note is a direct B=L specialization of near-twin-narrow Lemmas D/S/Corollary 1 and nstar6 Lemmas 1-3/Theorem; no contradiction. It does not conflict with near-twin-residual-506 (cross-length residual only).
* **Obstruction/scope boundary:** accurate. No contest decision rule, no M2 sample-complexity upper bound, no `O(nL)` runtime argument, no Hamming-sensitive strengthening, no cross-length extension. No closure claim.

## Verifier run

`python3 -I docs/research/verify_506_logdet_equalL.py` passed (`fails=0`).

* `cases=119`, `checked_pairs=119`.
* Worst margins (non-vacuous): `worst_tv_margin=0.45111111111111113`, `worst_db_margin=0.8650115420273132`, `worst_kl_margin=2.564004201351362`.
* Mutation checks caught: wrong quantization `|D|>=2/L` fails; wrong `||D||_1>=4` fails (actual 2); too-strong `TV >= 2*lambda/L` fails somewhere.

`python3 scripts/check-research-docs.py` passed.

## Verdict

**PASS.** R-LDEQ-1 and R-LDEQ-2 are applied correctly in the repaired note. The B=L equal-length geometric/log-likelihood separation bound remains mathematically correct as a direct specialization of audited near-twin-narrow Lemmas D/S and nstar6 Lemmas 1-3/Theorem. The explicit bounds, non-near-twin consequence, consistency with near-twin-narrow-506 / nstar6, obstruction boundary, and scope/closure language are all correct. No remaining repairs.

## Ledger

**Question.** Are R-LDEQ-1..R-LDEQ-2 applied correctly, and does the repaired B=L equal-length log-det/geometric separation note remain correct and in scope?

**Result.** Yes. R-LDEQ-1/2 are correctly applied (global first nonzero marginal order stated with an explicit witness `D_J`; Lemma 1 cited for support and Lemma 3 for the mass bound). The repaired note's bound/obstruction remain correct and consistent with near-twin-narrow-506 and nstar6; no scope drift or closure claim.

**Epistemic class.** Independent re-audit of a proved-by-specialization research note + finite exact/float verifier run. No Lean. No new theorem beyond cited audited lemmas.

**Assumptions.** Scope lock (`epsilon=1/20`, `lambda=14/15`); `B=L`; `S,g` primitive singleton-fibre members of `C_506(L)`; not rotations.

**Evidence.** Repair diff inspection (`2d17a75e` changes only `docs/research/logdet-equalL-506.md`); hand re-check of Lemma G / Proposition B / Corollary N against near-twin-narrow Lemmas D/S/Corollary 1 and nstar6 Lemmas 1-3/Theorem; `python3 -I docs/research/verify_506_logdet_equalL.py` (`cases=119`, `checked_pairs=119`, `fails=0`, worst margins `TV 0.45111111111111113`, `D_Bh 0.8650115420273132`, `KL 2.564004201351362`, 3 mutations caught); `python3 scripts/check-research-docs.py` pass.

**Failed approaches.** None; only wording/citation repairs were required and they are applied.

**Recommended next packet.** Treat this note as a cited equal-length separation lemma only. The real obstruction remains cross-length near-twins (per near-twin-narrow/near-twin-residual), not B=L.

**Branch and commit.** Branch `research/506-logdet-equalL-reaudit-20261228` (based on `origin/research/506-logdet-equalL-repair-20261228` @ `2d17a75e`). Original re-audit commit `19494c13`; independent re-verification in this session confirms `python3 -I docs/research/verify_506_logdet_equalL.py` gives `fails=0` (`cases=119`, `checked_pairs=119`, 3 mutations caught) and `python3 scripts/check-research-docs.py` passes; no remaining R-* repairs.
