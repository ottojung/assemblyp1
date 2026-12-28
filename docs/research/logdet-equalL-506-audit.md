# Independent audit: logdet-equalL-506.md (B = L equal-length log-det/geometric separation, #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-28
**Audit target:** `origin/research/506-logdet-equalL-20261228` @ `c4892518a32bf76407a0b87d49d4dc4e7f4720df` (read/verified on audit branch based on that commit).
**Files audited:** [logdet-equalL-506.md](logdet-equalL-506.md), [verify_506_logdet_equalL.py](verify_506_logdet_equalL.py).
**Scope lock (read):** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2, exactly `epsilon = 1/20`, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`). No other noise rates. No milestone closure claim.
**Context read for consistency:** [near-twin-narrow-506.md](near-twin-narrow-506.md) and [near-twin-narrow-506-review.md](near-twin-narrow-506-review.md) (audited PASS, R-NT-1..R-NT-9 applied); [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) and [nstar6-audit-506.md](nstar6-audit-506.md) (independent audit PASS, no FAIL; one-slice repair at `e8a94ac` accepted); [near-twin-residual-506.md](near-twin-residual-506.md) (cross-length residual, for consistency only).
**Auditor:** independent session in a fresh worktree; no code shared with the packet's verifier.

## Method

* Re-derived Lemma G, Proposition B and Corollary N by hand against the cited audited lemmas (near-twin-narrow Lemma D / Lemma S; nstar6 Lemmas 1-3 / Theorem).
* Checked consistency with near-twin-narrow Corollary 1 and with near-twin-residual's cross-length scope.
* Ran the packet verifier: `python3 -I docs/research/verify_506_logdet_equalL.py` (stdlib only).
* Ran `python3 scripts/check-research-docs.py`.
* Checked scope/closure language against the M2 lock.

## Verifier run

`python3 -I docs/research/verify_506_logdet_equalL.py` ended with `fails=0`.

* `cases=119`, `checked_pairs=119`.
* Worst margins (all comfortably non-vacuous): `worst_tv_margin=0.45111111111111113`, `worst_db_margin=0.8650115420273132`, `worst_kl_margin=2.564004201351362`.
* Mutation checks caught: wrong quantization `|D|>=2/L` fails; wrong `||D||_1>=4` fails (actual 2); too-strong `TV >= 2*lambda/L` fails somewhere.
* The verifier checks Lemma G(2)-(3) structure exactly/rationally (quantization, support 2L, values in `{-1/L,0,1/L}`, `||D||_1==2`), checks TV exactly as `Fraction`, checks D_Bh/KL in float with small slack (`1e-9`) while labelling float use, checks the B=L non-near-twin inequality against `kappa_num = 3.16e-9`, and confirms `m >= 1` with support `>= 2^m` for the first nonzero marginal. It is non-vacuous for the claimed B=L cases.

`python3 scripts/check-research-docs.py` passed.

## Item verdicts

### 1. Lemma G (geometric / lattice input): PASS with repair R-LDEQ-1, R-LDEQ-2

(1) Correct specialization of near-twin-narrow Lemma D (audited PASS): for `S,g in C_506(L)` not rotations, `p_S != p_g`. The note's proof cites Lemma D and the singleton-fibre argument; this matches the audited lemma exactly.

(2) Correct: `D = p_S-p_g` is nonzero (by (1)), total mass 0 (both probability laws), and every entry is `(c_S(x)-c_g(x))/L in (1/L)Z` since cyclic window counts are integers.

(3) Correct for `B=L`. Primitivity of a length-`L` circular word implies its `L` rotations are pairwise distinct (a collision gives a proper period). A length-`L` cyclic window at start `i` is exactly `rot_i(S)`, so `c_S` is the indicator of the rotation class and `p_S` is uniform on it. `g` not a rotation of `S` makes the two rotation classes disjoint, hence `D(x) in {-1/L,0,1/L}` with support exactly `2L` and `||D||_1 = 2`. This is the sharp B=L disjoint-orbit geometry.

(4) The mass/quantization claim is mathematically right but the wording is ambiguous. The intended statement is: let `m >= 1` be the first nonzero marginal order of `D`; then for a witness marginal `D_J` with `|J|=m`, all marginals of order `< m` vanish, the total mass is zero, nstar6 Lemma 1 gives `|supp D_J| >= 2^m`, and each nonzero entry is an integer multiple of `1/L` (hence abs `>= 1/L`), so `||D_J||_1 >= 2^m/L` (nstar6 Lemma 3). The current text reads "For every nonzero marginal D_J ... where m = |J| is the first order..." which can be misread as allowing any nonzero marginal of its own size without the global-minimum hypothesis needed for Lemma 1. The cited support fact is Lemma 1 and the mass bound is Lemma 3; the citation should name both.

* **R-LDEQ-1 (minor wording).** Rephrase Lemma G(4) so `m` is explicitly the global first nonzero marginal order and the support/mass bound is stated for a witness `D_J`, `|J|=m` (the hypothesis Lemma 1 requires). The existing proof text in Proposition B already uses the correct global-`m` form.
* **R-LDEQ-2 (citation precision).** In Lemma G(4), cite nstar6 Lemma 1 for the support bound and Lemma 3 for `||D_J||_1 >= 2^m/h` (here `h=L`).

### 2. Proposition B (explicit equal-length bound): PASS

Correct direct specialization of audited results.

* `|S|=|g|=L` gives `lcm(|S|,|g|)=L`.
* Near-twin-narrow Lemma S (audited PASS) gives `TV(q_S,q_g) >= lambda/lcm = lambda/L` and `D_B(q_S,q_g) >= TV^2/2 >= lambda^2/(2L^2) = 98/225/L^2`. The note's use of `D_Bh` is the same Bhattacharyya distance named `D_B` in near-twin-narrow; the definition is stated. The Le Cam / marginal-collapse chain is cited correctly.
* nstar6 Theorem (audited PASS, one-slice repair accepted) gives `KL(q_S||q_g) >= (1/2)(4 lambda^2)^m/h^2`; with `h=L` this is `(1/2)(4 lambda^2)^m/L^2`. The `m>=1` and `m>=2` (equal compositions / `k*>=2`) specializations give `2*lambda^2/L^2 = 392/225/L^2` and `8*lambda^4/L^2 = 307328/50625/L^2`. Arithmetic checks: `lambda=14/15`, `lambda^2/2=98/225`, `2*lambda^2=392/225`, `8*lambda^4=307328/50625` (all confirmed by verifier).

No step requires equal lengths except `lcm=h=L`; the note correctly presents this as a specialization, not a new proof.

### 3. Corollary N (no equal-length near-twins at B=L): PASS

Correct and consistent with near-twin-narrow Corollary 1. Near-twin-narrow defines a near-twin as `D_B(q_S,q_g) < kappa L/B^3`, `kappa = 18.08/(C c_B)` (`3.16 x 10^-9` at `C = 3 x 10^14`), and Corollary 1 gives `D_B >= (98/225)/h^2 >= (98/225)/B^2 > kappa/B^2 >= kappa L/B^3` for same-length members. At `B=L=h` this is exactly `D_Bh(q_S,q_g) >= 98/225/L^2 >> kappa/L^2 = kappa L/B^3`; the note's inequality and constant bound (`kappa < 1.1e-8`) are safe.

The ">>" is justified by a factor of about `4 x 10^7`.

### 4. Obstruction / scope boundary: PASS

The "What this does not give" section is accurate and important: no contest decision rule, no M2 sample-complexity upper bound, no `O(nL)` runtime argument, no Hamming-sensitive strengthening, no cross-length extension. This matches the actual content (a pairwise separation bound only).

### 5. Consistency with near-twin-narrow / near-twin-residual: PASS

* Near-twin-narrow: fully consistent. Lemma G/Proposition B/Corollary N are the B=L specialization of Lemma D/Lemma S/Corollary 1 already proved there. No contradiction.
* Near-twin-residual: no conflict. Near-twin-residual treats cross-length near-twins and explicitly lives in the residual (R1)-(R3) regime; this note is same-length B=L only and explicitly excludes cross-length.
* No leaf label / no milestone claim: consistent with both notes.

### 6. Scope / closure language: PASS

The note states "small research note, proved here by specialization of audited lemmas; not Lean-checked", "No leaf label is changed and milestone 2 is not claimed", and "no closure claim: this note records the equal-length geometric-to-log-likelihood separation only". It stays within the M2 epsilon=1/20 scope and does not claim a general lower bound or milestone completion.

## Repairs

* **R-LDEQ-1 (minor wording, non-blocking).** Clarify Lemma G(4): `m` is the global first nonzero marginal order of `D`; for a witness `D_J` with `|J|=m`, Lemma 1 applies and gives `||D_J||_1 >= 2^m/L`.
* **R-LDEQ-2 (citation precision, non-blocking).** Cite nstar6 Lemma 1 (support) and Lemma 3 (mass bound) for Lemma G(4), matching the proof decomposition in nstar6.

No mathematical repair required.

## Overall verdict

**PASS (with minor non-blocking repairs R-LDEQ-1, R-LDEQ-2).**

The B=L equal-length geometric/log-likelihood separation bound is mathematically correct as a direct specialization of audited near-twin-narrow Lemmas D/S and nstar6 Lemmas 1-3/Theorem. The explicit bounds (`TV >= lambda/L`, `D_Bh >= 98/225/L^2`, `KL >= (1/2)(4*lambda^2)^m/L^2`) are right, the non-near-twin consequence at B=L is right, the note is consistent with near-twin-narrow and near-twin-residual, the verifier is non-vacuous and passes (119 pairs, 0 fails, 3 mutations caught), and there is no scope drift or closure claim.

## Ledger

**Question.** Is the B=L equal-length log-det/geometric separation bound/obstruction note mathematically correct and consistent with near-twin-narrow-506 / near-twin-residual-506?

**Result.** Yes. For distinct non-rotation `S,g in C_506(L)` with `|S|=|g|=L=B`, the disjoint-rotation-orbit lattice difference `D=p_S-p_g` has entries in `{-1/L,0,1/L}`, support `2L`, and `||D||_1=2`, which (via audited Lemma S / nstar6) yields `TV(q_S,q_g) >= lambda/L`, `D_Bh(q_S,q_g) >= lambda^2/(2L^2)=98/225/L^2`, and `KL(q_S||q_g) >= (1/2)(4*lambda^2)^m/L^2`; hence no B=L same-length near-twins. Cross-length pairs remain outside this note.

**Epistemic class.** Independent audit of a proved-by-specialization research note + finite exact/float verifier run. No Lean. No new theorem beyond cited audited lemmas.

**Assumptions.** Scope lock (`epsilon=1/20`, `lambda=14/15`); `B=L`; `S,g` primitive singleton-fibre members of `C_506(L)`; not rotations.

**Evidence.** Hand audit against near-twin-narrow Lemmas D/S and nstar6 Lemmas 1-3/Theorem; `python3 -I docs/research/verify_506_logdet_equalL.py` (`cases=119`, `checked_pairs=119`, `fails=0`, worst margins `TV 0.45111111111111113`, `D_Bh 0.8650115420273132`, `KL 2.564004201351362`, 3 mutations caught); `python3 scripts/check-research-docs.py` pass.

**Failed approaches.** None needed; the note is a direct specialization. Minor wording/citation issues only (R-LDEQ-1/2).

**Recommended next packet.** Apply R-LDEQ-1/2 as tiny wording/citation edits if the note is touched again; otherwise treat as a cited equal-length separation lemma. The real obstruction remains cross-length near-twins (per near-twin-narrow/near-twin-residual), not B=L.
