# Independent audit: `logdet-crosslength-506.md` (cross-length log-det / geometric obstruction, #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-29
**Audit target:** `docs/research/logdet-crosslength-506.md` and `docs/research/verify_506_logdet_crosslength.py` at `origin/research/506-logdet-crosslength-20261228` (`d0d9fea7`).
**Audit branch:** `research/506-s51-logdet-crosslength-audit-20261228`, based on the target branch.
**Context read:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); [logdet-equalL-506.md](logdet-equalL-506.md); [near-twin-narrow-506.md](near-twin-narrow-506.md) (Lemma S); [near-twin-residual-506.md](near-twin-residual-506.md) (Lemma DV); [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) (Lemmas 1--3, Theorem); [nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md) (cited only).
**Auditor:** independent session; no shared code with the note's verifier beyond re-running it.

## Method

* Re-derived Lemma Q, Proposition X and Proposition O by hand against nstar6 Lemmas 1--3 and near-twin-narrow Lemma S.
* Ran `python3 -I docs/research/verify_506_logdet_crosslength.py`: `OK (487338 checks)`, non-vacuous.
* Checked the verifier's quantization, `l1`/support, noisy `TV`/`D_B`/`KL` bounds, the coprime witness family and the mutation check.
* Checked consistency with the equal-length note (`logdet-equalL-506.md`), the cross-length separation in `near-twin-narrow-506.md` Lemma S, and the `lcm` denominator identity in `near-twin-residual-506.md` Lemma DV.
* Checked scope: no milestone-closure claim, no other noise rate, no general lower-bound claim beyond the lattice argument.

## Item verdicts

### 1. Lemma Q (cross-length quantization): PASS

For circular words of lengths `h, h'`, `g0 = gcd(h,h')`, `a = h/g0`, `b = h'/g0`, `lcm = a b g0`, the window laws are `p_S = b c_S/lcm` and `p_g = a c_g/lcm`; the same identity holds after marginalization because marginal counts are integer sums. Hence every entry of `D_J = p_{S,J}-p_{g,J}` is an integer multiple of `1/lcm`, with numerator `b c_{S,J}(v)-a c_{g,J}(v)`. The `2^m` support bound is nstar6 Lemma 1, which uses only total mass zero and vanishing lower marginals; those hold here because `m` is defined as the first order at which any marginal of `D` is nonzero. The verifier checks this on all primitive necklace pairs over alphabets of size 2 and 3 up to lengths 7 and 6.

### 2. Proposition X (cross-length geometric / log-det lower bound): PASS

Choosing `J` of size `m` with `D_J != 0`, data processing gives `KL(q_S||q_g) >= KL((q_S)_J||(q_g)_J)`. Lemma 2 of nstar6 gives `(q_S)_J-(q_g)_J = K^{⊗ m}D_J = lambda^m D_J` using only total mass zero and vanishing lower marginals. Pinsker then yields `KL >= (1/2) lambda^{2m} ||D_J||_1^2`, and Lemma Q gives `||D_J||_1 >= 2^m/lcm`, producing `(1/2)(4 lambda^2)^m/lcm^2`. The `TV` and `D_B` forms follow by data processing and Le Cam's inequality `D_B >= TV^2/2`, matching Lemma S of `near-twin-narrow-506.md`. The verifier checks the numerical consequences on 487k cases.

### 3. Proposition O (coprime denominator blow-up) and witness: PASS with repair R-LDCL-1

For `gcd(h,h') = 1`, `lcm = h h'`, so the denominator becomes `(h h')^2`, as small as `1/B^4`; the witness `S_h = A^{h-1}C`, `g_{h+1} = A^h C` has `gcd(h,h+1)=1`, `lcm = h(h+1)`, `m = 1` (the one-letter compositions differ by `1/h - 1/(h+1) = 1/lcm`), and `D(A^L) = -L/lcm`, `D(window containing C) = +1/lcm` for each of the `L` windows. Proposition X then gives `KL >= 2 lambda^2/(h(h+1))^2`, `TV >= lambda/(h(h+1))`, `D_B >= lambda^2/(2 h^2 (h+1)^2)`. The verifier checks the witness for `2 <= L <= 8`, `L <= h <= 20` and the mutation check.

**R-LDCL-1:** the prose comparison "weaker ... by the factor `(h'/h)^2`" was dimensionally/arithmetically wrong. Relative to an equal-length bound at length `h`, the inflation factor is `(h'/gcd(h,h'))^2` (and `(lcm/h0)^2` for a reference length `h0` in general); for coprime lengths this is `h'^2`, not `(h'/h)^2`. The bound itself is unaffected. Repaired in place.

### 4. Consistency with related notes: PASS

* `logdet-equalL-506.md`: Proposition E's equal-length form `(1/2)(4 lambda^2)^m/h^2` is exactly Proposition X with `lcm -> h`; the cross-length note correctly identifies `lcm` as the only change. The `m >= 2` specialization `8 lambda^4/h^2` matches.
* `near-twin-narrow-506.md` Lemma S: gives the weaker `TV >= lambda/lcm`, `D_B >= lambda^2/(2 lcm^2)` for all pairs; Proposition X implies it (coarsening `m` to 1). No conflict.
* `near-twin-residual-506.md` Lemma DV: `lcm D(x) = b c_S(x) - a c_g(x)`, the same identity as Lemma Q. Consistent.
* `nstar6-same-length-support-506.md`: support Lemma 1 and collapse Lemma 2 are cited with their actual hypotheses (total mass zero, vanishing lower marginals), which hold in the cross-length setting. No overreach.

### 5. Verifier: PASS with repair R-LDCL-2

`python3 -I docs/research/verify_506_logdet_crosslength.py` prints `OK (487338 checks)`. Checks are non-vacuous: quantization identity, `l1`/support lower bounds, noisy `TV`/`D_B`/`KL` bounds, the coprime witness family, and a mutation check that fails when `lcm` is replaced by `h`.

**R-LDCL-2:** the witness check originally asserted only one of the `L` windows containing `C`. It now asserts all `L` such windows carry `+1/lcm` and that there are exactly `L+1` nonzero entries. Repaired in place; verifier still passes (`OK (487338 checks)`).

### 6. Scope and epistemic discipline: PASS

The note states no milestone-2 closure, no other noise rate, and no general lower bound beyond the lattice argument. The obstruction is explicitly scoped as "from this lattice argument alone," and stronger routes are listed as open. No `sorry`, `admit`, or `axiom` is introduced (no Lean is involved).

## Repairs

* **R-LDCL-1.** Proposition O prose: corrected the weakening factor from `(h'/h)^2` to `(h'/gcd(h,h'))^2` (and `(lcm/h0)^2` in general).
* **R-LDCL-2.** Verifier witness: assert all `L` windows containing `C` carry `+1/lcm` and that exactly `L+1` entries are nonzero.

## Overall verdict

**PASS with repairs R-LDCL-1 and R-LDCL-2.** No mathematical error in Lemma Q, Proposition X, Proposition O, or the witness. The two repairs are prose precision and verifier completeness only.

## Ledger

**Question.** Is the cross-length (`|g| != |S|`) geometric / log-det obstruction of `logdet-crosslength-506.md` mathematically correct and consistent with the equal-length, near-twin and nstar6 notes, and is its verifier non-vacuous?

**Result.** Yes. The equal-length lattice denominator `h` becomes `lcm(h,h') = h h'/gcd(h,h')` (Lemma Q), giving `KL(q_S||q_g) >= (1/2)(4 lambda^2)^m/lcm^2` and the `TV`/`D_B` forms (Proposition X). For coprime lengths the denominator is `h h'`, witnessed exactly by `A^{h-1}C` vs `A^h C` with `m = 1` (Proposition O). This is an obstruction of the lattice argument only; it does not close milestone 2.

**Epistemic class.** Proved elementary bounds and an explicit witness family; finite exhaustive verifier (487338 checks); two prose/verifier repairs, no change to mathematical content.

**Assumptions.** Scope lock: exactly `epsilon = 1/20`, `lambda = 14/15`; primitive circular words of lengths `>= L`; different window laws / nonzero `D`; nstar6 support Lemma 1 cited for the `2^m` factor.

**Evidence.** Proofs in the note; `python3 -I docs/research/verify_506_logdet_crosslength.py` -> `OK (487338 checks)`; `python3 scripts/check-research-docs.py` -> passed; repairs R-LDCL-1, R-LDCL-2 applied in place.

**Failed approaches / not claimed.** Using the equal-length denominator `h` directly on cross-length pairs (false; coprime witness has minimum mass `1/(h h')`). No claim of information-theoretic inseparability, runtime, or milestone completion.

**Recommended next packet.** Combine this denominator obstruction with a cross-length structural invariant (e.g. a marginal whose mass is forced above `c/lcm`, or a pair-specific spread argument as in `near-twin-residual-506.md`) to rule out the coprime-near-twin regime; keep scope to `epsilon = 1/20`.

**Branch:** `research/506-s51-logdet-crosslength-audit-20261228`.
