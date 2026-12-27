# Audit: `gcd=1` near-twin residual m=1 constant sharpening (#506)

**Audit target:** `origin/research/506-s51-m2neartwinbl-20261226` at `92927c359acc183170f6401b1c19e0a85e65127f` ("research: sharpen gcd=1 near-twin residual (m=1 constant)").
**Base checked:** `origin/optimal-noisy` tip `43f383a0` (merge-base with target is `ac0fa28d`, an ancestor of `origin/optimal-noisy`; the target is not rebased on current tip).
**Scope lock:** #506 milestone 2 only; exactly `epsilon=1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`; worst-case word-RAM `O(nL)` for `n>=1`. No other rates, no closure claim, no general lower bound.

## Files audited

- `docs/research/gcd1-near-twin-residual-506.md` (new)
- `docs/research/verify_506_gcd1_near_twin_residual.py` (new)

Context read: `docs/research/joint-input-linear-goal-506.md`, `docs/research/near-twin-residual-506.md`, `docs/research/uniform-near-twin-contest-506.md`, `docs/research/cross-length-near-twin-506.md`, `docs/research/gcd1-neartwin-marginal-obstruction-506.md` (already on `origin/optimal-noisy`), and related residual notes present on `origin/optimal-noisy`.

## Checks run

- `python3 -I /tmp/opencode/verify_506_gcd1_near_twin_residual.py` (extracted from 92927c35): `OK: 109348 checks passed` (exit 0).
- `python3 -I /tmp/opencode/verify_506_gcd1_near_twin_residual.py --mutate`: prints `MUTATION FAIL`, exit 1 (mutation detected as documented).
- `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed`.

## Claim-by-claim audit

1. **Scope/epistemic labels.** PASS. The note is explicitly "small exact research note (narrowing bound); not Lean-checked; no milestone 2 closure claim"; claims are labeled [proved]/[numerical]; no lower-bound or closure claim is made.
2. **Imported setup.** PASS. `lambda=14/15`, `C=3x10^14`, `C c_B=5.716x10^9`, `t=log2(1/delta)>=3`, `k<=16`, `kappa=18.08/(C c_B)`, residual class (R1)-(R3), Lemma J/GJ/K/DV/Theorem R and Lemma 3.3/Theorem A/Cor A/LC match the cited notes on `origin/optimal-noisy`.
3. **Lemma G1 (gcd=1 => kdiff=1, J={L}, N=L).** PASS. For g0=1, Lemma K gives kdiff <= g0 = 1 and p_S != p_g gives kdiff >= 1; Lemma GJ gives J subseteq {L-kdiff+1,...,L}={L} containing L, hence J={L}, d=0, N=L. The f_* identity is correct: with g0=1, lcm=h*h', D_J = p_S^(1)-p_g^(1)=c_S/h-c_g/h', so lcm*D_J = h'*c_S - h*c_g = b*c_S-a*c_g (a=h, b=h'). The Sel/N=L consequence is mathematically right (all L allowed shifts of the singleton marginal); see R2 for a notation nit.
4. **Lemma C1 (m=1 constant).** PASS with repair R1. The specialization c_{A,1}=(2*lambda^2)^1/(8*1*(1+1^2))=lambda^2/8=49/450 is correct; the resulting B^4/LC thresholds Q_{B,1}=1.4965709415684167e8 and Q_{LC,1}=9.074037164591417e11 are arithmetically correct (verifier [A],[C]). However the proof text mangles Theorem A's last-term bound: it writes `(16/3)L sqrt(2 kappa) < 0.0135 L` (spurious extra L factor) instead of the correct bound `(16/3)L sqrt(2*kappa*L/H^3) <= (16/3) sqrt(2*kappa) < 0.00043` (as in Theorem A of `uniform-near-twin-contest-506.md`). The conclusion is unaffected (the real bound is tighter), but the written step is algebraically wrong as text.
5. **Corollary C2/C3.** PASS (given C1). Algebraic specialization of Corollary A with c_A -> c_{A,1}, N=L is correct; "if and only if" in C3 is read as "not certified by the cheap phase and this single-letter menu item" within the stated residual setup, which matches the imported Theorem R/Cor A structure.
6. **Consistency with existing optimal-noisy note.** PASS/no-conflict. `gcd1-neartwin-marginal-obstruction-506.md` (already on optimal-noisy) gives the complementary 1-marginal Gamma floor / composition-closeness obstruction for the same gcd=1 regime; the new note addresses the spread/certificate side. No contradiction. The new note could cite the existing marginal-obstruction note for cross-reference, but omission is not a correctness error.
7. **Verifier.** PASS. The script is self-contained stdlib-only, checks constants/formulas, exhaustively confirms kdiff==1/J={L}/N=L on small g0==1 primitive-pair families, and includes a mutation mode that is detected. It does not mechanize the full Theorem A/Bernstein proof; the note does not claim that it does.

## Repairs

- **R1 (proof-text algebra, required before merge).** In Lemma C1 proof, replace the mangled last-term bound `(16/3)L sqrt(2 kappa) < 0.0135 L <= 0.0017 * 8 * L * (1+beta)(1+1)` with the correct Theorem A bound: `(8/3)*nu*lambda^m*||D_J||_2 <= (16/3)*L*sqrt(2*kappa*L/H^3) <= (16/3)*sqrt(2*kappa) < 0.00043`, which is absorbed exactly as in Theorem A. Keep the final m=1 constant unchanged.
- **R2 (notation nit, optional).** Lemma G1(4) writes `Sel = {0,...,L-1}`; the uniform note defines Sel as every m-th allowed shift (shift indices, not read positions). Since J={L}, d=0 gives L allowed shifts and m=1 selects all of them, yielding `F(Y)=sum_{i=1}^{L} f_*(Y_i)`; the displayed sum is unambiguous and correct. Consider phrasing as "the L allowed shifts cover every read position once" to avoid shift-index ambiguity.

## Merge-cleanliness

**FAIL (stale base).** `git merge-base origin/optimal-noisy 92927c35 = ac0fa28d`, while `origin/optimal-noisy` tip is `43f383a0`. Diffing `origin/optimal-noisy..92927c35` shows the commit would delete files added on current optimal-noisy after ac0fa28d (`docs/research/spread-anchor-verify-component-506.md`, `docs/research/two-multirun-meter-cert-506.md`, and their verifiers) while adding the new note/verifier. The branch must be rebased/rewritten onto current `origin/optimal-noisy` before integration; as-is it is not merge-clean.

## Verdict

**PASS with repairs (content) / FAIL (merge-cleanliness).**

Mathematical content is a small, correctly scoped sharpening (m=1 constant for the forced gcd=1 single-letter marginal); no closure/lower-bound claim; verifier passes. Required before merge: fix R1 proof-text algebra and rebase onto current `origin/optimal-noisy` so the branch does not regress newer optimal-noisy notes.
