# B=L E2(L) two-mutation contest residual: min-distance certificate subclass and V2-beta obstruction (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (one proved certificate subclass + one explicit obstruction/witness); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-31, branch `research/506-s51-bl-e2-twomutation-20261231`, based on `origin/optimal-noisy`. It answers handover priority 6 (B=L log-close contest residual beyond C/R(k)) inside `E_2(L)` for the named two-mutation subclass, building on the merged one-mutation note `bl-e2-onemutation-contest-certificate-506.md` (merged on optimal-noisy) (optimal-noisy). No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2, exactly `epsilon=1/20`).

## 1. Setting (imported)

As in `bl-e2-onemutation-contest-certificate-506.md` (merged on optimal-noisy) and `bl-balanced-logclose-contest-residual-506.md` (origin/optimal-noisy) (origin/optimal-noisy): `L>=2`, `S,g in P_L` are primitive circular length-`L` words, not rotations. `mm` is Hamming distance, `rot_rho` cyclic rotation, `e_rho := mm(rot_rho g, S)`, `e_(1) <= ... <= e_(L)` the sorted alignment profile, `d(g,S)=e_(1)`, `f=(sqrt(57)+1)/30`, `ln(1/f)>=1.255`, `beta(g,S)=sum_rho f^{e_rho}`, `d_log(L)=ln(L/0.40)/1.255`, `d2_log(L)=ln((L-1)/0.115)/1.255`. The residual obstruction class is `E_2(L) := {(g,S): e_(1)<d_log(L), e_(2)<d2_log(L)}` [imported: bl-balanced-logclose-contest-residual-506.md, Proposition 2]. The standard per-read min-distance vote is `vote_S(Y;g,S)=1` if `min_rho mm(Y,rot_rho S) <= min_rho mm(Y,rot_rho g)` else `0` (ties to `S`), cost `O(L^2)` [imported: tournament-bl-sep-506.md, §1-§2].

Name the **two-mutation E2 subclass**
`E_2^2(L) := { (g,S) in E_2(L) : e_(1) = d(g,S) = 2 }`.
For `(g,S) in E_2^2(L)` fix a best alignment `rho0` with `mm(rot_{rho0} g, S)=2` and two mutation positions `p != q` with `rot_{rho0}(g)_p != S_p`, `rot_{rho0}(g)_q != S_q` and equality elsewhere (a best alignment need not be unique; the V2 bound uses any such `rho0`).

## 2. Proved min-distance certificate subclass

**Proposition (two-mutation min-distance certificate / beta-boundary obstruction).** [proved here by imported V2 + arithmetic; finite witnesses] Let `(g,S) in E_2^2(L)`, normalized to a best alignment `rho0=0`.

(a) (*Imported V2 beta bound.*) Under either truth `S` or `g`, the per-read min-distance vote error is at most `beta(g,S) = sum_rho f^{e_rho}`. [imported: tournament-bl-sep-506.md, proof of Lemma V2: the vote errs only if some rotation `theta` of the other candidate beats the true aligned frame, and `Pr[sum_{j in E_theta} X_j <= 0] <= f^{e_theta}`; union bound gives `sum_theta f^{e_theta}=beta`. The bound depends on the profile, not on the value of `e_(1)` except through `beta`.]

(b) (*Fast contest certificate, explicit subclass.*) If `beta(g,S) <= 1/2 - gamma` for some `gamma>0`, then the majority of `m` independent min-distance votes (ties to `S`) is wrong with probability at most `exp(-2*gamma^2*m)` under each hypothesis (Hoeffding, as in Lemma C). With `m >= ln(4k/delta)/(2*gamma^2)` this is at most `delta/(4k)`. The contest is `O(m L^2) = O(L^2 log(k/delta)/gamma^2)`, hence fast [proved: (a) + Hoeffding]. In particular every `(g,S) in E_2^2(L)` with `beta(g,S) < 1/2` lies in this certified subclass for `gamma=(1/2-beta(g,S))/2`.

(c) (*Explicit certified witness in E2^2, outside SEP*.*) The primitive pair
`W3: S="TGTGTGTGCG", g="TGTGTGTTTG"` (`L=10`, two mutations at positions 7,8 in the displayed alignment, not rotations)
has profile `[2,2,2,2,2,9,9,9,9,10]`, `e_(1)=2 < d_log(10)`, `e_(2)=2 < d2_log(10)`, and `beta(W3)=0.406162... in (0.405, 0.5)`. Therefore `W3 in E_2^2(10)`, it is **not** SEP*-certified (`beta>0.405`), but it **is** certified by the min-distance vote with margin `gamma = 0.5-beta(W3) = 0.093838...` (majority-vote contest, `m >= ln(4k/delta)/0.01761`). [finite computation]

(d) (*Obstruction: V2-beta certificate boundary is real inside E2^2.*) The explicit primitive pair
`W4: S="CAAAAAAAAAAAAAAAAA", g="GGAAAAAAAAAAAAAAAA"` (`L=18`, two mutations at positions 0,1 in the displayed alignment, both primitive, not rotations)
has profile `[2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]`, `e_(1)=2 < d_log(18)`, `e_(2)=2 < d2_log(18)`, and `beta(W4)=2*f^2 + 16*f^3 = 0.532808... > 1/2`. Therefore `W4 in E_2^2(18)` but the V2-beta certificate (a),(b) does **not** certify it. This is a certificate obstruction (the bound fails), not a claim that the actual min-distance vote fails. [finite computation]

*Proof.* (a) is the Lemma V2 union bound read without the separation simplification: for truth `S` and a best alignment `rho0`, `Pr[min_rho mm(Y,rot_rho g) <= min_{rho'} mm(Y,rot_{rho'} S)] <= sum_rho Pr[mm(Y,rot_rho g) <= mm(Y,rot_{rho0} S)] <= sum_rho f^{e_rho}=beta(g,S)`. The truth-`g` case is symmetric (Lemma V2 states both). (b) is Hoeffding on `m` independent Bernoulli(vote-correct) indicators with mean >= `1/2+gamma`. (c),(d) are finite checks (verifier). QED.

## 3. What this gives (and does not give)

- Gives a **proved fast contest certificate** for the explicit subclass `{(g,S) in E_2^2(L) : beta(g,S) < 1/2}` (min-distance majority vote, V2 bound) and a concrete certified witness W3 in E2^2(10) where SEP* fails but this certificate succeeds.
- Gives an **exact obstruction/witness** (W4) showing the V2-beta certificate fails inside E2^2(L); the boundary is real for two-mutation E2 pairs as well.
- Does **not** give a fast contest for all of E2^2(L), does **not** close E2(L), does **not** close `U_BL`, and does **not** prove any general lower bound or milestone 2 completion.
- The D1 one-position alignment-identification route of the one-mutation note is not directly applicable here because the best alignment leaves two mutation positions; no two-position D1 certificate is claimed.

## 4. Evidence / verifier

Verifier: [verify_506_bl_e2_twomutation_contest_certificate.py](verify_506_bl_e2_twomutation_contest_certificate.py).

Checks: [A] constants/formulas; [B] W3 is primitive/non-rotation, in E2^2(10), has the stated profile/beta and is SEP*-uncertified but beta<1/2; [C] W4 is primitive/non-rotation, in E2^2(18), has stated profile/beta and beta>1/2; [D] V2 beta-union identity sanity on random two-mutation pairs (empirical vote error <= beta bound, sanity only).

Run: `python3 -I docs/research/verify_506_bl_e2_twomutation_contest_certificate.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_e2_twomutation_contest_certificate.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- `bl-e2-onemutation-contest-certificate-506.md` (merged on optimal-noisy)
- `bl-balanced-logclose-contest-residual-506.md` (origin/optimal-noisy)
- [bl-contest-residual-506.md](bl-contest-residual-506.md)
- [tournament-bl-sep-506.md](tournament-bl-sep-506.md)
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Give one precise, checkable statement about the B=L log-close E2(L) contest residual beyond C/R(k) for the two-mutation subclass: either an exact fast contest/certificate for a named explicit subclass inside E2(L), or an exact obstruction/witness showing why that route fails.

**Result:** For the named two-mutation subclass `E_2^2(L) := {E_2(L) : e_(1)=2}`, the imported V2 union bound gives per-read min-distance vote error <= `beta(g,S)`, so the majority min-distance vote is a fast `O(L^2 log(k/delta)/gamma^2)` contest whenever `beta(g,S) <= 1/2-gamma` (proved). W3 (`TGTGTGTGCG` vs `TGTGTGTTTG`, L=10) is an explicit certified witness in E2^2(10) with beta=0.406162 (SEP* fails, beta certificate succeeds). W4 (`CAAAAAAAAAAAAAAAAA` vs `GGAAAAAAAAAAAAAAAA`, L=18) is an explicit primitive E2^2(18) obstruction witness with beta=0.532808 > 1/2, so the V2-beta certificate fails on W4 (certificate obstruction; actual vote empirical error remains small). No E2(L) closure, no U_BL closure, no lower bound.

**Epistemic class:** proved (imported V2 union bound + Hoeffding) plus finite witness computation/Monte Carlo sanity; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `L>=2`; B=L; primitive non-rotation pairs.

**Evidence:** [verify_506_bl_e2_twomutation_contest_certificate.py](verify_506_bl_e2_twomutation_contest_certificate.py) (`OK`); `--mutate` fails.

**Failed approaches:** none (small certificate/obstruction extraction, not a closure attempt). No unique-best-alignment requirement is imposed; the V2 bound uses any best alignment.

**Recommended next packet:** either (i) a two-position alignment-identification contest/certificate (conditioning on best-S alignment and voting on the two mutation coordinates) for a self-separated E2^2 subclass, or (ii) a direct per-read likelihood-ratio bound for near-constant two-mutation pairs that bypasses alignment identification.

**Branch:** `research/506-s51-bl-e2-twomutation-20261231`
**Commit:** (this commit)
