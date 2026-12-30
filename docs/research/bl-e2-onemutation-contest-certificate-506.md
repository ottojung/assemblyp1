# B=L E2(L) one-mutation contest residual: min-distance certificate subclass and alignment-ID obstruction (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (one proved certificate subclass + one explicit obstruction/witness); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-30, branch `research/506-s51-bl-logclose-e2-contest-20261230`, based on `origin/optimal-noisy`. It answers the handover priority 6 residual inside `E_2(L)` from bl-balanced-logclose-contest-residual-506.md (origin/optimal-noisy tip dbd0b9b76) for the named one-mutation subclass. No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2, exactly `epsilon=1/20`).

## 1. Setting (imported)

As in bl-balanced-logclose-contest-residual-506.md (origin/optimal-noisy tip dbd0b9b76): `L>=2`, `S,g in P_L` are primitive circular length-`L` words, not rotations. `mm` is Hamming distance, `rot_rho` cyclic rotation, `e_rho := mm(rot_rho g, S)`, `e_(1) <= ... <= e_(L)` the sorted alignment profile, `d(g,S)=e_(1)`, `f=(sqrt(57)+1)/30`, `ln(1/f)>=1.255`, `beta(g,S)=sum_rho f^{e_rho}`, `d_log(L)=ln(L/0.40)/1.255`, `d2_log(L)=ln((L-1)/0.115)/1.255`. The residual obstruction class is `E_2(L) := {(g,S): e_(1)<d_log(L), e_(2)<d2_log(L)}` [imported: bl-balanced-logclose-contest-residual-506.md, Proposition 2]. The standard per-read min-distance vote is `vote_S(Y;g,S)=1` if `min_rho mm(Y,rot_rho S) <= min_rho mm(Y,rot_rho g)` else `0` (ties to `S`), cost `O(L^2)` [imported: tournament-bl-sep-506.md, §1-§2].

Name the **one-mutation E2 subclass**
`E_2^1(L) := { (g,S) in E_2(L) : e_(1) = d(g,S) = 1 }`.
For `(g,S) in E_2^1(L)` fix the (a) best alignment `rho0` and unique mutation position `p` with `rot_{rho0}(g)_p != S_p` and equality elsewhere (unique in the pair up to the chosen best alignment; the verifier checks uniqueness in the witnesses).

## 2. Proved min-distance certificate subclass

**Proposition (one-mutation min-distance certificate / beta-boundary obstruction).** [proved here by imported V2 + arithmetic; finite witnesses] Let `(g,S) in E_2^1(L)`, normalized to `rho0=0`.

(a) (*Imported V2 beta bound.*) Under either truth `S` or `g`, the per-read min-distance vote error is at most `beta(g,S) = sum_rho f^{e_rho}`. [imported: tournament-bl-sep-506.md, proof of Lemma V2: the vote errs only if some rotation `theta` of the other candidate beats the true aligned frame, and `Pr[sum_{j in E_theta} X_j <= 0] <= f^{e_theta}`; union bound gives `sum_theta f^{e_theta}=beta`.]

(b) (*Fast contest certificate, explicit subclass.*) If `beta(g,S) <= 1/2 - gamma` for some `gamma>0`, then the majority of `m` independent min-distance votes (ties to `S`) is wrong with probability at most `exp(-2*gamma^2*m)` under each hypothesis (Hoeffding, as in Lemma C). With `m >= ln(4k/delta)/(2*gamma^2)` this is at most `delta/(4k)`. The contest is `O(m L^2) = O(L^2 log(k/delta)/gamma^2)`, hence fast [proved: (a) + Hoeffding]. In particular every `(g,S) in E_2^1(L)` with `beta(g,S) < 1/2` lies in this certified subclass for `gamma=(1/2-beta(g,S))/2`.

(c) (*Explicit certified witness in E2^1, outside SEP*.*) `W1` from [bl-balanced-logclose-contest-residual-506.md] has `L=12`, `e=(1,2,2,10,10,10,12,12,12,12,12,12)`, `beta(W1)=0.44745... in (0.405, 0.5)`, so it is in `E_2^1(12)`, is **not** SEP*-certified (`beta>0.405`), but **is** certified by the min-distance vote with margin `gamma = 0.5-beta(W1) = 0.05255...` (majority-vote contest, `m >= ln(4k/delta)/0.00552`). [finite computation]

(d) (*Obstruction: V2-beta certificate boundary is real inside E2^1.*) The explicit primitive pair
`W2: S="CCTCCCCC", g="CCACCCCC"` (`L=8`, one mutation at position 2, both primitive, not rotations)
has `e=(1,2,2,2,2,2,2,2)`, `e_(1)=1 < d_log(8)`, `e_(2)=2 < d2_log(8)`, and `beta(W2)=f+7*f^2 = 0.853547... > 1/2`. Therefore `W2 in E_2^1(8)` but the V2-beta certificate (a),(b) does **not** certify it. This is a certificate obstruction (the bound fails), not a claim that the actual min-distance vote fails. [finite computation]

*Proof.* (a) is the Lemma V2 union bound read without the separation simplification: for truth `S` and best alignment `rho0`, `Pr[min_rho mm(Y,rot_rho g) <= min_{rho'} mm(Y,rot_{rho'} S)] <= sum_rho Pr[mm(Y,rot_rho g) <= mm(Y,rot_{rho0} S)] <= sum_rho f^{e_rho}=beta(g,S)`. The truth-`g` case is the same bound with roles swapped (Lemma V2 states both). (b) is Hoeffding on `m` independent Bernoulli(vote-correct) indicators with mean >= `1/2+gamma`. (c),(d) are finite checks (verifier). QED.

## 3. Alignment-identification route (the task's hinted route): certificate and obstruction

The task suggests "one-mutation/two-close-alignment after best-alignment identification". Define the **alignment-identified single-position contest** `D1` for a normalized one-mutation pair (`e_0=1`, mutation at position `p`): on read `Y`, let `rho(Y) := argmin_{rho in Z_L} mm(Y,rot_rho(S))` (ties to smallest `rho`), and vote `S` if `Y_q == S_p`, vote `g` if `Y_q == g_p`, else abstain (half-vote), where `q=(p-rho(Y)) mod L`.

**Proposition (D1 certificate / obstruction).** [proved here + finite witnesses]

(a) (*D1 S-side certificate bound.*) Under truth `S`, `P_S(rho(Y) != phi) <= sum_{s!=0} f^{D_S(s)}` and therefore the D1 per-read error is at most
`Err_D1(S) <= sum_{s!=0} f^{D_S(s)} + 1/60 + 1/60 = sum_{s!=0} f^{D_S(s)} + 1/30`.
*Proof:* `rho(Y)!=phi` only if some `s!=0` has `mm(Y,rot_{phi+s}S) <= mm(Y,rot_phi S)`. For the pair `(rot_phi S, rot_{phi+s}S)` of distance `D_S(s)`, the V2 Chernoff/union step gives `Pr[mm(Y,rot_{phi+s}S) <= mm(Y,rot_phi S)] <= f^{D_S(s)}` (exactly the V2 calculation with `g' = rot_{phi+s}S`, `d=D_S(s)`), and union over `s!=0` gives the first inequality. Conditioned on `rho(Y)=phi`, the mutation position is read correctly for `S` with prob `0.95`, wrong with prob `1/60`, and abstained with prob `2/60`. QED.

(b) (*Certified on W1.*) For W1 (`S="GGATGCATGCAT"`), `D_S` is `[2,2,11,11,11,11,11,11,12,12,12]` on nonzero shifts, so `sum_{s!=0} f^{D_S(s)} = 0.162451...` and `Err_D1(S) <= 0.195784... < 1/2`. Thus D1 is certified on W1's S-side by this bound (and the empirical per-read error is ~3.3%; verifier Monte Carlo, sanity only).

(c) (*Obstruction on W2: alignment-ID certificate fails.*) For W2, `D_S(s)=2` for every `s!=0`, so `sum_{s!=0} f^{D_S(s)} = 7*f^2 = 0.568553...` and the D1 S-side bound is `0.601886... > 1/2`. The best-alignment identification route is therefore **not certified** by the D1 self-distance bound on W2 (the near-periodic self-rotations make the union bound vacuous). This is an obstruction to the certificate route, not to the actual contest: empirical D1/min-distance errors on W2 are ~3.1%/~8.5% (verifier Monte Carlo, sanity only).

## 4. What this gives (and does not give)

- Gives a **proved fast contest certificate** for the explicit subclass `{(g,S) in E_2^1(L) : beta(g,S) < 1/2}` (min-distance majority vote, V2 bound) and a concrete certified witness W1 in E2^1 where SEP* fails but this certificate succeeds.
- Gives an **exact obstruction/witness** (W2) showing the V2-beta certificate and the D1 alignment-ID self-distance certificate both fail inside E2^1(L); the boundary is real.
- Does **not** give a fast contest for all of E2^1(L), does **not** close E2(L), does **not** close `U_BL`, and does **not** prove any general lower bound or milestone 2 completion.
- The D1 g-side bound is not claimed here (it requires a symmetric alignment reference); the S-side bound is sufficient for the obstruction.

## 5. Evidence / verifier

Verifier: [verify_506_bl_e2_onemutation_contest_certificate.py](verify_506_bl_e2_onemutation_contest_certificate.py).

Checks: [A] constants/formulas; [B] W1 is primitive/non-rotation, in E2^1(12), has the stated profile/beta and is SEP*-uncertified but beta<1/2; [C] W2 is primitive/non-rotation, in E2^1(8), has stated profile/beta and beta>1/2; [D] D1 S-side bound arithmetic for W1 and W2 (self-distance sums); [E] V2 beta-union identity sanity on random one-mutation pairs (empirical vote error <= beta bound, sanity only); [F] D1 empirical sanity on W1/W2 (not a proof).

Run: `python3 -I docs/research/verify_506_bl_e2_onemutation_contest_certificate.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_e2_onemutation_contest_certificate.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- bl-balanced-logclose-contest-residual-506.md (origin/optimal-noisy tip dbd0b9b76)
- [bl-contest-residual-506.md](bl-contest-residual-506.md)
- [tournament-bl-sep-506.md](tournament-bl-sep-506.md)
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Give one precise, checkable statement about the B=L log-close E2(L) contest residual beyond C/R(k): either an exact fast contest/certificate for a named explicit subclass inside E2(L), or an exact obstruction/witness showing why that route fails.

**Result:** For the named one-mutation subclass `E_2^1(L) := {E_2(L) : e_(1)=1}`, the imported V2 union bound gives per-read min-distance vote error <= `beta(g,S)`, so the majority min-distance vote is a fast `O(L^2 log(k/delta)/gamma^2)` contest whenever `beta(g,S) <= 1/2-gamma` (proved). W1 is an explicit certified witness in E2^1(12) with beta=0.44745 (SEP* fails, beta certificate succeeds). W2 (`CCTCCCCC` vs `CCACCCCC`, L=8) is an explicit primitive E2^1(8) obstruction witness with beta=0.85355 and D1 self-distance sum 0.56855, so both the V2-beta certificate and the D1 alignment-ID self-distance certificate fail on W2 (certificate obstruction; actual vote empirical errors remain small). No E2(L) closure, no U_BL closure, no lower bound.

**Epistemic class:** proved (imported V2 union bound + Hoeffding + elementary D1 S-side bound) plus finite witness computation/Monte Carlo sanity; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `L>=2`; B=L; primitive non-rotation pairs.

**Evidence:** [verify_506_bl_e2_onemutation_contest_certificate.py](verify_506_bl_e2_onemutation_contest_certificate.py) (`OK`); `--mutate` fails.

**Failed approaches:** none (small certificate/obstruction extraction, not a closure attempt). The D1 bound is one-sided (S-side) by design; g-side symmetric alignment reference is not needed for the obstruction.

**Recommended next packet:** either (i) a symmetric D1 g-side bound (conditioning on best-S alignment under truth g) to turn D1 into a full two-sided contest certificate on the self-separated one-mutation subclass, or (ii) a direct per-read likelihood-ratio bound for W2-type near-constant one-mutation pairs that bypasses alignment identification.

**Branch:** `research/506-s51-bl-logclose-e2-contest-20261230`
**Commit:** (this commit)
