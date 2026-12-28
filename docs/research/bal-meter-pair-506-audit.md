# Audit: BAL pair-meter packet (#506 M2, epsilon=1/20)

**Target.** `origin/research/506-s51-balmeterpair-20261228` @ `e84398f4d5fa0d2ecc9ddcf8dcece399e58e74a7` ("Add exact BAL pair-meter note and finite verifier (#506 M2)").
**Audit branch.** `audit/506-s51-balmeterpair-20261228` (based on the target commit).
**Scope lock.** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): exactly `epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. No other noise rates. No milestone closure claim.

**Verdict: PASS (with one small repair applied).** No XREP-RM/M2 closure claim is supported or made. The mathematical identities checked are correct at the stated scope; the verifier passes and catches the intended mutations.

## 1. Mathematical correctness

**Model (epsilon=1/20).** `K(a|a)=19/20`, `K(b|a)=1/60` for `b!=a` on `Sigma={A,C,G,T}` is the symmetric substitution channel with total error `1/20` (3 off-diagonals * 1/60). Correct. The inverse channel `M(w,y)=59/56` (match), `-1/56` (mismatch) satisfies unbiasedness `sum_y K(y|x)M(w,y)=1[x==w]`: match case `19/20*59/56 + 3*1/60*(-1/56)=1121/1120-1/1120=1`; mismatch `1/60*59/56 + 19/20*(-1/56) + 2*1/60*(-1/56)=57/3360-57/3360=0`. Second moment `rho=E[M(w,Y)^2|X=w]=(19/20)*(59/56)^2 + 3*(1/60)*(1/56)^2=3307/3136`; off-match `E[M(w,Y)^2|X!=w]=(1/60)*(59/56)^2+(19/20)*(1/56)^2+2*(1/60)*(1/56)^2=59/3136 <= rho`. All algebraically confirmed.

**Pair-meter formula.** `m := p*floor((L-1)/p)` (largest multiple of `p` not exceeding `L-1`); `G_q(Y,c)=M(q1,Y[c])*M(q2,Y[c+1])`; `Z_q(Y)=(1/m)sum_{c=0}^{m-1}G_q(Y,c)`. This is the `r=2` specialization of Lemma PM in [bal-meter-506.md](bal-meter-506.md) and is observed/read-only (uses `Y`, fixed `M`, `p,L`; no `S,h,B`). Correct.

**Mean identity.** Conditioned on start `s`, column independence and inverse-channel unbiasedness give `E[G_q(Y,c)|S,s]=1[S[s+c,s+c+2)=q]`, hence `E[Z_q|S,s]=cnt_q(s,m)/m`; uniform `s` gives `sum_s cnt_q(s,m)=m*f_q` (each of the `f_q` cyclic occurrences lies in exactly `m` windows, since `m <= L-1 < h` under scope), so `E Z_q=f_q/h`. Correct. (The window-count identity is algebraic for any `m>=1`; the `p`-multiple choice of `m` is used for the spatial/route-D structure imported from Lemma PM, not for the mean.)

**Balanced-vs-unbalanced condition.** With `f_q=F_q+n_q*w`, `h=C+p*w`, `delta_q=p*f_q-n_q*h=p*F_q-n_q*C` (Lemma PM(3)/GI' import): balanced `delta_q==0` iff `f_q/h==n_q/p` (when `n_q>0`), equivalently `E Z_q` is winding-invariant. Unbalanced route D (`delta_q!=0`, `J=1`): `p*E Z_q-n_q=delta_q/h != 0`; for `h_hat=delta_q/(p*z_hat-n_q)`, `z=f_q/h`, `|e|<=|delta_q|/(3h^2)`, `u=p*h*e/delta_q`, `|u|<=p/(3h)`, giving `|h_hat-h|=h|u|/|1+u| <= p/(3-p/h)` = `4p/11` when `p<=h/4` and `<2p/5` when `p<h/2` (both `<p/2`). Correct. Route A (`n_q==0`, `f_q>=1`, J=1): `delta_q=p*f_q!=0`, `f_q=F_q` winding-invariant; `h_hat=f_q/z_hat`, `|v|<=1/(3h)`, `|h_hat-h|<=h/(3h-1) < 1/2` for `h>=2`. Correct.

**BAL witness.** `S=(AC)^2475 + shuffle(25*A,25*C)`, seed 50656, `h=5000`, letter counts 2500/2500 so `delta_A=delta_C=0`; pair counts `AA=13,CC=13,AC=2487,CA=2487`, `n_{AA}=n_{CC}=0,n_{AC}=n_{CA}=1`, deltas `26,26,-26,-26`. Thus letters balanced but pair `AA` (and `CC`) unbalanced route-A (`n_q==0,f_q>=1,delta_q!=0`). Matches verifier and the cited bal-meter witness. Correct as finite witness; note explicitly states it does not close XREP-RM/M2 and read count is far above budget.

## 2. Cost

Per read: compute `m` in O(1) integer arithmetic; loop `m` positions with O(1) table lookups/arithmetic (two `M` lookups, one multiply, one add) => O(m)=O(L) time, O(1) extra words (accumulator/counter/constants; bounded-word/word-RAM as in scope lock, numerator over fixed denominator 3136 fits in O(1) machine words). Over `n` reads: O(nL) total, O(1) working memory beyond current read (or O(L) if buffered), including preprocessing/output. No `h`, `B`, or graph structure stored. Consistent with (B1)/(B3)-style discipline. The note correctly does not claim this gives an XREP-RM branch or closure.

## 3. Verifier

Ran on the target commit content (audit branch base):

- `python3 -I docs/research/verify_506_bal_meter_pair.py` -> `OK: 109 checks passed (4 blocks: A B C D)`.
- `python3 -I docs/research/verify_506_bal_meter_pair.py --mutate` -> `OK: --mutate caught failures in all 4 blocks (A, B, C, D); 109 checks` (exit 1, as documented).

Non-vacuity spot checks (local copy, edited then discarded):
- changed `R=59/56` to `58/56`: FAIL (block A unbiasedness/second-moment and block B mean identities failed).
- changed BAL expected pair count `AA` 13->14: FAIL (`BAL pair counts ...`).
- changed mean-identity target `f/h` to `f/h+0.001`: FAIL (all block B mean-identity cases).

Coverage assessment: block A checks M/K table values, all 16 unbiasedness identities, and all 16 second-moment values (match/off-match) — non-vacuous. Block B checks exact mean identity by exhaustive enumeration over all starts and all length-4 reads for 5 finite cases (pure periodic, absent-balanced, route-A, route-D, absent-balanced in non-pure S), plus delta formula/ratio consistency and explicit route-A/D witness values — non-vacuous. Block C reconstructs the BAL seed-50656 witness and checks h/letter counts/deltas/pair counts/n_q/deltas/route classification and a pure-periodic sanity case — non-vacuous. Block D checks only the m formula and loop-iteration count (tautological shape check, not a runtime measurement); acceptable given the cost claim is labeled [proved] as an argument in the note.

Non-blocking verifier notes (not repaired): dead unused `exact_mean_Zq` function; block C contains a no-op `placeholder` check (`... if False else True`) that inflates the count by 1 but checks nothing; block D is a structural/shape check rather than a semantic cost proof.

## 4. Scope/claims

- No closure claim for XREP-RM or M2: stated in status, body, and ledger ("No closure of XREP-RM...", "no closure of BAL inside the c_B h^4/L budget", "no milestone-2 completion"). PASS.
- No other noise rates: only `epsilon=1/20` appears. PASS.
- No Lean/axiom/sorry: no Lean files, no axiom/sorry/admit. PASS.
- Source/citation check: Lemma RES exists in [xreprm-remaining-506.md](xreprm-remaining-506.md) (confirmed). bal-meter audit PASS is cited; see R-BMPA-1.

## 5. Docs/merge hygiene

- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.
- Relative links in the new note resolve (`bal-meter-506.md`, `xreprm-remaining-506.md`, `joint-input-linear-goal-506.md`, `verify_506_bal_meter_pair.py` all present on the target branch). The note is a research artifact under `docs/research/`; no missing required index link was identified for this small packet note (consistent with neighboring packet notes).

## Repairs applied (this audit branch)

- **R-BMPA-1 (factual citation, small).** `bal-meter-pair-506.md` cited "audit PASS with repairs R-BALM-1..R-BALM-2" for bal-meter-506; the bal-meter review ([bal-meter-506-review.md](bal-meter-506-review.md)) records only R-BALM-1 (plus a minor non-numbered note). Corrected to "audit PASS with repair R-BALM-1; see bal-meter-506-review.md". No mathematical claim changed.

## Non-blocking notes

- The note assumes `m >= 1` implicitly (`Z_q` divides by `m`); scope gives `L>=2` and the run-period context gives `p <= L-1` in intended use, so `m>=p>=1`, but the guard is not stated explicitly. Inherited from Lemma PM notation.
- Route A is stated under the J=1 decomposition setup; this is clear from context but could name J=1 inline (minor).
- The bal-meter source note's own status line still reads "not audited" on optimal-noisy despite the existing audit review; this is an ecosystem inconsistency outside this packet's files.

## Evidence

- Target note: [bal-meter-pair-506.md](bal-meter-pair-506.md)
- Target verifier: [verify_506_bal_meter_pair.py](verify_506_bal_meter_pair.py)
- Cited context: [bal-meter-506.md](bal-meter-506.md), [bal-meter-506-review.md](bal-meter-506-review.md), [xreprm-remaining-506.md](xreprm-remaining-506.md), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
- Commands: `python3 -I docs/research/verify_506_bal_meter_pair.py`; `python3 -I docs/research/verify_506_bal_meter_pair.py --mutate`; `python3 scripts/check-research-docs.py` (all PASS as recorded above).
