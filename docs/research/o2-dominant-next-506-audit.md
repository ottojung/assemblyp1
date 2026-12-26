# Audit: `o2-dominant-next-506.md` (order-2 pair meter narrowing) — PASS with repairs

Date: 2026-12-26. Auditor: OpenCode iceman-free (packet `research/506-s51-o2dominantnextaudit-20261226`). Scope: independent audit of `origin/research/506-s51-o2dominantnext-20261226` at `75a50ba0` ("Add order-2 pair meter narrowing for dominant-run truths (#506)"), against `origin/optimal-noisy` at `e57703ea` (audit base / merge target).

## Verdict

**PASS with repairs (R-O2N-1..R-O2N-3).** The note's core mathematics (Lemma PM mean/delta/variance/margin/homopolymer identities, BAL 2-mer witness arithmetic, and the no-closure scope) is correct. The verifier passes and the mutation check fails as intended. No closure claim is made and the epsilon=1/20 scope lock is intact. The repairs are precision/wording issues; they do not affect the proved identities or the witness.

## Scope-lock check

- `epsilon = 1/20` only: yes (stated in header and §0; no other rates). **OK.**
- Primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`: inherited from the cited #506 scope lock and medium-and-dominant-runs framework; no contrary assumption introduced. **OK.**
- Target `N_A <= C N*(B,L,delta)` / worst-case word-RAM `O(nL)`: not claimed as achieved; note gives only variance/margin shape and explicitly defers the read-cost constant ("no constant is claimed here"; §4 "read-cost constant ... not derived"). **OK.**
- No closure claim for O2/E13/LC-O2/milestone 2; no other noise rates: explicit in §4 and header. **OK.**
- No leaf label changed, no merged note edited: only two new files on the target branch. **OK.**

## Merge / base check

- Target commit: `75a50ba0 Add order-2 pair meter narrowing for dominant-run truths (#506)`.
- Base: `e57703ea` = `origin/optimal-noisy` tip at audit time; `origin/optimal-noisy` is an ancestor of `75a50ba0` (fast-forward/merge-clean). **OK.**
- Files changed vs `origin/optimal-noisy`: `docs/research/o2-dominant-next-506.md`, `scripts/verify_o2_dominant_next_506.py` only. **OK.**

## Evidence run

Commands (independent reproduction in clean temp copy):

- `python3 /tmp/opencode/o2audit/verify_o2_dominant_next_506.py` -> `OK: o2-dominant-next-506 verifier passed` (A: 960 cases, B: 3360 cases, C homopolymer bound, D BAL witness, E DOM4/TWO, F mutation).
- `python3 /tmp/opencode/o2audit/verify_o2_dominant_next_506.py --mutate` -> `MUTATION FAIL: BAL is 1-mer balanced but has 2-mer delta 26` (exit 1). **OK (intended).**
- `python3 scripts/check-research-docs.py` on `origin/optimal-noisy` base and with the target files staged temporarily -> `research documentation integrity checks passed`. **OK.**

Observed BAL witness values match the note exactly: `AA delta2=+26, L''*V2=0.0336188`; `AC -26, 0.0333263`; `CA -26, 0.0333447`; `CC +26, 0.0332573`; all satisfy route-D condition; exact meter recovers `h`.

## Claim-by-claim audit

### §0 conventions
- `L'' = p*floor((L-1)/p) <= L-1`, multiple of `p`, and `L'' >= L-p >= (L+1)/2` when `p <= (L-1)/2`: algebraically correct. **OK.**
- `delta^{(2)}_{ab} = p f_{ab}(S) - n_{ab}(P) h` and `d^{(2)}_{ab}(s) = N_{ab}(s;L'')/L'' - n_{ab}(P)/p`: well-typed. **OK.**
- `W_{ab}(Y)=sum_{i=0}^{L''-1} M(a,Y_i)M(b,Y_{i+1})`, `Z^{(2)}_{ab}=W_{ab}/L''`: uses contiguous pairs over `L''+1` positions, which is within a length-`L` read since `L''+1 <= L`. **OK.**

### Lemma PM (1) mean identity
- `E[M(a,Y_i)M(b,Y_{i+1})|s] = 1[S_{s+i}=a,S_{s+i+1}=b]` by conditional independence of `Y_i,Y_{i+1}` and Lemma S(a) (`sum_y K(y|x)M(w,y)=[w==x]`, from `almost-constant-proposer-506.md`). Correct. **OK.**
- `sum_s N_{ab}(s;L'') = L'' f_{ab}(S)`: each cyclic `ab` occurrence is counted by exactly `L''` starts. Correct since `L'' <= L-1 < h`. **OK.**

### Lemma PM (2) delta identity
- `sum_s d^{(2)}_{ab}(s) = f_{ab}(S) - h*n_{ab}(P)/p = delta^{(2)}_{ab}/p`. Direct algebra. **OK.**

### Lemma PM (3) run interior
- A `P`-periodic window of `L''+1` positions gives `L''/p` complete cyclic periods of `P` because `p | L''`; hence `N_{ab}(s;L'')=(L''/p)n_{ab}(P)` and `d^{(2)}_{ab}(s)=0`. Correct. **OK.**

### Lemma PM (4) conditional variance
- `E[X_i^2|s] <= E[M(a,Y_i)^2 M(b,Y_{i+1})^2|s] <= rho^2` uses Lemma S(b): `E[M(w,Y)^2|X=w]=rho=3307/3136`, `E[M(w,Y)^2|X!=w]=59/3136=rho_off <= rho`, and conditional independence. Correct. **OK.**
- 1-dependence (`X_i` independent of `X_j` given `s` when `|i-j|>=2`) is correct (disjoint observed-position sets; positions independent given source). **OK.**
- Variance bound: `Var(sum X_i)=sum Var(X_i)+2*sum Cov(X_i,X_{i+1}) <= sum Var(X_i)+sum_{i=0}^{L''-2}(Var(X_i)+Var(X_{i+1})) <= 3*sum Var(X_i)`. Edge cases `L''=1,2` also hold. Correct. **OK.**
- Division by `(L'')^2` gives `3*rho^2/L''`. **OK.**
- Law of total variance: `Var(E[Z|s]) = Var(d^{(2)}_{ab}(s)) <= (1/h)sum_s (d^{(2)}_{ab}(s))^2 = V^{(2)}_{ab}` (variance <= second moment around 0). Correct. **OK.**

### Lemma PM (5) route P-D margin
- `p*z - n_{ab} = delta^{(2)}_{ab}/h` and `h_hat=h/(1+u)`, `|u|=p*h*|z_hat-z|/|delta^{(2)}_{ab}| <= p/(3h)`: algebraically correct. **OK.**
- `p<h/2 => |u|<1/6 => |h_hat-h| <= h*|u|/(1-|u|) <= (p/3)/(5/6)=2p/5 < p/2`. Correct. **OK.**
- `p<=h/4 => |u|<=1/12 => |h_hat-h| <= (p/3)/(11/12)=4p/11 < p/2`. Correct. **OK.**
- Rounding `w=round((h_hat-C)/p)` is the same conclusion as Lemma LM(4), given `C` known exactly. **OK**, but see R-O2N-1.

### Lemma PM (6) homopolymer / absent-pair
- For `n_{ab}(P)=0`, `d_s >= 0`, `sum_s d_s = f_{ab}(S) = delta^{(2)}_{ab}/p`, and `d_s <= min(1, f_ab/L'')`; therefore `L''*V^{(2)} <= min(L'',f_ab)*f_ab/h <= f_ab^2/h = (delta^{(2)})^2/(p^2*h) <= (delta^{(2)})^2/h <= (delta^{(2)})^2`. Correct. **OK.**
- The note states the weaker final bound `(delta^{(2)})^2/h`; the stronger `(delta^{(2)})^2/(p^2*h)` is visible in the proof. Acceptable.

### Proposition O2-DOM / BAL / PBAL
- BAL 1-mer balance: `h=5000, P=AC, p=2, f_A=f_C=2500` gives `delta_A=delta_C=0`. Correct. **OK.**
- BAL 2-mer deltas: `f_AA=f_CC=13, f_AC=f_CA=2487` (from the witness construction as checked by verifier) give `delta2_AA=26, delta2_AC=-26, delta2_CA=-26, delta2_CC=26`, summing to 0. Consistent. **OK.**
- Route P-D condition holds for all four off-share pairs (huge margin). **OK.**
- PBAL no-go for the order-2 meter is immediate from delta2=0 => mean `n_{ab}(P)/p` independent of `h`. Correctly labeled as no-go for this meter only, not a general impossibility. **OK.**
- The general paragraph "same exact-graph + winding-by-meter argument applies..." is programmatic; the note appropriately withholds a theorem-level branch claim (see R-O2N-3). **OK with repair.**

## Repairs

### R-O2N-1 (minor, precision): delta^{(2)} decomposability not stated
PM(5) gives `h_hat = delta^{(2)}_{ab}/(p*z_hat - n_{ab}(P))` and rounds using `C` "known exactly as in Lemma LM(4)", but does not state that `delta^{(2)}_{ab}` is also computable without the winding `w` for `J=1`. The needed decomposition is the 2-mer analogue of LM(4): for one run class with winding `w` and non-run count `C=h-p*w`, cyclic pair counts decompose as `f_{ab}(S)=F^{(2)}_{ab}+w*n_{ab}(P)` where `F^{(2)}_{ab}` is determined by the non-run graph/boundary phases (hence by `G_S` minus winding), so `delta^{(2)}_{ab}=p*F^{(2)}_{ab}-n_{ab}(P)*C` is winding-free. The proof is straightforward but should be stated (or explicitly imported) because PM(5) reads as a meter recipe.

*Impact:* no effect on PM(1)-(4),(6), no effect on the BAL witness (exact `h` known), no closure claim. Affects only the algorithmic "known without w" interpretation of PM(5).

### R-O2N-2 (minor, notation): stray LaTeX markers
PM(4)/(6) proofs contain LaTeX `$...$` / `$Y_i, Y_{i+1}$` / `$X_j$` fragments mixed with markdown text. Harmless but inconsistent with surrounding style.

*Impact:* none.

### R-O2N-3 (minor, wording): O2-DOM label slightly strong for general paragraph
Proposition O2-DOM is tagged "[proved from Lemma PM and the BAL witness; numerical witness values]". The witness/narrowing consequence is supported; the opening sentence "same exact-graph + winding-by-meter argument applies..." is a reduction sketch that still depends on instantiating the RM graph decomposition (including R-O2N-1) and all RM hypotheses. The note already says "No new theorem-level branch is added..." which prevents overclaiming; consider relabeling the general paragraph as [judgement/reduction sketch, given RM+decomposition] or making the decomposition explicit.

*Impact:* no closure overclaim in current text because §4 disavows a theorem-level branch; repair is defensive.

## Non-issues / confirmations

- No `axiom`/`sorry`/`admit`/closure claim introduced. The note is explicitly "not audited; not Lean-checked" and "No closure claim...".
- No new leaf label changed; no merged note edited.
- The mutation direction is meaningful (confirms the BAL 1-mer/2-mer separation, not a vacuous failure).
- The verifier computes exact conditional variance by exhaustive 4^3 enumeration for adjacent-pair covariance; this matches the PM(4) formula.
- The TWO row is properly qualified as "candidate but needs the full run-structure / multi-class bookkeeping..." and is not promoted to a branch claim.

## Recommended next packet

1. Fix R-O2N-1 by adding the explicit `J=1` 2-mer decomposition (`f_{ab}=F^{(2)}_{ab}+w*n_{ab}(P)`, `delta^{(2)}_{ab}=p*F^{(2)}_{ab}-n_{ab}(P)*C`) in PM(5) or a short lemma, mirroring Lemma LM(4)'s `F_b/C` form.
2. Fix R-O2N-2 notation and tighten R-O2N-3 label.
3. Re-run `python3 scripts/verify_o2_dominant_next_506.py` and `python3 scripts/check-research-docs.py` after edits (no semantic change expected).

## Ledger

- Question: Is `origin/research/506-s51-o2dominantnext-20261226` (`75a50ba0`) a sound, scope-locked, non-overclaiming order-2 narrowing note/verifier for the #506 P3 dominant-run gap?
- Result: PASS with repairs (R-O2N-1..R-O2N-3). Core PM identities/margins and BAL witness are correct; verifier passes; mutation fails as intended; no closure/scope violation.
- Epistemic class: audit (mathematical/proof check + finite verifier reproduction). No new theorem-level closure.
- Assumptions: #506 scope lock (`epsilon=1/20` only, primitive circular singleton own-length `L`-spectrum fibre, unknown `h>=L>=2`, branching allowed, common `L`, estimator gets neither `h` nor `B`, `O(nL)` target); imports audited medium-and-dominant-runs-506 / Lemma S,V as cited.
- Evidence: direct proof-step audit of `docs/research/o2-dominant-next-506.md`; independent run of `scripts/verify_o2_dominant_next_506.py` (OK) and `--mutate` (expected FAIL); `python3 scripts/check-research-docs.py` PASS; merge-clean fast-forward over `origin/optimal-noisy`.
- Failed approaches: none (audit packet).
- Recommended next packet: apply R-O2N-1..R-O2N-3 (delta2 decomposition/notation/O2-DOM label), then re-audit only the patched lines.
