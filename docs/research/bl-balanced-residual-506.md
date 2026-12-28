# `B = L` balanced residual: explicit boundary after existing notes (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (boundary statement + one sufficient certificate); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-28, branch `packet-506-bl-balanced-residual-s51`, based on `origin/optimal-noisy`. It states what remains open in the `B = L` balanced case after the existing merged/audited notes, separates proved/excluded/open items, and records one explicit sufficient certificate (inequalities/parameters) that would close this residual. No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and assumptions (imported)

`L >= 2` is the read length, `B = L`, and a truth is `S in P_L = C_506(L) ∩ { |S| = L }` (primitive circular length-`L` word with singleton own-length `L`-spectrum fibre). Reads are independent uniform-start cyclic `L`-windows seen through the exact `1/20` symmetric substitution channel (`lambda = 14/15`). `N*(B,L,delta)` is the unrestricted minimax sample requirement over lengths at most `B`; `t = log2(1/delta) >= 3`; `0 < delta <= 1/8`. `k` is the fast-family size, `R(k) = 4.02/ln 2 + 42 + 6 log2 k`, and `C >= C_LO(k)` (family constant as in [list-completeness-map-506.md](list-completeness-map-506.md) / [bl-contest-residual-506.md](bl-contest-residual-506.md)).

For two length-`L` words `g, S`, `mm` is Hamming distance, `rot_rho` is cyclic rotation, `e_rho := mm(rot_rho g, S)`, `e_(1) <= ... <= e_(L)` is the sorted profile, `d(g,S)=e_(1)`, `D_w(s)=mm(w,rot_s w)`, `f=(sqrt(57)+1)/30`, `ln(1/f) >= 1.255`, `beta(g,S)=sum_{rho in Z_L} f^{e_rho}`, `d_log(L)=ln(L/0.40)/1.255`, `d2_log(L)=ln((L-1)/0.115)/1.255`, `tau_*(L)=ceil((ln(2.5L)+ln(8.7L))/1.255)`. A pair is non-SEP* when `beta(g,S) > 0.40` (no SEP* certificate `beta^ <= 0.405`). `n_a(w)` is the number of letters `a` in `w`, and `Q(S,g) := sum_{a in {A,C,G,T}} n_a(S) n_a(g)`.

**Balanced case (definition used here).** A `B=L` rival pair is *balanced* when it is an equal-composition balanced pair:

- `S, g in P_L`, not rotations of each other;
- `n_a(S) = n_a(g) = L/4` for every `a in {A,C,G,T}` (so `4 | L`).

This implies `Q(S,g)=L^2/4` and `sum_rho e_rho = L^2 - Q = 3L^2/4` (profile-sum identity). It is the balanced same-composition case highlighted in [bl-logclose-profile-506.md](bl-logclose-profile-506.md) §3. It is **not** the bal-meter pair-balance condition `delta_q = p f_q - n_q h = 0` of [bal-meter-506.md](bal-meter-506.md) / [balanced-highp-period2-506.md](balanced-highp-period2-506.md) (a different object: single-word run/pair counts).

## 1. Imported existing results used

- [bl-contest-residual-506.md](bl-contest-residual-506.md): `B=L` residual boundary; below `L_cp(C,k)` cheap phase settles; `tau_*(L)`-separated truths are SEP*-resolved; residual requires `L > L_cp(C,k)`, non-`tau_*`-separated truth, and a non-SEP* rival (`beta>0.40`), hence Lemma-S log-close obstruction.
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md), Lemma S: `beta(g,S)>0.40` implies `d(g,S) < d_log(L)` and a nonzero shift with `D_S < tau_*(L)` (and symmetrically for `g`).
- [bl-logclose-profile-506.md](bl-logclose-profile-506.md): profile-sum identity, `e_(1)<d_log(L)`, `e_(2)<d2_log(L)`, direct contrapositive (`e_(2) >= d2_log(L) => beta <= f + 0.115 < 0.40`), count bounds, polarization.
- [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md): for non-SEP* primitive pair, closest-alignment shift `delta=rho2-rho1 != 0` has `2 <= D_g(delta) <= e_(1)+e_(2) < tau_*(L)`; orbit Lipschitz/subadditivity.
- [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md): `Q >= 2L - tau_*(L)+1`; if `Q < 3L - 4tau_*(L)+4` and `u_2<L` then `m=L/gcd(L,delta)=2`; small-gcd reduction `Q+a >= 2L + R_full(D,e1)`.
- [near-twin-narrow-506.md](near-twin-narrow-506.md), Corollary 1 (imported): same-length competitors are never near-twins (`D_B >= (98/225)/h^2 > kappa L/B^3` when `|g|=|S|`).

## 2. Proved / excluded / open (balanced `B=L` case)

### Proved / excluded (imported composition + finite arithmetic)

**E1 (same-length near-twin branch excluded).** For `B=L`, no same-length rival is a near-twin (near-twin-narrow Cor. 1). Therefore the balanced `B=L` residual is entirely inside Family I (log-close / non-SEP*), not Family II.

**E2 (cheap-phase / SEP* already closed).** A balanced truth is not in the residual when `L <= L_cp(C,k)` (LO-CP) or when every rival pair is SEP* (in particular when `S` is `tau_*(L)`-separated). [imported]

**E3 (log-close necessary condition).** Any balanced non-SEP* witness has `beta>0.40`, hence $e_(1)=d(g,S) < d_{log}(L)$, $e_(2) < d2_{log}(L)$, and both words are $O(log L)$-near-periodic. [imported: Lemma S, bl-logclose-profile]

**E4 (direct contrapositive certificate).** For any non-rotation pair (so $e_(1)>=1$; balanced or not), $e_(2) >= d2_{log}(L)$ implies $\beta <= f^{e_(1)} + (L-1)f^{e_(2)} <= f + 0.115 < 0.40$, hence SEP* / not in the non-SEP* residual. (For a rotation $e_(1)=0$ the bound becomes $1+0.115$; the balanced residual context excludes rotations.) [proved by imported Lemma S argument; finite sanity in verifier]

**E5 (balanced case is high-Q: Lemma 3 does not force `delta=L/2`).** For balanced pairs, $Q=L^2/4$. The small-Q trigger of orbitnext Lemma 3 (under its hypothesis $u_2 < L$, $u_2 := e_1+2D$) is $Q < 3L - 4tau_*(L)+4$; equivalently $L^2/4 - 3L + 4tau_*(L) - 4 < 0$. This inequality is false for every $L >= 8$ (and for $L=4$ the residual is already below the relevant $L_{cp}$ regime in scope), so the trigger is unavailable here regardless of $u_2$; the conclusion is therefore safe but the hypothesis is named for citation fidelity. Also the universal floor $Q >= 2L - tau_*(L)+1$ is automatic for $L>=8$. Therefore the orbitnext `m=2` / opposite-shift forced regime does **not** apply to balanced pairs in the relevant range; the balanced case sits in the high-Q regime. [proved by elementary arithmetic; verifier [A]]

**E6 (orbit constraints still apply).** Balanced non-SEP* witnesses still satisfy $2 <= D_g(delta) <= e_(1)+e_(2) < tau_*(L)$, orbit Lipschitz $e_{rho1+k delta} <= e1 + k D_g(delta)$, and the full-reduction bound $Q+a >= 2L + R_{full}(D,e1)$ when $m>=t+1$ (orbit / orbitnext). With $Q=L^2/4$ this is $R_{full}(D,e1) <= L^2/4 + e_(1)+e_(2) - 2L$ (a necessary condition, not a closure). [imported]

**E7 (small finite balanced sanity).** For small $L$, finite checks over balanced equal-composition pairs find no non-SEP* witness in the checked range: $L=4$ exhaustive over all balanced-word pairs (24 words, all pairs); $L=8$ exhaustive over all 2520 balanced words against 40 representatives plus 5000 random balanced pairs; $L=12$ and $L=20$ sampled random balanced pairs (4000 and 2000 respectively). This is finite evidence only, not an exhaustive claim for $L>=8$. [numerical/finite; verifier [B]]

### Open

**O1 (balanced B=L non-SEP* existence).** It is open whether there exists any balanced equal-composition non-SEP* pair $(S,g)$ (equivalently $\beta(g,S)>0.40$) with $S,g\in P_L$, $n_a(S)=n_a(g)=L/4$, for some $L > L_{cp}(C,k)$.

**O2 (uniform closure of balanced residual).** It is open whether the sufficient certificate in §3 holds uniformly for all relevant $L$.

**O3 (balanced near-periodic structure).** Even under the orbit/Lipschitz constraints, no argument here excludes a balanced primitive pair whose two closest alignments are log-close while the remaining $L-2$ alignments carry total mass $3L^2/4 - e_(1)-e_(2)$ (the polarization required by $Q=L^2/4$). This is the actual balanced obstruction.

## 3. One explicit sufficient certificate (would close the balanced residual)

**Certificate BAL-BL-SEP (sufficient, explicit).** Fix $L>=4$ with $4\mid L$. The balanced `B=L` residual at length $L$ is closed if

$$
\forall S,g \in P_L \text{ not rotations},\; (n_a(S)=n_a(g)=L/4\;\;\forall a\in\{A,C,G,T\}) \implies \beta(g,S) <= 0.40.
$$

Equivalent explicit parameter forms (any one sufficient):

- **(C-beta)** $\sum_{\rho=0}^{L-1} f^{mm(rot_\rho g,S)} <= 0.40$, $f=(sqrt(57)+1)/30$.
- **(C-e2)** $e_(2)(g,S) >= d2_{log}(L)=\ln((L-1)/0.115)/1.255$ (sufficient for a non-rotation pair, so $e_(1)>=1$: then $\beta <= f^{e_(1)} + (L-1) f^{e_(2)} <= f + 0.115 < 0.40$).
- **(C-SEP*)** the deterministic SEP* computation certifies $\beta^(g,S) <= 0.405$.

**Why this closes the residual (proved by imported composition).** By bl-contest-residual Proposition (b),(c), a B=L residual member requires a non-SEP* rival with $\beta(g,S)>0.40$. Certificate BAL-BL-SEP rules out such a rival in the balanced equal-composition class; together with E1-E2 this leaves no balanced B=L residual witness at length $L$. Uniform validity for all $L > L_{cp}(C,k)$ would close the balanced B=L residual case. [proved composition; the certificate itself is open]

**Parameters to certify (explicit).** $f=(sqrt(57)+1)/30=0.28499...$; $ln(1/f)=1.25547...>=1.255$; $d_{log}(L)=ln(L/0.40)/ln(1/f)$; $d2_{log}(L)=ln((L-1)/0.115)/ln(1/f)$; $tau_*(L)=ceil((ln(2.5L)+ln(8.7L))/1.255)$; balanced composition $n_a=L/4$; $Q=L^2/4$; $sum e_rho = 3L^2/4$.

## 4. What this does not claim

- No claim that balanced non-SEP* pairs do not exist.
- No closure of Family I, the B=L residual, or milestone 2.
- No general lower bound.
- No Lean-checked statement.
- The finite checks are sanity evidence only (small $L$), not a proof of BAL-BL-SEP.

## 5. Evidence / verifier

Verifier: [verify_506_bl_balanced_residual.py](verify_506_bl_balanced_residual.py) (stdlib only, deterministic). It checks:

- [A] arithmetic: $ln(1/f)$, $d_{log}/d2_{log}/tau_*$ formulas, balanced-$Q$ identities, Lemma-3 trigger is false for relevant $L$ ($Q=L^2/4 >= 3L-4tau_*(L)+4$ for $L>=8$), and the direct contrapositive algebra ($f+0.115 < 0.40$).
- [B] finite balanced-pair sanity: exhaustive/seeded balanced equal-composition pairs for small $L$ satisfy C-e2 or C-beta (no non-SEP* balanced witness found in the checked range); also checks profile-sum $3L^2/4$.
- [C] certificate-logic check: C-e2 implies C-beta (the contrapositive implication) on sampled profiles, and a mutation ($d2_{log}$ made looser in the wrong direction / beta threshold tightened incorrectly) is caught.
- [D] imported-identity regression: $sum e_rho = L^2-Q$ and $Q=L^2/4$ for balanced pairs.

Run: `python3 -I docs/research/verify_506_bl_balanced_residual.py` prints `OK`.
Mutation: `python3 -I docs/research/verify_506_bl_balanced_residual.py --mutate` prints `MUTATION FAIL` and exits 1.

## References

- [bl-contest-residual-506.md](bl-contest-residual-506.md)
- [bl-logclose-profile-506.md](bl-logclose-profile-506.md)
- [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md)
- [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md)
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md)
- [balanced-highp-period2-506.md](balanced-highp-period2-506.md)
- [bal-meter-506.md](bal-meter-506.md)
- [list-completeness-map-506.md](list-completeness-map-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** State exactly what remains open in the B=L balanced case after existing merged notes: assumptions, excluded cases, and one explicit sufficient certificate (inequalities/parameters) that would close the residual.

**Result:** Defined the balanced B=L case as equal-composition balanced length-L pairs ($n_a(S)=n_a(g)=L/4$, $Q=L^2/4$). Excluded (imported/proved): same-length near-twin branch (E1), cheap-phase/SEP* already closed (E2), log-close necessary condition (E3), direct contrapositive (E4), small-Q m=2 trigger does not apply to balanced case (E5), orbit constraints reduce to $R_{full} <= L^2/4+a-2L$ but do not close (E6), small finite sanity (E7). Open: existence of a balanced non-SEP* pair (O1), uniform closure (O2), balanced near-periodic structure (O3). Sufficient certificate BAL-BL-SEP: $\beta(g,S)<=0.40$ (equivalently $e_(2)>=d2_{log}(L)$) for all balanced non-rotation pairs would close the balanced residual.

**Epistemic class:** composition of imported audited/proved statements + elementary arithmetic (E5) + finite sanity checks. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); $\epsilon=1/20$; $B=L>=4$, $4\mid L$; imported notes cited in §1.

**Evidence:** [verify_506_bl_balanced_residual.py](verify_506_bl_balanced_residual.py) (`OK`); `--mutate` fails.

**Failed approaches:** none (boundary/certificate extraction, not a closure attempt).

**Recommended next packet:** Attempt to prove certificate C-e2 for balanced equal-composition primitive pairs by combining the orbit Lipschitz bound with the $Q=L^2/4$ polarization ($L-2$ far alignments average $\sim L/2$), or find an explicit balanced non-SEP* witness by search.

**Branch:** `packet-506-bl-balanced-residual-s51`
**Commit:** (this commit)
