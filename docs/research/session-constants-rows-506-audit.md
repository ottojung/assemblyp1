# Audit: session-44/45/46 constants rows / K_M hygiene (#506, exactly `epsilon = 1/20`)

Status: **independent audit note; PASS with repairs R-SCRA-1..R-SCRA-3 (non-blocking for the four map-row constant extractions; K_M sourcing/exposition must be repaired before relying on §5).** Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2, exactly `epsilon = 1/20` only). This audit does not claim list
completeness, contest resolution, lower bounds, or milestone closure.

Target audited (read-only): `origin/session-constants-rows-506` @
`916fc927d1aff4df214bb2872eb140b32382ad6b` ("research: explicit constants for
session 44-46 map rows (#506)", Author Otto Jung
<otto.jung@vauplace.com>, Co-authored-by Iceman Free (OpenCode)
<noreply@opencode.ai>). Two files only:
`docs/research/session-constants-rows-506.md`,
`docs/research/verify_506_session_constants_rows.py`.

## 1. Scope / claim check

The note states "proof-hygiene constant extraction only; no new mathematics;
no list completeness, contest resolution, lower bounds, or milestone closure"
and repeats "explicit dependency, not a closure" for the Q<=6
bounded-ambiguity row and "no claim that `K_M` is absolute independent of B".
No closure claim and no scope drift observed (`epsilon=1/20` only; no other
noise rates; no general lower bound / milestone-completion claim). PASS.

## 2. Verifier

Ran `python3 docs/research/verify_506_session_constants_rows.py` on the target
commit content: **ALL OK** (all printed checks passed). Non-vacuous spot
mutation: changing `C_2` expected value `237568 -> 237569` in a temp copy makes
the verifier fail (`FAIL: C2`). `python3 scripts/check-research-docs.py`
passes. PASS.

## 3. Row checks (map lines 89, 97--99)

### 3.1 R0 bounded rotation ambiguity (map line 89; bounded-rotation-ambiguity-506.md §0,§1,§5)

Source formulas match exactly: `R_Q=2^(Q^2)`, `C_Q=8 Q^2 R_Q^2 (Q + 10 +
ceil(log2(128 Q^2 4^(Q^2))))`, `A_Q=16+ceil(log2(C_Q+1))` (§0);
`b=ceil(log2 L)`, `a=a_Q=ceil(sqrt(A_Q L b))`, sample budget
`n >= (C_Q+1)L(t+b)`, `t>=3`, `delta=2^-t` (§1); one anchor + `m=C_Q*b`
fresh reads per group (§2/§5). Concrete values: `C_1=640, A_1=26,
c_q=192,300,000,000`; `C_2=237568, A_2=34`, `c_q=3*10^8*(237569)=71,270,700,000,000
=7.12707*10^13`, matching map's `7.13 x 10^13`. The `c_q` conversion is cited
to map line 89 + line 115 (`N*(L,L,2^-u) >= 10^-8 L(u+ln L)`, `u+b <= 3(u+ln L)`),
not rederived; the arithmetic is consistent. PASS.

### 3.2 R1 separated length certificate (map line 97; separated-length-certificate-506.md §0--§4)

Constants match source: `m=2^18 L^3`, `g=t+2`, `eta=2^(-32 b)`, `4L eta <= 1/64`,
`eta <= 1/(16 h^2)`, reciprocal rounding `|z-1/h| <= 1/(8 h^2)`,
majority failure `2^g (1/16)^(g/2)=2^-g=delta/4`, guard `(m+1)g <= n1` (§0,§3,§4).
Full-length branch `n >= 32 L(t+2+b)` and near-full second-block guard
`n2 >= 97 h (t+2+b_h)` match §4 ("at most 97(t+2+b_h) h^2 work units and enough
reads whenever n2 >= 97 h(t+2+b_h), as in #533").

Derived bounds are algebraically correct: `C_1=64` since `t+2+b <= 2(t+b)` for
`t>=3,b>=1`; `C_2=873,817` since `2*(2^18+1)*(t+2) <= (10/3)*(2^18+1)*t <=
873817*t` and this dominates the near-full `97*h*(t+2+b_h)` guard for
`h<6L/5` (verifier range check). Raw-completeness conversion is correct:
`N*(B,L,2^-u) >= c_B h^4 u/L` (`X5(2)`), `n <= C_2 L^3 u` gives
`n/N* <= C_2 L^4/(c_B h^4) <= C_2/c_B`; with `c_B=ln 2/(684*v5)=1.90545e-5`,
`v5=45472/855`, this is `4.586e10`. The note correctly records the map's
`about 2^20/c_B` (`2^20=1,048,576`, giving `5.50e10`) as a looser
order-of-magnitude placeholder. PASS.

### 3.3 R1 bounded-ambiguity length certificate (map line 98; bounded-ambiguity-length-certificate-506.md §0--§5)

Constants match source: `C_Q=2^28 (Q+1)^2`, `m=C_Q L^3`, thresholds
`T_j=p0 L+(8j+4)a`, `eta=exp(-2a^2/L)<=2^(-32b)`, `e=1/(256L^2)`,
Chebyshev union `2^17 (Q+1)^2/C_Q=2^-11<=1/64`, group failure `<=1/32`,
`g=t+2`, no-strict-majority `<=2^-g<=delta/4`, cert guard `(m+1)g<=floor(n/2)`,
generator-budget guard `n2 >= 2(C_gen+1)L(t+2+2b)` (§2--§5). The cert budget
`2*(C_Q L^3+1)(t+2) <= (10/3)(C_Q+1)L^3*t` is a valid sufficient upper bound
(`t+2<=5t/3` for `t>=3`; `(C_Q L^3+1) <= (C_Q+1)L^3`). `Q=6` gives
`C_6=13,153,337,344` and coefficient `43,844,457,817`.

The note correctly does **not** import a numeric `C_gen(Q)` from PR #536 and
marks the end-to-end raw-completeness constant as an explicit dependency on
the cited generator constant, not a closure. This matches the source/map
state. PASS.

### 3.4 R1/R2 gap-elimination markers (map line 99; gap-elimination-markers-506.md §1--§6)

Constants match source: `s_max=floor(9L/10)`, `K=4+16*s_max+64*binom(s_max,2)`,
`R=8`, `u=1/(16L)`, `m_j=ceil(2R^2/u^2)(t+j+8)=32768 L^2 (t+j+8)`,
`J=ceil(log2 K) <= ceil(log2(32L^2))`, selection failure `<=2^(-t-4)` (§2--§3);
`V=90R^2+100=5860`, `m_cert=2^14 V L^3=96,010,240 L^3`, `g_cert=t+4`,
cert failure `<=2^(-2 g_cert)<=2^(-t-4)` (§4); `R4=16`,
`m_rec=512*R4^2*L^2*(t+ceil(log2(8L))+8)=131,072*L^2*(t+ceil(log2(8L))+8)`,
recovery failure `<=2^(-t-7)` (§5); total `<=2^-t` (§6).

The decomposition `S_sel = 32768 L^2*J*(t+J+7)`, `S_cert = 96,010,240 L^3 (t+4)`,
`S_rec = 131,072 L^2 (t+ceil(log2(8L))+8)` is conservative: `S_rec` is exact,
`S_sel` upper-bounds the exact round sum (`t+J+7 >= t+J/2+7.5` for `J>=1`).
The `C=225,000,000` sufficient constant is supported by the verifier's finite
check (`S_cert/(L^3*t) <= 224,023,893.34`; `(S_sel+S_rec)/(L^3*t) <= 737,280`
for `2 <= L <= 500`, `t>=3`, worst at `L=2,t=3`) and is labeled as a derived
sufficient constant, not an optimum. PASS (finite-range justification is
explicitly stated).

## 4. K_M bound (note §5)

The mathematical core is conservative and the main conclusion is right:
`T_M(h) <= 289*h^4` for `2 <= h <= 20000` (max ratio 288.049 at `h=16385`,
verifier) and `<= max(289,16*ceil(log2 h)+96)*h^4` for `2 <= h <= 200000`
(verifier), so no single absolute `K_M` independent of `B` is supplied by this
formula (growth like `log B`), and the word-RAM constant `c0` enters
residue-word counting (R-BG-1 in source). This is consistent with
tournament-bgl-506.md (Lemma M states `O(h^4)` / "absolute K_M" but its cost
bound cites Rosser--Schoenfeld and is not quantified; repairs R-BG-1/R-BG-4/R-BG-5).

Repairs:

- **R-SCRA-1 (sourcing, required).** The note says "The list-completeness-map
  §3.6 says \"`K_M` is the membership constant...\"..." and later "the map uses
  `K_M` through `nL >= K_M k B^4` and `C >= 17500 k K_M` (map §3.6, Lemma M)".
  `list-completeness-map-506.md` contains no `K_M` and no `§3.6`. The actual
  source is [tournament-bgl-506.md](tournament-bgl-506.md) §2 Guard M
  (`nL < K_M k B^4` guard) and §3 Theorem TOUR2 (`C >= 16 K_M/(3 c_B)`;
  numerically `16/(3*c_B)=279,900.3`, i.e. `~17500*k*K_M` at `k=16`).
- **R-SCRA-2 (exposition, required).** The note sets analytic
  `X(h)=12*h*(ceil(log2 h)+3)+64` for the RS argument but then states "For
  2 <= h <= 20000 the note's verifier confirms the stronger
  `X <= 8(h log2 h + 2h) + 64` and at most `3h+20` primes
  [finite check, verify_506_tournament_bgl.py part C]". Part C checks the
  **actual doubling stopping-rule** `X` (much smaller; e.g. `h=20000` gives
  actual `X <= 2,606,096` while analytic `X(h)=4,320,064`) and the actual prime
  count `<=3h+20`. The note should distinguish the analytic `X(h)` used for
  `h>=20000` from the actual stopping `X` used by the finite check.
- **R-SCRA-3 (justification, required).** The per-prime coefficient
  `2*h^3+5*h^2` and overhead `+10*h^3` in `T_M(h)` are conservative note-side
  packaging. The source gives Gaussian elimination as
  `<= 2*h^3 + 4*h^2` residue operations and products/factorials as `O(h)`; it
  does not give the `+h^2`/`+10*h^3` constants. Label these as conservative
  note-side bounds (finite-checked by the verifier), not source formulas.

## 5. Verdict

**PASS with repairs R-SCRA-1..R-SCRA-3.** The four session-44/45/46 map-row
constant extractions (R0 bounded rotation ambiguity, R1 separated length
certificate, R1 bounded-ambiguity length certificate, R1/R2 gap-elimination
markers) are correctly sourced and the stated explicit constants/bounds are
arithmetically correct (verifier + spot mutation). The K_M section is
conservative and its non-absolute conclusion is correct, but it contains
sourcing/exposition defects (R-SCRA-1..R-SCRA-3) that should be repaired before
the section is cited as a sourced map/lemma constant summary.

No closure claim. No scope drift.
