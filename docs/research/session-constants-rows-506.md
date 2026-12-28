# Session-constants proof-hygiene rows (#506, exactly `epsilon = 1/20`)

Status: **research note, proof-hygiene constant extraction only; no new
mathematics; not Lean-checked.** Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2, exactly `epsilon = 1/20` only). This note does not claim
list completeness, contest resolution, lower bounds, or milestone closure.

Purpose: make explicit the constants/bounds for the session-44/45/46-related
rows of [list-completeness-map-506.md](list-completeness-map-506.md) (table
rows at lines 89, 97--99; the task labels this packet as HANDOVER P5 /
row-29 hygiene), and give an explicit bound where that map/its LO-F
dependency leaves `K_M` unquantified. Every constant below is copied or
directly computed from the cited source note; no source note is changed.

## 0. Common 5%-channel constants (used by all rows below)

From [separated-length-certificate-506.md](separated-length-certificate-506.md)
§0 and [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md)
§2: `epsilon = 1/20`, `K(a,a)=19/20`, `K(b,a)=1/60` (`b != a`),
`M(a,a)=59/56`, `M(a,b)=-1/56`, `lambda = 14/15`, `p0 = 29/300`,
`p0 + lambda^2 = 871/900`. Also `5 lambda^2 - lambda = 154/45 > 3`
(separated-length §0) and `12(Q+1)lambda^2 - lambda > 8Q+7` for `Q>=1`
(bounded-ambiguity-length §2).

## 1. Row: R0 bounded rotation ambiguity (`Q <= 6`)

Map row (list-completeness-map-506.md line 89): `R0, bounded rotation
ambiguity: D(S,s) >= 5 a_Q` for every `s` outside a subgroup of `Z_L` of
order `<= Q`, `a_Q = ceil(sqrt(A_Q L ceil(log2 L)))`, `2 <= Q <= 6`; branch
"bounded-rotation-ambiguity generator, one branch per `Q`";
`c_q = 3 x 10^8 (C_Q + 1)` (`7.13 x 10^13` at `Q=2`); source
[bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) §1, §5
(audited).

Source constants (bounded-rotation-ambiguity-506.md §0, §1, §5):

| quantity | explicit value/formula | source |
|---|---|---|
| `Q` | fixed design constant, `1 <= Q <= 6` (row uses `2..6`) | §1 |
| `R_Q` | `2^(Q^2)` | §0 |
| `C_Q` | `8 Q^2 R_Q^2 (Q + 10 + ceil(log2(128 Q^2 4^(Q^2))))` | §0 |
| `A_Q` | `16 + ceil(log2(C_Q + 1))` | §0 |
| `b` | `ceil(log2 L)` | §1 |
| `a` / `a_Q` | `ceil(sqrt(A_Q L b))` | §1 / map row |
| group size `m` | `C_Q b` additional reads per group (+ 1 anchor) | §2/§5 |
| sample budget | `n >= (C_Q + 1) L (t + b)`, `t>=3`, `delta=2^-t` | §1 |
| raw-completeness constant | `c_q = 3 x 10^8 (C_Q + 1)` (from `N*(L,L,2^-u) >= 10^-8 L(u+ln L)`, `u+b <= 3(u+ln L)`) | map line 89 + line 115 |

Concrete values (source §0 formulas; verifier `row_r0_q2`):
`Q=1: R_1=2, C_1=640, A_1=26, c_q=192,300,000,000`;
`Q=2: R_2=16, C_2=237,568, A_2=34, c_q=71,270,700,000,000 = 7.12707 x 10^13`.
(Arithmetic: `C_2 = 8*4*256*(12+ceil(log2(128*4*256))) = 8192*(12+17) = 237,568`.)
This matches the map's displayed `7.13 x 10^13` at `Q=2`.

## 2. Row: R1 separated length certificate, class (A)

Map row (list-completeness-map-506.md line 97): `R1, class (A):
D >= 2(h-L) + 5 a_h`; branch "separated length certificate"; `c_q` shown as
"about `2^20/c_B`"; source
[separated-length-certificate-506.md](separated-length-certificate-506.md)
§4 (session-45 audit).

Source constants (separated-length-certificate-506.md §0--§4):

| quantity | explicit value/formula | source |
|---|---|---|
| band | `2 <= L <= h`, `5h < 6L`, `k = h-L` | §1 |
| `b`, `b_h` | `ceil(log2 L)`, `ceil(log2 h)` | §0 |
| `a`, `a_h` | `ceil(sqrt(16 L b))`, `ceil(sqrt(16 h b_h))` | §0 |
| premise (A) | `D(S) = min_{1<=s<h} Hamming(S, rot_s S) >= 2k + 5 a_h` | §0 |
| anchor/group | one anchor + `m = 2^18 L^3` fresh reads per group | §0, §2 |
| groups / confidence | `g = t+2`, `delta=2^-t`, `t>=3` | §0, §3 |
| good-anchor / threshold error | `eta = 2^(-32 b)`, `4L eta <= 1/64`, `eta <= 1/(16 h^2)` | §0, §2 |
| reciprocal rounding | `|z-1/h| <= 1/(8 h^2)` on good event => round(`m/M`) returns `h` | §3 |
| majority failure | `2^g (1/16)^(g/2) <= 2^(-g) = delta/4` | §3 |
| guard | `(m+1) g <= n1`, `n1=floor(n/2)` | §4 |
| full-length small-sample branch | needs `n >= 32 L (t+2+b)` on `h=L`, (A) | §4 |
| near-full second block | needs `n2 >= 97 h (t+2+b_h)` and generator's own guard | §4 |
| explicit sufficient `C_1` (`B=L`) | `C_1 = 64` suffices since `t+2+b <= 2(t+b)` for `t>=3,b>=1` | derived from §4 |
| explicit sufficient `C_2` (`B>L`) | `C_2 = 873,817` suffices: `n >= 2*(2^18+1)*L^3*(5/3)*t >= 2*(m+1)*g` and dominates `97*h*(t+2+b_h)` | derived from §0,§4 |

Raw-completeness conversion (as in map line 115): for `B>=h>L`, `X5(2)` gives
`N*(B,L,2^-u) >= c_B h^4 u/L`; the note's sufficient sample is
`n >= C_2 L^3 u` in the near-full band `h < 6L/5`, so
`n/N* <= C_2 L^4/(c_B h^4) <= C_2/c_B`. Using the explicit sufficient
`C_2 = 873,817` gives `c_q <= 873,817/c_B` (about `4.59 x 10^10` with
`c_B = ln 2/(684*v5)`, `v5=45472/855`). The map's `about 2^20/c_B` is a looser
order-of-magnitude placeholder (`2^20 = 1,048,576`, same order scale; the
explicit guard-derived constant is smaller).

## 3. Row: R1 bounded-ambiguity length certificate (`Q <= 6`)

Map row (list-completeness-map-506.md line 98): `R1, bounded rotation
ambiguity, Q <= 6`; branch "bounded-ambiguity length certificate, one branch
per `Q`"; `c_q` shown as "absolute"; source
[bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md)
(session-45 audit).

Source constants (bounded-ambiguity-length-certificate-506.md §0--§5):

| quantity | explicit value/formula | source |
|---|---|---|
| `Q` | fixed design constant, `1 <= Q <= 6` | §1 |
| band / parameters | `2 <= L <= h`, `5h < 6L`, `k=h-L`, `b=ceil(log2 L)`, `a=ceil(sqrt(16 L b))` | §1 |
| near-full `A_Q`, `a_h` | from PR #536 near-full generator: `a_h = ceil(sqrt(A_Q h ceil(log2 h)))` | §1 |
| premise (A) | exists subgroup `H0 <= Z_h`, `|H0|<=Q`, and `D_s(S) >= 2k + 12(Q+1)a_h` for every `s` outside `H0` | §1 |
| thresholds | `T_j = p0 L + (8j+4)a`, `T_j^- = T_j-2a`, `T_j^+ = T_j+2a`, `j=0..Q` | §2 |
| Hoeffding tail | `eta = exp(-2a^2/L) <= 2^(-32b)` | §2 |
| denominator tolerance | `e = 1/(256 L^2)`, `eta <= e` for `L>=2` | §3 |
| fresh reads per group | `m = C_Q L^3`, `C_Q = 2^28 (Q+1)^2` | §3 |
| Chebyshev union constant | `2^17 (Q+1)^2 / C_Q = 2^-11 <= 1/64` | §3/§0 |
| group failure | `<= 1/32` (anchor+frequency), by note's union bound | §4 |
| majority groups | `g = t+2`, no-strict-majority `<= 2^g (1/16)^(g/2)=2^-g <= delta/4` | §4 |
| guard (cert) | `(m+1) g <= floor(n/2)` | §5 |
| guard (generator budget) | also require conservative `n2 >= 2(C_gen+1)L(t+2+2b)` for every admissible `h` | §5 |
| explicit sufficient cert budget | `n >= 2*(C_Q L^3 + 1)(t+2) <= (10/3)(C_Q+1)L^3*t`, with `C_Q=2^28(Q+1)^2` | derived from §3,§5 |
| `Q=6` numeric | `C_6 = 13,153,337,344`; cert budget coefficient `<= 43,844,457,817` | exact from formula |

The raw-completeness constant is absolute for fixed `Q<=6` but depends on the
PR #536 generator constant `C_gen` (not restated numerically in this note).
An explicit sufficient end-to-end sample bound is therefore the certification
bound above together with the cited generator budget; to avoid importing a
non-local numeric `C_gen`, this note records the certification-side explicit
bound and the dependency: `c_q(Q)` is absolute once `C_gen(Q)` is fixed by the
cited audited PR #536 generator. This is an explicit dependency, not a closure.

## 4. Row: R1/R2 gap-elimination markers (`h < 4L/3`)

Map row (list-completeness-map-506.md line 99): `R1` and `R2` with `h < 4L/3`,
unique `<= 3`-point marker; branch "gap-elimination markers"; `c_q` shown as
"absolute (`n >= C L^3 t`, paid by `X5(2)`)"; source
[gap-elimination-markers-506.md](gap-elimination-markers-506.md) (session-46
review).

Source constants (gap-elimination-markers-506.md §1--§6):

| quantity | explicit value/formula | source |
|---|---|---|
| band | `L <= h < 4L/3`, `s_max=floor(9L/10)` | §1 |
| marker family | `r<=3`, offsets `0=d_1<...<d_r<=s_max`; `K = 4 + 16*s_max + 64*binom(s_max,2)` | §1, §3 |
| channel inverse bound | `|M(a,y)| in {59/56,1/56}`, `|X_P| <= 8` for `r<=3` | §3 |
| selection gap/test | good arm `c(P)=1`, bad `0` or `>=2/h`; pass if `11/(16L) <= z <= 5/(4L)`; radius `u=1/(16L)`, bound `R=8` | §3 |
| selection block | `m_j = ceil(2R^2/u^2) (t+j+8) = 32768 L^2 (t+j+8)` | §2, §3 |
| selection rounds | `J = ceil(log2 K) <= ceil(log2(32 L^2))` for `L>=2`; total samples `<= 32768 L^2 J (t+J+7)` | §2, §3 |
| selection failure | `<= 2^(-t-4)` | §2, §3 |
| certification block | `R=8`, `V = 90R^2+100 = 5860`, `m_cert = 2^14 V L^3 = 96,010,240 L^3`, `g_cert = t+4` | §4 |
| certification failure | `<= 2^(-2 g_cert) <= 2^(-t-4)` | §4 |
| recovery block | `R4=16`, `m_rec = 512*R4^2*L^2*(t+ceil(log2(8L))+8) = 131,072*L^2*(t+ceil(log2(8L))+8)` | §5 |
| recovery failure | `<= 2^(-t-7)` | §5 |
| total failure | `<= 2^(-t-4)+2^(-t-4)+2^(-t-7) < 2^-t`, `t>=3` | §6 |
| work | `O(L^4 t)` selection, `O(g_cert*m_cert*L)=O(L^4 t)` certification, `O(L^3(t+log L))` recovery; guarded `O(nL+L)` on passing inputs | §3--§6 |

An explicit sufficient sample-count decomposition (from the note's formulas) is
`n >= S_sel + S_cert + S_rec`, where
`S_sel = 32768 L^2 * ceil(log2 K) * (t + ceil(log2 K) + 7)`,
`S_cert = 96,010,240 L^3 (t+4)`,
`S_rec = 131,072 L^2 (t + ceil(log2(8L)) + 8)`.
Using `J <= 5+2*ceil(log2 L)` and `t>=3` gives an explicit absolute `C` with
`n >= C L^3 t` (dominated by `S_cert`): a conservative sufficient choice is
`C = 225,000,000`, since `S_cert/(L^3*t) <= 96,010,240*(1+4/3) = 224,023,893.34`
and `(S_sel + S_rec)/(L^3*t) <= 737,280` over `2 <= L <= 500`, `t>=3`
(worst at `L=2,t=3`; ratio decreases in `L` because `S_sel,S_rec` are
`O(L^2 polylog L)`). This is a derived sufficient constant, not a claimed optimum.

## 5. `K_M` bound (map/LO-F dependency)

The list-completeness-map §3.6 says "`K_M` is the membership constant of
Lemma M of [tournament-bgl-506.md](tournament-bgl-506.md), which is not
quantified there." Tournament-bgl-506.md Lemma M states: for a circular word
`g` of length `h >= L >= 2`, the test `g in C_506(L)` can be decided
deterministically and exactly in at most `K_M h^4` word operations.

Explicit bound from the Lemma M proof components (tournament-bgl-506.md §2,
lines 31--45 of that note):

- `need = 2h + h*ceil(log2 h) + 1 <= h*ceil(log2 h) + 3h + 1`.
- Rosser--Schoenfeld (cited for cost only): `theta(x)=sum_{p<=x} ln p > x/2`
  for `x>=41`, and `pi(x) < 1.26*x/ln x` for `x>1`. Therefore
  `sum_{p<=X} floor(log2 p) >= theta(X)/ln 2 - pi(X) >= X/(2*ln 2) - 1.26*X/ln X`.
- Choose `X(h) = 12*h*(ceil(log2 h) + 3) + 64`. For `h>=20000`, `ln X >= 13`
  and `X/(2*ln 2) - 1.26*X/ln X >= X*(0.7213 - 0.0970) >= 0.624*X >=
  7.488*h*(ceil(log2 h)+3) >= need`. For `2 <= h <= 20000` the note's verifier
  confirms the stronger `X <= 8(h log2 h + 2h) + 64` and at most `3h+20`
  primes [finite check, verify_506_tournament_bgl.py part C].
- Prime count: `pi(X) <= 1.26*X/ln X <= X/2 <= 6*h*(ceil(log2 h)+3)+32`
  for `h>=20000`; hence `pi(X) <= 8*h*(ceil(log2 h)+3)+32` for all `h>=2`
  (conservative, consistent with the finite check).
- Per prime: Laplacian-minor determinant on a `V-1 x V-1` matrix (`V<=h`) by
  Gaussian elimination is `<= 2*h^3 + 4*h^2` residue operations; products/factorials
  are `O(h)`. Residue values are `< X^2` and fit in `O(1)` words under the
  word-RAM model (`Theta(log(nL+2))` bits) as in the note (repair R-BG-1).
- Therefore total cost is
  `T_M(h) <= (8*h*(ceil(log2 h)+3)+32) * (2*h^3 + 5*h^2) + 10*h^3`
  word operations (conservative; finite-checked small-`h` regime is tighter).

**Quantified consequence (the one needed by the map):** the map uses `K_M`
through `nL >= K_M k B^4` and `C >= 17500 k K_M` (map §3.6, Lemma M).
The formula gives `T_M(h) <= 289*h^4` for `2 <= h <= 20,000`
(`max T_M(h)/h^4 = 288.049` in that range, at `h=16385`; verifier) and
`T_M(h)/h^4 <= max(289, 16*ceil(log2 h) + 96)` for all `2 <= h <= 200,000`
(verifier), consistent with the `16*log2(h)` leading term from the RS
bound above. Equivalently one may take the explicit (non-absolute-in-`B`)
bound `K_M(B) := T_M(B)/B^4`. The unresolved point remains: a single
absolute `K_M` independent of `B` is not supplied by this formula (it grows
like `log B`), and the word-RAM model constant `c0` enters residue-word
counting (R-BG-1). This note does not close that point; it makes the bound
explicit.

## 6. Evidence / non-claims

- Evidence: source-note extraction plus exact arithmetic in
  [verify_506_session_constants_rows.py](verify_506_session_constants_rows.py).
- Non-claims: no new theorem, no closure of any map row, no change to source
  notes, no Lean, no claim that `K_M` is absolute independent of `B`.
