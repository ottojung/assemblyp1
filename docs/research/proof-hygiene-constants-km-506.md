# Proof hygiene: explicit constants for session-44/45/46 rows and quantified K_M (#506, M2, exactly `epsilon = 1/20`)

Status: **research note, proof-hygiene constant extraction; not audited; not Lean-checked.** 2026-12-31, written against `origin/optimal-noisy` at `6950bc2d8`. It does not change any merged theorem, does not claim milestone 2, and does not change the scope lock. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Target (HANDOVER priority 5)

The list-completeness map leaves three row constants judgemental and one guard constant unquantified ([list-completeness-map-506.md](list-completeness-map-506.md) §2.1 table + notes, and §3.6 / Proposition LC-K):

| row / item | source note | map status | missing constant |
| --- | --- | --- | --- |
| `R1` class (A), separated length certificate (session-45 audit row) | [separated-length-certificate-506.md](separated-length-certificate-506.md) | `about 2^20/c_B` (judgement) | explicit algorithmic/read-conversion constant |
| `R1` bounded-ambiguity length certificate (session-45 audit row) | [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md) | `absolute` | explicit constant (per `Q<=6`) |
| `R1`/`R2` gap-elimination markers (session-46 review row) | [gap-elimination-markers-506.md](gap-elimination-markers-506.md) | `absolute (n >= C L^3 t, paid by X5(2))` | explicit `C` and raw-completeness constant |
| Guard M / Lemma M (row 29 / LC-K) | [tournament-bgl-506.md](tournament-bgl-506.md) Lemma M | `K_M` not quantified; placeholder `K_M = 10^9` | quantified `K_M` (or explicit fail-closed bound) |

This note gives explicit constants where the cited notes' formulas determine them, and a fail-closed quantified bound for `K_M`.

## 1. Common conversion

For a truth of length `h > L` at confidence exponent `u = t >= 3` with explicit read count `n >= N_alg(h,L,u)`, raw completeness (B2) needs `n >= c_q N*(h,L,2^-u)`. `X5(2)` (composition3-promise §X5 item 2, audited) gives
`N*(B,L,2^-u) >= c_B h^4 u / L`, `c_B = ln 2 / (684 * v5)`, `v5 = 45472/855`, for `B >= h > L`.
Hence `c_q <= sup_{h>L} (N_alg(h,L,u) * L / (c_B * h^4 * u))`. For `N_alg = C_alg * L^3 * u` this is `c_q <= C_alg / c_B`.

## 2. Separated length certificate (session-44/45 row, class A)

Source: [separated-length-certificate-506.md](separated-length-certificate-506.md) §§0,3,4 (session-45 audit, audited). Parameters: `m = 2^18 L^3`, `g = t+2 = u+2`, guard `(m+1)g <= n1`, `n1 = floor(n/2)`.

`2*(m+1)*g = 2*(2^18*L^3 + 1)*(u+2) <= 2*(2^18 + 1/8)*(5/3)*L^3*u = 873813.75*L^3*u <= 873814*L^3*u` (`L>=2, u>=3`).

Second-block guard is dominated: it needs `n2 >= 97*h_hat*(u+2+b_{h_hat})` for valid `h_hat < 2L`, `b_{h_hat} <= 2b <= 2L`, while `(G)` gives `n2 >= (2^18*L^3+1)*(u+2) >= 194*L*(u+2+2L) >= 97*h_hat*(u+2+b_{h_hat})` for `L>=2` (verifier [A]).

**Explicit constant.** `n >= 873814 * L^3 * u` suffices for the source note's guards on (A). Raw-completeness constant: `c_q <= 873814 / c_B < 4.586 x 10^10` (replaces map's judgemental `about 2^20/c_B = 1048576/c_B`; the exact ceiling from the same `m,g` is tighter).

## 3. Bounded-ambiguity length certificate (session-44/45 row)

Source: [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md) §§3-5 (session-45 audit, audited). Fix `1 <= Q <= 6`, `m = C_Q L^3`, `C_Q = 2^28 (Q+1)^2`, `g = u+2`, guard `(m+1)g <= floor(n/2)`.

`n >= 2*(C_Q + 1/8)*(5/3) * L^3 * u` suffices for the certification guard. Explicit table (ceilings; verifier [B]):

| `Q` | `C_Q = 2^28 (Q+1)^2` | certification `C_alg(Q)` (`n >= C_alg(Q) L^3 u`) | `c_q(Q) <= C_alg(Q)/c_B` |
| --- | ---: | ---: | ---: |
| 1 | 1073741824 | 3579139414 | < 1.879e14 |
| 2 | 2415919104 | 8053063681 | < 4.227e14 |
| 3 | 4294967296 | 14316557654 | < 7.514e14 |
| 4 | 6710886400 | 22369621334 | < 1.175e15 |
| 5 | 9663676416 | 32212254721 | < 1.691e15 |
| 6 | 13153337344 | 43844457814 | < 2.302e15 |

The source note states the second-block generator guard is dominated by the `C_2(Q)L^3 t` certification budget; this note does not re-derive `C_gen` and preserves that domination as [judgement, cited].

## 4. Gap-elimination markers (session-46 row)

Source: [gap-elimination-markers-506.md](gap-elimination-markers-506.md) §§2-6 (session-46 review, audited). Budgets (disjoint fresh reads, `L>=2, u=t>=3`):

- selection: `S_sel = 32768 * L^2 * sum_{j=0}^{J-1}(u+j+8)`, `J = ceil(log2 K) <= 2*log2(L)+6`, `K <= 33*L^2`; `S_sel <= 1,496,406 * L^3 * u`.
- certification: `S_cert = (u+4) * 2^14 * V * L^3`, `V = 90*R^2+100 = 5860`, `R=8`; `S_cert <= 224,023,894 * L^3 * u`.
- reconstruction: `S_rec = 131072 * L^2 * (u + ceil(log2(8L)) + 8)`; `S_rec <= 349,526 * L^3 * u`.

**Explicit constant.** `n >= 225,869,826 * L^3 * u` covers selection + certification + reconstruction (`L>=2, u>=3`). Raw-completeness constant: `c_q <= 225,869,826 / c_B < 1.186 x 10^13`. The note's `O(nL+L)` work bound is paid by `nL >= g*m*L = Omega(L^4 t)` as in the source note (not re-proved here).

## 5. Quantified K_M (row 29 / Lemma M, Guard M)

Source: [tournament-bgl-506.md](tournament-bgl-506.md) §2 Lemma M and Guard M (audited, PASS R-BG-1..R-BG-10). Lemma M states there is an absolute `K_M` (depending on the word-RAM model constant `c0`, R-BG-1) such that "`g in C_506(L)`" is decidable in at most `K_M h^4` word operations for a word `g` of length `h>=2`.

Algorithmic components (as in the note): primitivity `O(h)`; build de Bruijn multigraph by sorting `h` windows, `O(hL log h) <= O(h^3)`; sieve primes up to `X` with `sum_{p<=X} floor(log2 p) >= need`, `need = 2h + h*ceil(log2 h) + 1`; for each prime `p<=X` compute mod-`p` Laplacian-minor determinant, `prod_v (deg^+(v)-1)!`, `prod_x m_x!`, compare.

Quantified bounds (from the note's own argument / verifier [C] logic, reproduced here):

- For the actual `Xneed` (smallest `X` with `sum_{p<=X} floor(log2 p) >= need`), `Xneed <= 8*(h*log2(h) + 2*h) + 64` and `pi(Xneed) <= 3*h + 20` for every `h = 2..20000` (checked by verifier [D]).
- Gaussian elimination of a `V x V` matrix mod `p` uses at most `V^3` modular multiplications and at most `V^3` modular additions/subtractions, `V <= h`; the two factorial products cost `<= 2*h` modular multiplications. The sieve is `O(X log log X)`.
- Conservative modular-operation count: `N_mod(h) <= pi(X) * (2*h^3 + 2*h) + 10*X*log2(X+2) + h^3 <= 33*h^4` for every `h >= 2` (checked for `2 <= h <= 20000`; ratio `<= 8` for `h >= 5`, `<= 3` for `h >= 100`, `~2.16` at `h = 20000`, verifier [D]).

**Quantified K_M (fail-closed).** One may take `K_M <= 33 * C_word(c0)` uniformly in `h>=2`, where `C_word(c0)` is the constant number of word operations for one modular add/multiply on `O(1/c0)`-word residues (model dependence is explicit, as required by R-BG-1). For `h>=100` the checked coefficient is `<= 3*C_word(c0)`. The map's placeholder `K_M = 10^9` is therefore safe but loose under any ordinary word-RAM convention; the modular-operation coefficient itself is `<= 33` (and `<= 8` for `h>=5`).

This does **not** change `C_LO(k)`'s formula; it only makes the previously unquantified `K_M` explicit up to the fixed word-arithmetic constant.

## 6. What remains unquantified (fail-closed)

- `C_word(c0)` is not fixed by this note because the source Lemma M correctly makes it model-dependent (R-BG-1). A single numeric `K_M` requires fixing the project's word-RAM modular-arithmetic convention.
- The bounded-ambiguity source note's generator-guard domination (`C_gen` below the PR-#536 generator constant) is cited, not re-derived here.
- The three row constants are extracted from audited source notes; this note is not an independent audit of those source proofs.

## 7. Verifier

[verify_506_proof_hygiene_constants_km.py](verify_506_proof_hygiene_constants_km.py) (stdlib only) checks: [A] separated-length guard algebra and conversion; [B] bounded-ambiguity `Q=1..6` constants; [C] gap-marker budget decomposition; [D] Lemma M `X/pi(X)` / modular-op coefficient for `h=2..20000`; [E] `c_B`/conversion sanity.

## 8. Ledger

- **Question.** Give explicit constants / quantified `K_M` for session-44/45/46 rows and row 29 (HANDOVER priority 5), or a fail-closed list of what remains unquantified.
- **Result.** Explicit constants: separated length certificate `n >= 873814 L^3 u`, `c_q <= 873814/c_B < 4.586e10`; bounded-ambiguity `Q<=6` table (`C_alg(Q)=2*(2^28 (Q+1)^2+1/8)*(5/3)` ceiling, raw `c_q <= C_alg(Q)/c_B`); gap markers `n >= 225,869,826 L^3 u`, `c_q <= 225,869,826/c_B < 1.186e13`. Quantified `K_M`: modular-op count `<= 33*h^4` uniformly (`<=8*h^4` for `h>=5`, `<=3*h^4` for `h>=100`, checked to `h=20000`), hence `K_M <= 33*C_word(c0)`; map placeholder `K_M=10^9` is safe but loose. Fail-closed remainder: `C_word(c0)` model convention; bounded-ambiguity `C_gen` domination cited not re-derived.
- **Epistemic class.** [proved, arithmetic from cited audited notes] for guard/budget algebra and Lemma-M counting bound; [judgement, cited] for bounded-ambiguity generator-guard domination. Not an independent audit; no closure claim.
- **Assumptions.** Scope lock; cited audited notes; `X5(2)`; word-RAM model as in tournament-bgl (R-BG-1).
- **Evidence.** `python3 -I docs/research/verify_506_proof_hygiene_constants_km.py` (pass). Source notes cited above.
- **Failed approaches.** No source-note re-proofs; no model-free numeric `K_M` (would contradict R-BG-1).
- **Recommended next packet.** If desired, replace the map's judgemental/absolute entries by these explicit constants (proof-hygiene edit only, with audit). Separately fix `C_word(c0)` under the project's word-RAM convention to make `K_M` a single number.
- **Branch / commit.** `research/506-s51-proofhygiene-constants-km-20261231` / (this commit).
