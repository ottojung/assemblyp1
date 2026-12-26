# Explicit constants for the session-44/45/46 rows and the Lemma M guard (row 29, proof hygiene) (#506, exactly `epsilon = 1/20`)

Status: **research note, proof-hygiene constant extraction; not audited; not Lean-checked.** 2026-12-26, written against `origin/optimal-noisy` at `7e79ee4f` (handed over as "row 29 / priority 5, proof hygiene": give explicit constants / quantified `K_M` where [list-completeness-map-506.md](list-completeness-map-506.md) leaves them judgemental or unquantified). It does not change any merged theorem, does not claim milestone 2, and does not change the scope lock. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. What the map left non-explicit

The map says (table §2.1, note): "The session-44/45/46 notes state their constants only as \"sufficiently large absolute\". Their raw constants are therefore [judgement], and so is the `2^20/c_B` estimate, read off `m = 2^18 L^3`, `g = t + 2` there." The three rows are:

| row | note | map `c_q` / budget | source status in map |
| --- | --- | --- | --- |
| `R1` class (A) separated length certificate | [separated-length-certificate-506.md](separated-length-certificate-506.md) | "about `2^20/c_B`" | session-45 audit |
| `R1` bounded-ambiguity length certificate | [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md) | "absolute" | session-45 audit |
| `R1`/`R2` gap-elimination markers | [gap-elimination-markers-506.md](gap-elimination-markers-506.md) | "absolute (`n >= C L^3 t`, paid by `X5(2)`)" | session-46 review |

The map also says (Proposition LC-K, §3.6): "`K_M` is the membership constant of Lemma M of [tournament-bgl-506.md](tournament-bgl-506.md), which is not quantified there"; the guard term is therefore written as `17500 k K_M` and evaluated at the placeholder `K_M = 10^9`.

This note makes those constants explicit from the cited notes' own formulas. Every arithmetic claim below is checked by [verify_506_row_constants.py](verify_506_row_constants.py) (standard library, `python3 -I`).

## 1. Common conversion

For a result proved for a true word of length `h > L` at confidence exponent `u = t >= 3` with an explicit read count `n >= N_alg(h,L,u)`, raw completeness (B2) needs `n >= c_q N*(h,L,2^-u)`. The adjacent-length lower bound `X5(2)` (composition3-promise §X5 item 2, audited) gives

`N*(B,L,2^-u) >= c_B h^4 u / L`,  `c_B = ln 2 / (684 * v5)`,  `v5 = 45472/855`,  `B >= h > L`.

Therefore a sufficient uniform constant is

`c_q <= sup_{h>L} (N_alg(h,L,u) * L / (c_B * h^4 * u))`,

and for an algorithmic budget of the form `N_alg = C_alg * L^3 * u` this is `c_q <= C_alg / c_B` (since `h >= L+1`). For budgets that do not depend on `h` except through the `h > L` branch this is the right uniform bound. The note below records the explicit `C_alg` and the resulting `c_q`.

## 2. Separated length certificate (session-44/45 row)

Source: [separated-length-certificate-506.md](separated-length-certificate-506.md) §§0,3,4 (independently audited session-45; finite verifier present in that note).

The certificate uses `m = 2^18 L^3` extra reads per group and `g = t+2 = u+2` groups, with one anchor read per group. Guard (G) is `(m+1)g <= n1`, `n1 = floor(n/2)`, so it is enough that

`n >= 2*(m+1)*g = 2*(2^18 * L^3 + 1) * (u+2)`.

Using `u+2 <= (5/3)u` (`u>=3`) and `2^18*L^3 + 1 <= (2^18 + 1/8)*L^3` (`L>=2`),

`2*(m+1)*g <= 2*(2^18 + 1/8)*(5/3) * L^3 * u = 873813.75 * L^3 * u <= 873814 * L^3 * u`.

The second-block guard is dominated: it needs `n2 >= 97*h_hat*(u+2+b_{h_hat})` for valid `h_hat < 2L`, `b_{h_hat} <= 2b <= 2L`, while (G) gives `n2 >= (2^18*L^3+1)*(u+2) >= 194*L*(u+2+2L) >= 97*h_hat*(u+2+b_{h_hat})` for `L>=2` (verifier [A]).

Therefore the algorithmic B>L budget is explicit:

`n >= 873814 * L^3 * u`  suffices for (G) and the second-block guard (hence for the note's estimator on (A), by the note's §4).

Raw-completeness constant (R1, class (A), `h > L`): with `N* >= c_B h^4 u/L`,

`c_q <= 873814 * L^4 / (c_B * h^4) <= 873814 / c_B < 4.586 x 10^10`.

This replaces the map's "about `2^20/c_B`" (which is `1048576/c_B`): the exact ceiling from the same `m,g` is `873814/c_B` (tighter). Either is a sufficient absolute constant; `873814/c_B` is the one forced by the note's written guard.

## 3. Bounded-ambiguity length certificate (session-44/45 row)

Source: [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md) §§3-5 (independently audited session-45; finite verifier present in that note). Fix algorithm-design constant `1 <= Q <= 6`.

The certification uses `m = C_Q L^3`, `C_Q = 2^28 (Q+1)^2`, `g = u+2`, guard `(m+1)g <= floor(n/2)`. The same algebra gives

`n >= 2*(C_Q + 1/8)*(5/3) * L^3 * u`  suffices for the certification guard.

Explicitly:

| `Q` | `C_Q = 2^28 (Q+1)^2` | certification `C_alg(Q)` (`n >= C_alg(Q) L^3 u`) | `c_q(Q) <= C_alg(Q)/c_B` |
| --- | --- | --- | --- |
| 1 | 1073741824 | 3579139414 | 1.879e14 |
| 2 | 2415919104 | 8053063681 | 4.226e14 |
| 3 | 4294967296 | 14316557654 | 7.514e14 |
| 4 | 6710886400 | 22369621334 | 1.174e15 |
| 5 | 9663676416 | 32212254721 | 1.691e15 |
| 6 | 13153337344 | 43844457814 | 2.301e15 |

(Values are ceilings; verifier [B] checks the exact integer/rational inequalities and the decimal bounds.)

The note also requires the second-block generator guard `n2 >= 2(C_gen+1)L(t+2+2b)` for every admissible `h_hat` (explicitly stated as dominated by `C_2(Q)L^3 t` in §5 of the source note). Since `t+2+2b <= t+2+2L <= t*(L+2)` for `t>=3`, that guard is `<= 2(C_gen+1)*L^2*(L+2)*t <= 4(C_gen+1)*L^3*t` for `L>=2`, which is below the certification constant whenever `C_gen` is below the PR-#536 generator constant used by that note (the source note's §5 asserts this domination). This note does not re-derive `C_gen`; it makes the certification-side constant explicit and preserves the source note's domination claim as [judgement, cited].

## 4. Gap-elimination markers (session-46 row)

Source: [gap-elimination-markers-506.md](gap-elimination-markers-506.md) §§2-6 (independently reviewed session-46; finite verifier present in that note).

The sample budget components (all disjoint fresh reads) are:

- selection: `S_sel = 32768 * L^2 * sum_{j=0}^{J-1} (t+j+8)`, `J = ceil(log2 K) <= 2*log2(L)+6`, `K <= 33*L^2`;
- certification: `S_cert = (t+4) * 2^14 * V * L^3`, `V = 90*R^2+100 = 5860`, `R=8`;
- reconstruction: `S_rec = 131072 * L^2 * (t + ceil(log2(8L)) + 8)`.

For `L>=2`, `t=u>=3`:

- `S_cert = 96010240 * (u+4) * L^3 <= 224023894 * L^3 * u` (since `(u+4)/u <= 7/3`);
- `S_rec <= 349526 * L^3 * u` (since `(u + 11 + ceil(log2 L)) / (L*u) <= 8/3`);
- `S_sel <= 1496406 * L^3 * u` (using `J <= 3L` for the `J*u` term and `J*(J+15)/2 <= 128*L` for the second term; note `sum_{j=0}^{J-1}(t+j+8)=J*u + J*(J+15)/2`). Verifier [C] checks both inequalities by direct computation for `L=2..20000`. For all `L>=2` they also follow analytically: `J <= 2*log2(L)+6`, `log2(L) <= 2*sqrt(L)`, hence `J*(J+15)/2 <= (4*sqrt(L)+6)(4*sqrt(L)+21)/2 = 8*L + 54*sqrt(L) + 63 <= 128*L`; and `J <= 3L` holds by direct check for `L=2..5` and by `2*log2(L)+6 <= 3L` for `L>=6`.

Therefore a safe explicit total sample budget is

`n >= 225869826 * L^3 * u`  (covers selection + certification + reconstruction, `L>=2, u>=3`).

Raw-completeness constant for the marker class (B>L): `c_q <= 225869826 / c_B < 1.186 x 10^13`.

The note's work bound is `O(nL+L)` on passing inputs because the `O(L^4 t)` selection work is paid by `nL >= g*m*L = Omega(L^4 t)`; this is the note's own accounting and is not re-proved here.

## 5. Lemma M / `K_M` (Guard M)

Source: [tournament-bgl-506.md](tournament-bgl-506.md) §2, Lemma M and Guard M (independently audited, PASS R-BG-1..R-BG-10).

Lemma M states: there is an absolute `K_M` such that the test "`g in C_506(L)`" is decidable in at most `K_M h^4` word operations (word-RAM with `Theta(log(nL+2))`-bit words, model constant `c0`; `K_M` depends on `c0`, R-BG-1). The algorithm is: (i) primitivity `O(h)`; (ii) build de Bruijn multigraph by sorting `h` windows, `O(hL log h) <= O(h^3)`; (iii) sieve primes up to `X` with stopping rule `sum_{p<=X} floor(log2 p) >= need`, `need = 2h + h*ceil(log2 h) + 1`; (iv) for each prime `p<=X` compute modulo `p` a Laplacian-minor determinant, `prod_v (deg^+(v)-1)!`, `prod_x m_x!`, and compare.

Quantified bounds (from the note's own verifier/argument):

- `X <= 8*(h*log2(h) + 2*h) + 64` and `pi(X) <= 3*h + 20` for every `h = 2..20000` (checked by `verify_506_tournament_bgl.py` block [C]; the Rosser-Schoenfeld asymptotic argument in the note gives the same shape, cited here but not re-proved).
- For `h <= 20000`, the exact prime count is at most `3*h+20` and the exact `X` is at most the bound above (verifier [D] reproduces this check).
- Gaussian elimination of a `V x V` matrix mod `p` uses at most `V^3` modular multiplications and at most `V^3` modular additions/subtractions, `V <= h`; the two factorial products cost `<= 2*h` modular multiplications. The sieve is `O(X log log X)`. Thus a conservative modular-operation count is

  `N_mod(h) <= pi(X) * (2*h^3 + 2*h) + 10*X*log2(X+2) + h^3 <= 33*h^4` for `2 <= h <= 20000` by direct check (verifier [D]); the checked ratio is `<= 8*h^4` for `h >= 5`, `<= 3*h^4` for `h >= 100`, and `~2.16*h^4` at `h = 20000`. The extension to `h > 20000` is finite check to 20000 + cited asymptotic shape from tournament-bgl (Rosser-Schoenfeld), not a standalone new asymptotic proof in this note.

So one may take

`K_M <= 33 * C_word(c0)` as an explicit conservative coefficient name in the note's model (finite-checked to `h=20000`, asymptotic shape cited from tournament-bgl), where `C_word(c0)` is the constant number of word operations for one modular add/multiply on `O(1/c0)`-word residues (R-BG-1). For `h >= 100` the checked coefficient is `<= 3`.

The note does not fix `C_word(c0)`. What is quantified here (and sufficient for the map's hygiene need) is the explicit coefficient `33` (uniform, much smaller for large `h`) in front of `h^4` modular operations and the explicit prime-count / `X` bounds. In particular the placeholder `K_M = 10^9` used in the map is a very loose safe upper bound on `33*C_word(c0)` for any ordinary word-RAM model; the actual modular-operation count is `<= 8*h^4` for `h>=5` (and `<= 3*h^4` for `h>=100`, checked to `h=20000`).

This does **not** change `C_LO(k)`'s formula; it only replaces the "not quantified" status by an explicit quantified bound up to the model's fixed word-arithmetic constant.

## 6. Finite verifier

[verify_506_row_constants.py](verify_506_row_constants.py) checks:

- [A] separated-length-certificate guard algebra: `(m+1)g` bound, `(G)` implies second-block guard, and `873814/c_B` conversion.
- [B] bounded-ambiguity certification constants for `Q=1..6` and the decimal bounds in the table.
- [C] gap-marker sample budget decomposition and the `225869826` ceiling, including the `J*(J+15)/2 <= 128*L` bound (direct `L=2..20000` plus the analytic `log2(L) <= 2*sqrt(L)` bound).
- [D] Lemma M prime-count / `X` / modular-operation bound for `h=2..20000` (reproducing bgl [C] and making the `8*h^4` coefficient explicit).
- [E] sanity: `c_B` value and `X5(2)` conversion identity.

`python3 -I docs/research/verify_506_row_constants.py` prints `OK: ...`. `--mutate` makes every block fail and exits 1.

## 7. Ledger

**Question.** Give explicit constants / quantified `K_M` for the session-44/45/46 rows and row 29 where the list-completeness map leaves them judgemental or unquantified.

**Result.** Explicit algorithmic/read-conversion constants extracted from the cited notes: separated length certificate `n >= 873814 L^3 u` and `c_q <= 873814/c_B`; bounded-ambiguity length certificate `n >= 2*(2^28 (Q+1)^2 + 1/8)*(5/3) L^3 u` (`Q<=6`, table); gap-elimination markers `n >= 225869826 L^3 u` and `c_q <= 225869826/c_B`. For Lemma M, quantified `X/pi(X)` bounds reproduced and a conservative modular-operation coefficient `<= 33*h^4` (finite check to `h=20000` by verifier [D], with the `h>20000` extension labeled as finite check to 20000 + cited asymptotic shape from tournament-bgl, not a standalone new asymptotic proof; `<= 8*h^4` for `h>=5`, `<= 3*h^4` for `h>=100` in the checked range; so `K_M <= 33*C_word(c0)` as a conservative coefficient name, model-dependent only through fixed word arithmetic). The map's `K_M=10^9` placeholder is safe but loose. No theorem/leaf label changed.

**Epistemic class.** [proved, arithmetic from cited audited notes] for the guard/budget algebra and the Lemma-M counting bound; [judgement, cited] for the bounded-ambiguity generator-guard domination (source note states it, `C_gen` not re-derived here). Not an independent audit of the source notes.

**Assumptions.** Scope lock; the cited notes' statements and their audited proofs; `X5(2)` conversion as in the map; word-RAM model as in tournament-bgl.

**Evidence.** [verify_506_row_constants.py](verify_506_row_constants.py); source notes cited above.

**Failed approaches.** Not attempting to re-prove the source notes; not computing a model-free numeric `K_M` because the source proof correctly makes it depend on `C_word(c0)`.

**Recommended next packet.** If desired, replace the map's `about 2^20/c_B` / `absolute` entries by these explicit constants (proof-hygiene edit only, with audit). Separately, quantify `C_word(c0)` under the project's stated word-RAM convention to make `K_M` a single number.

**Branch / commit.** `research/506-s51-row29const-20261226` / (this commit).
