# Full-read B = L branches against genomes one letter longer: a general dominant-run collision, the ACAG second witness, the alignment verdict, and the exact (GUARD) obstruction (#506 milestone 2)

Status: **repaired research note, independently re-audited** in `full-read-bl-guard-reaudit-506.md` (`044b95f`): all nine audit findings F1-F9 resolved; the repaired Theorems 2.2-2.3, the exact ACAG concentration numbers and the finite anchor extension reproduce exactly; tag 9 remains open; weak `(GUARD)` for `L < h < 2L` is proved by [full-read-bl-guard-close-506.md](full-read-bl-guard-close-506.md) (audited, with repairs); the strong `(GUARD)` for all `h > L` was **OPEN** at that point: the proof in [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) (audited, with repairs) rests on Lemma CV, which is refuted for this read model by the kernel-checked `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` (see [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)); [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) restores, for the modified test `Psi_U'`, only the `L < |S| < 2L` part of the strong guard (Theorem SG-2L), so `h = 2L`, `h > 2L` and everything needing all `|S| > L` were open at that point. **Update 2026-12-13:** [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new note, independently audited: PASS with repairs R-1..R-3 and verifier items V-1..V-2) supplies the `h >= 2L` part for the modified test `Psi_long`, modulo its Section 2 imports at their audited scopes; with Theorem SG-2L for `L < h < 2L` this yields the strong `(GUARD)` for all `h > L`, at exactly `eps = 1/20`, for the contiguous circular uniform-start read model, with `B >= |S|` in soundness; downstream items that need more than the guard (`X10'`'s decoder/slice half) remain open; `X10'` still needs its decoder half. (The `h >= 156537` condition is conservative; the sharp integer threshold is `154568`.) Earlier status: **research note repaired after its independent audit at `4426b851`: general lemma, one imported refutation with a second witness, one settled-open verdict, and an open shared guard.** Session 49, 2026-12-12, branch `research/506-s49-blgfix-20261212`, based on `origin/research/506-s49-blguard-20261212` at `f832fb04` (the audited note) and `origin/optimal-noisy`. Repairs after the audit, in order: (1) Theorems 2.2-2.3 restated under `R >= h-9` (or the general `((h-R+g)/h) 2(g+8)` bound) with the exact range `8(g+8)^2 <= h`, the `o(sqrt L)` and `g <= sqrt(h)/3` wording fixed (`h >= 156537`), and the audit counterexamples added; (2) Theorem 3.1's spectrum step now uses the exact margin `0.25016` and Chebyshev `0.031211 <= 1/32` instead of Theorem 2.3, and its pair step the true margin `0.12523`, the non-constant `E[T|R]` (`Var <= 0.2344`) and a Bernstein exponent `>= 1.1e9`; the tag-7 verdict is stated as imported (second witness), not new; (3) the `g = 1..8` anchor extension is labelled a finite computation, not a consequence of Theorems 2.2-2.3. Exactly `epsilon = 1/20` symmetric substitution; no other noise rate is considered. No Lean, no manuscript or slide change, no merge, no GitHub post. It does **not** solve milestone 2, does not discharge `X10'`, and claims no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Sources read and used at their audited statements: [full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md) with [full-read-bl-anchor-soundness-audit-506.md](full-read-bl-anchor-soundness-audit-506.md) (the `h = L+1` anchor refutation and the wider-risk table); [composition3-promise-506.md](composition3-promise-506.md) with [composition3-audit-506.md](composition3-audit-506.md) (Definition P, Definition V, `C_506`, `N*`, `X10'`); [shared-verify-composition-506.md](shared-verify-composition-506.md) with [shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md) (the shared `VERIFY_u`, tags 0-9, the branch table); [full-read-dispatch-506.md](full-read-dispatch-506.md) with [full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md) (the Euler tag-8 branch, R1, alignment); [full-read-length-guard-506.md](full-read-length-guard-506.md) with [full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md) (the `(GUARD)` statement, the refuted guard forms, the Euler `h = 2L` refutation); [full-read-blocks-506.md](full-read-blocks-506.md) with [full-read-blocks-audit-506.md](full-read-blocks-audit-506.md) (the ACAG tag-7 branch and its constants); [alignment-promise-check-506.md](alignment-promise-check-506.md) with [alignment-promise-check-audit-506.md](alignment-promise-check-audit-506.md) (the tag-9 verifier `V`); [near-periodic-final-506.md](near-periodic-final-506.md) (tag 6); [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) (tag 11); [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) (the cyclic `9`-mer front end); [x9-word-soundness-506.md](x9-word-soundness-506.md) and [long-read-soundness-506.md](long-read-soundness-506.md) (the `U_aud'''` composition and `C = 2^4149`).

Companion finite verifier:
[`verify_506_full_read_bl_guard.py`](verify_506_full_read_bl_guard.py)
(standard library only; exact `Fraction`/integer arithmetic; no randomness; no floating point in any decision). Recorded output is in Section 7.

Labels: **proved** (argument here), **imported** (proved in an audited note named), **verified finite** (exact bounded computation, evidence only unless it is the whole content of a realisable witness), **open**, **conjecture** (labelled, unproved).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `alpha = 59/56`, `t = log2(1/delta) >= 3`, `u >= 3` an integer exponent, `L >= 2`, `h = |S|`, and `C_506 = C_506(L)` is the #506 truth class. `Dhat` is the rounded cyclic `9`-mer front-end estimate, of total `L` (every read contributes exactly `L` cyclic `9`-windows).

- **Theorem 2.3 (dominant-run length collision; proved here, repaired after the audit).** Let `h = L+g`, `g >= 1`, and let `S` be a circular word with a run of length `R >= h-9` (the general bound holds for every `R >= g`). Let `T` be `S` with `g` consecutive letters deleted from that run (`|T| = L`). For every `9`-mer `c`,
  ```
  |E[Dhat_c] - D_c(T)| <= ((h-R+g)/h) 2(g+8) <= 2(g+8)^2/h .
  ```
  If `4(g+8)^2 < h` this is `< 1/2` and the nearest-integer rounding of `E[Dhat]` is exactly `D(T)`; if `8(g+8)^2 <= h` (the exact range is `g <= sqrt(h/8) - 8`) the rounding margin is at least `1/4` and, at `n >= n0 = max(10^14, 2^27 L^2 alpha^18)`, `Pr[Dhat = D(T)] >= 1 - 1/32`. Hence every dominant-run truth with `g = o(sqrt L)` (in particular every `h = L + o(sqrt L)`) presents the cyclic-spectrum branches with the exact spectrum of a length-`L` word. This extends the audited `h = L+1` anchor mixture to `h in (L, L + o(sqrt L))`. The hypothesis `R >= h-9` is necessary: `S = A^200 C^200` (`g = 1`) and `S = A^100 C^600` (`g = 1`, with `8(g+8)^2 <= h`) violate the unrepaired statements (Section 2.3).
- **Branch verdicts at `h = L+1` (and nearby `h`), Section 3.**
  - tag 11 `ANCHOR`: **REFUTED** (imported audited note), and the spectrum mechanism extends by Theorem 2.3 to all `h = L + o(sqrt L)` dominant-run truths; the `L = 400` vote/margin side for `g = 1..8` is a separate finite computation (verified finite), not a consequence of Theorems 2.2-2.3: at `L = 400` the range `8(g+8)^2 <= 401+g` is empty and `4(g+8)^2 < 401+g` holds only for `g = 1,2`.
  - tag 8 `EULER`: **REFUTED** (imported: the same `L = 400` witness in the anchor audit; independently the doubled family at `h = 2L` in the length-guard note).
  - tag 7 `ACAG`: **REFUTED (imported; second witness)**, Section 3.3. Full `(P-sound)` was already refuted by [full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) Theorem A (audited); this note adds an independent witness. At `L = 1600`, `S = A^1001 C^200 A^200 G^200` (`h = 1601`) is in `C_506`; at `n >= max(C_0 N*(1601,1600,1/8), 24000 L(3+ln L), n0)` the ACAG branch returns the tag-7-verified `T = A^1000 C^200 A^200 G^200`, which is not a rotation of `S`, with probability `>= 15/16 > 1/8`, for every finite `C_0`. `T` is itself a balanced four-block word of the branch's home class.
  - tag 9 `ALIGN`: **OPEN**, Section 3.4. The tag check accepts the anchor witness (`D(S')` is R1), but the only spectrum-consistent candidate `S'` fails `(H)` (max `W_d = 388.4 > 40`), so the expected vote profile is flat to within a factor `2` and the audited `(P-complete)` proof gives no output bound. No witness that the decoder emits `S'` is exhibited. Exact missing step stated.
  - tag 6 `NP`: **REFUTED** for the ungated branch by the later [literal-selection analysis](near-periodic-literal-506.md) (§3). See Section 3.5 for the open literal-selection claim.
  - the untagged `k`-mer decoder: affected at word level, but it emits no certificate, so `(P-sound)` is vacuous.
  - tags 0-5: not `FULLREAD` sub-branches; their `(P-sound)` is `OPEN` in the composition, and no new verdict at `h = L+1` is claimed here.
- **(GUARD): OPEN, Section 4.** It is equivalent (strong form) to deciding `h = L` against `h > L` at `n >= C_0 N*` with error `2^-u`, uniformly over `C_506`. Fixed-order guard forms are obstructed: the cyclic `k`-spectrum guard is fooled by every dominant-run truth (Theorem 2.2 with `k` in place of 9, under `R >= h-9`; the concentration is the analogue of Theorem 2.3); the linear `k`-window guard estimates exactly `c_k(w)/h` (proved), and at `h = 2L` its population value coincides exactly with that of a length-`L` truth (exact ambiguity below); exact-match and threshold order-`L` law forms are refuted in the length-guard note. The exact missing step is an `O(nL)` statistic with uniform separation over all `4^L` length-`L` candidates at the `N*` scale. The weakest proved abstention is the slice restriction `B = L`; what it loses is the `B > L` part of `X10'`, i.e. the uniform-in-`B` target on `R0`.
- **Composition, Section 6.** `U_aud'''` and `C = 2^4149` are unchanged. `X10'` stays open; as a set of truths nothing new is covered, and the ungated forms of tags 6, 7, 8 and 11 are refuted and tag 9 remains open.

## 1. Setting, interface and the FULLREAD family

### 1.1 Read law and truth class

`S in C_506(L)` is a primitive circular DNA word of length `h >= L` whose own-length `L`-spectrum fibre is a singleton. A read is a uniform-start oriented length-`L` window `S[r..r+L-1]` (indices mod `h`), each coordinate substituted independently with probability `1/20`. `p_S` is the clean length-`L` window law, uniform over the `h` starts with multiplicity, and `q_S = K^{tensor L} p_S`. `N*(B,L,delta)` is the minimax requirement of [composition3-promise-506.md](composition3-promise-506.md) Section 1.2; its comparator knows `B` but not `h`. The audited yardstick `X5` gives `N* >= 1`, `N* >= c_B B^4 t/L` for `B > L` (`c_B = 1/52500`), and `10^-8 L(t+ln L) <= N*(L,L,delta) <= 15000 L(t+ln L)`.

### 1.2 Definition P and Definition V

As in [composition3-promise-506.md](composition3-promise-506.md) Section 3.2 (audited). A branch `q = (H_q, N_q, out_q)` in worst-case `O(nL)` word-RAM work, returning `ABSTAIN` or a `VERIFY_u`-verified `(g,C)`, is *promise-certified* with constants `C_0 >= 1`, `c_q` if

- **(P-complete)** for every `S in H_q`, every `B >= |S|`, every integer `u >= 3` and every `n >= N_q(B,L,u)` with `N_q(B,L,u) <= c_q N*(B,L,2^-u)`, `out_q` returns a verified certificate for a rotation of `S` with probability at least `1 - 2^-u`;
- **(P-sound)** for every `L >= 2`, every `B >= L`, every `S in C_506` with `|S| <= B`, every integer `u >= 3` and every `n >= C_0 N*(B,L,2^-u)`, `Pr[out_q returns a verified (g,C) with g not a rotation of S] <= 2^-u`.

`VERIFY_u` is the fixed deterministic `O(nL)` multiplexed verifier of [shared-verify-composition-506.md](shared-verify-composition-506.md) Section 2: envelope, shared core `c =` the length-`L` window multiset of `g`, then the branch's tag check. **No soundness of `VERIFY_u` is assumed.** Tags on record: `0 STRUCT`, `1 R1`, `2 R2-A`, `3 R2-B`, `4 R2-C`, `5 R2-D`, `6 NP`, `7 ACAG`, `8 EULER`, `9 ALIGN`, `11 ANCHOR` (tag 10 is the short-read tag).

### 1.3 The FULLREAD family

`FULLREAD(...)` is the `h = L` family of the schedule in [composition3-promise-506.md](composition3-promise-506.md) Section 2.2; the composition does not enumerate its sub-branches. The `B = L` branches on record that use the cyclic `9`-mer spectrum front end are: anchor (11, [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md)), Euler (8, [full-read-dispatch-506.md](full-read-dispatch-506.md)), alignment (9, [alignment-promise-check-506.md](alignment-promise-check-506.md)), blocks ACAG (7, [full-read-blocks-506.md](full-read-blocks-506.md)), near-periodic (6, its own folding front end), and the untagged `k`-mer decoder of [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md). Tags 0-5 belong to the `R1`-`R4` branches, not to `FULLREAD`, but their certificates can also carry `|g| = L`, so they are listed in Section 3.8.

## 2. The dominant-run length collision

### 2.1 Deletion mixtures

Let `h = L+g`, `g >= 1`. A read is `S` with a cyclic block of `g` consecutive positions deleted. For a start `d in Z_h` write `R_d = S \ [d, d+g)`, a circular word of length `L`. The cyclic `9`-spectrum front end (each read treated as circular) has, for every `9`-mer `c`,
```
E[Dhat_c] = (1/h) sum_{d in Z_h} D_c(R_d),
```
where `D_c` is the cyclic `9`-mer count. This is Lemma 3.1 of [full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md) (the identity `sum_y K(a,y) Mtilde(c,y) = 56 [a=c]` applied coordinatewise); it is exact for every `h`, independent of any rounding.

### 2.2 Two deletion words differ locally

**Lemma 2.1 (proved here).** *Let `S` be circular of length `h`, `g >= 1`, and let `B_1, B_2` be two cyclic blocks of `g` consecutive positions. Put `R_i = S \ B_i` (`i = 1,2`), circular words of length `L = h-g`. Then for every `k`-mer `c`, `1 <= k <= L`,*
```
|D_c(R_1) - D_c(R_2)| <= 2(g+k-1).
```

*Proof.* Rotate so the two blocks are `B_1`, `B_2`. Outside `B_1 u B_2` the two words read the same letters in the same order. More precisely, `R_1` is obtained from the common word `X = S \ (B_1 u B_2)` by inserting the `g - |B_1 cap B_2|` letters of `B_2 \ B_1` at the place of `B_1`, and `R_2` by inserting the letters of `B_1 \ B_2` at the place of `B_2`. Hence `R_1` and `R_2` differ exactly on `B_1 u B_2`, a set of at most `2g` positions (in two intervals of length at most `g` each). A length-`k` window is equal in the two words unless it meets `B_1 u B_2`; at most `2(g+k-1)` starts do. For a fixed `c`, the count difference is the sum over those starts of `(1[R_1-window = c] - 1[R_2-window = c])`, each term in `{-1,0,1}`, so its absolute value is at most the number of starts. `[]`

### 2.3 The rounding theorem (repaired after the audit at 4426b851)

**Theorem 2.2 (proved here).** *Let `h = L+g`, `g >= 1`, let `S` be circular with a run of length `R >= g`, and let `T` be `S` with `g` consecutive letters deleted from that run (`|T| = L`; all choices give the same circular word `T`). Then for every `9`-mer `c`,*
```
|E[Dhat_c] - D_c(T)| <= ((h-R+g)/h) 2(g+8).
```
*Under the dominant-run hypothesis `R >= h-9`,*
```
|E[Dhat_c] - D_c(T)| <= 2(g+8)^2/h.
```
*Under `R >= h-9`, if `4(g+8)^2 < h`, the nearest-integer rounding of `E[Dhat]` is exactly `D(T)`.*

*Proof.* Deleting a block from inside the run gives `T` (a rotation does not change the cyclic spectrum). There are `R-g+1` such starts. Every other start `d` has, by Lemma 2.1 with `k = 9` and `B_1` inside the run, `|D_c(R_d) - D_c(T)| <= 2(g+8)`. Therefore
```
|E[Dhat_c] - D_c(T)| <= (h - (R-g+1))/h * 2(g+8) <= ((h-R+g)/h) 2(g+8),
```
and if `R >= h-9` then `h - (R-g+1) <= g+8`, so
```
|E[Dhat_c] - D_c(T)| <= (g+8)/h * 2(g+8) = 2(g+8)^2/h.
```
The hypothesis `R >= g` alone gives only `h - (R-g+1) <= h`. If `4(g+8)^2 < h` the bound is `< 1/2`, and `D_c(T)` is an integer, so each coordinate rounds to it. `[]`

**The hypothesis `R >= h-9` is necessary (audit counterexamples).** Take `S = A^R C^c`, `g = 1`, and `T = A^{R-1} C^c` (delete one `A` from the `A`-run; `R >= g`). For the `9`-mer `A^9`, `E[Dhat_{A^9}] = R - (9R+8c)/h` and `D_{A^9}(T) = R-9`, so the deviation is exactly `c/h`, while `2(g+8)^2/h = 162/h`. With `(R,c) = (200,200)` (`h = 400`) the deviation is `1/2 > 81/200`. With `(R,c) = (100,600)` (`h = 700`) it is `6/7 > 81/350`, and `8(g+8)^2 = 648 <= 700`, so Theorem 2.3's range condition holds while the mixture rounds to `92` at `A^9`, not to `D_{A^9}(T) = 91`: Theorem 2.3 is false without `R >= h-9` as well. The note's own ACAG witness is a further violation of the unrepaired bound (`R = 1001`, `h = 1601`, `g = 1`: maximum deviation `0.24984 > 162/1601 = 0.10119`), but it is outside the repaired hypothesis (`R = 1001 < 1592 = h-9`), so its rounding is checked directly in Section 3.3. All three are checked exactly in the verifier.

### 2.4 Concentration

**Theorem 2.3 (proved here from Theorem 2.2).** *Let `h = L+g`, `g >= 1`, `R >= h-9`, and `8(g+8)^2 <= h` (the exact range is `g <= sqrt(h/8) - 8`; it is empty at `h = 401` and gives `g <= 6` at `h = 1601`). Then at `n >= n0(L) = max(10^14, 2^27 L^2 alpha^18)`,*
```
Pr[Dhat != D(T)] <= 1/32.
```

*Proof.* By Theorem 2.2 the distance of every coordinate of `E[Dhat]` from a half-integer is at least `1/2 - 2(g+8)^2/h >= 1/4`. Write `Dhat_c = L (1/n) sum_r T_r` with `|T_r| <= alpha^9` (`alpha = 59/56`), so `Var(Dhat_c) <= L^2 alpha^18/n` exactly as in Lemma 3.3 of [full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md) (the per-read bound does not use `h = L`). Chebyshev and a union over the `4^9 <= 2^18` types give
```
Pr[Dhat != D(T)] <= 2^18 L^2 alpha^18 / (n (1/4)^2) = 2^22 L^2 alpha^18/n <= 1/32
```
for `n >= 2^27 L^2 alpha^18`; `n0 >= 10^14` covers the display of the anchor note. `[]`

**Corollary 2.4.** For `h = L+g` with `g = o(sqrt L)` (hence `g = o(sqrt h)`, eventually inside the exact range `8(g+8)^2 <= h`), every dominant-run truth with `R >= h-9` has `Pr[Dhat = D(T)] >= 1 - 1/32` at `n >= n0`. In particular the `h = L+1` anchor mixture is the `g = 1` instance. The shorthand `g <= sqrt(h)/3` implies the range condition only for `h >= 156537` (for `h > 4608` the implication is equivalent to `h^2 - 156672 h + 21233664 >= 0`, which is negative at `h = 401`). (Proved: Theorems 2.2-2.3.)

## 3. Branch-by-branch verdicts at `h = L+1`

The mechanism of the anchor refutation is: cyclic front end + dominant run + spectral self-check. A branch is defeated if (i) the rounded spectrum is `D(T)` for a length-`L` word `T` (Theorem 2.3), (ii) the branch outputs `T`, and (iii) its tag accepts `T`. The three conditions are decided separately below.

### 3.1 Tag 11, anchor: REFUTED

Imported: Theorem 1 of [full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md), independently audited, refutes full `(P-sound)` for the tag-11 branch for every finite `C_0` at `L = 400`, `S = A^9 C^392`, with wrong output `S' = A^9 C^391` and probability `> 7/8`. The mechanism is Theorem 2.2 at `g = 1` with `R = 392`.

*Extension (verified finite; not a consequence of Theorems 2.2-2.3).* For `g >= 1`, `S_g = A^9 C^{391+g}` (`h = 400+g`), `T = A^9 C^391`. At `L = 400` the exact range `8(g+8)^2 <= 401+g` is empty and `4(g+8)^2 < 401+g` holds only for `g = 1,2`, so Theorems 2.2-2.3 cover only the rounding for `g = 1,2` and no `g` for the concentration; the extension to `g = 1..8` is an exact finite computation instead. The non-dominant deletion words have no `A^9` (a block meeting the `A`-run leaves at most `8` consecutive `A`s), so the anchor's exact-match step discards them; `T` has exactly one `A^9`; the fraction of `T` reads is `f_g = 392/(400+g)`; and the vote mean with the exact false-match weight is `E[Z] = f_g pT (14/15) - 2 W_false >= 0.499686`, which exceeds `gap/2 + 1/4 = 0.49092` (`gap = 2891/6000`; exact in the verifier). The exact mixture margins are `0.4776, 0.4552, 0.4330, 0.4109, 0.3889, 0.3670, 0.3452, 0.3235` for `g = 1..8`, with Chebyshev unions `0.00471 ... 0.01025 <= 1/32` at `n0 = 10^14` (verifier). So for `g = 1..8` the anchor outputs `T` with probability `> 7/8` at `n = max(C_0 N*, 10^14)` (Hoeffding as in the audited note; the union bound `3L e^{-n(EZ-gap/2)^2/2}` is far below `2^-40` at `10^14`). The range stops at `g = 8` because for `g >= 9` the `C`-run has length at least `399`, the `399`-mer `C^399` repeats, and `S_g` is no longer in `C_506` (verifier); the mixture still rounds to `D(T)` up to `g = 12` (max fractional distance `0.3398 < 1/2`). The uniform-in-`g` alignment claim is not made; the spectrum collision is.

### 3.2 Tag 8, Euler: REFUTED

Imported: the audit [full-read-bl-anchor-soundness-audit-506.md](full-read-bl-anchor-soundness-audit-506.md) Section 5 shows the same `L = 400` witness defeats the dispatch Euler branch: `Dhat = D(S')` w.h.p., `S'` is `R1`, and by dispatch Theorem A the unique realization of `D(S')` is `[S']`, so the tag-8 check accepts `S'` at `h = 401`. Independently, Theorem 5 of [full-read-length-guard-506.md](full-read-length-guard-506.md) refutes it at `h = 2L` with the doubled family. By Theorem 2.3 the same applies to every dominant-run `h = L + o(sqrt L)` truth with `T` R1.

### 3.3 Tag 7, ACAG blocks: REFUTED (imported; second witness)

Tag 7's full `(P-sound)` was already refuted by [full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) Theorem A (audited in [full-read-blocks-abstain-audit-506.md](full-read-blocks-abstain-audit-506.md)); [shared-verify-composition-506.md](shared-verify-composition-506.md) already records the branch as fully refuted. The theorem below is a second, independent witness, not a new verdict.

**Theorem 3.1 (second witness; proved here, with exact finite computation at `L = 1600`).** *Let `L = 1600`, `S = A^1001 C^200 A^200 G^200` (`h = 1601 = L+1`), `T = A^1000 C^200 A^200 G^200` (`|T| = L`). Then `S in C_506(1600)` and `T in H_ACAG^bal`. For every finite `C_0`, with `u = 3`, `delta = 1/8`, and*
```
n = max( ceil(C_0 N*(1601,1600,1/8)), 24000 L (3 + ln L), n0(L) ),
```
*the ACAG branch returns a tag-7-verified certificate for `T`, which is not a rotation of `S`, with probability at least `15/16 > 1/8`. Hence the tag-7 branch satisfies full `(P-sound)` for no finite `C_0`.*

*Proof.*

1. **Membership.** `S` is primitive (one `C`-run and one `G`-run, and their positions are unique intervals). All `L-1 = 1599` cyclic `(L-1)`-mers of `S` are distinct (exact check, verifier block [B]: `1601` of `1601`); hence the order-`(L-1)` de Bruijn graph is a single directed cycle and the own-length `L`-spectrum fibre is a singleton. So `S in C_506`. `T` is a balanced four-block word with every block `>= ceil(L/8) = 200`, so `T in H_ACAG^bal`.
2. **The spectrum rounds to `D(T)`.** The `1601` deletions fall into four rotation classes with multiplicities `1001, 200, 200, 200` (deleting from the four runs). The exact average `E[Dhat]` was computed coordinatewise as a `Fraction` (verifier block [E]): its maximum distance from an integer is `0.2498... < 1/2`, and its rounding is exactly `D(T)`. Hence the parse of the branch's step 1 reads `m_2 = Dhat_{C^9}+8 = 200`, `m_4 = 200`, `S_A = Dhat_{A^9}+16 = 1200`, with `S_A + m_2 + m_4 = 1600 = L` and exactly the four-block support (`A^9, C^9, G^9` and the `32` boundary windows).
3. **The pair vector rounds to `V(1000)`.** For the `14` grid lags `d_j = m_4 + x_j`, `x_j = j floor(L/16) < L - m_4`, the exact means of the branch's pair estimator (average of `Q_{d_j}(G,C)` over the four deletion classes) have maximum fractional part `0.3748... < 1/2` (verifier block [E]). Their rounding equals `V(s)` for exactly one split `s` in `[200,1000]`, namely `s = 1000`; the nearest competitor (`s = 999`) has `L1` distance `4`. So step 3 does not abstain and outputs `T`.
4. **Concentration.** The spectrum estimate is exact apart from probability `<= 1/32`: the exact margin of the mixture is `801/3202 = 0.25016 >= 1/4`, and Chebyshev over the `4^9` types at `n >= n0` gives `2^18 L^2 alpha^18/(n0 (801/3202)^2) = 2563201/82124928 = 0.031211 <= 1/32` (equivalently the imported front end's `1/32` at `n >= 14000 L(5+ln L)`). The branch's pair estimator is within its true minimum margin `401/3202 = 0.12523` of its mean apart from probability `<= 1/32` at `t = 3`: the per-read variance bound of [full-read-blocks-506.md](full-read-blocks-506.md) Section 4.4 conditions on the latent start, which is uniform over `h`, but at `h = L+1` the conditional mean `E[T|R]` is **not** constant (the read is `S` minus one letter); `Var(E[T|R]) <= 600600/2563201 = 0.23432 <= 0.2344`, so `Var(T) <= 3L alpha^4 + 0.2344`. Bernstein with range `2L alpha^2`, deviation `0.12523` and `n >= n0` gives exponent at least `1.1369... x 10^9`, so the union over the `14` lags is at most `34 e^{-1.1 x 10^9} <= 1/32`. Both thresholds are below `n`.
5. **The tag accepts.** The branch's checks (i)-(v) of [full-read-blocks-506.md](full-read-blocks-506.md) Section 5.1 hold: the parse and support (step 2), `D(T) = Dhat` (check (ii)), balance (check (iii)), the pair vector equals `V(1000)` (check (iv)) and the split is unique (check (v)). So `VERIFY_3` accepts the emitted certificate under tag 7.
6. `|T| = 1600 != 1601 = |S|`, so `T` is not a rotation of `S`. The wrong-emission probability is at least `1 - 1/32 - 1/32 = 15/16 > 1/8 = 2^-3`. `[]`

**Scope.** The verdict is imported ([full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) Theorem A); this theorem is a second witness that refutes the tag-7 branch as defined (the ACAG algorithm and its self-check at `L = 1600`). It is not an impossibility proof for other block decoders. The witness is a dominant-run truth: `A^1001` is `5h/8`. The mechanism is the same cyclic front end as the anchor, with a different self-check.

### 3.4 Tag 9, alignment: OPEN (settled as open, not proved sound)

What is proved:

- **The tag accepts the anchor witness** (imported + checked): on `S = A^9 C^392`, `Dhat = D(S')` w.h.p.; `S'` is R1; so `V` of [alignment-promise-check-506.md](alignment-promise-check-506.md) Section 2 accepts `(S', D(S'))` if the decoder emits `S'`.
- **The decoder's output is not established.** The bldecode4 decoder of [alignability-split-full-read-506.md](alignability-split-full-read-506.md) Section 2.1 indexes cyclic `k_a`-windows of one reference read, votes offsets, and takes the majority consensus.
- **New flat-profile obstruction (proved here, verified finite).** Let `T = A^9 C^{L-9}`, `k = ceil(ln L)`. For every `d != 0`, `W_d(T) >= L - 2(k+8)`; at `L = 400`, `k = 6`, the exact minimum is `372.1` and the maximum is `388.4 > L/10 = 40`. Hence `(H)` fails on the only spectrum-consistent candidate, and the expected vote at any offset `e` is `mu W_e(T) >= mu(L-2(k+8))` while at the true offset it is `mu L`; the ratio is at most `L/(L-2(k+8)) <= 2` for `L >= 4(k+8)`. The audited `(P-complete)` proof therefore has no margin on this witness.
- **Exact missing step.** A proof that the decoder outputs the unique R1 realization of the rounded spectrum on some `h = L+1` truth (which would refute tag 9), or a proof that it cannot (which would give `(P-sound)` for this witness family). The anchor witness does not supply either: by the flat-profile obstruction, the dominant-run mechanism that refutes tags 7, 8, 11 gives the alignment no offset signal.

The `B = L` slice `(P-sound)` of `V` (`C_0 = 2 x 10^12`) is imported and unaffected.

### 3.5 Tag 6, near-periodic: ungated soundness refuted

The branch folds modulo a selected period `h* | L`. The later [literal-selection analysis](near-periodic-literal-506.md) (§3), with its [independent audit](near-periodic-literal-audit-506.md), refutes full `(P-sound)` for every finite `C_0` using truths at `h = L+1` and `h = 2L`. Its exact-reference route (§4) proves `(P-complete)` on `H_q` given Theorems F and B from its imports. Literal selection on the residual band (§2.6) and soundness for a repaired, length-gated version remain open.

### 3.6 The untagged `k`-mer decoder

On a dominant-run truth it decodes the wrong length-`L` class (Theorem 2.3, Eulerian realization of `D(T)`), but it emits no `VERIFY_u` certificate, so Definition P's `(P-sound)` clause is vacuous for it. Word-level affected only; no branch verdict.

### 3.7 Tags 0-5 and the X9 tag-0 branches

These are not `FULLREAD` sub-branches. Their certificates can carry `|g| = L`. Their full `(P-sound)` is `OPEN` in [composition3-promise-506.md](composition3-promise-506.md) Section 6.1 (tags 1-5) and for the dense tag-0 branch. At `h = L+1` no new verdict is claimed here; the X9 tag-0 branches `out_sep` and `out_gap` are already refuted at `h > L` in [x9-word-soundness-506.md](x9-word-soundness-506.md) Theorems 2.1, 3.1.

### 3.8 The table

| Tag | Branch | Home class | Can carry `|g| = L`? | Full `(P-sound)` at `h = L+1` |
|---|---|---|---|---|
| 0 | `STRUCT` core / `G*` | `R4` | yes | OPEN (not a FULLREAD sub-branch) |
| 1 | `R1` block | `W_R1` | yes | OPEN |
| 2 | `R2-A` | `W_band` | yes | OPEN |
| 3 | `R2-B` | `W_band^(7/20)` | yes | OPEN |
| 4 | `R2-C` | `W_band^(8/25)` | yes | OPEN |
| 5 | `R2-D` | `H_gamma3` | yes | OPEN |
| 6 | `NP` near-periodic | `H_q` near-periodic | yes | **REFUTED** (later literal-selection analysis, §3) |
| 7 | `ACAG` blocks | `H_ACAG^bal` | yes | **REFUTED (imported; second witness Theorem 3.1)** |
| 8 | `EULER` | `R1` | yes | **REFUTED (imported)** |
| 9 | `ALIGN V` | `H_V` | yes | **OPEN** (tag accepts; decoder unproved; flat profile) |
| 11 | `ANCHOR` | `A_dag` | yes | **REFUTED (imported; extended)** |

## 4. (GUARD): the exact statement, what is obstructed, and the verdict

### 4.1 Statement

`(GUARD)` of [full-read-length-guard-506.md](full-read-length-guard-506.md) Section 6.1: there are absolute `C_G, C_0` and a randomized worst-case `O(nL)` word-RAM test `Psi(Y_1..Y_n, g, u)` (`|g| = L`) such that for all `L >= 2`, `B >= L`, `u >= 3`, `S in C_506` with `|S| <= B`:

- (completeness) if `|S| = L`, `g` a rotation of `S`, `n >= C_G L(u+ln L)`, then `Pr[Psi accepts] >= 1-2^-u`;
- (soundness, strong form) if `|S| > L` and `n >= C_0 N*(B,L,2^-u)`, then `Pr[exists length-L g : Psi accepts g] <= 2^-u`.

The weak form fixes `g` in the soundness clause; the strong form is what the selector needs without a union bound over candidates. The audit records that `(GUARD)` is sufficient, not necessary, at `B = L`.

### 4.2 Reduction to a length test

Under the strong form the existential over `g` makes `g` irrelevant: if `|S| > L`, with probability `>= 1-2^-u` **no** length-`L` word is accepted. Combined with completeness (the true `g` is accepted when `|S| = L`), the strong form is exactly a test of "`h = L`" against "`h > L`" at the `n` scale, with error `2^-u`, uniform over `C_506`. A guard that only checks one given `g` (the weak form) is a candidate verifier; the strong form is a length decision.

### 4.3 What is obstructed

- **(Imported) exact-match counts.** No rule depending only on `N_hit(g) = #{i : Y_i in W_g}` satisfies completeness and soundness for any fixed constants ([full-read-length-guard-506.md](full-read-length-guard-506.md) Theorem 3(a), witness `A^L C` vs `A^{L-1}C`).
- **(Imported) threshold empirical order-`L` law.** For every threshold `tau(L) <= 1/(2L)` the guard fails completeness at `n = C_G L(u+ln L)` for large `L` (Theorem 3(b), spike lemma).
- **(Imported) fixed-span marginals.** The doubled family `A^a C A^b C` (`h = 2L`) and `A^{L-1}C` agree on every marginal of span at most `b`, refuting fixed-order integrality and fixed-span pattern guards (Theorem 4).
- **(New) cyclic fixed-order spectrum guards.** Theorem 2.2 with `9` replaced by any fixed `k` (the front end is a function of the read's cyclic `k`-windows; the same deletion-mixture and difference bound hold with `k` in place of 9), under the dominant-run hypothesis `R >= h-9`, gives: on a dominant-run truth the rounded cyclic `k`-spectrum is the one of a length-`L` word. Any guard that is a function of the rounded cyclic `k`-spectrum therefore accepts the wrong length-`L` candidate. (Proved here for the mixture/rounding; the concentration is the analogue of Theorem 2.3 with `4^k` in place of `4^9`.)
- **(New) linear fixed-order window guards are ambiguous at `h = 2L`.** The average of the *linear* `k`-window counts over reads, normalized, is exactly `c_k(w)/h` (proved: each occurrence of `w` in `S` is covered by exactly `L-k+1` pairs (read start, offset); verifier block [I]). Take the two length-`L` block words `T = A^9 B^9 A^9 C^9 A^9 D^9` and `T' = A^9 B^9 A^9 D^9 A^9 C^9` (`L = 54`), which have equal cyclic `9`-spectra (audited Theorem B of the `9`-mer decoder note). Their concatenation `S = T T'` is primitive, has `h = 108 = 2L`, lies in `C_506(L)` (all `53`-mers distinct, verifier), and has `c_9(S) = 2 c_9(T)`, so `c_9(S)/h = c_9(T)/L` exactly. Any guard whose population value depends only on the linear `9`-window law gives the same value for the length-`2L` truth `S` and for the length-`L` truth `T`; completeness demands acceptance of `g = T` under `T`, soundness demands rejection of `g = T` under `S`, and no threshold/stability rule can do both (concentration Lemma 1.1 of the length-guard note gives the same estimate at both truths). (Proved except for the final concentration step, which is imported.)

### 4.4 The composite-candidate obstruction

Let `S` be a long truth (`h = L+1`) and `T` a length-`L` word. The order-`1` clean letter law of `S` is `c_a/h`, of `T` is `c'_a/L`; if they agreed for all `a` then `(L+1) | c_a` for all `a`, forcing one letter to have count `L+1`, contradicting primitivity (verified exhaustively for small `L`, verifier block [I]). Hence some letter has `|c_a/h - c'_a/L| >= 1/(L(L+1))`, and the order-`1` read marginal alone gives `D(q_S||q_T) >= 2 TV^2 >= lambda^2/(2 L^4)` for **every** pair. Since `N*` is at least the pairwise requirement, `n >= C_0 N*` gives `n D(q_S||q_T) >= C_0` up to constants: at the `N*` scale a *fixed* pair is separable for large `C_0`. The obstruction is not one pair: a sound guard must reject all `4^L` length-`L` candidates at once, and the candidate set is exponential in `L` while `n` is polynomial. No `O(nL)` statistic with a proved uniform separation over that set is known, and the naive union bound over candidates fails (it costs a factor `2L` in the exponent, as recorded in [composition3-audit-506.md](composition3-audit-506.md) Section 4.2). This is the exact reason the `N*`-scale test is not supplied by the pairwise separation notes.

### 4.5 Verdict

**`(GUARD)`: OPEN.** The exact missing step is:

> an `O(nL)` statistic `Z(Y_1..Y_n, g)` and a threshold `theta` such that (i) under `|S| = L` and `g in [S]`, `Pr[Z >= theta] >= 1-2^-u` at `n >= C_G L(u+ln L)`, and (ii) under `|S| > L` and `n >= C_0 N*(B,L,2^-u)`, `Pr[exists g : Z(g) >= theta] <= 2^-u`.

Neither the positive statement nor its impossibility is proved. The obstructions above rule out the named guard classes, not all guards; a failed construction is not an impossibility proof. What is known at the boundary: with `B` known and unrestricted work `(GUARD)` holds at `C_0 = 1`, and for a known pair at `C_0 = 6` ([full-read-length-guard-506.md](full-read-length-guard-506.md) Section 6.1, imported).

### 4.6 The weakest abstention rule, and the home class it costs

Since no `O(nL)` length certificate is proved, the only proved-sound abstention disciplines are:

- **slice restriction**: schedule the branch only when `B = L`. Then every truth in the quantifier has `h = L` (`L <= h <= B = L`), so the proved slice `(P-sound)` at `C_0 = c_q` applies (tags 7 and 9-`V`; [shared-verify-composition-506.md](shared-verify-composition-506.md) Corollary 4.5). This keeps the whole home class at `B = L`; the surviving composition covers `H_V u H_ACAG^bal`, a proper subset of `H_10`, so `X10'` is not discharged even on the slice;
- **always abstain** (trivially `(P-sound)`), which loses `(P-complete)` everywhere.

The weakest of these that keeps a nonempty `(P-complete)` is the slice restriction. **Lost home class:** the `B > L` part of `R0`, i.e., a truth of length `h = L` with the ceiling `B > L` (and every longer truth). Concretely `X10'` (which asks for `H_10 = {S : |S| = L}` at every `B >= |S|`) stays open, and the B=L slice composition is what survives.

## 5. Repaired branches restated under Definition P

"Repaired" means: the branch with the exact home class and status that this note's evidence supports; no new branch is constructed.

| Branch | Home class `H_q` | Tag | `N_q` | `c_q` | `C_0` | `(P-complete)` | `(P-sound)` | Work |
|---|---|---|---|---|---|---|---|---|
| anchor | `A_dag` | 11 | `14000 L(u+14)` | `3 x 10^13` | refuted | proved on `A_dag` (imported) | **REFUTED** for `B > L` (imported; extended here) | `O(nL)` |
| Euler | `R1` | 8 | `~14000 L(u+2+ln L)` | `~2.4 x 10^12` | refuted | proved on `R1` (imported) | **REFUTED** (imported; `h=2L` and `h=L+1`) | `O(nL)` |
| ACAG | `H_ACAG^bal` | 7 | `24000 L(u+ln L)` | `2.4 x 10^12` | `2.4 x 10^12` (slice) | proved (imported) | **REFUTED** (imported; second witness Theorem 3.1) | `O(nL)` |
| alignment `V` | `H_V` | 9 | `14000 L(u+1+ln L)` | `2 x 10^12` | `2 x 10^12` (slice) | proved on `H_V` (imported) | **OPEN** (slice proved; tag accepts witness) | `O(nL)` |
| near-periodic | `H_q` near-periodic | 6 | `2448 L(u+ln L)` | `2.448 x 10^11` | refuted | proved on `H_q` given Theorems F and B ([literal selection](near-periodic-literal-506.md), §4) | **REFUTED** for the ungated branch (Section 3.5) | `O(nL)` |

For every row `O(nL)` is the branch's own worst-case word-RAM bound (including the shared `VERIFY_u`, [shared-verify-composition-506.md](shared-verify-composition-506.md) Theorem 2.2). A branch with a refuted `(P-sound)` clause cannot be scheduled in the selector: the union bound charges every scheduled branch at the actual truth.

## 6. What changes in the composition

`U_aud'''` and the final constant are those of [x9-word-soundness-506.md](x9-word-soundness-506.md) Theorem 6.1:

```
U_aud''' = {L < 400} u R4 u W_R1 u H_gamma3 u W_band u H7^2,   C = 2^4149.
```

- **Unchanged:** `U_aud'''`; `C = 2^4149` (`ceil(2^4148 N*) <= 2^4149 N*` since `N* >= 1`); the selector, Definition P/V, the dispatch and the union bound; the `O(nL)` work.
- **Not changed here (status restated):** the candidate set for `X10'`. Tags 7, 8 and 11 were already removed as possible discharges of `(P-sound)` on the full `R0` home class in accepted notes (tag 7 in [full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) Theorem A, tag 8 in [full-read-length-guard-506.md](full-read-length-guard-506.md) Theorem 5, tag 11 in [full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)); this note removes none. The later [literal-selection analysis](near-periodic-literal-506.md) also refutes ungated tag 6. Tag 9 and `X10'` remain open.
- **Does the `X10'` open set grow?** No. As a set of truths nothing new is covered, so the uncovered part of `R0` is what it was (all of `R0` outside the proved slices), and four of the five named ungated `FULLREAD` sub-branches have now been refuted. The `B = L` slice remains covered by the audited `H_V u H_ACAG^bal` selector (`C_BL = 3 x 10^14`).

## 7. Finite verifier

`python3 docs/research/verify_506_full_read_bl_guard.py` (standard library only; exact `Fraction`/integer arithmetic; no randomness; about 18 s). It checks: the channel and inverse-channel constants; `C_506` membership of the anchor witness (`L = 400`), the ACAG witness (`L = 1600`) and the `h = 2L` pair witness (`L = 54`) by primitivity and distinctness of all `(L-1)`-mers; the exact dominant-run deletion mixtures at `L = 400` for `g = 1..12`, and on the grid `L = 100, 200, 400` that `4(g+8)^2 <= h` implies exact rounding to `D(T)`; the exact concentration range `8(g+8)^2 <= h` (`g <= 6` at `h = 1601`, empty at `h = 401`) and the `sqrt(h)/3` threshold `h >= 156537`; the audit counterexamples `S = A^200 C^200` and `S = A^100 C^600`, the general bound, and the repaired statement on the anchor word for `g = 1..12`; the anchor's `W(A^9)`, least-admitted anchor and vote mean, and the `g = 1..8` extension as a finite computation (per-`g` exact margin, Chebyshev union and exact-`W_false` vote mean, with the check that Theorems 2.2-2.3 cover only `g = 1,2` for rounding and no `g` for concentration); the ACAG spectrum exact margin `801/3202` and Chebyshev union `2563201/82124928 <= 1/32`, parse, support, candidate-spectrum, pair means, unique split, balance, true pair margin `401/3202`, exact `Var(E[T|R]) = 600600/2563201 <= 0.2344` and Bernstein exponent `>= 1.1e9`; the Chebyshev/Bernstein arithmetic at `n0`; the flat-profile obstruction for tag 9; the composition bookkeeping; the linear-window identity `c_k(w)/h`; the `h = L+1` denominator fact; and the `h = 2L` spectrum equality `c_9(S)/h = c_9(T)/L`.

Recorded output 2026-12-12:

```
== [A] channel constants ==
[ok] K row sums to 1 (19/20 + 3/60)
[ok] K M = I on the 4-letter simplex
[ok] Mtilde = 56 M has entries 59 diag, -1 off
[ok] alpha^2 = 3481/3136
[ok] alpha^18 < 3
== [B] C_506 membership of the witnesses ==
[ok] anchor witness: |S| = 401 = L+1, |T| = 400 = L
[ok] anchor witness and candidate primitive
[ok] anchor witness: singleton L-spectrum fibre (all L-1 mers distinct)
[ok] anchor candidate: singleton L-spectrum fibre
[ok] ACAG witness: |S| = 1601 = L+1, |T| = 1600 = L (L = 1600)
[ok] ACAG witness primitive
[ok] ACAG witness: singleton L-spectrum fibre (all L-1 mers distinct)
[ok] ACAG candidate is not a rotation of the witness (lengths differ)
[ok] pair witness: L = 54, h = 108 = 2L
[ok] block pair has identical cyclic 9-spectra
[ok] pair witness S = T T' is primitive
[ok] pair witness: singleton L-spectrum fibre (all L-1 mers distinct)
[ok] cyclic 9-spectrum of S = T T' is exactly 2 D_9(T)
== [C] dominant-run deletion mixtures ==
[ok] L=400 g=1: rounded deletion mixture is D(T) (max frac dist 0.0224)
[ok] L=400 g=2: rounded deletion mixture is D(T) (max frac dist 0.0448)
[ok] L=400 g=3: rounded deletion mixture is D(T) (max frac dist 0.0670)
[ok] L=400 g=4: rounded deletion mixture is D(T) (max frac dist 0.0891)
[ok] L=400 g=5: rounded deletion mixture is D(T) (max frac dist 0.1111)
[ok] L=400 g=6: rounded deletion mixture is D(T) (max frac dist 0.1330)
[ok] L=400 g=7: rounded deletion mixture is D(T) (max frac dist 0.1548)
[ok] L=400 g=8: rounded deletion mixture is D(T) (max frac dist 0.1765)
[ok] L=400 g=9: rounded deletion mixture is D(T) (max frac dist 0.2176)
[ok] L=400 g=10: rounded deletion mixture is D(T) (max frac dist 0.2585)
[ok] L=400 g=11: rounded deletion mixture is D(T) (max frac dist 0.2993)
[ok] L=400 g=12: rounded deletion mixture is D(T) (max frac dist 0.3398)
[ok] L=100: for every g <= 39 with 4(g+8)^2 <= h the exact rounding is D(T)
[ok] L=200: for every g <= 39 with 4(g+8)^2 <= h the exact rounding is D(T)
[ok] L=400: for every g <= 39 with 4(g+8)^2 <= h the exact rounding is D(T)
[ok] Theorem 2.3 exact range at h=1601: 8(g+8)^2 <= h iff g <= 6
[ok] Theorem 2.3 exact range at h=401 (L=400) is empty
[ok] Corollary 2.4: g <= sqrt(h)/3 implies 8(g+8)^2 <= h only for h >= 156537
[ok] Theorem 2.2 is FALSE as stated: h=400, S=A^200 C^200, g=1: deviation 1/2 > 81/200 = 2(g+8)^2/h
[ok] general bound ((h-R+g)/h) 2(g+8) holds on the counterexample (h=400)
[ok] Theorem 2.2 is FALSE as stated: h=700, S=A^100 C^600, g=1: deviation 6/7 > 81/350 = 2(g+8)^2/h
[ok] Theorem 2.3 is FALSE as stated: h=700, S=A^100 C^600, g=1 satisfies 8(g+8)^2 <= h but rounds to 92 at A^9, not to D_{A^9}(T) = 91
[ok] general bound ((h-R+g)/h) 2(g+8) holds on the counterexample (h=700)
[ok] repaired Theorem 2.2 (R >= h-9) holds on the anchor word for g=1..12
== [D] anchor (tag 11) static checks ==
[ok] anchor candidate T has exactly one A^9
[ok] W(A^9) over D(T) = 0.0338983051 <= 1/20
[ok] A^9 is the lexicographically least admitted unique 9-mer (14 admitted)
[ok] pT = (19/20)^9 >= 63/100
[ok] gap = 2891/6000
[ok] vote mean E[Z] = 0.5072339402 >= gap/2 + 1/4
[ok] anchor extension: Theorems 2.2-2.3 cover only g=1,2 for rounding and no g for concentration at L=400 (it is a finite computation)
[ok] g=1: S_g in C_506
[ok] g=1 finite computation: rounds to D(T), exact margin 0.4776, Chebyshev union 0.00471 <= 1/32
[ok] g=2: S_g in C_506
[ok] g=2 finite computation: rounds to D(T), exact margin 0.4552, Chebyshev union 0.00518 <= 1/32
[ok] g=3: S_g in C_506
[ok] g=3 finite computation: rounds to D(T), exact margin 0.4330, Chebyshev union 0.00572 <= 1/32
[ok] g=4: S_g in C_506
[ok] g=4 finite computation: rounds to D(T), exact margin 0.4109, Chebyshev union 0.00636 <= 1/32
[ok] g=5: S_g in C_506
[ok] g=5 finite computation: rounds to D(T), exact margin 0.3889, Chebyshev union 0.00710 <= 1/32
[ok] g=6: S_g in C_506
[ok] g=6 finite computation: rounds to D(T), exact margin 0.3670, Chebyshev union 0.00797 <= 1/32
[ok] g=7: S_g in C_506
[ok] g=7 finite computation: rounds to D(T), exact margin 0.3452, Chebyshev union 0.00900 <= 1/32
[ok] g=8: S_g in C_506
[ok] g=8 finite computation: rounds to D(T), exact margin 0.3235, Chebyshev union 0.01025 <= 1/32
[ok] g=1..8 finite computation: min vote mean (exact W_false) = 0.499686 >= 0.499686 > gap/2 + 1/4 = 0.49092
[ok] anchor extension stops at g=8: for g=9..12 the 399-mer C^399 repeats and S_g is not in C_506
== [E] ACAG (tag 7) witness ==
[ok] ACAG: rounded deletion mixture is D(T) (max frac dist 0.2498)
[ok] ACAG spectrum concentration by Chebyshev, not Theorem 2.3: exact margin 801/3202 = 0.25016, union 0.031211 <= 1/32
[ok] Theorem 2.2 is FALSE on the ACAG witness: max deviation 0.24984 > 162/1601 = 0.10119
[ok] ACAG witness run R=1001 is outside the repaired hypothesis R >= h-9 = 1592
[ok] ACAG parse: (m2,m4,S_A) = (200,200,1200)
[ok] ACAG parse: S_A + m2 + m4 = L
[ok] ACAG parse: support is exactly the four-block pattern
[ok] ACAG pair means round: max frac dist 0.3748 < 1/2
[ok] ACAG pair vector matches exactly one split: s = [1000]
[ok] ACAG pair vector equals V(a) at the true split a = 1000
[ok] ACAG candidate spectrum equals the estimated spectrum (check (ii))
[ok] ACAG candidate T is balanced (every block >= L/8)
[ok] nearest competing split s=999 has L1 distance 4
[ok] ACAG pair: true minimum margin 401/3202 = 0.12523 < 1/2 (the written 1/2 step is too coarse)
[ok] E[T|R] is NOT constant at h = L+1: max_lag Var(E[T|R]) = 600600/2563201 = 0.23432 <= 0.2344
[ok] ACAG pair Bernstein exponent at n >= n0 is >= 1.1e9 (exact min 1136971270.9)
[ok] ACAG pair union bound 34 exp(-exponent) <= 34 2^-100 <= 1/32
== [F] concentration and tail arithmetic ==
[ok] L=400: Chebyshev union at n0 = 100000000000000 is 0.01717 <= 1/32
[ok] L=400: n0 above the front-end threshold
[ok] L=400: n0 above the 24000 L(t+lnL) branch scale
[ok] L=1600: Chebyshev union at n0 = 879025697967718 is 0.03125 <= 1/32
[ok] L=1600: n0 above the front-end threshold
[ok] L=1600: n0 above the 24000 L(t+lnL) branch scale
[ok] pair Bernstein denominator 24 alpha^4 + 8/3 alpha^2 <= 33
[ok] pair union bound 34 <= 2^(726 t - 2) at t = 3
[ok] wrong-emission probability >= 1 - 1/32 - 1/32 > 1/8
[ok] anchor wrong-emission probability > 7/8
== [G] alignment (tag 9): flat-profile obstruction ==
[ok] W_d(T) >= L - 2(k+8) for every d != 0 (min 372.1, k = 6)
[ok] (H) fails on T: max W_d = 388.4 > L/10 = 40
[ok] vote ratio L/(L-2(k+8)) <= 2 (flat profile)
[ok] T is R1, so the tag-9 check (spectrum match plus R1) accepts D(T)
== [H] composition constants ==
[ok] 125 * 1.4e13 = 1.75e15 < 2^4148
[ok] 2^4148 + 1 <= 2^4149
[ok] final constant C = 2^4149
[ok] 125 c_7(2) < 2^4148 (X7' bookkeeping)
[ok] 125 C_0,7(2) < 2^4148 (X7' bookkeeping)
== [I] (GUARD): linear-window identity and the h = 2L ambiguity ==
[ok] read k-mer marginal = c_k(w)/h exactly (all binary S, h<=7, L<=h, k<=3)
[ok] h=L+1: no primitive binary S has every 2-mer count divisible by L+1 (L<=8)
[ok] h=2L: c_9(S)/h equals c_9(T)/L exactly (S = T T', both in C_506)

OK: all full-read B=L guard checks passed
```

The computations are evidence for the finite instances only, except where a witness is the whole content of a refutation (then the exact computation is part of the proof for that instance); the all-parameter statements are the proofs in Sections 2-4.

## 8. Limitations

- The general rounding theorem is proved for dominant-run truths (`R >= h-9`) inside the exact range `8(g+8)^2 <= h`; it does not treat arbitrary `h` in `(L, L+o(L))` without a dominant run. The `g = 1..8` anchor extension at `L = 400` is a finite computation, not an instance of the theorem.
- The tag-7 refutation is at `L = 1600`, one realisable instance, which suffices for the universally quantified `(P-sound)`. It is not an impossibility proof for other block decoders.
- Tag 9 is not proved sound; the flat-profile obstruction rules out the dominant-run route only. No witness that the decoder emits the wrong R1 candidate is exhibited.
- `(GUARD)` is open: the obstructions are for named guard classes, not for all `O(nL)` tests. No lower bound is claimed.
- The `h = 2L` ambiguity is a population-level statement for the linear `9`-window law; its conversion to a statement about every estimator is the imported concentration step.
- No Lean, no milestone claim, no change to `main`.

## Ledger

- **Question.** Make every `B = L` full-read branch safe against genomes one letter longer than the reads, and settle `(GUARD)`: for each `FULLREAD` sub-branch (and every other certificate that can say `|S| = L`), decide full `(P-sound)` against `h = L+1` and `h in (L, L+o(L))`; decide the alignment tag-9 question; prove or obstruct an `O(nL)` length-blind guard, or give the weakest abstention rule and the lost home class; restate the branches and the composition.
- **Result.**
  - **Proved here:** the dominant-run length collision in its repaired form (Theorem 2.2 under `R >= h-9`, with the general bound `((h-R+g)/h) 2(g+8)`; Theorem 2.3 under the exact range `8(g+8)^2 <= h`; Corollary 2.4 with `g = o(sqrt L)`), which extends the anchor/Euler spectrum defeat to every `h = L + o(sqrt L)` dominant-run truth; the tag-7 second witness (Theorem 3.1) with a realisable `L = 1600` witness `S = A^1001 C^200 A^200 G^200` whose tag-7 check emits the wrong balanced word `T = A^1000 C^200 A^200 G^200` with probability `>= 15/16` for every finite `C_0`; the flat-profile obstruction for tag 9 (`W_d(T) >= L-2(k+8)`, so `(H)` fails on the witness); the linear-window identity and the exact `h = 2L` ambiguity `c_9(T T')/(2L) = c_9(T)/L` with `T T' in C_506`.
  - **Verified finite:** the `g = 1..8` anchor extension at `L = 400` (rounding margins, Chebyshev unions and the exact-`W_false` vote mean), explicitly not a consequence of Theorems 2.2-2.3; the ACAG concentration arithmetic at `L = 1600` (spectrum Chebyshev `0.031211 <= 1/32`, pair margin `0.12523`, `Var(E[T|R]) <= 0.2344`, Bernstein exponent `>= 1.1e9`).
  - **Imported:** tag 11 refuted ([full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)); tag 8 refuted (its audit; and `h = 2L` in [full-read-length-guard-506.md](full-read-length-guard-506.md) Theorem 5); tag 7 refuted ([full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) Theorem A); tag 6 refuted ([literal selection](near-periodic-literal-506.md), §3); exact-match/order-`L`/fixed-span guard refutations.
  - **Open:** tag 9 full `(P-sound)` (the exact missing step is Section 3.4); literal selection and a length-gated repair for tag 6 (Section 3.5); tags 0-5 at `h = L+1`; `(GUARD)` (the exact missing step is Section 4.5).
  - **Composition:** `U_aud'''` and `C = 2^4149` unchanged; `X10'` open; no new branch is removed here (tags 7, 8 and 11 were already removed in accepted notes).
- **Epistemic class.** Analytical lemma (repaired after audit), an imported refutation with a second exact witness, exact finite computations, and an explicitly open shared guard. Not an audit, not milestone completion, no Lean.
- **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`; Definition P with Definition V; single-strand oriented uniform-start common-length reads; `N*` comparator knows `B` not `h`; the audited branch definitions at their stated scopes.
- **Evidence.** Proofs in Sections 2-4; [verify_506_full_read_bl_guard.py](verify_506_full_read_bl_guard.py), recorded in Section 7 (106 checks, exact arithmetic).
- **Failed approaches.** Expecting `R >= g` to suffice for the dominant-run collision: `S = A^200 C^200` and `S = A^100 C^600` refute the unrepaired Theorems 2.2-2.3. Citing Theorem 2.3 at the ACAG witness (`R = 1001 < h-9`). Using a `1/2` pair deviation or a constant `E[T|R]` at `h = L+1`: the true margin is `0.12523` and `Var(E[T|R]) = 0.23432`. Treating the `g = 1..8` anchor extension as a theorem instance at `L = 400` (the theorem range is empty there). Treating the tag-7 refutation as new: [full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) Theorem A already refuted it. Refuting tag 9 with the anchor witness: the spectrum-consistent candidate `A^9 C^{391}` fails `(H)`, so the alignment vote is flat (proved) and no wrong emission follows. Using the cyclic `9`-spectrum as a length guard: it is the deletion average and rounds to a length-`L` spectrum on dominant-run truths. Using the linear `9`-window law as a length guard: at `h = 2L` it coincides exactly with a length-`L` law. Hoping the `N*`-scale pairwise separation settles the composite guard: it separates one pair, not `4^L` candidates.
- **Recommended next packet.** (i) Decide tag 9: either prove the bldecode4 decoder emits the unique R1 realization on some `h = L+1` truth (with an offset-concentration argument that survives a flat profile), or prove it cannot. (ii) Attack `(GUARD)` by an `O(nL)` composite test with uniform separation, or by a lower bound for the composite length test in the word-RAM model; a branch-specific abstention rule could also address wrong-length outputs. (iii) For a repaired near-periodic branch, establish the residual literal-selection claim and soundness with the proposed guard.
- **Branch and commit.** `research/506-s49-blgfix-20261212`, based on `origin/research/506-s49-blguard-20261212` at `f832fb04`; repair commits `b32b3eb7` and `cd1d4d87`, plus this ledger and status update (signed), all on the branch and pushed to origin. Not merged.
