# Independent audit: Proposition LC-K of list-completeness-map-506.md (Theorem LO-F at family size `k <= 128`; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** §3.6 (Proposition LC-K) of `list-completeness-map-506.md` (sha256 `bc0eb03c97cd009b66156a2f2bce5641526dbdb8020f81bbc9c68220e1834c06`), and the places that use it: §1.1 (LC-K), §2.1 (`R3` rows and the family note), §2.6, §3.3 (Proposition LO-CP), §3.4 (Corollaries BL-τ0 and LIST-END), §5 tree. Verifier `verify_506_list_completeness_map.py` (sha256 `ee28054927bb2b739e775aaf88bb364ca58ea9d41fbc68705705d139c5e26262`), blocks [G], [H], [I], [M].
**Base:** read-only clone of `origin/optimal-noisy` at `ce7488c9a6d12923f25c6802d9ef3bab43f59f0f` (depth 80). Nothing was pushed, posted or edited in the originals.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): exactly `epsilon = 1/20`; truths in `C_506(L)` of unknown length; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B, L, delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`.
**Audit checker:** [verify_506_lc_k_audit.py](verify_506_lc_k_audit.py) (standard library, `python3 -I`, exact `Fraction` arithmetic, about 3 s). It prints `OK: 22477 checks passed`. `--mutate` replaces claims by false variants in ten blocks and fails (`167` failed checks, blocks `ABCFGKLMRT`, exit 1). Links below are relative to `docs/research/`.

## Verdict

**PASS with repairs R-LK-1..R-LK-6.** Proposition LC-K is correct. Every place where the family size `k` enters Theorem LO-F was found and re-derived correctly, and the claimed constants hold exactly:

* the exact-phase soundness `1/Q <= delta/1024` (`Q = 2^{s+10}` does not depend on `k`), which is at most `delta/(64k)` only for `k <= 16`;
* the budget `0.7966` at `k = 16`, `0.9191` at `k = 128`, at most `1` exactly up to `k = 210`;
* `a_c(k) <= 4.52` iff `k <= 33`;
* the moved near-twin constant `kappa_k`, which never exceeds the merged value, so every merged use of `kappa` survives;
* the guard term `17500 k K_M`, `C_SEP(k) <= 3.72 x 10^10` (tight: at least `3.71 x 10^10` at `k = 128`), `R(k) <= 89.8`, `52 + 4 log2 k <= 80`;
* `C_LO(k)` at `K_M = 10^9`.

Proposition LO-CP and Corollaries BL-τ0 and LIST-END follow at `k <= 128`. Enlarging `C` breaks no merged inequality: no correctness step of LO-F or of the cited menu notes needs `C` bounded above or `kappa` bounded below.

There is one moderate problem, and it does not touch LC-K's validity. The family count `k = 125` comes from scheduling the `R3` branch `out_7^{(Q)}` once per `Q = 1..19`. But `H7^Q` is nondecreasing in `Q`, and the arms sit inside the same extended branch. So one branch at a single `Q7` covers every `Q <= Q7`. The count is then `k = 35` for every fixed `Q7`, and the stated reason for stopping at `Q = 19` ("the largest schedule that keeps `k <= 128`") is false (R-LK-1). Five low findings:

* the menu thresholds behind LO-F(3)(b) are not recomputed at `k = 128` (R-LK-2);
* step 3b's own `k`-dependent constant is missing from `C_LO` (R-LK-3);
* the reason given for excluding lists that grow with `L` is incomplete (R-LK-4);
* the time accounting of step 3b carries a slip from the LO note (R-LK-5);
* the verifier's coverage has gaps (R-LK-6).

## Method

I re-derived Theorem LO-F's proof ([length-ordered-tournament-506.md](length-ordered-tournament-506.md) §4.2) step by step at a symbolic `k`, from the cited merged statements and not from the map's prose:

* Lemmas 1, 2, TS, the admissibility table and the budget of the LO note, and its review;
* Lemma M, Guard M, Lemma R, `TOUR2_B` and the near-twin definition of [tournament-bgl-506.md](tournament-bgl-506.md);
* Lemmas D and S, Corollaries 1–3, Guard T and Theorem T of [near-twin-narrow-506.md](near-twin-narrow-506.md);
* Theorem M, Corollary M and Lemma CAP of [cross-length-near-twin-506.md](cross-length-near-twin-506.md);
* Lemma LC, Theorem G, Theorem A, Corollary A, Theorem 5 and (R1)–(R3) of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md);
* Lemma TP, Lemma B, Corollary CF1 and the DP abort of [defect-pattern-contest-506.md](defect-pattern-contest-506.md);
* Corollary EX, Corollary M-ELL and its abort of [fast-pair-likelihood-506.md](fast-pair-likelihood-506.md);
* Lemma BUD and Corollary CP of [subsampled-exact-contest-506.md](subsampled-exact-contest-506.md);
* Lemma V3, SEP\* and `m_1` of [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md).

For the family count I read the home classes of [x7-q3-506.md](x7-q3-506.md) §2 and the arm theorems of [x7-residual-506.md](x7-residual-506.md), [x7-tail-506.md](x7-tail-506.md) and [x7-multi-506.md](x7-multi-506.md). Every constant was recomputed in exact rationals, with rigorous brackets of `ln` and `exp` (Taylor series with remainders, then bisection; this is a different method from the map's `atanh` series). I ran the map's verifier: `OK: 1249649 checks passed`, exit 0. Its `--mutate` mode reports `13/13` and exits 1.

## Findings

### R-LK-1 (moderate): the `R3` schedule and the family count `k = 125`

*Location.* The places that need changing:

* §3.6 "Family count";
* §2.1: the rows "`R3`, `H7^Q`, each `Q <= 19` (the map's schedule, §3.6)" and "`R3`, arms ... for each `Q <= 19`", the open `R3` row ("plus every truth needing `Q > 19`, above the largest schedule that keeps `k <= 128`"), and the note "The family";
* §1.1 LC-K ("`k = 125` fast branches");
* the status line and the plain-words summary ("The map's own list has 125");
* §3.3 ("at the map's `k = 125` it is `C/89.6`");
* the §5 tree ("`LC-O1 (R3)`: `Res400` and the tail `Q > 19`"; "map family `k = 125`");
* verifier [M] part (9).

*Problem.* §3.6 counts `out_7^{(Q)}` and its four arms as five branches for each `Q = 1, ..., Q7` and fixes `Q7 = 19` as "the largest schedule with `k <= 128`". Separate branches per `Q` are not needed, for two reasons:

* `H7^Q` is nondecreasing in `Q`: `(C_Q)` implies `(C_{Q+1})` ([x7-q3-506.md](x7-q3-506.md) §2, "`H7^Q` is nondecreasing in `Q`"). So `out_7^{(Q7)}` is raw-complete, with the absolute constant `c_7(Q7)`, on `H7^Q` for every `Q <= Q7`.
* The arms are added inside that same extended branch. See [x7-residual-506.md](x7-residual-506.md) Theorem 2.5 ("The arm is added to the tag-0 branch, changing no call count"), [x7-tail-506.md](x7-tail-506.md) §1 ("arms added inside the branch change no call count") and [x7-multi-506.md](x7-multi-506.md) Theorem 3.2. Their home conditions involve `Q` only through the old-arm clause `(C_Q)` and through the branch's own read count `N_7 = ceil(C_eff B^4 u/L)`, which the constant at `Q7` pays. So they are monotone in `Q` too. This is [judgement] for the multi-cycle class `H7M^Q` of [x7-multi-506.md](x7-multi-506.md) Definition 3.1, whose guards are read at the given `n`. Audit checker [F] checks the implication `(C_Q) => (C_{Q+1})` exhaustively on small cases.

The family constant is `C = max(18 max_q c_q + 1, C_LO(k))`, so it pays only the largest `c_q`. Running the smaller-`Q` branches as well adds nothing.

So the fast family has `k = 30 + 5 = 35` for every fixed `Q7`, counting the arms separately as §3.6 does; `31` if they are counted as one branch. The upper limit `Q <= 19` is an artefact of the per-`Q` schedule, and the sentence that blames `k <= 128` for it is false. For any fixed `Q7` the branch constant is still absolute. [x7-q3-506.md](x7-q3-506.md) Theorem 5.1 and [x7-residual-506.md](x7-residual-506.md) Theorem 2.5 schedule every `Q <= 1021` with `125 c_eff <= 2^4148`. What no fixed schedule lists is a truth whose least admissible `Q` grows with `L` (gap map O1). LC-K itself is unaffected: `35 <= 128`, and every constant of §3.6 increases with `k`.

*Required fix.*

1. Replace the §3.6 paragraph "**Family count.** ..." by:

   "**Family count.** [proved, by counting the rows of §2.1; verifier [M]] The fast branches of §2.1 are `SHORT`, `G*`, sepgen, `V`, `ACAG`, `ANCHOR`, `out12`, `out_inv16`, `out_eu16`, the `k`-mer decoder, folding, the bounded-rotation-ambiguity generator for `Q = 2, ..., 6` (five branches), `B_R1*`, the separated length certificate, the bounded-ambiguity length certificate for `Q = 1, ..., 6` (six branches), the markers, `WSEP`, `B*`, `B_gamma3`, `ONEDEF` and the monotone lap: 30 branches that do not depend on a schedule. The `R3` rows add one extended branch: `out_7^{(Q7)}` with its four arms, at one fixed design value `Q7`. One value suffices, because `H7^Q` is nondecreasing in `Q` (`(C_Q)` implies `(C_{Q+1})`, [x7-q3-506.md](x7-q3-506.md) §2) and the arms are added inside the same branch ([x7-residual-506.md](x7-residual-506.md) Theorem 2.5, [x7-tail-506.md](x7-tail-506.md) §1). So that branch is raw-complete on `H7^Q` and on the arm classes for every `Q <= Q7`, with the constant at `Q7`. Counting the branch and its four arms as five branches (an over-count), `k = 35` for every fixed `Q7`. The map takes `Q7 = 19`. A larger fixed `Q7` costs no further branch and only a larger absolute `c_q`: for `Q7 <= 1021`, `125 c_eff <= 2^4148` ([x7-q3-506.md](x7-q3-506.md) Theorem 5.1, [x7-residual-506.md](x7-residual-506.md) Theorem 2.5). Every constant below increases with `k`, so a smaller count only helps."

2. §2.1: replace "`R3`, `H7^Q`, each `Q <= 19` (the map's schedule, §3.6)" by "`R3`, `H7^Q` for every `Q <= Q7 = 19` (one branch `out_7^{(19)}`; `H7^Q` is nondecreasing in `Q`, §3.6)", with constant `105000 C_Q(19)`. In the arms row, replace "for each `Q <= 19`" by "inside the extended branch `out_7^{(19)}`".

3. §2.1 open `R3` row: replace "plus every truth needing `Q > 19`, above the largest schedule that keeps `k <= 128` (`c_7(Q)` grows like `Q^2 16^Q`, gap map O1)" by "plus every truth needing `Q > Q7 = 19`, the map's fixed design value. A larger fixed `Q7` costs no branch (§3.6). No fixed schedule covers truths whose least `Q` grows with `L` (`c_7(Q)` grows like `Q^2 16^Q`, gap map O1)".

4. §2.1 note "The family": replace "`k = 125` with the schedule `Q <= 19` in `R3`" by "`k = 35`, with one extended branch `out_7^{(19)}` in `R3`".

5. Replace "125" by "35" in the status line ("the map's own family of `k = 35` fast branches"), the plain-words summary ("The map's own list has 35"), §1.1 LC-K ("the family of §2.1 has `k = 35` fast branches") and the §5 tree ("map family `k = 35`"). In §3.3, replace "at the map's `k = 125` it is `C/89.6`" by "at the map's `k = 35` it is `C/78.6`" (`R(35) = 78.575`). In the tree, replace "`Res400` and the tail `Q > 19`" by "`Res400` and the tail `Q > Q7` (any fixed `Q7`: one branch)".

6. Verifier [M] part (9): replace `k_map = len(FAMILY_BASE) + len(R3_PER_Q) * Q7` by `k_map = len(FAMILY_BASE) + len(R3_PER_Q)`, with the assertion `k_map == 35`. Replace the check "Q7 = 19 is the largest schedule with k <= 128" by an exhaustive check that `(C_Q)` implies `(C_{Q+1})` (as in audit checker [F]).

### R-LK-2 (low): the menu thresholds of LO-F(3)(b) at `k = 128` are not recomputed

*Location.* §3.6, paragraph "*What stays at `k <= 16`.*", and step 7.

*Problem.* LC-K states Theorem LO-F, items 1–3, at every `k <= 128`, with "resolved by a menu item" in LO-F(3)(b) read at the target `delta/(8k)`. The sufficient conditions behind that phrase carry `k <= 16` numbers:

* Theorem 5(3)(a) uses Theorem G's floor (`0.0111 C`, moved to `G0' = 0.0100 C` by R-LO-5);
* Theorem 5(3)(c) uses Corollary A (`Q_LC' = 3.86 x 10^-4 C`, `Q_B = 1.9 x 10^7`);
* Corollary CF1 goes through Lemma TP (`rho_LC' = 40.01/C`).

At `k = 128` the first three are no longer sufficient. The paragraph says these numbers "move" and are "not recomputed". That is honest, but it leaves item 3(b) without valid numbers at `k > 16`. Recomputed at `t = 3` (each is monotone in `t`, and monotone in `k`, so the `k = 128` value holds for every `k <= 128`; audit checker [M]):

| Threshold (target `delta/(8k)`) | `k = 16` | `k = 128` |
| --- | --- | --- |
| Theorem G floor `G0'(k) = C ln 2/(4((225/98)(3 ln 2 + ln 8k + 1/2) + 1/8))` | `0.0100 C` | `0.00789 C` |
| Corollary A, two-point: `Q_LC'(k) = C c_A ln 2/(4(3 ln 2 + ln 8k))` | `3.858 x 10^-4 C` | `2.96 x 10^-4 C` |
| Corollary A, `B^4` form: `Q_B'(k) = C c_B c_A/(2(ln 2 + ln(8k)/3))` at `C = 3 x 10^14` | `1.9 x 10^7` | `1.46 x 10^7` (`1.09 x 10^8` at `C_LO(128)`) |
| Lemma TP: `rho_LC'(k) = 4(3 ln 2 + ln 8k + 0.001)/(C ln 2)` | `40.01/C` | `52.01/C` |

Here `c_A = (392/225)^5/1040 = 0.015434`. Two merged statements stay valid at every `k <= 128`:

* Corollary CF1's range `m <= 5.2 x 10^6`: `0.25 (1 - 5.4 x 10^-6)^{5.2 x 10^6} >= 1.595 x 10^-13`, and `rho_LC'(k)` at the smallest admissible `C = 3 x 10^14 a*(k)/4.52` is at most `1.511 x 10^-13`, at `k = 128`, whatever `K_M` is.
* Corollary 2 of near-twin-narrow (`B L > 1.377 x 10^8`), since `kappa_k` is at most the merged `kappa`.

(The LO note's `3.86 x 10^-4 C` at `k = 16` rounds the exact `3.8586 x 10^-4 C` up. As a sufficient threshold it should read `3.85 x 10^-4 C`.)

*Required fix.* Replace the paragraph "*What stays at `k <= 16`.* ..." by:

"*Menu thresholds at family size `k`.* [proved, exact rationals, audit checker [M] of [lc-k-family-size-506-review.md](lc-k-family-size-506-review.md)] The numerical sufficient conditions behind LO-F(3)(b) move with `ln(8k/delta)`. Each is worst at `t = 3` and monotone in `k`, so the `k = 128` values hold for every `k <= 128`. Theorem G's floor is `G0'(k) = C ln 2/(4((225/98)(3 ln 2 + ln 8k + 1/2) + 1/8))`: `0.0100 C` at `k = 16`, `0.00789 C` at `k = 128`. Corollary A's thresholds are `Q_LC'(k) = C c_A ln 2/(4(3 ln 2 + ln 8k))` (`3.85 x 10^-4 C` and `2.96 x 10^-4 C`) and `Q_B'(k) = C c_B c_A/(2(ln 2 + ln(8k)/3))` (`1.46 x 10^7` at `k = 128`, `C = 3 x 10^14`, linear in `C`). Lemma TP's threshold is `rho_LC'(k) = 4(3 ln 2 + ln 8k + 0.001)/(C ln 2)`: `40.01/C` and `52.01/C`. Corollary CF1's range `m <= 5.2 x 10^6` stays valid for every `k <= 128` and every `C >= C_LO(k)`, and so does `B L > 1.377 x 10^8` of [near-twin-narrow-506.md](near-twin-narrow-506.md) Corollary 2, because `kappa_k` is at most the merged `kappa`. With these values, "resolved by a menu item" in LO-F(3)(b) is read at family size `k`. The map itself uses only LO-CP's range and the one-marginal range (step 7). The `TOUR2_B` bound `(k - 1) delta'' <= delta/8` belongs to the `B`-known tournament and is not used by `LOTOUR-F`."

### R-LK-3 (low): `C_LO(k)` omits step 3b's own `k`-dependent constant, and the `K_M` caveat

*Location.* §3.6, the definition of `C_LO(k)`, the sentence "Each of the five terms is one step's requirement. The first term also carries the `k`-independent requirements of the merged LO-F, ...", step 7, and the last sentence of Proposition LC-K.

*Problem.* Step 3b decides a near-twin `g` through Lemma TS. Its completeness bound `exp(theta/2 + 1/2 - n_2 D_B/2)`, with `theta = ln(64k/delta)`, is at most `delta/(8k)` only when `n_2 D_B >= ln(64k/delta) + 1 + 2 ln(8k/delta)`. Through Lemma 2(c) (`n_2 D_B >= C (t - 2) ln 2/4`) that needs

```
C >= R_3b(k) = 4(ln 64k + 1 + 2 ln 8k)/ln 2 + 36      (sup over t >= 3, at t = 3)
```

which is `137.8` at `k = 16` and `173.8` at `k = 128`. That is larger than `R(k)` and `52 + 4 log2 k` at every `k`, and it depends on `k`. It is neither among the five listed terms nor among "the `k`-independent requirements". The same holds for the menu items' thresholds of R-LK-2, which are proportional to `C`. All of these are far below the first term (`>= 3 x 10^14`), so no value of `C_LO(k)` and no conclusion changes. Separately, "`C_LO(k)` is far below `18 max_q c_q + 1`" depends on the unquantified `K_M`. It holds for `K_M <= 2^4123`, since `17500 x 128 x 2^4123 < 18 x 2^4140`.

*Required fix.*

1. In the definition, replace "`C_LO(k) = max(3 x 10^14 a*(k)/4.52, 17500 k K_M, C_SEP(k), R(k), 52 + 4 log2 k)`" by "`C_LO(k) = max(3 x 10^14 a*(k)/4.52, 17500 k K_M, C_SEP(k), R(k), 52 + 4 log2 k, R_3b(k))`, with `R_3b(k) = 4(ln 64k + 1 + 2 ln 8k)/ln 2 + 36` (`137.8` at `k = 16`, `173.8` at `k = 128`; step 7)".

2. Replace "Each of the five terms is one step's requirement. The first term also carries the `k`-independent requirements of the merged LO-F," by "Each of the six terms is one step's requirement; the last four are far below the first. The first term also carries the requirements of the merged LO-F and the `C`-proportional thresholds of the menu items (R-LK-2),".

3. Append to step 7: "Step 3b's completeness bound `exp(theta/2 + 1/2 - n_2 D_B/2)`, with `theta = ln(64k/delta)` rounded up, is at most `delta/(8k)` when `n_2 D_B >= ln(64k/delta) + 1 + 2 ln(8k/delta)`, which Lemma 2(c) gives for `C >= R_3b(k)`."

4. In the proposition's last sentence, replace "Since `C_LO(k)` is far below `18 max_q c_q + 1` for the table's family" by "Since `C_LO(k)` is far below `18 max_q c_q + 1` for the table's family (for every `K_M <= 2^4123`)".

### R-LK-4 (low): why lists that grow with `L` are excluded

*Location.* §1.1, item LC-K: "A list whose size grows with `L` is **not** admissible by this proof: the needed constant grows like `log2 k` [proved, same inequality]."

*Problem.* The conclusion is right, but the binding reason is a different one. With the code unchanged, `Q = 2^{s+10}` does not depend on `k`. So the exact-phase soundness `delta/1024` per rival does not shrink with `k`, and no choice of `C` changes that. LO-F's budget exceeds `delta` from `k = 211` on, at every `C`. LO-P's stated split `(k - 1)(1/1024 + 1/(8k)) < 1/4` fails from `k = 130` on, and its total `1/2 + (k - 1)(1/1024 + 1/(8k)) <= 1` fails from `k = 386` on (audit checker [L]). A growth like `log2 k` appears only if `Q` is raised with `k`. For example, `Q = 2^{s + 10 + ceil(log2 k)}` makes the exact-phase constant `52 + 6 log2 k`.

*Required fix.* Replace the sentence by: "A list whose size grows with `L` is **not** admissible by this proof. With the code unchanged, the exact-phase soundness `1/Q <= delta/1024` per rival does not shrink with `k` or `C`. So Theorem LO-F's budget exceeds `delta` from `k = 211` on, and Theorem LO-P's total budget from `k = 386` on (its stated split `< 1/4` from `k = 130`), at every `C` [proved, exact; verifier [M] and [I]]. Raising `Q` to `2^{s + 10 + ceil(log2 k)}` removes that limit, but the contest constants then grow like `log2 k`, while `C` must not depend on `L`."

### R-LK-5 (low): time accounting of step 3b

*Location.* §3.6 step 8 ("`O(k^2 nL)` plus the branch calls, as before"). The proof of item (1) of LO-F in [length-ordered-tournament-506.md](length-ordered-tournament-506.md) §4.2 says step 3b's structures cost "`O(B_n^3 log^4 B_n)` per pair ..., which is `O(nL/k^2)` because `K_M k B_n^4 <= nL`".

*Problem.* LC-K claims to re-derive every `k`-dependent step, and the time bound is one. From `K_M k B_n^4 <= nL` and `log^4 x <= c x`, the per-pair structure cost is `O(nL/(K_M k))`, not `O(nL/k^2)`. Over the `k^2` pairs that is `O(k nL)`. The conclusion `O(k^2 nL)` stands, with a constant that grows like `k^2`, which is absolute for `k <= 128`. The other phases also stay inside `O(k^2 nL)` at every `k`.

*Required fix.* Replace step 8 by: "8. *Time.* `O(k^2 nL)` plus the branch calls, as before. Per phase at family size `k`:
* membership: at most `nL` (per-candidate Guard M);
* cheap phase: `O(k n_2 L + k^2 n_2)`;
* tables: `O(k nL + k^2 n_2)`;
* menu: `O(k^2 B^3)` set-up inside `K_M k B^4 <= nL`, plus `O(k^2 n_2 L)` for the reads;
* SEP\*: `O(k^2 m_1 L^2) <= O(k^2 nL)`;
* step 3b: `O(B_n^3 log^4 B_n) = O(nL/(K_M k))` per pair for the structures (the LO note's `O(nL/k^2)` is loose by a factor `k`, harmlessly), so `O(k nL)` in all, plus `8 c_g k^2 n_2 L` for the capped reads;
* exact phase: capped at `K nL`.

The constant grows like `k^2` and is absolute for `k <= 128`."

### R-LK-6 (low): verifier coverage of LC-K

*Location.* `verify_506_list_completeness_map.py`, block [M]; §6 "Not checked".

*Problem.* Blocks [G], [H] and [I] test what they claim. [G] covers the bounded-rotation-ambiguity emptiness and constants, which bear only on the row count. [H] covers `R(k)` for every `k <= 128` and the two LO-CP ranges. [I] covers the LO-P suprema and budget. Block [M] has four gaps:

1. The family count is a hard-coded list multiplied by `Q7 = 19`. It does not test whether per-`Q` branches are needed (R-LK-1).
2. "`a_c(k) <= 4.52` iff `k <= 33`" compares only upper brackets. The "only if" half needs the lower bracket at `k = 34`. The claim is true (`a_c(34) > 4.5240`), but it is not shown.
3. The `kappa_k` check (`kap == 18.08 x 52500/3e14`) is an algebraic identity, so it cannot fail.
4. There is no check of step 3b's constant (R-LK-3), of the menu thresholds at `k = 128` (R-LK-2), of the Corollary CF1 range, of Guard M with the exact `c_B`, or of the lower side of `C_SEP`.

`Kof` starts its binary search from a floating-point upper end. It is exact on `850 <= L <= 1000` (checked here against an exact integer square root), but that is not argued.

*Required fix.*

1. In [M], replace the count as in R-LK-1, item 6.
2. Test `a_c(34)` with the lower bracket: `ln_br(...)[0]`.
3. Replace the `kappa_k` identity by checks of the merged uses: `kappa < 98/225`, `98 x 10^6 kappa <= 1`, `(256/9) 2 kappa <= (4.25 x 10^-4)^2`, and the DP factor at `B = 3`.
4. Add `R_3b(k) <= 174`, the R-LK-2 table, and CF1's inequality at `C = 3 x 10^14 a*(k)/4.52`.
5. Use an exact upper end in `Kof`, for example `isqrt(L * L * 3307**L // 3136**L) + 1`.
6. In §6, add these items to the description of [M].

Audit checker blocks [A], [K], [R], [M], [F] and [T] implement all of them.

## What holds

* **Step 1 (budget).** [proved; checker [B]] Five soundness events per rival:
  * cheap and table wins: `e^{1 - eta_c} = delta/(64k)` each;
  * step-3b win: `delta/(64k)`, Lemma TS with `theta = ln(64k/delta)`;
  * menu win: `delta/(8k)`, from the Type C run-time check against `ln(8k/delta)`;
  * exact win: `1/Q`.

  The repair is right. `1/Q = 2^{-s-10} <= 2^{-t-10} = delta/1024`, and `delta/1024 <= delta/(64k)` iff `k <= 16`, so the merged proof used `k <= 16` silently. The budget `1/2 + (k-1)(3/(64k) + 1/1024 + 1/(8k)) + (k-1)/(8k) + (k-1)/(16k^2)` is increasing on `2..128`. It equals `0.7966` at `16` and `0.9191` at `128`, it is at most `1` exactly up to `k = 210`, and it is `0.9036` without step 3b. Only rivals of `S` enter the union bounds: there are at most `k - 1` rivals, since the `k` branches give at most `k` candidates. Aborts of pairs of two near-twins, which the merged DP and M-ELL analyses count over `k^2/2` pairs, cannot hurt `LOTOUR-F`, because a "no decision" between two rivals of `S` changes neither soundness nor completeness for `S`.
* **Step 2 (cheap phase, `kappa_k`).** [proved; checker [A], [K]] The requirement is `(eta_c + 1)/2 + 0.005 + ln(8k/delta) = c_0(k) + 1.5 t ln 2`, with `c_0 > 0`, so the worst case is `t = 3`, which gives `a_c(k)`.
  * `a_c(k) <= 4.52` exactly for `k <= 33`, and `a_c(k) > 4.52` for `34 <= k <= 128` (both rigorous). `a_c(16) in (4.147, 4.148]` and `a_c(128) in (5.187, 5.188]`.
  * `m' >= (C c_B/4)|S|^3 t/L` needs only `C c_B >= 16/3`.
  * With `C >= 3 x 10^14 a*(k)/4.52`, `kappa_k <= 18.08/(3 x 10^14 c_B) = 3.163 x 10^-9`; `c_B = ln 2/(684 v5) = 1.90542 x 10^-5 >= 1/52500`.

  I checked every merged use of `kappa` in the cited notes. Each is an upper bound:
  * Corollary 1 of near-twin-narrow needs `kappa < 98/225`;
  * the M-ELL and step-3b abort needs `7 sqrt(2 kappa) <= 10^-3`;
  * the DP abort needs `(log2(2B) + 1) sqrt(2 kappa)/B <= 9.6 x 10^-5`;
  * Theorem A's last term needs `(16/3) sqrt(2 kappa) <= 4.25 x 10^-4`;
  * defect-pattern's `H^2 < 10^-3`;
  * the lower thresholds `B L > (98/225)/kappa` and `G0/kappa` only grow.

  The only uses of a lower bound on `kappa` are existence statements: that the one-`C` pair is a near-twin for `B >= 4.8 x 10^11` ([tournament-bgl-506.md](tournament-bgl-506.md) §4), and the Theorem P and Corollary P instances of [cross-length-near-twin-506.md](cross-length-near-twin-506.md). Neither LO-F nor the map uses them. Near-twins at `kappa_k` form a subset of the merged near-twins at `C = 3 x 10^14`, and the menu notes are stated under `n >= 3 x 10^14 N*`, which `n >= C N*` implies.
* **Step 3 (Guard M).** [proved; checker [G]] `S` passes when `3 C c_B >= K_M k`. Since `1/(3 c_B) < 17500`, `C >= 17500 k K_M` suffices. Under the promise this also gives `B <= B_n` in step 3b and Proposition 5. The membership cost `K_M k |g|^4 <= nL` and Lemma R's word size `|g| <= (nL)^{1/4}` hold for every `k`.
* **Step 4 (SEP\*).** [proved; checker [G]] `m_1 = ceil(ln(8k/delta)/0.0162)` matches the Hoeffding margin `2 x 0.09^2 = 0.0162` of Lemma V3 at vote error `0.41`. `C_SEP(k) <= 2(g(3) + 1)/(3 x 10^-8)`, which is at most `2.9 x 10^10` for `k <= 16` and at most `3.72 x 10^10` for `k <= 128`. The bound is tight: at `t = 3`, `k = 128`, `m_1 = 557` gives `3.71 x 10^10`.
* **Steps 5–6 (tables, exact phase).** [proved; checker [R]] `R(k) = 4.02/ln 2 + 42 + 6 log2 k`: `71.80` at `16`, `89.594` at `125`, `89.7996` at `128`. The exact-phase supremum is `52 + 4 log2 k`, approached as `t -> 3+` and not attained, and at most `80`. Both match the map.
* **Step 7 (menu, one-marginal range, aborts).** [proved; checker [C], [T]]
  * `a_8(k) = (ln 8k + 1/2)/3 + ln 2`, with `a_8(16) <= 2.478` and `a_8(128) <= 3.171`. The ranges are `L1' >= 5.0 x 10^8` at `k <= 16`, `C = 3 x 10^14`, and `L1' >= 2.9 x 10^9` at `C = C_LO(128)`. The latter needs `lcm <= |S|^2`, `n >= C c_B |S|^4 t/L` (`X5(2)`) and the run-time slack `0.004 t`, all as in [cross-length-near-twin-506.md](cross-length-near-twin-506.md) Theorem M(2).
  * `n_2/|S| > 10^9 t`, so both abort terms are far below `delta/(16k^2)` for every `k <= 128`.
  * The numbers `2.49 x 10^13` and `2.9 x 10^9` hold at `C >= C_LO(128)`. At the smaller `C_LO(125) = 2.1875 x 10^15` they would be `2.44 x 10^13` and `2.87 x 10^9`. The map states them at `C_LO(128)`, which is consistent.
* **Step 8 (time).** [proved] As corrected in R-LK-5.
* **The `k`-free steps.** [proved, by reading] These do not depend on `k`: Lemma 1 on `U2`, Lemma R, Lemma TS soundness, Type C soundness, the first half (`u = ti + 1`, failure `delta/2`), Guard T (`4^L(|g| + 1) <= n`), the menu's per-pair choice, and the one-marginal bound `exp(1/2 - n_2 (98/225)/lcm^2)`. Step 3b's `eta_p = (49/225)/lcm^2` and its grid at `B_n` depend on `k` only through `B_n`, which is covered by step 3.
* **`C_LO(k)`.** [proved; checker [C]] At `K_M = 10^9`, `C_LO(k) = 3 x 10^14` for `k <= 17` and `1.75 x 10^13 k` for `18 <= k <= 128`. The first term is at most `3.443 x 10^14`.
* **Enlarged `C`.** [proved, by reading] No correctness step of LO-F or of the cited menu notes needs `C` bounded above. The only upper uses of `C` are the Lemma U existence statements of [cross-length-near-twin-506.md](cross-length-near-twin-506.md) Corollary P (`C N* < 4^L(B + 1)` at two instances), which the map does not use. The branch constants enter only as `C >= 18 max_q c_q + 1`, and SEP\* and the `X5` slacks (`|S|/n_2 <= 10^-6`, `n_2/|S| > 10^9 t`) only improve as `C` grows. The `K_M <= 10^9` assumption fixes the numerical values only. For a general `K_M` the statements hold with `17500 k K_M`.
* **Proposition LO-CP, Corollaries BL-τ0 and LIST-END.** [proved] They follow at `k <= 128` as the map states, from LC-K's steps 2, 4 and 5 and LO-F(2). LO-CP's per-rival target `delta/(8k)` and the slack `(1 - 10^-6)(1 - 1/C)` are right. `K(L) > 2.494 x 10^13` holds exactly from `L = 906` on (exact integers: `K(905) = 24572952267510`, `K(906) = 25261900833445`). `L^2 V^L` is increasing, so `K` is nondecreasing for every `L`.
* **The map's verifier.** It reruns as stated: `OK: 1249649 checks passed`, exit 0; `--mutate` gives `13/13`, exit 1. Its blocks [G], [H] and [I] test what LC-K and §2.1 claim for them, with the gaps of R-LK-6.

## Audit checker

[verify_506_lc_k_audit.py](verify_506_lc_k_audit.py) (independent of the map's verifier; standard library; exact `Fraction`; `ln` and `exp` bracketed by Taylor series with remainders and bisection, outward dyadic rounding at `2^-160`):

* **[B]** LO-F budget for every `k <= 128` (increasing, `<= 0.920`, `0.7966` at `16`, `0.9191` at `128`, `<= 1` exactly up to `210`, `> 1` on `211..999`), `0.904` without step 3b, `1/1024 <= 1/(64k)` iff `k <= 16`, LO-P split `< 1/4` iff `k <= 129`.
* **[A]** `a_c(k)` with tight brackets, `<= 4.52` iff `k <= 33` with both brackets, the values at `16` and `128`, the requirement on a `t`-grid, and the failure of `4.52 t` at `k = 34`.
* **[K]** `c_B` bracket against `1/52500`, `kappa_k` against the merged value for every `k`, and every merged use of `kappa`, including `B L > 1.377 x 10^8`.
* **[G]** The guard identity and Guard M at the exact `c_B`, and `C_SEP(k)` upper bounds for every `k` and its lower side at `128`.
* **[R]** `R(k)` and its closed form, `52 + 4 log2 k <= 80` (the `t -> 3+` piece dominates), and `R_3b(k) <= 174` above both, with the values at `16` and `128`.
* **[C]** `C_LO(k)` at `K_M = 10^9` for every `k`, the LO-CP ranges, the one-marginal ranges at `C_LO(128)` and (below `2.9 x 10^9`) at `C_LO(125)`.
* **[M]** `c_A` (minimum at `m = 5`), the merged `k = 16` values reproduced, the `k = 128` values of R-LK-2, monotonicity in `k`, `Q_B'`, and the CF1 inequality for every `k <= 128` at the smallest admissible `C`.
* **[T]** Both abort exponents, and `K(L)` by exact integer square roots on `900..1000` with the boundary `906`.
* **[F]** `(C_Q) => (C_{Q+1})` exhaustively on small cases, the map's `125`, and `k = 35` at any fixed `Q7`.
* **[L]** The `C`-independent caps: LO-F at `k >= 211`, LO-P's split from `130` and its total exactly up to `385`, and the exact constant `52 + 6 log2 k` under the modified `Q`.

`--mutate` replaces at least one claim per block by a false variant and fails 167 checks in all ten blocks (`A, B, C, F, G, K, L, M, R, T`), exit 1.
