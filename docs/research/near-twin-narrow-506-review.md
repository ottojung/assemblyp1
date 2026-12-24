# Independent audit: near-twin-narrow-506.md (near-twins at `B > L`, #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `near-twin-narrow-506.md` and `verify_506_near_twin_narrow.py` before repairs (local, not pushed).
**Context read** (branch `optimal-noisy` at `53eaa334`): [tournament-bgl-506.md](tournament-bgl-506.md) and [tournament-bgl-506-review.md](tournament-bgl-506-review.md); [tournament-composition-506.md](tournament-composition-506.md) (Theorem TC, Lemmas 1–2, `TOUR_B`); [m2-plugin-506.md](m2-plugin-506.md) Lemmas 1–2; [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) Lemmas 1–3 and Theorem; [composition3-promise-506.md](composition3-promise-506.md) §1.1 and §X5; [nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md) §1.
**Auditor:** a fresh, independent session on read-only copies in a clean directory; the checker [verify_506_near_twin_narrow_audit.py](verify_506_near_twin_narrow_audit.py) shares no code with the note's verifier. Committed by the coordinating session, which applied the repairs in place afterwards.

## Method

* Every step of Lemmas D and S, both corollaries, Theorem T and §4 was re-derived by hand against the cited lemmas.
* The note's verifier ran (`OK: 22123 checks`, 4269 pairs, minimum `TV lcm/lambda = 1.033`, 0.24 s). Mutations: raising Lemma S's TV bound by 5% gives 53 failures (first `AAC` vs `ACC`), reproducing §5; raising both the TV and `D_B` bounds by 5% gives the same 53 (the `D_B` check alone is never close to tight); coarsening [E]'s rounding gives 45 failures.
* The independent checker (standard library, `python3 -I`, about 20 s): **[F]** brute-force fibres and membership over `ACGT` (`L = 2`: `h <= 7`; `L = 3, 4`: `h <= 6`) and over two letters (`L = 2..5`: `h <= 10`), 3764 members; **[D]** Lemma D: for every word with window-count gcd `d >= 2` (binary `h <= 12`, ternary `h <= 8`) an explicit Hierholzer circuit of `c/d` spells `w_0`, with consecutive overlaps, cyclic windows equal to the circuit's edges and `w_0^d` having counts exactly `c` (4651 cases, 883 with `h/d < L`); every member has gcd 1 and members have pairwise distinct window laws; sanity cases showing each hypothesis is needed (`AAACAC` primitive with gcd 2 at `L = 2`; `AACCAC`/`AACACC` share a fibre and a read law; `AAACAC` has the same window law as `AAC`, failing only the singleton condition); **[S]** Lemma S with exact integer read laws (`q(y) h 60^L` is an integer): `TV >= lambda/lcm` exactly on 26886 pairs (23818 cross-length); on every third pair the first non-vanishing marginal order `m`, `|supp D_J| >= 2^m`, entries multiples of `1/lcm`, and the collapse in `Fraction`; `D_B >= lambda^2/(2 lcm^2)`, Le Cam and `D_B >= TV^2/2` in 60-digit `Decimal`; `m = 1, 2, 3` all occur; tightest TV ratio 1.0333 (`AAC`/`ACC`), tightest `D_B` ratio 1.3987 (`AAAAACCCC`/`AAAACCCCC`); **[T]** the threshold inequality exactly on 120 read-law pairs at `m = 1, 2`, and adversarial table rounding at exactly `1/(2 n_2)` (`Lambda^ >= Lambda - 1`, equality reachable); **[K]** constants in 60-digit arithmetic (`kappa = 3.1629e-9`, threshold `1.37708e8`, `(9/4) C c_B = 1.28616e10`, `4^11 x 3000 = 1.2583e10`, the cap 3000 needed since `4^11 x 3068` exceeds the bound, `4 e k <= 2^8` for `k <= 16`), and Guard T in exact integers on a grid of `B` from 3 to `2^1995`.
* Checker mutations: TV bound raised 5% gives 37 failures; `w_0^{d+1}` gives 4651. Output: `OK: 326833 independent audit checks passed`.

## Item verdicts

### 1. Lemma D: PASS

The gcd argument is right: dividing by `d` keeps the graph balanced and connected (same support), so an Eulerian circuit with `h/d` edges exists. The circuit/word correspondence holds for every circuit length: with `suffix(e_i) = prefix(e_{i+1})` (indices mod `M`) and `w_0` the first letters, induction gives `e_i[j] = e_{i+j}[0]` for `j < L`, with no condition on `M` versus `L`; so `w_0^d` has counts `c_S`. The fibre is over all words of length `h` (composition3 §1.1; the BEST count of composition Lemma 2), so a non-primitive `w_0^d` in it makes it non-singleton. In the distinct-law step, `h | h' gcd(c_S) = h'`, and the cases `r = 1`, `r >= 2` are correct.

### 2. Lemma S: PASS

nstar6's Lemma 1 (support) and Lemma 2 (collapse) use only total mass zero and vanishing lower marginals, never equal lengths; `D != 0` comes from Lemma D; both are re-verified at different lengths. The `1/lcm` granularity, data processing through the product channel, `(1/2)(2 lambda)^m/lcm >= lambda/lcm`, Le Cam's `TV <= sqrt(1 - BC^2)` and `D_B >= TV^2/2` are all right. The TV bound is nearly tight at `m = 1`.

### 3. Corollaries 1 and 2: PASS with repair R-NT-1

Corollary 1 is correct for every `h >= L` and settles R-BG-9. Corollary 2 follows from Lemma S and `lcm <= B^2`; `(98/225)/kappa = 1.37708e8`, so `1.377e8` errs on the safe side. **R-NT-1:** the `O(nL)` claim below the threshold holds under the promise; say so, and say that `kappa` and the threshold are computed at `C = 3 x 10^14`.

### 4. Theorem T: PASS with repairs R-NT-2, R-NT-3, R-NT-4

The threshold inequality, its combination with Lemma 1's proof (every `g in G \ {S}` is in `C_B`), the `delta` split (`4 e k <= 173.9 <= 2^8`, eight legal halvings, `N*(delta'') <= 3^8 N*(delta)`), table accuracy (`|Lambda^ - Lambda| <= 1`, exact antisymmetry) and the worst-case cost (`O(k 4^L B L) <= O(k nL)` tables, `k 4^L <= k n` memory, `O(L)` indexing, `O(k^2 n_2)` contests; Guard T is tested, so this holds for every `n`) are correct.
* **R-NT-2.** An index in `[0, 4^L)` takes `O(1/c0)` words, not "one word"; evaluate Guard T by bit-length comparison in `O(1)`.
* **R-NT-3.** Item 3's chain wrote `4^11 B^3 L <= 1.29 x 10^10 B^3`, but the bound to beat is `1.286 x 10^10 B^3`; the correct step is `4^11 x 3000 = 1.258 x 10^10`. The conclusion stands and the cap 3000 is needed. State `C = 3 x 10^14` in the promise.
* **R-NT-4.** Replace "far below Theorem TC's first-half term" by "`C < 3 x 10^14` unchanged", since domination depends on the branch constants.

### 5. Section 4 and the ledger: PASS with repairs R-NT-5, R-NT-6, R-NT-7

No overclaims. **R-NT-5 (sharpening):** with a time cap on the exact phase, `TOUR2_B` is worst-case `O(nL)` and still correct with probability at least `1 - delta` for every truth without a near-twin (its correctness uses only `E` and E4, on which the exact phase never runs); so below the `B L` threshold it is correct for every truth and worst-case `O(nL)`. Restate the open regime as "the truth has a near-twin and Guard T fails". **R-NT-6:** give the sharper necessary condition `L > 1.5 log2 B + 16.8 - 0.5 log2 L`. **R-NT-7:** `O(L^2)` per read in idea (b) is `O(nL^2)` in total.

### 6. Verifier: PASS with repair R-NT-8

The verifier is meaningful and its mutation claim reproduces. **R-NT-8:** §5 overstated [A]'s range (binary `L = 2` only up to 7), called [B]'s float read laws "exact", [E] rounded four times finer than Theorem T's accuracy, [D]'s read-term check is trivial, and Lemma D's circuit step is not checked by the note's verifier (the audit checker covers it).

### 7. R-NT-9 (optional remark)

Pinsker on the same marginal gives `KL >= (1/2)(4 lambda^2)^m/lcm^2`, removing the exponential factors in nstar5's general proportional bound and nstar7's Theorem 1. It does not give (US). Record it as a remark without changing those notes' labels.

## Repairs

* **R-NT-1.** Corollary 2: "under the promise"; `kappa` at `C = 3 x 10^14`.
* **R-NT-2.** Index word size `O(1/c0)`; Guard T by bit lengths.
* **R-NT-3.** Item 3 arithmetic `4^11 x 3000 = 1.258 x 10^10 < 1.286 x 10^10`; state `C`.
* **R-NT-4.** "`C < 3 x 10^14` unchanged".
* **R-NT-5.** Time-capped `TOUR2_B`; open regime restated.
* **R-NT-6.** Sharper necessary condition in §4.
* **R-NT-7.** §4(b) gives `O(nL^2)`, not `O(nL)` alone.
* **R-NT-8.** §5 wording of [A], [B], [D], [E].
* **R-NT-9.** Optional remark on nstar5/nstar7.

## Overall verdict

**PASS with repairs R-NT-1..R-NT-9.** No real error. Lemma D (including the circuit correspondence for `h/d < L`), Lemma S (including the transfer of nstar6's lemmas to different lengths), Corollaries 1–2 and Theorem T are correct. One arithmetic step was mis-written with its conclusion intact (R-NT-3); word sizes need the `c0` scaling (R-NT-2); §4 should add the time cap (R-NT-5); the verifier's description overstated three parts (R-NT-8).

## Ledger

**Question.** Are Lemma D, Lemma S, Corollaries 1–2, Theorem T and §4 of near-twin-narrow-506.md correct, and are the verifier's checks real?

**Result.** PASS with repairs. Members of `C_506(L)` have coprime window counts and distinct window laws; any two satisfy `TV >= lambda/lcm` and `D_B >= (98/225)/lcm^2`; same-length members are never near-twins; near-twins need `B L > 1.377 x 10^8`; under Guard T, `TOUR3_B` is correct with probability at least `1 - delta` and worst-case `O(nL)`; with a time cap, `TOUR2_B` is worst-case `O(nL)` for truths without a near-twin. Open: truths with a near-twin when Guard T fails.

**Epistemic class.** Audit of proofs (re-derived by hand); exact finite checks (integer and `Fraction` read laws, the circuit construction, fibres over `ACGT`); high-precision numerics; exact-integer Guard T grid; judgement on R-NT-9.

**Evidence.** The note's verifier (`OK: 22123`, mutation reproduced); the independent checker (`OK: 326833`, mutations caught).

**Failed approaches** (attacks that did not succeed): a counterexample to the circuit correspondence with `h/d < L`; a cross-length member pair violating `TV >= lambda/lcm`; a failure of the support or collapse lemma at different lengths; a `delta`-split failure for `k <= 16`; a point in the stated Guard T region where it fails; an `O(nL)` violation under Guard T for small `n`.

**Recommended next packet.** Apply the repairs (done in place); record R-NT-9; then the structure of cross-length near-twins (idea (b) of §4) with an `O(L)`-amortized likelihood evaluation.
