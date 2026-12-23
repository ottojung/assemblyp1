# The `B`-known variant of milestone 2: one concrete `O(nL)` selector and the exact `X7'`-`X10'` dependency list (#506, exactly `epsilon = 1/20`)

Status: **research note: algorithm design and dependency reconciliation; no new branch, no leaf upgraded, no milestone completion, no lower bound.** Session 51, 2026-12-23, branch `research/506-s51-knownb-20261223`, based on `origin/optimal-noisy` at `a1e7b5a1`. Exactly `epsilon = 1/20` symmetric substitution; no other noise rate is considered. It reuses the composition of [composition3-promise-506.md](composition3-promise-506.md) (audited in [composition3-audit-506.md](composition3-audit-506.md)) and of [shared-verify-composition-506.md](shared-verify-composition-506.md) (audited in [shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)), reads every branch in the repaired/audited form recorded by the [M2 gap map](m2-gap-map-506.md), and follows [m2-plugin-506.md](m2-plugin-506.md) with its independent audit [m2-plugin-506-review.md](m2-plugin-506-review.md) (repairs `R-M2PL-1..6` in force). No Lean, no manuscript change, no general lower bound. The controlling scope lock is [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Verdicts

| Deliverable | Status |
|---|---|
| One concrete `O(nL)` algorithm for the `B`-known variant | **YES** (Algorithm `A_B`, §2: composition3's five branch families, no dispatch ceiling `U`, no `B = L` gate) |
| Worst-case word-RAM time `O(nL)` for `n >= 1` including preprocessing and output | **PROVED here** (Theorem 1: guards `O(1)`, a fixed number of `O(nL)` branch calls and verifications, output written inside the branch bound) |
| Exact `X7'`-`X10'` obligations it needs | **X7' on `R3`, X8' on `R2`, X9' on `R1`, X10' on `R0`**, each with all four parts (home-class coverage, read count `c_q N*`, (P-complete), (P-sound)), plus the shared verifier `VERIFY_u`; `X6'` is already `PROVED-AUDITED` (E09) |
| Current status of those four | **all OPEN** (E10, E13, E16, E18); each has audited subclasses, listed in §3 |
| Error guarantee `N_A <= C N*` | **CONDITIONAL** on those four; **unconditional only on the audited union** `{L < 400} u R4 u W_R1 u H_gamma3` (C = 2^4149, short-read composition; C = 3.5 x 10^14 on `R4 u W_R1 u H_gamma3` at `L >= 400`) |
| At `C = 3` | **NOT ATTAINED** by this route (exact obstruction in §4.3); `C = 3` is a theorem only for the unrestricted length-blind plug-in (Theorem P) |
| Milestone 2 complete | **NO** |

Epistemic reading: the algorithm and its runtime are proved here; the error bound is an implication from Definition P and the audited selector arithmetic; every branch status is imported from the merged record, not re-proved here.

## 1. The `B`-known target and what it changes

### 1.1 Setting

Fix `L >= 2`. `C_506 = C_506(L)` is the class of primitive circular DNA words `S` of length `h = |S| >= L` with singleton own-length `L`-spectrum fibre; branching is allowed. Reads are `n` iid oriented uniform-start length-`L` windows of `S`, each coordinate substituted with probability `1/20`: `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`. The estimator receives `n`, `L`, `delta` and the reads. `N*(B,L,delta)` is the minimax requirement of composition3 §1.2: the comparator may depend on `B`, `L`, `delta` and `m`, but not on `h`.

### 1.2 The `B`-known target

**Definition (`B`-known variant).** An algorithm `A_B` receives `B >= L` in addition to `n`, `L`, `delta` and the reads, never `h`. Let `N_{A_B}(B,L,delta)` be the least `n` at which its supremum error over `{S in C_506 : |S| <= B}` is at most `delta`. The target is

```
N_{A_B}(B,L,delta) <= C N*(B,L,delta)   uniformly in B >= L and 0 < delta <= 1/8,
```

with worst-case `O(nL)` word-RAM work for `n >= 1` (`O(nL + L)` at `n = 0`). As everywhere in the record, this is the integer-threshold form: the theorem below guarantees error at most `delta` for every `n >= C N*`, hence `N_A <= ceil(C N*) <= (C+1) N*`; the `+1` is absorbed in every displayed constant (it is the `+1` of the short-read `2^4149` bookkeeping, §4.2).

This is exactly the known-bound `O(nL)` problem of Proposition R item (b) in [m2-plugin-506.md](m2-plugin-506.md) §5. The item (a) of Proposition R becomes trivial when `B` is known: take `N~ = N*`, `K = 1`; `B_hat = B` is computed in `O(1)` because `n >= N*(B,L,delta)` under the promise. Hence

* the uniform `B > L` upper bound `X5(5)` (gap-map leaf `O8`, E08) is **not needed** on this route;
* the length-estimation factor `3` of Theorem P and the search over `B` disappear;
* what remains is exactly the `O(nL)` known-bound algorithm.

The `B`-known comparator already knows `B` by the definition of `N*`, so the yardstick is unchanged. Note also that with `B` known and unlimited time the minimax comparator itself gives `N_{A} <= ceil(N*) <= N* + 1` (the integer ceiling), hence `N_A <= 2 N*` because `N* >= 1` (no reads cannot separate the rotation classes `A^{L-1}C` and `A^{L-1}G`, both in `C_506`). This is the `+1` ceiling recorded in the shared-verify audit; it is not an `O(nL)` algorithm.

### 1.3 What changes in the composition, and what does not

Changes (all from `B` being an input):

1. the dispatch ceiling `U` of `X1'` is removed; `X1'` is not used at all;
2. the `B = L` gate `n >= G_= L (ti+b)` is removed;
3. the branch family may be pruned to the regimes that intersect `[L, B]` (§2.3);
4. the terms `(4/3)G/c_B` and `4 G_= / c_=` disappear from the constant;
5. `X5(5)`/`O8` and the two-sided bound `N~` disappear.

Unchanged: the five home classes and the partition `X4`; the definition of `(P-complete)` and `(P-sound)`, including that `(P-sound)` quantifies over **every** truth `|S| <= B` and not only over the branch's home class; the yardstick `N*`; the selector `X3'`; the confidence conversion `X2'`; the lower bounds `X5(1)-X5(4)` used to keep the guards inactive.

## 2. The algorithm

### 2.1 Algorithm `A_B`

The following is composition3 §2.2 with the `U` ceiling and the `B = L` gate deleted and with `B` supplied. `VERIFY_u` is the shared Definition-V verifier of [shared-verify-composition-506.md](shared-verify-composition-506.md) §2.2 (tag set including the `SHORT` tag 10 of [short-read-shared-verify-506.md](short-read-shared-verify-506.md)).

```
A_B(reads Y_1..Y_n; L, B, delta):
  # ---- 0. guards (deterministic) ----
  if n = 0: return A^L                       # O(L)
  t  := log2(1/delta)                        # O(1) for a fixed-width delta; else use s_conf (below)
  if t > n: return A^L                       # O(1)
  if n < L: return A^L                       # O(L)
  ti := ceil(max(3,t))                       # O(1) for a fixed-width delta
  # ---- 1. branch schedule: every branch whose home class meets [L,B] ----
  F  := ( out_6, out_7, out_8, out_9, out_10 )   # fixed order; see §2.3
  s  := ceil(log2(|F|+1))                    # s <= 3 for the conditional F, s <= 4 for k <= 9
  u  := ti + s
  # ---- 2. selector (X3') ----
  for q in F in the fixed order:
      out := q(reads, L, u)                  # O(nL) per branch
      if out = (g, C) and VERIFY_u(C, reads, L):   # O(nL)
          return g
  return A^L                                # O(L)
```

`out_6`-`out_10` are the branches of `X6'`-`X10'`: the dense prefix `G*` (`R4`), the monotone-lap family (`R3`), the middle-band family (`R2`), the near-full family (`R1`), and the full-read family (`R0`). No branch is given `B` or `h`; only the schedule uses `B`.

`F` is an instantiation parameter and every scheduled call is counted in `k`:

* conditional instantiation of §4.1: one branch per regime is assumed, `k <= 5`, `s <= 3`;
* audited instantiation of §4.2: at `L < 400`, the `SHORT` branch on `R0 u R1 u R2 u R3` and `G*` on `R4` (`k = 2`, `s = 2`); at `L >= 400`, `G*`, `B_R1*`, `B_gamma3` on `R4`, `W_R1`, `H_gamma3` (`k = 3`, `s = 2`);
* shared-verify family of §4.1: `k <= 9`, `s <= 4`.

All are below the `k <= 16` design cap, so `s <= 5` and the factor `5^{ceil((1+s)/2)}` is at most `125`. The concrete audited instances are `G*`, `B_R1*`, `B_gamma3` (and `SHORT` at `L < 400`), see §3.

**Confidence encoding.** If `delta` is a fixed-width word, `t = log2(1/delta)` and `ti` cost `O(1)`. The merged operational model (clean-operational-minimax-506.md, "Operational model") supplies `s_conf = ceil(log2(1/delta))` on the confidence tape instead; then set `ti := max(3, s_conf)` and `u := ti + s` directly. Since `2^{-s_conf} <= delta`, `t <= s_conf <= t+1`, and `N*` is monotone in `delta`, every inequality of Theorem 2 holds with `t` replaced by `s_conf`; no arbitrary-precision logarithm is computed.

### 2.2 Theorem 1 (runtime, proved here)

**Theorem 1.** For every input with `n >= 1`, `A_B` runs in worst-case `O(nL)` word-RAM operations with words of `Theta(log(nL+2))` bits, including preprocessing, guards, verifications and writing the output; at `n = 0` it runs in `O(L)`.

*Proof.* The guards are `O(1)` after saturation (and `O(L)` for the `n = 0` output). `|F| <= 16` by the design cap, so `s` and `u` are `O(1)` words. Each branch call is `O(nL)` by the branch's work clause (Definition P; for the audited branches the cited theorems), and each `VERIFY_u` call is `O(nL)` by Theorem 2.2 of [shared-verify-composition-506.md](shared-verify-composition-506.md) (audited). The selector is a fixed loop over at most `16` branches; the output word is written inside the accepting branch's `O(nL)` work bound (composition3 §2.4). No `U`, `K` or `K4` is computed. ∎

At `n < L` the algorithm returns `A^L`; this is what forces the constant to be large enough for the guards to be inactive under the promise (§4.3).

### 2.3 The pruning variant (optional, exact conditions)

Because `B` is known, a branch whose home class does not meet `[L, B]` can be skipped without changing the error bound: `(P-complete)` is only invoked at truths of the home class, and skipping removes a `(P-sound)` charge. By `X4` (PROVED-AUDITED, E06), with `H_q` the regime sets,

| Regime | Nonempty in `[L, B]` iff | Reason |
|---|---|---|
| `R0` | always | `L <= B` |
| `R1` | `L >= 6` and `B >= L+1` | an integer exists in `(L, 6L/5)` iff `6L/5 > L+1` |
| `R2` | `ceil(6L/5) < K` and `B >= ceil(6L/5)` | smallest integer in `[6L/5, K)` |
| `R3` | `B >= K` | `K < K4` |
| `R4` | `B >= K4` | by definition |

Two boundary facts are exact: `R1` is empty for every `B` when `L <= 5`, and `R2` is empty for every `B` at `L = 5` (where `K = 6 = 6L/5`). The pruning is not needed for Theorem 1; it only lowers `|F|` (and hence `s`) for small `B`, e.g. `|F| = 1` at `B = L`. The conditions are checked in block [A] of the companion verifier for `B <= min(K4-1, K+30, 3000)` and for every `B` in `[L, K4+1]` in the independent audit verifier. If `K4` is not computed, the conservative gate `B >= 64K` (valid since `K4 >= 64K`) may replace `B >= K4`: it never skips an inhabited `R4`, though it may schedule `R4` when `B in [64K, K4)`. `K` is computable by binary search over `O(L)`-bit integers in `O(L^2)` word operations (composition3 §2.4), which is `O(nL)` for `n >= L`.

## 3. The exact dependency list

`A_B` with the full family needs the following. "All four parts" means: home-class coverage, read count `N_q <= c_q N*`, `(P-complete)`, `(P-sound)`, and `O(nL)` work. In the status column, `imported-audited` is the gap map's PROVED-AUDITED (a complete argument with an independent audit PASS, repairs applied) and `open` is OPEN (no proof at the stated scope).

### 3.1 The four open obligations

| Obligation | Home class | What `A_B` needs | Current status | Entry |
|---|---|---|---|---|
| `X7'` | `H_7 = R3 = {K <= h < K4}` | all four parts on the full `H_7` | **OPEN** | E10 (O1) |
| `X8'` | `H_8 = R2 = {6L/5 <= h < K}` | all four parts on the full `H_8` | **OPEN** | E13 (O2) |
| `X9'` | `H_9 = R1 = {L < h < 6L/5}` | all four parts on the full `H_9` | **OPEN** | E16 (O3) |
| `X10'` | `H_10 = R0 = {h = L}` | `(P-complete)` on `R0`; `(P-sound)` on the slice `B = L` for the `h = L` truths plus the `|S| > L` guard half (`E20`, audited); `B`-monotonicity extends the slice to every `B` | **OPEN** | E18, E20, E22, E23 (O4/O5) |

The statuses are the gap map's labels of the newest audited statements, not of the first note that stated them. The subclasses listed inside each item are representative, not exhaustive; the linked entries are the authority. What is proved inside each is (all imported from the gap map):

* **`X7'`** (`R3`, OPEN on `Res400`): `h`-correct on `(D)+(A)-(E)` (E11); `(P-complete)`/promise-certified at `Q = 2` (E12, E28); at every fixed `Q`, both halves on `H7^Q` (E31, E32); extended span-`p`, strip, single-cycle and multi-cycle arms on their named subclasses (E33-E39). No branch covers all of `H_7`; `(P-sound)` for the general case is open. The latest merged `O1` notes keep the leaf OPEN.
* **`X8'`** (`R2`, OPEN on `R2_open`): `h`-correct on `W_band` (E14); `H_gamma3` covered by `B_gamma3` (E15, full in the shared composition). The residual `R2 \ H_gamma3` has no branch, no certificate, no `(P-sound)`. The merged latest note is [x10-o2-coverage-506.md](x10-o2-coverage-506.md) (boundary/obstruction only, `O2` stays OPEN).
* **`X9'`** (`R1`, OPEN): `(P-complete)` on `W_R1` only (E17); several subclasses are `h`-correct without a certificate. No branch covers all of `R1`, no `(P-sound)`. The merged latest note is [x10-o3-kuniform-506.md](x10-o3-kuniform-506.md) (a `k`-uniform `S0` bound is refuted; `O3` stays OPEN).
* **`X10'`** (`R0`, OPEN): the `H_R1` slice is `(P-complete)` and slice-`(P-sound)` (E19, E29, [x10-decoder-506.md](x10-decoder-506.md) Theorems R12-C/R12-S); the guard half for `|S| > L` is supplied for `Psi_long` (E20); the `Psi_U` accept-side `(Q)` chain is proved (E40-E42) but its runtime `E43` is OPEN; `O4` (decoder remainder, E22) and `O5` (slice `(P-sound)`, E23) are OPEN. So the exact remaining content is `(P-complete)` on `R0` plus the slice `(P-sound)` at `B = L`; the `h > L` half of `(P-sound)` is the audited guard `E20` (with `SG-2L`), so slice plus guard is the full `(P-sound)` for a branch whose verified output has `|g| = L` (gap map §3 O4 entry). The merged latest `O5` note is [x10-o5-massfix-506.md](x10-o5-massfix-506.md) (the corrected bound does not close the window).

### 3.2 The surrounding obligations

| Obligation | Status | Used for |
|---|---|---|
| `X6'` (`R4`, dense) | **PROVED-AUDITED** (E09; [dense-long-read-sound-506.md](dense-long-read-sound-506.md) Theorems 5.1, 6.1 with repairs, [dense-long-read-sound-audit-506.md](dense-long-read-sound-audit-506.md)); composed unconditionally in shared-verify Theorem 4.4 | covering `R4` |
| `X4` regime partition | **PROVED-AUDITED** (E06) | coverage, pruning |
| `X3'` selector | **PROVED-AUDITED** (E05) | the loop |
| `X2'` confidence conversion | **PROVED-AUDITED** (E04) | `u = ti + s`, factor `5^{ceil(s'/2)}` |
| `X5(1)-X5(4)` | **PROVED-AUDITED** (E07) | guards `n >= L`, `n >= t` |
| `VERIFY_u` (Definition V) | **PROVED-AUDITED** (E26; shared-verify Theorem 2.2) | certificate check |
| `SHORT` tag 10 (`L < 400`) | **PROVED-AUDITED** promise-certified on `R0 u R1 u R2 u R3` at `L < 400`, `C_0 = 2^4096`, `c_q = 2^4140` ([short-read-shared-verify-506.md](short-read-shared-verify-506.md), audit PASS with repairs) | covers `L < 400` without `X7'`-`X10'` |
| `X1'` dispatch | **NOT NEEDED** (no `U`) | - |
| `X5(5)` (`O8`) | **NOT NEEDED** (no `B_hat` search); stays OPEN (E08) | - |
| `O7` shared `(P-sound)` self-check | **NOT REQUIRED** as an extra item: it is a possible shortcut for the `(P-sound)` halves of `X7'`-`X10'`. OPEN (E27); the audited partial `Psi^sharp` gives `(P-sound)` at `C_0 = 2^203` but `(P-complete)` only on the rigid `B = L` `R1` slice ([psound-selfcheck-506.md](psound-selfcheck-506.md)); the merged O7 notes (e.g. [x10-o7-combined-506.md](x10-o7-combined-506.md)) keep it OPEN | optional |

### 3.3 The sharpest honest summary of the dependency list

`A_B`'s error guarantee needs **exactly** `X7'`, `X8'`, `X9'`, `X10'` in full (with `X6'` already discharged), plus the already-proved selector interface `X2'`, `X3'`, `X4`, `X5(1-4)` and `VERIFY_u`. It does **not** need `X1'`, `X5(5)`, or `O8`. None of the four is proved; the algorithm is therefore `O(nL)` (Theorem 1) but not yet proved to satisfy `N_A <= C N*` for all truths.

## 4. Constants

### 4.1 The conditional constant

**Theorem 2 (conditional composition, proved here from Definition P).** Let `F` be a finite family of branches that are promise-certified in the sense of Definition P, with home classes `H_q` covering `C_506`, constants `c_q`, `C_0,q` and `O(nL)` work, and let `k = |F|`, `s = ceil(log2(k+1))`, `u = ti + s`. Then for every `L >= 2`, `B >= L`, `0 < delta <= 1/8`, every `S in C_506` with `|S| <= B` and every

```
n >= C(F) N*(B,L,delta),
C(F) = max{ 10^8, 5^{ceil((1+s)/2)} c_q, 5^{ceil((1+s)/2)} C_0,q  for every q in F },
```

`A_B` is not a rotation of `S` with probability at most `delta`.

*Proof.* `t = log2(1/delta) >= 3`, `ti = ceil(t) >= t`, `u = ti+s`. Guards: by `X5(2)` (for `B > L`) `N* >= c_B B^4 t/L >= c_B L^3 t`, and by `X5(3)` `N* >= c_= L(t+ln L)`; with `C >= 10^8 >= 1/c_=`, `n >= C N* >= L` and `n >= t` in both cases (the exact inequalities are in block [D] of the verifier with `c_B = 1/52500`, `c_= = 10^{-8}`). Read counts: by `X2'(c)`, `N*(B,L,2^{-u}) <= 5^{ceil((u-t)/2)} N*(B,L,delta)` with `u - t <= 1 + s`, so `N_q <= c_q N*` and `C_0,q N*(2^{-u}) <= n`. Union bound: `(k+1) 2^{-u} <= 2^{-t}` because `2^s >= k+1` (`X2'(b)`). Coverage: every `S` lies in some `H_{q*}`. The selector `X3'` then errs with probability at most `(k+1)2^{-u} <= delta`. ∎

This is composition3 Theorem 3.1'' / shared-verify Theorem 4.6 with the `U`- and gate-dependent terms removed; no new selector argument is claimed.

**Instantiations.** With the merged constant envelope `c_q, C_0,q <= 1.4 x 10^13` (the shared-verify envelope of the branches that fit Theorem 4.6; it is not universal: the merged `ADM` branch has `c_q = 10^18` and `C_0 = 2^205`, so it is registered only at the larger `2^4149`):

| `k` | `s` | `5^{ceil((1+s)/2)}` | `C(F)` |
|---|---|---|---|
| 5 (one branch per regime) | 3 | 25 | `25 x 1.4 x 10^13 = 3.5 x 10^14` |
| 9 (shared-verify family) | 4 | 125 | `125 x 1.4 x 10^13 = 1.75 x 10^15` (the merged display is `2 x 10^15`) |

At `B = L` only `R0` is inhabited; with the `V` branch alone (`k = 1`, `s = 1`, factor 5, `c_V = 2 x 10^12`) the constant is `10^13` for the class `H_V` it covers, which is a proper subset of `R0` (the audited two-branch `B = L` composition has `C_BL = 3 x 10^14`, Corollary 4.5, with the conservative factor `125`).

### 4.2 The unconditional part on the audited union

With the currently audited branches (`SHORT` at `L < 400`, `G*`, `B_R1*`, `B_gamma3`):

* `N_{A_B} <= 2^4149 N*` on `{L < 400} u R4 u W_R1 u H_gamma3` (the merged short-read composition, Theorem 5.2 of [short-read-shared-verify-506.md](short-read-shared-verify-506.md), audited; it is an upper bound: the `B`-known family `{SHORT, G*}` at `L < 400` has `k = 2`, `s = 2`, and `25 x 2^4140 < 2^4149` by Theorem 2, and the length-blind estimator of that composition can be run by a `B`-known algorithm that ignores `B`);
* on `R4 u W_R1 u H_gamma3` at `L >= 400`, the shared-verify Theorem 4.4 is unconditional with the displayed `C = 2 x 10^15`; the same proof with `k = 3` uses factor `25` instead of `125`, so the exact bookkeeping gives `C = 3.5 x 10^14` (constant refinement only; the proof is the audited one).

These are correct but cover a proper subset of `C_506`.

### 4.3 Why `C = 3` is not attained

1. **Branch constants (exact).** Any selector using a branch with constant `c_q` at `k` branches has `C >= 5^{ceil((1+s)/2)} c_q >= 5 c_q`. Every audited branch has `c_q >= 215040000`, so `C >= 5 x 215040000 = 1075200000 > 3`; when `R4` is inhabited (`B >= K4`) the dense branch gives `C >= 25 x 2^42 = 109951162777600 > 3`. To reach `C = 3` with this architecture one would need `c_q, C_0,q <= 3/125 = 0.024` at `k <= 9` (`s = 4`; at `k = 5`, `s = 3`, the threshold is `3/25 = 0.12`), far below every current branch.
2. **Guards (proved lower bound, not a proof of failure).** At `C = 3` the guard lemma is not available from the proved bounds: `3 x 10^{-8} x L(t+ln L) < L` for every `t+ln L < 10^8/3`, so the `X5(3)` lower bound does not force `n >= L`. Whether `n >= L` holds under the promise at `C = 3` is open; a small-`n` branch would have to be supplied and proved.
3. **No impossibility.** No lower bound proves that an `O(nL)` algorithm cannot reach `C = 3` (or `C = 1`). The unrestricted `B`-known minimax comparator reaches `C = 1` up to the `+1` integer ceiling (`N_A <= ceil(N*) <= N*+1 <= 2N*`), but it is not `O(nL)`.

So the sharpest honest statement is: **`O(nL)` and `N_{A_B} <= C N*` is proved with `C = 2^4149` on the audited union and is conditional with `C = 3.5 x 10^14` (or `2 x 10^15` for `k <= 9`) on `X7'`-`X10'`; `C = 3` is not attained by this route, and no lower bound excludes it for another.**

## 5. What remains

In dependency order:

1. **`X10'` on `R0`** (`O4` decoder remainder `RES \ H_R1`, `NP1-home \ VC`; `O5` slice `(P-sound)`): an `O(nL)` decoder for all primitive length-`L` words at `Theta(L(t+ln L))`, a certificate accepted by `VERIFY_u`, and slice `(P-sound)` at `B = L`. The `H_R1` slice, the `Psi_long` guard half and the `(Q)` chain are already audited.
2. **`X7'` on `R3`**: a correct general branch on `Res400` (the fixed-`Q` and arm machinery is audited), then a certificate and `(P-sound)`.
3. **`X8'` on `R2_open = R2 \ H_gamma3`**: a correct branch, a certificate, `(P-sound)`.
4. **`X9'` on `R1 \ W_R1`**: a branch covering all of `R1 \ W_R1` (including `L >= 400`), then `(P-sound)`.
5. Optionally **`O7`**: one shared `O(nL)` `(P-sound)` self-check with a `B`-scaled separation lemma, which would discharge the `(P-sound)` halves at once.
6. **Constants**: `C = 3` needs new branches with `c_q, C_0,q <= 3/125` (none exists) and a guard argument or a small-`n` branch.

`L < 400` is covered by the audited `SHORT` tag 10, so items 1-4 are needed on `L >= 400`.

## 6. Finite verifier

[`verify_506_knownb.py`](verify_506_knownb.py) (standard library only, exact integers and `Fraction`s, no floating point in any decision) checks in its default run, with the count pinned at `16708`:

* **[A]** for `L = 2..40`: `K >= 6L/5`, `K4 >= 64K`, exactly one regime per swept `h` with the table matching the defining predicates, and the nonemptiness set over `B` compared with brute force for `B <= min(K4-1, K+30, 3000)`; the `R4` boundary is checked against the closed form only (the independent audit verifier [verify_506_knownb_audit.py](verify_506_knownb_audit.py) sweeps every `B` in `[L, K4+1]` for `L = 2..300`); the boundary facts `K in R3`, `K4 in R4`, `K4-1 in R3`, `R1` empty for `L <= 5`, `R2` empty at `L = 5`;
* **[B]** for `k = 1..16`: `2^s >= k+1` and `s <= 5`; for integer `t = 3..10` the exact union bound `(k+1)2^{-(ti+s)} <= 2^{-t}`; for `t = 21/7..70/7` the `ti` inequalities `t <= ti <= t+1`, `3 ti <= 4 t`; the factor tables `5^{ceil(s'/2)}` for `s' = 0..6` and `s = 1..5`;
* **[C]** the constant bookkeeping: `25 x 1.4e13 = 3.5e14 <= 2e15`, `125 x 1.4e13 = 1.75e15 <= 2e15`, `5 x 2e12 = 1e13`, `3 < 25 x 2^42`, `3 < 5 x 215040000`, the `3/125` threshold, and `2^4149` for the short-read constant;
* **[D]** guard inactivity at `C = 3.5e14`: `C c_B = (2/3)10^10`, `C c_= = 3.5 x 10^6`, and for `L = 2..400`, `t in {3,4,8,100}` the four inequalities from `X5(2)`/`X5(3)`; and that `C = 3` fails them at the proved lower bound;
* **[E]** the `epsilon = 1/20` channel: probability rows, entries in `[0,1]`, `1-4 eps/3 = 14/15`, determinant `(14/15)^3`;
* **[F]** the `B_hat` step on a monotone model: for `C in {1,3,10^8}` and every `B_0`, `B_0` is admissible at `C N*(B_0)` and the largest admissible index is exact (this checks the m2-plugin reduction; `A_B` itself uses `B_hat = B` directly).

`--mutate` applies 12 semantic mutations (wrong regime gate, `s` one below `ceil(log2(k+1))`, wrong factor table, wrong substitution rate, inflated branch envelope, a branch small enough for `C = 3`, `C = 3` replaced by `10^8` in the guard probe, wrong yardstick exponent) and requires all to be caught; it prints `OK: 12/12 semantic mutations caught`. The script checks finite arithmetic only: the analytical steps are Theorem 2 and the audited branch theorems.

## 7. Ledger

**Question.** For the `B`-known variant of milestone 2 (the algorithm is given `B`, target `N_A <= C N*` uniformly in `B >= L`, `0 < delta <= 1/8`, worst-case `O(nL)`), design one concrete algorithm reusing composition3's branches, and state exactly which `X7'`-`X10'` obligations it needs with their current statuses, and what remains to reach `C = 3` or an explicit larger `C`.

**Result.** The algorithm `A_B` of §2 is the composition3/`VERIFY_u` selector with the dispatch ceiling and the `B = L` gate removed and `B` supplied; it is worst-case `O(nL)` (Theorem 1). Its error bound needs exactly `X7'` (`R3`), `X8'` (`R2`), `X9'` (`R1`), `X10'` (`R0`) in full, each currently **OPEN** (with the audited subclasses listed in §3); `X6'` is `PROVED-AUDITED`, and `X1'`, `X5(5)`/`O8` are not needed. If the four are proved with constants in the merged envelope, `N_{A_B} <= 3.5 x 10^14 N*` for `k = 5` (or `1.75 x 10^15`, displayed as `2 x 10^15`, for `k <= 9`); unconditionally, `N_{A_B} <= 2^4149 N*` on `{L<400} u R4 u W_R1 u H_gamma3`, and `<= 3.5 x 10^14 N*` on `R4 u W_R1 u H_gamma3` at `L >= 400`. `C = 3` is not attained by this route (exact branch-constant obstruction `>= 25 x 2^42` on `R4`), and no lower bound excludes it for another algorithm. Milestone 2 is not complete.

**Epistemic class.** Algorithm design and composition (Theorem 1 proved here; Theorem 2 proved here as a conditional implication from Definition P and the audited selector lemmas); imported statuses are the gap map's labels of audited notes; exact finite arithmetic in the companion verifier. Not an audit, not Lean, not a lower bound.

**Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`; single-strand oriented uniform-start common-length reads; `N*` with a comparator that knows `B` but not `h`; Definition P with Definition V; the `k <= 16` design cap with every scheduled call counted; the audited branch statements at their repaired scopes.

**Evidence.** The proofs of §§2 and 4; the merged notes and audits cited in §3 (gap map entries E04-E10, E13-E23, E26-E32, E40-E43); [verify_506_knownb.py](verify_506_knownb.py) (`OK: 16708 exact checks passed`, `--mutate` `12/12`, about 12 MB peak).

**Failed approaches.** Using the dispatch ceiling `U` and `X1'` (unnecessary once `B` is known); using the `B = L` gate (unnecessary); computing `B_hat` or proving `X5(5)`/`O8` (bypassed: `B_hat = B`); treating the slice `(P-sound)` at `B = L` as insufficient for `X10'` (it suffices for `h = L` truths at every `B`, by monotonicity of `N*` in `B`); scheduling only `W_R1`/`W_band`/`H_gamma3` and calling `X9'`/`X8'` closed (they are not: the complements are open); using `H_R1` closure as a decoder for all of `R0`; using `h`-correctness as `(P-complete)`; claiming `C = 3` from the branch composition (blocked by the branch constants); treating the plug-in's unrestricted comparator as an `O(nL)` algorithm.

**Recommended next packet.** Attack `X10'` on the remainder `RES \ H_R1` (or `NP1-home \ VC`) and the `O5` slice `(P-sound)`, since that leaf has the most audited infrastructure; in parallel, the shared `(P-sound)` self-check `O7` would discharge the `(P-sound)` halves of all four. This note is independently audited in [knownb-506-review.md](knownb-506-review.md) (PASS with repairs `R-KNB-1..8`; no leaf upgraded).
