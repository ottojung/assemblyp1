# TWO high-period/multi-run boundary case: admissible-lcm certified subclass + count-determination obstruction (#506 M2, epsilon=1/20)

**Status.** One small exact boundary-case note + finite verifier. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. This note gives only one concrete boundary case and its WM status.

## 0. Question

HANDOVER priority 4 (M2, epsilon=1/20) asks for a concrete TWO weighted multi-run/high-period boundary case not yet on `origin/optimal-noisy`, with an explicit certified subclass or fail-closed obstruction, building on the existing TWO/XREP-RM notes. The complementary gap left by `two-multirun-highp4-506.md` (fail-closed by O-TWO-LCM, `lcm > L`) is the admissible-lcm case: does WM become usable when a common multiple of the run periods fits in `L`, and what still obstructs certification from data alone?

## 1. Sources and notation

Imported notation/definitions: [two-meter-506.md](two-meter-506.md) (Lemma WM, O-TWO-LCM/O-TWO-BAL), [two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md) (WMC/O-WMC-LAYOUT), [two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md) (`R_meter`/`R_TWO`), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (XREP-RM/clauses), [periodic-run-counts-506.md](periodic-run-counts-506.md) (`p_R`, `p_high`, `H_RR+`/rr_analysis), [highp-witness-506.md](highp-witness-506.md), [bl-balanced-highp-meter-506.md](bl-balanced-highp-meter-506.md), [balanced-highp-period-506.md](balanced-highp-period-506.md), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Thresholds at `L=1000`: `p_R(L)=floor((L-1-floor(L/2))/2)=249`, `p_high(L)=floor((L-1)/2)=499`. High-period means period `p` with `p_R(L) < p <= p_high(L)`.

## 2. Concrete boundary witness

Deterministic construction (verifier `make_witness()`): `L=1000`, `h=5600`, `k_S(h,L)=38`.
- `P1` is the first primitive length-300 word from `Random(50642)` after the HIGH-P base draw.
- `P2` is the first primitive length-450 word from `Random(99991)`.
- `S = filler1[0:1400] + P1^inf[0:1100) + filler2[0:500] + P2^inf[0:1100) + filler3[0:1500]`, with `filler1,filler2,filler3` from `Random(12345/23456/34567)`.

Checked properties [numerical, verifier [A]]:
- `S` is primitive, `|S|=5600`.
- `P1` uses letters with counts `(A,C,G,T)=(90,81,67,62)`; `P2` uses `(101,109,128,112)`. Union of run-word alphabets is full; `S` uses all 4 letters.
- Planted runs are exactly `[1400,2500)` for `P1` and `[3000,4100)` for `P2`, lengths 1100.
- Maximal run blocks are `[1400,2500)` (length 1100) for `P1` and `[3000,4103)` (length 1103) for `P2` (the `P2` block extends 3 positions into the right filler).
- `dmin(S,1000)=153` (witness shift 300, start 1396), so no identical cyclic `L`-windows.

## 3. Threshold boundary (high-period / multi-run)

Checked by `rr_analysis` at `k_S(5600,1000)=38` [numerical, verifier [A]]:

- Low threshold `tau=p_R(1000)=249`: `J=0`, `member=False`. Both periods 300 and 450 are above `p_R(L)`, so neither is a run class at the low threshold.
- High threshold `tau_+=p_high(1000)=499`: `J=2`, class periods `[300,450]`, `member=True`, `gap=True`, `dom=True`, `r1=r2=r5=r6=True`, `gcd_nc=1`.

Thus the witness is a two-run high-period boundary case: `J` jumps `0 -> 2` across the low/high threshold boundary, with both classes in the high-period range and dominance holding.

## 4. TWO/WM status

### 4a. Admissible lcm (certified subclass for WM(4))

`lcm(300,450)=900 <= 1000 = L`. Unlike `two-multirun-highp4-506.md`, the common-period premise of Lemma WM(4) *can* be satisfied here with `L'=900`. This is the admissible-lcm counterpart.

### 4b. Non-degenerate winding-invariant weight

The winding-invariant equations `A_{v,j}=v_0 p_j + sum_b v_b n_{j,b}=0` (`j=1,2`) admit the explicit integer solution

`v = (v_0, v_A, v_C, v_G, v_T) = (0, -51, 75, -49, 29)`,

with `A_{v,1}=A_{v,2}=0` and `D_v = -51 f_A + 75 f_C - 49 f_G + 29 f_T = 332 != 0` [exact arithmetic, verifier [B]]. The WM(1) winding identity is checked on 200 random decompositions. Since `D_v != 0`, the balanced-invariant obstruction O-TWO-BAL does not apply to this pair. `Vsig(v)=(|-51|+|75|+|-49|+|29|)^2 = 204^2 = 41616`.

### 4c. WM(5) margin on the realized layout (certified subclass)

With `L'=900` and the realized maximal blocks above, the bad-window count is `Nbad = 5600 - 405 = 5195` (405 good starts: 201 from the `P1` block plus 204 from the `P2` block). Direct computation gives `Vsp = 1.202765...`, so `L' * Vsp = 1082.49...`, while `D_v^2 * Vsig = 332^2 * 41616 = 4,587,081,984`. The WM(5) margin `L' * Vsp <= D_v^2 * Vsig` holds with enormous slack [verifier [B]].

Hence, on this concrete realized layout, the WM route is **not** fail-closed: lcm admissible, `D_v != 0`, and the margin holds. This is a certified-subclass success for the WM meter on this case (no new XREP-RM branch, no closure claim).

### 4d. Obstruction: letter-count data do not determine Nbad/Vsp

By O-WMC-LAYOUT ([two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md) §4), the tuple `(h, f_b, v, D_v, Vsig)` does not determine `Nbad` or `Vsp`: those depend on the maximal run-block decomposition (the realized layout / `G_S`), not on letter counts.

Concrete witness: swap `S[1900]` (inside the `P1` run) with `S[0]` (a filler letter). The swap preserves all letter counts (`f_b` unchanged), hence `D_v=332` and `Vsig=41616` are unchanged, but it splits the `P1` run into two blocks of lengths 500 and 599, neither of which can contain a length-900 window. The good-start count drops from 405 to 204, so `Nbad` rises from 5195 to 5396 [verifier [C]]. The WM(5) margin still holds on this fragmented layout, but the change in `Nbad` shows that letter-count data alone cannot certify the margin; the realized maximal-block layout (`G_S`) is required.

This does **not** prove impossibility of an `O(nL)` `G_S`-based WM certificate; it rules out certification from `f_b` alone, consistent with O-WMC-LAYOUT.

## 5. What is not claimed

- No closure of TWO, no new branch in Theorem RM, no change to `c_RM`/`R_struct`/`R_meter`.
- No certification that `S` lies in `C_506(1000)` / `R_TWO(L)` (Common and singleton-fibre status are not audited here; `c506` not requested in rr_analysis).
- No proof that no other statistic handles the fragmented case; the obstruction is at the WM certification level (determination from letter counts), not a general lower bound.
- No treatment of `h==L`, `J!=2`, other noise rates, or a general lower bound.
- No Lean proof.

## 6. Verifier

[verify_506_two_multirun_highp5.py](verify_506_two_multirun_highp5.py) (standard library, `python3 -I`). Checks:
- [A] structure: primitive S, parameters, high-period range, dmin, no absent letter, planted runs, maximal blocks, rr_analysis low (J=0)/high (J=2) boundary.
- [B] WM: `A_{v,j}=0`, `D_v=332`, WM(1) identity on 200 random decompositions, lcm admissibility (`900 <= 1000`), `Nbad=5195`, WM(5) margin.
- [C] fragmentation: counts preserved, `Nbad` rises to 5396, determination failure.
- [D] local link targets exist.
`--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: HANDOVER priority 4 (M2, epsilon=1/20) — one concrete TWO high-period/multi-run boundary case not yet on `origin/optimal-noisy`, with explicit certified subclass or fail-closed obstruction.
- Result: concrete deterministic witness (`L=1000`, `h=5600`, `p1=300`, `p2=450`, `dmin=153`) with J=0 at low threshold and J=2 at high threshold (`member=True`, dom/gap/r1-r2-r5-r6/gcd_nc pass). WM is usable on this case: `lcm(300,450)=900<=L` (admissible), explicit invariant weight `v=(0,-51,75,-49,29)` has `A_{v,j}=0`, `D_v=332 != 0`, and WM(5) margin holds (`Nbad=5195`, `L'*Vsp=1082.49 <= 332^2*41616`). Fragmentation (swap `S[1900]` with `S[0]`) preserves counts but raises `Nbad` to 5396, so letter-count data alone do not certify `Nbad`/`Vsp` (O-WMC-LAYOUT).
- Epistemic class: [proved] WM(1) algebra and lcm arithmetic; [numerical] witness construction, dmin, rr_analysis clause values, explicit `v`/`D_v`, `Nbad`/`Vsp` margin. No closure claim.
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported XREP-RM/TWO/WM/high-period sources cited above.
- Evidence: `python3 -I docs/research/verify_506_two_multirun_highp5.py` (OK, 250 checks); `--mutate` exits 1.
- Failed approaches: no closure attempted; the WM common-multiple route succeeds on this realized layout, but certification from letter counts alone remains obstructed.
- Recommended next packet: a `G_S`-computable `Nbad`/`Vsp` certification criterion (or an explicit impossibility witness for run-parameter-only certification) that would turn the admissible-lcm certified subclass into an algorithmic `O(nL)` result; keep below M2 closure.
