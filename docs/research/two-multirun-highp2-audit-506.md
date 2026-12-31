# Audit: TWO multi-run/high-period followup2 boundary case (O-TWO-BAL witness) (#506 M2)

**Verdict: PASS.** Independent audit of packet commit `eb2fab971a7233b63e43c813a99edffa17b55ada`
(`research/506-s51-two-multirun-highp-followup2-20261231`) in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/repo`.
Audit base: `origin/optimal-noisy` tip `6950bc2d8` (later than `7349a8885`).

**Scope lock (checked).** Exactly epsilon = 1/20 symmetric substitution,
primitive circular singleton own-length L-spectrum fibre truths of unknown
length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads
of common length `L`, the estimator receives neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
The packet states one concrete TWO-style multi-run WM-meter boundary case only.
No closure claim for milestone 2.

## What was audited

Packet files (commit `eb2fab971`):
- `docs/research/two-multirun-highp2-506.md`
- `docs/research/verify_506_two_multirun_highp2.py`

## Independent checks

1. **Packet verifier (original).** Ran
   `python3 -I docs/research/verify_506_two_multirun_highp2.py` at `eb2fab971`:
   `OK: 647 checks passed` ([A] decomposition 11, [B] invariant/D_v=0 621,
   [C] fail-closed mean 634 cumulative, [D] TWO signature 640, [L] links 647).
   `--mutate` fails as expected (`AssertionError: FAILED: totals [1301, 1300, 1300, 2100]`,
   exit 1).

2. **Concrete witness recomputed independently.**
   `S = (ACG)^1200 + R1 + T^1800 + R2`, `|S|=6000`, with `R1,R2` fixed-seed
   shuffles (seeds `50620261`, `50620262`) of `50*A,50*C,50*G,150*T`.
   Verified: lengths, residual counts, total counts
   `f=(1300,1300,1300,2100)`, decomposition identities
   `h = C_res + p1*w1 + p2*w2 = 600 + 3*1200 + 1*1800 = 6000` and
   `f_b = F_res_b + n1_b*w1 + n2_b*w2`, and primitivity.

3. **Scope/signature.** `J=2`, `p1=3`, `p2=1`, `lcm=3`, `L'=999 <= L=1000`
   (admissible common multiple), no absent letter, and no letter absent from all
   run words (`A,C,G` in `P1`, `T` in `P2`). This is a TWO-style multi-run case.

4. **Linear algebra (row-space / O-TWO-BAL).** For
   `M = [[3,1,1,1,0],[1,0,0,0,1]]` (rows `(p_j,n_{j,A},n_{j,C},n_{j,G},n_{j,T})`),
   null-space basis `v^(1)=(1,0,0,-3,-1)`, `v^(2)=(0,1,0,-1,0)`,
   `v^(3)=(0,0,1,-1,0)` verified (`M v^T=0`, independent by free coordinates).
   Row-space certificate `(h,f)=1300*(3,1,1,1,0)+2100*(1,0,0,0,1)` verified.
   Therefore `(h,f).v=0` for every invariant `v` in null(M), equivalently
   `(h,f) in row(M)`.

5. **Winding-invariance / D_v=0.** For basis vectors and 300 independent random
   integer invariant combinations (audit seed `20261231`): `A_{v,1}=A_{v,2}=0`
   and `D_v = v_0*C_res + sum_b v_b*F_res_b = v_0*h + sum_b v_b*f_b = 0`.
   Both D_v forms agree.

6. **Fail-closed WM mean.** Using WM(2)
   (`E Z_v = q0*sum_b v_b + (K-q0)*(D_v - v0*h)/h`, `q0=1/60`, `K-q0=14/15`):
   with `D_v=0` this gives `q0*sum_b v_b - (K-q0)*v0`, independent of `h` and of
   windings. Denominator expectation is `D_v/h=0`, so the reciprocal WM
   estimator `h^(v)=D_v/(((Z_v^-q0*sum_b v_b)/(K-q0))+v_0)` is degenerate on
   this boundary (0/0 in expectation), as claimed. Checked also over the
   row-space family `(h',f')=alpha*row1+beta*row2`.

7. **Scope/claim hygiene.** Note explicitly states "No closure claim for
   milestone 2", marks the complement as "not certified", does not claim
   C_506/singleton-fibre existence, not a classification of all J>=2 balanced-invariant cases,
   and does not rule out a non-WM statistic. No overclaim found.

## Issues

- None blocking. Minor note: the row-space "iff" is used in the standard Q/R
  linear-algebra sense (integer weights lie in the same null space); this is
  correct for the stated integer weight vectors.

## Verdict

**PASS (audit).** The packet is a correct, scoped, finite boundary-case witness:
it realizes O-TWO-BAL (`D_v=0` on the full winding-invariant weight space) for
an explicit TWO-style J=2 no-absent-letter multi-run decomposition, with a
sound row-space certificate and fail-closed WM consequence. It makes no M2
closure claim.

## Ledger

- Question: independent audit of `eb2fab971` (TWO multirun/high-period followup2, #506 M2).
- Result: PASS. Decomposition, invariant basis, row-space certificate, D_v=0,
  and fail-closed WM mean all independently verified; original verifier passes
  (647 checks) and mutate fails.
- Epistemic class: audited exact finite/proved algebraic boundary witness (not M2 closure).
- Assumptions: scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
  WM/O-TWO-BAL definitions as in [two-meter-506.md](two-meter-506.md).
- Evidence: this note; `python3 -I docs/research/verify_506_two_multirun_highp2_audit.py`;
  original `python3 -I docs/research/verify_506_two_multirun_highp2.py` at `eb2fab971` (pass/mutate-fail).
- Failed approaches: none (audit only; no closure attempted).
- Recommended next packet: a `G_S`-computable test separating `D_v!=0` from the
  row-space/balanced-invariant boundary for TWO-style multi-run decompositions
  (or a proof that no such test suffices for WM certification), below M2 closure.
