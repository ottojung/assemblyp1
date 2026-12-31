# TWO balanced-invariant obstruction witness family for the weighted multi-run meter (#506 M2, epsilon=1/20)

**Status.** One small exact obstruction note + finite verifier. No closure claim
for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of
common length `L`, the estimator receives neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 obstruction stated below is in scope.

## 0. Question

The merged candidate note `two-weighted-multirun-meter-candidate-506.md`
(on local `optimal-noisy`, commit `ce634ce83`, not in this worktree) gives a
conditional TWO weighted multi-run meter candidate
`h^(v) = D_v / (((Z_v^ - q0*sum_b v_b)/(K-q0)) + v_0)` and lists the
balanced-invariant obstruction O-TWO-BAL as remaining: if every
winding-invariant weight has `D_v=0`, the candidate is singular. This note
extends that candidate by giving a concrete certified TWO-shaped obstruction
family where this happens.

## 1. Sources and notation

Imported notation
([two-meter-506.md](two-meter-506.md),
`two-weighted-multirun-meter-candidate-506.md` (merged candidate note, not present in this worktree),
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)):
truth `S` of unknown length `h>L`, run classes `P_j` with periods `p_j`,
letter counts `n_{j,b}`, windings `w_j`; layout totals `C`, `F_b^{all}` with
`f_b = F_b^{all} + sum_j n_{j,b} w_j` and `h = C + sum_j p_j w_j`.
Weight `v=(v_0,v_A,v_C,v_G,v_T) in Z^5`,
`A_{v,j}=v_0 p_j + sum_b v_b n_{j,b}`,
`D_v=v_0 C + sum_b v_b F_b^{all}=v_0 h + sum_b v_b f_b - sum_j A_{v,j} w_j`.
Noise `q0=1/60`, `K-q0=14/15`.

The candidate's conditional hypotheses require a winding-invariant weight
(`A_{v,j}=0` for all `j`) with `D_v != 0` (and the WM(5) spatial condition).

## 2. TWO A/CGT balanced-count family (concrete)

Fix `L=1000`, `h=6000`, `p_1=1`, `P_1=A`, `p_2=3`, `P_2=CGT`.
For an integer `m` with `1 <= m <= 50` and residual strings `R1,R2` over
`{A,C,G,T}` of length 150 each whose combined letter counts are
`(r_A,r_C,r_G,r_T)=(300-6m, 2m, 2m, 2m)`, define
`S_{m,R1,R2} := A^4500 + R1 + (CGT)^400 + R2` (circular, length 6000).
The concrete witness instances used by the verifier are
`R1=R2=A^(150-3m) + C^m + G^m + T^m` for `m in {1,10,25,50}` and the mixed
instance `m=25`, `R1=A^30 C^20 G^25 T^30 A^45`, `R2=T^20 G^25 C^30 A^75`
(same combined counts).

These are TWO-shaped: `J=2`, no absent letter (every letter appears), both run
words present, branch-m route A unavailable because every letter is used by some
run word (`A` uses A, `CGT` uses C,G,T), and route D is inapplicable since
`J!=1` ([medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md),
[two-meter-506.md](two-meter-506.md)).

## 3. Algebraic obstruction (proved)

**Proposition (A/CGT balanced-invariant obstruction).** For the A/CGT class
structure (`p_1=1,n_1=(1,0,0,0)`, `p_2=3,n_2=(0,1,1,1)`):

1. The winding-invariant weights `A_{v,1}=A_{v,2}=0` are exactly
   `v = (a,-a,b,c,-3a-b-c)`, `a,b,c in Z`.
2. For such `v`, `D_v = (a+b)(f_C-f_T) + (a+c)(f_G-f_T)`.
3. Therefore `D_v == 0` for every winding-invariant `v` iff `f_C==f_G==f_T`.
4. For every member of the family in §2, `f_C=f_G=f_T=400+2m` and `f_A=4800-6m`,
   hence `D_v==0` for every winding-invariant integer weight `v`.

*Proof.* (1) `A_{v,1}=v_0+v_A=0`, `A_{v,2}=3v_0+v_C+v_G+v_T=0`.
(2) `D_v = v_0 h + sum_b v_b f_b = a h - a f_A + b f_C + c f_G + (-3a-b-c) f_T
= a(h-f_A-3f_T) + b(f_C-f_T) + c(f_G-f_T)`.  Since `h=f_A+f_C+f_G+f_T`,
`h-f_A-3f_T=(f_C-f_T)+(f_G-f_T)`, giving
`D_v=(a+b)(f_C-f_T)+(a+c)(f_G-f_T)`.
(3) If `f_C==f_G==f_T` then `D_v=0`. Conversely `b=1,a=c=0` gives `f_C-f_T=0`
and `c=1,a=b=0` gives `f_G-f_T=0`.
(4) Counts: `A^4500` contributes `(4500,0,0,0)`, `(CGT)^400` contributes
`(0,400,400,400)`, and `R1+R2` contributes `(300-6m,2m,2m,2m)`, so
`(f_A,f_C,f_G,f_T)=(4800-6m,400+2m,400+2m,400+2m)`.  ∎

## 4. Candidate failure on this family (proved)

For any winding-invariant `v` on any §2 member, Proposition 3 gives `D_v=0`.
The candidate mean identity (Lemma WM(2),
[two-meter-506.md](two-meter-506.md) / candidate note §3) gives
`E Z_v = q0*sum_b v_b + (K-q0)*(D_v - v_0 h)/h = q0*sum_b v_b - (K-q0)*v_0`,
which is independent of `h` and of all windings. The reciprocal estimator
`h^(v)=D_v/(((Z_v^ - q0*sum_b v_b)/(K-q0))+v_0)` has numerator identically 0
and is undefined/useless as a length meter on this family (it cannot recover
`h`). This is the O-TWO-BAL failure mode made concrete.

## 5. What this does not claim

- No M2 closure claim, no XREP-RM branch, no change to family size/count.
- No claim that every TWO case is balanced-invariant; the original TWO witness
  has `D_{v*}=-20 != 0` (candidate note §5).
- No claim that O-TWO-BAL is absolute: a different statistic (not of the WM
  winding-invariant reciprocal form) might still distinguish length here.
- No treatment of lcm/large-period obstructions, no other epsilon, no `h==L`.

## 6. Verifier

[verify_506_two_balanced_invariant_obstruction.py](verify_506_two_balanced_invariant_obstruction.py)
(standard library, `python3 -I`).
Checks: [A] algebraic identity (2) for random A/CGT-family count vectors; [B]
characterization (3) both directions; [C] concrete §2 witnesses have balanced
counts, winding invariance, `D_v==0` on a basis, and candidate mean independent
of h; [D] candidate numerator is zero / estimator singular on witnesses;
[L] local links. `--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: extend the TWO weighted multi-run meter candidate beyond the merged
  candidate note by a concrete obstruction/witness (M2, epsilon=1/20).
- Result: concrete certified A/CGT balanced-count TWO-shaped family where every
  winding-invariant weight has `D_v=0`; candidate mean is winding/length-blind
  and reciprocal meter is singular. Algebraic characterization
  `D_v=0 for all winding-invariant v <=> f_C==f_G==f_T`.
- Epistemic class: proved algebra + exact finite witness checks.
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
  imported WM/TWO sources cited above.
- Evidence: this note; verifier command below.
- Failed approaches: no closure attempted; this is an obstruction witness only.
- Recommended next packet: characterize O-TWO-BAL more generally (J>=2) as a
  graph/layout linear constraint and decide certifiability from `G_S`; or find a
  non-WM statistic for balanced-invariant TWO cases.
