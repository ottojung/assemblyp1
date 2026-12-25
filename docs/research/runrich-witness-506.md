# Run-rich XREP witness family where periodic-run-count and single-letter TWO/BAL-style meters are insufficient (#506, exactly `epsilon = 1/20`)

Status: research note; not audited; not Lean-checked. 2026-12-25, written against `origin/optimal-noisy` at `42501c0d6`. It uses [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (Theorem RM, Lemma LM, clauses (R1)-(R6+), (L*), route A/D, Proposition DOM-COV; audited, PASS with repairs R-MD-1..R-MD-5), [periodic-run-counts-506.md](periodic-run-counts-506.md) (Lemmas ST, FL, GI, SC, Theorem RR; audited, PASS with repairs R-PR-1..R-PR-5), [long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md) (Theorem XR′, Lemma UNIT, Corollary B1; audited), and [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (open-set names `BAL`, `TWO`; unaudited). No closure claim. No general lower bound. No milestone 2 completion claim. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim is labelled [proved] or [numerical]. Links are relative to `docs/research/`.

## Plain-words summary

`XREP-RM` handles long periodic runs by two tools. The periodic-run-count / self-consistent winding solve (branch `s`, Lemma SC of the periodic-run-count note) recovers one unknown winding per run class when the run windows do not dominate the genome ((R4)). The single-letter length meter (branch `m`, Lemma LM) recovers the genome length from one letter's average when that letter is absent from every run word (route A) or when one run class has a nonzero 1-mer share imbalance `delta_b = p f_b - n_b h` (route D). The recommended next packets for the open `BAL`/`TWO` witnesses propose the same single-letter style: a pair/2-mer meter for `BAL` and a weighted multi-run meter with weights `v_0 p_j + sum_b v_b n_{j,b} = 0` for all classes `j` for `TWO` (medium-and-dominant-runs-506 §7 "Recommended next packet" items 2-3).

This note gives an explicit parameterized family that is run-rich (`J = 4` homopolymer run classes, all long), lies at `h >= 2L`, and defeats every meter of that single-letter style in the stated sense:

* periodic-run-count / self-consistent winding is insufficient because dominance fails: `(R4)` is false, with `Omega = (m-k_S+1)/k_S > 23` on the stated parameter range [proved].
* route A is insufficient because no letter is absent from the run words [proved].
* route D is inapplicable because `J = 4 != 1` [proved].
* the weighted 1-mer multi-run meter proposed for `TWO` is insufficient because the winding-coefficient constraints force `v = v_0 (1,-1,-1,-1,-1)` and the only such statistic has signal `D_v = v_0 (h - sum_b f_b) = 0` [proved].

The family is not a lower bound and not a proof that no linear-time proposer exists. It is a witness that this meter style, as stated, does not cover it. A 2-mer weighted meter is not ruled out by this note (Remark 1).

## 1. Family

Fix integers `L >= 400` and `m >= L`. Let

`S_{L,m} := A^m G C^m T G^m A T^m C`

as a circular word over `{A,C,G,T}`, of length `h = 4m + 4`. The four separators are the single letters `G, T, A, C` in that order; they break the adjacent homopolymer runs on both sides (each separator differs from the run letter before it and from the run letter after it).

Parameters: `h = 4m + 4 >= 4L + 4 >= 1604 >= 2L`. The word is primitive [proved: it contains exactly one maximal run of each of the four letters, of common length `m`, separated by singletons, so any nontrivial rotation carrying the word to itself would have to carry each maximal run to a same-letter maximal run; the four run letters are all different and appear in order `A,C,G,T` once, hence the only such rotation is the identity]. The four singleton separator letters are `G,T,A,C` at positions `m, 2m+1, 3m+2, 4m+3` respectively.

For the concrete reference instance used by the verifier we fix `L0 = 1000`, `m0 = 1500`, `h0 = 6004`, `k_{S_0} = klog(h0) = 38` (since `(5/4)^38 <= 6004 < (5/4)^39`).

## 2. Run structure

Let `lambda = L - 1`, `tau = p_R(L) = floor((L - 1 - floor(L/2))/2)`, and let `k = k_S(h) = min(klog(h), floor(L/2))`.

**Lemma 1 (run classes and gaps).** [proved] For `S_{L,m}` at threshold `tau`:

1. The run classes are exactly `P_1=A, P_2=C, P_3=G, P_4=T`, each of period `1 <= tau`.
2. Each class has one maximal long match of length `m >= L > lambda` and one maximal singleton match of length `1 < k`. There is no maximal match of length in `[k, lambda-1]`.
3. Consequently `GAP_{P_j}(k)` holds for every class, and hence `ISO_{P_j}(k)` / (R3M) holds (Lemma TB(3) of medium-and-dominant-runs-506, imported, audited).
4. `J = 4`, `P = sum_j p_j = 4`.

*Proof.* (1) A homopolymer letter has period 1. A lambda-window that is not entirely inside a homopolymer run crosses a separator and contains a junction of the form `A^p X B^q` with `p>=1`, `q>=1`, `p+q=lambda-1`, `X` the separator, and `A,X,B` not all equal (in fact `X` is different from both neighbors: the junctions are `A^p G C^q`, `C^p T G^q`, `G^p A T^q`, `T^p C A^q`). Such a window has smallest period `> tau`: if a period `r <= tau <= floor((L-2)/2)` existed, then in particular positions at distance `r` would agree; but the single separator letter forces a mismatch within distance at most `max(p,q)+1 >= ceil((lambda+1)/2) > tau` from either boundary in the two-block comparison (concretely, the word contains exactly one `X` and `p` copies of the left letter followed by `q` copies of the right letter, so no period `r <= tau` is compatible with both the left and right homopolymer blocks). Therefore the only run windows are pure homopolymer windows, whose run classes are `A,C,G,T`.
(2) The A letters are exactly the `m` positions of the A-run and the single separator A at the G|T boundary: `S_{L,m} = A^m G C^m T G^m A T^m C`. Thus maximal A-matches are `[0,m)` of length `m` and `[2m+2,2m+3)` of length `1`; by cyclic symmetry of the construction the same holds for C,G,T. Since `m >= L > lambda-1` and `k >= klog(4L+4) >= 33 > 1` for `L>=400`, no match length lies in `[k,lambda-1]`. (3) is the definition of GAP and Lemma TB(3). (4) is immediate. QED.

## 3. XREP-RM clauses

**Lemma 2 (R1,R2,R5,R6+).** [proved] For `L>=400`, `m>=L`, `S_{L,m}`:

1. (R1) and (R2): every non-run lambda-window occurs exactly once and contains a contiguous 2-letter certificate that occurs exactly once.
2. (R5): the non-cycle arrow counts have gcd 1.
3. (R6+): holds (no two distinct-class maximal matches of length `>=k` overlap at all).

*Proof.* (1) By Lemma 1(1) every non-run lambda-window crosses a separator boundary. The eight boundary adjacencies in cyclic order are
`A|G, G|C, C|T, T|G, G|A, A|T, T|C, C|A`, occurring at the junctions A-run|G, G|C-run, C-run|T, T|G-run, G-run|A, A|T-run, T-run|C, C|A-run respectively. Each of these 2-grams occurs exactly once in `S_{L,m}`: the only `A G` is the end of the A-run followed by the separator `G`; the only `G C` is that separator followed by the C-run; etc., and no interior homopolymer adjacency produces a cross-letter 2-gram except these eight. A window containing a 2-gram that occurs once in `S_{L,m}` occurs once (a second occurrence of the window would contain a second occurrence of that 2-gram). Therefore every non-run window has count 1 and contains a once-occurring 2-letter certificate, giving (R1) at `k_S>=2` and (R2) with `M=4`.
(2) The breaking arrow at the end of the A-run is `A^{lambda} G` (run tail, letter `G != A`). Its count is `c(A^{lambda} G) = 1` because this window contains the once-occurring 2-gram `A G`. Hence a non-cycle arrow has count 1 and the gcd of non-cycle arrow counts is 1.
(3) The maximal matches of length >=k are exactly the four long homopolymer runs of length `m` (Lemma 1(2)). These are disjoint and separated by singleton letters; the singleton separator matches have length `1 < k`. Therefore no overlap of length >=k occurs between distinct classes. QED.

## 4. Periodic-run-count and single-letter meters fail

**Definition (single-letter winding-free meter, stated sense).** [proved definition] A single-letter winding-free linear meter is a real vector `v = (v_0, v_A, v_C, v_G, v_T)` with winding coefficients

`W_j(v) := v_0 p_j + \sum_{b in {A,C,G,T}} v_b n_{j,b} = 0`  for every run class `j = 1,...,J`,

where `p_j = |P_j|` and `n_{j,b}` is the number of occurrences of letter `b` in `P_j`. Its winding-free signal is

`D_v := v_0 h + \sum_b v_b f_b`,  `f_b := c_S(b)`.

By Lemma GI′ and the per-letter identity `f_b = F_b^{nc} + \sum_j w_j n_{j,b} + \sum_{j,phi : P_j[phi]=b} Delta_{j,phi}` (Lemma FL / GI′, imported, audited), the condition `W_j(v)=0` for all `j` makes `D_v` independent of all windings `w_j`: `D_v = v_0 (H_{nc} + \sum_{j,phi} Delta_{j,phi}) + \sum_b v_b (F_b^{nc} + \sum_{j,phi:P_j[phi]=b} Delta_{j,phi})`. Thus `D_v` is determined by `G_S` without knowing the windings. A meter of this style recovers `h` only when a nontrivial `v` in this null space has `D_v != 0` (cf. Lemma LM route D, which is the `J=1` case). This is the 1-mer form of the weighted multi-run meter proposed in medium-and-dominant-runs-506 §7 (next packet 2); route A is the special case `v_0=0`, `v_b=1`, `v_{b'}=0` when `n_{j,b}=0` for all `j`.

**Theorem 1 (insufficiency witness).** [proved] Let `L>=400`, `m>=L`, and assume

`Omega := (m-k+1)/k > 23 - 1/(2k)`,  where `k = k_S(4m+4)`.

Then `h=4m+4 >= 2L`, `S_{L,m}` is primitive [proved], and the structural XREP clauses below hold [proved]. (`C_506(L)` singleton-fibre membership is not rechecked by this note's verifier beyond primitivity/structure; the cited witness notes use a compacted BEST count for that check.) The insufficiency claims are:

1. (R1),(R2),(R3M),(R5),(R6+) hold (Lemmas 1-2).
2. (R4) fails: `Omega + P/(2D') = (m-k+1)/k + 1/(2k) > 23`.
3. (L*) fails: `J=4!=0`, every letter occurs in some run word, and `J!=1`.
4. Consequently XREP-RM branch `s` is inapplicable ((R4) fails) and branch `m` is inapplicable ((L*) fails); equivalently the periodic-run-count / self-consistent winding solve and the route-A/route-D single-letter meters are insufficient on `S_{L,m}`.
5. Every single-letter winding-free linear meter has `v = t (1,-1,-1,-1,-1)` for some real `t` and `D_v = t(h - sum_b f_b) = 0`. Therefore no nontrivial 1-mer weighted multi-run meter of the stated form exists for `S_{L,m}`.

*Proof.* (1) Lemmas 1-2. (2) For a homopolymer class of period 1, `G_j = c(A^k) = m-k+1` and `D' = h - sum_j G_j = (4m+4) - 4(m-k+1) = 4k`, as in Lemma 1(2): the only `A^k` occurrences are the `m-k+1` positions inside the A-run, since the boundary gives `A^{k-1}G` and the singleton A gives `A T^{k-1}`. By symmetry `G_1=...=G_4=m-k+1`, `P=4`, `p_j=1`, so `Omega = max_j G_j*P/(p_j*D') = (m-k+1)*4/(1*4k) = (m-k+1)/k`. The stated inequality is exactly the negation of (R4).
(3) Every letter `A,C,G,T` is the word of some run class, so no letter is absent from all `P_j`; and `J=4`.
(4) Immediate from (2),(3) and Theorem RM's class definitions.
(5) The class-composition vectors are `(p_j,n_{j,A},n_{j,C},n_{j,G},n_{j,T}) = (1,1,0,0,0), (1,0,1,0,0), (1,0,0,1,0), (1,0,0,0,1)`. The constraints `W_j(v)=v_0+v_{letter(j)}=0` force `v_A=v_C=v_G=v_T=-v_0`. Conversely every such vector satisfies all four constraints. For it, `D_v = v_0*h - v_0*(f_A+f_C+f_G+f_T) = v_0*(h-h)=0`. QED.

**Remark 1 (2-mer meters not ruled out).** [proved observation] A 2-mer weighted meter has free weights on cross-letter 2-mers (the winding constraints fix only `v_0+v_{AA}=v_0+v_{CC}=v_0+v_{GG}=v_0+v_{TT}=0`). For `S_{L,m}` the cross-letter 2-gram `A G` occurs once and `v_{AG}` is free, so `v_0=0, v_{AA}=v_{CC}=v_{GG}=v_{TT}=0, v_{AG}=1`, others `0` gives `D_v=f_{AG}=1 != 0`. Thus a 2-mer linear meter of the same winding-free style is not excluded by this family. This note makes no claim about 2-mer or higher-order meters.

**Remark 2 (relation to BAL/TWO).** [proved, by comparison] The map's `TWO` witness has `J=2` classes and fails (R4) and (L*) but leaves a 3-dimensional 1-mer weight null space (two constraints on five unknowns), so a nonzero-signal 1-mer meter is not dimensionally excluded there. The present family uses `J=4` independent homopolymer classes to make the 1-mer null space one-dimensional and trivial on signal. The map's `BAL` witness has `J=1$` and `delta_b=0$` for 1-mers (a balanced 1-mer composition), which is the `J=1` 1-mer failure mode; pair meters are the proposed next step for `BAL`.

## 5. Concrete instances

[proved by verifier; numerical membership/uniqueness where stated] The verifier checks the following instances by direct finite computation (run structure, clauses, Omega/D', winding-free null space, and C_506 fibre uniqueness by the BEST/rotation certificate used in existing verifiers where applicable).

| instance | `L` | `m` | `h` | `k_S` | `Omega` | `Omega+P/(2D')` | R4 | (L*) | 1-mer null space signal |
|---|---:|---:|---:|---:|---:|---:|:---:|:---:|:---:|
| reference | 1000 | 1500 | 6004 | 38 | 38.500 | 38.513... | fails | fails | only trivial, `D_v=0` |
| small-L admissible | 400 | 900 | 3604 | 36 | 24.028... | 24.042... | fails | fails | only trivial, `D_v=0` |
| boundary (R4 holds) | 400 | 800 | 3204 | 36 | 21.250 | 21.264... | holds | fails | only trivial, `D_v=0` |
| large-m | 1000 | 3000 | 12004 | 42 | 70.452... | 70.464... | fails | fails | only trivial, `D_v=0` |

The boundary row is included to show the parameter condition is real: for `L=400,m=800` the 1-mer meter style is still dimensionally impossible, but periodic-run-count is not excluded by (R4) (it may or may not succeed; this note makes no claim either way). The witness family for the theorem is the rows with R4 failing.

## 6. Evidence and limits

**Evidence.** Lemmas 1-3 and Theorem 1 are elementary finite combinatorics on the explicit word. The verifier [verify_506_runrich_witness.py](verify_506_runrich_witness.py) checks the run decomposition, maximal-match lengths, GAP/ISO absence, (R1)/(R2) by the 2-gram certificate and by direct count, (R5), (R6+), the `D'`/`Omega` arithmetic, the (L*) failure, the 1-mer winding-coefficient null space, and the `D_v=0` identity on the listed instances. It also checks that the boundary instance fails the R4 condition in the opposite direction.

**Limits.** No claim that `S_{L,m}` is outside every existing branch (it is outside XREP-RM branches by Theorem 1, but not tested here against every other family row). No claim that no O(nL) proposer exists. No 2-mer/higher-order lower bound. No Lean proof. No milestone 2 closure claim.

## 7. Verifier

[verify_506_runrich_witness.py](verify_506_runrich_witness.py) (standard library, `python3 -I`) prints `OK: ... checks passed (...)` and exits 0. `--mutate` replaces one claim by a false variant, prints `MUTATION: ...` and exits 1. It resolves links from `docs/research/`.
