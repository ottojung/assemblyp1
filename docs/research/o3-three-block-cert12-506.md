# O3G4 4-block certificate (cert4 gap): 4th-near-copy obstruction closed by a small 4-block witness (#506 M2, `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2027-01-02, written against `origin/optimal-noisy` in a detached worktree (packet branch `research/506-o3-three-block-cert12-20270102`). It builds on [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2(1)), [o3-variant-column-coverage-constraint-506.md](o3-variant-column-coverage-constraint-506.md) (one-per-column normal form), [o3-three-block-cert4-506.md](o3-three-block-cert4-506.md) (4th-near-copy 3-block obstruction), [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) (Lemma A/B context), and [three-block-next-506.md](three-block-next-506.md). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [imported], [judgement].

## Question

Cert4 (recommended next packet b) left open: give a 4-block small-certificate for the `O3G4` witness / characterize when an extra near-copy defeats all 3-block budget certificates. This note gives the concrete 4-block certificate side for `O3G4` (exact small step), not the characterization.

## 0. Imports

[imported] As in the cited notes. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type (`(2,beta)`-spread near-copy) window has `c(F)=1` and three named near-copies differing only at variant columns `a_1 < a_2 < a_3` with `a_{i+1}-a_i >= beta` (Definition, three-block-o3-506). Lemma 2(1): a sub-pattern containing all variant columns certifies `F` iff no other `lambda`-window anchor agrees with `F` at those columns. Cert4 Lemma 4: for O3G4 (`L=1000,h=7000,k_S=39,beta=350`, cols `a1,a2,a3,g4=100,450,800,600`), no 1/2/3-contiguous-block certificate of total length `<= k_S` exists because every such one-per-column 3-block pattern misses `g4=600` and is matched by the extra near-copy `G4`.

## 1. Witness O3G4 (imported)

[definition + numerical] `L=1000`, `lambda=999`, `h=7000`, `k_S=39`, `beta=350`. `S=O3G4` is the Random(50661) length-7000 word over `ACGT` with `Z=S[0,1000)` copied to positions `1500,3000,4500,5800` and the letter at offsets `600,100,450,800` respectively advanced cyclically in `A,C,G,T` (cert4). `F=S[0,999)`.

Verified [numerical, verifier [A]]: `S` is primitive, `c(F)=1`; `F1=S[3000,3999)` differs from `F` only at `a1=100`; `F2=S[4500,5499)` only at `a2=450`; `F3=S[5800,6799)` only at `a3=800`; `G4=S[1500,2499)` differs from `F` only at `g4=600`.

## 2. 4-block certificate

**Definition (O3G4 4-column block pattern).** [definition] Let `cols = (a1,a2,g4,a3) = (100,450,600,800)`. For positive block lengths `b1,..,b4` and starts `s_i` with `s_i <= col_i < s_i+b_i`, `s_{i+1}>=s_i+b_i`, `s_1>=0`, `s_4+b_4<=lambda`, define
`P(s1,b1;...;s4,b4) := F|_{[s1,s1+b1) U [s2,s2+b2) U [s3,s3+b3) U [s4,s4+b4)}`.

**Lemma P (4-block certificate for O3G4).** [proved + numerical] For witness O3G4:

1. The explicit 4-contiguous-block pattern
   `P* = F[99,101) U F[449,451) U F[599,601) U F[799,801)`
   (one block per column in `cols`, total length 8) covers `100,450,600,800`, has `c(P*)=1`, and is therefore a certificate of `F` (`c(P*)=c(F)=1`).
2. The named near-copies `F1,F2,F3,G4` are each excluded by the corresponding covered column (G4 differs from `F` only at 600 but `P*` requires `F[600]`; etc.).
3. The 4-point control `F[100],F[450],F[600],F[800]` is not a certificate: it has count 34 (G4 is excluded, but 33 other anchors remain). The 3-point control `F[100],F[450],F[800]` (missing `g4`) has count 94 and is matched by `G4`, recovering the cert4 obstruction side.
4. Exhaustively over all one-per-column 4-contiguous-block placements of total length 8 (330 placements, all splits `b1+b2+b3+b4=8`), every placement covers `g4` by construction and therefore excludes `G4`; 308 placements have `c(P)=1` and 22 have `c(P)>1`.

*Proof.* (1) Direct cyclic-anchor scan gives exactly anchor 0; the bit-mask count agrees (`c(P*)=1`). Since `P*` is a sub-pattern of `F`, Lemma C2 gives `c(P*)>=c(F)=1`; combined with `c(P*)==1` this is a certificate. (2) `G4` agrees with `F` everywhere except column 600, while `P*` contains column 600 and requires value `F[600]`; similarly `F1/F2/F3` differ only at 100/450/800. (3) Direct anchor scans give the stated counts; `G4` matches the 3-point pattern and fails the 4-point/block pattern at column 600. (4) Finite exhaustive enumeration over the 330 one-per-column split/placement choices of total length 8 (verifier [F]); the `g4`-covering condition is the placement constraint `s3 <= 600 < s3+b3`. QED (numerical/exhaustive parts are [numerical]).

## 3. Scope / non-claims

[proved/judgement] This note does **not** claim:
- a data-selection rule for finding the four columns or placing 4 blocks from reads in `O(nL)`;
- that every O3-type truth in `C_506(L)`, or every O3G4-style extra-near-copy witness, admits a 4-block certificate of bounded length;
- a characterization of when an extra near-copy defeats all 3-block budget certificates (cert4 recommendation b, characterization side);
- that 4-block certificates are affordable under the Lemma A fixed-two-anchor accounting (a fixed 4-block pattern is a single pattern, not a sliding family);
- closure of the O3/band gap, any lower bound, or milestone-2 completion;
- C_506 membership of O3G4 beyond the imported/checked properties (primitivity, `c(F)=1`, exact one-column differences);
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton own-length `L`-spectrum fibre class.

The gap narrowed here is the cert4 O3G4 witness obstruction: 3 contiguous blocks of total length `<=k_S` cannot certify O3G4 (cert4), but an explicit 4 contiguous blocks of total length 8 do certify O3G4. The remaining gap is selecting such blocks from data / proving existence affordably in general.

## 4. Verifier

[verify_506_o3_three_block_cert12.py](verify_506_o3_three_block_cert12.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` makes every block fail (exit 1).

Blocks:
- **[A]** O3G4 witness: primitivity, `c(F)=1`, `k_S=39`, exact one-column diffs for F1/F2/F3/G4.
- **[B]** Explicit 4-block certificate `P*` (total length 8): disjoint/in-range/covering, direct count and bit-mask count both 1.
- **[C]** Controls: 4-point count 34 excludes G4 but is not unique; 3-point count 94 includes G4.
- **[D]** Named near-copies F1/F2/F3/G4 excluded by certificate columns.
- **[E]** Geometry: gaps 350/150/200, total 8 < `k_S=39`.
- **[F]** Exhaustive total-length-8 one-per-column 4-block placements: 330 placements, `g4_matched=0`, 308 unique.
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

- **Question.** Give a concrete remaining O3-type gap not yet certified after cert4: provide a 4-block small-certificate for O3G4 (or a fail-closed obstruction).
- **Result.** 4-block certificate for O3G4 (exact small step). For the cert4 witness O3G4 (`L=1000,h=7000,k_S=39`, cols `100,450,600,800`), the explicit 4-contiguous-block pattern `P*=F[99,101) U F[449,451) U F[599,601) U F[799,801)` has total length 8 and `c(P*)=c(F)=1` (certificate). The 4th column 600 excludes `G4`; the 4-point control is not unique (count 34) and the 3-point control missing 600 is matched by `G4` (count 94), matching cert4's obstruction. Exhaustively, all 330 one-per-column total-length-8 4-block placements exclude `G4` and 308/330 are unique.
- **Epistemic class.** [proved] certificate argument from Lemma C2 + explicit column coverage / named-near-copy exclusion. [numerical] O3G4 witness facts, direct/bit-mask counts, exhaustive 330-placement enumeration. [imported] Lemma C2, Lemma 2(1), cert4 witness/obstruction.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case `O(nL)`); witness parameters `L=1000,h=7000`.
- **Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert12.py` (`OK`, `--mutate` fails); cited notes.
- **Failed approaches.** 4 single points (total 4) are insufficient for this witness (count 34); 3 points missing the extra near-copy column are matched by G4 (cert4 obstruction, count 94).
- **Recommended next packet.** Either (a) a data-chosen/affordable rule for selecting a 4-block certificate in O(nL) for O3G4-style windows (or a fail-closed obstruction), or (b) a general characterization: when does an extra one-column near-copy defeat all 3-block budget certificates but admit a bounded 4-block certificate?
- **Branch/commit.** `research/506-o3-three-block-cert12-20270102` (this commit).
