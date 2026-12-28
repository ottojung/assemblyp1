# Bounded-ambiguity lift to an explicit common-`g` profile class (#506, exactly `epsilon = 1/20`)

Status: **small exact algebraic lift/repackaging note; not Lean-checked; no
closure claim.** It makes explicit one profile object and equivalence behind the
bounded-rotation-ambiguity reconstruction of
[bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) (session
44/45 audited partial result). It does not change that source result, does not
give a selector for unknown length, does not treat other noise rates, and does
not claim uniform 5% closure or any lower bound.

Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2, exactly `epsilon = 1/20`; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B>=L`,
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n>=1`).

## 1. Setup (imported objects)

Fix `L >= 2`, alphabet `Sigma = {A,C,G,T}`, and a cyclic word
`W : Z_L -> Sigma` (a representative of a rotation class). For `s in Z_L`
write `(rot_s W)(x) := W(x+s)`.

Fix a divisor `q` of `L` with `1 <= q <= Q`, where `Q` is a fixed
algorithm-design constant (the bounded-ambiguity source uses `Q<=6` for
explicit constants). Let
`g := L/q` be the generator step and `H := g Z_L = {0,g,2g,...,(q-1)g} <= Z_L`,
`|H|=q`.

The `H`-column decomposition is the partition of `Z_L` into `g` columns
`Col_j := j + H = {j + k*g mod L : k=0,...,q-1}`, `j=0,...,g-1`.
For a nonempty tuple `C = (j_1,...,j_r)` of distinct column indices, put
`Pos(C) := ⋃_{j in C} Col_j` (`q*r` positions). A pattern on `C` is a map
`p : Pos(C) -> Sigma`.

This is exactly the column/pattern object used in
[bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) §3--§4
(`d` there is `g` here; `q=L/d`).

## 2. Exact profile object

**Definition (common-`g` orbit-count profile).** For the subgroup `H=gZ_L`
(`q=L/g`) and a word `W : Z_L -> Sigma`, define the `H`-orbit count of a
pattern `p` on a tuple `C` by
``
c_{H,C,p}(W) := |{ h in H : W(x+h) = p(x)  for every x in Pos(C) }|  in {0,...,q}.
``
The common-`g` profile of `W` is the finite explicit table
``
Pi_{H}(W) := ( c_{H,C,p}(W) )_{(C,p) in I_{g}},
``
where `I_{g}` is the finite index set of all nonempty column tuples
`C` with `1 <= |C| <= g` and all patterns `p : Pos(C) -> Sigma`.
(Equivalently one may index by all nonempty subsets of columns; tuples are
used only to match the source notation.)

The entry `c_{H,C,p}(W)` is the relative H-orbit multiplicity of pattern `p`
in the sense of the source note §3 (`E X_{H,C,p} = c_{H,C,p}/q` for the
inverse-channel statistic). No channel/noise is used in this algebraic
definition.

## 3. Equivalence condition (algebraic)

Let `Orb_H(W) := {rot_h W : h in H}` be the `H`-orbit of `W`.

**Proposition (profile equivalence).** For `W,W' : Z_L -> Sigma` and
`H=gZ_L`, the following are equivalent:
1. `Pi_H(W') = Pi_H(W)` (same common-`g` profile over `I_g`);
2. `c_{H,C_all,W|_{Z_L}}(W') = c_{H,C_all,W|_{Z_L}}(W)` for the all-columns
   tuple `C_all=(0,...,g-1)` and the full pattern `W|_{Z_L}` on `Pos(C_all)=Z_L`;
3. `W' in Orb_H(W)`.

*Proof.* (3)=>(1): if `W'=rot_s W` with `s in H`, then
`c_{H,C,p}(W') = |{h in H : W(x+h+s)=p(x)}| = |{h' in H : W(x+h')=p(x)}| = c_{H,C,p}(W)`
by reindexing `h'=h+s` in `H`; this is the same invariance used in source §3.

(1)=>(2): `C_all` is a tuple in `I_g` (size `g`) and `W|_{Z_L}` is a pattern on
`Pos(C_all)=Z_L`, so (2) is a coordinate of (1).

(2)=>(3): `c_{H,C_all,W|_{Z_L}}(W) >= 1` (witness `h=0`). Equality in (2) gives
some `h in H` with `W'(x+h)=W(x)` for all `x in Z_L`, hence `W'=rot_{-h}W`.
QED.

*Remark (bounded-query witness).* The source reconstruction §4 gives a
constructive witness on the good event: it identifies `W` up to `H` using only
adaptively chosen tuples of size `<= q` and the corresponding correct orbit
counts. This note packages the underlying algebraic equivalence; it does not
re-prove the noisy statistical recovery.

## 4. Lift from bounded rotation ambiguity

The bounded-rotation-ambiguity condition (A) of source §1 is: for a fixed
subgroup `H0 <= Z_L`, `|H0|<=Q`,
`Hamming(S, rot_s S) >= 5a` for every `s in Z_L \ H0`,
where `a = ceil(sqrt(A_Q L b))` is the source §1 constant.
It is a separation condition outside `H0`.

**Lift (explicit common-`g` profile class).** Assume (A) for a truth `S`.
Let `W := rot_{a_0} S` be the source anchor-frame clean word (anchor start
`a_0`, source §3). On the source good event `E_align ∩ E_mom` (source §2--§3,
probability `>= 1 - 1/(32 L^3)` uniformly in latent starts, for the source
sample/group budget), the inferred subgroup `H <= Z_L` has generator step
`g=L/|H|`, `|H|<=Q`, `H <= H0`, and every queried empirical orbit statistic
equals its oracle value and rounds to the correct integer `c_{H,C,p}(W)`.
Consequently the algorithm has access, on the good event, to the queried
orbit-count entries needed by the source reconstruction (a subset of profile
coordinates sufficient to identify `Orb_H(W)`) and, by the source
reconstruction and Proposition 3, returns a word in
``
[W]_H^prof := {W' : Pi_H(W') = Pi_H(W)} = Orb_H(W) subseteq Orb_{Z_L}(S).
``
Equivalently, the output is an `H`-rotation of the anchor-frame word `W`,
hence a rotation of `S`. Since `H <= H0` and `W` is some rotation of `S`,
this is consistent with `H0`-bounded rotation ambiguity up to the anchor
frame, but it is not in general `Orb_H(S)` or `Orb_{H0}(S)` without an extra
anchor-alignment condition.

Thus bounded-rotation-ambiguity (A) lifts to an explicit common-`g` profile
class on the anchor-frame word: the ambiguity permitted by the source
reconstruction on the good event is exactly the common-`g` orbit-profile class
`Orb_H(W)` of `W = rot_{a_0} S` (hence a rotation of `S`).

This is a repackaging of source §2--§5, not a new closure.

## 5. What remains for unknown `g`

- `g` (equivalently `q=|H|`, equivalently `H`) is **unknown** to the estimator:
  the source infers `H` from noisy near-minimum alignment differences on the
  good event; it does not receive `H0`, `q`, or `g`.
- The equivalence in §3 is algebraic for a fixed `H`; the noisy step is the
  identification of `H` and of profile entries, which is only guaranteed under
  (A) and the source sample budget.
- Different admissible `g` values (divisors of `L` with `L/g <= Q`) give
  different profile objects; a uniform unknown-`g` treatment would require an
  additional selection/union argument not supplied here.
- The source result is full-length (`h=L`) and subclass-conditional; no
  unknown-length selector, no near-full extension beyond the cited separate
  note, and no general 5% theorem is claimed.

## 6. Evidence

Finite exact checks are in
[verify_506_bounded_ambiguity_lift_profile.py](verify_506_bounded_ambiguity_lift_profile.py):
exhaustive/sampled small cases over cyclic words, all admissible `g|L` with
`L/g<=Q`, verify the orbit-count definition, H-invariance, the (2)=>(3)
witness direction, and the equivalence `Pi_H(W')=Pi_H(W)` iff
`W' in Orb_H(W)` on the tested finite domain. This is finite evidence only.

## 7. References

- [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md)
- [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md)
- [list-completeness-map-506.md](list-completeness-map-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
