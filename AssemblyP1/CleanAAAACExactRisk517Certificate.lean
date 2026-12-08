import AssemblyP1.ResearchStatistics

/-!
# Exhaustive decision certificate for the clean `AAAAC`, `L = 2` case (#517)

The truth is the length-5 circular word `AAAAC`. At read length 2 its
positive read types are `AA`, `AC`, `CA`, with multiplicities `(3,1,1)`.
Every same-length circular competitor is a spelling `f : Fin 5 → DNA`;
`isRot5 f` says it is a rotation of the truth.

The certificate says: for every nonrotational spelling `f` and every
nonnegative triple `(k0,k1,k2)` of read multiplicities with
`k0+k1+k2 = n`, if a competitor's projected likelihood product beats the
truth's, i.e. `cnt f AA ^ k0 * cnt f AC ^ k1 * cnt f CA ^ k2 ≥ 3 ^ k0`,
then at `n = 2,3` necessarily `k0 = n` (all reads `AA`) or
`6 ^ k0 ≤ 2 ^ n`. This is the finite case split used by the paper note;
it is proved by kernel evaluation, with no search program.
-/

namespace AssemblyP1.CleanAAAACExactRisk517

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open SourceFaithfulIs ResearchQuestions
open scoped Classical BigOperators

/-- The truth spelling `AAAAC` (`0 = A`, `1 = C`). -/
def S5 : Fin 5 → DNA := ![0,0,0,0,1]

/-- The length-2 read `AA`. -/
def aa : DNARead 2 := ![0,0]

/-- The length-2 read `AC`. -/
def ac : DNARead 2 := ![0,1]

/-- The length-2 read `CA`. -/
def ca : DNARead 2 := ![1,0]

/-- Cyclic symbol access for a length-5 spelling. -/
def cyc5 (f : Fin 5 → DNA) (i : Nat) : DNA :=
  f ⟨i % 5, Nat.mod_lt _ (by decide)⟩

/-- The length-2 circular window at a start of a length-5 spelling. -/
def win5 (f : Fin 5 → DNA) (r : Fin 5) : DNARead 2 :=
  fun d => cyc5 f (r.val + d.val)

/-- Multiplicity of a read type in a length-5 circular spelling. -/
def cnt (f : Fin 5 → DNA) (w : DNARead 2) : Nat :=
  (Finset.univ.filter (fun r : Fin 5 => win5 f r = w)).card

/-- `f` is a rotation of the truth spelling `AAAAC`. -/
def isRot5 (f : Fin 5 → DNA) : Prop :=
  ∃ k : Fin 5, ∀ i : Fin 5,
    f ⟨(i.val + k.val) % 5, Nat.mod_lt _ (by decide)⟩ = S5 i

instance : DecidablePred isRot5 := fun f => by unfold isRot5; infer_instance

/-- Exhaustive certificate at `n = 2`. -/
theorem exhaustive_certificate_two :
    ∀ f : Fin 5 → DNA, ¬ isRot5 f → ∀ k0 k1 k2 : Fin 3,
      k0.val + k1.val + k2.val = 2 →
      cnt f aa ^ k0.val * cnt f ac ^ k1.val * cnt f ca ^ k2.val ≥
        3 ^ k0.val →
      k0.val = 2 ∨ 6 ^ k0.val ≤ 2 ^ 2 := by
  decide

/-- Exhaustive certificate at `n = 3`. -/
theorem exhaustive_certificate_three :
    ∀ f : Fin 5 → DNA, ¬ isRot5 f → ∀ k0 k1 k2 : Fin 4,
      k0.val + k1.val + k2.val = 3 →
      cnt f aa ^ k0.val * cnt f ac ^ k1.val * cnt f ca ^ k2.val ≥
        3 ^ k0.val →
      k0.val = 3 ∨ 6 ^ k0.val ≤ 2 ^ 3 := by
  decide

#print axioms exhaustive_certificate_two
#print axioms exhaustive_certificate_three

end AssemblyP1.CleanAAAACExactRisk517
