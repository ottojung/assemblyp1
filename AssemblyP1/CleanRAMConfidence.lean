import AssemblyP1.CleanLinearRuntime
import Mathlib.Data.Nat.Bits

/-! Canonical external confidence representation. The statistical
parameter is a natural exponent. This encoder describes the input
convention, not an instruction executed by the reconstruction program. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMConfidence
open CleanLinearRuntime

def encode (s : ℕ) : List Bool := s.bits.reverse

def Normalized (bs : List Bool) : Prop := bs=[] ∨ ∃ rest,bs=true::rest

theorem bitsVal_snoc (bs : List Bool) (b : Bool) :
    bitsVal (bs++[b])=2*bitsVal bs+(if b then 1 else 0) := by
  induction bs with
  | nil => simp [bitsVal]
  | cons a bs ih =>
    simp only [List.cons_append,bitsVal,List.length_append,List.length_singleton,pow_succ,ih]
    ring

theorem encode_spec (s : ℕ) : bitsVal (encode s)=s ∧ Normalized (encode s) := by
  induction s using Nat.binaryRec' with
  | zero => simp [encode,bitsVal,Normalized]
  | bit b m hm ih =>
    have he : encode (Nat.bit b m)=encode m++[b] := by
      simp [encode,Nat.bits_append_bit m b hm]
    rw [he,bitsVal_snoc,ih.1]
    refine ⟨?_,?_⟩
    · cases b <;> simp [Nat.bit]
    · rcases ih.2 with hz|⟨rest,hr⟩
      · have hm0 : m=0 := by rw [←ih.1,hz]; rfl
        rw [hz,hm hm0]
        exact Or.inr ⟨[],rfl⟩
      · rw [hr]
        exact Or.inr ⟨rest++[b],rfl⟩

theorem value (s : ℕ) : bitsVal (encode s)=s := (encode_spec s).1
theorem normalized (s : ℕ) : Normalized (encode s) := (encode_spec s).2

#print axioms encode_spec
end AssemblyP1.CleanRAMConfidence
