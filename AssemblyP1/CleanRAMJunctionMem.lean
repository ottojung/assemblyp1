import AssemblyP1.CleanRAMJunctionSummary
import AssemblyP1.CleanSuffixRAMBucketMem

/-! Two consecutive words per live node encode the incident-edge
summary. The table is initially zeroed and later updated one row at a time. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMJunctionMem
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMJunctionSummary
open CleanSuffixRAMBucketMem (addr_ne)
open CleanRAMCopy (Outside)
variable {w : ℕ}

def flagWord (b : Bool) : ℕ := if b then 1 else 0

def CellAt (s : State w) (addr : ℕ) (c : Summary) : Prop :=
  s.mem (encode w addr)=encode w c.last ∧
    s.mem (encode w (addr+1))=encode w (flagWord c.varied)

def TableAt (s : State w) (base K : ℕ) (xs : List Pair) : Prop :=
  ∀ v<K,CellAt s (base+2*v) (cell xs v)

theorem zero_at (s : State w) (base K : ℕ)
    (hz : ∀ i<2*K,s.mem (encode w (base+i))=encode w 0) :
    TableAt s base K [] := by
  intro v hv
  refine ⟨hz _ (by omega),?_⟩
  rw [show base+2*v+1=base+(2*v+1) by omega,hz _ (by omega)]
  rfl

theorem update_at (s t : State w) (base K : ℕ) (xs : List Pair) (p : Pair)
    (hp : p.1<K) (hf : base+2*K<2^w) (hm : TableAt s base K xs)
    (hn : CellAt t (base+2*p.1) (push (cell xs p.1) p.2))
    (hframe : ∀ x,x≠encode w (base+2*p.1) → x≠encode w (base+2*p.1+1) → t.mem x=s.mem x) :
    TableAt t base K (p::xs) := by
  intro v hv
  rw [cell_cons]
  by_cases he : p.1=v
  · subst v
    simpa using hn
  · rw [ite_eq_right he]
    refine ⟨?_,?_⟩
    · rw [hframe _ (addr_ne _ _ (by omega) (by omega) (by omega))
        (addr_ne _ _ (by omega) (by omega) (by omega))]
      exact (hm v hv).1
    · rw [hframe _ (addr_ne _ _ (by omega) (by omega) (by omega))
        (addr_ne _ _ (by omega) (by omega) (by omega))]
      exact (hm v hv).2

theorem frame (s t : State w) (base K : ℕ) (xs : List Pair) (hm : TableAt s base K xs)
    (hf : ∀ i<2*K,t.mem (encode w (base+i))=s.mem (encode w (base+i))) :
    TableAt t base K xs := by
  intro v hv
  exact ⟨(hf _ (by omega)).trans (hm v hv).1,by
    rw [show base+2*v+1=base+(2*v+1) by omega,hf _ (by omega)]
    exact (hm v hv).2⟩

#print axioms update_at
end AssemblyP1.CleanRAMJunctionMem
