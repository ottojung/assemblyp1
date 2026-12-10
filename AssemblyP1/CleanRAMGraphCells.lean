import AssemblyP1.CleanRAMTrieTerminal
import AssemblyP1.CleanObservedIndex
import AssemblyP1.CleanRAMSpill
import AssemblyP1.CleanRAMCopy

/-! The source observed-support array is represented by four words
per terminal ID. A nonzero pointer+1 refers to a read in the original
input; the other words are its three dictionary counts.
Repeated occurrences overwrite the same slot, exactly as collect. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphCells
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanRAMTrieTerminal CleanFixedTrie CleanIndexedOverwrite
open ResearchQuestions
open CleanRAMCopy (Outside)
variable {w L : ℕ}

def CellAt (s : State w) (lo hi base : ℕ) : Option (DNARead L × Entry) → Prop
  | none => s.mem (encode w base)=encode w 0
  | some (u,e) =>
    ∃ p,lo≤p ∧ p+L≤hi ∧
      s.mem (encode w base)=encode w (p+1) ∧
      s.mem (encode w (base+1))=encode w e.first ∧
      s.mem (encode w (base+2))=encode w e.second ∧
      s.mem (encode w (base+3))=encode w e.third ∧ ReadAt s p u

def CellsAt (s : State w) (lo hi base : ℕ) (a : Array (Option (DNARead L × Entry))) : Prop :=
  ∀ i< a.size,CellAt s lo hi (base+4*i) a[i]!

theorem cell_frame (s t : State w) (lo hi base : ℕ)
    (v : Option (DNARead L × Entry)) (h : CellAt s lo hi base v)
    (hc : ∀ i<4,t.mem (encode w (base+i))=s.mem (encode w (base+i)))
    (hr : ∀ j,lo≤j → j< hi → t.mem (encode w j)=s.mem (encode w j)) :
    CellAt t lo hi base v := by
  cases v with
  | none =>
    change t.mem (encode w base)=encode w 0
    have he : t.mem (encode w base)=s.mem (encode w base) := by simpa using hc 0 (by decide)
    exact he.trans h
  | some q =>
    obtain ⟨p,hlo,hhi,hp,h1,h2,h3,hu⟩ := h
    refine ⟨p,hlo,hhi,?_,?_,?_,?_,?_⟩
    · have he : t.mem (encode w base)=s.mem (encode w base) := by simpa using hc 0 (by decide)
      exact he.trans hp
    · exact (hc 1 (by decide)).trans h1
    · exact (hc 2 (by decide)).trans h2
    · exact (hc 3 (by decide)).trans h3
    · intro i
      rw [hr _ (by omega) (by have := i.isLt; omega)]
      exact hu i

theorem empty_cells (s : State w) (lo hi base K : ℕ)
    (hz : ∀ i<4*K,s.mem (encode w (base+i))=encode w 0) :
    CellsAt s lo hi base (Array.replicate K (none : Option (DNARead L × Entry))) := by
  intro i hi
  have h : i< K := by simpa using hi
  rw [getElem!_pos (Array.replicate K (none : Option (DNARead L × Entry))) i hi]
  simp [CellAt]; exact hz (4*i) (by omega)

theorem update_cells (s t : State w) (lo hi base : ℕ) (a : Array (Option (DNARead L × Entry)))
    (p : DNARead L × Entry) (k : ℕ) (hk : k< a.size)
    (h : CellsAt s lo hi base a)
    (hfit : base+4*a.size<2^w) (hinput : hi≤ base)
    (hc : CellAt t lo hi (base+4*k) (some p))
    (hf : ∀ x,Outside x (base+4*k) 4 → t.mem x=s.mem x) :
    CellsAt t lo hi base (update a (k,p)) := by
  intro i hi'
  have hi'':i< a.size := by simpa using hi'
  rw [update_at _ _ _ hi'']
  by_cases he : k=i
  · subst i; simpa using hc
  · rw [ite_eq_right he]
    apply cell_frame s t lo hi (base+4*i) _ (h i hi'')
    · intro j hj
      apply hf
      unfold Outside
      rw [encode_exact _ _ (by omega)]
      omega
    · intro j hj hj'
      apply hf
      unfold Outside
      rw [encode_exact _ _ (by omega)]
      omega

theorem result_fields (s : State w) (e : Entry) (he : result s=some e) :
    regVal s 6=e.id+1 ∧ regVal s 7=e.first ∧ regVal s 8=e.second ∧ regVal s 9=e.third := by
  unfold result at he
  split at he
  · contradiction
  · rename_i hn
    have hh := Option.some.inj he
    cases e with
    | mk id first second third =>
      simp only [Entry.mk.injEq] at hh
      obtain ⟨h0,h1,h2,h3⟩ := hh
      change regVal s 6=id+1 ∧ regVal s 7=first ∧ regVal s 8=second ∧ regVal s 9=third
      exact ⟨by omega,h1,h2,h3⟩

#print axioms update_cells
#print axioms result_fields
end AssemblyP1.CleanRAMGraphCells
