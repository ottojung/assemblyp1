import AssemblyP1.CleanStackEuler
import AssemblyP1.CleanAllLengthsStructure
import AssemblyP1.CleanStatisticalTheorem

/-! Spell an actual certified Euler edge list into an indexed genome.
Only the first symbol of each edge is materialized. The proof of the
window identity does not enumerate or copy any complete L-mer. -/
namespace AssemblyP1.CleanStackSpelling
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open PopulationReduction CleanAllLengthsStructure CleanStackEuler

def firstSymbols (L : ℕ) (hL : 0< L) (T : List (DNARead L)) : Array DNA :=
  (T.map (fun w => w ⟨0,hL⟩)).toArray

@[simp] theorem firstSymbols_size (L : ℕ) (hL : 0< L) (T : List (DNARead L)) :
    (firstSymbols L hL T).size=T.length := by simp [firstSymbols]

def spellNonempty (L : ℕ) (hL : 0< L) (T : List (DNARead L)) (hT : 0< T.length) :
    DNAGenome :=
  let a := firstSymbols L hL T
  ⟨T.length,hT,fun i => a[i.val]'(by simp [a])⟩

theorem spell_sym (L : ℕ) (hL : 0< L) (T : List (DNARead L)) (hT : 0< T.length) :
    (spellNonempty L hL T hT).sym=spellWord hL T.get := by
  funext i
  change (firstSymbols L hL T)[i.val]'(by simp; exact i.isLt)=_
  unfold firstSymbols spellWord
  rw [←Array.getElem_toList]
  simp only [List.getElem_map]
  rfl

theorem spell_readCount (L : ℕ) (hL : 0< L) (T : List (DNARead L)) (hT : 0< T.length)
    (s : DNARead (L-1)) (ht : TrailEnds winPrefix winSuffix T s s) (w : DNARead L) :
    readCount (spellNonempty L hL T hT) L w=edgeUse T w := by
  have hadj : ∀ j : Fin T.length, winSuffix (T.get j)=
      winPrefix (T.get ⟨(j.val+1)%T.length,Nat.mod_lt _ hT⟩) := by
    intro j
    have hbase := trail_cyc_adj ht hT j.val j.isLt
    have b1 : cycEdge T hT j.val=T.get j := by
      unfold cycEdge
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
    have b2 : cycEdge T hT ((j.val+1)%T.length)=
        T.get ⟨(j.val+1)%T.length,Nat.mod_lt _ hT⟩ := by
      unfold cycEdge
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt (Nat.mod_lt _ hT))
    rwa [b1,b2] at hbase
  have hw (r : Fin T.length) : (spellNonempty L hL T hT).window L r=T.get r := by
    change OrientedRigidity.window hT (spellNonempty L hL T hT).sym r=_
    rw [spell_sym]
    exact spell_window T.get hT hL hadj r
  unfold readCount
  rw [←count_bridge T w]
  congr 1
  ext r
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [hw r]
  have hh := @Finset.mem_filter (Fin T.length) (fun j => T.get j=w)
    (fun a => Fintype.decidablePiFintype (T.get a) w) Finset.univ r
  exact ⟨fun h => hh.mpr ⟨Finset.mem_univ _,h⟩, fun h => (hh.mp h).2⟩

/-- Only the returned first-symbol array is stored, not the edge words. -/
def spell (L : ℕ) (T : List (DNARead L)) : DNAGenome :=
  if hL : 0< L then
    if hT : 0< T.length then spellNonempty L hL T hT
    else CleanStatisticalTheorem.fallback L
  else CleanStatisticalTheorem.fallback L

theorem spell_correct (L : ℕ) (hL : 0< L) (T : List (DNARead L)) (hT : 0< T.length)
    (s : DNARead (L-1)) (ht : TrailEnds winPrefix winSuffix T s s) :
    (spell L T).len=T.length ∧ ∀ w,readCount (spell L T) L w=edgeUse T w := by
  unfold spell
  rw [dite_eq_left hL,dite_eq_left hT]
  exact ⟨rfl,spell_readCount L hL T hT s ht⟩

#print axioms spell_sym
#print axioms spell_readCount
#print axioms spell_correct
end AssemblyP1.CleanStackSpelling
