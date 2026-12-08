import AssemblyP1.CleanConcreteComposition
import AssemblyP1.CleanPrimitiveSmoke

namespace AssemblyP1.CleanConcreteSmoke
open SourceFaithfulIs ResearchQuestions
open CleanStrongConnectivity CleanDenseAdjacency CleanStackEuler
open CleanDenseSpelling CleanNearIndex CleanLocalJunctions

-- Weakly connected directed paths are not realizable circular supports.
#guard !(strongCheck (fun _ : Fin 2 => (0 : Fin 3)) (fun i => (⟨i.val+1,by omega⟩ : Fin 3)))
#guard strongCheck (fun i : Fin 3 => i) (fun i => ⟨(i.val+1)%3,by omega⟩)
#guard !(strongCheck (fun i : Fin 2 => i) (fun i => i))
#guard strongCheck CleanPrimitiveSmoke.tail CleanPrimitiveSmoke.head

def cycleGraph := egraph (fun i : Fin 3 => i)
  (fun i => (⟨(i.val+1)%3,by omega⟩ : Fin 3)) (fun _ => 2)
def cycleWord (i : Fin 3) : DNARead 2 :=
  fun j => ⟨(i.val+j.val)%3,by omega⟩

#guard checkTour cycleGraph (denseTour cycleGraph (by decide)) 0
#guard let D := realizeDense cycleGraph cycleWord
       (List.finRange D.len).map D.sym == [0,1,2,0,1,2]

def zeroStart : MinStart := fun _ D => ⟨0,D.len_pos⟩
def branching : DNAGenome := ⟨4,by decide,fun i => if i.val=3 then 1 else 0⟩

-- AAAB at L=2 has distinct outgoing AA and AB at A;
-- both AA occurrences may occur in the representative list.
#guard let ix := indexer zeroStart 2 branching
       ix.representatives.length == 3
#guard let ix := indexer zeroStart 2 branching
       (ix.ids ⟨0,by decide⟩ == ix.ids ⟨1,by decide⟩) && (ix.ids ⟨1,by decide⟩ != ix.ids ⟨2,by decide⟩) &&
       (ix.ids ⟨2,by decide⟩ != ix.ids ⟨3,by decide⟩) &&
       (ix.representatives.contains (ix.ids ⟨0,by decide⟩).val) &&
       (ix.representatives.contains (ix.ids ⟨2,by decide⟩).val) &&
       !(ix.representatives.contains (ix.ids ⟨3,by decide⟩).val)

/-- All two-vertex complete directed supports with equal cross-edge
weights and small positive self-loop weights. -/
def checkTwoVertex (a b c : ℕ) : Bool :=
  let g := egraph (fun i : Fin 4 => (⟨i.val / 2, by omega⟩ : Fin 2))
    (fun i => (⟨i.val % 2, by omega⟩ : Fin 2))
    (fun i => if i.val=0 then a else if i.val=3 then c else b)
  checkTour g (denseTour g (by decide)) 0

#guard (List.range 5).all fun a =>
  (List.range 5).all fun b =>
    (List.range 5).all fun c => checkTwoVertex (a+1) (b+1) (c+1)

end AssemblyP1.CleanConcreteSmoke
