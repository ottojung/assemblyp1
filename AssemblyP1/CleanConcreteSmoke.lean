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

/-! Independent small-word checks of the actual minimum-rotation and
candidate-local suffix indexing routines, including clone-heavy words.
These are regression checks, not substitutes for the semantic proof. -/

def ternaryGenome (h code : ℕ) (hp : 0 < h) : DNAGenome :=
  ⟨h, hp, fun i => ⟨(code / 3^i.val) % 3, by omega⟩⟩

def checkMinimum (D : DNAGenome) : Bool :=
  let start := CleanConcreteComposition.minStart D.len D
  let w := CleanCircularMatcher.readWord (D.window D.len start)
  (List.finRange D.len).all (fun r =>
    decide (w ≤ CleanCircularMatcher.readWord (D.window D.len r))) &&
  decide (CleanMinRotation.boothComps D.sym D.len_pos ≤ 6*D.len)

/-- Independent direct enumeration of the support edges of each vertex.
List operations here are deliberately naive: this is a tiny test oracle,
not an algorithm used in the estimator. -/
def bruteJunction (L : ℕ) (ws : List (List DNA)) (v : List DNA) : Bool :=
  let out := (ws.filter (fun w => w.take (L-1) == v)).eraseDups
  let inc := (ws.filter (fun w => w.drop 1 == v)).eraseDups
  out.length != 1 || inc.length != 1

def checkLocalIndex (D : DNAGenome) (L : ℕ) : Bool :=
  let ix := indexer CleanConcreteComposition.minStart L D
  let rs := List.finRange D.len
  let word := fun r => CleanCircularMatcher.readWord (D.window L r)
  let words := rs.map word
  let junc := fun r => bruteJunction L words ((word r).take (L-1))
  let hasJunction := rs.any junc
  let expected := fun r => if hasJunction then junc r
    else words.all (fun w => decide (word r ≤ w))
  let sameIds := rs.all (fun r => rs.all (fun s =>
    ((ix.ids r == ix.ids s) == (word r == word s))))
  let exactReps := rs.all (fun r =>
    ix.representatives.contains (ix.ids r).val == expected r)
  let noSpurious := ix.representatives.all (fun i =>
    rs.any (fun r => (ix.ids r).val == i && expected r))
  sameIds && exactReps && noSpurious

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
#guard (List.range 7).all fun k =>
  (List.range (3^(k+1))).all fun code =>
    checkMinimum (ternaryGenome (k+1) code (by omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
#guard (List.range 5).all fun k =>
  (List.range (3^(k+2))).all fun code =>
    let D := ternaryGenome (k+2) code (by omega)
    (List.range (k+1)).all (fun j => checkLocalIndex D (j+2))

end AssemblyP1.CleanConcreteSmoke
