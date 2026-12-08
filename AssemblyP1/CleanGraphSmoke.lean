import AssemblyP1.CleanConcreteComposition
import AssemblyP1.CleanGraphAssignmentProof

/-! Finite regression of the actual graph preprocessor, including
both junction and cycle branches, and independent
histogram counts. The reference assignment is intentionally slow and
not used by the estimator. -/
namespace AssemblyP1.CleanGraphSmoke
open SourceFaithfulIs ResearchQuestions
open CleanLargeScore CleanObservedGraph CleanVertexIndex
open CleanGraphAssignment CleanGraphPayload CleanArrayPropagation
open CleanCircularMatcher CleanStrongConnectivity CleanRealizableGuard CleanStrongSupport

def genome (h code : ℕ) (hp : 0<h) : DNAGenome :=
  ⟨h,hp,fun i => ⟨(code / 3^i.val)%3,by omega⟩⟩

def checkGraph (D : DNAGenome) (L : ℕ) : Bool :=
  let x := fun i : Fin D.len => D.window L i
  let y := fun i : Fin (2*D.len) =>
    if hi : i.val<D.len then D.window L ⟨i.val,hi⟩
    else D.window L ⟨0,D.len_pos⟩
  -- Extra words exercise dictionary and observed-support separation.
  let z := fun i : Fin 3 => fun _ : Fin L => (⟨i.val+1,by omega⟩ : Fin 4)
  let es := source x y z
  let arcs := arcArray es
  let prep := CleanConcreteComposition.graphPrep L _ (arcList es)
  if h : 0<arcs.size then
    let a := assignment L _ arcs
    let t := sharedTables arcs
    let w := assignReps arcs t.succ t.seed
    let flags := isRepArr arcs h
    prep.accepted && strongArcs (arcList es) &&
    decide (w.2≤arcs.size) &&
    (List.finRange arcs.size).all fun i =>
      let j := repIdx arcs h i
      let expected := (List.ofFn y).countP
        (fun v => readWord v == readWord (wordAt arcs j))
      a.rep i==j &&
      a.flag i==flags.getD i.val false &&
      prep.isRep (arcAt arcs i)==flags.getD i.val false &&
      prep.observed (arcAt arcs i)==expected
  else false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
#guard (List.range 3).all fun k =>
  (List.range (3^(k+2))).all fun code =>
    let D := genome (k+2) code (by omega)
    (List.range (k+1)).all fun j => checkGraph D (j+2)

end AssemblyP1.CleanGraphSmoke
