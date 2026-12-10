import AssemblyP1.CleanStrongSupport
import AssemblyP1.CleanStackRuntimeWordRam

/-! Runtime of the actual bounded-degree support guard. Count the
recursive traversal, including duplicated queue entries, and charge
both directed searches even if the first one rejects. -/
set_option autoImplicit false
namespace AssemblyP1.CleanConnectivityRuntime
open CleanDenseReachability CleanDenseAdjacency CleanStrongConnectivity
open CleanStackRuntimeWordRam CleanObservedConnectivity CleanStrongSupport
open CleanObservedGraph CleanVertexIndex CleanFixedTrie
open SourceFaithfulIs ResearchQuestions
variable {m E : ℕ}

def stepVisits (ns : Fin m → List (Fin m)) (s : State m) : ℕ :=
  match s.todo with
  | [] => 1
  | v::_ => if seen s v then 4 else 6+2*(ns v).length

theorem stepVisits_le (ns : Fin m → List (Fin m)) (s : State m)
    (hd : ∀ v,(ns v).length≤4) : stepVisits ns s≤14 := by
  unfold stepVisits
  cases ht : s.todo with
  | nil => simp
  | cons v vs =>
    simp only
    split
    · decide
    · have h := hd v; omega

def runVisits (ns : Fin m → List (Fin m)) : ℕ → State m → ℕ
  | 0,_ => 1
  | f+1,s => if s.todo.isEmpty then 1
    else 1+stepVisits ns s+runVisits ns f (step ns s)

theorem runVisits_le (ns : Fin m → List (Fin m)) (hd : ∀ v,(ns v).length≤4)
    (f : ℕ) (s : State m) : runVisits ns f s≤15*f+1 := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    unfold runVisits
    split
    · omega
    · have h := stepVisits_le ns s hd
      have hr := ih (step ns s)
      omega

def directedVisits (tail head : Fin E → Fin m) (root : Fin m) : ℕ :=
  bucketsOps m E+m+
    runVisits (dirNeighbors tail head) (1+4*m) (init root)+
    3*(List.finRange E).length

theorem directedVisits_le (tail head : Fin E → Fin m) (root : Fin m)
    (hd : ∀ v : Fin m,(row (rows tail) v).length≤4) :
    directedVisits tail head root≤62*m+6*E+17 := by
  have h := runVisits_le (dirNeighbors tail head) (dir_degree tail head 4 hd)
    (1+4*m) (init root)
  unfold directedVisits
  rw [bucketsOps_eq,List.length_finRange]
  omega

/-- The array conversion is shared; charge the forward and reverse
searches and the incident-edge checks regardless of early exits. -/
def strongVisits (tail head : Fin E → Fin m) : ℕ :=
  E+1+if h : 0<E then
    directedVisits tail head (tail ⟨0,h⟩)+
      directedVisits head tail (tail ⟨0,h⟩)
  else 0

theorem strongVisits_le (tail head : Fin E → Fin m)
    (ht : ∀ v : Fin m,(row (rows tail) v).length≤4)
    (hh : ∀ v : Fin m,(row (rows head) v).length≤4) :
    strongVisits tail head≤124*m+13*E+35 := by
  unfold strongVisits
  split_ifs with h
  · have h1 := directedVisits_le tail head (tail ⟨0,h⟩) ht
    have h2 := directedVisits_le head tail (tail ⟨0,h⟩) hh
    omega
  · omega

theorem sourceStrongVisits_le {L : ℕ} (es : List (DNARead L × Entry))
    (hn : (es.map Prod.fst).Nodup) (hL : 0<L) :
    strongVisits (fun i : Fin (arcArray es).size => (atArc es i).tail)
      (fun i : Fin (arcArray es).size => (atArc es i).head)
    ≤124*(vertexDictionary es).next+13*(arcArray es).size+35 := by
  apply strongVisits_le
  · intro v
    exact row_length_le_four _ v (fun i => (atArc es i).word ⟨L-1,by omega⟩)
      (tail_letter_inj es hn hL)
  · intro v
    exact row_length_le_four _ v (fun i => (atArc es i).word ⟨0,hL⟩)
      (head_letter_inj es hn hL)

#print axioms runVisits_le
#print axioms sourceStrongVisits_le
end AssemblyP1.CleanConnectivityRuntime
