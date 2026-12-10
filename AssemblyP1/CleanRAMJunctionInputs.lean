import AssemblyP1.CleanRAMJunctionLoop
import AssemblyP1.CleanRAMRepresentativePairs

/-! Relate contiguous node/edge ID arrays to the source occurrence pairs.
The incoming scan uses two slices, so it requires no rotated copy. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMJunctionInputs
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMJunctionSummary CleanRAMJunctionStep
open CleanRAMRepresentativePairs (IDsAt)
open CleanLocalJunctions
open ResearchQuestions SourceFaithfulIs
variable {w : ℕ}

theorem pairs_length {G K E : ℕ} (nodes : Fin G → Fin K) (edges : Fin G → Fin E) :
    (pairs nodes edges).length=G := by simp [pairs]

theorem pairs_bound {G K : ℕ} (nodes edges : Fin G → Fin K) :
    ∀ p∈pairs nodes edges,p.1<K ∧ p.2<K := by
  intro p hp
  obtain ⟨r,he⟩ := List.mem_ofFn.mp hp
  subst p
  exact ⟨(nodes r).isLt,(edges r).isLt⟩

theorem pair_at {G K E : ℕ} (nodes : Fin G → Fin K) (edges : Fin G → Fin E)
    (i : ℕ) (p : Pair) (hp : (pairs nodes edges)[i]?=some p) :
    ∃ hi : i<G, p=((nodes ⟨i,hi⟩).val,(edges ⟨i,hi⟩).val) := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hp
  have hi' : i<G := by simpa [pairs] using hi
  exact ⟨hi',by simpa [pairs] using he.symm⟩

theorem id_at {G K : ℕ} (s : State w) (ptr : ℕ) (ids : Fin G → Fin K)
    (hm : IDsAt s ptr (List.ofFn fun r=>(ids r).val)) (i : Fin G) :
    s.mem (encode w (ptr+i.val))=encode w (ids i).val := by
  unfold IDsAt at hm
  have h := hm i.val (by simp)
  rw [List.getElem_ofFn] at h
  exact h

theorem outgoing_at {G K E : ℕ} (s : State w) (np ep : ℕ)
    (nodes : Fin G → Fin K) (edges : Fin G → Fin E)
    (hn : IDsAt s np (List.ofFn fun r=>(nodes r).val))
    (he : IDsAt s ep (List.ofFn fun r=>(edges r).val)) :
    PairsAt s np ep (pairs nodes edges) := by
  intro i p hp
  obtain ⟨hi,rfl⟩ := pair_at nodes edges i p hp
  exact ⟨id_at s np nodes hn ⟨i,hi⟩,id_at s ep edges he ⟨i,hi⟩⟩

def incoming (D : DNAGenome) {K E : ℕ} (nodes : Fin D.len → Fin K) (edges : Fin D.len → Fin E) :
    List Pair := pairs (fun r=>nodes (nextStart D r)) edges

theorem incoming_length (D : DNAGenome) {K E : ℕ} (nodes : Fin D.len → Fin K) (edges : Fin D.len → Fin E) :
    (incoming D nodes edges).length=D.len := pairs_length _ _

theorem incoming_first (s : State w) (np ep : ℕ) (D : DNAGenome)
    {K E : ℕ} (nodes : Fin D.len → Fin K) (edges : Fin D.len → Fin E)
    (hn : IDsAt s np (List.ofFn fun r=>(nodes r).val))
    (he : IDsAt s ep (List.ofFn fun r=>(edges r).val)) :
    PairsAt s (np+1) ep ((incoming D nodes edges).take (D.len-1)) := by
  intro i p hp
  have hil := (List.getElem?_eq_some_iff.mp hp).1
  have hi : i<D.len-1 := by simpa [incoming_length,Nat.min_eq_left (Nat.sub_le _ _)] using hil
  have hi' : i+1<D.len := by omega
  have hfull : (incoming D nodes edges)[i]?=some p := by
    apply List.getElem?_eq_some_iff.mpr
    refine ⟨by rw [incoming_length]; omega,?_⟩
    have hh := (List.getElem?_eq_some_iff.mp hp).2
    rwa [List.getElem_take] at hh
  obtain ⟨_,rfl⟩ := pair_at (fun r=>nodes (nextStart D r)) edges i p hfull
  have hnext : nextStart D ⟨i,by omega⟩=⟨i+1,hi'⟩ := by
    apply Fin.ext
    simp [nextStart,Nat.mod_eq_of_lt hi']
  rw [hnext]
  constructor
  · rw [show np+1+i=np+(i+1) by omega]
    exact id_at s np nodes hn ⟨i+1,hi'⟩
  · exact id_at s ep edges he ⟨i,by omega⟩

theorem incoming_last (s : State w) (np ep : ℕ) (D : DNAGenome)
    {K E : ℕ} (nodes : Fin D.len → Fin K) (edges : Fin D.len → Fin E)
    (hn : IDsAt s np (List.ofFn fun r=>(nodes r).val))
    (he : IDsAt s ep (List.ofFn fun r=>(edges r).val)) :
    PairsAt s np (ep+(D.len-1)) ((incoming D nodes edges).drop (D.len-1)) := by
  intro i p hp
  have hG := D.len_pos
  have hil := (List.getElem?_eq_some_iff.mp hp).1
  have hi : i=0 := by
    simp [incoming_length] at hil
    omega
  subst i
  have hf : (incoming D nodes edges)[D.len-1]?=some p := by
    apply List.getElem?_eq_some_iff.mpr
    refine ⟨by rw [incoming_length]; omega,?_⟩
    have hh := (List.getElem?_eq_some_iff.mp hp).2
    simpa only [List.getElem_drop,Nat.add_zero] using hh
  obtain ⟨_,rfl⟩ := pair_at (fun r=>nodes (nextStart D r)) edges (D.len-1) p hf
  have hnext : nextStart D ⟨D.len-1,by omega⟩=⟨0,hG⟩ := by
    apply Fin.ext
    simp [nextStart,show D.len-1+1=D.len by omega]
  rw [hnext]
  constructor
  · exact id_at s np nodes hn ⟨0,hG⟩
  · simpa using id_at s ep edges he ⟨D.len-1,by omega⟩

#print axioms outgoing_at
#print axioms incoming_first
#print axioms incoming_last
end AssemblyP1.CleanRAMJunctionInputs
