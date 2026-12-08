import AssemblyP1.CleanObservedIndex
import AssemblyP1.CleanTrieDenseIds
import AssemblyP1.CleanIndexedEuler

/-! Construct dense IDs for the endpoints of observed support edges by
a second fixed-alphabet trie. There are two insertions per distinct
edge and each word has length L-1. The proof does not assume an
oracle for substring equality or use hashes. -/
namespace AssemblyP1.CleanVertexIndex
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open CleanFixedTrie CleanReadDictionary CleanCircularMatcher CleanTrieHistogram
open CleanTrieDenseIds CleanIndexedEuler

variable {L : ℕ}

def vertexRecords (es : List (DNARead L × Entry)) :
    List (Block × List (Fin 4)) :=
  es.flatMap (fun e => [(.first,readWord (winPrefix e.1)),(.first,readWord (winSuffix e.1))])

def vertexDictionary (es : List (DNARead L × Entry)) : Dictionary :=
  build (vertexRecords es)

theorem vertexRecords_length (es : List (DNARead L × Entry)) :
    (vertexRecords es).length=2*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [vertexRecords,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

theorem vertexRecords_uniform (es : List (DNARead L × Entry)) :
    ∀ p∈vertexRecords es,p.2.length=L-1 := by
  intro p hp
  obtain ⟨e,he,hp'⟩ := List.mem_flatMap.mp hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp'
  rcases hp' with h|h <;> rw [h] <;> simp

theorem vertexRecords_mem (es : List (DNARead L × Entry)) (w : List (Fin 4)) :
    (∃ p∈vertexRecords es,p.2=w) ↔
      ∃ e∈es,w=readWord (winPrefix e.1) ∨ w=readWord (winSuffix e.1) := by
  constructor
  · rintro ⟨p,hp,hw⟩
    obtain ⟨e,he,hp'⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp'
    refine ⟨e,he,?_⟩
    rcases hp' with h|h <;> subst p
    · exact Or.inl hw.symm
    · exact Or.inr hw.symm
  · rintro ⟨e,he,h|h⟩
    · exact ⟨(.first,readWord (winPrefix e.1)),List.mem_flatMap.mpr ⟨e,he,by simp⟩,h.symm⟩
    · exact ⟨(.first,readWord (winSuffix e.1)),List.mem_flatMap.mpr ⟨e,he,by simp⟩,h.symm⟩

theorem vertex_mem (es : List (DNARead L × Entry)) (v : DNARead (L-1)) :
    v∈vertexSet ((es.map Prod.fst).toFinset) ↔
      ∃ e∈es,v=winPrefix e.1 ∨ v=winSuffix e.1 := by
  classical
  unfold vertexSet
  rw [Finset.mem_union]
  constructor
  · rintro (h|h)
    · obtain ⟨w,hw,hv⟩ := Finset.mem_image.mp h
      obtain ⟨e,he,he'⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
      exact ⟨e,he,Or.inl (by rw [he',hv])⟩
    · obtain ⟨w,hw,hv⟩ := Finset.mem_image.mp h
      obtain ⟨e,he,he'⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
      exact ⟨e,he,Or.inr (by rw [he',hv])⟩
  · rintro ⟨e,he,h|h⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨e.1,List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨e,he,rfl⟩),h.symm⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨e.1,List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨e,he,rfl⟩),h.symm⟩)

theorem vertex_present (es : List (DNARead L × Entry)) (v : DNARead (L-1)) :
    (lookup (vertexDictionary es).root (readWord v)).isSome=true ↔
      v∈vertexSet ((es.map Prod.fst).toFinset) := by
  rw [vertexDictionary,build_present,vertexRecords_mem,vertex_mem]
  constructor
  · rintro ⟨e,he,h|h⟩
    · exact ⟨e,he,Or.inl (readWord_injective _ h)⟩
    · exact ⟨e,he,Or.inr (readWord_injective _ h)⟩
  · rintro ⟨e,he,h|h⟩
    · exact ⟨e,he,Or.inl (congrArg readWord h)⟩
    · exact ⟨e,he,Or.inr (congrArg readWord h)⟩

def vertexId (d : Dictionary) (v : DNARead L) : Option (Fin d.next) :=
  match lookup d.root (readWord v) with
  | none => none
  | some e => if h : e.id < d.next then some ⟨e.id,h⟩ else none

theorem vertexId_some (d : Dictionary) (hd : d.Valid) (v : DNARead L)
    (i : Fin d.next) :
    vertexId d v=some i ↔ ∃ e,lookup d.root (readWord v)=some e ∧ e.id=i.val := by
  unfold vertexId
  cases he : lookup d.root (readWord v) with
  | none => simp [he]
  | some e =>
    simp [hd.1 _ _ he,Fin.ext_iff]

theorem vertexId_inj (d : Dictionary) (hd : d.Valid)
    (v w : DNARead L) (i : Fin d.next)
    (hv : vertexId d v=some i) (hw : vertexId d w=some i) : v=w := by
  obtain ⟨e,he,hi⟩ := (vertexId_some d hd v i).mp hv
  obtain ⟨f,hf,hj⟩ := (vertexId_some d hd w i).mp hw
  exact readWord_injective _ (hd.2 _ _ _ _ he hf (hi.trans hj.symm))

theorem vertexId_exists (es : List (DNARead L × Entry)) (v : DNARead (L-1)) :
    (∃ i,vertexId (vertexDictionary es) v=some i) ↔
      v∈vertexSet ((es.map Prod.fst).toFinset) := by
  rw [←vertex_present]
  let d := vertexDictionary es
  have hd : d.Valid := build_valid _
  change (∃ i,vertexId d v=some i) ↔ _
  cases he : lookup d.root (readWord v) with
  | none => simp [vertexId,he,d]
  | some e =>
    constructor
    · intro _
      simp [d,he]
    · intro _
      exact ⟨⟨e.id,hd.1 _ _ he⟩,(vertexId_some d hd v _).mpr ⟨e,he,rfl⟩⟩

theorem vertexId_surj (es : List (DNARead L × Entry)) (i : Fin (vertexDictionary es).next) :
    ∃ v : DNARead (L-1),vertexId (vertexDictionary es) v=some i := by
  obtain ⟨w,e,he,hid⟩ := dense_build (vertexRecords es) i.val i.isLt
  have hw := (build_present (vertexRecords es) w).mp (by simp [he])
  obtain ⟨p,hp,hword⟩ := (vertexRecords_mem es w).mp hw
  rcases hword with h|h
  · exact ⟨winPrefix p.1,(vertexId_some _ (build_valid _) _ _).mpr ⟨e,by rw [←h]; exact he,hid⟩⟩
  · exact ⟨winSuffix p.1,(vertexId_some _ (build_valid _) _ _).mpr ⟨e,by rw [←h]; exact he,hid⟩⟩

theorem vertex_count_bound (es : List (DNARead L × Entry)) :
    (vertexDictionary es).next≤2*es.length := by
  unfold vertexDictionary
  exact (build_next_le _).trans (vertexRecords_length es).le

theorem vertex_build_visits (es : List (DNARead L × Entry)) (hL : 0 < L) :
    buildVisits (vertexRecords es)=4*es.length*L := by
  rw [buildVisits_uniform _ (L-1) (vertexRecords_uniform es),vertexRecords_length]
  have h : L-1+1=L := by omega
  rw [h]
  ring

#print axioms vertex_present
#print axioms vertexId_inj
#print axioms vertexId_exists
#print axioms vertexId_surj
#print axioms vertex_build_visits
end AssemblyP1.CleanVertexIndex
