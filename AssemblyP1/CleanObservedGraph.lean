import AssemblyP1.CleanVertexIndex

/-! Dense observed graph: each original edge label is stored once,
with two integer endpoints and the shared histogram payload. In the
per-length loops, only the endpoints and payloads are accessed. -/
namespace AssemblyP1.CleanObservedGraph
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open CleanFixedTrie CleanReadDictionary CleanCircularMatcher CleanTrieHistogram
open CleanObservedIndex CleanVertexIndex CleanIndexedEuler

variable {L : ℕ}

structure Arc (L K : ℕ) where
  word : DNARead L
  entry : Entry
  tail : Fin K
  head : Fin K

def arc? (d : Dictionary) (p : DNARead L × Entry) : Option (Arc L d.next) := do
  let i ← vertexId d (winPrefix p.1)
  let j ← vertexId d (winSuffix p.1)
  return ⟨p.1,p.2,i,j⟩

theorem arc?_eq (d : Dictionary) (p : DNARead L × Entry) (e : Arc L d.next) :
    arc? d p=some e ↔
      e.word=p.1 ∧ e.entry=p.2 ∧
      vertexId d (winPrefix p.1)=some e.tail ∧
      vertexId d (winSuffix p.1)=some e.head := by
  obtain ⟨w,v⟩ := p
  obtain ⟨u,f,i,j⟩ := e
  unfold arc?
  cases hi : vertexId d (winPrefix w) <;>
    cases hj : vertexId d (winSuffix w) <;>
    simp [hi,hj,Arc.mk.injEq,and_assoc,and_left_comm,and_comm,eq_comm]

def arcList (es : List (DNARead L × Entry)) : List (Arc L (vertexDictionary es).next) :=
  es.filterMap (arc? (vertexDictionary es))

theorem arcList_mem (es : List (DNARead L × Entry)) (e : Arc L (vertexDictionary es).next) :
    e∈arcList es ↔
      (e.word,e.entry)∈es ∧
      vertexId (vertexDictionary es) (winPrefix e.word)=some e.tail ∧
      vertexId (vertexDictionary es) (winSuffix e.word)=some e.head := by
  unfold arcList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨hw,hv,hi,hj⟩ := (arc?_eq _ _ _).mp he
    have hpair : p=(e.word,e.entry) := Prod.ext hw.symm hv.symm
    subst p
    exact ⟨hp,hi,hj⟩
  · rintro ⟨he,hi,hj⟩
    exact ⟨_,he,(arc?_eq _ _ _).mpr ⟨rfl,rfl,hi,hj⟩⟩

theorem arc?_exists (es : List (DNARead L × Entry)) (p : DNARead L × Entry)
    (hp : p∈es) : ∃ e,arc? (vertexDictionary es) p=some e := by
  obtain ⟨i,hi⟩ := (vertexId_exists es (winPrefix p.1)).mpr
    ((vertex_mem es _).mpr ⟨p,hp,Or.inl rfl⟩)
  obtain ⟨j,hj⟩ := (vertexId_exists es (winSuffix p.1)).mpr
    ((vertex_mem es _).mpr ⟨p,hp,Or.inr rfl⟩)
  exact ⟨⟨p.1,p.2,i,j⟩,(arc?_eq _ _ _).mpr ⟨rfl,rfl,hi,hj⟩⟩

theorem map_filterMap_full {A B : Type} (f : A → Option B) (g : B → A)
    (xs : List A) (h : ∀ x∈xs,∃ y,f x=some y ∧ g y=x) :
    (xs.filterMap f).map g=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨y,hy,hg⟩ := h x List.mem_cons_self
    simp [List.filterMap_cons,hy,hg,ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem arcList_labels (es : List (DNARead L × Entry)) :
    (arcList es).map (fun e => (e.word,e.entry))=es := by
  apply map_filterMap_full
  intro p hp
  obtain ⟨e,he⟩ := arc?_exists es p hp
  obtain ⟨hw,hp',_,_⟩ := (arc?_eq _ _ _).mp he
  exact ⟨e,he,Prod.ext hw hp'⟩

theorem arcList_length (es : List (DNARead L × Entry)) :
    (arcList es).length=es.length := by
  rw [←List.length_map (f := fun e : Arc L (vertexDictionary es).next => (e.word,e.entry)),
    arcList_labels]

def arcArray (es : List (DNARead L × Entry)) : Array (Arc L (vertexDictionary es).next) :=
  (arcList es).toArray

@[simp] theorem arcArray_size (es : List (DNARead L × Entry)) :
    (arcArray es).size=es.length := by simp [arcArray,arcList_length]

theorem arcArray_edges (es : List (DNARead L × Entry))
    (e : Arc L (vertexDictionary es).next) (he : e∈(arcArray es).toList) :
    (e.word,e.entry)∈es ∧
      vertexId (vertexDictionary es) (winPrefix e.word)=some e.tail ∧
      vertexId (vertexDictionary es) (winSuffix e.word)=some e.head := by
  apply (arcList_mem es e).mp
  simpa [arcArray] using he

/-- The same dense endpoint ID means the same (L-1)-mer, even for a
head/tail comparison. -/
theorem endpoints_equal (es : List (DNARead L × Entry))
    (e f : Arc L (vertexDictionary es).next) (he : e∈arcList es) (hf : f∈arcList es) :
    e.head=f.tail ↔ winSuffix e.word=winPrefix f.word := by
  have h1 := (arcList_mem es e).mp he |>.2.2
  have h2 := (arcList_mem es f).mp hf |>.2.1
  constructor
  · intro h
    rw [h] at h1
    exact vertexId_inj _ (build_valid _) _ _ _ h1 h2
  · intro h
    rw [h,h2] at h1
    exact Option.some.inj h1.symm

open scoped Classical

/-- A proof-only bijection from the actual touched vertices to the
allocated dense IDs. The executable lookup is vertexId. -/

noncomputable def vertexEquiv (es : List (DNARead L × Entry)) :
    {v // v∈vertexSet ((es.map Prod.fst).toFinset)} ≃ Fin (vertexDictionary es).next := by
  classical
  let f := fun v : {v // v∈vertexSet ((es.map Prod.fst).toFinset)} =>
    Classical.choose ((vertexId_exists es v.val).mpr v.property)
  have hf (v : {v // v∈vertexSet ((es.map Prod.fst).toFinset)}) :
      vertexId (vertexDictionary es) v.val=some (f v) :=
    Classical.choose_spec ((vertexId_exists es v.val).mpr v.property)
  apply Equiv.ofBijective f
  constructor
  · intro v w h
    apply Subtype.ext
    have hv := hf v
    rw [h] at hv
    exact vertexId_inj _ (build_valid _) _ _ _ hv (hf w)
  · intro i
    obtain ⟨v,hv⟩ := vertexId_surj es i
    let u : {v // v∈vertexSet ((es.map Prod.fst).toFinset)} :=
      ⟨v,(vertexId_exists es v).mp ⟨i,hv⟩⟩
    exact ⟨u,Option.some.inj ((hf u).symm.trans hv)⟩

theorem vertexEquiv_spec (es : List (DNARead L × Entry))
    (v : {v // v∈vertexSet ((es.map Prod.fst).toFinset)}) :
    vertexId (vertexDictionary es) v.val=some (vertexEquiv es v) := by
  classical
  unfold vertexEquiv
  exact Classical.choose_spec ((vertexId_exists es v.val).mpr v.property)

theorem graph_vertices_card (es : List (DNARead L × Entry)) :
    (vertexDictionary es).next=(vertexSet ((es.map Prod.fst).toFinset)).card := by
  classical
  have h := Fintype.card_congr (vertexEquiv es)
  simpa using h.symm

#print axioms arcList_labels
#print axioms arcArray_edges
#print axioms endpoints_equal
#print axioms vertexEquiv_spec
#print axioms graph_vertices_card
end AssemblyP1.CleanObservedGraph
