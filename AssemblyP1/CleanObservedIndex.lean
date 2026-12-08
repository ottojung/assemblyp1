import AssemblyP1.CleanIndexedOverwrite
import AssemblyP1.CleanLargeGuarded

/-! The first-block support, deduplicated by the shared dictionary's
integer terminal IDs. The runtime does not enumerate the ambient DNA
word universe or repeatedly compare distinct words. -/
namespace AssemblyP1.CleanObservedIndex
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open CleanFixedTrie CleanReadDictionary CleanCircularMatcher CleanTrieHistogram
open CleanIndexedOverwrite CleanLargeGuarded

variable {L a b c : ℕ}

theorem first_present (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) (i : Fin a) :
    ∃ e,lookup (build (sampleRecords x y z)).root (readWord (x i))=some e := by
  have h := (build_present (sampleRecords x y z) (readWord (x i))).mpr
    ⟨(.first,readWord (x i)),by
      unfold sampleRecords records
      apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩
  cases he : lookup (build (sampleRecords x y z)).root (readWord (x i)) with
  | none => simp [he] at h
  | some e => exact ⟨e,rfl⟩

def edgeRecords (d : Dictionary) (x : Fin a → DNARead L) :
    List (ℕ × (DNARead L × Entry)) :=
  (List.ofFn x).filterMap (fun w =>
    (lookup d.root (readWord w)).map (fun e => (e.id,(w,e))))

theorem edgeRecords_mem (d : Dictionary) (x : Fin a → DNARead L)
    (k : ℕ) (w : DNARead L) (e : Entry) :
    (k,(w,e))∈edgeRecords d x ↔
      (∃ i,x i=w) ∧ lookup d.root (readWord w)=some e ∧ k=e.id := by
  unfold edgeRecords
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hv
    cases h : lookup d.root (readWord v) with
    | none => simp [h] at he
    | some f =>
      simp only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at he
      obtain ⟨hk,hv',hf⟩ := he
      exact ⟨⟨i,hi.trans hv'⟩,by rw [←hv',←hf]; exact h,by rw [←hf]; exact hk.symm⟩
  · rintro ⟨⟨i,hi⟩,he,hk⟩
    exact ⟨w,List.mem_ofFn.mpr ⟨i,hi⟩,by simp [he,hk]⟩

theorem edgeRecords_length (d : Dictionary) (x : Fin a → DNARead L) :
    (edgeRecords d x).length≤ a := by
  unfold edgeRecords
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem edgeRecords_bound (d : Dictionary) (hd : d.Valid)
    (x : Fin a → DNARead L) (p : ℕ × (DNARead L × Entry))
    (hp : p∈edgeRecords d x) : p.1 < d.next := by
  obtain ⟨k,w,e⟩ := p
  obtain ⟨_,he,rfl⟩ := (edgeRecords_mem d x k w e).mp hp
  exact hd.1 _ e he

theorem edgeRecords_consistent (d : Dictionary) (hd : d.Valid)
    (x : Fin a → DNARead L) (p q : ℕ × (DNARead L × Entry))
    (hp : p∈edgeRecords d x) (hq : q∈edgeRecords d x) (h : p.1=q.1) :
    p.2=q.2 := by
  obtain ⟨k,w,e⟩ := p
  obtain ⟨j,v,f⟩ := q
  obtain ⟨_,he,rfl⟩ := (edgeRecords_mem d x k w e).mp hp
  obtain ⟨_,hf,rfl⟩ := (edgeRecords_mem d x j v f).mp hq
  have hw := readWord_injective L (hd.2 _ _ e f he hf h)
  subst v
  have hsame := Option.some.inj (he.symm.trans hf)
  subst f
  rfl

def edgeCells (d : Dictionary) (x : Fin a → DNARead L) :
    Array (Option (DNARead L × Entry)) :=
  collect d.next (edgeRecords d x)

theorem edgeCells_at (d : Dictionary) (hd : d.Valid)
    (x : Fin a → DNARead L) (k : ℕ) (hk : k < d.next)
    (w : DNARead L) (e : Entry) :
    (edgeCells d x)[k]! = some (w,e) ↔
      (∃ i,x i=w) ∧ lookup d.root (readWord w)=some e ∧ k=e.id := by
  rw [←edgeRecords_mem]
  constructor
  · exact collect_sound _ _ _ hk _
  · intro h
    exact collect_complete _ _ _ hk _ h
      (fun p hp he => edgeRecords_consistent d hd x p (k,(w,e)) hp h he)

/-- Compact edge list. Array scanning is in dictionary ID order and
each edge occupies at most one cell. The original dictionary remains
shared by the near and large branches. -/
def edges (d : Dictionary) (x : Fin a → DNARead L) :
    List (DNARead L × Entry) :=
  (edgeCells d x).toList.filterMap id

theorem edges_mem (d : Dictionary) (hd : d.Valid)
    (x : Fin a → DNARead L) (w : DNARead L) (e : Entry) :
    (w,e)∈edges d x ↔ (∃ i,x i=w) ∧ lookup d.root (readWord w)=some e := by
  unfold edges
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v,hv,he⟩
    change v=some (w,e) at he
    subst v
    obtain ⟨k,hk,hget⟩ := List.mem_iff_getElem.mp hv
    have hk' : k < d.next := by simpa [edgeCells] using hk
    have h : (edgeCells d x)[k]! = some (w,e) := by
      rw [getElem!_pos (edgeCells d x) k (by simpa using hk),←Array.getElem_toList]
      exact hget
    exact ((edgeCells_at d hd x k hk' w e).mp h).1
      |> fun h1 => ⟨h1,((edgeCells_at d hd x k hk' w e).mp h).2.1⟩
  · rintro ⟨hi,he⟩
    have hk := hd.1 _ _ he
    have hh := (edgeCells_at d hd x e.id hk w e).mpr ⟨hi,he,rfl⟩
    have hlt : e.id<(edgeCells d x).size := by simpa [edgeCells] using hk
    rw [getElem!_pos (edgeCells d x) e.id hlt] at hh
    refine ⟨some (w,e),?_,rfl⟩
    apply List.mem_iff_getElem.mpr
    exact ⟨e.id,by simpa using hlt,by simpa using hh⟩

theorem edges_length (d : Dictionary) (x : Fin a → DNARead L) :
    (edges d x).length≤ d.next := by
  unfold edges
  exact (List.length_filterMap_le _ _).trans (by simp [edgeCells])

theorem sample_edges_support (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) (w : DNARead L) :
    (∃ e,(w,e)∈edges (build (sampleRecords x y z)) x) ↔
      w∈observedSupport L a x := by
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨⟨i,hi⟩,_⟩ := (edges_mem _ (build_valid _) x w e).mp he
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  · intro hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨e,he⟩ := first_present x y z i
    exact ⟨e,(edges_mem _ (build_valid _) x _ e).mpr ⟨⟨i,rfl⟩,he⟩⟩

/-- Even different payloads cannot produce duplicate word types.
The unique terminal ID forces both occurrences to the same array cell. -/
theorem edges_pairwise (d : Dictionary) (hd : d.Valid)
    (x : Fin a → DNARead L) :
    (edges d x).Pairwise (fun p q => p.1≠q.1) := by
  unfold edges
  rw [List.pairwise_filterMap,List.pairwise_iff_getElem]
  intro i j hi hj hij p hp q hq heq
  obtain ⟨w,e⟩ := p
  obtain ⟨v,f⟩ := q
  change w=v at heq
  subst v
  change (edgeCells d x).toList[i]=some (w,e) at hp
  change (edgeCells d x).toList[j]=some (w,f) at hq
  have hi' : i < d.next := by simpa [edgeCells] using hi
  have hj' : j < d.next := by simpa [edgeCells] using hj
  have hgeti : (edgeCells d x)[i]! = some (w,e) := by
    rw [getElem!_pos (edgeCells d x) i (by simpa using hi),←Array.getElem_toList]
    exact hp
  have hgetj : (edgeCells d x)[j]! = some (w,f) := by
    rw [getElem!_pos (edgeCells d x) j (by simpa using hj),←Array.getElem_toList]
    exact hq
  obtain ⟨_,he,hei⟩ := (edgeCells_at d hd x i hi' w e).mp hgeti
  obtain ⟨_,hf,hfj⟩ := (edgeCells_at d hd x j hj' w f).mp hgetj
  have hh := Option.some.inj (he.symm.trans hf)
  subst f
  omega

theorem edge_words_nodup (d : Dictionary) (hd : d.Valid)
    (x : Fin a → DNARead L) :
    ((edges d x).map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact edges_pairwise d hd x

theorem sample_edges_finset (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) :
    ((edges (build (sampleRecords x y z)) x).map Prod.fst).toFinset =
      observedSupport L a x := by
  classical
  ext w
  rw [List.mem_toFinset,List.mem_map,←sample_edges_support x y z w]
  constructor
  · rintro ⟨⟨v,e⟩,hm,rfl⟩
    exact ⟨e,hm⟩
  · rintro ⟨e,he⟩
    exact ⟨(w,e),he,rfl⟩

theorem sample_edges_card (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) :
    (edges (build (sampleRecords x y z)) x).length=(observedSupport L a x).card := by
  classical
  rw [←sample_edges_finset x y z,List.toFinset_card_of_nodup
    (edge_words_nodup _ (build_valid _) x),List.length_map]

#print axioms edge_words_nodup
#print axioms sample_edges_card
#print axioms edgeRecords_consistent
#print axioms edgeCells_at
#print axioms edges_mem
#print axioms sample_edges_support
end AssemblyP1.CleanObservedIndex
