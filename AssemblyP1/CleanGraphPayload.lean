import AssemblyP1.CleanArrayPropagation
import AssemblyP1.CleanRealizableGuard
import AssemblyP1.CleanIndexedOverwrite
import AssemblyP1.CleanWeightedWorkBounds

/-! The final dense graph payload adapter for #506. A representative
assignment and its flags are computed separately, then turned into one
shared table indexed by dictionary terminal ID. No read-word comparisons
or searches occur in the per-height observed/representative queries. -/
set_option autoImplicit false
namespace AssemblyP1.CleanGraphPayload

open SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open CleanFixedTrie CleanObservedGraph CleanVertexIndex CleanReadDictionary
open CleanObservedIndex CleanLargeScore CleanMainComposition CleanRealizableGuard
open CleanArrayPropagation CleanCanonicalRepresentatives CleanIndexedOverwrite
open CleanTrieHistogram CleanCircularMatcher CleanAllLengthsStructure CleanLargeGuarded
open Finset

variable {L K : ℕ}

def arcAt (arcs : Array (Arc L K)) (i : Fin arcs.size) : Arc L K :=
  arcs[i.val]'i.isLt

def idAt (arcs : Array (Arc L K)) (i : Fin arcs.size) : ℕ :=
  (arcAt arcs i).entry.id

/-- This uses the maximum actually present ID, not the length of the
largest hypothetical genome or the whole word universe. -/
def capacity (arcs : Array (Arc L K)) : ℕ :=
  (arcs.toList.map (fun e => e.entry.id+1)).foldl max 0

theorem foldMax_init (xs : List ℕ) (a : ℕ) :
    a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih (max a x))

theorem foldMax_ge {xs : List ℕ} {a v : ℕ} (hv : v∈xs) :
    v ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at hv
  | cons x xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hv with rfl|hm
    · exact (le_max_right a v).trans (foldMax_init xs (max a v))
    · exact ih hm

theorem id_lt_capacity (arcs : Array (Arc L K)) (i : Fin arcs.size) :
    idAt arcs i < capacity arcs := by
  have h : (arcAt arcs i).entry.id+1 ∈
      arcs.toList.map (fun e => e.entry.id+1) :=
    List.mem_map.mpr ⟨_,arc_mem_toList arcs i,rfl⟩
  have hh := foldMax_ge (a:=0) h
  exact hh

theorem capacity_le (arcs : Array (Arc L K)) (b : ℕ)
    (hb : ∀ e∈arcs.toList,e.entry.id < b) : capacity arcs ≤ b := by
  unfold capacity
  apply CleanWeightedWorkBounds.fold_max_le _ _ _ (Nat.zero_le b)
  intro v hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
  exact hb e he

def payloadRecords (arcs : Array (Arc L K))
    (rep : Fin arcs.size → Fin arcs.size) (flag : Fin arcs.size → Bool) :
    List (ℕ × (ℕ × Bool)) :=
  (List.finRange arcs.size).map fun i =>
    (idAt arcs i, ((arcAt arcs (rep i)).entry.second,flag i))

/-- One array allocation and one update per arc. Both closures capture
the same completed array, and neither mutates or rebuilds it. -/
def fromAssignment (arcs : Array (Arc L K))
    (rep : Fin arcs.size → Fin arcs.size) (flag : Fin arcs.size → Bool) :
    LargeInfo L K :=
  let a := collect (capacity arcs) (payloadRecords arcs rep flag)
  let atId := fun e : Arc L K => (a[e.entry.id]!).getD (0,false)
  ⟨true,fun e => (atId e).1,fun e => (atId e).2⟩

theorem payload_at (arcs : Array (Arc L K))
    (rep : Fin arcs.size → Fin arcs.size) (flag : Fin arcs.size → Bool)
    (hid : Function.Injective (idAt arcs)) (i : Fin arcs.size) :
    (collect (capacity arcs) (payloadRecords arcs rep flag))[idAt arcs i]! =
      some ((arcAt arcs (rep i)).entry.second,flag i) := by
  apply collect_complete _ _ _ (id_lt_capacity arcs i)
  · unfold payloadRecords
    exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  · intro p hp he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    have hji : j=i := hid he
    subst j
    rfl

theorem fromAssignment_at (arcs : Array (Arc L K))
    (rep : Fin arcs.size → Fin arcs.size) (flag : Fin arcs.size → Bool)
    (hid : Function.Injective (idAt arcs)) (i : Fin arcs.size) :
    (fromAssignment arcs rep flag).observed (arcAt arcs i) =
        (arcAt arcs (rep i)).entry.second ∧
    (fromAssignment arcs rep flag).isRep (arcAt arcs i) = flag i := by
  have h := payload_at arcs rep flag hid i
  simp only [fromAssignment]
  change (((collect (capacity arcs) (payloadRecords arcs rep flag))[idAt arcs i]!).getD
      (0,false)).1 = _ ∧
    (((collect (capacity arcs) (payloadRecords arcs rep flag))[idAt arcs i]!).getD
      (0,false)).2 = _
  rw [h]
  exact ⟨rfl,rfl⟩

/-! ## Facts about the actual sample graph -/

variable {a b c : ℕ}

theorem source_arc_lookup (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) (e : Arc L (vertexDictionary (source x y z)).next)
    (he : e∈arcList (source x y z)) :
    lookup (build (sampleRecords x y z)).root (readWord e.word) = some e.entry := by
  have hh := (arcList_mem _ e).mp he |>.1
  exact (edges_mem _ (build_valid _) x _ _).mp hh |>.2

theorem source_arc_second (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) (e : Arc L (vertexDictionary (source x y z)).next)
    (he : e∈arcList (source x y z)) :
    e.entry.second=CleanHistogramScore.multiplicity y e.word := by
  have h := second_counts x y z e.word
  unfold CleanTrieHistogram.count at h
  rw [source_arc_lookup x y z e he] at h
  exact h

theorem source_words_nodup (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) :
    ((arcArray (source x y z)).toList.map Arc.word).Nodup := by
  have h := source_nodup x y z
  rw [←arcList_labels (source x y z),List.map_map] at h
  simpa [arcArray,Function.comp_def] using h

theorem source_words_set (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) :
    (observedSupport L a x)=((arcArray (source x y z)).toList.map Arc.word).toFinset := by
  classical
  have h := sample_edges_finset x y z
  change ((source x y z).map Prod.fst).toFinset = _ at h
  rw [←arcList_labels (source x y z),List.map_map] at h
  simpa [arcArray,Function.comp_def] using h.symm

theorem source_id_inj (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) :
    Function.Injective (idAt (arcArray (source x y z))) := by
  intro i j hij
  let arcs := arcArray (source x y z)
  have hi : arcAt arcs i∈arcList (source x y z) := by
    simpa only [arcs,arcArray,List.toList_toArray,arcAt] using arc_mem_toList arcs i
  have hj : arcAt arcs j∈arcList (source x y z) := by
    simpa only [arcs,arcArray,List.toList_toArray,arcAt] using arc_mem_toList arcs j
  have hwi := source_arc_lookup x y z _ hi
  have hwj := source_arc_lookup x y z _ hj
  have hw := (build_valid (sampleRecords x y z)).2 _ _ _ _ hwi hwj hij
  exact wordAt_inj arcs _ (source_words_set x y z) (source_words_nodup x y z)
    (readWord_injective L hw)

theorem source_capacity_le (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) : capacity (arcArray (source x y z)) ≤ a+b+c := by
  apply capacity_le
  intro e he
  have hl := source_arc_lookup x y z e (by simpa [arcArray] using he)
  have h := (build_valid (sampleRecords x y z)).1 _ _ hl
  have hb := build_next_le (sampleRecords x y z)
  have hlen : (sampleRecords x y z).length = a+b+c := by simp [sampleRecords,records,Nat.add_assoc]
  omega

/-! The proof-only dense vertex decoder agrees with the concrete trie.
It is never evaluated by the payload adapter. -/

noncomputable def vertexDecode (es : List (DNARead L × Entry)) :
    Fin (vertexDictionary es).next → DNARead (L-1) :=
  fun i => ((vertexEquiv es).symm i).val

theorem vertexDecode_inj (es : List (DNARead L × Entry)) :
    Function.Injective (vertexDecode es) := by
  intro i j h
  apply (vertexEquiv es).symm.injective
  exact Subtype.ext h

theorem vertexDecode_id (es : List (DNARead L × Entry))
    (v : DNARead (L-1)) (i : Fin (vertexDictionary es).next)
    (h : vertexId (vertexDictionary es) v=some i) :
    vertexDecode es i=v := by
  have h' := vertexEquiv_spec es ((vertexEquiv es).symm i)
  rw [Equiv.apply_symm_apply] at h'
  exact vertexId_inj _ (build_valid _) _ _ i h' h

theorem vertexDecode_tail (es : List (DNARead L × Entry))
    (i : Fin (arcArray es).size) :
    vertexDecode es (arcAt (arcArray es) i).tail =
      winPrefix (arcAt (arcArray es) i).word := by
  have hm : arcAt (arcArray es) i ∈ (arcArray es).toList :=
    arc_mem_toList _ i
  exact vertexDecode_id es _ _ (arcArray_edges es _ hm).2.1

theorem vertexDecode_head (es : List (DNARead L × Entry))
    (i : Fin (arcArray es).size) :
    vertexDecode es (arcAt (arcArray es) i).head =
      winSuffix (arcAt (arcArray es) i).word := by
  have hm : arcAt (arcArray es) i ∈ (arcArray es).toList :=
    arc_mem_toList _ i
  exact vertexDecode_id es _ _ (arcArray_edges es _ hm).2.2

/-- An index assignment and flags, independently verified on realizable
supports, are enough to construct the actual GraphPrep contract. -/
structure Assignment (arcs : Array (Arc L K)) where
  rep : Fin arcs.size → Fin arcs.size
  flag : Fin arcs.size → Bool

abbrev AssignmentBuilder := (L K : ℕ) → (arcs : Array (Arc L K)) → Assignment arcs

def payloadPrep (assign : AssignmentBuilder) : GraphPrep :=
  fun L K arcs =>
    let arr := arcs.toArray
    let a := assign L K arr
    fromAssignment arr a.rep a.flag

open scoped Classical in
def AssignmentValid (assign : AssignmentBuilder) : Prop :=
  ∀ L K (arcs : Array (Arc L K)) (E : Finset (DNARead L))
    (vdec : Fin K → DNARead (L-1)),
    E = (arcs.toList.map Arc.word).toFinset →
    (arcs.toList.map Arc.word).Nodup →
    (∀ i : Fin arcs.size, vdec (arcAt arcs i).tail=winPrefix (arcAt arcs i).word) →
    (∀ i : Fin arcs.size, vdec (arcAt arcs i).head=winSuffix (arcAt arcs i).word) →
    Function.Injective vdec →
    (∃ D : DNAGenome,supportEdges D L=E) →
    ∀ i : Fin arcs.size,
      let a := assign L K arcs
      wordAt arcs (a.rep i)=representative L E (wordAt arcs i) ∧
      (a.flag i=true ↔ wordAt arcs i∈family L E)

theorem payloadPrep_valid (assign : AssignmentBuilder) (hv : AssignmentValid assign) :
    RealizablePrepValid (payloadPrep assign) := by
  intro L n x y z hL ha
  dsimp only
  intro hR
  let es := source x y z
  let arcs := arcArray es
  let E := observedSupport L (n/3) x
  let a := assign L (vertexDictionary es).next arcs
  have hassign : ∀ i : Fin arcs.size,
      wordAt arcs (a.rep i)=representative L E (wordAt arcs i) ∧
        (a.flag i=true ↔ wordAt arcs i∈family L E) :=
    hv L _ arcs E (vertexDecode es)
      (source_words_set x y z) (source_words_nodup x y z)
      (vertexDecode_tail es) (vertexDecode_head es) (vertexDecode_inj es) hR
  have hid := source_id_inj x y z
  have hi : ∀ e∈arcList es,∃ i : Fin arcs.size,arcAt arcs i=e := by
    intro e he
    have hm : e∈arcs.toList := by simpa [arcs,arcArray] using he
    obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp hm
    have hi' : i<arcs.size := by simpa using hi
    exact ⟨⟨i,hi'⟩,by simpa only [arcAt,Array.getElem_toList] using heq⟩
  refine ⟨rfl,?_,?_⟩
  · intro e he
    obtain ⟨i,rfl⟩ := hi e he
    change (fromAssignment arcs a.rep a.flag).isRep (arcAt arcs i)=true ↔ _
    rw [(fromAssignment_at arcs a.rep a.flag hid i).2]
    exact (hassign i).2
  · intro e he
    obtain ⟨i,rfl⟩ := hi e he
    change (fromAssignment arcs a.rep a.flag).observed (arcAt arcs i)=_
    rw [(fromAssignment_at arcs a.rep a.flag hid i).1]
    have hm : arcAt arcs (a.rep i)∈arcList es := by
      simpa only [arcs,arcArray,List.toList_toArray,arcAt] using
        arc_mem_toList arcs (a.rep i)
    rw [source_arc_second x y z _ hm]
    change CleanHistogramScore.multiplicity y (wordAt arcs (a.rep i)) =
      CleanHistogramScore.multiplicity y (representative L E (wordAt arcs i))
    rw [(hassign i).1]

#print axioms payload_at
#print axioms fromAssignment_at
#print axioms source_arc_second
#print axioms source_id_inj
#print axioms source_capacity_le
#print axioms payloadPrep_valid

end AssemblyP1.CleanGraphPayload
