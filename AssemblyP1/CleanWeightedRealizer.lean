import AssemblyP1.CleanDenseSpelling
import AssemblyP1.CleanConnectivityTransfer
import AssemblyP1.CleanMainComposition

/-! Instantiate the concrete dense traversal on the estimator's
actual weighted arc array. The only assumption is RunValid, not
an abstract genome realization or an existence of a valid tour. -/
namespace AssemblyP1.CleanWeightedRealizer
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open PopulationReduction CleanAllLengthsStructure CleanStackEuler CleanDenseAdjacency
open CleanObservedGraph CleanObservedConnectivity CleanConnectivityTransfer
open CleanFixedTrie CleanVertexIndex CleanIndexedEuler CleanLargeCountVector
open CleanDenseSpelling CleanCandidateKeys CleanMainComposition

variable {L K : ℕ}

def weightedAt (xs : Weighted L K) : Fin xs.length → Arc L K × ℕ :=
  let a := xs.toArray
  fun i => a[i.val]'(by simp [a])

theorem weightedAt_get (xs : Weighted L K) (i : Fin xs.length) :
    weightedAt xs i=xs.get i := by
  unfold weightedAt
  rw [←Array.getElem_toList]
  rfl

def graph (xs : Weighted L K) : EGraph K xs.length :=
  let a := xs.toArray
  let get := fun i : Fin xs.length => a[i.val]'(by simp [a])
  egraph (fun i => (get i).1.tail) (fun i => (get i).1.head) (fun i => (get i).2)

def word (xs : Weighted L K) : Fin xs.length → DNARead L :=
  let a := weightedAt xs
  fun i => (a i).1.word

def realize : Realizer := fun _ _ _ xs =>
  let a := xs.toArray
  realizeDense (graph xs) (fun i => (a[i.val]'(by simp [a])).1.word)

theorem graph_tail (xs : Weighted L K) (i : Fin xs.length) :
    (graph xs).tail i=(weightedAt xs i).1.tail := rfl

theorem graph_head (xs : Weighted L K) (i : Fin xs.length) :
    (graph xs).head i=(weightedAt xs i).1.head := rfl

theorem graph_mult (xs : Weighted L K) (i : Fin xs.length) :
    (graph xs).mult i=(weightedAt xs i).2 := rfl

theorem graph_total (xs : Weighted L K) :
    CleanStackEuler.total (graph xs)=CleanLargeCountVector.total xs := by
  unfold CleanStackEuler.total CleanLargeCountVector.total
  simp only [graph_mult,weightedAt_get]
  rw [←List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_ofFn,List.getElem_map]
    rfl

section Original
variable (es : List (DNARead L × Entry))
variable (weight : Arc L (vertexDictionary es).next → ℕ)

def ws : Weighted L (vertexDictionary es).next := (arcList es).map (fun e => (e,weight e))

def castIndex (i : Fin (ws es weight).length) : Fin (arcArray es).size :=
  Fin.cast (by simp [ws,arcArray]) i

theorem castIndex_bij : Function.Bijective (castIndex es weight) := by
  constructor
  · intro i j h
    apply Fin.ext
    exact congrArg (@Fin.val (arcArray es).size) h
  · intro j
    refine ⟨⟨j.val,by simpa [ws,arcArray] using j.isLt⟩,Fin.ext rfl⟩

theorem ws_at (i : Fin (ws es weight).length) :
    weightedAt (ws es weight) i =
      (atArc es (castIndex es weight i),weight (atArc es (castIndex es weight i))) := by
  rw [weightedAt_get]
  unfold ws at *
  simp only [List.get_eq_getElem,List.getElem_map]
  change ((arcList es)[i.val],weight ((arcList es)[i.val]))=_
  have h : atArc es (castIndex es weight i) = (arcList es)[i.val] := by
    unfold atArc
    have hh := Array.getElem_toList (xs := arcArray es)
      (i := (castIndex es weight i).val) (by simpa using (castIndex es weight i).isLt)
    exact hh.symm
  rw [h]

theorem ws_word (i : Fin (ws es weight).length) :
    word (ws es weight) i=(atArc es (castIndex es weight i)).word := by
  unfold word
  rw [ws_at]

theorem ws_tail (i : Fin (ws es weight).length) :
    (graph (ws es weight)).tail i=(atArc es (castIndex es weight i)).tail := by
  rw [graph_tail,ws_at]

theorem ws_head (i : Fin (ws es weight).length) :
    (graph (ws es weight)).head i=(atArc es (castIndex es weight i)).head := by
  rw [graph_head,ws_at]

theorem ws_mult (i : Fin (ws es weight).length) :
    (graph (ws es weight)).mult i=weight (atArc es (castIndex es weight i)) := by
  rw [graph_mult,ws_at]

theorem word_inj (hn : (es.map Prod.fst).Nodup) :
    Function.Injective (word (ws es weight)) := by
  intro i j h
  rw [ws_word,ws_word] at h
  exact (castIndex_bij es weight).1 (words_inj es hn h)

theorem word_image (w : DNARead L) :
    w∈(es.map Prod.fst).toFinset ↔ ∃ i,word (ws es weight) i=w := by
  classical
  rw [word_range es]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := (castIndex_bij es weight).2 i
    exact ⟨j,by rw [ws_word,hj,hi]⟩
  · rintro ⟨i,hi⟩
    exact ⟨castIndex es weight i,by rwa [ws_word] at hi⟩

theorem tail_label' (i : Fin (ws es weight).length) :
    vertexLabel es ((graph (ws es weight)).tail i)=winPrefix (word (ws es weight) i) := by
  rw [ws_tail,ws_word,tail_label]

theorem head_label' (i : Fin (ws es weight).length) :
    vertexLabel es ((graph (ws es weight)).head i)=winSuffix (word (ws es weight) i) := by
  rw [ws_head,ws_word,head_label]

theorem ws_weakConn :
    WeakConn (graph (ws es weight)).tail (graph (ws es weight)).head Finset.univ ↔
    WeakConn winPrefix winSuffix ((es.map Prod.fst).toFinset) := by
  classical
  exact weakConn_iff _ _ _ _ _ (word (ws es weight)) (vertexLabel es)
    (tail_label' es weight) (head_label' es weight) (word_image es weight) (vertexLabel_inj es)

theorem ws_balanced (D : DNAGenome)
    (hn : (es.map Prod.fst).Nodup)
    (hS : (es.map Prod.fst).toFinset=supportEdges D L)
    (hw : ∀ e∈arcList es,weight e=readCount D L e.word) :
    CircBalanced (graph (ws es weight)).tail (graph (ws es weight)).head
      (graph (ws es weight)).mult := by
  classical
  let g := graph (ws es weight)
  let f := word (ws es weight)
  have hweight (i : Fin (ws es weight).length) : g.mult i=readCount D L (f i) := by
    dsimp only [g,f]
    rw [ws_mult,ws_word]
    exact hw _ (atArc_mem _ _)
  intro v
  let u := vertexLabel es v
  have ht : ∑ i∈eOut g.tail v,g.mult i =
      ∑ w∈((es.map Prod.fst).toFinset.filter (fun w => winPrefix w=u)),readCount D L w := by
    apply Finset.sum_bij (fun i _ => f i)
    · intro i hi
      have hti := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨(word_image es weight _).mpr ⟨i,rfl⟩,?_⟩
      rw [←tail_label' es weight i]
      exact congrArg (vertexLabel es) hti
    · intro i _ j _ hij
      exact word_inj es weight hn hij
    · intro w hw'
      obtain ⟨hmem,hwv⟩ := Finset.mem_filter.mp hw'
      obtain ⟨i,hi⟩ := (word_image es weight w).mp hmem
      refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hi⟩
      apply vertexLabel_inj es
      rw [tail_label' es weight i,hi,hwv]
    · intro i _
      exact hweight i
  have hh : ∑ i∈eIn g.head v,g.mult i =
      ∑ w∈((es.map Prod.fst).toFinset.filter (fun w => winSuffix w=u)),readCount D L w := by
    apply Finset.sum_bij (fun i _ => f i)
    · intro i hi
      have hti := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨(word_image es weight _).mpr ⟨i,rfl⟩,?_⟩
      rw [←head_label' es weight i]
      exact congrArg (vertexLabel es) hti
    · intro i _ j _ hij
      exact word_inj es weight hn hij
    · intro w hw'
      obtain ⟨hmem,hwv⟩ := Finset.mem_filter.mp hw'
      obtain ⟨i,hi⟩ := (word_image es weight w).mp hmem
      refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hi⟩
      apply vertexLabel_inj es
      rw [head_label' es weight i,hi,hwv]
    · intro i _
      exact hweight i
  change ∑ i∈eOut g.tail v,g.mult i=∑ i∈eIn g.head v,g.mult i
  rw [ht,hh,hS]
  have hsup : SupportExact (supportEdges D L) (readCount D L) := mem_supportEdges D L
  rw [←sum_eOut_eq _ _ hsup,←sum_eIn_eq _ _ hsup]
  exact UnrestrictedRationalRealization.readCount_balanced D L u

theorem ws_correct (hr : RunValid) (D : DNAGenome) (hL : 2 ≤ L)
    (hn : (es.map Prod.fst).Nodup)
    (hS : (es.map Prod.fst).toFinset=supportEdges D L)
    (hw : ∀ e∈arcList es,weight e=readCount D L e.word) :
    key L (realizeDense (graph (ws es weight)) (word (ws es weight)))=key L D := by
  classical
  let g := graph (ws es weight)
  let f := word (ws es weight)
  have htot : CleanStackEuler.total g=D.len := by
    dsimp only [g]
    rw [graph_total,ws,vector_total es hn _ _ hw,hS]
    exact CleanAllLengthsStructure.support_sum_eq_len D L
  have hE : 0 < (ws es weight).length := by
    by_contra! h
    have hzero : (ws es weight).length=0 := by omega
    have he : ws es weight=[] := List.length_eq_zero_iff.mp hzero
    have he' : CleanStackEuler.total g=0 := by
      dsimp only [g]
      rw [graph_total,he]
      rfl
    have := D.len_pos
    omega
  have hpos (i : Fin (ws es weight).length) : 0 < g.mult i := by
    dsimp only [g]
    rw [ws_mult,hw _ (atArc_mem _ _)]
    apply (mem_supportEdges D L _).mp
    rw [←hS]
    exact (word_range es _).mpr ⟨_,rfl⟩
  have hbal := ws_balanced es weight D hn hS hw
  have hconn : WeakConn g.tail g.head Finset.univ := by
    apply (ws_weakConn es weight).mpr
    rw [hS]
    exact (CleanLargeGenerator.valid_true D L hL).2.2.2.1
  have hck := hr _ _ g hE hpos hbal hconn
  obtain ⟨hlen,hcounts,hmissing⟩ := realizeDense_correct g f (vertexLabel es)
    (by omega) hE (by rw [htot]; exact D.len_pos)
    (fun i => (tail_label' es weight i).symm)
    (fun i => (head_label' es weight i).symm)
    (word_inj es weight hn) hck
  apply key_of_counts _ _ L (hlen.trans htot)
  funext w
  by_cases hm : w∈(es.map Prod.fst).toFinset
  · obtain ⟨i,hi⟩ := (word_image es weight w).mp hm
    change f i=w at hi
    rw [←hi,hcounts]
    dsimp only [g,f]
    rw [ws_mult,ws_word]
    exact hw _ (atArc_mem _ _)
  · have hn' : ∀ e,f e≠w := by
      intro i hi
      exact hm ((word_image es weight w).mpr ⟨i,hi⟩)
    rw [hmissing w hn']
    rw [hS] at hm
    have hzero := (mem_supportEdges D L w).not.mp hm
    omega

end Original

theorem realizer_valid (hr : RunValid) : RealizerValid realize := by
  intro L es h n observed D hL hn hlen hs hw
  unfold realize vector
  exact ws_correct es (fun e => CleanIntegerArithmetic.roundDiv (h*observed e) n)
    hr D hL hn hs hw

#print axioms ws_correct
#print axioms realizer_valid


#print axioms graph_total
#print axioms ws_balanced
#print axioms ws_weakConn
end AssemblyP1.CleanWeightedRealizer
