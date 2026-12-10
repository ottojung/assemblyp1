import AssemblyP1.CleanRAMMainInput
import AssemblyP1.CleanRAMGraphToLargeLayout

/-! One executable front end through the saved large winner. The input
and matcher are still live, and the true allocation bounds are returned
for the near scan and eventual reconstruction. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMMainPrepared
open ResearchQuestions CleanExplicitOutput CleanFullEstimator CleanTripleSplit
open CleanFixedTrie CleanReadDictionary CleanTrieFlatten CleanDictionaryMatcher
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMDictionaryBlock
open CleanRAMStreamRows CleanRAMLocalItems CleanRAMLargeControlMem
open CleanRAMOuterHeader CleanRAMOuterLayout CleanRAMCopy CleanRAMPlacement
open CleanRAMArcLoop CleanRAMAdjacencyRows CleanDenseAdjacency CleanArrayPropagation
open CleanRAMLargePersistent CleanRAMLargeVectorInit CleanRAMLargeControl
open CleanGraphPayload CleanObservedGraph CleanVertexIndex CleanLargeScore CleanRAMSampleGraphBounds
open CleanSharedLogScan CleanCappedScore CleanLargeCountVector CleanBalanceScanRAM CleanGuardSuccess
variable {n L : ℕ}

def first (r : Input n L) : Fin (n/3) → DNARead L :=
  block1 (resize (splitLen_eq n) (readAt r))
def second (r : Input n L) : Fin (n/3) → DNARead L :=
  block2 (resize (splitLen_eq n) (readAt r))
def third (r : Input n L) : Fin (n-2*(n/3)) → DNARead L :=
  block3 (resize (splitLen_eq n) (readAt r))

def dict (r : Input n L) := build (sampleRecords (first r) (second r) (third r))
def es (r : Input n L) := source (first r) (second r) (third r)
def arcs (r : Input n L) := arcArray (es r)
def inf (r : Input n L) := info (first r) (second r) (third r)
def accepted (r : Input n L) := CleanStrongSupport.strongArcs (arcList (es r))
def largeCap (r : Input n L) (confidence : ℕ) :=
  capForLarge n confidence (arcs r).toList (inf r).isRep (accepted r)
def cap (r : Input n L) (confidence : ℕ) := sharedCap L n confidence (largeCap r confidence)
def rowBase (n L alloc : ℕ) := alloc+11*CleanRAMMatcherShifted.capacity n L
def termBase (n L alloc : ℕ) := alloc+7*CleanRAMMatcherShifted.capacity n L
def payload (r : Input n L) (out : ℕ) :=
  out+7*(es r).length+10*((vertexDictionary (es r)).next+1)+(vertexDictionary (es r)).next+3*(es r).length

theorem first_read (s : State (width n L)) (r : Input n L)
    (hi : CleanRAMInput.InputRegion s 32 r) (i : Fin (n/3)) :
    ReadAt s (32+i.val*L) (first r i) := by
  let j : Fin n := Fin.cast (splitLen_eq n) (Fin.castAdd ((n/3)+(n-2*(n/3))) i)
  exact CleanRAMInput.region_read s 32 r hi j

theorem dict_lower (s : State (width n L)) (r : Input n L) (alloc : ℕ) (S : Finset ℕ)
    (h : DictAt s (n*L+33) (n*L+33) alloc (dict r) S) :
    DictAt s (n*L+33) 0 alloc (dict r) S :=
  ⟨h.tree,h.nonnull,h.sep,h.nodes,h.packed,h.below,fun _ _=>Nat.zero_le _⟩

structure Prepared (s : State (width n L)) (r : Input n L) (confidence alloc out : ℕ)
    (S : Finset ℕ) (old : Inc) : Prop where
  header : Header s n L confidence
  dictFields : ValuesAt s 0 4 [n*L+33,alloc,(dict r).next]
  dictionary : DictAt s (n*L+33) (n*L+33) alloc (dict r) S
  input : CleanRAMInput.InputRegion s 32 r
  matcher : RowsLay s.mem (rowBase n L alloc) (fromDictionary (dict r)).rows.size (fromDictionary (dict r)).rows
  terminal : TerminalsAt s (termBase n L alloc) (fromDictionary (dict r)).terminal
  allocLo : n*L+33+8≤alloc
  allocHi : alloc+16*CleanRAMMatcherShifted.capacity n L≤descriptor n L
  oldValue : old.value=runPrepared L (vertexDictionary (es r)).next n (arcs r).toList
    (inf r).observed (inf r).isRep (largeCap r confidence) (tableLookup n L (cap r confidence))
  oldSaved : ValuesAt s (descriptor n L) 11 old.words
  oldFits : old.Fits (width n L)
  vector : ∀ h z,old.value=some (h,z) → L≤h ∧ h≤n ∧
    validate L h (vertexDictionary (es r)).next (vector (n/3) h (arcs r).toList (inf r).observed)=true ∧
    FlatEdges s (edgeBase (payload r out) (capacity (arcs r)))
      (recordOf (vector (n/3) h (arcs r).toList (inf r).observed)) ∧
    Persistent s (cap r confidence) 32 (32+n*L) (descriptor n L) out (payload r out)
      (arcs r) (inf r).observed (inf r).isRep
  outLo : graphBase n L≤out
  outHi : out≤graphBase n L+9*(dict r).next+8+16*(L-1)*(dict r).next
  layout : Layout n L (vertexDictionary (es r)).next (cap r confidence) 32 (32+n*L) (descriptor n L) out
      (payload r out) (capacity (arcs r)) (arcs r).size
  outputBound : ∀ h≤n,CleanRAMEulerHandoff.outputBase (payload r out) (capacity (arcs r)) (es r).length h+h≤
    CleanRAMNearCandidateInit.header (nearBase n L)
  rows : RowsAt s (out+7*(es r).length) (rows (tailAt (arcs r)))
  logs : ∀ j ≤ max 2 (cap r confidence),s.mem (encode _ (descriptor n L+16+j))=
    encode _ (tableLookup n L (cap r confidence) j)

def code : Code := .seq CleanRAMMainInput.code CleanRAMGraphToLargeLayout.code

theorem matcher_sizes (r : Input n L) :
    (fromDictionary (dict r)).rows.size≤CleanRAMMatcherShifted.capacity n L ∧
    (fromDictionary (dict r)).terminal.size≤CleanRAMMatcherShifted.capacity n L := by
  have hnode := CleanPrimitiveInvocation.dictNodes_le (first r) (second r) (third r)
  have he : n/3+n/3+(n-2*(n/3))=n := by omega
  rw [he] at hnode
  have hh : nodeCount (dict r).root≤n*(L+1) := hnode
  constructor
  · rw [CleanMatcherCorrect.fromDictionary_rows,CleanACBuild.buildRows_size]
    unfold CleanRAMMatcherShifted.capacity
    omega
  · rw [CleanMatcherCorrect.fromDictionary_terminals]
    simp [CleanTrieContract.flatTerminal,flatten_count,CleanRAMMatcherShifted.capacity]
    omega

set_option maxHeartbeats 2000000 in
theorem prepared_runs (s : State (width n L)) (r : Input n L)
    (confidence : ℕ) (hL : 2≤L) (hn : 64*L≤n) (hc : 0<confidence) (hc' : confidence≤n+5)
    (h30 : regVal s 30=n) (h26 : regVal s 26=L) (h9 : regVal s 9=confidence)
    (hin : CleanRAMInput.InputRegion s 0 r) :
    ∃ t alloc out S k old,Runs code s t k ∧
      k≤(6*513*(workK+6)+543*(workK+2)+6800)*n*L+1839 ∧
      Prepared t r confidence alloc out S old ∧ t.bits=s.bits := by
  obtain ⟨u,alloc,S,j,hu,hj,hh,hm,ht,hi,hb,hal,hal',halloc,hd,hcount,hs⟩ :=
    CleanRAMMainInput.entry_runs s r confidence hL hn h30 h26 h9 hin
  change DictAt u (n*L+33) (n*L+33) alloc (dict r) S at hd
  change ValuesAt u 0 4 [n*L+33,alloc,(dict r).next] at hs
  obtain ⟨t,out,k,old,hv,hk,hval,hsave,hfits,hvec,hout,hout',hl,ho,hr,hlog,hframe,htb⟩ :=
    CleanRAMGraphToLargeLayout.graph_large_runs u confidence (n*L+33) alloc
      (first r) (second r) (third r) S hL hn hc hc' hh hs (dict_lower u r alloc S hd)
      (by omega) (by omega) (first_read u r hi)
  have hf := limit_fit n L hL hn
  have hdesc : descriptor n L<2^width n L := by unfold limit nearBase descriptor at *; omega
  have hmem (i : ℕ) (h : i<descriptor n L) :
      t.mem (encode _ i)=u.mem (encode _ i) := hframe _ (by rw [encode_exact _ _ (by omega)]; exact h)
  have hth : Header t n L confidence :=
    ⟨values_before u t 0 1 _ _ hh.dims (by simp [descriptor]) hdesc hframe,
     values_before u t 0 10 _ _ hh.layout (by simp [descriptor]) hdesc hframe⟩
  have hts : ValuesAt t 0 4 [n*L+33,alloc,(dict r).next] :=
    values_before u t 0 4 _ _ hs (by simp [descriptor]) hdesc hframe
  have htI : CleanRAMInput.InputRegion t 32 r := by
    intro i q
    have hb := CleanRAMInput.row_bound i 32 (L:=L)
    have hq := q.isLt
    rw [hmem _ (by unfold descriptor; omega)]
    exact hi i q
  have hagr : CleanRAMTrieInsert.AgreesOn u.mem t.mem S := by
    intro p hp i h
    have hh := hd.below p hp
    exact hmem _ (by omega)
  have htd : DictAt t (n*L+33) (n*L+33) alloc (dict r) S := by
    open CleanRAMTrieSeparation CleanRAMTrieInsert in
    exact ⟨treeAt_agrees u.mem t.mem S hagr _ _ hd.tree hd.nodes,hd.nonnull,
      sep_agrees u.mem t.mem S hagr _ _ hd.tree hd.nodes hd.sep,
      by rw [nodes_agrees u.mem t.mem S hagr _ _ hd.tree hd.nodes]; exact hd.nodes,
      hd.packed,hd.below,hd.above⟩
  obtain ⟨hms,hts'⟩ := matcher_sizes r
  have hm' : RowsLay t.mem (rowBase n L alloc) (fromDictionary (dict r)).rows.size (fromDictionary (dict r)).rows := by
    apply CleanRAMNearCandidateData.rows_frame u t _ _ hm
    intro i hi
    apply hmem
    change i<5*(fromDictionary (dict r)).rows.size at hi
    omega
  have ht' : TerminalsAt t (termBase n L alloc) (fromDictionary (dict r)).terminal := by
    apply CleanRAMLocalItems.terminals_frame u t _ _ ht
    intro i hi
    apply hmem
    change i<4*(fromDictionary (dict r)).terminal.size at hi
    omega
  refine ⟨t,alloc,out,S,1+j+k,old,Runs.seq hu hv,?_,
    ⟨hth,hts,htd,htI,hm',ht',hal,halloc,hval,hsave,hfits,hvec,hout,hout',hl,ho,hr,hlog⟩,htb.trans hb⟩
  have hn' : n≤n*L := by nlinarith
  nlinarith

#print axioms prepared_runs
end AssemblyP1.CleanRAMMainPrepared
