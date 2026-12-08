import AssemblyP1.CleanPipelineRuntime
import AssemblyP1.CleanACRotation
import AssemblyP1.CleanSharedInputAudit

/-! End-to-end phase visit envelope, for every explicit input. The
envelope is a proof-only quantity, not an extra execution of the rule.
It charges the entire shortcut and the main path only when its numeric
guard passes (even if the shortcut would return early). The units are
bounded-record visits, not exact native instructions. -/
set_option autoImplicit false
namespace AssemblyP1.CleanEndToEndVisits
open SourceFaithfulIs ResearchQuestions CleanPipelineRuntime
open CleanConcreteComposition CleanMainComposition CleanExplicitOutput
open CleanFixedTrie CleanReadDictionary CleanObservedIndex CleanObservedGraph
open CleanVertexIndex CleanLargeScore CleanRealizableGuard
open CleanNearRuntime CleanSharedLogScan CleanCappedScore CleanDictionaryMatcher
open CleanActualScanBounds CleanGuardSuccess CleanLinearRuntime
open CleanPrimitiveInvocation CleanTrieRuntime CleanACRotation
open CleanBinaryInput CleanFullEstimator CleanTripleSplit CleanWorkAccounting

def mainVisits (L n t : ℕ) (x y : Fin (n/3) → DNARead L)
    (z : Fin (n-2*(n/3)) → DNARead L) : ℕ :=
  let d := build (sampleRecords x y z)
  let es := edges d x
  let arcs := arcList es
  let info := guarded graphPrep L _ arcs
  let cap := capForLarge n t arcs info.isRep info.accepted
  let logs := tableLookup n L (sharedCap L n t cap)
  dictionaryVisits x y z+graphVisits es+
    4*arcs.length+CleanLogArray.work n L (sharedCap L n t cap)+
    nearVisits L n t x (fromDictionary d)+largeVisits n t arcs info+
    winnerVisits n t es info logs+10*(n+L+1)

theorem mainVisits_le (L n t : ℕ) (x y : Fin (n/3) → DNARead L)
    (z : Fin (n-2*(n/3)) → DNARead L) (hL : 2≤L) (hn : L≤n) :
    mainVisits L n t x y z≤(11600+531*workK)*(n*L) := by
  let d := build (sampleRecords x y z)
  let es := edges d x
  let arcs := arcList es
  let info := guarded graphPrep L _ arcs
  let cap := capForLarge n t arcs info.isRep info.accepted
  let logs := tableLookup n L (sharedCap L n t cap)
  have hd := dictionaryVisits_le x y z hL
  have hg := graphVisits_le x y z hL
  have he := source_edges_le x y z
  have hsum : n/3+n/3+(n-2*(n/3))=n := by omega
  rw [hsum] at hd hg he
  have he' : es.length≤n := he
  have ha : arcs.length=es.length := arcList_length es
  have hk : (vertexDictionary es).next≤2*arcs.length := by
    rw [ha]; exact vertex_count_bound es
  have hl := shared_table_work_le n t arcs info.isRep info.accepted hL hn
  have hnear := nearVisits_le L n t x (fromDictionary d) hL
  have hlarge := largeVisits_le n t arcs info hL hn (ha.le.trans he') hk
  have hw := winnerVisits_le n t es info logs hL he' (source_nodup x y z)
  change graphVisits es≤200*n*L+39 at hg
  change dictionaryVisits x y z+graphVisits es+4*arcs.length+
    CleanLogArray.work n L (sharedCap L n t cap)+
    nearVisits L n t x (fromDictionary d)+largeVisits n t arcs info+
    winnerVisits n t es info logs+10*(n+L+1)≤_
  unfold cap at *
  unfold workK at *
  nlinarith

/-- Anchor dictionary construction and circular scans of all reads.
The matcher is shared across these scans. -/
def shortcutVisits (L n : ℕ) (r : Fin n → DNARead L) : ℕ :=
  if hn : 0<n then
    let u := r ⟨0,hn⟩
    3*(L+1)+matcherVisits (build (anchorRecords u))+n*(10*L+2)+2
  else 1

theorem shortcutVisits_le (L n : ℕ) (r : Fin n → DNARead L) (hL : 2≤L) :
    shortcutVisits L n r≤12*n*L+150*L+8 := by
  unfold shortcutVisits
  split_ifs with hn
  · have h := matcherVisits_le (build (anchorRecords (r ⟨0,hn⟩)))
    have hn' := anchor_nodes (r ⟨0,hn⟩)
    have h1 : 2*n≤n*L := by nlinarith
    dsimp only
    nlinarith
  · omega

def totalVisits (L n : ℕ) (bs : List Bool) (r : Input n L) : ℕ :=
  let raw := readAt r
  let s := (decodeCapped n bs).1
  let rr := resize (splitLen_eq n) raw
  shortcutVisits L n raw+
    (if 0<n then (decodeCapped n bs).2 else 0)+
    (if MainGuard L n s then mainVisits L n (s+4) (block1 rr) (block2 rr) (block3 rr) else 0)+
    n*L+n+(output bs r).size+16

/-- Uniform envelope for canonical binary confidence encodings,
including the empty read sample and arbitrary malformed supports. -/
theorem totalVisits_le (L n : ℕ) (bs : List Bool) (r : Input n L)
    (hL : 2≤L) (hbs : bs=[] ∨ ∃ rest,bs=true::rest) :
    totalVisits L n bs r≤(12000+531*workK)*(n*L+L) := by
  have hs := shortcutVisits_le L n (readAt r) hL
  have ho := output_size bs r (by omega : 1≤L)
  have hc : (if 0<n then (decodeCapped n bs).2 else 0)≤n+2 := by
    split_ifs with hn
    · exact capped_decode_linear n hn bs hbs
    · omega
  let s := (decodeCapped n bs).1
  let rr := resize (splitLen_eq n) (readAt r)
  have hm : (if MainGuard L n s then mainVisits L n (s+4) (block1 rr) (block2 rr) (block3 rr) else 0)≤
      (11600+531*workK)*(n*L) := by
    split_ifs with hg
    · exact mainVisits_le _ _ _ _ _ _ hL (by unfold MainGuard at hg; omega)
    · omega
  unfold totalVisits
  dsimp only
  change shortcutVisits L n (readAt r)+
    (if 0<n then (decodeCapped n bs).2 else 0)+
    (if MainGuard L n s then mainVisits L n (s+4) (block1 rr) (block2 rr) (block3 rr) else 0)+
    n*L+n+(output bs r).size+16≤_
  unfold workK at *
  nlinarith

#print axioms mainVisits_le
#print axioms shortcutVisits_le
#print axioms totalVisits_le
end AssemblyP1.CleanEndToEndVisits
