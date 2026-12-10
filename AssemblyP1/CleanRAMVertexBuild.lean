import AssemblyP1.CleanRAMVertexBuildLoop
import AssemblyP1.CleanRAMDictionaryInit

/-! Allocate a fresh vertex trie and populate it from the compact
edge list. For nonempty support, the root is exactly the source
vertexDictionary; the empty-support case belongs to the outer guard. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMVertexBuild
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMVertexInsert CleanRAMVertexBuildStep CleanRAMVertexBuildLoop CleanRAMGraphCompactLoop
open CleanRAMDictionaryBlock (DictAt CountsBound)
open CleanRAMDictionaryInit (emptyDict empty_counts alloc_preserves fold_emptyDict)
open CleanFixedTrie CleanVertexIndex
open CleanRAMTrieLink CleanRAMTrieSeparation
open CleanRAMCopy (Outside)
variable {w L : ℕ}

def setup : List Instr := [.mov 23 16,.imm 18 0,.imm 4 1,.bin .sub 26 26 4]
def initCode : Code := .seq (block setup)
  (.seq CleanRAMTrieAllocate.code (.prim (.mov 16 17)))
def code : Code := .seq initCode CleanRAMVertexBuildLoop.code

structure Start (s : State w) (root row L count : ℕ) : Prop where
  free : regVal s 16=root
  rowReg : regVal s 25=row
  len : regVal s 26=L
  countReg : regVal s 27=count

theorem init_runs (s : State w) (root row count : ℕ)
    (hr : Start s root row L count) (hp0 : root≠0) (hp : root+8<2^w) :
    ∃ t,Runs initCode s t 95 ∧
      CleanRAMVertexInsert.Ready t root row L count (root+8) 0 ∧
      DictAt t root root (root+8) emptyDict {root} ∧
      (∀ a : Word w,Outside a root 8 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  let u := execBlock setup s
  have hu : Runs (block setup) s u 9 := block_runs _ _
  have hu16 : regVal u 16=root := hr.free
  have hu23 : regVal u 23=root := hr.free
  have hu25 : regVal u 25=row := hr.rowReg
  have hu27 : regVal u 27=count := hr.countReg
  have hu18 : regVal u 18=0 := encode_exact _ _ (by omega)
  have hu26 : regVal u 26=L-1 := by
    change (CleanRAMArithmetic.sub (s.get 26) (encode w 1)).val=_
    rw [sub_exact]
    change regVal s 26-(encode w 1).val=_
    rw [hr.len,encode_exact _ _ (by omega)]
  obtain ⟨v,hv,hv16,hv17,hvt,hvz,hvf,hvb⟩ :=
    CleanRAMTrieAllocate.allocate_runs u root hp0 hp hu16
  let t := (Instr.mov 16 17).exec v
  have hrun : Runs initCode s t 95 :=
    Runs.seq hu (Runs.seq hv (Runs.prim (.mov 16 17) v))
  have hreg (r : Reg) (hr : r∈[(10 : Reg),18,23,24,25,26,27,28,29,30,31]) :
      regVal t r=regVal u r := by
    have hr16 : r≠16 := by
      simp at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    change regVal (v.put 16 (v.get 17)) r=_
    rw [at_put_other _ _ _ _ hr16]
    exact congrArg Fin.val (run_frame hv (alloc_preserves r hr))
  have ht16 : regVal t 16=root+8 := hv17
  have hsep : Separated t.mem root emptyDict.root := by
    change SiblingDisjoint t.mem root CleanRAMTrieAllocate.emptyNode ∧ _
    refine ⟨?_,trivial,trivial,trivial,trivial⟩
    intro c d _ x hx
    fin_cases c <;> simp [CleanRAMTrieAllocate.emptyNode,child,Nodes] at hx
  have hnodes : Nodes t.mem root emptyDict.root⊆{root} := by
    change Nodes t.mem root CleanRAMTrieAllocate.emptyNode⊆_
    rw [nodes_emptyNode]; simp
  have hpack : Packed (w:=w) {root} := by
    constructor
    · intro q hq
      have he : q=root := by simpa using hq
      omega
    · intro q hq z hz hqz
      have he : q=root := by simpa using hq
      have he' : z=root := by simpa using hz
      omega
  refine ⟨t,hrun,⟨(hreg 23 (by decide)).trans hu23,(hreg 25 (by decide)).trans hu25,
    (hreg 26 (by decide)).trans hu26,(hreg 27 (by decide)).trans hu27,ht16,
    (hreg 18 (by decide)).trans hu18⟩,⟨hvt,hp0,hsep,hnodes,hpack,?_,?_⟩,hvf,hvb⟩
  · intro q hq
    have he : q=root := by simpa using hq
    omega
  · intro q hq
    have he : q=root := by simpa using hq
    omega

theorem build_runs (s : State w) (root row readLo readHi : ℕ) (es : List (E L))
    (hr : Start s root row L es.length) (hne : es≠[])
    (hc : EdgeListAt s readLo readHi row es)
    (hL : 2≤L) (hp0 : root≠0) (hsep : readHi≤root) (hrow : row+5*es.length≤root)
    (hspace : root+8+16*(L-1)*es.length<2^w) (hm : 2*es.length<2^w) :
    let d := vertexDictionary es
    ∃ t S alloc k,Runs code s t k ∧ k≤(242*(L-1)+200)*es.length+97 ∧
      CleanRAMVertexInsert.Ready t root (row+5*es.length) L 0 alloc d.next ∧
      DictAt t root root alloc d S ∧ CountsBound d (2*es.length) ∧
      root+8≤alloc ∧ alloc≤root+8+16*(L-1)*es.length ∧
      EdgeListAt t readLo readHi row es ∧
      (∀ a,Outside a root (alloc-root) → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  dsimp only
  obtain ⟨u,hu,hur,hud,huf,hub⟩ := init_runs s root row es.length hr hp0 (by omega)
  have huc := edges_before s u readLo readHi row root 8 es hc hrow hsep (by omega) huf
  obtain ⟨t,S,alloc,k,ht,hk,htr,htd,htc,hal,hal',htf,htb⟩ :=
    CleanRAMVertexBuildLoop.loop_runs u root row (root+8) root readLo readHi 0 es emptyDict {root}
      hur hud empty_counts huc hL hsep hrow hspace (by omega)
  have hrec : vertexRecords es≠[] := by
    intro he
    have hh := vertexRecords_length es
    rw [he] at hh
    have he' : es.length=0 := by
      change 0=2*es.length at hh
      omega
    exact hne (List.length_eq_zero_iff.mp he')
  have hdEq : CleanTrieHistogram.foldBuild (vertexRecords es) emptyDict=vertexDictionary es :=
    fold_emptyDict _ hrec
  rw [hdEq] at htr htd htc
  have hframe (a : Word w) (ha : Outside a root (alloc-root)) : t.mem a=s.mem a :=
    (htf a ha).trans (huf a (by unfold Outside at *; omega))
  exact ⟨t,S,alloc,1+95+k,Runs.seq hu ht,by omega,htr,htd,by simpa using htc,
    hal,hal',edges_before s t readLo readHi row root (alloc-root) es hc hrow hsep (by omega) hframe,
    hframe,htb.trans hub⟩

#print axioms init_runs
#print axioms build_runs
end AssemblyP1.CleanRAMVertexBuild
