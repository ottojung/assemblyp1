import AssemblyP1.CleanRAMMainInput
import AssemblyP1.CleanRAMLowHeader
import AssemblyP1.CleanRAMTrieTerminal
import AssemblyP1.CleanRAMGraphGatherStep
import AssemblyP1.CleanObservedIndex

/-! Read the anchor terminal from the actual sample dictionary and first
input row. No externally supplied terminal or anchor ID is needed. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMAnchor
open ResearchQuestions CleanCircularMatcher CleanFixedTrie CleanReadDictionary CleanObservedIndex
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement CleanRAMNumeric
open CleanRAMLowHeader CleanRAMLargeControlMem CleanRAMSpill CleanRAMOuterHeader CleanRAMOuterLayout
open CleanRAMTrieLookup CleanRAMTrieTerminal CleanRAMDictionaryBlock

def setup : List Instr := [.imm 1 32,.imm 4 1]
def code : Code := .seq (load 4 [0]) (.seq (restoreCode 2 [2])
  (.seq (block setup) lookupCode))

theorem anchor_runs {n L : ℕ} (s : State (width n L)) (confidence root alloc : ℕ)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (S : Finset ℕ) (hL : 2≤L) (hn : 64*L≤n)
    (hh : Header s n L confidence)
    (hs : ValuesAt s 0 4 [root,alloc,(build (sampleRecords x y z)).next])
    (hd : DictAt s root 0 alloc (build (sampleRecords x y z)) S)
    (hroot : root≤alloc) (ha : alloc≤descriptor n L)
    (hfirst : ReadAt s 32 (x ⟨0,by omega⟩)) :
    ∃ t k anchor,Runs code s t k ∧ k≤13*L+54 ∧
      lookup (build (sampleRecords x y z)).root (readWord (x ⟨0,by omega⟩))=some anchor ∧
      regVal t 6=anchor.id+1 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hf := limit_fit n L hL hn
  unfold limit nearBase descriptor at *
  have hrootfit : root<2^width n L := by omega
  have hLfit : L<2^width n L := by omega
  have h32 : 32<2^width n L := by omega
  have h1 : 1<2^width n L := by omega
  have hs' : ValuesAt s 0 4 [root] := by
    intro i
    have he : i.val=0 := by have hi : i.val<1 := i.isLt; omega
    simpa [he] using value_at s 0 4 _ hs 0 (by simp)
  obtain ⟨u,hu,hur,hum,hub,hu31,_⟩ := CleanRAMLowHeader.load_runs s 4 [0] [root]
    (by simp; omega) (by decide) (by decide) rfl (by simp [hrootfit]) hs'
  have hul : ValuesAt u 0 2 [L] := by
    intro i
    have he : i.val=0 := by have hi : i.val<1 := i.isLt; omega
    rw [hum]
    simpa [he] using value_at s 0 1 _ hh.dims 1 (by simp)
  obtain ⟨v,hv,hvr,hvm,hvb,hvf⟩ := CleanRAMLargeControlMem.load_runs u 0 2 [2] [L] hu31
    (by simp; omega) (by decide) (by decide) rfl (by simp [hLfit]) hul
  have hu0 : regVal u 0=root := by simpa [RegValues] using hur
  have hv2 : regVal v 2=L := by simpa [RegValues] using hvr
  let a := execBlock setup v
  have har : CleanRAMTrieLookup.Ready a root 32 (readWord (x ⟨0,by omega⟩)).length := by
    have h0 := (hvf 0 (by decide) (by decide)).trans hu0
    refine ⟨?_,?_,?_,?_⟩
    · simpa [a,setup,execBlock,Instr.exec,at_put_other] using h0
    · simp [a,setup,execBlock,Instr.exec,at_put_other,encode_exact _ _ h32]
    · simpa [a,setup,execBlock,Instr.exec,at_put_other,readWord] using hv2
    · simp [a,setup,execBlock,Instr.exec,encode_exact _ _ h1]
  have ham : a.mem=s.mem := hvm.trans hum
  have hat : TextAt a.mem 32 (readWord (x ⟨0,by omega⟩)) := by
    apply CleanRAMGraphGatherStep.text_of_read
    · intro i
      rw [ham]
      exact hfirst i
    · omega
  obtain ⟨t,j,ht,hte,htm,htb,hj⟩ := lookup_runs a root 32
    (build (sampleRecords x y z)).root (readWord (x ⟨0,by omega⟩)) har
    (by rw [ham]; exact hd.tree) hat (by simp [readWord]; omega)
  obtain ⟨anchor,ha'⟩ := first_present x y z ⟨0,by omega⟩
  rw [ha'] at hte
  have h6 : regVal t 6=anchor.id+1 := by
    unfold result at hte
    split at hte
    · exact nomatch hte
    · have he := congrArg Entry.id (Option.some.inj hte)
      change regVal t 6-1=anchor.id at he
      omega
  refine ⟨t,1+11+(1+9+(1+5+j)),anchor,Runs.seq hu (Runs.seq hv (Runs.seq (block_runs setup v) ht)),?_,
    ha',h6,htm.trans ham,htb.trans (hvb.trans hub)⟩
  have hj' : j≤13*L+26 := by simpa [readWord] using hj
  omega

#print axioms anchor_runs
end AssemblyP1.CleanRAMAnchor
