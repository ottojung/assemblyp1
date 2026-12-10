import AssemblyP1.CleanRAMFlattenInit
import AssemblyP1.CleanRAMLocalItems
import AssemblyP1.CleanMatcherCorrect

/-! Complete matcher construction from the actual pointer trie.
Flattening supplies the raw node records and terminal payloads; AC
construction supplies the transition rows. Both are fixed programs. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMMatcherBuild
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanFixedTrie CleanTrieFlatten CleanTrieContract CleanACBuild
open CleanDictionaryMatcher CleanMatcherCorrect
open CleanRAMFlattenLayout CleanRAMFlattenBody CleanRAMFlattenInit
open CleanRAMACTable CleanRAMACRowRead CleanRAMStreamRows
open CleanRAMLocalItems CleanRAMLocalHistogram

theorem flat_raw {w : ℕ} (s : State w) (l : Layout w) (r : Trie Entry)
    (h : RowsAt s l 0 (flatten r)) :
    RawAt s l.raw (nodeCount r) (flatNodes r) := by
  intro i hi
  have hi' : i<(flatten r).length := by rw [flatten_count]; exact hi
  have hh := h ⟨i,hi'⟩
  have hn : flatNodes r i=((flatten r)[i]).1 := by
    unfold flatNodes
    rw [getElem!_pos _ _ (by simpa using hi'),List.getElem_toArray]
  rw [hn]
  exact ⟨by simpa only [Nat.zero_add,Fin.getElem_fin] using hh.1,by simpa only [Nat.zero_add,Fin.getElem_fin] using hh.2.1⟩

theorem flat_terminal {w : ℕ} (s : State w) (l : Layout w) (r : Trie Entry)
    (h : RowsAt s l 0 (flatten r)) :
    TerminalsAt s l.term (flatTerminal r) := by
  intro i hi
  have hi' : i<(flatten r).length := by simpa [flatTerminal] using hi
  have hh := h ⟨i,hi'⟩
  have he : (flatTerminal r)[i]! = ((flatten r)[i]).2 := by
    have hm : i < ((flatten r).toArray.map Prod.snd).size := by simpa using hi'
    change ((flatten r).toArray.map Prod.snd)[i]! = ((flatten r)[i]).2
    rw [getElem!_pos ((flatten r).toArray.map Prod.snd) i hm,Array.getElem_map,List.getElem_toArray]
  rw [he]
  simpa only [Nat.zero_add,Fin.getElem_fin] using hh.2.2

theorem prefix_rows {w N : ℕ} {nodes : ℕ → Node} {P : List CleanACBuild.Letter → Prop}
    {label : ℕ → List CleanACBuild.Letter} (hT : TrieContract N nodes P label)
    (s : State w) (base : ℕ) (hp : PrefixAt s base (buildRows nodes N)) :
    RowsLay s.mem base N (buildRows nodes N) := by
  let rs := buildRows nodes N
  have hs : rs.size=N := buildRows_size _ _
  refine ⟨hT.root,hs,?_,?_,?_⟩
  · intro i hi
    let k : Fin rs.size := ⟨i,by rw [hs]; exact hi⟩
    have h := hp k 0
    rw [field_zero] at h
    rw [getElem!_pos (buildRows nodes N) i k.isLt]
    simpa [addr] using h
  · intro i hi a
    let k : Fin rs.size := ⟨i,by rw [hs]; exact hi⟩
    have h := hp k ⟨1+a.val,by have := a.isLt; omega⟩
    rw [field_go] at h
    rw [getElem!_pos (buildRows nodes N) i k.isLt]
    simpa [addr,Nat.add_assoc] using h
  · intro i hi a
    exact (buildRows_correct hT N le_rfl i hi).2.2.2 a |>.1

theorem flatten_preserves31 : preserves 31 CleanRAMFlattenInit.code := by
  simp [CleanRAMFlattenInit.code,CleanRAMFlattenInit.initCode,constants,stores,tails,
    CleanRAMFlattenLoop.code,CleanRAMFlattenBody.code,CleanRAMFlattenBody.advance,
    CleanRAMFlattenLetters.allCode,CleanRAMFlattenChild.code,CleanRAMFlattenChild.readCode,
    CleanRAMFlattenChild.setup,CleanRAMFlattenChild.yesCode,CleanRAMFlattenChild.enqueueHead,
    CleanRAMFlattenChild.advance,CleanRAMFlattenPayload.code,CleanRAMFlattenPayload.setup,
    CleanRAMCopy.code,CleanRAMCopy.body,CleanRAMCopy.bodyInstrs,
    CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,CleanRAMOutput.fillLoop,
    CleanRAMOutput.fillBody,CleanRAMOutput.fillInstrs,block,preserves,preservesInstr,Arith.instr]

def rawSetup : List Arith :=
  [.imm 0 6,.bin .mul 0 25 0,.bin .sub 0 19 0]
def acSetup : Code := .seq (block (rawSetup.map Arith.instr)) (block [.mov 1 31,.mov 14 25])
def code : Code := .seq CleanRAMFlattenInit.code (.seq acSetup CleanRAMACTable.code)

theorem setup_runs {w : ℕ} (s : State w) (l : Layout w) (N base : ℕ)
    (hN : N<l.cap) (hr : CleanRAMFlattenBody.Ready s l N 0)
    (h31 : regVal s 31=base) :
    ∃ t,Runs acSetup s t 13 ∧ regVal t 0=l.raw ∧ regVal t 1=base ∧
      regVal t 14=N ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hq := l.rawOrder
  have hraw := l.termOrder
  have hw := l.fits
  have h6 : 6<2^w := by
    have hreg : 6<2^w := hr.six ▸ (s.get 28).isLt
    exact hreg
  have hmul : N*6<2^w := by omega
  have hsub : l.raw+6*N-N*6<2^w := by omega
  have hsafe : Safe w rawSetup (regVal s) := by
    simp [rawSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.indexReg,
      hr.rawHead,h6,hmul,hsub]
  obtain ⟨u,hu,hv,hm,hb⟩ := block_refines rawSetup s hsafe
  have hu0 : regVal u 0=l.raw := by
    rw [hv]
    simp [rawSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.indexReg,hr.rawHead,Nat.mul_comm]
  have hu31 : regVal u 31=base := by rw [hv]; simp [rawSetup,calculate,Arith.update,Arith.dst,h31]
  have hu25 : regVal u 25=N := by rw [hv]; simp [rawSetup,calculate,Arith.update,Arith.dst,hr.indexReg]
  let t := execBlock [.mov 1 31,.mov 14 25] u
  have ht : Runs (block [.mov 1 31,.mov 14 25]) u t 5 := block_runs _ _
  refine ⟨t,Runs.seq hu ht,?_,?_,?_,hm,hb⟩
  · simpa [t,execBlock,Instr.exec,at_put_other] using hu0
  · simpa [t,execBlock,Instr.exec,at_put_other,regVal,State.get,State.put,Function.update] using hu31
  · simpa [t,execBlock,Instr.exec,at_put_other,regVal,State.get,State.put,Function.update] using hu25

theorem table_preserves (r : Reg) (hr : r=25 ∨ r=29 ∨ r=31) :
    preserves r CleanRAMACTable.code := by
  have hrow : preserves r CleanRAMACRow.code := by
    apply CleanRAMACRowComplete.row_preserves
    rcases hr with rfl|rfl|rfl <;> decide
  rcases hr with rfl|rfl|rfl <;>
    simp [CleanRAMACTable.code,CleanRAMACTable.init,CleanRAMACTable.loopCode,
      CleanRAMACTable.body,CleanRAMACTable.advance,block,preserves,preservesInstr,Arith.instr,hrow]

theorem matcher_runs {w : ℕ} (s : State w) (l : Layout w) (p base : ℕ) (d : Dictionary)
    (hr : Start s l p) (h31 : regVal s 31=base)
    (hc : nodeCount d.root<l.cap)
    (hj : SourceJob s.mem l p ⟨d.root,0,0⟩)
    (hbase : l.term+4*l.cap≤base) (hspace : base+5*nodeCount d.root<2^w) :
    ∃ t k,Runs code s t k ∧ k≤389*nodeCount d.root+57 ∧
      RowsLay t.mem base (fromDictionary d).rows.size (fromDictionary d).rows ∧
      TerminalsAt t l.term (fromDictionary d).terminal ∧
      (∀ x : Word w,x.val<l.queue ∨ base+5*nodeCount d.root≤x.val → t.mem x=s.mem x) ∧
      t.bits=s.bits ∧ regVal t 25=nodeCount d.root ∧
      regVal t 29=l.term+4*nodeCount d.root ∧ regVal t 31=base := by
  let N := nodeCount d.root
  have hnon : nonempty d.root := (nonempty_iff _).mpr (by
    intro he
    have h := hj.tree
    change CleanRAMTrieLookup.TreeAt s.mem p d.root at h
    rw [he] at h
    exact hj.nonnull h)
  have hn : 0<N := hnon
  obtain ⟨u,j,hu,hjcost,hur,hus,hrows,huf,hub⟩ := flatten_runs s l p d.root hr hc hj
  have hu31 : regVal u 31=base :=
    (congrArg Fin.val (run_frame hu flatten_preserves31)).trans h31
  obtain ⟨v,hv,hv0,hv1,hv14,hvm,hvb⟩ := setup_runs u l N base hc hur hu31
  have hraw := l.termOrder
  have hq := l.rawOrder
  have hw := l.fits
  have hflat : RawAt v l.raw N (flatNodes d.root) := by
    intro i hi
    have hh := flat_raw u l d.root hrows i hi
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [hvm]; exact hh.1.1
    · rw [hvm]; exact hh.1.2
    · intro a; rw [hvm]; exact hh.2 a
  obtain ⟨t,k,ht,hkt,_,htp,htf,htb⟩ :=
    table_runs (trieContract d.root hnon) v l.raw base hflat (by omega) hspace
      (by omega) hv0 hv1 hv14
  have hrows' := prefix_rows (trieContract d.root hnon) t base htp
  have hrows'' : RowsLay t.mem base (fromDictionary d).rows.size (fromDictionary d).rows := by
    rw [fromDictionary_rows,buildRows_size]
    exact hrows'
  have hterminal : TerminalsAt t l.term (fromDictionary d).terminal := by
    rw [fromDictionary_terminals]
    intro i hi a
    have hsize : (flatTerminal d.root).size=N := by simp [flatTerminal,flatten_count,N]
    have hi' : i<N := by rw [hsize] at hi; exact hi
    have ha := a.isLt
    have haddr : l.term+4*i+a.val<base := by omega
    rw [htf _ (by left; rw [encode_exact _ _ (by omega)]; exact haddr),hvm]
    exact flat_terminal u l d.root hrows i hi a
  have hreg (r : Reg) (hr : r=25 ∨ r=29 ∨ r=31) : regVal t r=regVal u r := by
    apply congrArg Fin.val
    exact (run_frame ht (table_preserves r hr)).trans
      (run_frame hv (by rcases hr with rfl|rfl|rfl <;> simp [acSetup,rawSetup,block,preserves,preservesInstr,Arith.instr]))
  refine ⟨t,_,Runs.seq hu (Runs.seq hv ht),by omega,hrows'',hterminal,?_,htb.trans (hvb.trans hub),
    (hreg 25 (by simp)).trans hur.indexReg,(hreg 29 (by simp)).trans hur.termHead,
    (hreg 31 (by simp)).trans hu31⟩
  intro x hx
  rw [htf _ (by omega),hvm,huf _ (by omega)]

#print axioms matcher_runs
end AssemblyP1.CleanRAMMatcherBuild

