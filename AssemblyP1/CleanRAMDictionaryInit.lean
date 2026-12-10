import AssemblyP1.CleanRAMDictionaryBlock

/-! Initialize the shared trie and switch between the three fixed
sample blocks. The root is a real allocated empty node; only the
first source insertion needs the emptyNode/empty adapter. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMDictionaryInit
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanFixedTrie CleanTrieHistogram
open CleanRAMTrieLookup CleanRAMTrieLink CleanRAMTrieSeparation
open CleanRAMDictionaryBlock
open CleanRAMTrieBump (blockNo)
open CleanRAMCopy (Outside)

def emptyDict : Dictionary := ⟨CleanRAMTrieAllocate.emptyNode,0⟩

def initSetup : List Arith :=
  [.imm 27 1,.imm 10 0,.imm 18 0,.imm 23 0,.bin .add 23 16 23,
   .imm 28 3,.bin .div 28 30 28,.imm 29 2,.bin .mul 29 28 29,
   .bin .sub 29 30 29,.imm 25 0,.bin .add 25 28 25]
def initCode : Code :=
  .seq (block (initSetup.map Arith.instr))
    (.seq CleanRAMTrieAllocate.code (.prim (.mov 16 17)))
def secondSetup : List Instr := [.mov 25 28,.imm 10 1]
def thirdSetup : List Instr := [.mov 25 29,.imm 10 2]

def code : Code :=
  .seq initCode (.seq CleanRAMDictionaryBlock.code
    (.seq (block secondSetup) (.seq CleanRAMDictionaryBlock.code
      (.seq (block thirdSetup) CleanRAMDictionaryBlock.code))))

structure Start {w : ℕ} (s : State w) (root ptr n L : ℕ) : Prop where
  alloc : regVal s 16=root
  ptr : regVal s 24=ptr
  len : regVal s 26=L
  count : regVal s 30=n

structure SplitAt {w : ℕ} (s : State w) (n : ℕ) : Prop where
  training : regVal s 28=n/3
  holdout : regVal s 29=n-2*(n/3)

theorem empty_counts : CountsBound emptyDict 0 := by
  refine ⟨by decide,?_⟩
  intro b v
  simp [emptyDict,count,CleanRAMTrieInsert.lookup_emptyNode]

theorem init_setup_runs {w : ℕ} (s : State w) (root ptr n L : ℕ)
    (hr : Start s root ptr n L) (hw : 8<2^w) :
    ∃ t,Runs (block (initSetup.map Arith.instr)) s t 25 ∧
      Ready t root ptr L (n/3) root 0 .first ∧ SplitAt t n ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hroot : root<2^w := hr.alloc ▸ (s.get 16).isLt
  have hn : n<2^w := hr.count ▸ (s.get 30).isLt
  have h0 : 0<2^w := by omega
  have h1 : 1<2^w := by omega
  have h2 : 2<2^w := by omega
  have h3 : 3<2^w := by omega
  have hd : n/3<2^w := by omega
  have hm : n/3*2<2^w := by omega
  have hs : n-n/3*2<2^w := by omega
  have hsafe : Safe w initSetup (regVal s) := by
    simp [initSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.alloc,hr.count,hroot,h0,h1,h2,h3,hd,hm,hs]
  obtain ⟨t,ht,hv,hm',hb⟩ := block_refines initSetup s hsafe
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩,hm',hb⟩ <;> rw [hv] <;>
    simp [initSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.alloc,hr.ptr,hr.len,hr.count,blockNo,Nat.mul_comm]

theorem alloc_preserves (r : Reg) (hr : r∈[(10 : Reg),18,23,24,25,26,27,28,29,30,31]) :
    preserves r CleanRAMTrieAllocate.code := by
  simp at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [CleanRAMTrieAllocate.code,CleanRAMTrieAllocate.prepare,CleanRAMTrieAllocate.advanceAlloc,
      CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,CleanRAMOutput.fillLoop,
      CleanRAMOutput.fillBody,CleanRAMOutput.fillInstrs,block,preserves,preservesInstr]

theorem init_runs {w : ℕ} (s : State w) (root ptr n L : ℕ)
    (hr : Start s root ptr n L) (hp0 : root≠0) (hp : root+8<2^w) :
    ∃ t,Runs initCode s t 111 ∧
      Ready t root ptr L (n/3) (root+8) 0 .first ∧ SplitAt t n ∧
      DictAt t root root (root+8) emptyDict {root} ∧
      (∀ a : Word w,Outside a root 8 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,hus,hum,hub⟩ := init_setup_runs s root ptr n L hr (by omega)
  obtain ⟨v,hv,hv16,hv17,hvt,hvz,hvf,hvb⟩ :=
    CleanRAMTrieAllocate.allocate_runs u root hp0 hp hur.free
  let t := (Instr.mov 16 17).exec v
  have hrun : Runs initCode s t 111 :=
    Runs.seq hu (Runs.seq hv (Runs.prim (.mov 16 17) v))
  have hreg (r : Reg) (hr : r∈[(10 : Reg),18,23,24,25,26,27,28,29,30,31]) :
      regVal t r=regVal u r := by
    have hr16 : r≠16 := by
      simp at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    change regVal (v.put 16 (v.get 17)) r=_
    rw [at_put_other _ _ _ _ hr16]
    exact congrArg Fin.val (run_frame hv (alloc_preserves r hr))
  have ht16 : regVal t 16=root+8 := by
    change (v.get 17).val=_
    exact hv17
  have hsep : Separated t.mem root emptyDict.root := by
    change SiblingDisjoint t.mem root CleanRAMTrieAllocate.emptyNode ∧ _
    refine ⟨?_,trivial,trivial,trivial,trivial⟩
    intro c d _ x hx
    fin_cases c <;> simp [CleanRAMTrieAllocate.emptyNode,child,Nodes] at hx
  have hnodes : Nodes t.mem root emptyDict.root⊆{root} := by
    change Nodes t.mem root CleanRAMTrieAllocate.emptyNode⊆_
    rw [nodes_emptyNode]
    simp
  have hpack : Packed (w:=w) {root} := by
    constructor
    · intro q hq
      have he : q=root := by simpa using hq
      omega
    · intro q hq z hz hqz
      have he : q=root := by simpa using hq
      have he' : z=root := by simpa using hz
      omega
  refine ⟨t,hrun,⟨(hreg 23 (by decide)).trans hur.root,(hreg 24 (by decide)).trans hur.ptr,
    (hreg 26 (by decide)).trans hur.len,(hreg 25 (by decide)).trans hur.count,
    (hreg 27 (by decide)).trans hur.one,(hreg 10 (by decide)).trans hur.block,
    ht16,(hreg 18 (by decide)).trans hur.nextReg⟩,
    ⟨(hreg 28 (by decide)).trans hus.training,(hreg 29 (by decide)).trans hus.holdout⟩,
    ⟨hvt,hp0,hsep,hnodes,hpack,?_,?_⟩,?_,hvb.trans hub⟩
  · intro q hq
    have he : q=root := by simpa using hq
    omega
  · intro q hq
    have he : q=root := by simpa using hq
    omega
  · intro a ha
    exact (hvf a ha).trans (congrFun hum a)

theorem block_preserves (r : Reg) (hr : r=28 ∨ r=29) :
    preserves r CleanRAMDictionaryBlock.code := by
  have hp : preserves r CleanRAMTrieWholeInsert.code :=
    insert_preserves r (by rcases hr with rfl|rfl <;> decide)
  change preserves r (block readSetup) ∧
    preserves r CleanRAMTrieWholeInsert.code ∧ preserves r (block (CleanRAMDictionaryBlock.advance.map Arith.instr))
  refine ⟨?_,hp,?_⟩ <;> rcases hr with rfl|rfl <;>
    simp [readSetup,CleanRAMDictionaryBlock.advance,block,preserves,preservesInstr,Arith.instr]

theorem split_frame {w : ℕ} {s t : State w} {k n : ℕ}
    (hr : Runs CleanRAMDictionaryBlock.code s t k) (hs : SplitAt s n) :
    SplitAt t n :=
  ⟨(congrArg Fin.val (run_frame hr (block_preserves 28 (by simp)))).trans hs.training,
    (congrArg Fin.val (run_frame hr (block_preserves 29 (by simp)))).trans hs.holdout⟩

theorem second_setup_runs {w : ℕ} (s : State w) (root ptr n L alloc next : ℕ)
    (hr : Ready s root ptr L 0 alloc next .first) (hs : SplitAt s n) (hw : 2<2^w) :
    ∃ t,Runs (block secondSetup) s t 5 ∧
      Ready t root ptr L (n/3) alloc next .second ∧ SplitAt t n ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let t := execBlock secondSetup s
  have hrun : Runs (block secondSetup) s t 5 := block_runs secondSetup s
  have hreg (r : Reg) (hp : r≠25) (hq : r≠10) : regVal t r=regVal s r :=
    congrArg Fin.val (run_frame hrun (by simp [secondSetup,block,preserves,preservesInstr,hp,hq]))
  refine ⟨t,hrun,⟨(hreg 23 (by decide) (by decide)).trans hr.root,
    (hreg 24 (by decide) (by decide)).trans hr.ptr,(hreg 26 (by decide) (by decide)).trans hr.len,
    ?_,(hreg 27 (by decide) (by decide)).trans hr.one,?_,
    (hreg 16 (by decide) (by decide)).trans hr.free,
    (hreg 18 (by decide) (by decide)).trans hr.nextReg⟩,
    ⟨(hreg 28 (by decide) (by decide)).trans hs.training,
      (hreg 29 (by decide) (by decide)).trans hs.holdout⟩,rfl,rfl⟩
  · simpa [t,secondSetup,execBlock,Instr.exec,at_put_other,regVal,State.get,State.put,Function.update] using hs.training
  · simp [t,secondSetup,execBlock,Instr.exec,blockNo,encode_exact _ _ (by omega : 1<2^w)]

theorem third_setup_runs {w : ℕ} (s : State w) (root ptr n L alloc next : ℕ)
    (hr : Ready s root ptr L 0 alloc next .second) (hs : SplitAt s n) (hw : 2<2^w) :
    ∃ t,Runs (block thirdSetup) s t 5 ∧
      Ready t root ptr L (n-2*(n/3)) alloc next .third ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let t := execBlock thirdSetup s
  have hrun : Runs (block thirdSetup) s t 5 := block_runs thirdSetup s
  have hreg (r : Reg) (hp : r≠25) (hq : r≠10) : regVal t r=regVal s r :=
    congrArg Fin.val (run_frame hrun (by simp [thirdSetup,block,preserves,preservesInstr,hp,hq]))
  refine ⟨t,hrun,⟨(hreg 23 (by decide) (by decide)).trans hr.root,
    (hreg 24 (by decide) (by decide)).trans hr.ptr,(hreg 26 (by decide) (by decide)).trans hr.len,
    ?_,(hreg 27 (by decide) (by decide)).trans hr.one,?_,
    (hreg 16 (by decide) (by decide)).trans hr.free,
    (hreg 18 (by decide) (by decide)).trans hr.nextReg⟩,rfl,rfl⟩
  · simpa [t,thirdSetup,execBlock,Instr.exec,at_put_other,regVal,State.get,State.put,Function.update] using hs.holdout
  · simp [t,thirdSetup,execBlock,Instr.exec,blockNo,encode_exact _ _ hw]

theorem add_emptyDict (b : Block) (v : List (Fin 4)) :
    emptyDict.add b v=(⟨.empty,0⟩ : Dictionary).add b v := by
  simp [emptyDict,Dictionary.add,CleanRAMTrieInsert.lookup_emptyNode,CleanRAMTrieWholeInsert.insert_emptyNode]

theorem fold_emptyDict (xs : List (Block×List (Fin 4))) (hx : xs≠[]) :
    foldBuild xs emptyDict=build xs := by
  cases xs with
  | nil => exact False.elim (hx rfl)
  | cons e es =>
    change foldBuild es (emptyDict.add e.1 e.2).1=foldBuild es ((⟨.empty,0⟩ : Dictionary).add e.1 e.2).1
    rw [add_emptyDict]

#print axioms init_runs
#print axioms second_setup_runs
#print axioms third_setup_runs
#print axioms fold_emptyDict
end AssemblyP1.CleanRAMDictionaryInit

