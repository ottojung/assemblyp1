import AssemblyP1.CleanRAMTrieBump
import AssemblyP1.CleanRAMOutput
import AssemblyP1.CleanRAMRegisterFrame

/-! Allocate one fresh fixed-size trie row, initializing every word
explicitly. The allocation pointer advances by exactly eight words.
Freshness/disjointness of this range from live tree nodes is a
caller obligation, not inferred from the numerical bound alone. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMTrieAllocate
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMTrieLookup CleanRAMOutput CleanRAMRegisterFrame CleanRAMCopy
open CleanFixedTrie

-- 16 current free pointer, 17 next free pointer.
def prepare : List Instr := [.mov 1 16,.imm 2 8]
def advanceAlloc : List Instr := [.imm 17 8,.bin .add 17 16 17]
def code : Code :=
  .seq (block prepare) (.seq fillCode (block advanceAlloc))

theorem prepare_values {w : ℕ} (s : State w) (p : ℕ)
    (hp : p+8<2^w) (h16 : regVal s 16=p) :
    let t := execBlock prepare s
    regVal t 1=p ∧ regVal t 2=8 ∧ regVal t 16=p ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  refine ⟨?_,?_,?_,rfl,rfl⟩
  · simpa [prepare,execBlock,Instr.exec,at_put_other,regVal,State.get,State.put,Function.update] using h16
  · simp [prepare,execBlock,Instr.exec,encode_exact _ _ (show 8<2^w by omega)]
  · simpa [prepare,execBlock,Instr.exec,at_put_other] using h16

theorem fill_preserves16 : preserves 16 fillCode := by
  simp [fillCode,fillInit,fillLoop,fillBody,fillInstrs,block,preserves,preservesInstr]

theorem advance_values {w : ℕ} (s : State w) (p : ℕ)
    (hp : p+8<2^w) (h16 : regVal s 16=p) :
    let t := execBlock advanceAlloc s
    regVal t 16=p ∧ regVal t 17=p+8 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let a := (Instr.imm 17 8).exec s
  let t := (Instr.bin .add 17 16 17).exec a
  have ha16 : regVal a 16=p := by simpa [a,Instr.exec,at_put_other] using h16
  have ha17 : regVal a 17=8 := by simp [a,Instr.exec,encode_exact _ _ (show 8<2^w by omega)]
  have ht17 : regVal t 17=p+8 := by
    change (CleanRAMArithmetic.add (a.get 16) (a.get 17)).val=_
    rw [add_exact _ _ (by change regVal a 16+regVal a 17<2^w; rw [ha16,ha17]; exact hp)]
    change regVal a 16+regVal a 17=_
    rw [ha16,ha17]
  change regVal t 16=p ∧ regVal t 17=p+8 ∧ t.mem=s.mem ∧ t.bits=s.bits
  exact ⟨by simpa [t,Instr.exec,at_put_other] using ha16,ht17,rfl,rfl⟩

def emptyNode : Trie Entry := .node none .empty .empty .empty .empty

theorem allocate_runs {w : ℕ} (s : State w) (p : ℕ)
    (hp0 : p≠0) (hp : p+8<2^w) (h16 : regVal s 16=p) :
    ∃ t,Runs code s t 83 ∧ regVal t 16=p ∧ regVal t 17=p+8 ∧
      TreeAt t.mem p emptyNode ∧
      (∀ i<8,t.mem (encode w (p+i))=encode w 0) ∧
      (∀ a : Word w,Outside a p 8 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  let a := execBlock prepare s
  obtain ⟨ha1,ha2,ha16,ham,hab⟩ := prepare_values s p hp h16
  let b := execBlock fillInit a
  have hb := fill_init a p 8 (by omega) ha1 ha2
  obtain ⟨c,hc,hzero,hframe,hcb⟩ := fill_loop_runs b p 8 hb hp
  have hfill : Runs fillCode a c 71 :=
    Runs.seq (block_runs fillInit a) hc
  have hc16 : regVal c 16=p :=
    (congrArg Fin.val (run_frame hfill fill_preserves16)).trans ha16
  let t := execBlock advanceAlloc c
  obtain ⟨ht16,ht17,htm,htb⟩ := advance_values c p hp hc16
  have hrun : Runs code s t 83 :=
    Runs.seq (block_runs prepare s) (Runs.seq hfill (block_runs advanceAlloc c))
  have hz : ∀ i<8,t.mem (encode w (p+i))=encode w 0 := by
    intro i hi
    rw [htm]
    exact hzero i hi
  have hcell : ∀ i<8,cell t.mem (p+i)=0 := by
    intro i hi
    unfold cell
    rw [hz i hi,encode_exact _ _ (by positivity : 0<2^w)]
  refine ⟨t,hrun,ht16,ht17,?_,hz,?_,htb.trans (hcb.trans hab)⟩
  · change p≠0 ∧ p+8<2^w ∧ cell t.mem (p+4)=0 ∧
      cell t.mem p=0 ∧ cell t.mem (p+1)=0 ∧ cell t.mem (p+2)=0 ∧ cell t.mem (p+3)=0
    exact ⟨hp0,hp,hcell 4 (by decide),by simpa using hcell 0 (by decide),
      hcell 1 (by decide),hcell 2 (by decide),hcell 3 (by decide)⟩
  · intro x hx
    rw [htm,hframe x hx]
    exact congrFun ham x

#print axioms allocate_runs
end AssemblyP1.CleanRAMTrieAllocate
