import AssemblyP1.CleanRAMGraphCells
import AssemblyP1.CleanRAMNumeric

/-! Scatter a successful dictionary lookup into its ID-indexed cell.
The pointer and all three counts are copied from actual registers. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphScatter
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMPlacement
open CleanRAMTrieTerminal CleanRAMGraphCells CleanRAMSpill CleanRAMRegisterFrame
open CleanFixedTrie CleanIndexedOverwrite ResearchQuestions
open CleanRAMCopy (Outside)
variable {w L : ℕ}

def setup : List Arith :=
  [.imm 4 1,.bin .sub 0 6 4,.imm 5 4,.bin .mul 0 0 5,.bin .add 31 25 0,
   .bin .add 1 24 4]
def fields : List Reg := [1,7,8,9]
def code : Code := .seq (block (setup.map Arith.instr)) (saveCode 0 fields)

theorem setup_runs (s : State w) (base ptr : ℕ) (e : Entry)
    (h25 : regVal s 25=base) (h24 : regVal s 24=ptr) (he : result s=some e)
    (hf : base+4*e.id+4<2^w) (hp : ptr+1<2^w) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 13 ∧
      regVal t 31=base+4*e.id ∧ regVal t 1=ptr+1 ∧
      regVal t 7=e.first ∧ regVal t 8=e.second ∧ regVal t 9=e.third ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨h6,h7,h8,h9⟩ := result_fields s e he
  have h1 : 1<2^w := by omega
  have h4 : 4<2^w := by omega
  have hid : e.id<2^w := by omega
  have hmul : e.id*4<2^w := by omega
  have hadd : base+e.id*4<2^w := by omega
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h25,h24,h6,h1,h4,hid,hmul,hadd,hp]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines setup s hs
  refine ⟨t,ht,?_,?_,?_,?_,?_,hm,hb⟩ <;> rw [hv] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h25,h24,h6,h7,h8,h9,Nat.mul_comm]

theorem scatter_preserves (r : Reg) (hr : 10≤r.val) (h30 : r≠30) (h31 : r≠31) :
    preserves r code := by
  have hn (q : Reg) (hq : q.val< 10) : r≠q := by intro he; rw [he] at hr; omega
  simp [code,setup,fields,saveCode,saveCell,CleanRAMSpill.addr,block,preserves,preservesInstr,Arith.instr,
    hn 0 (by decide),hn 1 (by decide),hn 4 (by decide),hn 5 (by decide),h30,h31]

theorem scatter_runs (s : State w) (lo hi base ptr : ℕ)
    (a : Array (Option (DNARead L×Entry))) (u : DNARead L) (e : Entry)
    (hL : 1≤L) (hlo : lo≤ptr) (hhi : ptr+L≤hi) (hinput : hi≤ base)
    (hf : base+4*a.size<2^w) (hk : e.id< a.size)
    (h25 : regVal s 25=base) (h24 : regVal s 24=ptr) (he : result s=some e)
    (hu : ReadAt s ptr u) (hm : CellsAt s lo hi base a) :
    ∃ t,Runs code s t 47 ∧
      CellsAt t lo hi base (update a (e.id,(u,e))) ∧
      (∀ x,Outside x (base+4*e.id) 4 → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨v,hv,hv31,hv1,hv7,hv8,hv9,hvm,hvb⟩ :=
    setup_runs s base ptr e h25 h24 he (by omega) (by omega)
  obtain ⟨t,ht,htfields,htf,htb,_⟩ :=
    save_runs v (base+4*e.id) 0 fields hv31 (by simp [fields]; omega) (by decide)
  have hframe (x : Word w) (hx : Outside x (base+4*e.id) 4) : t.mem x=s.mem x := by
    rw [htf _ (by simpa [Outside,fields] using hx),hvm]
  have hnew : CellAt t lo hi (base+4*e.id) (some (u,e)) := by
    refine ⟨ptr,hlo,hhi,?_,?_,?_,?_,?_⟩
    · have hx := htfields ⟨0,by decide⟩
      change t.mem (encode w (base+4*e.id+0))=v.get 1 at hx
      rw [Nat.add_zero,get_of_regVal v 1 _ hv1 (by omega)] at hx
      exact hx
    · have hx := htfields ⟨1,by decide⟩
      change t.mem (encode w (base+4*e.id+1))=v.get 7 at hx
      exact hx.trans (get_of_regVal v 7 _ hv7 (hv7 ▸ (v.get 7).isLt))
    · have hx := htfields ⟨2,by decide⟩
      change t.mem (encode w (base+4*e.id+2))=v.get 8 at hx
      exact hx.trans (get_of_regVal v 8 _ hv8 (hv8 ▸ (v.get 8).isLt))
    · have hx := htfields ⟨3,by decide⟩
      change t.mem (encode w (base+4*e.id+3))=v.get 9 at hx
      exact hx.trans (get_of_regVal v 9 _ hv9 (hv9 ▸ (v.get 9).isLt))
    · intro i
      have hi' := i.isLt
      rw [hframe _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
      exact hu i
  exact ⟨t,Runs.seq hv ht,update_cells s t lo hi base a (u,e) e.id hk hm hf hinput hnew hframe,
    hframe,htb.trans hvb⟩

#print axioms scatter_runs
end AssemblyP1.CleanRAMGraphScatter
