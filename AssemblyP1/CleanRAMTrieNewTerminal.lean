import AssemblyP1.CleanRAMTrieInsert
import AssemblyP1.CleanRAMNumeric

/-! Terminal insertion on an already materialized nonnull trie row.
The new-ID branch writes the ID, explicitly clears all three counters,
then performs the same histogram bump as the existing-ID branch.
The ID allocation counter changes only on the new-ID branch. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMTrieNewTerminal
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanRAMNumeric CleanRAMRegisterFrame
open CleanFixedTrie CleanRAMTrieLookup CleanRAMTrieBump
open CleanRAMCopy (Outside)

-- 0 terminal row, 10 block selector, 18 next ID, 20 returned ID.
-- Scratch 19 ID address; fill uses registers 1..4.
def setup : List Arith :=
  [.imm 19 4,.bin .add 19 0 19,.imm 1 5,.bin .add 1 0 1,
   .imm 2 3,.imm 14 1,.imm 20 0,.bin .add 20 18 20,.bin .add 18 18 14]
def writeID : Code := .prim (.store 19 18)
def initCode : Code := .seq (block (setup.map Arith.instr))
  (.seq writeID CleanRAMOutput.fillCode)
def code : Code := .seq initCode CleanRAMTrieBump.code

structure InitReady {w : ℕ} (s : State w) (p next : ℕ) : Prop where
  ptr : regVal s 0=p
  addr : regVal s 19=p+4
  nextReg : regVal s 18=next+1
  returned : regVal s 20=next
  fillPtr : regVal s 1=p+5
  fillCount : regVal s 2=3

theorem setup_runs {w : ℕ} (s : State w) (p next : ℕ)
    (hp : p+8<2^w) (hn : next+1<2^w)
    (h0 : regVal s 0=p) (h18 : regVal s 18=next) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 19 ∧
      InitReady t p next ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h0' : 0<2^w := by omega
  have h1 : 1<2^w := by omega
  have h3 : 3<2^w := by omega
  have h4 : 4<2^w := by omega
  have h5 : 5<2^w := by omega
  have hp4 : p+4<2^w := by omega
  have hp5 : p+5<2^w := by omega
  have hnext : next<2^w := by omega
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      h0,h18,h0',h1,h3,h4,h5,hp4,hp5,hnext,hn]
  obtain ⟨t,ht,hr,hm,hb⟩ := block_refines setup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hr] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h0,h18]

theorem init_preserves (r : Reg) (hr : r=0 ∨ r=10) : preserves r initCode := by
  rcases hr with rfl|rfl <;>
    simp [initCode,setup,writeID,CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,
      CleanRAMOutput.fillLoop,CleanRAMOutput.fillBody,CleanRAMOutput.fillInstrs,
      block,preserves,preservesInstr,Arith.instr]

theorem init_runs {w : ℕ} (s : State w) (p next : ℕ)
    (hp : p+8<2^w) (hn : next+1<2^w)
    (h0 : regVal s 0=p) (h18 : regVal s 18=next) :
    ∃ t,Runs initCode s t 53 ∧
      TerminalAt t.mem p (some ⟨next,0,0,0⟩) ∧
      regVal t 18=next+1 ∧ regVal t 20=next ∧
      (∀ a : Word w,Outside a (p+4) 4 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,hum,hub⟩ := setup_runs s p next hp hn h0 h18
  let v := (Instr.store 19 18).exec u
  have hvm : v.mem=Function.update u.mem (encode w (p+4)) (encode w (next+1)) := by
    change Function.update u.mem (u.get 19) (u.get 18)=_
    rw [get_of_regVal u 19 _ hur.addr (by omega),get_of_regVal u 18 _ hur.nextReg hn]
  let a := execBlock CleanRAMOutput.fillInit v
  have ha : CleanRAMOutput.FillReady a (p+5) 3 :=
    CleanRAMOutput.fill_init v _ _ (by omega) hur.fillPtr hur.fillCount
  obtain ⟨t,ht,htc,htf,htb⟩ := CleanRAMOutput.fill_loop_runs a (p+5) 3 ha (by omega)
  have hfill : Runs CleanRAMOutput.fillCode v t 31 :=
    Runs.seq (block_runs CleanRAMOutput.fillInit v) ht
  have hrun : Runs initCode s t 53 :=
    Runs.seq hu (Runs.seq (Runs.prim (.store 19 18) u) hfill)
  have ham : a.mem=v.mem := rfl
  have hzero (i : ℕ) (hi : i<3) : cell t.mem (p+5+i)=0 := by
    unfold cell
    rw [htc i hi,encode_exact _ _ (by omega : 0<2^w)]
  have hid : cell t.mem (p+4)=next+1 := by
    unfold cell
    rw [htf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega),ham,hvm,
      Function.update_self,encode_exact _ _ hn]
  have hframe (r : Reg) (hr : r=18 ∨ r=20) : regVal t r=regVal u r := by
    have hpr : preserves r CleanRAMOutput.fillCode := by
      rcases hr with rfl|rfl <;> simp [CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,
        CleanRAMOutput.fillLoop,CleanRAMOutput.fillBody,CleanRAMOutput.fillInstrs,block,preserves,preservesInstr]
    exact congrArg Fin.val (run_frame hfill hpr) |>.trans (by rfl)
  refine ⟨t,hrun,⟨hid,by simpa using hzero 0 (by decide),hzero 1 (by decide),hzero 2 (by decide)⟩,
    (hframe 18 (by simp)).trans hur.nextReg,(hframe 20 (by simp)).trans hur.returned,?_,?_⟩
  · intro b hb
    rw [htf b (by unfold Outside at *; omega),ham,hvm,Function.update_of_ne,hum]
    intro he
    have hv := congrArg Fin.val he
    rw [encode_exact _ _ (by omega : p+4<2^w)] at hv
    unfold Outside at hb
    omega
  · exact htb.trans hub

theorem new_runs {w : ℕ} (s : State w) (p next : ℕ) (b : Block)
    (hp : p+8<2^w) (hn : next+1<2^w)
    (h0 : regVal s 0=p) (h18 : regVal s 18=next) (h10 : regVal s 10=blockNo b) :
    ∃ t,Runs code s t 69 ∧
      TerminalAt t.mem p (some ((⟨next,0,0,0⟩ : Entry).bump b)) ∧
      regVal t 18=next+1 ∧ regVal t 20=next ∧
      (∀ a : Word w,Outside a (p+4) 4 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hut,hu18,hu20,huf,hub⟩ := init_runs s p next hp hn h0 h18
  have hu0 := (congrArg Fin.val (run_frame hu (init_preserves 0 (by simp)))).trans h0
  have hu10 := (congrArg Fin.val (run_frame hu (init_preserves 10 (by simp)))).trans h10
  have hf : selected (⟨next,0,0,0⟩ : Entry) b+1<2^w := by cases b <;> change 0+1<2^w <;> omega
  obtain ⟨t,ht,htt,htf,htb⟩ := bump_runs u p ⟨next,0,0,0⟩ b hp hf hu0 hu10 hut
  have hframe (r : Reg) (hr : r=18 ∨ r=20) : regVal t r=regVal u r := by
    have hpr : preserves r CleanRAMTrieBump.code := by
      rcases hr with rfl|rfl <;> simp [CleanRAMTrieBump.code,instructions,block,preserves,preservesInstr]
    exact congrArg Fin.val (run_frame ht hpr)
  refine ⟨t,Runs.seq hu ht,htt,(hframe 18 (by simp)).trans hu18,
    (hframe 20 (by simp)).trans hu20,?_,htb.trans hub⟩
  intro a ha
  have hne : a≠encode w (p+5+blockNo b) := by
    intro he
    have hv := congrArg Fin.val he
    have hb := blockNo_le b
    rw [encode_exact _ _ (by omega : p+5+blockNo b<2^w)] at hv
    unfold Outside at ha
    omega
  exact (htf a hne).trans (huf a ha)

#print axioms new_runs
end AssemblyP1.CleanRAMTrieNewTerminal

