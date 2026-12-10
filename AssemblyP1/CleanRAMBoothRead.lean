import AssemblyP1.CleanRAMJunctionReps
import AssemblyP1.CleanMinRotation

/-! The two circular DNA reads in a Booth step. The source indexed
access is refined to modular word arithmetic and two actual loads. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMBoothRead
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open ResearchQuestions SourceFaithfulIs
variable {w : ℕ}

structure Ready (s : State w) (src G : ℕ) (st : CleanMinRotation.State) : Prop where
  i : regVal s 0=st.i
  j : regVal s 1=st.j
  k : regVal s 2=st.k
  size : regVal s 3=G
  source : regVal s 4=src
  one : regVal s 5=1
  zero : regVal s 6=0

theorem frame (s t : State w) (src G : ℕ) (st : CleanMinRotation.State) (hr : Ready s src G st)
    (hf : ∀ r : Reg,r.val≤6 → regVal t r=regVal s r) : Ready t src G st :=
  ⟨(hf 0 (by decide)).trans hr.i,(hf 1 (by decide)).trans hr.j,(hf 2 (by decide)).trans hr.k,
    (hf 3 (by decide)).trans hr.size,(hf 4 (by decide)).trans hr.source,
    (hf 5 (by decide)).trans hr.one,(hf 6 (by decide)).trans hr.zero⟩

def addresses : List Arith :=
  [.bin .add 8 0 2,.bin .mod 8 8 3,.bin .add 8 4 8,
   .bin .add 9 1 2,.bin .mod 9 9 3,.bin .add 9 4 9]
def reads : List Instr := [.load 10 8,.load 11 9]
def code : Code := .seq (block (addresses.map Arith.instr)) (block reads)

theorem addresses_runs (s : State w) (src G : ℕ) (st : CleanMinRotation.State)
    (hr : Ready s src G st) (hg : 0<G)
    (hnd : ¬CleanMinRotation.done (h:=G) st)
    (hf : src+G<2^w) (hw : 2*G<2^w) :
    ∃ t,Runs (block (addresses.map Arith.instr)) s t 13 ∧
      regVal t 8=src+(st.i+st.k)%G ∧ regVal t 9=src+(st.j+st.k)%G ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hi : st.i<G := by unfold CleanMinRotation.done at hnd; omega
  have hj : st.j<G := by unfold CleanMinRotation.done at hnd; omega
  have hk : st.k<G := by unfold CleanMinRotation.done at hnd; omega
  have hisum : st.i+st.k<2^w := by omega
  have hjsum : st.j+st.k<2^w := by omega
  have him := Nat.mod_lt (st.i+st.k) hg
  have hjm := Nat.mod_lt (st.j+st.k) hg
  have hiw : (st.i+st.k)%G<2^w := by omega
  have hjw : (st.j+st.k)%G<2^w := by omega
  have hia : src+(st.i+st.k)%G<2^w := by omega
  have hja : src+(st.j+st.k)%G<2^w := by omega
  have hs : Safe w addresses (regVal s) := by
    simp [addresses,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.i,hr.j,hr.k,hr.size,hr.source,hisum,hjsum,hiw,hjw,hia,hja]
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines addresses s hs
  refine ⟨t,ht,?_,?_,hm,hb⟩ <;> rw [hreg] <;>
    simp [addresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,hr.i,hr.j,hr.k,hr.size,hr.source]

theorem read_runs (s : State w) (D : DNAGenome) (src : ℕ) (st : CleanMinRotation.State)
    (hr : Ready s src D.len st) (hnd : ¬CleanMinRotation.done (h:=D.len) st)
    (hf : src+D.len<2^w) (hw : 4*D.len+4<2^w)
    (hm : ReadAt s src D.sym) :
    ∃ t,Runs code s t 19 ∧ Ready t src D.len st ∧
      regVal t 10=(CleanMinRotation.get D.sym D.len_pos st.i st.k).val ∧
      regVal t 11=(CleanMinRotation.get D.sym D.len_pos st.j st.k).val ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu8,hu9,hum,hub⟩ := addresses_runs s src D.len st hr D.len_pos hnd hf (by omega)
  let i : Fin D.len := ⟨(st.i+st.k)%D.len,Nat.mod_lt _ D.len_pos⟩
  let j : Fin D.len := ⟨(st.j+st.k)%D.len,Nat.mod_lt _ D.len_pos⟩
  let z := (Instr.load 10 8).exec u
  let t := (Instr.load 11 9).exec z
  have hi : src+i.val<2^w := by have := i.isLt; omega
  have hj : src+j.val<2^w := by have := j.isLt; omega
  have hz10 : regVal z 10=(D.sym i).val := by
    change regVal (u.put 10 (u.mem (u.get 8))) 10=_
    rw [at_put_same,get_of_regVal u 8 _ hu8 hi,hum,hm i,encode_exact _ _ (by have := (D.sym i).isLt; omega)]
  have hz9 : regVal z 9=src+j.val := by
    change regVal (u.put 10 (u.mem (u.get 8))) 9=_
    rw [at_put_other _ _ _ _ (by decide)]
    exact hu9
  have ht11 : regVal t 11=(D.sym j).val := by
    change regVal (z.put 11 (z.mem (z.get 9))) 11=_
    rw [at_put_same,get_of_regVal z 9 _ hz9 hj,show z.mem=u.mem from rfl,hum,hm j,
      encode_exact _ _ (by have := (D.sym j).isLt; omega)]
  have ht10 : regVal t 10=(D.sym i).val := by
    change regVal (z.put 11 (z.mem (z.get 9))) 10=_
    rw [at_put_other _ _ _ _ (by decide)]
    exact hz10
  have hrun : Runs code s t 19 := Runs.seq hu (block_runs reads u)
  have hp (r : Reg) (hr : r.val≤6) : preserves r code := by
    have hn (k : Reg) (hk : 6<k.val) : r≠k := by intro he; rw [he] at hr; omega
    simp [code,addresses,reads,block,preserves,preservesInstr,Arith.instr,
      hn 8 (by decide),hn 9 (by decide),hn 10 (by decide),hn 11 (by decide)]
  exact ⟨t,hrun,frame s t src D.len st hr (fun r h=>congrArg Fin.val (run_frame hrun (hp r h))),
    ht10,ht11,hum,hub⟩

theorem read_preserves (r : Reg) (h8 : r≠8) (h9 : r≠9) (h10 : r≠10) (h11 : r≠11) : preserves r code := by
  simp [code,addresses,reads,block,preserves,preservesInstr,Arith.instr,h8,h9,h10,h11]

#print axioms read_runs
end AssemblyP1.CleanRAMBoothRead
