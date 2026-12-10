import AssemblyP1.CleanRAMBoothLoop

/-! Complete minimum rotation from the raw genome and its size.
The 3G fuel is calculated by the program; the returned index is exactly
the source Booth minimum. No scratch-memory initialization is assumed. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMBooth
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMBoothRead CleanRAMPlacement
open ResearchQuestions
variable {w : ℕ}

def setup : List Arith :=
  [.imm 0 0,.imm 1 1,.imm 2 0,.imm 5 1,.imm 6 0,
   .bin .add 3 28 6,.bin .add 4 31 6,.imm 8 3,.bin .mul 7 3 8]
def minSetup : List Arith := [.bin .lt 12 0 1]
def minCode : Code := .seq (block (minSetup.map Arith.instr))
  (.branch 12 (.prim (.mov 17 0)) (.prim (.mov 17 1)))
def code : Code := .seq (block (setup.map Arith.instr))
  (.seq CleanRAMBoothLoop.code minCode)

theorem setup_runs (s : State w) (src G : ℕ)
    (h28 : regVal s 28=G) (h31 : regVal s 31=src)
    (hw : 4*G+4<2^w) (hf : src+G<2^w) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 19 ∧
      Ready t src G CleanMinRotation.init ∧ regVal t 7=3*G ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h0 : 0<2^w := by omega
  have h1 : 1<2^w := by omega
  have h3 : 3<2^w := by omega
  have hG : G<2^w := by omega
  have hsrc : src<2^w := by omega
  have hmul : G*3<2^w := by omega
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h28,h31,h0,h1,h3,hG,hsrc,hmul]
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines setup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,hm,hb⟩ <;> rw [hreg] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h28,h31,CleanMinRotation.init]; omega

theorem min_runs (s : State w) (src G : ℕ) (st : CleanMinRotation.State)
    (hr : Ready s src G st) (hw : 1<2^w) :
    ∃ t,Runs minCode s t 6 ∧ regVal t 17=min st.i st.j ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hs : Safe w minSetup (regVal s) := by
    simp [minSetup,Safe,Arith.result,natEval,hr.i,hr.j]
    split_ifs <;> omega
  obtain ⟨u,hu,hreg,hum,hub⟩ := block_refines minSetup s hs
  have hu12 : regVal u 12=(if st.i<st.j then 1 else 0) := by
    rw [hreg]
    simp [minSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hr.i,hr.j]
  have hu0 : regVal u 0=st.i := by rw [hreg]; simp [minSetup,calculate,Arith.update,Arith.dst,hr.i]
  have hu1 : regVal u 1=st.j := by rw [hreg]; simp [minSetup,calculate,Arith.update,Arith.dst,hr.j]
  by_cases hij : st.i<st.j
  · let t := (Instr.mov 17 0).exec u
    have ht17 : regVal t 17=st.i := by
      change regVal (u.put 17 (u.get 0)) 17=_
      rw [at_put_same]
      exact hu0
    have hgo : (u.get 12).val≠0 := by change regVal u 12≠0; simp [hu12,hij]
    exact ⟨t,Runs.seq hu (Runs.yes hgo (Runs.prim _ _)),by rw [min_eq_left hij.le]; exact ht17,hum,hub⟩
  · let t := (Instr.mov 17 1).exec u
    have ht17 : regVal t 17=st.j := by
      change regVal (u.put 17 (u.get 1)) 17=_
      rw [at_put_same]
      exact hu1
    have hgo : (u.get 12).val=0 := by change regVal u 12=0; simp [hu12,hij]
    exact ⟨t,Runs.seq hu (Runs.no hgo (Runs.prim _ _)),by rw [min_eq_right (by omega)]; exact ht17,hum,hub⟩

theorem booth_runs (s : State w) (D : DNAGenome) (src : ℕ)
    (h28 : regVal s 28=D.len) (h31 : regVal s 31=src)
    (hw : 4*D.len+4<2^w) (hf : src+D.len<2^w) (hm : ReadAt s src D.sym) :
    ∃ t k,Runs code s t k ∧ k≤216*D.len+28 ∧
      regVal t 17=CleanMinRotation.boothMin D.sym D.len_pos ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,hu7,hum,hub⟩ := setup_runs s src D.len h28 h31 hw hf
  obtain ⟨v,j,hv,hj,hvr,_,hvm,hvb⟩ := CleanRAMBoothLoop.loop_runs u D src (3*D.len) CleanMinRotation.init
    hur hu7 hf hw (by intro i; rw [hum]; exact hm i)
  obtain ⟨t,ht,ht17,htm,htb⟩ := min_runs v src D.len _ hvr (by omega)
  exact ⟨t,1+19+(1+j+6),Runs.seq hu (Runs.seq hv ht),by omega,ht17,
    htm.trans (hvm.trans hum),htb.trans (hvb.trans hub)⟩

theorem booth_preserves (r : Reg) (hr : 23≤r.val) : preserves r code := by
  have hn (k : Reg) (hk : k.val<23) : r≠k := by intro he; rw [he] at hr; omega
  refine ⟨?_,CleanRAMBoothLoop.preserves_high r hr,?_⟩
  · simp [setup,block,preserves,preservesInstr,Arith.instr,
      hn 0 (by decide),hn 1 (by decide),hn 2 (by decide),hn 3 (by decide),
      hn 4 (by decide),hn 5 (by decide),hn 6 (by decide),hn 7 (by decide),hn 8 (by decide)]
  · simp [minCode,minSetup,block,preserves,preservesInstr,Arith.instr,
      hn 12 (by decide),hn 17 (by decide)]

#print axioms booth_runs
end AssemblyP1.CleanRAMBooth
