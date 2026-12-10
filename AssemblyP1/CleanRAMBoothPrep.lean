import AssemblyP1.CleanRAMBoothRead

/-! Compute the word-sized candidate indices and branch flags for
the existing Booth step. All arithmetic is exact, including discarded
alternatives. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMBoothPrep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMBoothRead
variable {w : ℕ}

def prep : List Arith :=
  [.bin .eq 12 10 11,.bin .lt 13 10 11,.bin .add 14 2 5,
   .bin .lt 15 14 3,.bin .lt 16 0 1,.bin .add 17 1 3,.bin .add 18 0 3,
   .bin .add 8 1 14,.bin .add 9 0 14,.bin .lt 19 0 8,.bin .lt 20 1 9,
   .bin .add 21 0 5,.bin .add 22 1 5]

structure Data (s : State w) (G : ℕ) (st : CleanMinRotation.State) (a b : ℕ) : Prop where
  eqFlag : regVal s 12=(if a=b then 1 else 0)
  ltFlag : regVal s 13=(if a<b then 1 else 0)
  k1 : regVal s 14=st.k+1
  shortFlag : regVal s 15=(if st.k+1<G then 1 else 0)
  ijFlag : regVal s 16=(if st.i<st.j then 1 else 0)
  jG : regVal s 17=st.j+G
  iG : regVal s 18=st.i+G
  jk : regVal s 8=st.j+st.k+1
  ik : regVal s 9=st.i+st.k+1
  jkFlag : regVal s 19=(if st.i<st.j+st.k+1 then 1 else 0)
  ikFlag : regVal s 20=(if st.j<st.i+st.k+1 then 1 else 0)
  i1 : regVal s 21=st.i+1
  j1 : regVal s 22=st.j+1

theorem prep_runs (s : State w) (src G a b : ℕ) (st : CleanMinRotation.State)
    (hr : Ready s src G st) (hnd : ¬CleanMinRotation.done (h:=G) st)
    (hw : 4*G+4<2^w) (h10 : regVal s 10=a) (h11 : regVal s 11=b) :
    ∃ t,Runs (block (prep.map Arith.instr)) s t 27 ∧ Ready t src G st ∧ Data t G st a b ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hi : st.i<G := by unfold CleanMinRotation.done at hnd; omega
  have hj : st.j<G := by unfold CleanMinRotation.done at hnd; omega
  have hk : st.k<G := by unfold CleanMinRotation.done at hnd; omega
  have h1 : 1<2^w := by omega
  have h0 : 0<2^w := by omega
  have hk1 : st.k+1<2^w := by omega
  have hi1 : st.i+1<2^w := by omega
  have hj1 : st.j+1<2^w := by omega
  have hIG : st.i+G<2^w := by omega
  have hJG : st.j+G<2^w := by omega
  have hIK : st.i+(st.k+1)<2^w := by omega
  have hJK : st.j+(st.k+1)<2^w := by omega
  have hs : Safe w prep (regVal s) := by
    simp [prep,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.i,hr.j,hr.k,hr.size,hr.one,
      h10,h11,hk1,hi1,hj1,hIG,hJG,hIK,hJK]
    all_goals split_ifs <;> omega
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines prep s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,hm,hb⟩ <;>
    rw [hreg] <;>
    simp [prep,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.i,hr.j,hr.k,hr.size,hr.source,hr.one,hr.zero,h10,h11,Nat.add_assoc]

theorem prep_preserves (r : Reg) (hr : r=7 ∨ 23≤r.val) :
    preserves r (block (prep.map Arith.instr)) := by
  have hn (k : Reg) (hk : 8≤k.val ∧ k.val<23) : r≠k := by
    intro he
    rw [he] at hr
    rcases hr with he|h
    · have hv := congrArg Fin.val he
      omega
    · omega
  simp [prep,block,preserves,preservesInstr,Arith.instr,
    hn 8 (by decide),hn 9 (by decide),hn 12 (by decide),hn 13 (by decide),
    hn 14 (by decide),hn 15 (by decide),hn 16 (by decide),hn 17 (by decide),
    hn 18 (by decide),hn 19 (by decide),hn 20 (by decide),hn 21 (by decide),hn 22 (by decide)]

#print axioms prep_runs
end AssemblyP1.CleanRAMBoothPrep
