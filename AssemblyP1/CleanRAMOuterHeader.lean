import AssemblyP1.CleanRAMOuterLayout
import AssemblyP1.CleanRAMInputShift

/-! Fixed low-memory header for the driver. Its address is recoverable
after arbitrary register-clobbering subprograms. All layout addresses
are computed from n and L, not from a witness or unknown genome. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMOuterHeader
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMLargeControlMem CleanRAMSpill CleanRAMOuterLayout
open CleanRAMCopy (Outside)

def setup : List Arith :=
  [.imm 31 0,.bin .add 20 30 31,.bin .mul 5 30 26,
   .imm 6 64,.bin .mul 10 5 6,.imm 6 128,.bin .add 10 10 6,
   .bin .add 12 10 30,.bin .add 12 12 26,.imm 6 64,.bin .add 12 12 6,
   .imm 6 192,.bin .mul 11 5 6,.imm 6 512,.bin .add 11 11 6]
def code : Code :=
  .seq (block (setup.map Arith.instr))
    (.seq (saveCode 1 [20,26,9]) (.seq (saveCode 10 [10,11,12]) (.prim (.mov 30 20))))

structure Header {w : ℕ} (s : State w) (n L t : ℕ) : Prop where
  dims : ValuesAt s 0 1 [n,L,t]
  layout : ValuesAt s 0 10 [descriptor n L,nearBase n L,graphBase n L]

theorem setup_runs {n L : ℕ} (s : State (width n L)) (t : ℕ)
    (h30 : regVal s 30=n) (h26 : regVal s 26=L) (h9 : regVal s 9=t)
    (hL : 2≤L) (hn : 64*L≤n) :
    ∃ u,Runs code s u 85 ∧ Header u n L t ∧
      regVal u 30=n ∧ regVal u 26=L ∧
      (∀ x : Word (width n L), 32≤x.val → u.mem x=s.mem x) ∧ u.bits=s.bits := by
  have hf := limit_fit n L hL hn
  unfold limit nearBase at hf
  have h1 : 0<2^width n L := by omega
  have h2 : n*L<2^width n L := by omega
  have h3 : n≤n*L := by nlinarith
  have h4 : L≤n*L := by nlinarith
  have hsafe : Safe (width n L) setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h30,h26,h1,h2,
      show n<2^width n L by omega,show 64<2^width n L by omega,
      show n*L*64<2^width n L by omega,show 128<2^width n L by omega,
      show n*L*64+128<2^width n L by omega,
      show n*L*64+128+n<2^width n L by omega,
      show n*L*64+128+n+L<2^width n L by omega,
      show n*L*64+128+n+L+64<2^width n L by omega,
      show 192<2^width n L by omega,show n*L*192<2^width n L by omega,
      show 512<2^width n L by omega,show n*L*192+512<2^width n L by omega]
  obtain ⟨a,ha,hv,hm,hb⟩ := block_refines setup s hsafe
  have ha31 : regVal a 31=0 := by rw [hv]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h30,h26]
  have ha20 : regVal a 20=n := by rw [hv]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h30,h26]
  have ha26 : regVal a 26=L := by rw [hv]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h30,h26]
  have ha9 : regVal a 9=t := by rw [hv]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h30,h26,h9]
  have ha10 : regVal a 10=descriptor n L := by rw [hv]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h30,h26,descriptor]; omega
  have ha11 : regVal a 11=nearBase n L := by rw [hv]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h30,h26,nearBase]; omega
  have ha12 : regVal a 12=graphBase n L := by rw [hv]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h30,h26,graphBase,descriptor]; omega
  have hv1 : RegValues a [20,26,9] [n,L,t] := by
    change [regVal a 20,regVal a 26,regVal a 9]=_
    rw [ha20,ha26,ha9]
  obtain ⟨b,hbRun,hbd,hbf,hbb,hbr⟩ :=
    store_runs a 0 1 [20,26,9] [n,L,t] ha31 (by simp; omega) (by decide) hv1
  have hv2 : RegValues b [10,11,12] [descriptor n L,nearBase n L,graphBase n L] := by
    change [regVal b 10,regVal b 11,regVal b 12]=_
    rw [hbr 10 (by decide),hbr 11 (by decide),hbr 12 (by decide),ha10,ha11,ha12]
  obtain ⟨c,hc,hcl,hcf,hcb,hcr⟩ :=
    store_runs b 0 10 [10,11,12] _ ((hbr 31 (by decide)).trans ha31)
      (by simp; omega) (by decide) hv2
  let u := (Instr.mov 30 20).exec c
  have hu30 : regVal u 30=n := (hcr 20 (by decide)).trans ((hbr 20 (by decide)).trans ha20)
  have hu26 : regVal u 26=L := (hcr 26 (by decide)).trans ((hbr 26 (by decide)).trans ha26)
  refine ⟨u,Runs.seq ha (Runs.seq hbRun (Runs.seq hc (Runs.prim _ _))),⟨?_,hcl⟩,
    hu30,hu26,?_,hcb.trans (hbb.trans hb)⟩
  · apply values_frame b u 0 1 _ hbd
    intro j hj
    change c.mem _=b.mem _
    apply hcf
    left
    rw [encode_exact _ _ (by simp at hj; omega)]
    simp at hj
    omega
  · intro x hx
    change c.mem x=s.mem x
    rw [hcf x (Or.inr (by simp; omega)),hbf x (Or.inr (by simp; omega)),hm]

#print axioms setup_runs
end AssemblyP1.CleanRAMOuterHeader
