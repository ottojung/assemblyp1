import AssemblyP1.CleanRAMRotationLoop
import AssemblyP1.CleanRAMInput
import AssemblyP1.CleanRAMReturn
import AssemblyP1.CleanRAMLocalCertificate

/-! Read-only full-length shortcut. The original first read already
occupies the external output region, so success needs no genome copy. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMShortcut
open ResearchQuestions CleanExplicitOutput CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMRegisterFrame CleanRAMNumeric CleanRAMPlacement CleanRAMRotationCanonical
open CleanRAMRotationLoop CleanMinRotation CleanFullEstimator CleanRAMReturn
variable {n L : ℕ}

def setup : List Instr := [.imm 31 0,.mov 28 26]
def initTail : List Arith :=
  [.bin .add 23 17 31,.bin .add 31 26 31,.imm 5 1,.bin .sub 25 30 5,.imm 27 1]
def code : Code := .seq (block setup)
  (.seq CleanRAMBooth.code (.seq (block (initTail.map Arith.instr)) CleanRAMRotationLoop.code))

def allRot (r : Input n L) (hn : 0<n) (hL : 0<L) : Prop :=
  ∀ i : Fin (n-1),PopulationReduction.RotEquiv hL (readAt r ⟨i.val+1,by omega⟩) (readAt r ⟨0,hn⟩)

theorem rotation_loop_preserves (q : Reg) (h : q=26 ∨ q=30) :
    preserves q CleanRAMRotationLoop.code := by
  change preserves q CleanRAMRotationLoop.body
  refine ⟨CleanRAMBooth.booth_preserves q (by rcases h with rfl|rfl <;> decide),?_,?_,?_⟩
  · rcases h with rfl|rfl <;> simp [CleanRAMRotationLoop.prep,block,preserves,preservesInstr]
  · apply CleanRAMRotationLoop.compare_preserves
    rcases h with rfl|rfl <;> decide
  · rcases h with rfl|rfl <;> simp [CleanRAMRotationLoop.advance,block,preserves,preservesInstr,Arith.instr]

open scoped Classical in
theorem shortcut_runs (s : State (width n L)) (r : Input n L)
    (hn : 0<n) (hL : 2≤L) (h30 : regVal s 30=n) (h26 : regVal s 26=L)
    (hin : CleanRAMInput.InputRegion s 0 r) :
    ∃ t k,Runs code s t k ∧ k≤280*n*L+50 ∧
      regVal t 27=(if allRot r hn (by omega) then 1 else 0) ∧
      regVal t 30=n ∧ regVal t 26=L ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨hf,hprod,hnfit,hLfit,h4⟩ := CleanRAMLocalCertificate.input_width n L hL
  have hbig := filter_bound_fit n L hL
  have hw : 4*L+4<2^width n L := by nlinarith
  have hfirst : L<2^width n L := hLfit
  let u := readAt r ⟨0,hn⟩
  let D : DNAGenome := CleanFullLength.readGenome (by omega : 0<L) u
  let a := execBlock setup s
  have haRun : Runs (block setup) s a 5 := block_runs setup s
  have ha31 : regVal a 31=0 := by
    change (encode (width n L) 0).val=0
    exact encode_exact _ _ (by omega)
  have ha28 : regVal a 28=D.len := h26
  have hread : ReadAt a 0 D.sym := by
    have hr := CleanRAMInput.region_read s 0 r hin ⟨0,hn⟩
    intro i
    change s.mem (encode _ (0+i.val))=encode _ (u i).val
    simpa [u] using hr i
  obtain ⟨b,j,hb,hj,hb17,hbm,hbb⟩ := CleanRAMBooth.booth_runs a D 0 ha28 ha31 hw (by change 0+L<2^width n L; omega) hread
  change j≤216*L+28 at hj
  have hbr (q : Reg) (hq : 23≤q.val) : regVal b q=regVal a q :=
    congrArg Fin.val (run_frame hb (CleanRAMBooth.booth_preserves q hq))
  have hb30 : regVal b 30=n := (hbr 30 (by decide)).trans h30
  have hb26 : regVal b 26=L := (hbr 26 (by decide)).trans h26
  have hb28 : regVal b 28=L := (hbr 28 (by decide)).trans ha28
  have hb31 : regVal b 31=0 := (hbr 31 (by decide)).trans ha31
  let amin := boothMin u (by omega : 0<L)
  change regVal b 17=amin at hb17
  have hmin : amin<L := booth_lt _ _
  have hs : Safe (width n L) initTail (regVal b) := by
    simp [initTail,Safe,Arith.result,Arith.update,Arith.dst,natEval,hb17,hb31,hb26,hb30,
      show amin<2^width n L by omega,hLfit,show 1<2^width n L by omega,show n-1<2^width n L by omega]
  obtain ⟨c,hc,hcv,hcm,hcb⟩ := block_refines initTail b hs
  have hcR : Ready c L amin (n-1) true L := by
    constructor <;> rw [hcv] <;>
      simp [initTail,calculate,Arith.result,Arith.update,Arith.dst,natEval,hb17,hb31,hb26,hb28,hb30]
  have hc30 : regVal c 30=n := by rw [hcv]; simp [initTail,calculate,Arith.update,Arith.dst,hb30]
  have hmem : c.mem=s.mem := hcm.trans hbm
  have htail : L+(n-1)*L<2^width n L := by
    have he : n=(n-1)+1 := by omega
    conv at hprod => lhs; rw [he,Nat.add_mul]; simp
    omega
  let tail : Fin (n-1) → DNARead L := fun i=>readAt r ⟨i.val+1,by omega⟩
  obtain ⟨t,k,ht,hk,hflag,htm,htb⟩ := CleanRAMRotationLoop.loop_runs c L (n-1) true u tail
    (by omega) hw htail (by intro i; rw [hmem]; exact hread i)
    (by intro i q; rw [hmem]; have hr := CleanRAMInput.region_read s 0 r hin ⟨i.val+1,by omega⟩ q
        change s.mem (encode _ (0+(i.val+1)*L+q.val))=_ at hr
        rw [Nat.add_mul] at hr; simpa [Nat.add_comm L] using hr) hcR
  have he : (true=true ∧ ∀ i,canonical (by omega : 0<L) u=canonical (by omega : 0<L) (tail i)) ↔
      allRot r hn (by omega) := by
    simp only [true_and,allRot]
    constructor
    · intro h i
      exact (canonical_iff _ _ _).mp (h i).symm
    · intro h i
      exact ((canonical_iff _ _ _).mpr (h i)).symm
  have hk' : k≤246*((n-1)*L)+45*(n-1)+1 := by
    rw [Nat.add_mul,Nat.mul_assoc] at hk
    rw [Nat.mul_comm L (n-1)] at hk
    exact hk
  refine ⟨t,1+5+(1+j+(1+11+k)),Runs.seq haRun (Runs.seq hb (Runs.seq hc ht)),?_,?_,
    (congrArg Fin.val (run_frame ht (rotation_loop_preserves 30 (Or.inr rfl)))).trans hc30,
    (congrArg Fin.val (run_frame ht (rotation_loop_preserves 26 (Or.inl rfl)))).trans hcR.size,htm.trans hmem,
    htb.trans (hcb.trans hbb)⟩
  · have hmul : (n-1)*L+L=n*L := by
      have he : n=(n-1)+1 := by omega
      conv => rhs; rw [he,Nat.add_mul]; simp
    have hnL : n≤n*L := by nlinarith
    have hh : 2*(n-1)≤(n-1)*L := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (n-1) hL
    rw [Nat.mul_assoc]
    omega
  · rw [hflag]
    by_cases h : allRot r hn (by omega : 0<L)
    · rw [ite_eq_left h,ite_eq_left (he.mpr h)]
    · rw [ite_eq_right h,ite_eq_right (fun hh=>h (he.mp hh))]

#print axioms shortcut_runs
end AssemblyP1.CleanRAMShortcut
