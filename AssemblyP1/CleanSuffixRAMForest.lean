import AssemblyP1.CleanSuffixRAMBuild
import AssemblyP1.CleanSuffixLiveIndex

/-! The live suffix forest is read directly from the existing row layout.
Only length and suffix link are needed for the threshold pass. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMForest
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMPlacement CleanRAMRegisterFrame
open CleanSuffixLinkThreshold CleanSuffixRAMWalk CleanSuffixRAMRedirect
open CleanSuffixRAMFinishRead CleanSuffixArrayBuild CleanSuffixLiveIndex
variable {w K : ℕ}

structure ForestAt (s : State w) (base : ℕ) (F : LinkForest K) : Prop where
  lengthAt : ∀ v : Fin K,s.mem (encode w (base+8*v.val))=encode w (F.len v)
  linkAt : ∀ v : Fin K,s.mem (encode w (base+8*v.val+1))=encode w (F.link v).val

theorem from_build {N : ℕ} [NeZero N] (s : State w) (base : ℕ) (b : Build N)
    (hv : Valid b) (hm : MemFrame base b.store s.mem) :
    ForestAt s base (liveForest b hv) := by
  constructor
  · intro v
    exact hm (Fin.castLE hv.1.n_le v) 0 (by decide)
  · intro v
    exact hm (Fin.castLE hv.1.n_le v) 1 (by decide)

theorem frame (s t : State w) (base : ℕ) (F : LinkForest K) (hm : ForestAt s base F)
    (hf : ∀ i<8*K,t.mem (encode w (base+i))=s.mem (encode w (base+i))) :
    ForestAt t base F := by
  constructor
  · intro v
    rw [hf _ (by have := v.isLt; omega)]
    exact hm.lengthAt v
  · intro v
    rw [show base+8*v.val+1=base+(8*v.val+1) by omega,hf _ (by have := v.isLt; omega)]
    exact hm.linkAt v

theorem read_runs (s : State w) (base : ℕ) (F : LinkForest K) (v : Fin K)
    (idx dst : Reg) (off : ℕ) (hoff : off=0 ∨ off=1) (hidx : idx≠5)
    (hf : base+8*K<2^w) (hv : regVal s idx=v.val) (h13 : regVal s 13=base)
    (hm : ForestAt s base F) (hlen : F.len v<2^w) :
    ∃ t,Runs (fieldCode idx dst off) s t 13 ∧
      regVal t dst=(if off=0 then F.len v else (F.link v).val) ∧
      t.mem=s.mem ∧ t.bits=s.bits ∧
      (∀ r : Reg,r≠5 → r≠6 → r≠dst → regVal t r=regVal s r) := by
  have hp := v.isLt
  have h8 : 8<2^w := by omega
  have hmul : v.val*8<2^w := by omega
  have hrow : v.val*8+base<2^w := by omega
  have ho : off<2^w := by omega
  have ha : v.val*8+base+off<2^w := by omega
  have hs : Safe w (fieldSetup idx off) (regVal s) := by
    simp [fieldSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hidx,hv,h13,h8,hmul,hrow,ho,ha]
  obtain ⟨u,hu,hvu,hum,hub⟩ := block_refines (fieldSetup idx off) s hs
  have hu5 : regVal u 5=base+8*v.val+off := by
    rw [hvu]
    simp [fieldSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hidx,hv,h13]
    omega
  let t := (Instr.load dst 5).exec u
  have ht : Runs (fieldCode idx dst off) s t 13 := Runs.seq hu (Runs.prim _ _)
  have hread : regVal t dst=(if off=0 then F.len v else (F.link v).val) := by
    change regVal (u.put dst (u.mem (u.get 5))) dst=_
    rw [at_put_same,get_of_regVal u 5 _ hu5 (by omega),hum]
    rcases hoff with rfl|rfl
    · rw [Nat.add_zero,hm.lengthAt,encode_exact _ _ hlen]
      rfl
    · rw [hm.linkAt,encode_exact _ _ (by have := (F.link v).isLt; omega)]
      rfl
  exact ⟨t,ht,hread,hum,hub,
    fun r h5 h6 hd=>congrArg Fin.val (run_frame ht (field_preserves idx dst r off h5 h6 hd))⟩

#print axioms from_build
#print axioms read_runs
end AssemblyP1.CleanSuffixRAMForest
