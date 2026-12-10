import AssemblyP1.CleanSuffixRAMCircularSetup

/-! Circular genome to the node and edge class IDs, including explicit
materialization of the circular text and calculation of scratch addresses. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMCircularIndex
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement CleanRAMCopy
open CleanSuffixRAMCircularSetup CleanSuffixRAMIndexSetup
open CleanSuffixArrayBuild CleanSuffixLiveIndex CleanCircularMatcher
open CleanSuffixRAMBuildLoop (WordsAt)
open CleanRAMRepresentativePairs (IDsAt)
open ResearchQuestions SourceFaithfulIs
variable {w : ℕ}

def code : Code := .seq (block (copySetup.map Arith.instr))
  (.seq CleanRAMCircularText.code (.seq (block (indexSetup.map Arith.instr)) CleanSuffixRAMIndex.code))

theorem copy_frame (r : Reg) (hr : r=21 ∨ r=22 ∨ r=23 ∨ r=31) :
    preserves r (block (copySetup.map Arith.instr)) ∧ preserves r CleanRAMCircularText.code := by
  rcases hr with rfl|rfl|rfl|rfl <;>
    simp [copySetup,CleanRAMCircularText.code,CleanRAMCircularText.again,
      CleanRAMCopy.code,CleanRAMCopy.body,bodyInstrs,block,preserves,preservesInstr,Arith.instr]

set_option maxHeartbeats 2000000 in
theorem circular_index_runs (s : State w) (D : DNAGenome) (src dst L : ℕ)
    (hL : 1≤L) (hG : L≤D.len)
    (h20 : regVal s 20=src) (h21 : regVal s 21=dst)
    (h22 : regVal s 22=D.len) (h23 : regVal s 23=L)
    (hsep : src+D.len≤dst)
    (hf : endAddr (dst+(D.len+L-1)+8*(2*(D.len+L-1)+1))
      (D.len+L-1) (2*(D.len+L-1)+1) D.len<2^w)
    (hD : ReadAt s src D.sym) :
    let xs := circularText D L
    let : NeZero (2*xs.length+1) := ⟨by omega⟩
    let b := build xs
    let hb := (build_valid xs).1
    let pref := dst+xs.length+8*(2*xs.length+1)
    ∃ t k,Runs code s t k ∧ k≤1159*xs.length+515 ∧
      regVal t 15=b.live ∧ regVal t 20=D.len ∧ regVal t 23=L ∧
      regVal t 25=endAddr pref xs.length b.live D.len ∧ regVal t 31=regVal s 31 ∧
      (∀ j, j<xs.length → t.mem (encode w (dst+j))=encode w (xs[j]!.val)) ∧
      IDsAt t (nodeOut pref xs.length b.live) (List.ofFn (fun r : Fin D.len=>(positions b hb (L-1) D.len r).val)) ∧
      IDsAt t (edgeOut pref xs.length b.live D.len) (List.ofFn (fun r : Fin D.len=>(positions b hb L D.len r).val)) ∧
      (∀ x, Outside x dst (endAddr pref xs.length b.live D.len-dst) → t.mem x=s.mem x) ∧
      t.bits=s.bits := by
  dsimp only
  let xs := circularText D L
  let : NeZero (2*xs.length+1) := ⟨by omega⟩
  let M := D.len+L-1
  have hlen : xs.length=M := circularText_len D L
  let pref := dst+M+8*(2*M+1)
  have hspace : dst+M+8*(2*M+1)+2*(M+1)+3*(2*M+1)+2*D.len<2^w := by
    simp only [endAddr,edgeOut,nodeOut,edges,nodes,next,heads] at hf
    dsimp [M]; omega
  obtain ⟨u,hu,hur,hu5,hu8,hum,hub⟩ := copy_setup_runs s src dst D.len L h20 h21 h22 h23 (by omega)
  obtain ⟨v,hv,hvt,hvf,hvb⟩ := CleanRAMCircularText.circular_text_runs u D L src dst hL hG hur hu5 hu8
    (by omega) (by omega) (Or.inl hsep) (by intro i; rw [hum]; exact hD i)
  have hkeep (r : Reg) (hr : r=21 ∨ r=22 ∨ r=23 ∨ r=31) : regVal v r=regVal s r :=
    (congrArg Fin.val (run_frame hv (copy_frame r hr).2)).trans
      (congrArg Fin.val (run_frame hu (copy_frame r hr).1))
  obtain ⟨z,hz,hzr,hz28,hz29,hzm,hzb⟩ := index_setup_runs v dst D.len L
    ((hkeep 21 (by simp)).trans h21) ((hkeep 22 (by simp)).trans h22)
    ((hkeep 23 (by simp)).trans h23) hL hf
  have hwords : WordsAt Fin.val z dst xs := by
    intro i a hi
    have ⟨hil,he⟩ := List.getElem?_eq_some_iff.mp hi
    rw [hzm,hvt i hil,getElem!_pos xs i hil,he]
  have hzr' : CleanSuffixRAMInit.Input z (dst+xs.length) dst
      (dst+xs.length+8*(2*xs.length+1)) xs.length := by rw [hlen]; exact hzr
  obtain ⟨t,k,ht,hk,ht15,ht20,ht23,ht25,ht31,htn,hte,htf,htb⟩ := CleanSuffixRAMIndex.index_runs z
    (dst+xs.length) dst (dst+xs.length+8*(2*xs.length+1)) L D.len xs
    hzr' hz28 hz29 (by rw [hlen]; omega) (by omega) (by omega)
    (by rw [hlen]; exact hf) hwords
  have hK := (build_valid xs).1.1.n_le
  refine ⟨t,1+15+(1+(12*M+9)+(1+31+k)),Runs.seq hu (Runs.seq hv (Runs.seq hz ht)),?_,ht15,ht20,ht23,ht25,?_,?_,htn,hte,?_,?_⟩
  · change _ ≤ 1159*xs.length+515
    omega
  · exact ht31.trans ((congrArg Fin.val (run_frame hz (by simp [indexSetup,block,preserves,preservesInstr,Arith.instr]))).trans (hkeep 31 (by simp)))
  · intro i hi
    change i<xs.length at hi
    have hi' : dst+i<2^w := by omega
    rw [htf _ (by
      unfold CleanSuffixRAMRedirect.Region CleanSuffixRAMWalk.rowStride
      rw [encode_exact _ _ hi']; omega)
      (by unfold Outside; rw [encode_exact _ _ hi']; omega),hzm]
    exact hvt i hi
  · intro x hx
    change Outside x dst (endAddr (dst+xs.length+8*(2*xs.length+1)) xs.length (build xs).live D.len-dst) at hx
    have hh : x.val<dst ∨ endAddr (dst+xs.length+8*(2*xs.length+1)) xs.length (build xs).live D.len≤x.val := by
      unfold Outside at hx
      simp only [endAddr,edgeOut,nodeOut,edges,nodes,next,heads] at hx ⊢
      omega
    rw [htf x (by unfold CleanSuffixRAMRedirect.Region CleanSuffixRAMWalk.rowStride; simp only [endAddr,edgeOut,nodeOut,edges,nodes,next,heads] at hh; omega)
      (by unfold Outside; simp only [endAddr,edgeOut,nodeOut,edges,nodes,next,heads] at hh ⊢; omega),
      hzm,hvf x (by unfold Outside; simp only [endAddr,edgeOut,nodeOut,edges,nodes,next,heads] at hh; omega),hum]
  · exact htb.trans (hzb.trans (hvb.trans hub))

#print axioms circular_index_runs
end AssemblyP1.CleanSuffixRAMCircularIndex
