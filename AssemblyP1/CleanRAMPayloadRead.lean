import AssemblyP1.CleanRAMAssignmentLookup
import AssemblyP1.CleanGraphPayload

/-! Retrieve the source payload record of one graph arc. The actual
assignment lookup supplies the representative index and flag; both
dictionary ID and representative observation count are loaded from the
seven-word arc array. No string lookup or source function is a RAM step. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMPayloadRead
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMGraphAssignment (ViewAt)
open CleanRAMChainMemory (Idx)
open CleanRAMArcLoop CleanRAMArcStore CleanRAMAdjacencySource
open CleanRAMPlacement (get_of_regVal)
open CleanRAMReachMarks (boolWord)
open CleanObservedGraph CleanGraphPayload CleanArrayPropagation CleanGraphAssignment
variable {w L K : ℕ}

def addresses : List Arith :=
  [.imm 7 7,.bin .mul 5 25 7,.bin .add 5 16 5,
   .bin .mul 6 22 7,.bin .add 6 16 6,.imm 7 4,.bin .add 5 5 7,
   .imm 7 2,.bin .add 6 6 7]
def reads : List Instr := [.load 8 5,.load 9 6]
def fieldsCode : Code := .seq (block (addresses.map Arith.instr)) (block reads)
def code : Code := .seq CleanRAMAssignmentLookup.code fieldsCode

theorem lookup_preserves (r : Reg) (h : r∉[(5 : Reg),6,7,13,22]) :
    preserves r CleanRAMAssignmentLookup.code := by
  simp only [List.mem_cons,not_or] at h
  simp [CleanRAMAssignmentLookup.code,CleanRAMAssignmentLookup.seeded,
    CleanRAMAssignmentLookup.addresses,CleanRAMAssignmentLookup.reads,
    CleanRAMAssignmentLookup.decodeRep,CleanRAMAssignmentLookup.fallback,
    block,preserves,preservesInstr,Arith.instr,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]

theorem fields_preserves (r : Reg) (h : r∉[(5 : Reg),6,7,8,9]) :
    preserves r fieldsCode := by
  simp only [List.mem_cons,not_or] at h
  simp [fieldsCode,addresses,reads,block,preserves,preservesInstr,Arith.instr,
    h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]

theorem read_preserves (r : Reg) (h : r∉[(5 : Reg),6,7,8,9,13,22]) :
    preserves r code := by
  refine ⟨lookup_preserves r ?_,fields_preserves r ?_⟩ <;>
    simp only [List.mem_cons,not_or] at h ⊢ <;> tauto

theorem arc_fields (s : State w) (lo hi arc : ℕ) (a : Array (Arc L K))
    (ha : ArcListAt s lo hi arc a.toList) (i : Idx a) :
    s.mem (encode w (arc+7*i.val+4))=encode w (idAt a i) ∧
    s.mem (encode w (arc+7*i.val+2))=encode w (arcAt a i).entry.second := by
  have h := arc_get s lo hi arc a.toList ha i.val (by simp)
  rw [Array.getElem_toList] at h
  obtain ⟨p,hlo,hhi,hp,hfirst,hsecond,hthird,hr⟩ := h.1.1
  exact ⟨h.1.2,hsecond⟩

theorem fields_runs (s : State w) (lo hi arc : ℕ) (a : Array (Arc L K))
    (i j : Idx a) (h16 : regVal s 16=arc) (h25 : regVal s 25=i.val)
    (h22 : regVal s 22=j.val) (ha : ArcListAt s lo hi arc a.toList)
    (hf : arc+7*a.size<2^w) (hid : idAt a i<2^w)
    (hobs : (arcAt a j).entry.second<2^w) :
    ∃ t,Runs fieldsCode s t 25 ∧ regVal t 8=idAt a i ∧
      regVal t 9=(arcAt a j).entry.second ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hi' := i.isLt
  have hj := j.isLt
  have hsafe : Safe w addresses (regVal s) := by
    simp [addresses,Safe,Arith.result,Arith.update,Arith.dst,natEval,h16,h25,h22,
      show 7<2^w by omega,show 4<2^w by omega,show 2<2^w by omega,
      show i.val*7<2^w by omega,show j.val*7<2^w by omega,
      show arc+i.val*7<2^w by omega,show arc+j.val*7<2^w by omega,
      show arc+i.val*7+4<2^w by omega,show arc+j.val*7+2<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines addresses s hsafe
  have hu5 : regVal u 5=arc+7*i.val+4 := by
    rw [hur]; simp [addresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,h16,h25,h22,Nat.mul_comm]
  have hu6 : regVal u 6=arc+7*j.val+2 := by
    rw [hur]; simp [addresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,h16,h25,h22,Nat.mul_comm]
  let t := execBlock reads u
  have ht : Runs (block reads) u t 5 := block_runs _ _
  refine ⟨t,Runs.seq hu ht,?_,?_,hum,hub⟩
  · change (u.mem (u.get 5)).val=_
    rw [get_of_regVal u 5 _ hu5 (by omega),hum,(arc_fields s lo hi arc a ha i).1,encode_exact _ _ hid]
  · change (u.mem (u.get 6)).val=_
    rw [get_of_regVal u 6 _ hu6 (by omega),hum,(arc_fields s lo hi arc a ha j).2,encode_exact _ _ hobs]

theorem read_runs (s : State w) (lo hi arc base dst : ℕ)
    (a : Array (Arc L K)) (hne : 0<a.size) (i : Idx a)
    (h16 : regVal s 16=arc) (h25 : regVal s 25=i.val)
    (ha : ArcListAt s lo hi arc a.toList) (hv : ViewAt s base dst a hne)
    (hsep : base+2*a.size≤dst) (hf : dst+a.size+1<2^w)
    (hArc : arc+7*a.size<2^w)
    (hid : idAt a i<2^w) (hobs : ∀ j : Idx a,(arcAt a j).entry.second<2^w) :
    let asn := assignment L K a
    ∃ t k,Runs code s t k ∧ k≤49 ∧ regVal t 8=idAt a i ∧
      regVal t 9=(arcAt a (asn.rep i)).entry.second ∧
      regVal t 13=boolWord (asn.flag i) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  dsimp only
  let asn := assignment L K a
  obtain ⟨u,j,hu,hj,hu22,hu13,hum,hub⟩ :=
    CleanRAMAssignmentLookup.lookup_runs s base dst a hne i hv h25 hsep hf
  have hu16 : regVal u 16=arc :=
    (congrArg Fin.val (run_frame hu (lookup_preserves 16 (by decide)))).trans h16
  have hu25 : regVal u 25=i.val :=
    (congrArg Fin.val (run_frame hu (lookup_preserves 25 (by decide)))).trans h25
  have hua := CleanRAMFallback.arcs_mem' s u lo hi arc a.toList ha hum
  obtain ⟨t,ht,ht8,ht9,htm,htb⟩ := fields_runs u lo hi arc a i (asn.rep i)
    hu16 hu25 hu22 hua hArc hid (hobs _)
  have ht13 := (congrArg Fin.val (run_frame ht (fields_preserves 13 (by decide)))).trans hu13
  exact ⟨t,1+j+25,Runs.seq hu ht,by omega,ht8,ht9,ht13,htm.trans hum,htb.trans hub⟩

#print axioms read_runs
end AssemblyP1.CleanRAMPayloadRead
