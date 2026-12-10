import AssemblyP1.CleanRAMPayloadBuild

/-! Constant-size lookup of the dense payload of one actual arc.
The original second count is also loaded, since the representative
minimum uses the edge's own count, not a substituted count. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMDenseLookup
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMPlacement (get_of_regVal)
open CleanRAMArcLoop CleanObservedGraph CleanGraphPayload
open CleanRAMReachMarks (boolWord)
open CleanRAMPayloadScatter (CellsAt)
open CleanGraphAssignment CleanIndexedOverwrite
variable {w L K : ℕ}

def DenseAt (s : State w) (p : ℕ) (a : Array (Arc L K))
    (observed : Arc L K → ℕ) (flag : Arc L K → Bool) : Prop :=
  ∀ i : Fin a.size,
    s.mem (encode w (p+2*idAt a i))=encode w (observed (arcAt a i)) ∧
    s.mem (encode w (p+2*idAt a i+1))=encode w (boolWord (flag (arcAt a i)))

theorem dense_of_cells (s : State w) (p : ℕ) (a : Array (Arc L K))
    (hid : Function.Injective (idAt a))
    (h : CellsAt s p (collect (capacity a)
      (payloadRecords a (assignment L K a).rep (assignment L K a).flag))) :
    let info := fromAssignment a (assignment L K a).rep (assignment L K a).flag
    DenseAt s p a info.observed info.isRep := by
  dsimp only
  intro i
  have hc := CleanRAMPayloadBuild.cells_at_arc s p a h hid i
  have hi := fromAssignment_at a (assignment L K a).rep (assignment L K a).flag hid i
  rw [hi.1,hi.2]
  exact hc

def arcAddresses : List Arith :=
  [.imm 7 7,.bin .mul 5 25 7,.bin .add 5 16 5,
   .imm 7 2,.bin .add 6 5 7,.imm 7 4,.bin .add 5 5 7]
def arcReads : List Instr := [.load 8 5,.load 10 6]
def payloadAddresses : List Arith :=
  [.imm 7 2,.bin .mul 5 8 7,.bin .add 5 14 5,.imm 7 1,.bin .add 6 5 7]
def payloadReads : List Instr := [.load 9 5,.load 13 6]
def arcCode : Code := .seq (block (arcAddresses.map Arith.instr)) (block arcReads)
def payloadCode : Code := .seq (block (payloadAddresses.map Arith.instr)) (block payloadReads)
def code : Code := .seq arcCode payloadCode

theorem arc_preserves (r : Reg) (h : r∉[(5 : Reg),6,7,8,10]) : preserves r arcCode := by
  simp only [List.mem_cons,not_or] at h
  simp [arcCode,arcAddresses,arcReads,block,preserves,preservesInstr,Arith.instr,
    h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]

theorem payload_preserves (r : Reg) (h : r∉[(5 : Reg),6,7,9,13]) : preserves r payloadCode := by
  simp only [List.mem_cons,not_or] at h
  simp [payloadCode,payloadAddresses,payloadReads,block,preserves,preservesInstr,Arith.instr,
    h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]

theorem code_preserves (r : Reg) (h : r∉[(5 : Reg),6,7,8,9,10,13]) : preserves r code := by
  refine ⟨arc_preserves r ?_,payload_preserves r ?_⟩ <;>
    simp only [List.mem_cons,not_or] at h ⊢ <;> tauto

theorem arc_runs (s : State w) (lo hi arc : ℕ) (a : Array (Arc L K)) (i : Fin a.size)
    (h16 : regVal s 16=arc) (h25 : regVal s 25=i.val)
    (ha : ArcListAt s lo hi arc a.toList) (hf : arc+7*a.size<2^w)
    (hid : idAt a i<2^w) (hsecond : (arcAt a i).entry.second<2^w) :
    ∃ t,Runs arcCode s t 21 ∧ regVal t 8=idAt a i ∧
      regVal t 10=(arcAt a i).entry.second ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hi' := i.isLt
  have hs : Safe w arcAddresses (regVal s) := by
    simp [arcAddresses,Safe,Arith.result,Arith.update,Arith.dst,natEval,h16,h25,
      show 7<2^w by omega,show 2<2^w by omega,show 4<2^w by omega,
      show i.val*7<2^w by omega,show arc+i.val*7<2^w by omega,
      show arc+i.val*7+2<2^w by omega,show arc+i.val*7+4<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines arcAddresses s hs
  have hu5 : regVal u 5=arc+7*i.val+4 := by
    rw [hur]; simp [arcAddresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,h16,h25,Nat.mul_comm]
  have hu6 : regVal u 6=arc+7*i.val+2 := by
    rw [hur]; simp [arcAddresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,h16,h25,Nat.mul_comm]
  let t := execBlock arcReads u
  have ht : Runs (block arcReads) u t 5 := block_runs _ _
  have hfields := CleanRAMPayloadRead.arc_fields s lo hi arc a ha i
  refine ⟨t,Runs.seq hu ht,?_,?_,hum,hub⟩
  · change (u.mem (u.get 5)).val=_
    rw [get_of_regVal u 5 _ hu5 (by omega),hum,hfields.1,encode_exact _ _ hid]
  · change (u.mem (u.get 6)).val=_
    rw [get_of_regVal u 6 _ hu6 (by omega),hum,hfields.2,encode_exact _ _ hsecond]

theorem payload_runs (s : State w) (p : ℕ) (a : Array (Arc L K)) (i : Fin a.size)
    (observed : Arc L K → ℕ) (flag : Arc L K → Bool)
    (h14 : regVal s 14=p) (h8 : regVal s 8=idAt a i)
    (hmem : DenseAt s p a observed flag)
    (hf : p+2*capacity a+1<2^w) (hobs : observed (arcAt a i)<2^w) :
    ∃ t,Runs payloadCode s t 17 ∧ regVal t 9=observed (arcAt a i) ∧
      regVal t 13=boolWord (flag (arcAt a i)) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hid := id_lt_capacity a i
  have hs : Safe w payloadAddresses (regVal s) := by
    simp [payloadAddresses,Safe,Arith.result,Arith.update,Arith.dst,natEval,h14,h8,
      show 2<2^w by omega,show 1<2^w by omega,
      show idAt a i*2<2^w by omega,show p+idAt a i*2<2^w by omega,
      show p+idAt a i*2+1<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines payloadAddresses s hs
  have hu5 : regVal u 5=p+2*idAt a i := by
    rw [hur]; simp [payloadAddresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,h14,h8,Nat.mul_comm]
  have hu6 : regVal u 6=p+2*idAt a i+1 := by
    rw [hur]; simp [payloadAddresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,h14,h8,Nat.mul_comm]
  let t := execBlock payloadReads u
  have ht : Runs (block payloadReads) u t 5 := block_runs _ _
  have hflag : boolWord (flag (arcAt a i))<2^w := by
    have hf' : 1<2^w := by omega
    cases flag (arcAt a i) <;> simp [boolWord,hf']
  refine ⟨t,Runs.seq hu ht,?_,?_,hum,hub⟩
  · change (u.mem (u.get 5)).val=_
    rw [get_of_regVal u 5 _ hu5 (by omega),hum,(hmem i).1,encode_exact _ _ hobs]
  · change (u.mem (u.get 6)).val=_
    rw [get_of_regVal u 6 _ hu6 (by omega),hum,(hmem i).2,encode_exact _ _ hflag]

theorem lookup_runs (s : State w) (lo hi arc p : ℕ) (a : Array (Arc L K)) (i : Fin a.size)
    (observed : Arc L K → ℕ) (flag : Arc L K → Bool)
    (h16 : regVal s 16=arc) (h14 : regVal s 14=p) (h25 : regVal s 25=i.val)
    (ha : ArcListAt s lo hi arc a.toList) (hm : DenseAt s p a observed flag)
    (haFit : arc+7*a.size<2^w) (hpFit : p+2*capacity a+1<2^w)
    (hsecond : (arcAt a i).entry.second<2^w) (hobs : observed (arcAt a i)<2^w) :
    ∃ t,Runs code s t 39 ∧ regVal t 8=idAt a i ∧ regVal t 10=(arcAt a i).entry.second ∧
      regVal t 9=observed (arcAt a i) ∧ regVal t 13=boolWord (flag (arcAt a i)) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hid := id_lt_capacity a i
  obtain ⟨u,hu,hu8,hu10,hum,hub⟩ := arc_runs s lo hi arc a i h16 h25 ha haFit (by omega) hsecond
  have hu14 := (congrArg Fin.val (run_frame hu (arc_preserves 14 (by decide)))).trans h14
  have huMem : DenseAt u p a observed flag := by intro j; rw [hum]; exact hm j
  obtain ⟨t,ht,ht9,ht13,htm,htb⟩ := payload_runs u p a i observed flag hu14 hu8 huMem hpFit hobs
  have ht8 := (congrArg Fin.val (run_frame ht (payload_preserves 8 (by decide)))).trans hu8
  have ht10 := (congrArg Fin.val (run_frame ht (payload_preserves 10 (by decide)))).trans hu10
  exact ⟨t,Runs.seq hu ht,ht8,ht10,ht9,ht13,htm.trans hum,htb.trans hub⟩

#print axioms lookup_runs
end AssemblyP1.CleanRAMDenseLookup
