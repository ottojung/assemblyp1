import AssemblyP1.CleanRAMDenseLookup
import AssemblyP1.CleanRAMFilter
import AssemblyP1.CleanRAMGraphLengthFrame

/-! Actual weighted arc fields, with no high-level count or endpoint
lookup in the machine. Register 17 holds training size, 18 length h.
The resulting registers contain tail (8), head (11), weight (7),
holdout count (9), own training count (10) and representative flag (13).
-/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeWeight
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMDenseLookup CleanRAMArcLoop CleanObservedGraph CleanGraphPayload
open CleanRAMPlacement (get_of_regVal)
open CleanRAMReachMarks (boolWord)
open CleanIntegerArithmetic
variable {w L K : ℕ}

def roundSetup : List Instr := [.mov 0 18,.mov 1 9,.mov 2 17]
def roundCode : Code := .seq (block roundSetup) CleanRAMFilter.roundCode
def addresses : List Arith :=
  [.imm 6 7,.bin .mul 5 25 6,.bin .add 5 16 5,
   .imm 6 3,.bin .add 12 5 6,.imm 6 5,.bin .add 5 5 6,.imm 6 1,.bin .add 6 5 6]
def reads : List Instr := [.load 8 5,.load 11 6,.load 9 12]
def fieldsCode : Code := .seq (block (addresses.map Arith.instr)) (block reads)
def code : Code := .seq CleanRAMDenseLookup.code (.seq roundCode fieldsCode)

theorem round_preserves (r : Reg) (h : r∉[(0 : Reg),1,2,3,4,5,6,7]) : preserves r roundCode := by
  simp only [List.mem_cons,not_or] at h
  simp [roundCode,roundSetup,CleanRAMFilter.roundCode,CleanRAMFilter.rounding,
    block,preserves,preservesInstr,Arith.instr,
    h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1]

theorem fields_preserves (r : Reg) (h : r∉[(5 : Reg),6,8,9,11,12]) :
    preserves r fieldsCode := by
  simp only [List.mem_cons,not_or] at h
  simp [fieldsCode,addresses,reads,block,preserves,preservesInstr,Arith.instr,
    h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1]

theorem code_preserves (r : Reg) (h : 14≤r.val) : preserves r code := by
  have hn (q : Reg) (hq : q.val<14) : r≠q := by intro he; rw [he] at h; omega
  refine ⟨CleanRAMDenseLookup.code_preserves r ?_,round_preserves r ?_,fields_preserves r ?_⟩
  all_goals
    simp [hn 0 (by decide),hn 1 (by decide),hn 2 (by decide),hn 3 (by decide),
      hn 4 (by decide),hn 5 (by decide),hn 6 (by decide),hn 7 (by decide),
      hn 8 (by decide),hn 9 (by decide),hn 10 (by decide),hn 11 (by decide),
      hn 12 (by decide),hn 13 (by decide)]

theorem rounded_runs (s : State w) (h c m : ℕ) (h18 : regVal s 18=h)
    (h9 : regVal s 9=c) (h17 : regVal s 17=m)
    (hw : 2<2^w) (hn : 2*h*c+m<2^w) (hd : 2*m<2^w) :
    ∃ t,Runs roundCode s t 21 ∧ regVal t 7=roundDiv (h*c) m ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let u := execBlock roundSetup s
  have hu : Runs (block roundSetup) s u 7 := block_runs _ _
  obtain ⟨t,ht,h7,hm,hb⟩ := CleanRAMFilter.round_runs u h c m hw hn hd h18 h9 h17
  exact ⟨t,Runs.seq hu ht,h7,hm,hb⟩

theorem arc_fields (s : State w) (lo hi arc : ℕ) (a : Array (Arc L K))
    (ha : ArcListAt s lo hi arc a.toList) (i : Fin a.size) :
    s.mem (encode w (arc+7*i.val+5))=encode w (arcAt a i).tail.val ∧
    s.mem (encode w (arc+7*i.val+6))=encode w (arcAt a i).head.val ∧
    s.mem (encode w (arc+7*i.val+3))=encode w (arcAt a i).entry.third := by
  have h := CleanRAMAdjacencySource.arc_get s lo hi arc a.toList ha i.val (by simp)
  rw [Array.getElem_toList] at h
  obtain ⟨ptr,hlo,hhi,hp,hfirst,hsecond,hthird,hr⟩ := h.1.1
  exact ⟨h.2.1,h.2.2,hthird⟩

theorem fields_runs (s : State w) (lo hi arc : ℕ) (a : Array (Arc L K)) (i : Fin a.size)
    (h16 : regVal s 16=arc) (h25 : regVal s 25=i.val)
    (ha : ArcListAt s lo hi arc a.toList) (hf : arc+7*a.size<2^w)
    (hK : K≤2^w) (hthird : (arcAt a i).entry.third<2^w) :
    ∃ t,Runs fieldsCode s t 27 ∧ regVal t 8=(arcAt a i).tail.val ∧
      regVal t 11=(arcAt a i).head.val ∧ regVal t 9=(arcAt a i).entry.third ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hi' := i.isLt
  have hs : Safe w addresses (regVal s) := by
    simp [addresses,Safe,Arith.result,Arith.update,Arith.dst,natEval,h16,h25,
      show 7<2^w by omega,show 3<2^w by omega,show 5<2^w by omega,show 1<2^w by omega,
      show i.val*7<2^w by omega,show arc+i.val*7<2^w by omega,
      show arc+i.val*7+3<2^w by omega,show arc+i.val*7+5<2^w by omega,
      show arc+i.val*7+5+1<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines addresses s hs
  have hu5 : regVal u 5=arc+7*i.val+5 := by
    rw [hur]; simp [addresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,h16,h25,Nat.mul_comm]
  have hu6 : regVal u 6=arc+7*i.val+6 := by
    rw [hur]; simp [addresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,h16,h25,Nat.mul_comm,Nat.add_assoc]
  have hu12 : regVal u 12=arc+7*i.val+3 := by
    rw [hur]; simp [addresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,h16,h25,Nat.mul_comm]
  let t := execBlock reads u
  have ht : Runs (block reads) u t 7 := block_runs _ _
  obtain ⟨hmt,hmh,hmc⟩ := arc_fields s lo hi arc a ha i
  refine ⟨t,Runs.seq hu ht,?_,?_,?_,hum,hub⟩
  · change (u.mem (u.get 5)).val=_
    rw [get_of_regVal u 5 _ hu5 (by omega),hum,hmt,encode_exact _ _ (Nat.lt_of_lt_of_le (arcAt a i).tail.isLt hK)]
  · change (u.mem (u.get 6)).val=_
    rw [get_of_regVal u 6 _ hu6 (by omega),hum,hmh,encode_exact _ _ (Nat.lt_of_lt_of_le (arcAt a i).head.isLt hK)]
  · change (u.mem (u.get 12)).val=_
    rw [get_of_regVal u 12 _ hu12 (by omega),hum,hmc,encode_exact _ _ hthird]

theorem weight_runs (s : State w) (lo hi arc p h m : ℕ) (a : Array (Arc L K))
    (i : Fin a.size) (observed : Arc L K → ℕ) (flag : Arc L K → Bool)
    (h16 : regVal s 16=arc) (h14 : regVal s 14=p) (h25 : regVal s 25=i.val)
    (h18 : regVal s 18=h) (h17 : regVal s 17=m)
    (ha : ArcListAt s lo hi arc a.toList) (hm : DenseAt s p a observed flag)
    (haFit : arc+7*a.size<2^w) (hpFit : p+2*capacity a+1<2^w)
    (hK : K≤2^w) (hsecond : (arcAt a i).entry.second<2^w)
    (hthird : (arcAt a i).entry.third<2^w) (hobs : observed (arcAt a i)<2^w)
    (hn : 2*h*observed (arcAt a i)+m<2^w) (hd : 2*m<2^w) :
    ∃ t,Runs code s t 89 ∧ regVal t 7=roundDiv (h*observed (arcAt a i)) m ∧
      regVal t 8=(arcAt a i).tail.val ∧ regVal t 11=(arcAt a i).head.val ∧
      regVal t 9=(arcAt a i).entry.third ∧ regVal t 10=(arcAt a i).entry.second ∧
      regVal t 13=boolWord (flag (arcAt a i)) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,_,hu10,hu9,hu13,hum,hub⟩ := lookup_runs s lo hi arc p a i observed flag h16 h14 h25 ha hm
    haFit hpFit hsecond hobs
  have huReg (r : Reg) (hr : r∉[(5 : Reg),6,7,8,9,10,13]) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (CleanRAMDenseLookup.code_preserves r hr))
  have hidx := i.isLt
  obtain ⟨v,hv,hv7,hvm,hvb⟩ := rounded_runs u h _ m ((huReg 18 (by decide)).trans h18) hu9
    ((huReg 17 (by decide)).trans h17) (by omega) hn hd
  have hvReg (r : Reg) (hr : r∉[(0 : Reg),1,2,3,4,5,6,7]) : regVal v r=regVal u r :=
    congrArg Fin.val (run_frame hv (round_preserves r hr))
  have hva := CleanRAMPayloadCapacity.arcs_mem s v lo hi arc a.toList ha (hvm.trans hum)
  obtain ⟨t,ht,ht8,ht11,ht9,htm,htb⟩ := fields_runs v lo hi arc a i
    ((hvReg 16 (by decide)).trans ((huReg 16 (by decide)).trans h16))
    ((hvReg 25 (by decide)).trans ((huReg 25 (by decide)).trans h25)) hva haFit hK hthird
  have htReg (r : Reg) (hr : r∉[(5 : Reg),6,8,9,11,12]) : regVal t r=regVal v r :=
    congrArg Fin.val (run_frame ht (fields_preserves r hr))
  exact ⟨t,Runs.seq hu (Runs.seq hv ht),(htReg 7 (by decide)).trans hv7,ht8,ht11,ht9,
    (htReg 10 (by decide)).trans ((hvReg 10 (by decide)).trans hu10),
    (htReg 13 (by decide)).trans ((hvReg 13 (by decide)).trans hu13),
    htm.trans (hvm.trans hum),htb.trans (hvb.trans hub)⟩

#print axioms weight_runs
end AssemblyP1.CleanRAMLargeWeight
