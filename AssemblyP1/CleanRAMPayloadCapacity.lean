import AssemblyP1.CleanRAMAssignmentLookup
import AssemblyP1.CleanGraphPayload

/-! Compute the actual maximum present dictionary ID plus one by a
read-only pass over the seven-word graph records. Capacity is not an
oracle or the hypothetical universe size. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMPayloadCapacity
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMArcLoop CleanRAMArcStore CleanObservedGraph CleanGraphPayload
open CleanRAMPlacement (get_of_regVal)
variable {w L K : ℕ}

structure Ready (s : State w) (ptr left cap : ℕ) : Prop where
  ptrReg : regVal s 25=ptr
  countReg : regVal s 26=left
  maxReg : regVal s 27=cap

def addresses : List Arith := [.imm 6 4,.bin .add 5 25 6]
def advance : List Arith :=
  [.imm 6 1,.bin .add 7 7 6,.bin .lt 8 27 7,.bin .sub 26 26 6,
   .imm 6 7,.bin .add 25 25 6]
def body : Code := .seq (block (addresses.map Arith.instr))
  (.seq (.prim (.load 7 5))
    (.seq (block (advance.map Arith.instr)) (.branch 8 (.prim (.mov 27 7)) .skip)))
def loopCode : Code := .loop 26 body

theorem body_runs (s : State w) (ptr left cap id : ℕ)
    (hr : Ready s ptr (left+1) cap)
    (hm : s.mem (encode w (ptr+4))=encode w id)
    (hf : ptr+7<2^w) (hi : id+1<2^w) :
    ∃ t,Runs body s t 24 ∧ Ready t (ptr+7) left (max cap (id+1)) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hsafe : Safe w addresses (regVal s) := by
    simp [addresses,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.ptrReg,
      show 4<2^w by omega,show ptr+4<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines addresses s hsafe
  have hu5 : regVal u 5=ptr+4 := by
    rw [hur]; simp [addresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,hr.ptrReg]
  let v := (Instr.load 7 5).exec u
  have hv7 : regVal v 7=id := by
    change (u.mem (u.get 5)).val=_
    rw [get_of_regVal u 5 _ hu5 (by omega),hum,hm,encode_exact _ _ (by omega)]
  have hv : Ready v ptr (left+1) cap := by
    constructor <;> change regVal u _=_ <;> rw [hur] <;>
      simp [addresses,calculate,Arith.update,Arith.dst,hr.ptrReg,hr.countReg,hr.maxReg]
  have hl : left<2^w := by
    have h := (v.get 26).isLt
    change regVal v 26<2^w at h
    rw [hv.countReg] at h
    omega
  have hsafe' : Safe w advance (regVal v) := by
    by_cases h : cap ≤ id <;>
      simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hv7,hv.ptrReg,
        hv.countReg,hv.maxReg,h,hl,hi,hf,show 1<2^w by omega,show 7<2^w by omega,
        show 0<2^w by omega]
  obtain ⟨z,hz,hzr,hzm,hzb⟩ := block_refines advance v hsafe'
  have hzReady : Ready z (ptr+7) left cap := by
    constructor <;> rw [hzr] <;>
      simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
        hv.ptrReg,hv.countReg,hv.maxReg]
  have hz7 : regVal z 7=id+1 := by
    rw [hzr]; simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hv7]
  have hz8 : regVal z 8=if cap ≤ id then 1 else 0 := by
    rw [hzr]; simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hv7,hv.maxReg]
  by_cases h : cap ≤ id
  · have hg : (z.get 8).val≠0 := by change regVal z 8≠0; rw [hz8,ite_eq_left h]; decide
    let t := (Instr.mov 27 7).exec z
    have ht : Runs (.branch 8 (.prim (.mov 27 7)) .skip) z t 2 :=
      Runs.yes hg (Runs.prim _ _)
    refine ⟨t,Runs.seq hu (Runs.seq (Runs.prim _ _) (Runs.seq hz ht)),⟨?_,?_,?_⟩,
      hzm.trans hum,hzb.trans hub⟩
    · exact hzReady.ptrReg
    · exact hzReady.countReg
    · change regVal z 7=_
      rw [hz7,Nat.max_eq_right (by omega)]
  · have hg : (z.get 8).val=0 := by change regVal z 8=0; rw [hz8,ite_eq_right h]
    have ht : Runs (.branch 8 (.prim (.mov 27 7)) .skip) z z 2 :=
      Runs.no hg (Runs.skip _)
    refine ⟨z,Runs.seq hu (Runs.seq (Runs.prim _ _) (Runs.seq hz ht)),⟨hzReady.ptrReg,hzReady.countReg,?_⟩,
      hzm.trans hum,hzb.trans hub⟩
    rw [hzReady.maxReg,Nat.max_eq_left (by omega)]

theorem arcs_mem (s t : State w) (lo hi ptr : ℕ) (es : List (Arc L K))
    (ha : ArcListAt s lo hi ptr es) (hm : t.mem=s.mem) : ArcListAt t lo hi ptr es := by
  induction es generalizing ptr with
  | nil => trivial
  | cons e es ih =>
    exact ⟨arc_frame s t lo hi ptr e ha.1 (fun _ _=>congrFun hm _) (fun _ _ _=>congrFun hm _),
      ih (ptr+7) ha.2⟩

theorem loop_runs (s : State w) (lo hi ptr cap : ℕ) (es : List (Arc L K))
    (hr : Ready s ptr es.length cap) (ha : ArcListAt s lo hi ptr es)
    (hf : ptr+7*es.length<2^w) (hid : ∀ e∈es,e.entry.id+1<2^w) :
    ∃ t k,Runs loopCode s t k ∧ k≤25*es.length+1 ∧
      Ready t (ptr+7*es.length) 0 ((es.map (fun e=>e.entry.id+1)).foldl max cap) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  induction es generalizing s ptr cap with
  | nil => exact ⟨s,1,Runs.done hr.countReg,by simp,by simpa using hr,rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨u,hu,hur,hum,hub⟩ := body_runs s ptr es.length cap e.entry.id hr ha.1.1.2
      (by simp at hf; omega) (hid e (by simp))
    obtain ⟨t,k,ht,hk,htr,htm,htb⟩ := ih u (ptr+7) (max cap (e.entry.id+1)) hur
      (arcs_mem s u lo hi (ptr+7) es ha.2 hum) (by simp at hf; omega)
      (fun p hp=>hid p (by simp [hp]))
    have hg : (s.get 26).val≠0 := by change regVal s 26≠0; rw [hr.countReg]; simp
    refine ⟨t,1+24+k,Runs.more hg hu ht,?_,?_,htm.trans hum,htb.trans hub⟩
    · simp only [List.length_cons]; omega
    · convert htr using 1 <;> simp only [List.length_cons,List.map_cons,List.foldl_cons,Nat.mul_succ]; omega

def setup : List Instr := [.mov 25 16,.mov 26 28,.imm 27 0]
def code : Code := .seq (block setup) loopCode

theorem capacity_runs (s : State w) (lo hi arc : ℕ) (a : Array (Arc L K))
    (h16 : regVal s 16=arc) (h28 : regVal s 28=a.size)
    (ha : ArcListAt s lo hi arc a.toList)
    (hf : arc+7*a.size<2^w) (hid : ∀ e∈a.toList,e.entry.id+1<2^w) :
    ∃ t k,Runs code s t k ∧ k≤25*a.size+9 ∧ regVal t 27=capacity a ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let u := execBlock setup s
  have hu : Runs (block setup) s u 7 := block_runs _ _
  have hur : Ready u arc a.toList.length 0 := by
    constructor
    · exact h16
    · change regVal s 28=a.toList.length
      simpa using h28
    · change (encode w 0).val=0
      exact encode_exact _ _ (by omega)
  have ha' : ArcListAt u lo hi arc a.toList := arcs_mem s u lo hi arc a.toList ha rfl
  obtain ⟨t,k,ht,hk,htr,htm,htb⟩ := loop_runs u lo hi arc 0 a.toList hur ha' (by simpa using hf) hid
  refine ⟨t,1+7+k,Runs.seq hu ht,?_,htr.maxReg,htm,htb⟩
  simp at hk
  omega

theorem capacity_preserves (r : Reg) (h : r∉[(5 : Reg),6,7,8,25,26,27]) : preserves r code := by
  simp only [List.mem_cons,not_or] at h
  simp [code,setup,loopCode,body,addresses,advance,block,preserves,preservesInstr,Arith.instr,
    h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2]

#print axioms capacity_runs
end AssemblyP1.CleanRAMPayloadCapacity
