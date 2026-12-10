import AssemblyP1.CleanRAMReachCheckEnd

/-! Scan the original arc endpoints after traversal, exactly as
CleanDenseConnectivity.connected does. The flag is accumulated without
short circuiting, with the same Boolean result and linear bound. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMReachCheckLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMReachLayout CleanRAMReachMarks CleanRAMReachCheckEnd
open CleanRAMReachNeighborRead
open CleanDenseReachability (seen)
variable {w K E : ℕ}

structure Ready (s : State w) (base ptr left : ℕ) (ok : Bool) : Prop where
  markReg : regVal s 17=base
  ptrReg : regVal s 27=ptr
  countReg : regVal s 26=left
  flag : regVal s 29=boolWord ok

def PairsAt (s : State w) (ptr : ℕ) : List (Fin K×Fin K) → Prop
  | [] => True
  | p::ps => s.mem (encode w (ptr+5))=encode w p.1.val ∧
    s.mem (encode w (ptr+6))=encode w p.2.val ∧ PairsAt s (ptr+7) ps

def good (st : CleanDenseReachability.State K) (p : Fin K×Fin K) : Bool :=
  seen st p.1 && seen st p.2

def advance : List Arith := [.imm 6 7,.bin .add 27 27 6,.imm 6 1,.bin .sub 26 26 6]
def body : Code := .seq (CleanRAMReachCheckEnd.code 5)
  (.seq (CleanRAMReachCheckEnd.code 6) (block (advance.map Arith.instr)))
def code : Code := .loop 26 CleanRAMReachCheckLoop.body

theorem advance_runs (s : State w) (base ptr left : ℕ) (ok : Bool)
    (hr : Ready s base ptr (left+1) ok) (hf : ptr+7<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 9 ∧
      Ready t base (ptr+7) left ok ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hl : left<2^w := by
    have h := (s.get 26).isLt
    change regVal s 26<2^w at h
    rw [hr.countReg] at h
    omega
  have hs : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.ptrReg,hr.countReg,hf,hl,
      show 7<2^w by omega,show 1<2^w by omega]
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines advance s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hreg] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.ptrReg,hr.countReg,hr.markReg,hr.flag]

theorem body_runs (s : State w) (base ptr left : ℕ) (p : Fin K×Fin K)
    (st : CleanDenseReachability.State K) (ok : Bool)
    (hr : Ready s base ptr (left+1) ok) (hM : MarksAt s base st)
    (h5 : s.mem (encode w (ptr+5))=encode w p.1.val)
    (h6 : s.mem (encode w (ptr+6))=encode w p.2.val)
    (hf : ptr+7<2^w) (hb : base+K+1<2^w) :
    ∃ t,Runs body s t 41 ∧ Ready t base (ptr+7) left (ok && good st p) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu29,hum,hub⟩ := check_runs s ptr base 5 p.1 st ok
    hr.ptrReg hr.markReg hr.flag h5 hM (by decide) hf hb
  have hreg (r : Reg) (h : r≠7 ∧ r≠23 ∧ r≠22 ∧ r≠29) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (check_preserves 5 r h))
  have huM : MarksAt u base st := by
    intro v; rw [hum]; exact hM v
  obtain ⟨v,hv,hv29,hvm,hvb⟩ := check_runs u ptr base 6 p.2 st (ok && seen st p.1)
    ((hreg 27 (by decide)).trans hr.ptrReg) ((hreg 17 (by decide)).trans hr.markReg) hu29
    (by rw [hum]; exact h6) huM (by decide) hf hb
  have hvreg (r : Reg) (h : r≠7 ∧ r≠23 ∧ r≠22 ∧ r≠29) : regVal v r=regVal s r :=
    (congrArg Fin.val (run_frame hv (check_preserves 6 r h))).trans (hreg r h)
  have hvr : Ready v base ptr (left+1) (ok && good st p) :=
    ⟨(hvreg 17 (by decide)).trans hr.markReg,(hvreg 27 (by decide)).trans hr.ptrReg,
      (hvreg 26 (by decide)).trans hr.countReg,by simpa only [good,Bool.and_assoc] using hv29⟩
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs v base ptr left (ok && good st p) hvr hf
  exact ⟨t,Runs.seq hu (Runs.seq hv ht),htr,htm.trans (hvm.trans hum),htb.trans (hvb.trans hub)⟩

theorem pairs_frame (s t : State w) (ptr : ℕ) (ps : List (Fin K×Fin K))
    (h : PairsAt s ptr ps) (he : t.mem=s.mem) : PairsAt t ptr ps := by
  induction ps generalizing ptr with
  | nil => trivial
  | cons p ps ih => exact ⟨he.symm ▸ h.1,he.symm ▸ h.2.1,ih (ptr+7) h.2.2⟩

theorem loop_runs (s : State w) (base ptr : ℕ) (ps : List (Fin K×Fin K))
    (st : CleanDenseReachability.State K) (ok : Bool)
    (hr : Ready s base ptr ps.length ok) (hM : MarksAt s base st)
    (hp : PairsAt s ptr ps) (hf : ptr+7*ps.length<2^w) (hb : base+K+1<2^w) :
    ∃ t k,Runs code s t k ∧ k≤42*ps.length+1 ∧
      Ready t base (ptr+7*ps.length) 0 (ok && ps.all (good st)) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  induction ps generalizing s ptr ok with
  | nil => exact ⟨s,1,Runs.done hr.countReg,by simp,by simpa using hr,rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨u,hu,hur,hum,hub⟩ := body_runs s base ptr ps.length p st ok hr hM hp.1 hp.2.1
      (by simp only [List.length_cons] at hf; omega) hb
    obtain ⟨t,k,ht,hk,htr,htm,htb⟩ := ih u (ptr+7) (ok && good st p) hur
      (by intro v; rw [hum]; exact hM v) (pairs_frame s u _ ps hp.2.2 hum)
      (by simp only [List.length_cons] at hf; omega)
    have hg : (s.get 26).val≠0 := by change regVal s 26≠0; rw [hr.countReg]; simp
    refine ⟨t,1+41+k,Runs.more hg hu ht,?_,?_,htm.trans hum,htb.trans hub⟩
    · simp only [List.length_cons]; omega
    · constructor
      · exact htr.markReg
      · rw [htr.ptrReg]; simp only [List.length_cons]; omega
      · exact htr.countReg
      · simpa only [List.all_cons,Bool.and_assoc] using htr.flag

theorem pairs_of_get (s : State w) (ptr : ℕ) (ps : List (Fin K×Fin K))
    (h : ∀ j (hj : j< ps.length),
      s.mem (encode w (ptr+7*j+5))=encode w ps[j].1.val ∧
      s.mem (encode w (ptr+7*j+6))=encode w ps[j].2.val) : PairsAt s ptr ps := by
  induction ps generalizing ptr with
  | nil => trivial
  | cons p ps ih =>
    have hh := h 0 (by simp)
    change s.mem (encode w (ptr+7*0+5))=encode w p.1.val ∧
      s.mem (encode w (ptr+7*0+6))=encode w p.2.val at hh
    refine ⟨by simpa using hh.1,by simpa using hh.2,?_⟩
    apply ih
    intro j hj
    have hh' := h (j+1) (by simpa using hj)
    change s.mem (encode w (ptr+7*(j+1)+5))=encode w ps[j].1.val ∧
      s.mem (encode w (ptr+7*(j+1)+6))=encode w ps[j].2.val at hh'
    simpa only [Nat.mul_succ,Nat.add_assoc,Nat.add_comm 7] using hh'

theorem pairs_of_ends (s : State w) (arc : ℕ) (tail head : Fin E → Fin K)
    (h5 : EndpointsAt s arc 5 tail) (h6 : EndpointsAt s arc 6 head) :
    PairsAt s arc ((List.finRange E).map fun i=>(tail i,head i)) := by
  apply pairs_of_get
  intro j hj
  have hJ : j< E := by simpa using hj
  simp only [List.getElem_map,List.getElem_finRange]
  exact ⟨h5 ⟨j,hJ⟩,h6 ⟨j,hJ⟩⟩

#print axioms loop_runs
end AssemblyP1.CleanRAMReachCheckLoop
