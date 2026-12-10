import AssemblyP1.CleanRAMLargeWeight
import AssemblyP1.CleanRAMSpill
import AssemblyP1.CleanBalanceScanRAM
import AssemblyP1.CleanRAMSparseLoop

/-! Fixed-width record emission for the large candidate loop. The three
output arrays are separate (edge triples, holdout pairs, compact
representative pairs), so the existing balance/filter/score programs
can consume them without a conversion or a high-level operation. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeEmit
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMSpill
open CleanRAMPlacement (get_of_regVal)
open CleanRAMCopy (Outside)
open CleanBalanceScanRAM (FlatEdges)
open CleanRAMSparseAccum (FlatMem)
variable {w K : ℕ}

def code (baseReg : Reg) (rs : List Reg) : Code :=
  .seq (.prim (.mov 31 baseReg)) (saveCode 0 rs)

theorem emit_runs (s : State w) (base : ℕ) (baseReg : Reg) (rs : List Reg)
    (hb : regVal s baseReg=base) (hf : base+rs.length<2^w)
    (hr : ∀ r∈rs,r≠30 ∧ r≠31) :
    ∃ t,Runs (code baseReg rs) s t (8*rs.length+3) ∧
      (∀ j : Fin rs.length,t.mem (encode w (base+j.val))=s.get (rs.get j)) ∧
      (∀ a,Outside a base rs.length → t.mem a=s.mem a) ∧ t.bits=s.bits ∧
      (∀ r,r≠30 → r≠31 → t.get r=s.get r) := by
  let u := (Instr.mov 31 baseReg).exec s
  have hu31 : regVal u 31=base := hb
  obtain ⟨t,ht,hcells,hframe,htb,hreg⟩ := save_runs u base 0 rs hu31 (by omega)
    (fun r hm=>(hr r hm).1)
  refine ⟨t,?_,?_,?_,htb,?_⟩
  · simpa [code,show 1+1+(8*rs.length+1)=8*rs.length+3 by omega]
      using Runs.seq (Runs.prim (Instr.mov 31 baseReg) s) ht
  · intro j
    have h := hcells j
    rw [Nat.add_zero] at h
    exact h.trans (get_put_other _ _ _ _ (hr _ (List.get_mem _ _)).2)
  · intro a ha
    exact hframe a (by simpa [Outside] using ha)
  · intro r h30 h31
    exact (hreg r h30).trans (get_put_other _ _ _ _ h31)

theorem saved_word (s : State w) (r : Reg) (x : ℕ) (h : regVal s r=x) :
    s.get r=encode w x := get_of_regVal s r x h (h ▸ (s.get r).isLt)

def tripleCode : Code := code 15 [8,11,7]
def holdoutCode : Code := code 19 [9,7]
def repCode : Code := code 20 [7,10]

theorem triple_runs (s : State w) (base : ℕ) (tail head : Fin K) (weight : ℕ)
    (h15 : regVal s 15=base) (h8 : regVal s 8=tail.val) (h11 : regVal s 11=head.val)
    (h7 : regVal s 7=weight) (hf : base+3<2^w) :
    ∃ t,Runs tripleCode s t 27 ∧ FlatEdges t base [(tail,head,weight)] ∧
      (∀ a,Outside a base 3 → t.mem a=s.mem a) ∧ t.bits=s.bits ∧
      (∀ r,r≠30 → r≠31 → t.get r=s.get r) := by
  obtain ⟨t,ht,hcells,hframe,htb,hreg⟩ :=
    emit_runs s base 15 [8,11,7] h15 (by simpa using hf) (by decide)
  refine ⟨t,ht,⟨?_,?_,?_,trivial⟩,hframe,htb,hreg⟩
  · exact (hcells ⟨0,by decide⟩).trans (saved_word s 8 _ h8)
  · exact (hcells ⟨1,by decide⟩).trans (saved_word s 11 _ h11)
  · exact (hcells ⟨2,by decide⟩).trans (saved_word s 7 _ h7)

theorem pair_runs (s : State w) (base x y : ℕ) (r a b : Reg)
    (hr : regVal s r=base) (ha : regVal s a=x) (hb : regVal s b=y)
    (hne : a≠30 ∧ a≠31 ∧ b≠30 ∧ b≠31) (hf : base+2<2^w) :
    ∃ t,Runs (code r [a,b]) s t 19 ∧ FlatMem t base [(x,y)] ∧
      (∀ p,Outside p base 2 → t.mem p=s.mem p) ∧ t.bits=s.bits ∧
      (∀ q,q≠30 → q≠31 → t.get q=s.get q) := by
  obtain ⟨t,ht,hcells,hframe,htb,hreg⟩ :=
    emit_runs s base r [a,b] hr (by simpa using hf) (by simp; tauto)
  refine ⟨t,ht,?_,hframe,htb,hreg⟩
  intro i hi
  have hz : i=0 := by simp at hi; omega
  subst i
  exact ⟨(hcells ⟨0,by simp⟩).trans (saved_word s a x ha),
    (hcells ⟨1,by simp⟩).trans (saved_word s b y hb)⟩

theorem frame_reg {s t : State w}
    (h : ∀ q,q≠30 → q≠31 → t.get q=s.get q) (r : Reg)
    (hr : r≠30 ∧ r≠31) : regVal t r=regVal s r :=
  congrArg Fin.val (h r hr.1 hr.2)

theorem flat_cons (s : State w) (base : ℕ) (p : ℕ×ℕ) (ps : List (ℕ×ℕ))
    (h0 : FlatMem s base [p]) (ht : FlatMem s (base+2) ps) :
    FlatMem s base (p::ps) := by
  intro i hi
  cases i with
  | zero => exact h0 0 (by simp)
  | succ i =>
    have hh := ht i (by simpa using hi)
    simpa only [List.getElem_cons_succ,Nat.mul_succ,Nat.add_assoc,Nat.add_comm 2] using hh

theorem flat_mem_frame (s t : State w) (base : ℕ) (ps : List (ℕ×ℕ))
    (hm : FlatMem s base ps)
    (hf : ∀ j<2*ps.length,t.mem (encode w (base+j))=s.mem (encode w (base+j))) :
    FlatMem t base ps := by
  intro i hi
  constructor
  · rw [hf (2*i) (by omega)]
    exact (hm i hi).1
  · have h := hf (2*i+1) (by omega)
    rw [←Nat.add_assoc] at h
    rw [h]
    exact (hm i hi).2

theorem edges_mem_frame (s t : State w) (base : ℕ) (xs : List (Fin K×Fin K×ℕ))
    (hm : FlatEdges s base xs)
    (hf : ∀ j<3*xs.length,t.mem (encode w (base+j))=s.mem (encode w (base+j))) :
    FlatEdges t base xs := by
  induction xs generalizing base with
  | nil => trivial
  | cons e es ih =>
    rcases e with ⟨i,j,wt⟩
    have hh0 := hf 0 (by simp)
    have hh1 := hf 1 (by simp; omega)
    have hh2 := hf 2 (by simp; omega)
    refine ⟨by simpa using hh0.trans hm.1,hh1.trans hm.2.1,hh2.trans hm.2.2.1,?_⟩
    apply ih (base+3) hm.2.2.2
    intro q hq
    rw [Nat.add_assoc]
    apply hf
    simp
    omega

#print axioms emit_runs
#print axioms triple_runs
#print axioms pair_runs
end AssemblyP1.CleanRAMLargeEmit
