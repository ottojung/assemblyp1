import AssemblyP1.CleanRAMSpillCall

/-! Fixed calling convention for the near controller. Offsets 0--8
are reserved for the evaluator's descriptor; offsets 9--19 save
the live controller registers. The callee supplies a real RAM run. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearCall
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMSpillCall

def controllerRegs : List Reg := [10,11,12,13,14,15,16,17,18,19,23]

def code (body : Code) : Code := call 9 controllerRegs body

theorem regs_valid : ∀ r ∈ controllerRegs, r ≠ 30 ∧ r ≠ 31 := by decide

theorem controller_mem (r : Reg) :
    r ∈ controllerRegs ↔ (10 ≤ r.val ∧ r.val ≤ 19) ∨ r = 23 := by
  fin_cases r <;> decide

theorem near_call_runs {w : ℕ} (s : State w) (spill : ℕ) (body : Code)
    (budget : ℕ) (P : State w → Prop)
    (hb : regVal s 31 = spill) (hf : spill + 20 < 2^w)
    (hbody : ∀ u : State w, Saved s u spill 9 controllerRegs →
      (∀ r, r ≠ 30 → u.get r = s.get r) →
      (∀ a : Word w, a.val < spill+9 ∨ spill+20 ≤ a.val → u.mem a=s.mem a) →
      u.bits=s.bits →
      ∃ v k, Runs body u v k ∧ k ≤ budget ∧ Saved s v spill 9 controllerRegs ∧
        regVal v 31=spill ∧ P v) :
    ∃ t v k, Runs (code body) s t k ∧ P v ∧
      (∀ r : Reg, (10 ≤ r.val ∧ r.val ≤ 19) ∨ r = 23 → t.get r = s.get r) ∧
      (∀ r : Reg, 24 ≤ r.val → r.val ≤ 27 → t.get r = v.get r) ∧
      t.mem=v.mem ∧ t.bits=v.bits ∧ regVal t 31=spill ∧ k ≤ budget+180 := by
  have hfit : spill+9+controllerRegs.length < 2^w := by
    simpa [controllerRegs, Nat.add_assoc] using hf
  obtain ⟨t,v,k,ht,hP,hr,hm,hbits,hother,hbase,hk⟩ :=
    call_runs s spill 9 controllerRegs body hb hfit regs_valid
      (by decide) P budget (by simpa [controllerRegs, Nat.add_assoc] using hbody)
  refine ⟨t,v,k,ht,hP,?_,?_,hm,hbits,hbase,?_⟩
  · intro r h
    have hmem := (controller_mem r).2 h
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hmem
    let j : Fin controllerRegs.length := ⟨i,hi⟩
    have hj := hr j
    change t.get controllerRegs[i] = s.get controllerRegs[i] at hj
    rwa [he] at hj
  · intro r hlo hhi
    apply hother r
    · intro he
      subst r
      contradiction
    · intro hmem
      rcases (controller_mem r).1 hmem with h | h
      · omega
      · subst r
        contradiction
  · simp [controllerRegs] at hk
    omega

#print axioms near_call_runs
end AssemblyP1.CleanRAMNearCall
