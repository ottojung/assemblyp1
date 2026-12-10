import AssemblyP1.CleanRAMRegisterFrame
import AssemblyP1.CleanRAMDecode

/-! Fixed controller-register spill and restore. Register 31 is the base
of an explicitly reserved memory region, 30 is address scratch. The
register list is chosen when constructing the fixed code, never at runtime.
The caller must establish that the callee preserves the spill region. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMSpill
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame

def addr (i : ℕ) : List Instr := [.imm 30 i,.bin .add 30 31 30]
def saveCell (i : ℕ) (r : Reg) : List Instr := addr i ++ [.store 30 r]
def restoreCell (i : ℕ) (r : Reg) : List Instr := addr i ++ [.load r 30]

def saveCode : ℕ → List Reg → Code
  | _,[] => .skip
  | i,r::rs => .seq (block (saveCell i r)) (saveCode (i+1) rs)
def restoreCode : ℕ → List Reg → Code
  | _,[] => .skip
  | i,r::rs => .seq (block (restoreCell i r)) (restoreCode (i+1) rs)

theorem addr_values {w : ℕ} (s : State w) (base i : ℕ)
    (hb : regVal s 31=base) (hf : base+i<2^w) :
    let t := execBlock (addr i) s
    t.get 30=encode w (base+i) ∧ t.mem=s.mem ∧ t.bits=s.bits ∧
      ∀ r,r≠30 → t.get r=s.get r := by
  let a := (Instr.imm 30 i).exec s
  let t := (Instr.bin .add 30 31 30).exec a
  have ha31 : regVal a 31=base := by simpa [a,Instr.exec,at_put_other] using hb
  have ha30 : regVal a 30=i := by simp [a,Instr.exec,encode_exact _ _ (show i<2^w by omega)]
  have ht30 : regVal t 30=base+i := by
    change (CleanRAMArithmetic.add (a.get 31) (a.get 30)).val=_
    rw [add_exact _ _ (by change regVal a 31+regVal a 30<2^w; rw [ha31,ha30]; exact hf)]
    change regVal a 31+regVal a 30=_
    rw [ha31,ha30]
  refine ⟨Fin.ext (ht30.trans (encode_exact _ _ hf).symm),rfl,rfl,?_⟩
  intro r hr
  change t.get r=s.get r
  rw [show t.get r=a.get r from get_put_other _ _ _ _ hr,
    show a.get r=s.get r from get_put_other _ _ _ _ hr]

theorem save_cell {w : ℕ} (s : State w) (base i : ℕ) (r : Reg)
    (hb : regVal s 31=base) (hf : base+i<2^w) (hr : r≠30) :
    ∃ t,Runs (block (saveCell i r)) s t 7 ∧
      t.mem=Function.update s.mem (encode w (base+i)) (s.get r) ∧
      t.bits=s.bits ∧ ∀ q,q≠30 → t.get q=s.get q := by
  let a := execBlock (addr i) s
  let t := (Instr.store 30 r).exec a
  obtain ⟨ha,hm,hbits,hreg⟩ := addr_values s base i hb hf
  have hrun : Runs (block (saveCell i r)) s t 7 := by
    exact block_runs (saveCell i r) s
  refine ⟨t,hrun,?_,hbits,hreg⟩
  change Function.update a.mem (a.get 30) (a.get r)=_
  rw [ha,hm,hreg r hr]

theorem restore_cell {w : ℕ} (s : State w) (base i : ℕ) (r : Reg)
    (hb : regVal s 31=base) (hf : base+i<2^w) :
    ∃ t,Runs (block (restoreCell i r)) s t 7 ∧
      t.get r=s.mem (encode w (base+i)) ∧ t.mem=s.mem ∧
      t.bits=s.bits ∧ ∀ q,q≠30 → q≠r → t.get q=s.get q := by
  let a := execBlock (addr i) s
  let t := (Instr.load r 30).exec a
  obtain ⟨ha,hm,hbits,hreg⟩ := addr_values s base i hb hf
  have hrun : Runs (block (restoreCell i r)) s t 7 := by
    exact block_runs (restoreCell i r) s
  refine ⟨t,hrun,?_,hm,hbits,?_⟩
  · change (a.put r (a.mem (a.get 30))).get r=_
    rw [get_put_same,ha,hm]
  · intro q hq hqr
    exact (get_put_other _ _ _ _ hqr).trans (hreg q hq)

/-- Every saved register has its own addressed cell; all other cells
remain unchanged. Includes the cost of dispatches for the fixed code. -/
theorem save_runs {w : ℕ} (s : State w) (base i : ℕ) (rs : List Reg)
    (hb : regVal s 31=base) (hf : base+i+rs.length<2^w)
    (hregs : ∀ r∈rs,r≠30) :
    ∃ t,Runs (saveCode i rs) s t (8*rs.length+1) ∧
      (∀ j : Fin rs.length,t.mem (encode w (base+i+j.val))=s.get (rs.get j)) ∧
      (∀ a : Word w,a.val<base+i ∨ base+i+rs.length≤a.val → t.mem a=s.mem a) ∧
      t.bits=s.bits ∧ (∀ r,r≠30 → t.get r=s.get r) := by
  induction rs generalizing s i with
  | nil => exact ⟨s,Runs.skip s,fun j=>Fin.elim0 j,fun _ _=>rfl,rfl,fun _ _=>rfl⟩
  | cons r rs ih =>
    obtain ⟨u,hu,hm,hub,hur⟩ := save_cell s base i r hb (by omega) (hregs r List.mem_cons_self)
    have hb' : regVal u 31=base := (congrArg Fin.val (hur 31 (by decide))).trans hb
    obtain ⟨t,ht,hcells,hframe,htb,htr⟩ := ih u (i+1) hb' (by simp at hf; omega)
      (fun q hq=>hregs q (List.mem_cons_of_mem _ hq))
    refine ⟨t,?_,?_,?_,htb.trans hub,fun q hq=>(htr q hq).trans (hur q hq)⟩
    · have hr := Runs.seq hu ht
      simpa [saveCode,show ∀ k : ℕ,1+7+(8*k+1)=8*(k+1)+1 by omega] using hr
    · intro j
      refine Fin.cases ?_ (fun k=>?_) j
      · simp only [Fin.val_zero,Nat.add_zero,List.get_cons_zero]
        rw [hframe _ (Or.inl (by rw [encode_exact _ _ (by omega)]; omega)),hm,Function.update_self]
      · have he : base+(i+1)+k.val=base+i+(k.val+1) := by omega
        have hh := hcells k
        rw [he] at hh
        exact hh.trans (hur (rs.get k) (hregs _ (List.mem_cons_of_mem _ (List.get_mem _ _))))
    · intro a ha
      have hout : a.val<base+(i+1) ∨ base+(i+1)+rs.length≤a.val := by simp at ha; omega
      rw [hframe _ hout,hm,Function.update_of_ne]
      intro he
      have hv := congrArg Fin.val he
      rw [encode_exact _ _ (by omega)] at hv
      simp at ha
      omega

/-- Restore is read-only. Distinct destination registers ensure that a
later restore does not overwrite an earlier restored value. -/
theorem restore_runs {w : ℕ} (s : State w) (base i : ℕ) (rs : List Reg)
    (hb : regVal s 31=base) (hf : base+i+rs.length<2^w)
    (hregs : ∀ r∈rs,r≠30 ∧ r≠31) (hn : rs.Nodup) :
    ∃ t,Runs (restoreCode i rs) s t (8*rs.length+1) ∧
      (∀ j : Fin rs.length,t.get (rs.get j)=s.mem (encode w (base+i+j.val))) ∧
      t.mem=s.mem ∧ t.bits=s.bits ∧
      (∀ r,r≠30 → r∉rs → t.get r=s.get r) := by
  induction rs generalizing s i with
  | nil => exact ⟨s,Runs.skip s,fun j=>Fin.elim0 j,rfl,rfl,fun _ _ _=>rfl⟩
  | cons r rs ih =>
    have hr := hregs r List.mem_cons_self
    obtain ⟨u,hu,hval,hum,hub,hur⟩ := restore_cell s base i r hb (by omega)
    have hb' : regVal u 31=base := (congrArg Fin.val (hur 31 (by decide) hr.2.symm)).trans hb
    obtain ⟨t,ht,hcells,htm,htb,htr⟩ := ih u (i+1) hb' (by simp at hf; omega)
      (fun q hq=>hregs q (List.mem_cons_of_mem _ hq)) (List.nodup_cons.mp hn).2
    refine ⟨t,?_,?_,htm.trans hum,htb.trans hub,?_⟩
    · have hrun := Runs.seq hu ht
      simpa [restoreCode,show ∀ k : ℕ,1+7+(8*k+1)=8*(k+1)+1 by omega] using hrun
    · intro j
      refine Fin.cases ?_ (fun k=>?_) j
      · simp only [Fin.val_zero,Nat.add_zero,List.get_cons_zero]
        exact (htr r hr.1 (List.nodup_cons.mp hn).1).trans hval
      · have he : base+(i+1)+k.val=base+i+(k.val+1) := by omega
        have hh := hcells k
        rw [hum,he] at hh
        exact hh
    · intro q hq hnot
      have hne : q≠r := by intro he; subst q; exact hnot List.mem_cons_self
      exact (htr q hq (fun he=>hnot (List.mem_cons_of_mem _ he))).trans (hur q hq hne)

#print axioms save_runs
#print axioms restore_runs
end AssemblyP1.CleanRAMSpill
