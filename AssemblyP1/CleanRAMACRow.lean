import AssemblyP1.CleanRAMACTransitionStore

/-! Complete fixed AC row construction: four statically enumerated
alphabet letters, no input-dependent code generation. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMACRow
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanRAMRegisterFrame CleanACBuild CleanRAMACRowRead
open CleanRAMACFail (HeaderAt)
open CleanRAMACTransition (ChildAt)
open CleanRAMACTransitionStore

def letterCode (a : Letter) : Code :=
  .seq (.prim (.imm 7 (1+a.val))) CleanRAMACTransitionStore.code
def allCode : Code :=
  .seq (letterCode 0) (.seq (letterCode 1) (.seq (letterCode 2) (letterCode 3)))
def initCode : Code := .seq CleanRAMACFailStore.code (.prim (.load 10 3))
def code : Code := .seq initCode allCode

def RowFields {w : ℕ} (s : State w) (row : ℕ) (r : Row) (k : ℕ) : Prop :=
  ∀ off : Fin 5,off.val≤k → s.mem (encode w (row+off.val))=encode w (field r off)

def OutsideRow {w : ℕ} (s t : State w) (row : ℕ) : Prop :=
  ∀ x : Word w,x.val<row ∨ row+5≤x.val → t.mem x=s.mem x

structure Ready {w : ℕ} (s : State w) (raw base i f : ℕ) : Prop where
  rawReg : regVal s 0=raw
  baseReg : regVal s 1=base
  indexReg : regVal s 2=i
  outReg : regVal s 3=base+5*i
  stride : regVal s 8=5
  failReg : regVal s 10=f

theorem outside_trans {w : ℕ} {s t u : State w} {row : ℕ}
    (h : OutsideRow s t row) (h' : OutsideRow t u row) : OutsideRow s u row :=
  fun x hx => (h' x hx).trans (h x hx)

theorem prefix_frame {w : ℕ} {s t : State w} {base : ℕ} {rs : Array Row}
    (hp : PrefixAt s base rs) (hf : OutsideRow s t (base+5*rs.size))
    (hw : base+5*rs.size<2^w) : PrefixAt t base rs := by
  intro j off
  have hj := j.isLt
  have ho := off.isLt
  rw [hf _ (by left; rw [encode_exact _ _ (by omega)]; omega)]
  exact hp j off

theorem child_frame {w : ℕ} {s t : State w} {raw row : ℕ} {node : Node}
    (hc : ChildAt s raw node) (hf : OutsideRow s t row)
    (hw : raw+6<2^w) (hd : raw+6≤row ∨ row+5≤raw) :
    ChildAt t raw node := by
  intro a
  have ha := a.isLt
  rw [hf _ (by rw [encode_exact _ _ (by omega)]; omega)]
  exact hc a

theorem letter_preserves (r : Reg) (hr : r∈[(0 : Reg),1,2,3,8,10,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
    (a : Letter) : preserves r (letterCode a) := by
  have h : r≠7 ∧ r≠4 ∧ r≠5 ∧ r≠6 ∧ r≠11 ∧ r≠12 ∧ r≠13 := by
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact ⟨h.1,code_preserves r h.2⟩

theorem letter_runs {w N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label)
    (s : State w) (raw base i : ℕ) (a : Letter) (hi : i<N)
    (hp : PrefixAt s base (buildRows nodes i)) (hc : ChildAt s raw (nodes i))
    (hfields : RowFields s (base+5*i) (rowFor nodes (buildRows nodes i) i) a.val)
    (hspace : base+5*N<2^w) (hraw : raw+6<2^w)
    (hd : raw+6≤base+5*i ∨ base+5*i+5≤raw)
    (hr : Ready s raw base i (failFor nodes (buildRows nodes i) i)) :
    ∃ t k,Runs (letterCode a) s t k ∧ k≤29 ∧
      Ready t raw base i (failFor nodes (buildRows nodes i) i) ∧
      PrefixAt t base (buildRows nodes i) ∧ ChildAt t raw (nodes i) ∧
      RowFields t (base+5*i) (rowFor nodes (buildRows nodes i) i) (a.val+1) ∧
      OutsideRow s t (base+5*i) ∧ t.bits=s.bits := by
  let u := (Instr.imm 7 (1+a.val)).exec s
  have ha := a.isLt
  have hu7 : regVal u 7=1+a.val := by simp [u,Instr.exec,encode_exact _ _ (by omega : 1+a.val<2^w)]
  obtain ⟨t,k,ht,hk,htv,htf,htb⟩ :=
    transition_store_runs hT u raw base i a hi hp hc hspace hraw
      (by simpa [u,Instr.exec,at_put_other] using hr.rawReg)
      (by simpa [u,Instr.exec,at_put_other] using hr.baseReg)
      (by simpa [u,Instr.exec,at_put_other] using hr.indexReg)
      (by simpa [u,Instr.exec,at_put_other] using hr.outReg)
      hu7 (by simpa [u,Instr.exec,at_put_other] using hr.stride)
      (by simpa [u,Instr.exec,at_put_other] using hr.failReg)
  have hrun : Runs (letterCode a) s t (1+1+k) := Runs.seq (Runs.prim _ _) ht
  have hreg (r : Reg) (hm : r∈[(0 : Reg),1,2,3,8,10,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]) :
      regVal t r=regVal s r := congrArg Fin.val (run_frame hrun (letter_preserves r hm a))
  have hframe : OutsideRow s t (base+5*i) := by
    intro x hx
    apply htf
    intro he
    have hv := congrArg Fin.val he
    rw [encode_exact _ _ (by omega)] at hv
    omega
  have hp' : PrefixAt t base (buildRows nodes i) := by
    apply prefix_frame hp
    · rw [buildRows_size]; exact hframe
    · rw [buildRows_size]; omega
  have hc' := child_frame hc hframe hraw hd
  refine ⟨t,_,hrun,by omega,⟨(hreg 0 (by decide)).trans hr.rawReg,
    (hreg 1 (by decide)).trans hr.baseReg,(hreg 2 (by decide)).trans hr.indexReg,
    (hreg 3 (by decide)).trans hr.outReg,(hreg 8 (by decide)).trans hr.stride,
    (hreg 10 (by decide)).trans hr.failReg⟩,hp',hc',?_,hframe,htb⟩
  intro off hoff
  have ho := off.isLt
  by_cases he : off.val=1+a.val
  · have he' : off=⟨1+a.val,by omega⟩ := Fin.ext he
    rw [he',field_go]
    exact htv
  · have hne : encode w (base+5*i+off.val)≠encode w (base+5*i+(1+a.val)) := by
      intro hx
      have hv := congrArg Fin.val hx
      rw [encode_exact _ _ (by omega),encode_exact _ _ (by omega)] at hv
      omega
    rw [htf _ hne]
    exact hfields off (by omega)

theorem all_runs {w N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label)
    (s : State w) (raw base i : ℕ) (hi : i<N)
    (hp : PrefixAt s base (buildRows nodes i)) (hc : ChildAt s raw (nodes i))
    (hfields : RowFields s (base+5*i) (rowFor nodes (buildRows nodes i) i) 0)
    (hspace : base+5*N<2^w) (hraw : raw+6<2^w)
    (hd : raw+6≤base+5*i ∨ base+5*i+5≤raw)
    (hr : Ready s raw base i (failFor nodes (buildRows nodes i) i)) :
    ∃ t k,Runs allCode s t k ∧ k≤119 ∧
      PrefixAt t base (buildRows nodes i) ∧
      RowFields t (base+5*i) (rowFor nodes (buildRows nodes i) i) 4 ∧
      OutsideRow s t (base+5*i) ∧ t.bits=s.bits := by
  obtain ⟨u,k0,hu,hk0,hur,hup,huc,huf,hux,hub⟩ :=
    letter_runs hT s raw base i 0 hi hp hc hfields hspace hraw hd hr
  obtain ⟨v,k1,hv,hk1,hvr,hvp,hvc,hvf,hvx,hvb⟩ :=
    letter_runs hT u raw base i 1 hi hup huc huf hspace hraw hd hur
  obtain ⟨j,k2,hj,hk2,hjr,hjp,hjc,hjf,hjx,hjb⟩ :=
    letter_runs hT v raw base i 2 hi hvp hvc hvf hspace hraw hd hvr
  obtain ⟨t,k3,ht,hk3,_,htp,_,htf,htx,htb⟩ :=
    letter_runs hT j raw base i 3 hi hjp hjc hjf hspace hraw hd hjr
  refine ⟨t,_,Runs.seq hu (Runs.seq hv (Runs.seq hj ht)),by omega,htp,htf,
    outside_trans (outside_trans (outside_trans hux hvx) hjx) htx,
    htb.trans (hjb.trans (hvb.trans hub))⟩

theorem push_prefix {w : ℕ} (s : State w) (base : ℕ) (rows : Array Row) (r : Row)
    (hp : PrefixAt s base rows) (hf : RowFields s (base+5*rows.size) r 4) :
    PrefixAt s base (rows.push r) := by
  intro j off
  have hj : j.val<rows.size+1 := by simpa using j.isLt
  by_cases h : j.val<rows.size
  · have h' := hp ⟨j.val,h⟩ off
    change s.mem (encode w (base+5*j.val+off.val))=encode w (field (rows.push r)[j.val] off)
    rw [Array.getElem_push_lt h]
    exact h'
  · have he : j.val=rows.size := by omega
    have h' := hf off (by have := off.isLt; omega)
    have hv : (rows.push r)[j]=r := by
      change (rows.push r)[j.val]=r
      rw [Array.getElem_push]
      simp [h]
    rw [hv,he]
    exact h'

#print axioms all_runs
#print axioms push_prefix
end AssemblyP1.CleanRAMACRow

