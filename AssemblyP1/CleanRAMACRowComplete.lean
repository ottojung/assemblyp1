import AssemblyP1.CleanRAMACRow

/-! Complete row construction, including its failure computation,
and the push of the row onto the represented prefix. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMACRowComplete
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanRAMRegisterFrame CleanACBuild CleanRAMACRowRead CleanRAMACRow
open CleanRAMACFail (HeaderAt)
open CleanRAMACTransition (ChildAt)

theorem init_preserves (r : Reg) (hr : r≠4 ∧ r≠5 ∧ r≠6 ∧ r≠7 ∧ r≠10) :
    preserves r initCode := by
  exact ⟨⟨CleanRAMACFailStore.fail_preserves r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1,trivial⟩,hr.2.2.2.2⟩

theorem init_runs {w N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label)
    (s : State w) (raw base i : ℕ) (hi : i<N)
    (hp : PrefixAt s base (buildRows nodes i)) (hh : HeaderAt s raw (nodes i))
    (hc : ChildAt s raw (nodes i)) (hspace : base+5*N<2^w)
    (hraw : raw+6<2^w) (hw : 5<2^w)
    (hd : raw+6≤base+5*i ∨ base+5*i+5≤raw)
    (h0 : regVal s 0=raw) (h1 : regVal s 1=base) (h2 : regVal s 2=i)
    (h3 : regVal s 3=base+5*i) (h8 : regVal s 8=5) :
    ∃ t k,Runs initCode s t k ∧ k≤45 ∧
      Ready t raw base i (failFor nodes (buildRows nodes i) i) ∧
      PrefixAt t base (buildRows nodes i) ∧ ChildAt t raw (nodes i) ∧
      RowFields t (base+5*i) (rowFor nodes (buildRows nodes i) i) 0 ∧
      OutsideRow s t (base+5*i) ∧ t.bits=s.bits := by
  obtain ⟨u,k,hu,hk,huf,hup,hframe,hub⟩ :=
    CleanRAMACFailStore.fail_store_runs hT s raw base i hi hp hspace (by omega) hw hh h0 h1 h2 h3 h8
  let t := (Instr.load 10 3).exec u
  have hrun : Runs initCode s t (1+k+1) := Runs.seq hu (Runs.prim _ _)
  have hreg (r : Reg) (hr : r≠4 ∧ r≠5 ∧ r≠6 ∧ r≠7 ∧ r≠10) :
      regVal t r=regVal s r := congrArg Fin.val (run_frame hrun (init_preserves r hr))
  have hu3 : regVal u 3=base+5*i :=
    (congrArg Fin.val (run_frame hu ⟨CleanRAMACFailStore.fail_preserves 3 (by decide) (by decide) (by decide) (by decide),trivial⟩)).trans h3
  have hf := (failFor_correct hT (buildRows nodes i) i hi
    (buildRows_correct hT i (by omega))).1
  have hfW : failFor nodes (buildRows nodes i) i<2^w := by omega
  have ht10 : regVal t 10=failFor nodes (buildRows nodes i) i := by
    change (u.mem (u.get 3)).val=_
    rw [get_of_regVal u 3 _ hu3 (by omega),huf,encode_exact _ _ hfW]
  have hout : OutsideRow s t (base+5*i) := by
    intro x hx
    apply hframe
    intro he
    have hv := congrArg Fin.val he
    rw [encode_exact _ _ (by omega)] at hv
    omega
  have hfields : RowFields t (base+5*i) (rowFor nodes (buildRows nodes i) i) 0 := by
    intro off hoff
    have he : off=0 := Fin.ext (by omega)
    rw [he,field_zero]
    exact huf
  exact ⟨t,_,hrun,by omega,⟨(hreg 0 (by decide)).trans h0,(hreg 1 (by decide)).trans h1,
    (hreg 2 (by decide)).trans h2,(hreg 3 (by decide)).trans h3,
    (hreg 8 (by decide)).trans h8,ht10⟩,hup,child_frame hc hout hraw hd,hfields,hout,hub⟩

theorem row_runs {w N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label)
    (s : State w) (raw base i : ℕ) (hi : i<N)
    (hp : PrefixAt s base (buildRows nodes i)) (hh : HeaderAt s raw (nodes i))
    (hc : ChildAt s raw (nodes i)) (hspace : base+5*N<2^w)
    (hraw : raw+6<2^w) (hw : 5<2^w)
    (hd : raw+6≤base+5*i ∨ base+5*i+5≤raw)
    (h0 : regVal s 0=raw) (h1 : regVal s 1=base) (h2 : regVal s 2=i)
    (h3 : regVal s 3=base+5*i) (h8 : regVal s 8=5) :
    ∃ t k,Runs CleanRAMACRow.code s t k ∧ k≤165 ∧
      PrefixAt t base (buildRows nodes (i+1)) ∧
      OutsideRow s t (base+5*i) ∧ t.bits=s.bits := by
  obtain ⟨u,j,hu,hj,hur,hup,huc,huf,hux,hub⟩ :=
    init_runs hT s raw base i hi hp hh hc hspace hraw hw hd h0 h1 h2 h3 h8
  obtain ⟨t,k,ht,hk,htp,htf,htx,htb⟩ :=
    all_runs hT u raw base i hi hup huc huf hspace hraw hd hur
  have hfields : RowFields t (base+5*(buildRows nodes i).size)
      (rowFor nodes (buildRows nodes i) i) 4 := by rw [buildRows_size]; exact htf
  have hp' : PrefixAt t base (buildRows nodes (i+1)) :=
    push_prefix t base _ _ htp hfields
  exact ⟨t,1+j+k,Runs.seq hu ht,by omega,hp',outside_trans hux htx,htb.trans hub⟩

theorem row_preserves (r : Reg)
    (hr : r∈[(0 : Reg),1,2,3,8,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]) :
    preserves r CleanRAMACRow.code := by
  have hi : r≠4 ∧ r≠5 ∧ r≠6 ∧ r≠7 ∧ r≠10 := by
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hmem : r∈[(0 : Reg),1,2,3,8,10,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] := by
    simp at hr ⊢
    tauto
  exact ⟨init_preserves r hi,letter_preserves r hmem 0,letter_preserves r hmem 1,
    letter_preserves r hmem 2,letter_preserves r hmem 3⟩

#print axioms row_runs
end AssemblyP1.CleanRAMACRowComplete

