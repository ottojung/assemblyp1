import AssemblyP1.CleanRAMPlacement

/-! Contiguous explicit output/candidate copies. The output region is
disjoint from the source. Every symbol is loaded and stored individually.
The frame theorem supports composition with the other input and scratch
regions, without copying or replacing the entire memory. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMCopy
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement

-- 0=source, 1=destination, 2=remaining length, 3=symbol, 4=1
def bodyInstrs : List Instr :=
  [.load 3 0,.store 1 3,.bin .add 0 0 4,.bin .add 1 1 4,.bin .sub 2 2 4]
def body : Code := block bodyInstrs
def code : Code := .loop 2 body

structure Ready {w : ℕ} (s : State w) (src dst left : ℕ) : Prop where
  source : regVal s 0=src
  dest : regVal s 1=dst
  count : regVal s 2=left
  one : regVal s 4=1

/-- Regions use natural addresses; all live and one-past-end addresses fit. -/
def Outside {w : ℕ} (a : Word w) (base len : ℕ) : Prop :=
  a.val<base ∨ base+len≤a.val

theorem body_runs {w : ℕ} (s : State w) (src dst left : ℕ)
    (hr : Ready s src dst (left+1))
    (hs : src+1<2^w) (hd : dst+1<2^w) :
    ∃ t,Runs body s t 11 ∧ Ready t (src+1) (dst+1) left ∧
      t.mem (encode w dst)=s.mem (encode w src) ∧
      (∀ a : Word w,a≠encode w dst → t.mem a=s.mem a) ∧
      t.bits=s.bits := by
  let p := (Instr.load 3 0).exec s
  let q := (Instr.store 1 3).exec p
  let u := (Instr.bin .add 0 0 4).exec q
  let v := (Instr.bin .add 1 1 4).exec u
  let t := (Instr.bin .sub 2 2 4).exec v
  have hsrc := get_of_regVal s 0 src hr.source (by omega)
  have hp1 : p.get 1=encode w dst := by
    rw [show p.get 1=s.get 1 by simp [p,Instr.exec,get_put_other]]
    exact get_of_regVal s 1 dst hr.dest (by omega)
  have hp3 : p.get 3=s.mem (encode w src) := by simp [p,Instr.exec,hsrc]
  have hqmem : q.mem=Function.update s.mem (encode w dst) (s.mem (encode w src)) := by
    change Function.update p.mem (p.get 1) (p.get 3)=_
    rw [hp1,hp3]
    rfl
  have hq0 : regVal q 0=src := by
    change regVal p 0=src
    simpa [p,Instr.exec,at_put_other] using hr.source
  have hq1 : regVal q 1=dst := by
    change regVal p 1=dst
    simpa [p,Instr.exec,at_put_other] using hr.dest
  have hq2 : regVal q 2=left+1 := by
    change regVal p 2=left+1
    simpa [p,Instr.exec,at_put_other] using hr.count
  have hq4 : regVal q 4=1 := by
    change regVal p 4=1
    simpa [p,Instr.exec,at_put_other] using hr.one
  have hu0 : regVal u 0=src+1 := by
    change (CleanRAMArithmetic.add (q.get 0) (q.get 4)).val=_
    rw [add_exact _ _ (by change regVal q 0+regVal q 4<2^w; rw [hq0,hq4]; exact hs)]
    change regVal q 0+regVal q 4=_
    rw [hq0,hq4]
  have hu1 : regVal u 1=dst := by simpa [u,Instr.exec,at_put_other] using hq1
  have hu4 : regVal u 4=1 := by simpa [u,Instr.exec,at_put_other] using hq4
  have hv1 : regVal v 1=dst+1 := by
    change (CleanRAMArithmetic.add (u.get 1) (u.get 4)).val=_
    rw [add_exact _ _ (by change regVal u 1+regVal u 4<2^w; rw [hu1,hu4]; exact hd)]
    change regVal u 1+regVal u 4=_
    rw [hu1,hu4]
  have hv2 : regVal v 2=left+1 := by simpa [v,u,Instr.exec,at_put_other] using hq2
  have hv4 : regVal v 4=1 := by simpa [v,Instr.exec,at_put_other] using hu4
  have ht2 : regVal t 2=left := by
    change (CleanRAMArithmetic.sub (v.get 2) (v.get 4)).val=_
    rw [sub_exact]
    change regVal v 2-regVal v 4=_
    rw [hv2,hv4]
    omega
  have hready : Ready t (src+1) (dst+1) left :=
    ⟨by simpa [t,v,Instr.exec,at_put_other] using hu0,
     by simpa [t,Instr.exec,at_put_other] using hv1,ht2,
     by simpa [t,Instr.exec,at_put_other] using hv4⟩
  have htmem : t.mem=q.mem := rfl
  refine ⟨t,block_runs bodyInstrs s,hready,?_,?_,rfl⟩
  · rw [htmem,hqmem,Function.update_self]
  · intro a ha
    rw [htmem,hqmem,Function.update_of_ne ha]

theorem loop_runs {w : ℕ} (s : State w) (src dst count : ℕ)
    (hr : Ready s src dst count)
    (hs : src+count<2^w) (hd : dst+count<2^w)
    (hsep : src+count ≤ dst ∨ dst+count ≤ src) :
    ∃ t,Runs code s t (12*count+1) ∧ Ready t (src+count) (dst+count) 0 ∧
      (∀ i<count,t.mem (encode w (dst+i))=s.mem (encode w (src+i))) ∧
      (∀ a : Word w,Outside a dst count → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  induction count generalizing s src dst with
  | zero =>
    exact ⟨s,Runs.done hr.count,by simpa using hr,fun i hi=>by omega,fun _ _=>rfl,rfl⟩
  | succ count ih =>
    have hg : (s.get 2).val≠0 := by change regVal s 2≠0; rw [hr.count]; omega
    obtain ⟨u,hu,hready,huhead,huframe,hub⟩ := body_runs s src dst count hr (by omega) (by omega)
    obtain ⟨t,ht,htr,htcopy,htframe,htb⟩ := ih u (src+1) (dst+1) hready
      (by omega) (by omega) (by omega)
    have hedst : (encode w dst).val=dst := encode_exact _ _ (by omega)
    have hrun := Runs.more hg hu ht
    refine ⟨t,?_,?_,?_,?_,htb.trans hub⟩
    · simpa [code,show ∀ c : ℕ,1+11+(12*c+1)=12*(c+1)+1 by omega] using hrun
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htr
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        rw [htframe _ (by left; omega),huhead]
      | succ i =>
        have hc := htcopy i (by omega)
        have es : src+1+i=src+(i+1) := by omega
        have ed : dst+1+i=dst+(i+1) := by omega
        rw [es,ed] at hc
        rw [hc,huframe]
        intro he
        have hv := congrArg Fin.val he
        rw [encode_exact _ _ (by omega),hedst] at hv
        omega
    · intro a ha
      have hout : Outside a (dst+1) count := by unfold Outside at *; omega
      rw [htframe a hout,huframe]
      intro he
      have hv := congrArg Fin.val he
      rw [hedst] at hv
      unfold Outside at ha
      omega

#print axioms loop_runs
end AssemblyP1.CleanRAMCopy
