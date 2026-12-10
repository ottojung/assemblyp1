import AssemblyP1.CleanRAMCopy

/-! Right-to-left overlapping copy. This reserves a fixed low-memory
controller header without changing the initial row-major input encoding. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMCopyBackward
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanRAMCopy (Ready Outside)

-- 0 and 1 are one-past-end pointers.
def instrs : List Instr :=
  [.bin .sub 0 0 4,.bin .sub 1 1 4,.load 3 0,.store 1 3,.bin .sub 2 2 4]
def body : Code := block instrs
def code : Code := .loop 2 body

theorem body_runs {w : ℕ} (s : State w) (src dst left : ℕ)
    (hr : Ready s (src+1) (dst+1) (left+1))
    (hs : src+1<2^w) (hd : dst+1<2^w) :
    ∃ t,Runs body s t 11 ∧ Ready t src dst left ∧
      t.mem (encode w dst)=s.mem (encode w src) ∧
      (∀ a : Word w,a≠encode w dst → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  let p := (Instr.bin .sub 0 0 4).exec s
  let q := (Instr.bin .sub 1 1 4).exec p
  let u := (Instr.load 3 0).exec q
  let v := (Instr.store 1 3).exec u
  let t := (Instr.bin .sub 2 2 4).exec v
  have hp0 : regVal p 0=src := by
    change (CleanRAMArithmetic.sub (s.get 0) (s.get 4)).val=_
    rw [sub_exact]
    change regVal s 0-regVal s 4=_
    rw [hr.source,hr.one]
    omega
  have hp1 : regVal p 1=dst+1 := by simpa [p,Instr.exec,at_put_other] using hr.dest
  have hp4 : regVal p 4=1 := by simpa [p,Instr.exec,at_put_other] using hr.one
  have hq1 : regVal q 1=dst := by
    change (CleanRAMArithmetic.sub (p.get 1) (p.get 4)).val=_
    rw [sub_exact]
    change regVal p 1-regVal p 4=_
    rw [hp1,hp4]
    omega
  have hq0 : regVal q 0=src := by simpa [q,Instr.exec,at_put_other] using hp0
  have hsrc := get_of_regVal q 0 src hq0 (by omega)
  have hu1 : u.get 1=encode w dst := by
    rw [show u.get 1=q.get 1 by simp [u,Instr.exec,get_put_other]]
    exact get_of_regVal q 1 dst hq1 (by omega)
  have hu3 : u.get 3=s.mem (encode w src) := by
    change q.mem (q.get 0)=_
    rw [hsrc]
    rfl
  have hv2 : regVal v 2=left+1 := by
    change regVal u 2=left+1
    simpa [u,q,p,Instr.exec,at_put_other] using hr.count
  have hv4 : regVal v 4=1 := by
    change regVal u 4=1
    simpa [u,q,p,Instr.exec,at_put_other] using hr.one
  have ht2 : regVal t 2=left := by
    change (CleanRAMArithmetic.sub (v.get 2) (v.get 4)).val=_
    rw [sub_exact]
    change regVal v 2-regVal v 4=_
    rw [hv2,hv4]
    omega
  have htmem : t.mem=Function.update s.mem (encode w dst) (s.mem (encode w src)) := by
    change Function.update u.mem (u.get 1) (u.get 3)=_
    rw [hu1,hu3]
    rfl
  refine ⟨t,block_runs instrs s,⟨?_,?_,ht2,?_⟩,?_,?_,rfl⟩
  · change regVal (v.put 2 _) 0=src
    rw [at_put_other _ _ _ _ (by decide)]
    change regVal u 0=src
    simpa [u,Instr.exec,at_put_other] using hq0
  · change regVal (v.put 2 _) 1=dst
    rw [at_put_other _ _ _ _ (by decide)]
    change regVal u 1=dst
    simpa [u,Instr.exec,at_put_other] using hq1
  · simpa [t,Instr.exec,at_put_other] using hv4
  · rw [htmem,Function.update_self]
  · intro a ha; rw [htmem,Function.update_of_ne ha]

theorem loop_runs {w : ℕ} (s : State w) (src dst count : ℕ)
    (hr : Ready s (src+count) (dst+count) count)
    (hs : src+count<2^w) (hd : dst+count<2^w) (hsep : src≤dst) :
    ∃ t,Runs code s t (12*count+1) ∧ Ready t src dst 0 ∧
      (∀ i<count,t.mem (encode w (dst+i))=s.mem (encode w (src+i))) ∧
      (∀ a : Word w,Outside a dst count → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  induction count generalizing s with
  | zero =>
    exact ⟨s,Runs.done hr.count,by simpa using hr,fun i hi=>by omega,fun _ _=>rfl,rfl⟩
  | succ count ih =>
    have hg : (s.get 2).val≠0 := by change regVal s 2≠0; rw [hr.count]; omega
    obtain ⟨u,hu,hready,huhead,huframe,hub⟩ :=
      body_runs s (src+count) (dst+count) count (by simpa [Nat.add_assoc] using hr) (by omega) (by omega)
    obtain ⟨t,ht,htr,htcopy,htframe,htb⟩ := ih u hready (by omega) (by omega)
    have hedst : (encode w (dst+count)).val=dst+count := encode_exact _ _ (by omega)
    have hrun := Runs.more hg hu ht
    refine ⟨t,?_,htr,?_,?_,htb.trans hub⟩
    · simpa [code,show ∀ c : ℕ,1+11+(12*c+1)=12*(c+1)+1 by omega] using hrun
    · intro i hi
      by_cases he : i=count
      · subst i
        rw [htframe _ (by right; omega),huhead]
      · rw [htcopy i (by omega),huframe]
        intro he'
        have hv := congrArg Fin.val he'
        rw [encode_exact _ _ (by omega),hedst] at hv
        omega
    · intro a ha
      rw [htframe a (by unfold Outside at *; omega),huframe]
      intro he'
      have hv := congrArg Fin.val he'
      rw [hedst] at hv
      unfold Outside at ha
      omega

#print axioms loop_runs
end AssemblyP1.CleanRAMCopyBackward
