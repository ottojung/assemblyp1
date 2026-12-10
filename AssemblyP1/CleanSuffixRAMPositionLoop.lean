import AssemblyP1.CleanSuffixRAMPositionStep

/-! Gather all window class IDs by a fixed loop. The source is a
contiguous slice of the prefix-state array; it is never copied first. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMPositionLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanSuffixLinkThreshold CleanSuffixRAMLabelChoice CleanSuffixRAMBucketMem
open CleanSuffixRAMBuildLoop (WordsAt)
open CleanSuffixRAMPositionStep
open CleanRAMCopy (Outside)
variable {w K : ℕ}

def code : Code := .loop 26 CleanSuffixRAMPositionStep.body

theorem loop_runs (s : State w) (src labels dst ell : ℕ) (F : LinkForest K)
    (xs : List (Fin K)) (hr : Ready s src labels dst xs.length)
    (hs : src+xs.length<2^w) (ht : labels+K<2^w) (hd : dst+xs.length<2^w)
    (hsep : src+xs.length≤ dst ∨ dst+xs.length≤ src)
    (htsep : labels+K≤ dst ∨ dst+xs.length≤ labels)
    (hm : WordsAt Fin.val s src xs) (hl : ∀ v,LabelAt s labels F ell v) :
    ∃ t,Runs code s t (20*xs.length+1) ∧
      Ready t (src+xs.length) labels (dst+xs.length) 0 ∧
      WordsAt Fin.val t dst (xs.map (fun v=>F.threshold v ell)) ∧
      (∀ x,Outside x dst xs.length → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  induction xs generalizing s src dst with
  | nil =>
    exact ⟨s,Runs.done hr.count,by simpa using hr,by intro i a ha; simp at ha,fun _ _=>rfl,rfl⟩
  | cons v vs ih =>
    simp only [List.length_cons] at *
    obtain ⟨u,hu,hur,hout,huf,hub⟩ :=
      body_runs s src labels dst vs.length ell F v hr (by omega) ht (by omega)
        (by simpa using hm 0 v rfl) (hl v)
    have hum : WordsAt Fin.val u (src+1) vs := by
      intro i a ha
      have hi := (List.getElem?_eq_some_iff.mp ha).1
      rw [huf]
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hm (i+1) a ha
      · exact addr_ne _ _ (by omega) (by omega) (by omega)
    have hlu : ∀ v,LabelAt u labels F ell v := by
      intro q
      have hq := q.isLt
      unfold LabelAt
      rw [huf _ (addr_ne _ _ (by omega) (by omega) (by omega))]
      exact hl q
    obtain ⟨t,ht',htr,htl,htf,htb⟩ :=
      ih u (src+1) (dst+1) hur (by omega) (by omega) (by omega) (by omega) hum hlu
    have hg : (s.get 26).val≠0 := by change regVal s 26≠0; rw [hr.count]; omega
    have hrun : Runs code s t (1+19+(20*vs.length+1)) := Runs.more hg hu ht'
    refine ⟨t,?_,?_,?_,?_,htb.trans hub⟩
    · simpa [show ∀ x : ℕ,1+19+(20*x+1)=20*(x+1)+1 by omega] using hrun
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htr
    · intro i a ha
      cases i with
      | zero =>
        have he : F.threshold v ell=a := by simpa using ha
        simp only [Nat.add_zero]
        rw [htf _ (by left; rw [encode_exact _ _ (by omega)]; omega),hout,he]
      | succ i =>
        have he : dst+(i+1)=dst+1+i := by omega
        rw [he]
        exact htl i a ha
    · intro x hx
      rw [htf _ (by unfold Outside at *; omega),huf]
      intro he
      have he' := congrArg Fin.val he
      rw [encode_exact _ _ (by omega)] at he'
      unfold Outside at hx
      omega

#print axioms loop_runs
end AssemblyP1.CleanSuffixRAMPositionLoop
