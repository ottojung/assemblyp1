import AssemblyP1.CleanRAMGraphJunctionStep

/-! A fixed dense vertex scan, emitting exactly one junction word
per vertex. Degree words are read once; no new degree arrays needed. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphJunctionLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMGraphJunctionStep
open CleanRAMReachMarks (boolWord)
open CleanRAMCopy (Outside)
variable {w : ℕ}

def CountsAt (s : State w) (out inc : ℕ) : List (ℕ×ℕ) → Prop
  | [] => True
  | p::ps => s.mem (encode w out)=encode w p.1 ∧
    s.mem (encode w inc)=encode w p.2 ∧ CountsAt s (out+5) (inc+5) ps

def FlagsAt (s : State w) (dst : ℕ) : List Bool → Prop
  | [] => True
  | b::bs => s.mem (encode w dst)=encode w (boolWord b) ∧ FlagsAt s (dst+1) bs

def code : Code := .loop 27 CleanRAMGraphJunctionStep.body

theorem counts_before (s t : State w) (out inc lo len : ℕ) (ps : List (ℕ×ℕ))
    (h : CountsAt s out inc ps) (ho : out+5*ps.length≤ lo) (hi : inc+5*ps.length≤ lo)
    (hf : lo<2^w) (hm : ∀ p,Outside p lo len → t.mem p=s.mem p) :
    CountsAt t out inc ps := by
  induction ps generalizing out inc with
  | nil => trivial
  | cons p ps ih =>
    simp only [List.length_cons] at ho hi
    refine ⟨?_,?_,ih (out+5) (inc+5) h.2.2 (by omega) (by omega)⟩
    · rw [hm _ (by left; rw [encode_exact _ _ (by omega)]; omega)]
      exact h.1
    · rw [hm _ (by left; rw [encode_exact _ _ (by omega)]; omega)]
      exact h.2.1

theorem loop_runs (s : State w) (out inc dst : ℕ) (ps : List (ℕ×ℕ))
    (hr : Ready s out inc dst ps.length) (hc : CountsAt s out inc ps)
    (hval : ∀ p∈ps,p.1<2^w ∧ p.2<2^w)
    (ho : out+5*ps.length≤ dst) (hi : inc+5*ps.length≤ dst)
    (hf : dst+ps.length<2^w) :
    ∃ t k,Runs code s t k ∧ k≤34*ps.length+1 ∧
      Ready t (out+5*ps.length) (inc+5*ps.length) (dst+ps.length) 0 ∧
      FlagsAt t dst (ps.map junction) ∧
      (∀ a,Outside a dst ps.length → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  induction ps generalizing s out inc dst with
  | nil => exact ⟨s,1,Runs.done hr.countReg,by simp,by simpa using hr,trivial,fun _ _=>rfl,rfl⟩
  | cons p ps ih =>
    simp only [List.length_cons] at ho hi hf
    obtain ⟨u,hu,hur,hud,huf,hub⟩ :=
      body_runs s out inc dst ps.length p hr hc.1 hc.2.1 (hval p (by simp)) (by omega) (by omega) (by omega)
    have huc := counts_before s u (out+5) (inc+5) dst 1 ps hc.2.2 (by omega) (by omega) (by omega) huf
    obtain ⟨t,k,ht,hk,htr,htd,htf,htb⟩ :=
      ih u (out+5) (inc+5) (dst+1) hur huc (fun p hp=>hval p (by simp [hp]))
        (by omega) (by omega) (by omega)
    have hgo : (s.get 27).val≠0 := by change regVal s 27≠0; rw [hr.countReg]; simp
    refine ⟨t,1+33+k,Runs.more hgo hu ht,?_,?_,?_,?_,htb.trans hub⟩
    · simp only [List.length_cons]; omega
    · constructor
      · rw [htr.outReg]; simp only [List.length_cons]; omega
      · rw [htr.incReg]; simp only [List.length_cons]; omega
      · rw [htr.destReg]; simp only [List.length_cons]; omega
      · exact htr.countReg
    · exact ⟨(htf _ (by left; rw [encode_exact _ _ (by omega)]; omega)).trans hud,htd⟩
    · intro a ha
      simp only [List.length_cons] at ha
      rw [htf _ (by unfold Outside at *; omega),huf _ (by unfold Outside at *; omega)]

theorem counts_of_get (s : State w) (out inc : ℕ) (ps : List (ℕ×ℕ))
    (h : ∀ j (hj : j< ps.length),s.mem (encode w (out+5*j))=encode w ps[j].1 ∧
      s.mem (encode w (inc+5*j))=encode w ps[j].2) : CountsAt s out inc ps := by
  induction ps generalizing out inc with
  | nil => trivial
  | cons p ps ih =>
    have hh := h 0 (by simp)
    change s.mem (encode w (out+5*0))=encode w p.1 ∧
      s.mem (encode w (inc+5*0))=encode w p.2 at hh
    refine ⟨by simpa using hh.1,by simpa using hh.2,?_⟩
    apply ih
    intro j hj
    have hh' := h (j+1) (by simpa using hj)
    change s.mem (encode w (out+5*(j+1)))=encode w ps[j].1 ∧
      s.mem (encode w (inc+5*(j+1)))=encode w ps[j].2 at hh'
    simpa only [Nat.mul_succ,Nat.add_assoc,Nat.add_comm 5] using hh'

theorem flags_get (s : State w) (dst : ℕ) (bs : List Bool) (h : FlagsAt s dst bs)
    (i : ℕ) (hi : i< bs.length) :
    s.mem (encode w (dst+i))=encode w (boolWord bs[i]) := by
  induction bs generalizing dst i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => simpa using h.1
    | succ i =>
      simpa only [Nat.add_assoc,Nat.add_comm 1,List.getElem_cons_succ] using
        ih (dst+1) h.2 i (by simpa using hi)

#print axioms loop_runs
end AssemblyP1.CleanRAMGraphJunctionLoop
