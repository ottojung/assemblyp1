import AssemblyP1.CleanSuffixRAMBuildStep
import AssemblyP1.CleanSuffixRedirectMembership

/-! Iterate the concrete body over flat input memory. The bound telescopes
the source write counter, so large fuel values do not cost time. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMBuildLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanSuffixAutomaton CleanSuffixArrayBuild CleanSuffixRAMWalk CleanSuffixRAMRedirect
open CleanSuffixRAMBuildStep
variable {N : ℕ} [NeZero N] {w : ℕ}

def ids (b : Build N) : List (Fin 4) → List (Fin N)
  | [] => []
  | c::cs => (step b c).last :: ids (step b c) cs

theorem ids_length (b : Build N) (xs : List (Fin 4)) : (ids b xs).length=xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons c cs ih => simp [ids,ih]

theorem ends_eq (b : Build N) (xs : List (Fin 4)) (hv : Valid b)
    (hcap : 2*(b.len+xs.length)+1≤N) :
    (buildAux b xs).ends.toList=b.ends.toList++ids b xs := by
  induction xs generalizing b with
  | nil => simp [buildAux,ids]
  | cons c cs ih =>
    have hc : b.live+2≤N := by have := hv.2.1; simp at hcap; omega
    have hlen := step_len b c hc
    have hends : (step b c).ends.toList=b.ends.toList++[(step b c).last] := by simp [step,hc]
    have ht := ih (step b c) (step_valid b c hv) (by rw [hlen]; simp at hcap; omega)
    change (buildAux (step b c) cs).ends.toList=_
    rw [ht,hends]
    simp [ids]

def WordsAt {A : Type} (f : A → ℕ) (s : CleanRAMMachine.State w) (base : ℕ) (xs : List A) : Prop :=
  ∀ i a,xs[i]?=some a → s.mem (encode w (base+i))=encode w (f a)

def code : Code := .loop 26 CleanSuffixRAMBuildStep.body

theorem writes_mono (b : Build N) (c : Fin 4) : b.writes≤(step b c).writes := by
  unfold step
  split
  · simp; omega
  · simp

set_option maxHeartbeats 2000000 in
theorem loop_runs (s : CleanRAMMachine.State w) (base inp out : ℕ) (b : Build N)
    (xs : List (Fin 4)) (hr : Ready s base inp out xs.length b) (hv : Valid b)
    (hlens : ∀ v : Fin N,(b.store.get v).len ≤ max 1 b.len)
    (hcap : 2*(b.len+xs.length)+1≤N) (hfit : base+8*N<2^w)
    (hmfit : b.len+xs.length+1<2^w)
    (hifit : inp+xs.length<2^w) (hofit : out+xs.length<2^w)
    (hise : inp+xs.length≤ base ∨ base+8*N≤ inp)
    (hose : out+xs.length≤ base ∨ base+8*N≤ out)
    (hsep : inp+xs.length≤ out ∨ out+xs.length≤ inp)
    (hm : MemFrame base b.store s.mem) (hin : WordsAt Fin.val s inp xs) :
    ∃ t k,Runs code s t k ∧ k≤30*((buildAux b xs).writes-b.writes)+521*xs.length+1 ∧
      b.writes≤(buildAux b xs).writes ∧
      Ready t base (inp+xs.length) (out+xs.length) 0 (buildAux b xs) ∧
      MemFrame base (buildAux b xs).store t.mem ∧
      WordsAt Fin.val t out (ids b xs) ∧
      (∀ x,¬ Region N base x → (x.val<out ∨ out+xs.length≤x.val) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  induction xs generalizing s inp out b with
  | nil =>
    refine ⟨s,1,Runs.done hr.leftReg,by simp [buildAux],by simp [buildAux],?_,hm,?_,fun _ _ _=>rfl,rfl⟩
    · simpa [buildAux] using hr
    · intro i a ha
      simp [ids] at ha
  | cons c cs ih =>
    simp only [List.length_cons] at *
    have hc : b.live+2≤N := by have := hv.2.1; omega
    have hlen := step_len b c hc
    have ho : ¬ Region N base (encode w out) := by
      unfold Region rowStride
      rw [encode_exact _ _ (by omega)]
      omega
    obtain ⟨u,j,hu,hj,hur,hum,hul,hhead,huf,hub⟩ :=
      body_runs s base inp out cs.length b c hr hv hlens hc hfit (by omega) (by omega) (by omega) hm
        (by simpa using hin 0 c rfl) ho
    have hin' : WordsAt Fin.val u (inp+1) cs := by
      intro i a ha
      have hi : i<cs.length := List.getElem?_eq_some_iff.mp ha |>.1
      have he : inp+1+i=inp+(i+1) := by omega
      rw [he,huf]
      · exact hin (i+1) a ha
      · unfold Region rowStride
        rw [encode_exact _ _ (by omega)]
        omega
      · intro he'
        have h := congrArg Fin.val he'
        rw [encode_exact _ _ (by omega),encode_exact _ _ (by omega)] at h
        omega
    obtain ⟨t,k,ht,hk,hw,htr,htm,htids,htf,htb⟩ :=
      ih u (inp+1) (out+1) (step b c) hur (step_valid b c hv) hul (by rw [hlen]; omega)
        (by rw [hlen]; omega) (by omega) (by omega) (by omega) (by omega) (by omega) hum hin'
    have hgo : (s.get 26).val≠0 := by change regVal s 26≠0; rw [hr.leftReg]; omega
    have hmono := writes_mono b c
    have haux : buildAux b (c::cs)=buildAux (step b c) cs := rfl
    rw [haux]
    refine ⟨t,1+j+k,Runs.more hgo hu ht,by omega,by omega,?_,htm,?_,?_,htb.trans hub⟩
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htr
    · intro i a ha
      cases i with
      | zero =>
        have he : (step b c).last=a := by simpa [ids] using ha
        simp only [Nat.add_zero]
        rw [htf _ ho (by left; rw [encode_exact _ _ (by omega)]; omega),hhead,he]
      | succ i =>
        have he : out+(i+1)=out+1+i := by omega
        rw [he]
        exact htids i a ha
    · intro x hx ho'
      rw [htf _ hx (by omega),huf _ hx]
      intro he
      have hh := congrArg Fin.val he
      rw [encode_exact _ _ (by omega)] at hh
      omega

#print axioms loop_runs
#print axioms ends_eq
end AssemblyP1.CleanSuffixRAMBuildLoop
