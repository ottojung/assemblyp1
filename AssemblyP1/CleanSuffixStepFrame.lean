import AssemblyP1.CleanSuffixWholeInduction
import AssemblyP1.CleanSuffixTerminalSemantics

/-! Bridge the raw capacity-indexed fields of the actual append into
the semantic layout on live IDs. The remaining store-level facts
are the concrete direct/clone branch links and clone length. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixStepFrame
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayStep CleanSuffixArrayBuild
open CleanSuffixLinkThreshold CleanSuffixLiveIndex CleanSuffixPrefix CleanSuffixLiveChain
open CleanSuffixClassSplit CleanSuffixWholeInduction CleanSuffixAppendLayout
variable {N : ℕ} [NeZero N]

theorem step_last_val (b : Build N) (c : Fin 4) (hc : b.live+2≤N) :
    (step b c).last.val=b.live := by simp [step,hc,extendA]

theorem step_live_cases (b : Build N) (c : Fin 4) (hc : b.live+2≤N) :
    (step b c).live=b.live+1 ∨ (step b c).live=b.live+2 := by
  unfold step
  rw [dite_eq_left hc]
  exact extendA_count _ _ _ _ _ _ _ _ _

theorem oldEmbed_inj (b : Build N) (c : Fin 4) :
    Function.Injective (oldEmbed b c) := by
  intro u v h
  exact Fin.ext (congrArg (fun i : Fin (step b c).live => i.val) h)

theorem old_len (b : Build N) (c : Fin 4) (hb : Valid b)
    (hc : b.live+2≤N) (u : Fin b.live) :
    (liveForest (step b c) (step_valid b c hb)).len (oldEmbed b c u)=
      (liveForest b hb).len u := by
  let cur : Fin N := ⟨b.live,by omega⟩
  let clone : Fin N := ⟨b.live+1,by omega⟩
  let v := embed b hb u
  have hvc : v≠cur := by
    intro h
    have hh := congrArg (fun i : Fin N => i.val) h
    have hu := u.isLt
    change u.val=b.live at hh
    omega
  have hvcl : v≠clone := by
    intro h
    have hh := congrArg (fun i : Fin N => i.val) h
    have hu := u.isLt
    change u.val=b.live+1 at hh
    omega
  change ((step b c).store.get (embed (step b c) (step_valid b c hb)
    (oldEmbed b c u))).len=(b.store.get v).len
  rw [oldEmbed_id]
  simp only [step,dite_eq_left hc]
  exact extendA_old_len _ _ _ _ _ _ _ _ _ _ hvc hvcl

/-- Raw frame: all indices and fields refer to the *actual* successful
step. cloneOn is exactly whether the extra slot was allocated. -/
structure Frame (b : Build N) (hb : Valid b) (c : Fin 4)
    (q : Fin b.live) (z : Word) (cloneOn : Bool) : Prop where
  count : (step b c).live=b.live+1+(if cloneOn then 1 else 0)
  cur_link : ((step b c).store.toFun (step b c).last).link.val =
    if cloneOn then b.live+1 else q.val
  old_link : ∀ u : Fin b.live,
    ((step b c).store.toFun (embed b hb u)).link.val =
      if cloneOn && decide (u=q) then b.live+1 else ((b.store.toFun (embed b hb u)).link).val
  clone_len : ∀ h : b.live+1<N, cloneOn=true →
    ((step b c).store.toFun ⟨b.live+1,h⟩).len=z.length
  clone_link : ∀ h : b.live+1<N, cloneOn=true →
    ((step b c).store.toFun ⟨b.live+1,h⟩).link.val=
      ((b.store.toFun (embed b hb q)).link).val

def appendLabels (b : Build N) (c : Fin 4) (ls : Fin b.live → Word)
    (xs z : Word) : Fin (step b c).live → Word :=
  fun v => if h : v.val<b.live then ls ⟨v.val,h⟩
    else if v.val=b.live then xs++[c] else z

def cloneOpt (b : Build N) (c : Fin 4) (hb : Valid b)
    (q : Fin b.live) (z : Word) (cloneOn : Bool)
    (h : Frame b hb c q z cloneOn) : Option (Fin (step b c).live) :=
  if hh : cloneOn=true then some ⟨b.live+1,by have := h.count; simp [hh] at this; omega⟩ else none

theorem layout_of_frame (b : Build N) (c : Fin 4) (hb : Valid b)
    (hc : b.live+2≤N) (xs z : Word) (ls : Fin b.live → Word)
    (q : Fin b.live) (cloneOn : Bool)
    (h : Frame b hb c q z cloneOn)
    (hLen : b.len=xs.length)
    (hsplit : cloneOn=true → z.length<(ls q).length)
    (hdirect : cloneOn=false → ls q=z) :
    Layout (liveForest b hb) (liveForest (step b c) (step_valid b c hb))
      ls (appendLabels b c ls xs z) xs z c q (oldEmbed b c)
      (terminal (step b c) (step_valid b c hb)) (cloneOpt b c hb q z cloneOn h) := by
  let b' := step b c
  let hb' := step_valid b c hb
  let cur := terminal b' hb'
  let cl := cloneOpt b c hb q z cloneOn h
  have hcur : cur.val=b.live := step_last_val b c hc
  have hcl : ∀ j,cl=some j → cloneOn=true ∧ j.val=b.live+1 := by
    intro j hj
    unfold cl cloneOpt at hj
    split_ifs at hj with hh
    · exact ⟨hh,(congrArg (fun v : Fin b'.live => v.val) (Option.some.inj hj)).symm⟩
  have hnone : cl=none → cloneOn=false := by
    intro hn
    cases he : cloneOn
    · rfl
    · simp [cl,cloneOpt,he] at hn
  have hcval : ∀ j,cl=some j → embed b' hb' j=(⟨b.live+1,by omega⟩ : Fin N) := by
    intro j hj
    exact Fin.ext (hcl j hj).2
  have hOldVal (u : Fin b.live) : (oldEmbed b c u).val=u.val := rfl
  refine ⟨oldEmbed_inj b c,?_,?_,old_len b c hb hc,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · intro u
    unfold appendLabels
    rw [dite_eq_left (by exact u.isLt)]
    rfl
  · intro u
    apply Fin.ext
    change ((b'.store.toFun (embed b hb u)).link).val =
      (if u=q then cl.getD (oldEmbed b c ((liveForest b hb).link u))
       else oldEmbed b c ((liveForest b hb).link u)).val
    rw [h.old_link]
    by_cases he : u=q
    · cases ho : cloneOn
      · simp [he,cl,cloneOpt,ho,oldEmbed,liveForest,embed,Arr.toFun]
      · simp [he,cl,cloneOpt,ho]
    · simp [he,oldEmbed,liveForest,embed,Arr.toFun]
  · unfold appendLabels
    rw [dite_eq_right (by change ¬cur.val<b.live; omega),ite_eq_left hcur]
  · change (liveForest b' hb').len cur=(xs++[c]).length
    rw [terminal_len,step_len b c hc,hLen]
    simp
  · apply Fin.ext
    change ((b'.store.toFun b'.last).link).val = (cl.getD (oldEmbed b c q)).val
    rw [h.cur_link]
    cases ho : cloneOn <;> simp [cl,cloneOpt,ho,oldEmbed]
  · intro v he
    have hh := congrArg (fun i : Fin b'.live => i.val) he
    rw [hcur,hOldVal] at hh
    have := v.isLt
    omega
  · intro j hj
    have hv := (hcl j hj).2
    unfold appendLabels
    rw [dite_eq_right (by omega),ite_eq_right (by omega)]
  · intro j hj
    change (b'.store.toFun (embed b' hb' j)).len=z.length
    rw [hcval j hj]
    exact h.clone_len _ (hcl j hj).1
  · intro j hj
    apply Fin.ext
    change ((b'.store.toFun (embed b' hb' j)).link).val =
      ((b.store.toFun (embed b hb q)).link).val
    rw [hcval j hj]
    exact h.clone_link _ (hcl j hj).1
  · intro j hj
    have hv := (hcl j hj).2
    constructor
    · intro u he
      have hh := congrArg (fun i : Fin b'.live => i.val) he
      rw [hv,hOldVal] at hh
      have := u.isLt
      omega
    · intro he
      have hh := congrArg (fun i : Fin b'.live => i.val) he
      change j.val=cur.val at hh
      omega
  · intro j hj
    exact hsplit (hcl j hj).1
  · intro hj
    exact hdirect (hnone hj)
  · intro v
    by_cases hv : v.val=b.live
    · exact Or.inl (Fin.ext (hv.trans hcur.symm))
    · by_cases ho : v.val<b.live
      · exact Or.inr (Or.inl ⟨⟨v.val,ho⟩,rfl⟩)
      · right; right
        have hv' : v.val=b.live+1 := by
          have hcnt := h.count
          have hl := v.isLt
          cases he : cloneOn <;> simp [he] at hcnt <;> omega
        have hOn : cloneOn=true := by
          cases he : cloneOn
          · have hcnt := h.count
            simp [he] at hcnt
            have hl := v.isLt
            omega
          · rfl
        unfold cloneOpt
        rw [dite_eq_left hOn]
        exact congrArg some (Fin.ext hv'.symm)

#print axioms step_last_val
#print axioms old_len
#print axioms layout_of_frame
end AssemblyP1.CleanSuffixStepFrame
