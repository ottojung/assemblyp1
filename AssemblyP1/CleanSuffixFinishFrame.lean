import AssemblyP1.CleanSuffixStepFrame
import AssemblyP1.CleanSuffixTransitionUpdate

/-! Raw frame of each actual finish branch. The semantic stop theorem
only needs to identify which branch is executed and its old target. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixFinishFrame
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixStep CleanSuffixArrayStep
open CleanSuffixArrayBuild CleanSuffixStepFrame CleanSuffixPrefix
open CleanSuffixWalkTrace CleanSuffixClassSplit
variable {N : ℕ} [NeZero N]
variable (b : Build N) (hb : Valid b) (c : Fin 4) (hcap : b.live+2≤N)

def cur : Fin N := ⟨b.live,by omega⟩
def clone : Fin N := ⟨b.live+1,by omega⟩
def walk : Store N × Fin N × ℕ :=
  walkC (push b.store.toFun (cur b hcap) b.len) (cur b hcap) c (b.len+1) b.last
def S1 : Store N := (walk b c hcap).1
def stop : Fin N := (walk b c hcap).2.1
def finish : Store N × ℕ × ℕ :=
  extendFinish (S1 b c hcap) (stop b c hcap) b.live b.len (cur b hcap)
    (clone b hcap) c (b.len+1) (walk b c hcap).2.2

theorem step_store : (step b c).store.toFun=(finish b c hcap).1 := by
  unfold step
  rw [dite_eq_left hcap]
  exact congrArg Prod.fst (extendA_refine b.store b.last b.live b.len
    (cur b hcap) (clone b hcap) c (b.len+1) (b.len+1))

theorem step_count : (step b c).live=(finish b c hcap).2.1 := by
  unfold step
  rw [dite_eq_left hcap]
  have he := extendA_refine b.store b.last b.live b.len (cur b hcap)
    (clone b hcap) c (b.len+1) (b.len+1)
  exact congrArg (fun t : Store N × Fin N × ℕ × ℕ × ℕ => t.2.2.1) he

theorem step_last : (step b c).last=cur b hcap :=
  Fin.ext (step_last_val b c hcap)

theorem old_ne_cur (u : Fin b.live) : embed b hb u≠cur b hcap := by
  intro h
  have he := congrArg (fun i : Fin N => i.val) h
  change u.val=b.live at he
  have := u.isLt
  omega

theorem old_ne_clone (u : Fin b.live) : embed b hb u≠clone b hcap := by
  intro h
  have he := congrArg (fun i : Fin N => i.val) h
  change u.val=b.live+1 at he
  have := u.isLt
  omega

omit [NeZero N] in
theorem clone_ne_cur : clone b hcap≠cur b hcap := by
  intro h
  have he := congrArg (fun i : Fin N => i.val) h
  change b.live+1=b.live at he
  omega

theorem S1_old_link (u : Fin b.live) :
    (S1 b c hcap (embed b hb u)).link=(b.store.toFun (embed b hb u)).link := by
  unfold S1 walk
  rw [←runC_walk,runC_link,push_of_ne (old_ne_cur b hb hcap u)]

theorem S1_old_len (u : Fin b.live) :
    (S1 b c hcap (embed b hb u)).len=(b.store.toFun (embed b hb u)).len := by
  unfold S1 walk
  rw [walkC_len,push_of_ne (old_ne_cur b hb hcap u)]

theorem redirect_link (S : Store N) (cl q : Fin N) (d : Fin 4)
    (fuel : ℕ) (p v : Fin N) :
    ((redirectC S cl q d fuel p).1 v).link=(S v).link := by
  rw [←runC_redirect,runC_link]

/-- A direct finish frame; covers the all-missing root branch as well. -/
theorem direct_frame (q : Fin b.live) (z : Word)
    (he : finish b c hcap=(setLink (S1 b c hcap) (cur b hcap) (embed b hb q),b.live+1,0)) :
    Frame b hb c q z false := by
  have hs := step_store b c hcap
  rw [he] at hs
  have hcount := step_count b c hcap
  rw [he] at hcount
  refine ⟨by simpa using hcount,?_,?_,?_,?_⟩
  · rw [hs,step_last b c hcap,setLink_link_self]
    rfl
  · intro u
    rw [hs,setLink_link_other _ _ _ (old_ne_cur b hb hcap u),S1_old_link]
    rfl
  · simp
  · simp

theorem root_finish (h : (S1 b c hcap (stop b c hcap)).next c=some (cur b hcap)) :
    finish b c hcap=(setLink (S1 b c hcap) (cur b hcap) 0,b.live+1,0) := by
  unfold finish extendFinish
  rw [h]
  simp

theorem old_direct_finish (q : Fin b.live)
    (h : (S1 b c hcap (stop b c hcap)).next c=some (embed b hb q))
    (hlen : (S1 b c hcap (stop b c hcap)).len+1=(S1 b c hcap (embed b hb q)).len) :
    finish b c hcap=(setLink (S1 b c hcap) (cur b hcap) (embed b hb q),b.live+1,0) := by
  unfold finish extendFinish
  rw [h]
  simp [old_ne_cur b hb hcap q,hlen]

def cloned (q : Fin b.live) : Store N :=
  cloneState (S1 b c hcap) (clone b hcap) (embed b hb q)
    ((S1 b c hcap (stop b c hcap)).len+1)
def redirected (q : Fin b.live) : Store N × Fin N × ℕ :=
  redirectC (cloned b hb c hcap q) (clone b hcap) (embed b hb q) c
    (b.len+1) (stop b c hcap)

theorem old_clone_finish (q : Fin b.live)
    (h : (S1 b c hcap (stop b c hcap)).next c=some (embed b hb q))
    (hlen : (S1 b c hcap (stop b c hcap)).len+1≠(S1 b c hcap (embed b hb q)).len)
    (hguard : (S1 b c hcap (S1 b c hcap (embed b hb q)).link).len <
      (S1 b c hcap (stop b c hcap)).len+1)
    (hguard' : (S1 b c hcap (stop b c hcap)).len+1<b.len+1) :
    finish b c hcap=(setLink (setLink (redirected b hb c hcap q).1 (embed b hb q)
      (clone b hcap)) (cur b hcap) (clone b hcap),b.live+2,(redirected b hb c hcap q).2.2) := by
  unfold finish extendFinish
  rw [h]
  simp [old_ne_cur b hb hcap q,hlen,hguard,hguard',redirected,cloned]

theorem clone_frame (q : Fin b.live) (z : Word)
    (hz : z.length=(S1 b c hcap (stop b c hcap)).len+1)
    (he : finish b c hcap=(setLink (setLink (redirected b hb c hcap q).1 (embed b hb q)
      (clone b hcap)) (cur b hcap) (clone b hcap),b.live+2,(redirected b hb c hcap q).2.2)) :
    Frame b hb c q z true := by
  have hs := step_store b c hcap
  rw [he] at hs
  have hcount := step_count b c hcap
  rw [he] at hcount
  refine ⟨by simpa using hcount,?_,?_,?_,?_⟩
  · rw [hs,step_last b c hcap,setLink_link_self]
    rfl
  · intro u
    rw [hs,setLink_link_other _ _ _ (old_ne_cur b hb hcap u)]
    by_cases hu : u=q
    · subst u
      rw [setLink_link_self]
      simp [clone]
    · have hne : embed b hb u≠embed b hb q :=
        fun h => hu (CleanSuffixLiveChain.embed_inj b hb h)
      rw [setLink_link_other _ _ _ hne]
      unfold redirected
      rw [redirect_link]
      unfold cloned
      rw [cloneState_of_ne _ _ _ _ (old_ne_clone b hb hcap u),S1_old_link]
      simp [hu]
  · intro hN _
    have hcl : (⟨b.live+1,hN⟩ : Fin N)=clone b hcap := rfl
    rw [hs,hcl,setLink_len,setLink_len]
    unfold redirected
    rw [redirectC_len]
    unfold cloned
    rw [cloneState_self]
    exact hz.symm
  · intro hN _
    have hcl : (⟨b.live+1,hN⟩ : Fin N)=clone b hcap := rfl
    rw [hs,hcl,setLink_link_other _ _ _ (clone_ne_cur b hcap),
      setLink_link_other _ _ _ (Ne.symm (old_ne_clone b hb hcap q))]
    unfold redirected
    rw [redirect_link]
    unfold cloned
    rw [cloneState_self]
    exact congrArg Fin.val (S1_old_link b hb c hcap q)

#print axioms direct_frame
#print axioms root_finish
#print axioms old_direct_finish
#print axioms old_clone_finish
#print axioms clone_frame
end AssemblyP1.CleanSuffixFinishFrame
