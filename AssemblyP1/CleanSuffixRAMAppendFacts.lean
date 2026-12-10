import AssemblyP1.CleanSuffixRAMFinish
import AssemblyP1.CleanSuffixArrayBuild

/-! The source structural invariant discharges the numeric and live-state
conditions of the RAM finish stage. No additional suffix semantics are
assumed; inactive lengths are bounded by their initial junk length or
the length of a previously allocated state. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMAppendFacts
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayWalk
open CleanSuffixArrayStep CleanSuffixArrayBuild CleanSuffixStep
open CleanSuffixRAMFinishDecision CleanSuffixRAMFinish
variable {N : ℕ} [NeZero N]

theorem push_walk_facts (a : Arr N) (last cur clone : Fin N) (m : ℕ) (c : Fin 4)
    (hi : Inv a.toFun cur.val m last) (hcl : clone.val=cur.val+1)
    (hlens : ∀ v : Fin N,(a.get v).len≤ max 1 m) :
    let b := pushA a cur m
    let r := walkA b cur c (m+1) last
    Inv r.1.toFun (cur.val+1) (m+1) cur ∧
      r.2.1.val< cur.val ∧
      (∀ v : Fin N,(r.1.get v).len≤ m+1) ∧
      (∀ q,(r.1.get r.2.1).next c=some q → q≠clone) := by
  dsimp only
  let b := pushA a cur m
  let r := walkA b cur c (m+1) last
  have hcur := cur.isLt
  have hcl' := clone.isLt
  have hb : Inv b.toFun (cur.val+1) (m+1) cur := by
    change Inv (pushA a cur m).toFun _ _ _
    rw [pushA_refine]
    exact push_inv hi rfl (by omega)
  have hbelow : LinksBelow b.toFun cur.val := by
    change LinksBelow (pushA a cur m).toFun _
    rw [pushA_refine]
    exact push_linksBelow hi hi.link_lt_n rfl
  have hlastne : last≠cur := by
    intro he
    have hh := hi.last_lt
    rw [he] at hh
    omega
  have hlast : (b.toFun last).len≤ m := by
    change ((pushA a cur m).toFun last).len≤ m
    rw [pushA_refine,push_of_ne hlastne]
    exact hi.len_le last hi.last_lt
  have hcurlen : (b.toFun cur).len=m+1 := by
    change ((pushA a cur m).toFun cur).len=_
    rw [pushA_refine,push_self]
  have hcurnext : ∀ x,(b.toFun cur).next x=none := by
    intro x
    change ((pushA a cur m).toFun cur).next x=none
    rw [pushA_refine,push_self]
  have h := walkC_ok (c:=c) (m+1) b.toFun last hb hbelow hlast (by omega)
    hi.last_lt hcurlen hcurnext rfl
  have he := walkA_refine b cur c (m+1) last
  change (r.1.toFun,r.2.1,r.2.2)=_ at he
  dsimp only at h
  rw [←he] at h
  have hrInv : Inv r.1.toFun (cur.val+1) (m+1) cur := h.1
  have hp : r.2.1.val< cur.val := h.2.2.2.1
  refine ⟨hrInv,hp,?_,?_⟩
  · intro v
    change (r.1.toFun v).len≤ m+1
    have he' := congrArg Prod.fst he
    change r.1.toFun=_ at he'
    rw [he',walkC_len]
    change ((pushA a cur m).toFun v).len≤ m+1
    rw [pushA_refine]
    by_cases hv : v=cur
    · subst v; rw [push_self]
    · rw [push_of_ne hv]
      have hh := hlens v
      change (a.toFun v).len≤ max 1 m at hh
      omega
  · intro q hq heq
    have hq' : q.val< cur.val+1 := hrInv.next_lt r.2.1 c q (by omega) hq
    rw [heq,hcl] at hq'
    omega

theorem finish_len_bound (a : Arr N) (p cur clone : Fin N) (m : ℕ) (c : Fin 4)
    (hlens : ∀ v : Fin N,(a.get v).len≤ m+1) :
    ∀ v : Fin N,((finishA a p cur.val m cur clone c (m+1)).1.get v).len≤ m+1 := by
  intro v
  rw [finish_plan]
  generalize hp : plan a p cur m c=pl
  cases pl with
  | noop => exact hlens v
  | link q =>
    change ((setLinkA a cur q).toFun v).len≤ m+1
    rw [setLinkA_refine,setLink_len]
    exact hlens v
  | clone q len =>
    have hinfo := plan_clone_info a p cur q m len c hp
    have hlen : len≤ m+1 := by
      unfold plan at hp
      rw [hinfo.1] at hp
      simp only [somePlan] at hp
      (split_ifs at hp; try contradiction)
      have hh := (Plan.clone.inj hp).2
      omega
    let b := cloneA a clone q len
    let r := redirectA b clone q c (m+1) p
    change ((setLinkA (setLinkA r.1 q clone) cur clone).toFun v).len≤ m+1
    rw [setLinkA_refine,setLink_len,setLinkA_refine,setLink_len]
    have he := congrArg Prod.fst (redirectA_refine b clone q c (m+1) p)
    change r.1.toFun=_ at he
    rw [he,redirectC_len]
    change ((cloneA a clone q len).toFun v).len≤ m+1
    rw [cloneA_refine]
    by_cases hv : v=clone
    · subst v
      rw [cloneState_self]
      exact hlen
    · rw [cloneState_of_ne _ _ _ _ hv]
      exact hlens v

#print axioms push_walk_facts
#print axioms finish_len_bound
end AssemblyP1.CleanSuffixRAMAppendFacts

