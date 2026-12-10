import AssemblyP1.CleanSuffixStep
import AssemblyP1.CleanSuffixArrayWalk

/-! Array-backed refinement of the complete structural extension step.
The clone redirection is evaluated once. The semantics of end-position
classes remain a separate obligation. -/
namespace AssemblyP1.CleanSuffixArrayStep
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixStep CleanSuffixArrayWalk
variable {N : ℕ} [NeZero N]

def finishA (a : Arr N) (p : Fin N) (n m : ℕ) (cur clone : Fin N)
    (c : Fin 4) (rfuel : ℕ) : Arr N × ℕ × ℕ :=
  match (a.get p).next c with
  | some q =>
    if q=cur then (setLinkA a cur 0,n+1,0)
    else if (a.get p).len+1=(a.get q).len then (setLinkA a cur q,n+1,0)
    else if (a.get (a.get q).link).len < (a.get p).len+1 then
      if (a.get p).len+1< m+1 then
        let b := cloneA a clone q ((a.get p).len+1)
        let r := redirectA b clone q c rfuel p
        let k := r.2.2
        let b' := setLinkA r.1 q clone
        (setLinkA b' cur clone,n+2,k)
      else (setLinkA a cur q,n+1,0)
    else (setLinkA a cur q,n+1,0)
  | none => if p=0 then (setLinkA a cur 0,n+1,0) else (a,n+1,0)

theorem finishA_refine (a : Arr N) (p : Fin N) (n m : ℕ) (cur clone : Fin N)
    (c : Fin 4) (rfuel k : ℕ) :
    let r := finishA a p n m cur clone c rfuel
    (r.1.toFun,r.2.1,r.2.2)=extendFinish a.toFun p n m cur clone c rfuel k := by
  have hh : (a.toFun p).next c = (a.get p).next c := rfl
  unfold finishA extendFinish
  rw [hh]
  cases hq : (a.get p).next c with
  | none =>
    dsimp only
    split_ifs <;> simp only [setLinkA_refine]
  | some q =>
    dsimp only
    have hlen (v : Fin N) : (a.toFun v).len = (a.get v).len := rfl
    have hlink : (a.toFun q).link = (a.get q).link := rfl
    simp only [hlen,hlink]
    split_ifs <;> try simp only [setLinkA_refine]
    have h := redirectA_refine (cloneA a clone q ((a.get p).len+1)) clone q c rfuel p
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun r : Store N × Fin N × ℕ => r.2.2) h
    change (redirectA (cloneA a clone q ((a.get p).len+1)) clone q c rfuel p).1.toFun=_ at h1
    change (redirectA (cloneA a clone q ((a.get p).len+1)) clone q c rfuel p).2.2=_ at h2
    rw [cloneA_refine] at h1 h2
    rw [h1,h2]

def extendA (a : Arr N) (last : Fin N) (n m : ℕ) (cur clone : Fin N)
    (c : Fin 4) (wfuel rfuel : ℕ) : Arr N × Fin N × ℕ × ℕ × ℕ :=
  let b := pushA a cur m
  let r := walkA b cur c wfuel last
  let k := r.2.2
  let f := finishA r.1 r.2.1 n m cur clone c rfuel
  (f.1,cur,f.2.1,k,f.2.2)

theorem extendA_refine (a : Arr N) (last : Fin N) (n m : ℕ) (cur clone : Fin N)
    (c : Fin 4) (wfuel rfuel : ℕ) :
    let r := extendA a last n m cur clone c wfuel rfuel
    (r.1.toFun,r.2)=extendC a.toFun last n m cur clone c wfuel rfuel := by
  unfold extendA extendC
  dsimp only
  have hw := walkA_refine (pushA a cur m) cur c wfuel last
  rw [pushA_refine] at hw
  have hf := finishA_refine (walkA (pushA a cur m) cur c wfuel last).1
    (walkA (pushA a cur m) cur c wfuel last).2.1 n m cur clone c rfuel
    (walkA (pushA a cur m) cur c wfuel last).2.2
  dsimp only at hf
  have he1 := congrArg Prod.fst hw
  have he2 := congrArg Prod.snd hw
  change (walkA (pushA a cur m) cur c wfuel last).1.toFun=_ at he1
  change (walkA (pushA a cur m) cur c wfuel last).2=_ at he2
  rw [he1] at hf
  have h2 := congrArg Prod.fst he2
  have h3 := congrArg Prod.snd he2
  change (walkA (pushA a cur m) cur c wfuel last).2.1 = _ at h2
  change (walkA (pushA a cur m) cur c wfuel last).2.2 = _ at h3
  rw [h2,h3] at hf
  rw [←hf]
  simp only [h2,h3]

theorem extendA_inv (a : Arr N) (last : Fin N) (n m : ℕ) (cur clone : Fin N)
    (c : Fin 4) (wfuel rfuel : ℕ)
    (hi : Inv a.toFun n m last) (hc : cur.val=n) (hcl : clone.val=n+1)
    (hcap : n+2≤ N) (hw : m< wfuel) (hr : m< rfuel) :
    let r := extendA a last n m cur clone c wfuel rfuel
    Inv r.1.toFun r.2.2.1 (m+1) r.2.1 := by
  have h := extendC_inv (c := c) wfuel rfuel hi hc (by omega)
    (by rw [hi.last_len]; exact hw) hr hcl hcap
  have he := extendA_refine a last n m cur clone c wfuel rfuel
  dsimp only at he h ⊢
  rw [←he] at h
  exact h.1

#print axioms finishA_refine
#print axioms extendA_refine
#print axioms extendA_inv
end AssemblyP1.CleanSuffixArrayStep
