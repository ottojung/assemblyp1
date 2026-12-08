import AssemblyP1.CleanSuffixExtend

/-! Actual array-backed suffix-link walks, with four transition slots
rematerialized at each write. In particular, a transition lookup never
follows an unbounded chain of Function.update closures. The proof-only
function stores are used solely for the refinement theorem. -/
namespace AssemblyP1.CleanSuffixArrayWalk
open CleanSuffixAutomaton CleanSuffixExtend
variable {N : ℕ} [NeZero N]

def setTransA (a : Arr N) (p : Fin N) (c : Fin 4) (t : Fin N) : Arr N :=
  let old := a.get p
  let row := Vector.ofFn (Function.update old.next c (some t))
  a.set p {old with next := fun i => row.get i}

theorem setTransA_refine (a : Arr N) (p : Fin N) (c : Fin 4) (t : Fin N) :
    (setTransA a p c t).toFun=setTrans a.toFun p c t := by
  unfold setTransA setTrans
  rw [Arr.toFun_set]
  unfold setState Arr.toFun
  congr 1
  congr 1
  funext i
  exact Vector.getElem_ofFn i.isLt

def walkA (a : Arr N) (cur : Fin N) (c : Fin 4) :
    ℕ → Fin N → Arr N × Fin N × ℕ
  | 0,p => (a,p,0)
  | fuel+1,p =>
    if (a.get p).next c=none then
      if p=0 then (setTransA a p c cur,0,1)
      else
        let r := walkA (setTransA a p c cur) cur c fuel (a.get p).link
        (r.1,r.2.1,r.2.2+1)
    else (a,p,0)

def project (r : Arr N × Fin N × ℕ) : Store N × Fin N × ℕ :=
  (r.1.toFun,r.2.1,r.2.2)

theorem walkA_refine (a : Arr N) (cur : Fin N) (c : Fin 4) (fuel : ℕ) (p : Fin N) :
    project (walkA a cur c fuel p)=walkC a.toFun cur c fuel p := by
  induction fuel generalizing a p with
  | zero => rfl
  | succ f ih =>
    simp only [walkA,walkC,Arr.toFun]
    split_ifs with h hp
    · simp only [project,setTransA_refine]
    · have he := ih (setTransA a p c cur) (a.get p).link
      have hS := setTransA_refine a p c cur
      unfold project at he
      rw [hS] at he
      exact congrArg (fun r : Store N × Fin N × ℕ => (r.1,r.2.1,r.2.2+1)) he
    · simp [h,project]

def redirectA (a : Arr N) (clone q : Fin N) (c : Fin 4) :
    ℕ → Fin N → Arr N × Fin N × ℕ
  | 0,p => (a,p,0)
  | fuel+1,p =>
    if (a.get p).next c=some q then
      if p=0 then (setTransA a p c clone,0,1)
      else
        let r := redirectA (setTransA a p c clone) clone q c fuel (a.get p).link
        (r.1,r.2.1,r.2.2+1)
    else (a,p,0)

theorem redirectA_refine (a : Arr N) (clone q : Fin N) (c : Fin 4) (fuel : ℕ) (p : Fin N) :
    project (redirectA a clone q c fuel p)=redirectC a.toFun clone q c fuel p := by
  induction fuel generalizing a p with
  | zero => rfl
  | succ f ih =>
    simp only [redirectA,redirectC,Arr.toFun]
    split_ifs with h hp
    · simp only [project,setTransA_refine]
    · have he := ih (setTransA a p c clone) (a.get p).link
      have hS := setTransA_refine a p c clone
      unfold project at he
      rw [hS] at he
      exact congrArg (fun r : Store N × Fin N × ℕ => (r.1,r.2.1,r.2.2+1)) he
    · simp [h,project]

#print axioms setTransA_refine
#print axioms walkA_refine
#print axioms redirectA_refine
end AssemblyP1.CleanSuffixArrayWalk
