import AssemblyP1.CleanSuffixExtend

/-! Actual array-backed suffix-link walks, with four transition slots
rematerialized at each write. In particular, a transition lookup never
follows an unbounded chain of Function.update closures. The proof-only
function stores are used solely for the refinement theorem. -/
namespace AssemblyP1.CleanSuffixArrayWalk
open CleanSuffixAutomaton CleanSuffixExtend
variable {N : ℕ} [NeZero N]

def pushA (a : Arr N) (cur : Fin N) (m : ℕ) : Arr N :=
  a.set cur ⟨m+1,0,fun _ => none⟩

theorem pushA_refine (a : Arr N) (cur : Fin N) (m : ℕ) :
    (pushA a cur m).toFun=push a.toFun cur m := by
  unfold pushA push setState
  exact Arr.toFun_set _ _ _

def setLinkA (a : Arr N) (u w : Fin N) : Arr N :=
  a.set u {a.get u with link := w}

omit [NeZero N] in
theorem setLinkA_refine (a : Arr N) (u w : Fin N) :
    (setLinkA a u w).toFun=setLink a.toFun u w := by
  unfold setLinkA setLink setState
  exact Arr.toFun_set _ _ _

def cloneA (a : Arr N) (clone q : Fin N) (newLen : ℕ) : Arr N :=
  a.set clone {a.get q with len := newLen}

omit [NeZero N] in
theorem cloneA_refine (a : Arr N) (clone q : Fin N) (newLen : ℕ) :
    (cloneA a clone q newLen).toFun=cloneState a.toFun clone q newLen := by
  unfold cloneA cloneState setState
  exact Arr.toFun_set _ _ _

def setTransA (a : Arr N) (p : Fin N) (c : Fin 4) (t : Fin N) : Arr N :=
  let old := a.get p
  let row := Vector.ofFn (Function.update old.next c (some t))
  a.set p {old with next := fun i => row.get i}

omit [NeZero N] in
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
        let link := (a.get p).link
        let a' := setTransA a p c cur
        let r := walkA a' cur c fuel link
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
        let link := (a.get p).link
        let a' := setTransA a p c clone
        let r := redirectA a' clone q c fuel link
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

theorem walkA_count_le (a : Arr N) (cur : Fin N) (c : Fin 4) (fuel : ℕ) (p : Fin N) :
    (walkA a cur c fuel p).2.2 ≤ fuel := by
  induction fuel generalizing a p with
  | zero => simp [walkA]
  | succ f ih =>
    simp only [walkA]
    split_ifs
    · simp
    · have h := ih (setTransA a p c cur) (a.get p).link
      exact Nat.succ_le_succ h
    · simp

theorem redirectA_count_le (a : Arr N) (clone q : Fin N) (c : Fin 4) (fuel : ℕ) (p : Fin N) :
    (redirectA a clone q c fuel p).2.2 ≤ fuel := by
  induction fuel generalizing a p with
  | zero => simp [redirectA]
  | succ f ih =>
    simp only [redirectA]
    split_ifs
    · simp
    · have h := ih (setTransA a p c clone) (a.get p).link
      exact Nat.succ_le_succ h
    · simp

theorem walkA_preserves {n m : ℕ} (a : Arr N) (cur : Fin N) (c : Fin 4) (fuel : ℕ) (p : Fin N)
    (hi : Inv a.toFun (n+1) (m+1) cur) (hb : LinksBelow a.toFun n)
    (hl : (a.get p).len ≤ m) (hf : (a.get p).len < fuel) (hp : p.val < n)
    (hcur : (a.get cur).len = m+1) (he : ∀ d,(a.get cur).next d=none) (hc : cur.val=n) :
    Inv (walkA a cur c fuel p).1.toFun (n+1) (m+1) cur := by
  have hh := walkC_ok (cur := cur) (c := c) fuel a.toFun p hi hb hl hf hp hcur he hc
  have hr := congrArg Prod.fst (walkA_refine a cur c fuel p)
  change (walkA a cur c fuel p).1.toFun=(walkC a.toFun cur c fuel p).1 at hr
  rw [hr]
  exact hh.1

theorem redirectA_preserves {n m : ℕ} (a : Arr N) (clone q last : Fin N) (c : Fin 4) (fuel : ℕ) (p : Fin N)
    (hi : Inv a.toFun n m last) (hl : (a.get p).len < (a.get clone).len)
    (hp : p.val < n) (hc : clone.val < n) (hf : (a.get p).len < fuel) :
    Inv (redirectA a clone q c fuel p).1.toFun n m last := by
  have hh := redirectC_inv (clone := clone) (q := q) (c := c) fuel a.toFun p hi hl hp hc hf
  have hr := congrArg Prod.fst (redirectA_refine a clone q c fuel p)
  change (redirectA a clone q c fuel p).1.toFun=(redirectC a.toFun clone q c fuel p).1 at hr
  rw [hr]
  exact hh

#print axioms pushA_refine
#print axioms setLinkA_refine
#print axioms cloneA_refine
#print axioms walkA_preserves
#print axioms redirectA_preserves
#print axioms setTransA_refine
#print axioms walkA_refine
#print axioms redirectA_refine
end AssemblyP1.CleanSuffixArrayWalk
