import AssemblyP1.CleanSuffixArrayStep
import AssemblyP1.CleanSuffixAmortized

/-! Actual whole-text construction with a linear-sized state array.
The structural invariant, allocation cap, and preserved prefix-state
lengths are proved here, independently of the endpos semantics. -/
namespace AssemblyP1.CleanSuffixArrayBuild
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixStep CleanSuffixArrayWalk CleanSuffixArrayStep
open CleanSuffixLinkThreshold
variable {N : ℕ} [NeZero N]

theorem initial_inv : Inv (initial N) 1 0 0 := by
  refine ⟨by omega,NeZero.pos N,by simp,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [initial]
  · simp [initial]
  · intro v hv
    simp [initial,hv]
  · intro v
    by_cases h : v=0 <;> simp [initial,h]
  · intro v hv
    have he : v=0 := Fin.ext (by simpa using hv)
    simp [initial,he]
  · intro v c q hv hn
    have he : v=0 := Fin.ext (by simpa using hv)
    simp [initial,he] at hn
  · intro v c q hv hn
    have he : v=0 := Fin.ext (by simpa using hv)
    simp [initial,he] at hn
  · simp [initial]

theorem arr_initial_inv : Inv (Arr.ofFun (initial N)).toFun 1 0 0 := by
  have h : (Arr.ofFun (initial N)).toFun=initial N := by
    funext v
    exact Arr.get_ofFun _ _
  rw [h]
  exact initial_inv

theorem finishA_count (a : Arr N) (p : Fin N) (n m : ℕ) (cur clone : Fin N)
    (c : Fin 4) (rfuel : ℕ) :
    (finishA a p n m cur clone c rfuel).2.1=n+1 ∨
      (finishA a p n m cur clone c rfuel).2.1=n+2 := by
  unfold finishA
  cases (a.get p).next c <;> dsimp only <;> split_ifs <;> simp

theorem finishA_len (a : Arr N) (p : Fin N) (n m : ℕ) (cur clone : Fin N)
    (c : Fin 4) (rfuel : ℕ) (v : Fin N) (hv : v≠clone) :
    ((finishA a p n m cur clone c rfuel).1.get v).len=(a.get v).len := by
  have he := finishA_refine a p n m cur clone c rfuel 0
  have he1 := congrArg Prod.fst he
  change (finishA a p n m cur clone c rfuel).1.toFun=_ at he1
  change ((finishA a p n m cur clone c rfuel).1.toFun v).len=_
  rw [he1]
  unfold extendFinish
  cases hq : (a.toFun p).next c <;> dsimp only <;> split_ifs
  all_goals try rw [setLink_len]
  all_goals try rw [setLink_len]
  all_goals try rfl
  rw [redirectC_len,cloneState_of_ne _ _ _ _ hv]
  rfl

theorem extendA_count (a : Arr N) (last : Fin N) (n m : ℕ) (cur clone : Fin N)
    (c : Fin 4) (wfuel rfuel : ℕ) :
    (extendA a last n m cur clone c wfuel rfuel).2.2.1=n+1 ∨
      (extendA a last n m cur clone c wfuel rfuel).2.2.1=n+2 :=
  finishA_count _ _ _ _ _ _ _ _

theorem extendA_old_len (a : Arr N) (last : Fin N) (n m : ℕ) (cur clone : Fin N)
    (c : Fin 4) (wfuel rfuel : ℕ) (v : Fin N) (hv : v≠cur) (hv' : v≠clone) :
    ((extendA a last n m cur clone c wfuel rfuel).1.get v).len=(a.get v).len := by
  unfold extendA
  dsimp only
  rw [finishA_len _ _ _ _ _ _ _ _ _ hv']
  have h := walkA_refine (pushA a cur m) cur c wfuel last
  have h1 := congrArg Prod.fst h
  change (walkA (pushA a cur m) cur c wfuel last).1.toFun=_ at h1
  change ((walkA (pushA a cur m) cur c wfuel last).1.toFun v).len=_
  rw [h1,walkC_len,pushA_refine,push_of_ne hv]
  rfl

/-- Builder state. Prefix IDs are stored in an append-only array; no
prefix text is copied during the construction. -/
structure Build (N : ℕ) where
  store : Arr N
  last : Fin N
  live : ℕ
  len : ℕ
  ends : Array (Fin N)
  writes : ℕ
  walks : ℕ

def start : Build N := ⟨Arr.ofFun (initial N),0,1,0,#[0],0,0⟩

def step (b : Build N) (c : Fin 4) : Build N :=
  if h : b.live+2≤ N then
    let cur : Fin N := ⟨b.live,by omega⟩
    let clone : Fin N := ⟨b.live+1,by omega⟩
    let r := extendA b.store b.last b.live b.len cur clone c (b.len+1) (b.len+1)
    ⟨r.1,r.2.1,r.2.2.1,b.len+1,b.ends.push r.2.1,b.writes+r.2.2.2.1+r.2.2.2.2,b.walks+r.2.2.2.1⟩
  else b

def Valid (b : Build N) : Prop :=
  Inv b.store.toFun b.live b.len b.last ∧
  b.live≤ 2*b.len+1 ∧ b.ends.size=b.len+1 ∧
  ∀ i : Fin b.ends.size, (b.ends[i]).val <  b.live ∧ (b.store.get b.ends[i]).len=i.val

theorem start_valid : Valid (start : Build N) := by
  refine ⟨arr_initial_inv,by simp [start],by simp [start],?_⟩
  intro i
  have he : i = ⟨0,by simp [start]⟩ := Fin.ext (by have hh := i.isLt; change i.val < 1 at hh; change i.val = 0; omega)
  subst i
  constructor
  · change (0 : Fin N).val < 1
    simp
  · change ((Arr.ofFun (initial N)).get 0).len=0
    rw [Arr.get_ofFun]
    simp [initial]

theorem step_valid (b : Build N) (c : Fin 4) (hb : Valid b) :
    Valid (step b c) := by
  unfold step
  split_ifs with h
  · let cur : Fin N := ⟨b.live,by omega⟩
    let clone : Fin N := ⟨b.live+1,by omega⟩
    let r := extendA b.store b.last b.live b.len cur clone c (b.len+1) (b.len+1)
    have hi := extendA_inv b.store b.last b.live b.len cur clone c (b.len+1) (b.len+1)
      hb.1 rfl rfl h (by omega) (by omega)
    have hc := extendA_count b.store b.last b.live b.len cur clone c (b.len+1) (b.len+1)
    have hr : r.2.1=cur := rfl
    change Valid ⟨r.1,r.2.1,r.2.2.1,b.len+1,b.ends.push r.2.1,_,_⟩
    refine ⟨hi,?_,?_,?_⟩
    · change r.2.2.1≤ 2*(b.len+1)+1
      change r.2.2.1=b.live+1 ∨ r.2.2.1=b.live+2 at hc
      have := hb.2.1
      omega
    · simp [hb.2.2.1]
    · intro i
      change Fin (b.ends.push r.2.1).size at i
      change ((b.ends.push r.2.1)[i.val]).val < r.2.2.1 ∧
        (r.1.get ((b.ends.push r.2.1)[i.val])).len=i.val
      by_cases hp : i.val< b.ends.size
      · have he := hb.2.2.2 ⟨i.val,hp⟩
        change (b.ends[i.val]'hp).val <  b.live ∧ (b.store.get (b.ends[i.val]'hp)).len=i.val at he
        simp only [Array.getElem_push_lt hp]
        constructor
        · change r.2.2.1=b.live+1 ∨ r.2.2.1=b.live+2 at hc
          omega
        · change (r.1.get (b.ends[i.val]'hp)).len=i.val
          rw [extendA_old_len _ _ _ _ _ _ _ _ _ _ (by intro hh; have := congrArg Fin.val hh; simp [cur] at this; omega)
            (by intro hh; have := congrArg Fin.val hh; simp [clone] at this; omega)]
          exact he.2
      · have hv : i.val=b.ends.size := by
          have hh := i.isLt
          simp only [Array.size_push] at hh
          omega
        have hh : (b.ends.push r.2.1)[i.val] = r.2.1 := by
          simp [Array.getElem_push,hv]
        rw [hh]
        refine ⟨hi.last_lt,?_⟩
        change (r.1.toFun r.2.1).len=i.val
        rw [hi.last_len,hv,hb.2.2.1]
  · exact hb

theorem step_len (b : Build N) (c : Fin 4) (h : b.live+2≤ N) :
    (step b c).len=b.len+1 := by simp [step,h]

def buildAux (b : Build N) (xs : List (Fin 4)) : Build N := xs.foldl step b

theorem buildAux_valid (b : Build N) (xs : List (Fin 4)) (hb : Valid b) :
    Valid (buildAux b xs) := by
  induction xs generalizing b with
  | nil => exact hb
  | cons c cs ih => exact ih (step b c) (step_valid b c hb)

theorem buildAux_len (b : Build N) (xs : List (Fin 4)) (hb : Valid b)
    (hcap : 2*(b.len+xs.length)+1≤ N) :
    (buildAux b xs).len=b.len+xs.length := by
  induction xs generalizing b with
  | nil => simp [buildAux]
  | cons c cs ih =>
    have hs : b.live+2≤ N := by
      have := hb.2.1
      simp at hcap
      omega
    have hlen := step_len b c hs
    have hv := step_valid b c hb
    have hh := ih (step b c) hv (by rw [hlen]; simp at hcap; omega)
    simp only [buildAux,List.foldl_cons,List.length_cons] at *
    omega

def build (xs : List (Fin 4)) : Build (2*xs.length+1) := by
  letI : NeZero (2*xs.length+1) := ⟨by omega⟩
  exact buildAux start xs

theorem build_valid (xs : List (Fin 4)) :
    letI : NeZero (2*xs.length+1) := ⟨by omega⟩
    Valid (build xs) ∧ (build xs).len=xs.length := by
  letI : NeZero (2*xs.length+1) := ⟨by omega⟩
  refine ⟨buildAux_valid _ _ start_valid,?_⟩
  have h := buildAux_len (start : Build (2*xs.length+1)) xs start_valid (by simp [start])
  simpa only [build,start,Nat.zero_add] using h

open CleanSuffixAmortized

/-- New transition slots are charged at most once over the whole actual
array build, regardless of its input. Redirections are a separate cost. -/
theorem step_walk_bound (b : Build N) (c : Fin 4) (hb : Valid b) :
    (step b c).walks + (presentTrans b.store.toFun b.live).card ≤
      b.walks + (presentTrans (step b c).store.toFun (step b c).live).card := by
  unfold step
  split_ifs with hc
  · let cur : Fin N := ⟨b.live,by omega⟩
    let clone : Fin N := ⟨b.live+1,by omega⟩
    let r := extendA b.store b.last b.live b.len cur clone c (b.len+1) (b.len+1)
    have h := extendC_card_ge (c := c) b.store.toFun b.last (b.len+1) (b.len+1)
      hb.1 (cur := cur) (clone := clone) rfl rfl
    have he := extendA_refine b.store b.last b.live b.len cur clone c (b.len+1) (b.len+1)
    dsimp only at he
    rw [←he] at h
    change (presentTrans b.store.toFun b.live).card+r.2.2.2.1 ≤
      (presentTrans r.1.toFun r.2.2.1).card at h
    change b.walks+r.2.2.2.1+(presentTrans b.store.toFun b.live).card ≤
      b.walks+(presentTrans r.1.toFun r.2.2.1).card
    omega
  · exact le_rfl

theorem fold_walk_bound (b : Build N) (xs : List (Fin 4)) (hb : Valid b) :
    (buildAux b xs).walks + (presentTrans b.store.toFun b.live).card ≤
      b.walks + (presentTrans (buildAux b xs).store.toFun (buildAux b xs).live).card := by
  induction xs generalizing b with
  | nil => exact le_rfl
  | cons c cs ih =>
    have h := step_walk_bound b c hb
    have hh := ih (step b c) (step_valid b c hb)
    change (buildAux (step b c) cs).walks + (presentTrans b.store.toFun b.live).card ≤
      b.walks + (presentTrans (buildAux (step b c) cs).store.toFun (buildAux (step b c) cs).live).card
    omega

theorem build_walk_bound (xs : List (Fin 4)) :
    (build xs).walks ≤ 4*(2*xs.length+1) := by
  letI : NeZero (2*xs.length+1) := ⟨by omega⟩
  have h := fold_walk_bound (start : Build (2*xs.length+1)) xs start_valid
  have hv := (build_valid xs).1
  have hl := hv.2.1
  have hlen := (build_valid xs).2
  rw [hlen] at hl
  have hc := card_presentTrans_le (build xs).store.toFun (build xs).live hv.1.n_le
  change (build xs).walks+(presentTrans (start : Build (2*xs.length+1)).store.toFun 1).card ≤
    0+(presentTrans (build xs).store.toFun (build xs).live).card at h
  omega

#print axioms build_walk_bound
#print axioms build_valid
end AssemblyP1.CleanSuffixArrayBuild
