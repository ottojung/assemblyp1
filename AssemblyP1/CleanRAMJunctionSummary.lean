import AssemblyP1.CleanLocalJunctions

/-! A two-word streaming summary for a node's incident edge IDs.
Zero is the empty last-edge sentinel; actual IDs are encoded as e+1.
The varied bit is monotone, and is equivalent to the source bucket test. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMJunctionSummary
open CleanLocalJunctions

structure Summary where
  last : ℕ
  varied : Bool
deriving DecidableEq

def empty : Summary := ⟨0,false⟩

def push (c : Summary) (e : ℕ) : Summary :=
  ⟨e+1,c.varied || (c.last != 0 && c.last != e+1)⟩

def summarize : List ℕ → Summary
  | [] => empty
  | e::es => push (summarize es) e

theorem last_cons (e : ℕ) (es : List ℕ) : (summarize (e::es)).last=e+1 := rfl

theorem varied_iff (es : List ℕ) :
    (summarize es).varied=true ↔ ∃ e∈es,∃ f∈es,e≠f := by
  induction es with
  | nil => simp [summarize,empty]
  | cons e es ih =>
    cases es with
    | nil => simp [summarize,push,empty]
    | cons f fs =>
      change ((summarize (f::fs)).varied || ((f+1 != 0) && (f+1 != e+1)))=true ↔ _
      simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,ne_eq,Nat.succ_ne_zero,not_false_eq_true,true_and,Nat.add_right_cancel_iff,ih]
      constructor
      · rintro (⟨a,ha,b,hb,hab⟩|hne)
        · exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,hab⟩
        · exact ⟨f,by simp,e,by simp,hne⟩
      · rintro ⟨a,ha,b,hb,hab⟩
        by_cases hfe : f=e
        · subst f
          have ha' : a∈e::fs := by simpa using ha
          have hb' : b∈e::fs := by simpa using hb
          exact Or.inl ⟨a,ha',b,hb',hab⟩
        · exact Or.inr hfe

abbrev Pair := ℕ×ℕ

def cell (xs : List Pair) (v : ℕ) : Summary :=
  summarize ((xs.filter (fun p=>p.1==v)).map Prod.snd)

theorem cell_nil (v : ℕ) : cell [] v=empty := rfl

theorem cell_cons (xs : List Pair) (p : Pair) (v : ℕ) :
    cell (p::xs) v=if p.1=v then push (cell xs v) p.2 else cell xs v := by
  by_cases h : p.1=v <;> simp [cell,h,summarize]

theorem cell_bound (xs : List Pair) (K v : ℕ)
    (hb : ∀ p∈xs,p.2<K) : (cell xs v).last≤K := by
  induction xs with
  | nil => simp [cell, summarize,empty]
  | cons p ps ih =>
    rw [cell_cons]
    split
    · have := hb p (by simp)
      simp [push]
      omega
    · exact ih (fun p hp=>hb p (by simp [hp]))

theorem cell_varied (xs : List Pair) (v : ℕ) :
    (cell xs v).varied=true ↔ ∃ e, (v,e)∈xs ∧ ∃ f,(v,f)∈xs ∧ e≠f := by
  unfold cell
  rw [varied_iff]
  have hm (e : ℕ) : e∈(xs.filter (fun p=>p.1==v)).map Prod.snd ↔ (v,e)∈xs := by
    simp only [List.mem_map,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨⟨a,b⟩,⟨hp,ha⟩,hb⟩
      dsimp at ha hb
      subst a; subst b
      exact hp
    · intro h
      exact ⟨(v,e),⟨h,rfl⟩,rfl⟩
  simp only [hm]

def pairs {G K E : ℕ} (nodes : Fin G → Fin K) (edges : Fin G → Fin E) : List Pair :=
  List.ofFn (fun r=>( (nodes r).val, (edges r).val))

theorem pair_mem {G K E : ℕ} (nodes : Fin G → Fin K) (edges : Fin G → Fin E) (v e : ℕ) :
    (v,e)∈pairs nodes edges ↔ ∃ r,(nodes r).val=v ∧ (edges r).val=e := by
  simp [pairs,Prod.mk.injEq]

theorem flags_eq {G K E : ℕ} (nodes : Fin G → Fin K) (edges : Fin G → Fin E) (v : Fin K) :
    (cell (pairs nodes edges).reverse v.val).varied=(flags nodes edges)[v.val]! := by
  apply Bool.eq_iff_iff.mpr
  rw [cell_varied,flags_at]
  simp only [List.mem_reverse,pair_mem]
  constructor
  · rintro ⟨e,⟨r,hr,he⟩,f,⟨s,hs,hf⟩,hn⟩
    exact ⟨r,Fin.ext hr,s,Fin.ext hs,fun h=>hn (he.symm.trans ((congrArg Fin.val h).trans hf))⟩
  · rintro ⟨r,hr,s,hs,hn⟩
    exact ⟨(edges r).val,⟨r,congrArg Fin.val hr,rfl⟩,(edges s).val,
      ⟨s,congrArg Fin.val hs,rfl⟩,fun h=>hn (Fin.ext h)⟩

#print axioms varied_iff
#print axioms flags_eq
end AssemblyP1.CleanRAMJunctionSummary
