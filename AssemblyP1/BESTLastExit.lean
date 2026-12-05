import AssemblyP1.PopulationReduction

/-! # Last-exit characterization of directed Euler tours

All edges are individually labelled, including loops and parallel edges.
A local queue gives the order in which outgoing edges are used at a vertex.
The last exit from every nonroot vertex must point toward the root.
-/
namespace AssemblyP1.BESTLastExit
open PopulationReduction
open scoped Classical

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable (tail head : E → V)

def outgoing (T : List E) (v : V) : List E := T.filter (fun e => decide (tail e = v))
def incoming (T : List E) (v : V) : List E := T.filter (fun e => decide (head e = v))

def balanced (A : List E) : Prop :=
  ∀ v, (outgoing tail A v).length = (incoming head A v).length

def QueueSystem (A : List E) (q : V → List E) : Prop :=
  ∀ v, (q v).Perm (outgoing tail A v)

/-- A rank exists exactly when following the last-exit edges of active
nonroot vertices is acyclic and leads to the root (in a balanced graph). -/
def LastExitRank (r : V) (q : V → List E) : Prop :=
  ∃ rank : V → ℕ, ∀ v e, v ≠ r → (q v).getLast? = some e → rank (head e) < rank v

omit [DecidableEq E] in
theorem trail_filter_balance {T : List E} {s t : V}
    (h : TrailEnds tail head T s t) (v : V) :
    ((outgoing tail T v).length : ℤ) - (incoming head T v).length =
      (if s=v then 1 else 0) - (if t=v then 1 else 0) := by
  induction h with
  | nil s => simp [outgoing,incoming]
  | cons e T s t hte hT ih =>
    unfold outgoing incoming at ih ⊢
    simp only [List.filter_cons,decide_eq_true_eq,hte]
    split_ifs at ih ⊢ <;> simp_all <;> omega

/-- The prefix uses initial segments of all local queues. -/
def PrefixQueues (q : V → List E) (T : List E) (rem : V → List E) : Prop :=
  ∀ v, q v = outgoing tail T v ++ rem v

omit [DecidableEq E] in
theorem residual_mem {A T : List E} {q rem : V → List E}
    (hA : A.Nodup) (hq : QueueSystem tail A q)
    (hp : PrefixQueues tail q T rem) (v : V) (e : E) :
    e ∈ rem v ↔ e ∈ A ∧ e ∉ T ∧ tail e = v := by
  have hqn : (q v).Nodup := (hq v).nodup_iff.mpr (hA.filter _)
  have hdis : ∀ a ∈ outgoing tail T v, ∀ b ∈ rem v, a ≠ b :=
    (List.nodup_append.mp (hp v ▸ hqn)).2.2
  constructor
  · intro he
    have heq : e ∈ q v := by rw [hp v]; exact List.mem_append.mpr (Or.inr he)
    have hmem := (hq v).mem_iff.mp heq
    have hh : e ∈ A ∧ tail e = v := by simpa [outgoing] using hmem
    refine ⟨hh.1,?_,hh.2⟩
    intro ht
    exact hdis e (by simp [outgoing,ht,hh.2]) e he rfl
  · rintro ⟨ha,ht,hv⟩
    have heq : e ∈ q v := (hq v).mem_iff.mpr (by simp [outgoing,ha,hv])
    rw [hp v,List.mem_append] at heq
    rcases heq with hh | hh
    · exact False.elim (ht ((List.mem_filter.mp hh).1))
    · exact hh

/-- Decompose all edges into a used prefix and the unused set. -/
def unused (A T : List E) : List E := A.filter (fun e => decide (e ∉ T))

theorem unused_perm {A T : List E} (hA : A.Nodup) (hT : T.Nodup)
    (hsub : ∀ e ∈ T, e ∈ A) : (T ++ unused A T).Perm A := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · apply List.nodup_append.mpr
    refine ⟨hT,hA.filter _,?_⟩
    intro a ha b hb h
    subst b
    simp [unused,ha] at hb
  · exact hA
  · ext e
    simp [unused]
    tauto

theorem unused_balance {A T : List E} {r s : V} (hA : A.Nodup)
    (hT : T.Nodup) (hsub : ∀ e ∈ T, e ∈ A)
    (hbal : balanced tail head A) (ht : TrailEnds tail head T r s) (v : V) :
    ((outgoing tail (unused A T) v).length : ℤ) - (incoming head (unused A T) v).length =
      (if s=v then 1 else 0) - (if r=v then 1 else 0) := by
  have hperm := unused_perm hA hT hsub
  have ho := (hperm.filter (fun e => decide (tail e=v))).length_eq
  have hi := (hperm.filter (fun e => decide (head e=v))).length_eq
  simp only [List.filter_append,List.length_append] at ho hi
  change (outgoing tail T v).length + (outgoing tail (unused A T) v).length =
    (outgoing tail A v).length at ho
  change (incoming head T v).length + (incoming head (unused A T) v).length =
    (incoming head A v).length at hi
  have hb := hbal v
  have htrail := trail_filter_balance tail head ht v
  omega

/-- Nonempty residual queue means at least one unused outgoing edge. -/
theorem residual_nonempty_iff {A T : List E} {q rem : V → List E}
    (hA : A.Nodup) (hq : QueueSystem tail A q)
    (hp : PrefixQueues tail q T rem) (v : V) :
    rem v ≠ [] ↔ 0 < (outgoing tail (unused A T) v).length := by
  rw [List.length_pos_iff_ne_nil]
  have he (e : E) : e ∈ rem v ↔ e ∈ outgoing tail (unused A T) v := by
    rw [residual_mem tail hA hq hp]
    simp [outgoing,unused]
    tauto
  constructor <;> intro h hn <;> apply h
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro e hm
    have := (he e).mp hm
    simp [hn] at this
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro e hm
    have := (he e).mpr hm
    simp [hn] at this

/-- If an ordered partial traversal is stuck, it has returned to the root
and has used all edges, provided the last-exit rank condition holds. -/
theorem stuck_complete {A T : List E} {r s : V} {q rem : V → List E}
    (hA : A.Nodup) (hT : T.Nodup) (hsub : ∀ e ∈ T, e ∈ A)
    (hq : QueueSystem tail A q) (hp : PrefixQueues tail q T rem)
    (hbal : balanced tail head A) (htr : TrailEnds tail head T r s)
    (hrank : LastExitRank head r q) (hstuck : rem s = []) :
    s = r ∧ T.Perm A := by
  have hzero : (outgoing tail (unused A T) s).length = 0 := by
    by_contra h
    exact ((residual_nonempty_iff tail hA hq hp s).mpr (Nat.pos_of_ne_zero h)) hstuck
  have hs : s=r := by
    have hb := unused_balance tail head hA hT hsub hbal htr s
    rw [hzero] at hb
    by_contra h
    simp [Ne.symm h] at hb
    omega
  subst s
  obtain ⟨rank,hrank⟩ := hrank
  have hu (v : V) : rem v = [] := by
    by_contra hv
    let P : ℕ → Prop := fun k => ∃ u : V, rank u=k ∧ rem u ≠ []
    have hex : ∃ k, P k := ⟨rank v,v,rfl,hv⟩
    obtain ⟨u,hu,hn⟩ := Nat.find_spec hex
    have hur : u ≠ r := fun h => hn (h.symm ▸ hstuck)
    let e := (rem u).getLast hn
    have hem : e ∈ rem u := List.getLast_mem hn
    have hel : (q u).getLast? = some e := by
      rw [hp u,List.getLast?_append,List.getLast?_eq_some_getLast hn]
      rfl
    have hrlt := hrank u e hur hel
    have he := (residual_mem tail hA hq hp u e).mp hem
    have hem' : e ∈ incoming head (unused A T) (head e) := by
      simp [incoming,unused,he.1,he.2.1]
    have hi : 0 < (incoming head (unused A T) (head e)).length := by
      apply List.length_pos_iff_ne_nil.mpr
      intro hz
      simp [hz] at hem'
    have hb := unused_balance tail head hA hT hsub hbal htr (head e)
    have ho : 0 < (outgoing tail (unused A T) (head e)).length := by omega
    have hrem := (residual_nonempty_iff tail hA hq hp (head e)).mpr ho
    have hmin := Nat.find_min' hex (show P (rank (head e)) from ⟨head e,rfl,hrem⟩)
    omega
  refine ⟨rfl,?_⟩
  apply List.perm_of_nodup_nodup_toFinset_eq hT hA
  ext e
  simp only [List.mem_toFinset]
  constructor
  · exact hsub e
  · intro he
    by_contra hn
    have hmem := (residual_mem tail hA hq hp (tail e) e).mpr ⟨he,hn,rfl⟩
    simp [hu] at hmem

/-- A queue system satisfying the last-exit condition determines at least
one complete directed Euler tour in its prescribed local orders. -/
theorem exists_ordered_tour {A : List E} {r : V} {q : V → List E}
    (hA : A.Nodup) (hbal : balanced tail head A)
    (hq : QueueSystem tail A q) (hrank : LastExitRank head r q) :
    ∃ T : List E, T.Perm A ∧ TrailEnds tail head T r r ∧
      ∀ v, outgoing tail T v = q v := by
  classical
  let P : ℕ → Prop := fun k => ∃ (T : List E) (s : V) (rem : V → List E),
    T.Nodup ∧ (∀ e ∈ T, e ∈ A) ∧ TrailEnds tail head T r s ∧
      PrefixQueues tail q T rem ∧ A.length-T.length=k
  have hex : ∃ k, P k := by
    refine ⟨A.length,[],r,q,by simp,by simp,.nil _,?_,by simp⟩
    intro v
    simp [outgoing]
  obtain ⟨T,s,rem,hT,hsub,htr,hpref,hlen⟩ := Nat.find_spec hex
  have hstuck : rem s = [] := by
    cases he : rem s with
    | nil => rfl
    | cons e rest =>
      exfalso
      have hm : e ∈ rem s := by simp [he]
      obtain ⟨ha,hn,htail⟩ := (residual_mem tail hA hq hpref s e).mp hm
      let T' := T ++ [e]
      let rem' : V → List E := fun v => if v=s then rest else rem v
      have hT' : T'.Nodup := by
        apply List.nodup_append.mpr
        refine ⟨hT,by simp,?_⟩
        intro a hma b hmb hab
        simp at hmb
        subst b
        subst a
        exact hn hma
      have hsub' : ∀ a ∈ T', a ∈ A := by
        intro a hm
        simp only [T',List.mem_append,List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact hsub a hm
        · exact ha
      have hprefix' : PrefixQueues tail q T' rem' := by
        intro v
        rw [hpref v]
        unfold outgoing T' rem'
        rw [List.filter_append,List.append_assoc]
        by_cases hv : v=s
        · subst v
          simp [htail,he]
        · have hne : tail e ≠ v := fun h => hv (h.symm.trans htail)
          simp [hv,hne]
      have hle : T'.length ≤ A.length := by
        rw [← List.toFinset_card_of_nodup hT',← List.toFinset_card_of_nodup hA]
        apply Finset.card_le_card
        intro a ha
        exact List.mem_toFinset.mpr (hsub' a (List.mem_toFinset.mp ha))
      have hmin := Nat.find_min' hex (show P (A.length-T'.length) from
        ⟨T',head e,rem',hT',hsub',trail_append_single tail head htr htail,hprefix',rfl⟩)
      simp only [T',List.length_append,List.length_singleton] at hle hmin
      omega
  obtain ⟨rfl,hperm⟩ := stuck_complete tail head hA hT hsub hq hpref hbal htr hrank hstuck
  refine ⟨T,hperm,htr,?_⟩
  intro v
  have hlength := (hq v).length_eq
  have hlength' := (hperm.filter (fun e => decide (tail e=v))).length_eq
  have hp := congrArg List.length (hpref v)
  change (outgoing tail T v).length = (outgoing tail A v).length at hlength'
  rw [List.length_append] at hp
  have he : rem v = [] := List.length_eq_zero_iff.mp (by omega)
  simpa [he] using (hpref v).symm

omit [DecidableEq E] in
/-- A trail is uniquely determined by its initial vertex and all of its
local orders, regardless of the final vertex. -/
theorem ordered_tour_unique {T U : List E} {r s t : V}
    (hT : TrailEnds tail head T r s) (hU : TrailEnds tail head U r t)
    (h : ∀ v, outgoing tail T v = outgoing tail U v) : T = U := by
  induction hT generalizing U t with
  | nil r =>
    cases hU with
    | nil => rfl
    | cons e U r t he _ =>
      have hh := h (tail e)
      simp [outgoing] at hh
  | cons e T r s he hT ih =>
    cases hU with
    | nil =>
      have hh := h (tail e)
      simp [outgoing] at hh
    | cons f U r t hf hU =>
      have hh := h r
      simp [outgoing,he,hf] at hh
      obtain ⟨hef,_⟩ := hh
      subst f
      congr 1
      apply ih hU
      intro v
      have hv := h v
      by_cases hvr : tail e=v <;> simpa [outgoing,hvr] using hv

omit [DecidableEq V] [DecidableEq E] in
/-- Splitting a trail at a list boundary preserves its endpoints. -/
theorem trail_split {P Q : List E} {r s : V}
    (h : TrailEnds tail head (P++Q) r s) :
    ∃ v, TrailEnds tail head P r v ∧ TrailEnds tail head Q v s := by
  induction P generalizing r with
  | nil => exact ⟨r,.nil _,h⟩
  | cons e P ih =>
    cases h with
    | cons _ _ _ _ he h =>
      obtain ⟨v,hp,hq⟩ := ih h
      exact ⟨v,.cons _ _ _ _ he hp,hq⟩

/-- The number of edges from the last departure from v to the end of T.
Zero denotes no departure. -/
def lastRank (T : List E) (v : V) : ℕ :=
  match T with
  | [] => 0
  | e::es => if outgoing tail es v = [] then
      if tail e=v then es.length+1 else 0
    else lastRank es v

omit [DecidableEq E] in
theorem lastRank_le (T : List E) (v : V) : lastRank tail T v ≤ T.length := by
  induction T with
  | nil => simp [lastRank]
  | cons e es ih =>
    simp only [lastRank,List.length_cons]
    split_ifs <;> omega

omit [DecidableEq E] in
theorem lastRank_suffix {Q : List E} (P : List E) (v : V)
    (hn : outgoing tail Q v ≠ []) :
    lastRank tail (P++Q) v = lastRank tail Q v := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    have he : outgoing tail (P++Q) v ≠ [] := by
      unfold outgoing at hn ⊢
      rw [List.filter_append]
      simp [hn]
    simp only [List.cons_append,lastRank,ite_eq_right he,ih]

omit [DecidableEq E] in
theorem last_exit_split {T : List E} {v : V} {e : E}
    (h : (outgoing tail T v).getLast? = some e) :
    ∃ P Q : List E, T=P++e::Q ∧ tail e=v ∧ outgoing tail Q v=[] := by
  induction T with
  | nil => simp [outgoing] at h
  | cons f T ih =>
    have hfilter : outgoing tail (f::T) v =
        if tail f=v then f::outgoing tail T v else outgoing tail T v := by
      unfold outgoing
      simp only [List.filter_cons,decide_eq_true_eq]
    rw [hfilter] at h
    by_cases hn : outgoing tail T v=[]
    · rw [hn] at h
      split_ifs at h with hf
      · have he : f=e := by simpa using h
        subst f
        exact ⟨[],T,rfl,hf,hn⟩
      · simp at h
    · have hh : (outgoing tail T v).getLast? = some e := by
        split_ifs at h
        · rw [List.getLast?_cons,List.getLast?_eq_some_getLast hn] at h
          rw [List.getLast?_eq_some_getLast hn]
          simpa using h
        · exact h
      obtain ⟨P,Q,he,hv,hQ⟩ := ih hh
      exact ⟨f::P,Q,by simp [he],hv,hQ⟩

omit [DecidableEq E] in
/-- Necessity of the last-exit condition: the last departure from a vertex
other than the root is followed by a later departure from its head, unless
the head is the root. Thus remaining length strictly decreases. -/
theorem tour_last_exit_rank {T : List E} {r : V}
    (h : TrailEnds tail head T r r) :
    LastExitRank head r (outgoing tail T) := by
  refine ⟨fun v => if v=r then 0 else lastRank tail T v,?_⟩
  intro v e hv he
  obtain ⟨P,Q,hT,hte,hQ⟩ := last_exit_split tail he
  have hne : outgoing tail (e::Q) v ≠ [] := by simp [outgoing,hte]
  have hrank : lastRank tail T v = Q.length+1 := by
    rw [hT,lastRank_suffix tail P v hne]
    simp [lastRank,hQ,hte]
  change (if head e=r then 0 else lastRank tail T (head e)) < (if v=r then 0 else lastRank tail T v)
  rw [ite_eq_right hv,hrank]
  by_cases hr : head e=r
  · simp [hr]
  · rw [ite_eq_right hr]
    rw [hT] at h
    obtain ⟨u,_,hs⟩ := trail_split tail head h
    cases hs with
    | cons _ _ _ _ hte' hs =>
      have hQne : outgoing tail Q (head e) ≠ [] := by
        cases hs with
        | nil => exact False.elim (hr rfl)
        | cons f Q _ _ hf _ =>
          simp [outgoing,hf]
      have hT' : T=(P++[e])++Q := by simp [hT,List.append_assoc]
      rw [hT',lastRank_suffix tail (P++[e]) (head e) hQne]
      exact Nat.lt_succ_of_le (lastRank_le tail Q (head e))

theorem ordered_tour_iff {A : List E} {r : V} {q : V → List E}
    (hA : A.Nodup) (hbal : balanced tail head A) :
    (∃! T : List E, T.Perm A ∧ TrailEnds tail head T r r ∧
      ∀ v, outgoing tail T v=q v) ↔
    QueueSystem tail A q ∧ LastExitRank head r q := by
  constructor
  · rintro ⟨T,⟨hp,ht,hq⟩,_⟩
    have he : outgoing tail T=q := funext hq
    refine ⟨?_,he ▸ tour_last_exit_rank tail head ht⟩
    intro v
    rw [← hq v]
    exact hp.filter _
  · rintro ⟨hq,hr⟩
    obtain ⟨T,hp,ht,he⟩ := exists_ordered_tour tail head hA hbal hq hr
    refine ⟨T,⟨hp,ht,he⟩,?_⟩
    rintro U ⟨_,hu,he'⟩
    exact ordered_tour_unique tail head hu ht (fun v => (he' v).trans (he v).symm)

#print axioms ordered_tour_iff
#print axioms exists_ordered_tour
end AssemblyP1.BESTLastExit
