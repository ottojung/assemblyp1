import AssemblyP1.BESTOrderCount

/-! # Directed labelled BEST enumeration

Count directed Euler tours rooted at a vertex by their last-exit trees
and the freely permutable local edge orders. Tree edges are individual
labelled copies, so this counts weighted arborescences in a multigraph.
-/
namespace AssemblyP1.BESTCount
open BESTLastExit BESTOrderCount PopulationReduction
open scoped Classical BigOperators
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (tail head : E → V)

def RootedTour (A : List E) (r : V) :=
  {l : Ordering A // TrailEnds tail head l.val r r}

noncomputable instance (A : List E) (r : V) : Fintype (RootedTour tail head A r) := by
  unfold RootedTour
  infer_instance

abbrev Queues (A : List E) := (v : V) → Ordering (outgoing tail A v)

def GoodQueues (A : List E) (r : V) :=
  {q : Queues tail A // LastExitRank head r (fun v => (q v).val)}

noncomputable instance (A : List E) (r : V) : Fintype (GoodQueues tail head A r) := by
  unfold GoodQueues
  infer_instance

noncomputable def tourToQueues {A : List E} {r : V}
    (T : RootedTour tail head A r) : GoodQueues tail head A r :=
  ⟨fun v => ⟨outgoing tail T.val.val v,T.val.property.filter _⟩,
    tour_last_exit_rank tail head T.property⟩

/-- The last-exit characterization is a genuine bijection, not just an
existence result. -/
noncomputable def tourEquivQueues (A : List E) (r : V)
    (hA : A.Nodup) (hbal : balanced tail head A) :
    RootedTour tail head A r ≃ GoodQueues tail head A r := by
  apply Equiv.ofBijective (tourToQueues tail head)
  constructor
  · intro S T h
    apply Subtype.ext
    apply Subtype.ext
    apply ordered_tour_unique tail head S.property T.property
    intro v
    exact congrArg (fun q : GoodQueues tail head A r => (q.val v).val) h
  · intro q
    obtain ⟨T,hp,ht,hq⟩ := exists_ordered_tour tail head hA hbal
      (fun v => (q.val v).property) q.property
    refine ⟨⟨⟨T,hp⟩,ht⟩,?_⟩
    apply Subtype.ext
    funext v
    apply Subtype.ext
    exact hq v

/-- Nonroot vertices incident to positive outgoing capacity. -/
def Active (A : List E) (r v : V) : Prop := v ≠ r ∧ outgoing tail A v ≠ []

abbrev ActiveVertex (A : List E) (r : V) := {v : V // Active tail A r v}

abbrev ExitChoice (A : List E) (r : V) :=
  (v : ActiveVertex tail A r) → {e : E // e ∈ outgoing tail A v.val}

def TreeRank {A : List E} {r : V} (t : ExitChoice tail A r) : Prop :=
  ∃ rank : V → ℕ, ∀ v : ActiveVertex tail A r,
    rank (head (t v).val) < rank v.val

/-- A labelled in-arborescence: exactly one selected outgoing edge at
each active nonroot vertex, with a decreasing rank certificate.
The root is excluded from the choice. -/
def ExitTree (A : List E) (r : V) :=
  {t : ExitChoice tail A r // TreeRank tail head t}

noncomputable instance (A : List E) (r : V) : Fintype (ExitTree tail head A r) := by
  unfold ExitTree
  infer_instance

noncomputable def treeOfQueues {A : List E} {r : V}
    (q : GoodQueues tail head A r) : ExitTree tail head A r := by
  have hne (v : ActiveVertex tail A r) : (q.val v.val).val ≠ [] := by
    intro h
    have hp := (q.val v.val).property
    rw [h] at hp
    exact v.property.2 hp.nil_eq.symm
  let t : ExitChoice tail A r := fun v =>
    ⟨(q.val v.val).val.getLast (hne v),
      (q.val v.val).property.mem_iff.mp (List.getLast_mem (hne v))⟩
  refine ⟨t,?_⟩
  obtain ⟨rank,hr⟩ := q.property
  exact ⟨rank,fun v => hr v.val (t v).val v.property.1 (List.getLast?_eq_some_getLast (hne v))⟩

/-- A local order compatible with the prescribed tree, where there is
no last-edge restriction at the root or at an inactive vertex. -/
def CompatibleOrder {A : List E} {r : V} (t : ExitTree tail head A r) (v : V) :=
  {l : Ordering (outgoing tail A v) //
    ∀ hv : Active tail A r v, l.val.getLast? = some (t.val ⟨v,hv⟩).val}

noncomputable instance {A : List E} {r : V} (t : ExitTree tail head A r) (v : V) :
    Fintype (CompatibleOrder tail head t v) := by
  unfold CompatibleOrder
  infer_instance

abbrev TreeOrders {A : List E} {r : V} (t : ExitTree tail head A r) :=
  (v : V) → CompatibleOrder tail head t v

noncomputable def queuesToTreeOrders {A : List E} {r : V}
    (q : GoodQueues tail head A r) :
    (t : ExitTree tail head A r) × TreeOrders tail head t :=
  ⟨treeOfQueues tail head q,fun v => ⟨q.val v,fun hv => by
    change (q.val v).val.getLast? = some ((q.val v).val.getLast _)
    exact List.getLast?_eq_some_getLast _⟩⟩

noncomputable def treeOrdersToQueues {A : List E} {r : V}
    (z : (t : ExitTree tail head A r) × TreeOrders tail head t) :
    GoodQueues tail head A r := by
  refine ⟨fun v => (z.2 v).val,?_⟩
  obtain ⟨rank,hrank⟩ := z.1.property
  refine ⟨rank,?_⟩
  intro v e hvr he
  have ha : Active tail A r v := by
    refine ⟨hvr,?_⟩
    intro h
    have hp : (z.2 v).val.val.Perm [] := (z.2 v).val.property.trans (by rw [h])
    have hz := hp.eq_nil
    change (z.2 v).val.val.getLast? = some e at he
    rw [hz] at he
    contradiction
  have he' := (z.2 v).property ha
  change (z.2 v).val.val.getLast? = some e at he
  have heq : e = (z.1.val ⟨v,ha⟩).val := Option.some.inj (he.symm.trans he')
  rw [heq]
  exact hrank ⟨v,ha⟩

noncomputable def queuesEquivTrees (A : List E) (r : V) :
    GoodQueues tail head A r ≃ ((t : ExitTree tail head A r) × TreeOrders tail head t) := by
  refine ⟨queuesToTreeOrders tail head,treeOrdersToQueues tail head,?_,?_⟩
  · intro q
    apply Subtype.ext
    rfl
  · rintro ⟨t,o⟩
    have he : treeOfQueues tail head (treeOrdersToQueues tail head ⟨t,o⟩) = t := by
      apply Subtype.ext
      funext v
      apply Subtype.ext
      have h1 := (o v.val).property v.property
      change (o v.val).val.val.getLast? = some (t.val v).val at h1
      change (o v.val).val.val.getLast _ = (t.val v).val
      exact Option.some.inj ((List.getLast?_eq_some_getLast _).symm.trans h1)
    apply Sigma.ext he
    have aux (x y : ExitTree tail head A r) (u : TreeOrders tail head x)
        (v : TreeOrders tail head y) (h : x=y)
        (hv : ∀ j, (u j).val = (v j).val) : HEq u v := by
      subst y
      apply heq_of_eq
      funext j
      exact Subtype.ext (hv j)
    exact aux _ _ _ _ he (fun _ => rfl)

def degree (A : List E) (v : V) : ℕ := (outgoing tail A v).length

omit [Fintype V] in
/-- Number of ways to order all exits for a given tree at v. -/
theorem card_compatible_order {A : List E} {r : V} (hA : A.Nodup)
    (t : ExitTree tail head A r) (v : V) :
    Fintype.card (CompatibleOrder tail head t v) =
      if v=r then (degree tail A v).factorial else (degree tail A v-1).factorial := by
  have hnd : (outgoing tail A v).Nodup := hA.filter _
  by_cases hv : Active tail A r v
  · let e := (t.val ⟨v,hv⟩).val
    let eq : CompatibleOrder tail head t v ≃ LastOrdering (outgoing tail A v) e :=
      ⟨fun l => ⟨l.val,l.property hv⟩,
        fun l => ⟨l.val,fun _ => l.property⟩,
        fun _ => rfl,fun _ => rfl⟩
    have hem : e ∈ outgoing tail A v := (t.val ⟨v,hv⟩).property
    rw [Fintype.card_congr eq,card_last_ordering _ hnd e hem,ite_eq_right hv.1]
    rfl
  · let eq : CompatibleOrder tail head t v ≃ Ordering (outgoing tail A v) :=
      ⟨Subtype.val,fun l => ⟨l,fun h => False.elim (hv h)⟩,fun _ => rfl,fun _ => rfl⟩
    rw [Fintype.card_congr eq,card_ordering _ hnd]
    by_cases hvr : v=r
    · rw [ite_eq_left hvr]
      rfl
    · rw [ite_eq_right hvr]
      have hz : outgoing tail A v=[] := by
        by_contra hn
        exact hv ⟨hvr,hn⟩
      simp [degree,hz]

/-- Classical directed labelled BEST theorem, with the weighted tree
count represented by the finite type of labelled last-exit trees. -/
theorem rooted_tour_count (A : List E) (r : V) (hA : A.Nodup)
    (hbal : balanced tail head A) :
    Fintype.card (RootedTour tail head A r) =
      Fintype.card (ExitTree tail head A r) *
        ∏ v, if v=r then (degree tail A v).factorial else (degree tail A v-1).factorial := by
  rw [Fintype.card_congr (tourEquivQueues tail head A r hA hbal),
    Fintype.card_congr (queuesEquivTrees tail head A r),Fintype.card_sigma]
  have he (t : ExitTree tail head A r) : Fintype.card (TreeOrders tail head t) =
      ∏ v, if v=r then (degree tail A v).factorial else (degree tail A v-1).factorial := by
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl (fun v _ => card_compatible_order tail head hA t v)
  simp_rw [he]
  simp

#print axioms rooted_tour_count
end AssemblyP1.BESTCount
