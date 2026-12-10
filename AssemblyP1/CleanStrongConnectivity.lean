import AssemblyP1.CleanDenseReachability
import AssemblyP1.CleanDenseConnectivity

/-! Two array-mark searches test strong connectivity of the incident
vertices. This stronger guard excludes connected but unrealizable
read supports, without any additional asymptotic cost. -/
namespace AssemblyP1.CleanStrongConnectivity
open Finset OrientedRigidity PopulationReduction
open CleanDenseAdjacency CleanDenseReachability
variable {m E : ℕ}

def dirNeighbors (tail head : Fin E → Fin m) : Fin m → List (Fin m) :=
  let out := rows tail
  fun v => (row out v).map head

theorem mem_dir (tail head : Fin E → Fin m) (v w : Fin m) :
    w∈dirNeighbors tail head v ↔ ∃ e,tail e=v ∧ head e=w := by
  unfold dirNeighbors
  simp only [List.mem_map,mem_row]

theorem dir_degree (tail head : Fin E → Fin m) (d : ℕ)
    (hd : ∀ v : Fin m,(row (rows tail) v).length≤ d) (v : Fin m) :
    (dirNeighbors tail head v).length≤ d := by
  unfold dirNeighbors
  simpa only [List.length_map] using hd v

theorem reach_dir (tail head : Fin E → Fin m) {u v : Fin m} :
    Reach (dirNeighbors tail head) u v ↔ Reachable tail head Finset.univ u v := by
  constructor
  · intro hr
    induction hr with
    | refl => exact Reachable.refl _
    | tail hr hs ih =>
      obtain ⟨e,ht,hh⟩ := (mem_dir tail head _ _).mp hs
      exact Reachable.step e ih (Finset.mem_univ _) ht hh
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | step e hr he ht hh ih =>
      exact Relation.ReflTransGen.tail ih ((mem_dir tail head _ _).mpr ⟨e,ht,hh⟩)

theorem reverse_reach (tail head : Fin E → Fin m) {u v : Fin m}
    (h : Reach (dirNeighbors tail head) u v) :
    Reach (dirNeighbors head tail) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hr hs ih =>
    obtain ⟨e,ht,hh⟩ := (mem_dir tail head _ _).mp hs
    exact (Relation.ReflTransGen.single ((mem_dir head tail _ _).mpr ⟨e,hh,ht⟩)).trans ih

def Incident (tail head : Fin E → Fin m) (v : Fin m) : Prop :=
  ∃ e,tail e=v ∨ head e=v

def Strong (tail head : Fin E → Fin m) : Prop :=
  ∀ u v,Incident tail head u → Incident tail head v →
    Reachable tail head Finset.univ u v

def allIncident (tail head : Fin E → Fin m) (s : State m) : Bool :=
  (List.finRange E).all (fun e => seen s (tail e) && seen s (head e))

theorem allIncident_iff (tail head : Fin E → Fin m) (s : State m) :
    allIncident tail head s=true ↔ ∀ v,Incident tail head v → seen s v=true := by
  unfold allIncident
  rw [List.all_eq_true]
  constructor
  · intro h v hv
    obtain ⟨e,he⟩ := hv
    have hh := Bool.and_eq_true_iff.mp (h e (List.mem_finRange e))
    rcases he with he|he
    · exact he ▸ hh.1
    · exact he ▸ hh.2
  · intro h e _
    exact Bool.and_eq_true_iff.mpr ⟨h _ ⟨e,Or.inl rfl⟩,h _ ⟨e,Or.inr rfl⟩⟩

def strongCheck (tail head : Fin E → Fin m) : Bool :=
  if he : 0< E then
    let root := tail ⟨0,he⟩
    let out := rows tail
    let inc := rows head
    allIncident tail head (visit (fun v => (row out v).map head) 4 root) &&
    allIncident tail head (visit (fun v => (row inc v).map tail) 4 root)
  else false

theorem strongCheck_iff (tail head : Fin E → Fin m) (he : 0< E)
    (ht : ∀ v : Fin m,(row (rows tail) v).length≤ 4)
    (hh : ∀ v : Fin m,(row (rows head) v).length≤ 4) :
    strongCheck tail head=true ↔ Strong tail head := by
  unfold strongCheck
  rw [dite_eq_left he]
  dsimp only
  rw [Bool.and_eq_true_iff,allIncident_iff,allIncident_iff]
  let root := tail ⟨0,he⟩
  have hr : Incident tail head root := ⟨⟨0,he⟩,Or.inl rfl⟩
  have h1 (v : Fin m) := visit_correct (dirNeighbors tail head) 4
    (dir_degree tail head 4 ht) root v
  have h2 (v : Fin m) := visit_correct (dirNeighbors head tail) 4
    (dir_degree head tail 4 hh) root v
  constructor
  · rintro ⟨hf,hb⟩ u v hu hv
    apply (reach_dir tail head).mp
    have hru := reverse_reach head tail ((h2 u).mp (hb u hu))
    have hrv := (h1 v).mp (hf v hv)
    exact hru.trans hrv
  · intro hs
    refine ⟨?_,?_⟩
    · intro v hv
      exact (h1 v).mpr ((reach_dir tail head).mpr (hs root v hr hv))
    · intro v hv
      exact (h2 v).mpr (reverse_reach tail head ((reach_dir tail head).mpr (hs v root hv hr)))

theorem strong_weak (tail head : Fin E → Fin m) (hs : Strong tail head) :
    WeakConn tail head Finset.univ := by
  intro u v hu hv
  obtain ⟨e,_,he⟩ := hu
  obtain ⟨f,_,hf⟩ := hv
  exact reachable_to_upath tail head Finset.Subset.rfl (hs u v ⟨e,he⟩ ⟨f,hf⟩)

#print axioms strongCheck_iff
#print axioms strong_weak
end AssemblyP1.CleanStrongConnectivity
