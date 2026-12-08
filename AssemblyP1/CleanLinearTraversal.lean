import AssemblyP1.CleanSupportRepresentatives

/-!
# Linear support representative traversal (Milestone 1, #506)

Forward propagation from junction seeds over explicitly indexed edges:
`succ E w` is the unique edge starting at `winSuffix w` when that vertex is
not a junction, and `none` otherwise.  Iterating `succ` from the seeds
(edges with junction tails) assigns every edge exactly one representative;
no edge is ever revisited.

Main contract, for every genome `D` with `supportEdges D L = E`:

- `succIt_count`: if `succIt E n s = some w` then
  `readCount D L w = readCount D L s` (representatives preserve counts);
- `seg_cover`: every `w ∈ E` lies on the chain of some seed `s`;
- `segEdge_bijective`: `(s, n) ↦ succIt E n s` is a bijection from the
  disjoint chain segments onto `E`, so `∑_s segLen s = E.card`
  (`visits_eq_card`): the traversal performs exactly `|E|` edge visits.

This is an explicit executable indexed-graph contract; it does not claim a
complete primitive-string verification on its own.  All statements are
kernel-checked with only `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanLinearTraversal

open Finset OrientedRigidity
open AssemblyP1.SourceFaithfulIs
open AssemblyP1.ResearchQuestions
open AssemblyP1.ExactReadLikelihood
open AssemblyP1.CleanAllLengthsStructure
open AssemblyP1.CleanJunctionRepresentatives
open AssemblyP1.CleanSupportRepresentatives
open scoped Classical BigOperators

variable (L : ℕ) (E : Finset (DNARead L)) {D : DNAGenome}

/-! ## Indexed forward and backward steps -/

/-- Forward step: the unique out-edge at a non-junction head. -/
noncomputable def succ (w : DNARead L) : Option (DNARead L) :=
  if winSuffix w ∈ supJunctions L E then none
  else if h : (E.filter (fun u => winPrefix u = winSuffix w)).card = 1 then
    some (Classical.choose (Finset.card_eq_one.mp h))
  else none

/-- Backward step: the unique in-edge at a non-junction tail. -/
noncomputable def pred (w : DNARead L) : Option (DNARead L) :=
  if winPrefix w ∈ supJunctions L E then none
  else if h : (E.filter (fun u => winSuffix u = winPrefix w)).card = 1 then
    some (Classical.choose (Finset.card_eq_one.mp h))
  else none

theorem succ_spec {w u : DNARead L} (h : succ L E w = some u) :
    u ∈ E ∧ winPrefix u = winSuffix w := by
  unfold succ at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · rename_i hcard
      simp only [Option.some.injEq] at h
      subst h
      have hmem : Classical.choose (Finset.card_eq_one.mp hcard)
          ∈ E.filter (fun u => winPrefix u = winSuffix w) := by
        have hself : Classical.choose (Finset.card_eq_one.mp hcard)
            ∈ {Classical.choose (Finset.card_eq_one.mp hcard)} :=
          Finset.mem_singleton_self _
        rwa [← Classical.choose_spec (Finset.card_eq_one.mp hcard)] at hself
      exact ⟨(Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2⟩
    · exact absurd h (by simp)

theorem pred_spec {w p : DNARead L} (h : pred L E w = some p) :
    p ∈ E ∧ winSuffix p = winPrefix w := by
  unfold pred at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · rename_i hcard
      simp only [Option.some.injEq] at h
      subst h
      have hmem : Classical.choose (Finset.card_eq_one.mp hcard)
          ∈ E.filter (fun u => winSuffix u = winPrefix w) := by
        have hself : Classical.choose (Finset.card_eq_one.mp hcard)
            ∈ {Classical.choose (Finset.card_eq_one.mp hcard)} :=
          Finset.mem_singleton_self _
        rwa [← Classical.choose_spec (Finset.card_eq_one.mp hcard)] at hself
      exact ⟨(Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2⟩
    · exact absurd h (by simp)

/-- A vertex with a positive out-fiber is in `supVerts`. -/
theorem mem_supVerts_of_out {v : Fin (L - 1) → DNA}
    (h : 1 ≤ supOutDeg L E v) : v ∈ supVerts L E := by
  unfold supVerts
  apply Finset.mem_image.mpr
  unfold supOutDeg at h
  obtain ⟨w, hw⟩ := Finset.card_pos.mp h
  exact ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩

theorem outDeg_eq_one {v : Fin (L - 1) → DNA}
    (hge : 1 ≤ supOutDeg L E v) (hJ : v ∉ supJunctions L E) :
    supOutDeg L E v = 1 := by
  have hv : v ∈ supVerts L E := mem_supVerts_of_out L E hge
  have hne : ¬ 1 < supOutDeg L E v := by
    intro hlt
    apply hJ
    unfold supJunctions
    exact Finset.mem_filter.mpr ⟨hv, Or.inl (by omega)⟩
  omega

theorem inDeg_eq_one {v : Fin (L - 1) → DNA}
    (hv : v ∈ supVerts L E) (hge : 1 ≤ supInDeg L E v)
    (hJ : v ∉ supJunctions L E) :
    supInDeg L E v = 1 := by
  have hne : ¬ 1 < supInDeg L E v := by
    intro hlt
    apply hJ
    unfold supJunctions
    exact Finset.mem_filter.mpr ⟨hv, Or.inr (by omega)⟩
  omega

/-- The forward step is the inverse of the backward step. -/
theorem pred_succ {w u : DNARead L} (h : succ L E w = some u) (hw : w ∈ E) :
    pred L E u = some w := by
  obtain ⟨huE, hpu⟩ := succ_spec L E h
  have hnotJ : winPrefix u ∉ supJunctions L E := by
    intro hJ
    have hnone : succ L E w = none := by
      unfold succ
      rw [ite_eq_left (hpu ▸ hJ)]
    rw [hnone] at h
    exact absurd h (by simp)
  have hcard : (E.filter (fun x => winSuffix x = winPrefix u)).card = 1 := by
    have hpos : 1 ≤ supInDeg L E (winPrefix u) := by
      unfold supInDeg
      exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hpu.symm⟩⟩
    have h1 : supInDeg L E (winPrefix u) = 1 :=
      inDeg_eq_one L E (by unfold supVerts; exact Finset.mem_image.mpr ⟨u, huE, rfl⟩) hpos hnotJ
    unfold supInDeg at h1
    exact h1
  by_cases hc : (E.filter (fun x => winSuffix x = winPrefix u)).card = 1
  · have hval : pred L E u = some (Classical.choose (Finset.card_eq_one.mp hc)) := by
      unfold pred
      rw [ite_eq_right hnotJ, dite_eq_left hc]
    rw [hval]
    congr 1
    have hwF : w ∈ E.filter (fun y => winSuffix y = winPrefix u) :=
      Finset.mem_filter.mpr ⟨hw, hpu.symm⟩
    have hspec := Classical.choose_spec (Finset.card_eq_one.mp hc)
    rw [hspec] at hwF
    exact (Finset.mem_singleton.mp hwF).symm
  · exact absurd hcard hc

/-- The backward step is the inverse of the forward step. -/
theorem succ_pred {w p : DNARead L} (h : pred L E w = some p) (hw : w ∈ E) :
    succ L E p = some w := by
  obtain ⟨hpE, hsp⟩ := pred_spec L E h
  have hnotJ : winSuffix p ∉ supJunctions L E := by
    intro hJ
    have hnone : pred L E w = none := by
      unfold pred
      rw [ite_eq_left (hsp ▸ hJ)]
    rw [hnone] at h
    exact absurd h (by simp)
  have hcard : (E.filter (fun x => winPrefix x = winSuffix p)).card = 1 := by
    have hpos : 1 ≤ supOutDeg L E (winSuffix p) := by
      unfold supOutDeg
      exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hsp.symm⟩⟩
    have h1 : supOutDeg L E (winSuffix p) = 1 := outDeg_eq_one L E hpos hnotJ
    unfold supOutDeg at h1
    exact h1
  by_cases hc : (E.filter (fun x => winPrefix x = winSuffix p)).card = 1
  · have hval : succ L E p = some (Classical.choose (Finset.card_eq_one.mp hc)) := by
      unfold succ
      rw [ite_eq_right hnotJ, dite_eq_left hc]
    rw [hval]
    congr 1
    have hwF : w ∈ E.filter (fun y => winPrefix y = winSuffix p) :=
      Finset.mem_filter.mpr ⟨hw, hsp.symm⟩
    have hspec := Classical.choose_spec (Finset.card_eq_one.mp hc)
    rw [hspec] at hwF
    exact (Finset.mem_singleton.mp hwF).symm
  · exact absurd hcard hc

/-! ## Iterated steps -/

/-- `n` forward steps. -/
noncomputable def succIt : ℕ → DNARead L → Option (DNARead L)
  | 0, w => some w
  | k + 1, w => (succ L E w).bind (fun u => succIt k u)

/-- `n` backward steps. -/
noncomputable def predIt : ℕ → DNARead L → Option (DNARead L)
  | 0, w => some w
  | k + 1, w => (pred L E w).bind (fun u => predIt k u)

@[simp] theorem succIt_zero (w : DNARead L) : succIt L E 0 w = some w := rfl

theorem succIt_succ (k : ℕ) (w : DNARead L) :
    succIt L E (k + 1) w = (succ L E w).bind (fun u => succIt L E k u) := rfl

@[simp] theorem predIt_zero (w : DNARead L) : predIt L E 0 w = some w := rfl

theorem predIt_succ (k : ℕ) (w : DNARead L) :
    predIt L E (k + 1) w = (pred L E w).bind (fun u => predIt L E k u) := rfl

theorem succIt_add : ∀ (n m : ℕ) (w : DNARead L),
    succIt L E (n + m) w = (succIt L E n w).bind (fun u => succIt L E m u) := by
  intro n
  induction n with
  | zero =>
    intro m w
    simp [succIt]
  | succ k ih =>
    intro m w
    have h1 : (k + 1) + m = (k + m) + 1 := by omega
    rw [h1, succIt_succ, succIt_succ L E k w, Option.bind_assoc]
    congr 1
    funext u
    exact ih m u

theorem predIt_add : ∀ (n m : ℕ) (w : DNARead L),
    predIt L E (n + m) w = (predIt L E n w).bind (fun u => predIt L E m u) := by
  intro n
  induction n with
  | zero =>
    intro m w
    simp [predIt]
  | succ k ih =>
    intro m w
    have h1 : (k + 1) + m = (k + m) + 1 := by omega
    rw [h1, predIt_succ, predIt_succ L E k w, Option.bind_assoc]
    congr 1
    funext u
    exact ih m u

/-- A forward iterate of a positive edge is a positive edge. -/
theorem succIt_mem : ∀ (n : ℕ) (s w : DNARead L), s ∈ E →
    succIt L E n s = some w → w ∈ E := by
  intro n
  induction n with
  | zero =>
    intro s w hw h
    rw [succIt_zero] at h
    exact Option.some.inj h ▸ hw
  | succ k ih =>
    intro s w hw h
    rw [succIt_succ] at h
    cases hk : succ L E s with
    | none =>
      rw [hk] at h
      exact absurd h (by simp)
    | some u =>
      rw [hk] at h
      exact ih u w (succ_spec L E hk).1 h

/-- A backward iterate of a positive edge is a positive edge. -/
theorem predIt_mem : ∀ (n : ℕ) (s w : DNARead L), s ∈ E →
    predIt L E n s = some w → w ∈ E := by
  intro n
  induction n with
  | zero =>
    intro s w hw h
    rw [predIt_zero] at h
    exact Option.some.inj h ▸ hw
  | succ k ih =>
    intro s w hw h
    rw [predIt_succ] at h
    cases hk : pred L E s with
    | none =>
      rw [hk] at h
      exact absurd h (by simp)
    | some u =>
      rw [hk] at h
      exact ih u w (pred_spec L E hk).1 h

/-- Backward-then-forward round trip. -/
theorem predIt_succIt : ∀ (n : ℕ) (s w : DNARead L), s ∈ E →
    succIt L E n s = some w → predIt L E n w = some s := by
  intro n
  induction n with
  | zero =>
    intro s w _ h
    rw [succIt_zero] at h
    rw [predIt_zero]
    exact h.symm
  | succ k ih =>
    intro s w hw h
    rw [succIt_succ] at h
    cases hk : succ L E s with
    | none =>
      rw [hk] at h
      exact absurd h (by simp)
    | some u =>
      rw [hk] at h
      have hps : pred L E u = some s := pred_succ L E hk hw
      have hu : u ∈ E := (succ_spec L E hk).1
      have hih : predIt L E k w = some u := ih u w hu h
      have hsum : predIt L E (k + 1) w = (predIt L E k w).bind (fun x => predIt L E 1 x) :=
        predIt_add L E k 1 w
      rw [hsum, hih]
      change predIt L E 1 u = some s
      rw [show (1 : ℕ) = 0 + 1 by omega, predIt_succ, hps]
      rfl

/-- Forward-then-backward round trip. -/
theorem succIt_predIt : ∀ (n : ℕ) (s w : DNARead L), s ∈ E →
    predIt L E n s = some w → succIt L E n w = some s := by
  intro n
  induction n with
  | zero =>
    intro s w _ h
    rw [predIt_zero] at h
    rw [succIt_zero]
    exact h.symm
  | succ k ih =>
    intro s w hw h
    rw [predIt_succ] at h
    cases hk : pred L E s with
    | none =>
      rw [hk] at h
      exact absurd h (by simp)
    | some u =>
      rw [hk] at h
      have hsp : succ L E u = some s := succ_pred L E hk hw
      have hu : u ∈ E := (pred_spec L E hk).1
      have hih : succIt L E k w = some u := ih u w hu h
      have hsum : succIt L E (k + 1) w = (succIt L E k w).bind (fun x => succIt L E 1 x) :=
        succIt_add L E k 1 w
      rw [hsum, hih]
      change succIt L E 1 u = some s
      rw [show (1 : ℕ) = 0 + 1 by omega, succIt_succ, hsp]
      rfl

/-! ## Splitting iterates -/

theorem predIt_split {n m : ℕ} {w x : DNARead L} (hle : n ≤ m)
    (hx : predIt L E n w = some x) :
    predIt L E m w = predIt L E (m - n) x := by
  have h := predIt_add L E n (m - n) w
  have hnm : n + (m - n) = m := Nat.add_sub_cancel' hle
  rw [hnm, hx] at h
  exact h

theorem succIt_split {n m : ℕ} {w x : DNARead L} (hle : n ≤ m)
    (hx : succIt L E n w = some x) :
    succIt L E m w = succIt L E (m - n) x := by
  have h := succIt_add L E n (m - n) w
  have hnm : n + (m - n) = m := Nat.add_sub_cancel' hle
  rw [hnm, hx] at h
  exact h

/-! ## Seeds -/

/-- Junction seeds: edges whose tail is a junction. -/
noncomputable def seedF : Finset (DNARead L) :=
  E.filter (fun w => winPrefix w ∈ supJunctions L E)

theorem seedF_sub : seedF L E ⊆ E := Finset.filter_subset _ _

theorem seed_pred_none {s : DNARead L} (hs : s ∈ seedF L E) :
    pred L E s = none := by
  have hJ : winPrefix s ∈ supJunctions L E := (Finset.mem_filter.mp hs).2
  unfold pred
  rw [ite_eq_left hJ]

/-! ## Chain injectivity -/

/-- Two chain points with the same edge have the same seed and depth. -/
theorem chain_inj {s1 s2 : DNARead L} (h1 : s1 ∈ seedF L E) (h2 : s2 ∈ seedF L E)
    {n1 n2 : ℕ} {w : DNARead L}
    (e1 : succIt L E n1 s1 = some w) (e2 : succIt L E n2 s2 = some w) :
    n1 = n2 ∧ s1 = s2 := by
  have hm1 : s1 ∈ E := seedF_sub L E h1
  have hm2 : s2 ∈ E := seedF_sub L E h2
  have p1 : predIt L E n1 w = some s1 := predIt_succIt L E n1 s1 w hm1 e1
  have p2 : predIt L E n2 w = some s2 := predIt_succIt L E n2 s2 w hm2 e2
  have hpr1 : pred L E s1 = none := seed_pred_none L E h1
  have hpr2 : pred L E s2 = none := seed_pred_none L E h2
  rcases le_total n1 n2 with hle | hle
  · have hsp := predIt_split L E hle p1
    rw [p2] at hsp
    rcases Nat.eq_zero_or_pos (n2 - n1) with h0 | hpos
    · rw [h0] at hsp
      simp only [predIt_zero, Option.some.injEq] at hsp
      exact ⟨by omega, hsp.symm⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n2 - n1 ≠ 0)
      rw [hk, predIt_succ, hpr1] at hsp
      exact absurd hsp (by simp)
  · have hsp := predIt_split L E hle p2
    rw [p1] at hsp
    rcases Nat.eq_zero_or_pos (n1 - n2) with h0 | hpos
    · rw [h0] at hsp
      simp only [predIt_zero, Option.some.injEq] at hsp
      exact ⟨by omega, hsp⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n1 - n2 ≠ 0)
      rw [hk, predIt_succ, hpr2] at hsp
      exact absurd hsp (by simp)

/-! ## Termination of a chain -/

/-- Every chain from a seed terminates (no infinite simple path in a
finite edge set). -/
theorem chain_hits_none {s : DNARead L} (hs : s ∈ seedF L E) :
    ∃ n, succIt L E n s = none := by
  by_contra hcon
  push Not at hcon
  set f : ℕ → DNARead L := fun n => (succIt L E n s).getD s with hf
  have hfs : ∀ n, succIt L E n s = some (f n) := by
    intro n
    have hne := hcon n
    unfold f
    cases h : succIt L E n s with
    | none => exact absurd h hne
    | some w => rfl
  have hinj : Function.Injective f := by
    intro a b hab
    have ha := hfs a
    have hb := hfs b
    rw [← hab] at hb
    exact (chain_inj L E hs hs ha hb).1
  have hm : s ∈ E := seedF_sub L E hs
  have himg : ((Finset.range (E.card + 1)).image f).card = E.card + 1 := by
    rw [Finset.card_image_iff.mpr (fun a _ b _ hab => hinj hab), Finset.card_range]
  have hsub : (Finset.range (E.card + 1)).image f ⊆ E := by
    intro w hw
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hw
    exact succIt_mem L E n s (f n) hm (hfs n)
  have hle := Finset.card_le_card hsub
  omega

/-- Length of the chain from a seed: number of edges until the forward
step stops. -/
noncomputable def segLen (s : DNARead L) : ℕ :=
  if h : s ∈ seedF L E then Nat.find (chain_hits_none L E h) else 0

theorem segLen_spec {s : DNARead L} (hs : s ∈ seedF L E) :
    succIt L E (segLen L E s) s = none := by
  unfold segLen
  rw [dite_eq_left hs]
  exact Nat.find_spec (chain_hits_none L E hs)

theorem segLen_min {s : DNARead L} (hs : s ∈ seedF L E) :
    ∀ j, j < segLen L E s → succIt L E j s ≠ none := by
  intro j hj hnone
  unfold segLen at hj
  rw [dite_eq_left hs] at hj
  have hle := Nat.find_min' (chain_hits_none L E hs) hnone
  omega

/-- One step past the end stays at the end. -/
theorem succIt_none_above {s : DNARead L} {k : ℕ} (hk : succIt L E k s = none) :
    ∀ j, k ≤ j → succIt L E j s = none := by
  intro j hj
  obtain ⟨d, rfl⟩ : ∃ d, j = k + d := ⟨j - k, by omega⟩
  rw [succIt_add L E k d s, hk]
  rfl

/-! ## Coverage: the backward walk reaches a seed -/

/-- The indexed backward step at a non-junction tail follows the genome. -/
theorem pred_eq_genome (hE : E = supportEdges D L) (t : Fin D.len)
    (hnt : winPrefix (CleanJunctionRepresentatives.eAt D L t)
      ∉ supJunctions L E) :
    pred L E (CleanJunctionRepresentatives.eAt D L t)
      = some (CleanJunctionRepresentatives.eAt D L
        (CleanJunctionRepresentatives.predStart D t)) := by
  have hwS : CleanJunctionRepresentatives.eAt D L t ∈ supportEdges D L :=
    CleanJunctionRepresentatives.eAt_mem D L t
  have hvV : winPrefix (CleanJunctionRepresentatives.eAt D L t)
      ∈ CleanJunctionRepresentatives.jVerts D L :=
    CleanJunctionRepresentatives.tail_mem_verts D L hwS
  have hcard : (E.filter (fun x => winSuffix x
      = winPrefix (CleanJunctionRepresentatives.eAt D L t))).card = 1 := by
    have hdeg : supInDeg L E (winPrefix (CleanJunctionRepresentatives.eAt D L t))
        = CleanJunctionRepresentatives.jInDeg D L
          (winPrefix (CleanJunctionRepresentatives.eAt D L t)) :=
      supInDeg_eq L E D hE _
    have hge := CleanJunctionRepresentatives.inDeg_pos D L _ hvV
    have hJ' : winPrefix (CleanJunctionRepresentatives.eAt D L t)
        ∉ CleanJunctionRepresentatives.jJunctions D L := by
      rw [← supJunctions_eq L E D hE]
      exact hnt
    have hne : ¬ CleanJunctionRepresentatives.jInDeg D L
        (winPrefix (CleanJunctionRepresentatives.eAt D L t)) ≠ 1 := by
      intro hne
      apply hJ'
      have hlt : 1 < CleanJunctionRepresentatives.jInDeg D L
          (winPrefix (CleanJunctionRepresentatives.eAt D L t)) := by omega
      exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hvV, hlt⟩))
    have hone : CleanJunctionRepresentatives.jInDeg D L
        (winPrefix (CleanJunctionRepresentatives.eAt D L t)) = 1 := by omega
    unfold supInDeg at hdeg
    omega
  obtain ⟨x, hx⟩ : ∃ x, pred L E (CleanJunctionRepresentatives.eAt D L t) = some x := by
    unfold pred
    rw [ite_eq_right hnt, dite_eq_left hcard]
    exact ⟨_, rfl⟩
  have hxspec := pred_spec L E hx
  have hP : CleanJunctionRepresentatives.eAt D L
      (CleanJunctionRepresentatives.predStart D t)
      ∈ E.filter (fun x => winSuffix x
        = winPrefix (CleanJunctionRepresentatives.eAt D L t)) :=
    Finset.mem_filter.mpr ⟨by rw [hE]; exact CleanJunctionRepresentatives.eAt_mem D L _,
      by rw [CleanJunctionRepresentatives.suf_pred_node,
        CleanJunctionRepresentatives.tail_eq_node]⟩
  have hspec := Classical.choose_spec (Finset.card_eq_one.mp hcard)
  have hxF : x ∈ E.filter (fun y => winSuffix y
      = winPrefix (CleanJunctionRepresentatives.eAt D L t)) :=
    Finset.mem_filter.mpr ⟨hxspec.1, hxspec.2⟩
  rw [hspec] at hP hxF
  rw [hx, Finset.mem_singleton.mp hxF, ← Finset.mem_singleton.mp hP]

/-- Walking backward from any edge reaches a seed. -/
theorem exists_seed_pred (hE : E = supportEdges D L) (hJ : supJunctions L E ≠ ∅)
    {w : DNARead L} (hw : w ∈ E) :
    ∃ s ∈ seedF L E, ∃ n, predIt L E n w = some s := by
  have hJ' : CleanJunctionRepresentatives.jJunctions D L ≠ ∅ := by
    rw [← supJunctions_eq L E D hE]
    exact hJ
  have hwS : w ∈ supportEdges D L := hE ▸ hw
  have hpos : 0 < readCount D L w := (mem_supportEdges D L w).mp hwS
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp hpos
  have ht₀e : CleanJunctionRepresentatives.eAt D L t₀ = w :=
    (Finset.mem_filter.mp ht₀).2
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hJ'
  have hsubJ : CleanJunctionRepresentatives.jJunctions D L
      ⊆ CleanJunctionRepresentatives.jVerts D L :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hvV : v ∈ CleanJunctionRepresentatives.jVerts D L := hsubJ hv
  unfold CleanJunctionRepresentatives.jVerts at hvV
  unfold genomeNodes at hvV
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hvV
  obtain ⟨r, rfl⟩ := hvV
  obtain ⟨i, _, hii⟩ := CleanJunctionRepresentatives.walkBack_cover D t₀ r
  have hex : ∃ m, winPrefix (CleanJunctionRepresentatives.eAt D L
      (CleanJunctionRepresentatives.walkBack D t₀ m))
      ∈ CleanJunctionRepresentatives.jJunctions D L :=
    ⟨i, by rw [hii]; exact hv⟩
  have hmin : ∀ j, j < Nat.find hex → winPrefix (CleanJunctionRepresentatives.eAt D L
      (CleanJunctionRepresentatives.walkBack D t₀ j))
      ∉ CleanJunctionRepresentatives.jJunctions D L := by
    intro j hj hmem
    have hle := Nat.find_min' hex hmem
    omega
  have hwalk : ∀ k, k ≤ Nat.find hex →
      predIt L E k w = some (CleanJunctionRepresentatives.eAt D L
        (CleanJunctionRepresentatives.walkBack D t₀ k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [predIt_zero, show CleanJunctionRepresentatives.walkBack D t₀ 0 = t₀ from rfl,
        ← ht₀e]
    | succ k ih =>
      intro hk
      have hklt : k < Nat.find hex := by omega
      have htail : winPrefix (CleanJunctionRepresentatives.eAt D L
          (CleanJunctionRepresentatives.walkBack D t₀ k)) ∉ supJunctions L E := by
        have h := hmin k hklt
        rwa [← supJunctions_eq L E D hE] at h
      have hstep := pred_eq_genome L E hE
        (CleanJunctionRepresentatives.walkBack D t₀ k) htail
      have hsum : predIt L E (k + 1) w = (predIt L E k w).bind (fun u => predIt L E 1 u) :=
        predIt_add L E k 1 w
      rw [hsum, ih (by omega)]
      change predIt L E 1 (CleanJunctionRepresentatives.eAt D L
        (CleanJunctionRepresentatives.walkBack D t₀ k))
        = some (CleanJunctionRepresentatives.eAt D L
          (CleanJunctionRepresentatives.walkBack D t₀ (k + 1)))
      rw [show (1 : ℕ) = 0 + 1 by omega, predIt_succ, hstep]
      rfl
  have hs1 : CleanJunctionRepresentatives.eAt D L
      (CleanJunctionRepresentatives.walkBack D t₀ (Nat.find hex)) ∈ seedF L E := by
    unfold seedF
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [hE]
      exact CleanJunctionRepresentatives.eAt_mem D L _
    · rw [supJunctions_eq L E D hE]
      exact Nat.find_spec hex
  exact ⟨_, hs1, Nat.find hex, hwalk (Nat.find hex) le_rfl⟩

/-! ## The segment bijection and the visit count -/

/-- All chain points `(seed, depth)` with depth below the segment length. -/
noncomputable def segSet : Finset (DNARead L × ℕ) :=
  (seedF L E).biUnion (fun s => (Finset.range (segLen L E s)).image (fun n => (s, n)))

theorem mem_segSet {p : DNARead L × ℕ} :
    p ∈ segSet L E ↔
      ∃ s ∈ seedF L E, ∃ n, n < segLen L E s ∧ (s, n) = p := by
  unfold segSet
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨s, hs, hp⟩
    rw [Finset.mem_image] at hp
    obtain ⟨n, hn, hnp⟩ := hp
    rw [Finset.mem_range] at hn
    exact ⟨s, hs, n, hn, hnp⟩
  · rintro ⟨s, hs, n, hn, hnp⟩
    refine ⟨s, hs, ?_⟩
    rw [Finset.mem_image]
    exact ⟨n, Finset.mem_range.mpr hn, hnp⟩

/-- A chain point is a real edge at a real depth. -/
theorem segPt_some {p : DNARead L × ℕ} (hp : p ∈ segSet L E) :
    ∃ w, succIt L E p.2 p.1 = some w := by
  obtain ⟨s, hs, n, hn, hnp⟩ := (mem_segSet L E).mp hp
  cases hnp
  have hne := segLen_min L E hs n hn
  cases h : succIt L E n s with
  | none => exact absurd h hne
  | some w => exact ⟨w, rfl⟩

theorem segPt_mem {p : DNARead L × ℕ} (hp : p ∈ segSet L E) {w : DNARead L}
    (h : succIt L E p.2 p.1 = some w) : w ∈ E := by
  obtain ⟨s, hs, n, hn, hnp⟩ := (mem_segSet L E).mp hp
  cases hnp
  exact succIt_mem L E n s w (seedF_sub L E hs) h

/-- The segment map is injective. -/
theorem segPt_inj {p q : DNARead L × ℕ} (hp : p ∈ segSet L E) (hq : q ∈ segSet L E)
    {w : DNARead L}
    (hpw : succIt L E p.2 p.1 = some w) (hqw : succIt L E q.2 q.1 = some w) :
    p = q := by
  obtain ⟨s1, hs1, n1, _, hn1⟩ := (mem_segSet L E).mp hp
  obtain ⟨s2, hs2, n2, _, hn2⟩ := (mem_segSet L E).mp hq
  rw [← hn1] at hpw
  rw [← hn2] at hqw
  obtain ⟨hn, hs⟩ := chain_inj L E hs1 hs2 hpw hqw
  cases hn1
  cases hn2
  exact Prod.ext hs hn

/-- Every edge lies on some segment: walking backward reaches a seed. -/
theorem segPt_surj (hE : E = supportEdges D L) (hJ : supJunctions L E ≠ ∅)
    {w : DNARead L} (hw : w ∈ E) : ∃ p ∈ segSet L E, succIt L E p.2 p.1 = some w := by
  obtain ⟨s, hs, n, hn⟩ := exists_seed_pred L E hE hJ hw
  have hlt : n < segLen L E s := by
    by_contra hge
    push Not at hge
    have hnone := succIt_none_above L E (segLen_spec L E hs) n hge
    have hrt := succIt_predIt L E n w s hw hn
    rw [hrt] at hnone
    exact absurd hnone (by simp)
  have hsucc : succIt L E n s = some w := succIt_predIt L E n w s hw hn
  exact ⟨(s, n), (mem_segSet L E).mpr ⟨s, hs, n, hlt, rfl⟩, hsucc⟩

/-- The edge reached at a chain point. -/
noncomputable def segPt_get (p : DNARead L × ℕ) : DNARead L :=
  (succIt L E p.2 p.1).getD p.1

theorem segPt_get_eq {p : DNARead L × ℕ} (hp : p ∈ segSet L E) :
    succIt L E p.2 p.1 = some (segPt_get L E p) := by
  obtain ⟨w, hw⟩ := segPt_some L E hp
  unfold segPt_get
  rw [hw]
  rfl

/-- Total visit count equals `|E|`: the traversal visits every indexed edge
exactly once. -/
theorem visits_eq_card (hE : E = supportEdges D L) (hJ : supJunctions L E ≠ ∅) :
    (∑ s ∈ seedF L E, segLen L E s) = E.card := by
  have hcard : (∑ s ∈ seedF L E, segLen L E s) = (segSet L E).card := by
    unfold segSet
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro s _
      rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2),
        Finset.card_range]
    · intro s _ t _ hst
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      rw [Finset.mem_image] at h1 h2
      obtain ⟨n, _, hn⟩ := h1
      obtain ⟨m, _, hm⟩ := h2
      simp only [Prod.mk.injEq] at hn hm
      exact hst (hn.1.trans hm.1.symm)
  rw [hcard]
  exact Finset.card_bij (fun p _ => segPt_get L E p)
    (fun p hp => segPt_mem L E hp (segPt_get_eq L E hp))
    (fun p hp q hq hpq => by
      apply segPt_inj L E hp hq (segPt_get_eq L E hp)
      have h := segPt_get_eq L E hq
      rwa [← hpq] at h)
    (fun w hw => by
      obtain ⟨p, hp, hpw⟩ := segPt_surj L E hE hJ hw
      refine ⟨p, hp, ?_⟩
      have h1 := segPt_get_eq L E hp
      rw [hpw] at h1
      exact (Option.some.inj h1).symm)

/-! ## Count preservation along chains -/

/-- One forward step preserves the read count (balance in the witness). -/
theorem succ_count (hE : E = supportEdges D L) {w u : DNARead L}
    (hw : w ∈ E) (h : succ L E w = some u) :
    readCount D L u = readCount D L w := by
  obtain ⟨huE, hpu⟩ := succ_spec L E h
  have hnotJ : winSuffix w ∉ supJunctions L E := by
    intro hJ
    unfold succ at h
    rw [ite_eq_left hJ] at h
    exact absurd h (by simp)
  have hnotJU : winPrefix u ∉ supJunctions L E := by
    rwa [← hpu] at hnotJ
  have hcardOut : (E.filter (fun x => winPrefix x = winPrefix u)).card = 1 := by
    have hpos : 1 ≤ supOutDeg L E (winPrefix u) := by
      unfold supOutDeg
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huE, rfl⟩⟩
    have hone := outDeg_eq_one L E hpos hnotJU
    unfold supOutDeg at hone
    exact hone
  have hcardIn : (E.filter (fun x => winSuffix x = winPrefix u)).card = 1 := by
    have hvV : winPrefix u ∈ supVerts L E := by
      unfold supVerts
      exact Finset.mem_image.mpr ⟨u, huE, rfl⟩
    have hpos : 1 ≤ supInDeg L E (winPrefix u) := by
      unfold supInDeg
      exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hpu.symm⟩⟩
    have hone := inDeg_eq_one L E hvV hpos hnotJU
    unfold supInDeg at hone
    exact hone
  have hOutPos : 0 < readCount D L u := (mem_supportEdges D L u).mp (hE ▸ huE)
  have hInPos : 0 < readCount D L w := (mem_supportEdges D L w).mp (hE ▸ hw)
  have hOutUniq : ∀ x, winPrefix x = winPrefix u → 0 < readCount D L x → x = u := by
    intro x hx hpx
    have hxF : x ∈ E.filter (fun y => winPrefix y = winPrefix u) :=
      Finset.mem_filter.mpr ⟨hE ▸ (mem_supportEdges D L x).mpr hpx, hx⟩
    have huF : u ∈ E.filter (fun y => winPrefix y = winPrefix u) :=
      Finset.mem_filter.mpr ⟨huE, rfl⟩
    have hspec := Classical.choose_spec (Finset.card_eq_one.mp hcardOut)
    have h1 : x = Classical.choose (Finset.card_eq_one.mp hcardOut) :=
      Finset.mem_singleton.mp (hspec ▸ hxF)
    have h2 : u = Classical.choose (Finset.card_eq_one.mp hcardOut) :=
      Finset.mem_singleton.mp (hspec ▸ huF)
    exact h1.trans h2.symm
  have hInUniq : ∀ x, winSuffix x = winPrefix u → 0 < readCount D L x → x = w := by
    intro x hx hpx
    have hxF : x ∈ E.filter (fun y => winSuffix y = winPrefix u) :=
      Finset.mem_filter.mpr ⟨hE ▸ (mem_supportEdges D L x).mpr hpx, hx⟩
    have hwF : w ∈ E.filter (fun y => winSuffix y = winPrefix u) :=
      Finset.mem_filter.mpr ⟨hw, hpu.symm⟩
    have hspec := Classical.choose_spec (Finset.card_eq_one.mp hcardIn)
    have h1 : x = Classical.choose (Finset.card_eq_one.mp hcardIn) :=
      Finset.mem_singleton.mp (hspec ▸ hxF)
    have h2 : w = Classical.choose (Finset.card_eq_one.mp hcardIn) :=
      Finset.mem_singleton.mp (hspec ▸ hwF)
    exact h1.trans h2.symm
  exact unique_inout_counts_eq D L (winPrefix u) u w rfl hOutPos hpu.symm hInPos
    hOutUniq hInUniq

/-- Every chain edge keeps the count of its seed. -/
theorem succIt_count (hE : E = supportEdges D L) :
    ∀ (n : ℕ) (s w : DNARead L), s ∈ E → succIt L E n s = some w →
      readCount D L w = readCount D L s := by
  intro n
  induction n with
  | zero =>
    intro s w _ h
    rw [succIt_zero] at h
    rw [Option.some.inj h]
  | succ k ih =>
    intro s w hs h
    rw [succIt_succ] at h
    cases hk : succ L E s with
    | none =>
      rw [hk] at h
      exact absurd h (by simp)
    | some u =>
      rw [hk] at h
      have hu : u ∈ E := (succ_spec L E hk).1
      exact (ih u w hu h).trans (succ_count L E hE hs hk)

/-! ## The common support-only map -/

/-- First backward depth whose edge is a seed (with the seed itself). -/
theorem exists_seed_pred' (hE : E = supportEdges D L) {w : DNARead L} (hw : w ∈ E)
    (hJ : supJunctions L E ≠ ∅) :
    ∃ n, ∃ s, predIt L E n w = some s ∧ s ∈ seedF L E := by
  obtain ⟨s, hs, n, hn⟩ := exists_seed_pred L E hE hJ hw
  exact ⟨n, s, hn, hs⟩

/-- Common support-only representative map: follow the indexed backward
walk to the first seed.  Depends only on `E` and `w`. -/
noncomputable def repAssign (w : DNARead L) : DNARead L :=
  if h : ∃ n, ∃ s, predIt L E n w = some s ∧ s ∈ seedF L E then
    (predIt L E (Nat.find h) w).getD w
  else w

theorem repAssign_spec {w : DNARead L} (h : ∃ n, ∃ s,
    predIt L E n w = some s ∧ s ∈ seedF L E) :
    ∃ s ∈ seedF L E, repAssign L E w = s ∧ predIt L E (Nat.find h) w = some s := by
  obtain ⟨s, hpred, hs⟩ := Nat.find_spec h
  refine ⟨s, hs, ?_, hpred⟩
  unfold repAssign
  rw [dite_eq_left h, hpred]
  rfl

/-- The assigned representative is a seed, hence lies in the family. -/
theorem repAssign_mem (hE : E = supportEdges D L) (hJ : supJunctions L E ≠ ∅)
    {w : DNARead L} (hw : w ∈ E) :
    repAssign L E w ∈ RepFamily L E := by
  obtain ⟨s, hs, hassign, _⟩ := repAssign_spec L E (exists_seed_pred' L E hE hw hJ)
  rw [hassign]
  unfold RepFamily
  refine Finset.mem_filter.mpr ⟨seedF_sub L E hs, Or.inl ?_⟩
  exact (Finset.mem_filter.mp hs).2

/-- Every assigned representative preserves the count, in every witness
genome on the same support. -/
theorem repAssign_count (hE : E = supportEdges D L) (hJ : supJunctions L E ≠ ∅)
    {w : DNARead L} (hw : w ∈ E) :
    readCount D L w = readCount D L (repAssign L E w) := by
  obtain ⟨s, hs, hassign, hpred⟩ := repAssign_spec L E (exists_seed_pred' L E hE hw hJ)
  rw [hassign]
  have hsucc := succIt_predIt L E (Nat.find (exists_seed_pred' L E hE hw hJ)) w s hw hpred
  exact succIt_count L E hE (Nat.find _) s w (seedF_sub L E hs) hsucc

#print axioms pred_succ
#print axioms succ_pred
#print axioms predIt_succIt
#print axioms succIt_predIt
#print axioms chain_inj
#print axioms chain_hits_none
#print axioms visits_eq_card
#print axioms succ_count
#print axioms succIt_count
#print axioms repAssign_mem
#print axioms repAssign_count

end AssemblyP1.CleanLinearTraversal
