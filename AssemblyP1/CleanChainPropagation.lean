import AssemblyP1.CleanCanonicalRepresentatives
import AssemblyP1.CleanLinearTraversal

set_option autoImplicit false

/-!
# Concrete linear chain representative propagation (Milestone 1, #506)

Junction seeds propagate forward across unique in/out chains, so each edge
is assigned its representative exactly once: no per-edge independent long
walks are performed.

The generic graph input contract is any edge set `E : Finset (DNARead L)`
together with a genome `D` of the same support (`E = supportEdges D L`);
all structural statements need only `E`, and count statements use `D`.

- `segSet_card`: the number of visited chain points is exactly `E.card`
  (`∑_s segLen s = E.card` from `visits_eq_card`), i.e. linear visits;
- `segPt_cover` / `segPt_unique`: every edge is visited exactly once;
- `chainRep`: the representative of an edge, read off its chain seed;
- `chainRep_mem_family` / `chainRep_count`: it lies in the canonical family
  and preserves the count for every genome on the same support;
- `chainRep_noJunction`: with no junction the propagation assigns the
  canonical lexicographic minimum (`fallback`), and
  `chainRep_noJunction_least` / `chainRep_noJunction_unique` state its
  minimality and uniqueness.

The traversal is genuine data (`segSet` is a `Finset` of `(seed, depth)`
pairs built from the fold-free indexed steps), but it is built from
noncomputable `Finset`/classical data; no executability of the filters is
claimed.  Axiom prints show only `propext`, `Classical.choice`,
`Quot.sound`.
-/

namespace AssemblyP1.CleanChainPropagation

open Finset OrientedRigidity
open AssemblyP1.SourceFaithfulIs
open AssemblyP1.ResearchQuestions
open AssemblyP1.ExactReadLikelihood
open AssemblyP1.CleanAllLengthsStructure
open AssemblyP1.CleanJunctionRepresentatives
open AssemblyP1.CleanSupportRepresentatives
open AssemblyP1.CleanLinearTraversal
open AssemblyP1.CleanCanonicalRepresentatives
open AssemblyP1.CleanCircularMatcher
open scoped Classical BigOperators

variable (L : ℕ) (E : Finset (DNARead L)) {D : DNAGenome}

/-! ## Visits and coverage: every edge exactly once -/

/-- Linear visit count: the chain points number exactly the edges. -/
theorem segSet_card (hE : E = supportEdges D L) (hJ : supJunctions L E ≠ ∅) :
    (segSet L E).card = E.card := by
  have hc : (segSet L E).card = ∑ s ∈ seedF L E, segLen L E s := by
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
  rw [hc, visits_eq_card L E hE hJ]

/-- Coverage: every edge is visited on some chain. -/
theorem segPt_cover (hE : E = supportEdges D L) (hJ : supJunctions L E ≠ ∅)
    {w : DNARead L} (hw : w ∈ E) : ∃ p ∈ segSet L E, segPt_get L E p = w := by
  obtain ⟨p, hp, hpw⟩ := segPt_surj L E hE hJ hw
  refine ⟨p, hp, ?_⟩
  have h1 := segPt_get_eq L E hp
  rw [hpw] at h1
  exact (Option.some.inj h1).symm

/-- No edge is visited twice. -/
theorem segPt_unique {p q : DNARead L × ℕ} (hp : p ∈ segSet L E)
    (hq : q ∈ segSet L E) (h : segPt_get L E p = segPt_get L E q) : p = q := by
  apply segPt_inj L E hp hq (segPt_get_eq L E hp)
  have hh := segPt_get_eq L E hq
  rwa [← h] at hh

theorem segSet_fst {p : DNARead L × ℕ} (hp : p ∈ segSet L E) :
    p.1 ∈ seedF L E := by
  obtain ⟨s, hs, n, hn, hsp⟩ := (mem_segSet L E).mp hp
  rw [← hsp]
  exact hs

/-! ## The chain representative -/

/-- Representative assigned by the chain propagation: the seed of the
edge's segment, or the canonical fallback when there is no segment. -/
noncomputable def chainRep (w : DNARead L) : DNARead L :=
  if h : ∃ p ∈ segSet L E, segPt_get L E p = w
  then (Classical.choose h).1
  else fallback L E

theorem chainRep_spec {w : DNARead L}
    (h : ∃ p ∈ segSet L E, segPt_get L E p = w) :
    ∃ p ∈ segSet L E, segPt_get L E p = w ∧ chainRep L E w = p.1 := by
  have hspec := Classical.choose_spec h
  exact ⟨_, hspec.1, hspec.2, by unfold chainRep; rw [dite_eq_left h]⟩

/-- With a junction, the representative is a junction-tail seed. -/
theorem chainRep_mem_repFamily (hE : E = supportEdges D L)
    (hJ : supJunctions L E ≠ ∅) {w : DNARead L} (hw : w ∈ E) :
    chainRep L E w ∈ RepFamily L E := by
  obtain ⟨p, hp, _, hrep⟩ := chainRep_spec L E (segPt_cover L E hE hJ hw)
  rw [hrep]
  have hseed := segSet_fst L E hp
  unfold RepFamily
  refine Finset.mem_filter.mpr ⟨seedF_sub L E hseed, Or.inl ?_⟩
  exact (Finset.mem_filter.mp hseed).2

/-- The chain representative lies in the canonical family. -/
theorem chainRep_mem_family (hE : E = supportEdges D L) {w : DNARead L}
    (hw : w ∈ E) : chainRep L E w ∈ family L E := by
  by_cases hJ : supJunctions L E = ∅
  · have hfalse : ¬ ∃ p ∈ segSet L E, segPt_get L E p = w := by
      rintro ⟨p, hp, _⟩
      have hseed := segSet_fst L E hp
      have hmem := (Finset.mem_filter.mp hseed).2
      rw [hJ] at hmem
      exact Finset.notMem_empty _ hmem
    have hrep : chainRep L E w = fallback L E := by
      unfold chainRep
      rw [dite_eq_right hfalse]
    rw [hrep]
    rw [family_empty_junction L E hJ ⟨w, hw⟩]
    exact Finset.mem_singleton_self _
  · rw [show family L E = RepFamily L E from by
      unfold family
      rw [ite_eq_right hJ]]
    exact chainRep_mem_repFamily L E hE hJ hw

/-- Count preservation for every genome on the same support. -/
theorem chainRep_count (hE : E = supportEdges D L) (hJ : supJunctions L E ≠ ∅)
    {w : DNARead L} (hw : w ∈ E) :
    readCount D L w = readCount D L (chainRep L E w) := by
  obtain ⟨p, hp, hpw, hrep⟩ := chainRep_spec L E (segPt_cover L E hE hJ hw)
  rw [hrep]
  have h1 : succIt L E p.2 p.1 = some w := by
    have := segPt_get_eq L E hp
    rw [hpw] at this
    exact this
  exact succIt_count L E hE p.2 p.1 w (seedF_sub L E (segSet_fst L E hp)) h1

/-! ## No-junction canonical minimum -/

theorem chainRep_noJunction (hJ : supJunctions L E = ∅) (w : DNARead L) :
    chainRep L E w = fallback L E := by
  have hfalse : ¬ ∃ p ∈ segSet L E, segPt_get L E p = w := by
    rintro ⟨p, hp, _⟩
    have hseed := segSet_fst L E hp
    have hmem := (Finset.mem_filter.mp hseed).2
    rw [hJ] at hmem
    exact Finset.notMem_empty _ hmem
  unfold chainRep
  rw [dite_eq_right hfalse]

/-- Without a junction the assigned representative is lexicographically
least in the support. -/
theorem chainRep_noJunction_least (hJ : supJunctions L E = ∅) (w : DNARead L)
    (_hw : w ∈ E) (v : DNARead L) (hv : v ∈ E) :
    readWord (chainRep L E w) ≤ readWord v := by
  rw [chainRep_noJunction L E hJ w]
  exact fallback_le L E v hv

/-- Without a junction the assigned representative is the unique
lexicographic minimum. -/
theorem chainRep_noJunction_unique (hJ : supJunctions L E = ∅) (w : DNARead L)
    (hw : w ∈ E) (hmin : ∀ v ∈ E, readWord w ≤ readWord v) :
    w = chainRep L E w := by
  rw [chainRep_noJunction L E hJ w]
  exact fallback_unique L E w hw hmin

#print axioms segSet_card
#print axioms segPt_cover
#print axioms segPt_unique
#print axioms chainRep_mem_family
#print axioms chainRep_count
#print axioms chainRep_noJunction
#print axioms chainRep_noJunction_least
#print axioms chainRep_noJunction_unique

/-! ## Correspondence with `CleanCanonicalRepresentatives` -/

/-- The forward step leaves its target's tail non-junction. -/
theorem succ_tail_not_junction {w u : DNARead L} (h : succ L E w = some u) :
    winPrefix u ∉ supJunctions L E := by
  obtain ⟨huE, hpu⟩ := succ_spec L E h
  intro hJ
  unfold succ at h
  rw [ite_eq_left (hpu ▸ hJ)] at h
  exact absurd h (by simp)

/-- The backward walk in the chain form: `predIt` follows the genome while
tails avoid junctions. -/
theorem predIt_eq_walk (hE : E = supportEdges D L) (t₀ : Fin D.len)
    (w : DNARead L) (ht₀e : CleanJunctionRepresentatives.eAt D L t₀ = w) :
    ∀ k, (∀ j, j < k → winPrefix (CleanJunctionRepresentatives.eAt D L
        (CleanJunctionRepresentatives.walkBack D t₀ j)) ∉ supJunctions L E) →
      predIt L E k w = some (CleanJunctionRepresentatives.eAt D L
        (CleanJunctionRepresentatives.walkBack D t₀ k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [predIt_zero]
    show some w = some (CleanJunctionRepresentatives.eAt D L t₀)
    rw [ht₀e]
  | succ k ih =>
    intro hk
    have htail : winPrefix (CleanJunctionRepresentatives.eAt D L
        (CleanJunctionRepresentatives.walkBack D t₀ k)) ∉ supJunctions L E :=
      hk k (by omega)
    have hstep := pred_eq_genome L E hE
      (CleanJunctionRepresentatives.walkBack D t₀ k) htail
    have hsum : predIt L E (k + 1) w
        = (predIt L E k w).bind (fun u => predIt L E 1 u) :=
      predIt_add L E k 1 w
    rw [hsum, ih (fun j hj => hk j (by omega))]
    change predIt L E 1 (CleanJunctionRepresentatives.eAt D L
      (CleanJunctionRepresentatives.walkBack D t₀ k))
      = some (CleanJunctionRepresentatives.eAt D L
        (CleanJunctionRepresentatives.walkBack D t₀ (k + 1)))
    rw [show (1 : ℕ) = 0 + 1 by omega, predIt_succ, hstep]
    rfl

/-- The chain representative is the canonical representative. -/
theorem chainRep_eq_representative (hE : E = supportEdges D L)
    (hJ : supJunctions L E ≠ ∅) {w : DNARead L} (hw : w ∈ E) :
    chainRep L E w = representative L E w := by
  -- segment data for w
  obtain ⟨p, hp, hpw, hrep⟩ := chainRep_spec L E (segPt_cover L E hE hJ hw)
  obtain ⟨s, n⟩ := p
  have hseed : s ∈ seedF L E := segSet_fst L E hp
  have hsucc : succIt L E n s = some w := by
    have := segPt_get_eq L E hp
    rw [hpw] at this
    exact this
  -- start spelling w
  have hpos : 0 < readCount D L w := (mem_supportEdges D L w).mp (hE ▸ hw)
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp hpos
  have ht₀e : CleanJunctionRepresentatives.eAt D L t₀ = w :=
    (Finset.mem_filter.mp ht₀).2
  -- the canonical RepMap
  have hhit := repIter_hit L E D hE w hw hJ
  set M := Nat.find hhit with hM
  have hspecM : winPrefix (repIter L E w M) ∈ supJunctions L E := Nat.find_spec hhit
  have hminM : ∀ j, j < M → winPrefix (repIter L E w j) ∉ supJunctions L E := by
    intro j hj hmem
    have hle := Nat.find_min' hhit hmem
    omega
  -- walk identification
  have hwalk := repIter_eq_walk_find L E D hE t₀ w ht₀e M hminM
  have havoid : ∀ j, j < M → winPrefix (CleanJunctionRepresentatives.eAt D L
      (CleanJunctionRepresentatives.walkBack D t₀ j)) ∉ supJunctions L E := by
    intro j hj
    have h1 := hwalk j (by omega)
    rw [← h1]
    exact hminM j hj
  have hpred := predIt_eq_walk L E hE t₀ w ht₀e M havoid
  -- RepMap value
  have hrepM : RepMap L E w = repIter L E w M := by
    unfold RepMap
    rw [ite_eq_right hJ, dite_eq_left hhit]
  have hMval : RepMap L E w = CleanJunctionRepresentatives.eAt D L
      (CleanJunctionRepresentatives.walkBack D t₀ M) := by
    rw [hrepM, hwalk M le_rfl]
  have hpredM : predIt L E M w = some (RepMap L E w) := by
    rw [hMval]
    exact hpred
  -- RepMap is a seed with the same successor edge w
  have hmemRep : RepMap L E w ∈ E := by
    have := predIt_mem L E M w (RepMap L E w) hw hpredM
    exact this
  have hseedRep : RepMap L E w ∈ seedF L E := by
    unfold seedF
    refine Finset.mem_filter.mpr ⟨hmemRep, ?_⟩
    rw [hrepM]
    exact hspecM
  have hsuccRep : succIt L E M (RepMap L E w) = some w :=
    succIt_predIt L E M w (RepMap L E w) hw hpredM
  -- injectivity forces the same depth
  obtain ⟨hMn, hsRep⟩ := chain_inj L E hseed hseedRep hsucc hsuccRep
  rw [hrep, hsRep]
  -- and the canonical representative is RepMap
  unfold representative
  rw [ite_eq_right hJ]

/-- Without a junction the canonical representative is the propagated one. -/
theorem representative_noJunction (hJ : supJunctions L E = ∅) (w : DNARead L) :
    representative L E w = chainRep L E w := by
  rw [chainRep_noJunction L E hJ w]
  unfold representative
  rw [ite_eq_left hJ]

/-- Full correspondence: for every edge the canonical representative is the
chain propagation representative (either case). -/
theorem representative_eq_chainRep (hE : E = supportEdges D L) {w : DNARead L}
    (hw : w ∈ E) : representative L E w = chainRep L E w := by
  by_cases hJ : supJunctions L E = ∅
  · exact representative_noJunction L E hJ w
  · exact (chainRep_eq_representative L E hE hJ hw).symm

#print axioms succ_tail_not_junction
#print axioms predIt_eq_walk
#print axioms chainRep_eq_representative
#print axioms representative_noJunction
#print axioms representative_eq_chainRep

end AssemblyP1.CleanChainPropagation
