import AssemblyP1.CleanJunctionRepresentatives

/-!
# Common support-only representative family and map (Milestone 1, #506)

This module promotes the per-genome junction-tail construction of
`AssemblyP1.CleanJunctionRepresentatives` to a *common support-only*
family.  Everything here is a function of the edge set
`E : Finset (DNARead L)` alone:

- `supVerts`, `supOutDeg`, `supInDeg`, `supJunctions`: vertices, degrees
  and junctions read off `E`;
- `supFallback`: a fixed choice depending only on `E`
  (`Classical.choose` on `E.Nonempty`, junk default otherwise);
- `RepFamily L E`: junction-tail edges of `E`, plus the fallback when
  there is no junction;
- `supStep` / `repIter`: one backward step / its iteration, following
  the unique incoming edge while the tail avoids junctions;
- `RepMap L E w`: the first iterate whose tail is a junction
  (or the fallback when there is none).

The main theorem `RepMap_cover` says that for *every* genome `D` with
`supportEdges D L = E`, every `w ∈ E` is sent into `RepFamily L E` with
the same `D`-count:
`rep (supportEdges D L) w ∈ R (supportEdges D L)` and
`readCount D L w = readCount D L (rep … w)`.
The proof follows the backward walk in the witness genome `D` and shows
the support-only graph steps mirror it (uniqueness is support-determined,
count equality comes from balance in `D`).  The same `rep` therefore
works for all genomes sharing the support.

Also: representative count `≤ 3(E-V)` (`RepFamily_card_le`), total
multiplicity `≤ 4(G-L)` (`RepFamily_sum_le`), junctions `≤ 2(E-V)`
(`supJunctions_card_le`), and a count-one representative
(`RepMap_count_one`).  No noisy extensions.  Axiom prints show only
`propext`, `Classical.choice`, `Quot.sound`.
-/

namespace AssemblyP1.CleanSupportRepresentatives

open Finset OrientedRigidity
open AssemblyP1.SourceFaithfulIs
open AssemblyP1.ResearchQuestions
open AssemblyP1.ExactReadLikelihood
open AssemblyP1.CleanAllLengthsStructure
open AssemblyP1.CleanJunctionRepresentatives
open AssemblyP1.GenomeSpectrumFibre
open AssemblyP1.PopulationReduction
open scoped Classical BigOperators

variable (L : ℕ)

/-! ## Support-only vertices, degrees, junctions -/

/-- Tails present in the edge set. -/
noncomputable def supVerts (E : Finset (DNARead L)) : Finset (Fin (L - 1) → DNA) :=
  E.image winPrefix

/-- Outgoing edge types at a vertex, read off `E`. -/
noncomputable def supOutDeg (E : Finset (DNARead L)) (v : Fin (L - 1) → DNA) : ℕ :=
  (E.filter (fun w => winPrefix w = v)).card

/-- Incoming edge types at a vertex, read off `E`. -/
noncomputable def supInDeg (E : Finset (DNARead L)) (v : Fin (L - 1) → DNA) : ℕ :=
  (E.filter (fun w => winSuffix w = v)).card

/-- Junctions read off `E`: tail vertices whose in- or out-degree is not one. -/
noncomputable def supJunctions (E : Finset (DNARead L)) : Finset (Fin (L - 1) → DNA) :=
  (supVerts L E).filter (fun v => supOutDeg L E v ≠ 1 ∨ supInDeg L E v ≠ 1)

/-- Fixed support-only fallback: depends on `E` alone. -/
noncomputable def supFallback (E : Finset (DNARead L)) : DNARead L :=
  if h : E.Nonempty then Classical.choose h else fun _ => 0

theorem supFallback_mem {E : Finset (DNARead L)} (hNe : E.Nonempty) :
    supFallback L E ∈ E := by
  unfold supFallback
  rw [dite_eq_left hNe]
  exact Classical.choose_spec hNe

/-- Common representative family: junction-tail edges of `E`, plus the
fixed support-only fallback when there is no junction. -/
noncomputable def RepFamily (E : Finset (DNARead L)) : Finset (DNARead L) :=
  E.filter (fun w =>
    winPrefix w ∈ supJunctions L E ∨ (supJunctions L E = ∅ ∧ w = supFallback L E))

theorem RepFamily_sub (E : Finset (DNARead L)) : RepFamily L E ⊆ E :=
  Finset.filter_subset _ _

theorem RepFamily_eq_filter (E : Finset (DNARead L)) (hJ : supJunctions L E ≠ ∅) :
    RepFamily L E = E.filter (fun w => winPrefix w ∈ supJunctions L E) := by
  unfold RepFamily
  ext w
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hwE, hJw | ⟨h0, _⟩⟩
    · exact ⟨hwE, hJw⟩
    · exact absurd h0 hJ
  · rintro ⟨hwE, hJw⟩
    exact ⟨hwE, Or.inl hJw⟩

theorem RepFamily_singleton (E : Finset (DNARead L)) (hJ : supJunctions L E = ∅)
    (hNe : E.Nonempty) :
    RepFamily L E = {supFallback L E} := by
  unfold RepFamily
  ext w
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hwE, hJw | ⟨h0, heq⟩⟩
    · rw [hJ] at hJw
      exact absurd hJw (Finset.notMem_empty _)
    · exact heq
  · intro hw
    subst hw
    exact ⟨supFallback_mem L hNe, Or.inr ⟨hJ, rfl⟩⟩

/-! ## Correspondence with the per-genome construction -/

theorem supVerts_eq (E : Finset (DNARead L)) (D : DNAGenome)
    (hE : E = supportEdges D L) :
    supVerts L E = CleanJunctionRepresentatives.jVerts D L := by
  unfold supVerts
  ext v
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, hwE, rfl⟩
    have hw : w ∈ supportEdges D L := hE ▸ hwE
    exact CleanJunctionRepresentatives.tail_mem_verts D L hw
  · intro hv
    unfold CleanJunctionRepresentatives.jVerts at hv
    unfold genomeNodes at hv
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨r, rfl⟩ := hv
    refine ⟨CleanJunctionRepresentatives.eAt D L r, ?_, ?_⟩
    · rw [hE]
      exact CleanJunctionRepresentatives.eAt_mem D L r
    · exact CleanJunctionRepresentatives.tail_eq_node D L r

theorem supOutDeg_eq (E : Finset (DNARead L)) (D : DNAGenome)
    (hE : E = supportEdges D L) (v : Fin (L - 1) → DNA) :
    supOutDeg L E v = CleanJunctionRepresentatives.jOutDeg D L v := by
  unfold supOutDeg CleanJunctionRepresentatives.jOutDeg
  rw [hE]

theorem supInDeg_eq (E : Finset (DNARead L)) (D : DNAGenome)
    (hE : E = supportEdges D L) (v : Fin (L - 1) → DNA) :
    supInDeg L E v = CleanJunctionRepresentatives.jInDeg D L v := by
  unfold supInDeg CleanJunctionRepresentatives.jInDeg
  rw [hE]

theorem supJunctions_eq (E : Finset (DNARead L)) (D : DNAGenome)
    (hE : E = supportEdges D L) :
    supJunctions L E = CleanJunctionRepresentatives.jJunctions D L := by
  have hV := supVerts_eq L E D hE
  have hov : ∀ v, supOutDeg L E v
      = CleanJunctionRepresentatives.jOutDeg D L v :=
    fun v => supOutDeg_eq L E D hE v
  have hiv : ∀ v, supInDeg L E v
      = CleanJunctionRepresentatives.jInDeg D L v :=
    fun v => supInDeg_eq L E D hE v
  unfold supJunctions CleanJunctionRepresentatives.jJunctions
    CleanJunctionRepresentatives.jOutJ CleanJunctionRepresentatives.jInJ
  rw [hV]
  ext v
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hv, hne | hne⟩
    · have h1 := CleanJunctionRepresentatives.outDeg_pos D L v hv
      have hne' : CleanJunctionRepresentatives.jOutDeg D L v ≠ 1 := by
        rw [← hov v]
        exact hne
      have hlt : 1 < CleanJunctionRepresentatives.jOutDeg D L v := by omega
      exact Or.inl ⟨hv, hlt⟩
    · have h1 := CleanJunctionRepresentatives.inDeg_pos D L v hv
      have hne' : CleanJunctionRepresentatives.jInDeg D L v ≠ 1 := by
        rw [← hiv v]
        exact hne
      have hlt : 1 < CleanJunctionRepresentatives.jInDeg D L v := by omega
      exact Or.inr ⟨hv, hlt⟩
  · rintro (⟨hv, hlt⟩ | ⟨hv, hlt⟩)
    · exact ⟨hv, Or.inl (by rw [hov v]; omega)⟩
    · exact ⟨hv, Or.inr (by rw [hiv v]; omega)⟩

/-! ## Support-only backward step and its iteration -/

/-- One backward step, read off `E` alone: stay at a junction tail,
otherwise move to the unique incoming edge when it is unique. -/
noncomputable def supStep (E : Finset (DNARead L)) (w : DNARead L) : DNARead L :=
  if winPrefix w ∈ supJunctions L E then w
  else if h : ((E.filter (fun u => winSuffix u = winPrefix w)).card = 1) then
    Classical.choose (Finset.card_eq_one.mp h)
  else w

theorem supStep_mem (E : Finset (DNARead L)) (w : DNARead L) (hw : w ∈ E) :
    supStep L E w ∈ E := by
  unfold supStep
  by_cases hJ : winPrefix w ∈ supJunctions L E
  · rw [ite_eq_left hJ]
    exact hw
  · rw [ite_eq_right hJ]
    by_cases h1 : ((E.filter (fun u => winSuffix u = winPrefix w)).card = 1)
    · rw [dite_eq_left h1]
      have hspec := Classical.choose_spec (Finset.card_eq_one.mp h1)
      have hself : Classical.choose (Finset.card_eq_one.mp h1)
          ∈ {Classical.choose (Finset.card_eq_one.mp h1)} :=
        Finset.mem_singleton_self _
      have hmem : Classical.choose (Finset.card_eq_one.mp h1)
          ∈ E.filter (fun u => winSuffix u = winPrefix w) := by
        rwa [← hspec] at hself
      exact (Finset.mem_filter.mp hmem).1
    · rw [dite_eq_right h1]
      exact hw

/-- The chosen step equals any edge with the matching suffix. -/
theorem supStep_eq (E : Finset (DNARead L)) (w u : DNARead L)
    (hJ : winPrefix w ∉ supJunctions L E)
    (hu : u ∈ E) (hsuf : winSuffix u = winPrefix w)
    (h1 : ((E.filter (fun x => winSuffix x = winPrefix w)).card = 1)) :
    supStep L E w = u := by
  unfold supStep
  rw [ite_eq_right hJ, dite_eq_left h1]
  have hspec := Classical.choose_spec (Finset.card_eq_one.mp h1)
  have hmem : u ∈ E.filter (fun x => winSuffix x = winPrefix w) :=
    Finset.mem_filter.mpr ⟨hu, hsuf⟩
  rw [hspec] at hmem
  exact (Finset.mem_singleton.mp hmem).symm

/-- The support-only step mirrors the genome step at a non-junction tail. -/
theorem supStep_eq_genome (E : Finset (DNARead L)) (D : DNAGenome)
    (hE : E = supportEdges D L) (s : Fin D.len)
    (hJ : winPrefix (CleanJunctionRepresentatives.eAt D L s) ∉ supJunctions L E) :
    supStep L E (CleanJunctionRepresentatives.eAt D L s)
      = CleanJunctionRepresentatives.eAt D L
        (CleanJunctionRepresentatives.predStart D s) := by
  have hwS : CleanJunctionRepresentatives.eAt D L s ∈ supportEdges D L :=
    CleanJunctionRepresentatives.eAt_mem D L s
  have hu : CleanJunctionRepresentatives.eAt D L
      (CleanJunctionRepresentatives.predStart D s) ∈ E := by
    rw [hE]
    exact CleanJunctionRepresentatives.eAt_mem D L _
  have hsuf : winSuffix (CleanJunctionRepresentatives.eAt D L
      (CleanJunctionRepresentatives.predStart D s))
      = winPrefix (CleanJunctionRepresentatives.eAt D L s) := by
    rw [CleanJunctionRepresentatives.suf_pred_node,
      CleanJunctionRepresentatives.tail_eq_node]
  have hvV : winPrefix (CleanJunctionRepresentatives.eAt D L s)
      ∈ CleanJunctionRepresentatives.jVerts D L :=
    CleanJunctionRepresentatives.tail_mem_verts D L hwS
  have h1 : ((E.filter (fun x => winSuffix x
      = winPrefix (CleanJunctionRepresentatives.eAt D L s))).card = 1) := by
    have hdeg : supInDeg L E (winPrefix (CleanJunctionRepresentatives.eAt D L s))
        = CleanJunctionRepresentatives.jInDeg D L
          (winPrefix (CleanJunctionRepresentatives.eAt D L s)) :=
      supInDeg_eq L E D hE _
    have hge := CleanJunctionRepresentatives.inDeg_pos D L _ hvV
    have hJ' : winPrefix (CleanJunctionRepresentatives.eAt D L s)
        ∉ CleanJunctionRepresentatives.jJunctions D L := by
      rw [← supJunctions_eq L E D hE]
      exact hJ
    have hne : ¬ CleanJunctionRepresentatives.jInDeg D L
        (winPrefix (CleanJunctionRepresentatives.eAt D L s)) ≠ 1 := by
      intro hne
      apply hJ'
      have hlt : 1 < CleanJunctionRepresentatives.jInDeg D L
          (winPrefix (CleanJunctionRepresentatives.eAt D L s)) := by omega
      exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hvV, hlt⟩))
    have hone : CleanJunctionRepresentatives.jInDeg D L
        (winPrefix (CleanJunctionRepresentatives.eAt D L s)) = 1 := by omega
    unfold supInDeg at hdeg
    omega
  exact supStep_eq L E _ _ hJ hu hsuf h1

/-- Iterated support-only backward walk. -/
noncomputable def repIter (E : Finset (DNARead L)) (w : DNARead L) : ℕ → DNARead L
  | 0 => w
  | n + 1 => supStep L E (repIter E w n)

theorem repIter_mem (E : Finset (DNARead L)) (w : DNARead L) (hw : w ∈ E) :
    ∀ n, repIter L E w n ∈ E := by
  intro n
  induction n with
  | zero =>
    have e0 : repIter L E w 0 = w := rfl
    rw [e0]
    exact hw
  | succ n ih =>
    have e1 : repIter L E w (n + 1) = supStep L E (repIter L E w n) := rfl
    rw [e1]
    exact supStep_mem L E _ ih

/-- The support-only walk mirrors the genome walk while tails avoid junctions
(given avoidance along the genome walk). -/
theorem repIter_eq_walk_le (E : Finset (DNARead L)) (D : DNAGenome)
    (hE : E = supportEdges D L) (t₀ : Fin D.len) (w : DNARead L)
    (ht₀e : CleanJunctionRepresentatives.eAt D L t₀ = w)
    (m : ℕ)
    (havoid : ∀ j, j < m →
      winPrefix (CleanJunctionRepresentatives.eAt D L
        (CleanJunctionRepresentatives.walkBack D t₀ j)) ∉ supJunctions L E) :
    ∀ k, k ≤ m → repIter L E w k
      = CleanJunctionRepresentatives.eAt D L
        (CleanJunctionRepresentatives.walkBack D t₀ k) := by
  intro k
  induction k with
  | zero =>
    intro _
    have e0 : repIter L E w 0 = w := rfl
    have w0 : CleanJunctionRepresentatives.walkBack D t₀ 0 = t₀ := rfl
    rw [e0, w0]
    exact ht₀e.symm
  | succ k ih =>
    intro hle
    have hk : k ≤ m := by omega
    have hlt : k < m := by omega
    have htail := havoid k hlt
    have hstep := supStep_eq_genome L E D hE
      (CleanJunctionRepresentatives.walkBack D t₀ k) htail
    have heq1 : repIter L E w (k + 1) = supStep L E (repIter L E w k) := rfl
    have heq2 : CleanJunctionRepresentatives.eAt D L
        (CleanJunctionRepresentatives.walkBack D t₀ (k + 1))
        = CleanJunctionRepresentatives.eAt D L (CleanJunctionRepresentatives.predStart D
          (CleanJunctionRepresentatives.walkBack D t₀ k)) := rfl
    rw [heq1, ih hk, hstep, heq2]

/-- Same, given avoidance along the support-only walk itself. -/
theorem repIter_eq_walk_find (E : Finset (DNARead L)) (D : DNAGenome)
    (hE : E = supportEdges D L) (t₀ : Fin D.len) (w : DNARead L)
    (ht₀e : CleanJunctionRepresentatives.eAt D L t₀ = w)
    (N : ℕ)
    (hmin : ∀ j, j < N → winPrefix (repIter L E w j) ∉ supJunctions L E) :
    ∀ k, k ≤ N → repIter L E w k
      = CleanJunctionRepresentatives.eAt D L
        (CleanJunctionRepresentatives.walkBack D t₀ k) := by
  intro k
  induction k with
  | zero =>
    intro _
    have e0 : repIter L E w 0 = w := rfl
    have w0 : CleanJunctionRepresentatives.walkBack D t₀ 0 = t₀ := rfl
    rw [e0, w0]
    exact ht₀e.symm
  | succ k ih =>
    intro hle
    have hk : k ≤ N := by omega
    have hlt : k < N := by omega
    have htail : winPrefix (CleanJunctionRepresentatives.eAt D L
        (CleanJunctionRepresentatives.walkBack D t₀ k)) ∉ supJunctions L E := by
      have h := hmin k hlt
      rwa [ih hk] at h
    have hstep := supStep_eq_genome L E D hE
      (CleanJunctionRepresentatives.walkBack D t₀ k) htail
    have heq1 : repIter L E w (k + 1) = supStep L E (repIter L E w k) := rfl
    have heq2 : CleanJunctionRepresentatives.eAt D L
        (CleanJunctionRepresentatives.walkBack D t₀ (k + 1))
        = CleanJunctionRepresentatives.eAt D L (CleanJunctionRepresentatives.predStart D
          (CleanJunctionRepresentatives.walkBack D t₀ k)) := rfl
    rw [heq1, ih hk, hstep, heq2]

/-! ## The common representative map -/

/-- Common representative map: first junction-tail iterate, or the fixed
support-only fallback when there is no junction.  Depends on `E` and `w`
alone — never on a genome or its counts. -/
noncomputable def RepMap (E : Finset (DNARead L)) (w : DNARead L) : DNARead L :=
  if supJunctions L E = ∅ then supFallback L E
  else if h : ∃ n, winPrefix (repIter L E w n) ∈ supJunctions L E then
    repIter L E w (Nat.find h)
  else w

/-- The support-only walk hits a junction (witnessed through any genome
with the same support). -/
theorem repIter_hit (E : Finset (DNARead L)) (D : DNAGenome)
    (hE : E = supportEdges D L) (w : DNARead L) (hw : w ∈ E)
    (hJ : supJunctions L E ≠ ∅) :
    ∃ n, winPrefix (repIter L E w n) ∈ supJunctions L E := by
  have hJs := supJunctions_eq L E D hE
  have hJ' : CleanJunctionRepresentatives.jJunctions D L ≠ ∅ := by
    rw [← hJs]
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
  have htail : winPrefix (CleanJunctionRepresentatives.eAt D L r)
      = nodeWindow D.len_pos D.sym (L := L) r :=
    CleanJunctionRepresentatives.tail_eq_node D L r
  obtain ⟨i, _, hii⟩ := CleanJunctionRepresentatives.walkBack_cover D t₀ r
  have hex : ∃ m, winPrefix (CleanJunctionRepresentatives.eAt D L
      (CleanJunctionRepresentatives.walkBack D t₀ m))
      ∈ CleanJunctionRepresentatives.jJunctions D L :=
    ⟨i, by rw [hii, htail]; exact hv⟩
  obtain ⟨m, hmJ, hmin⟩ : ∃ m, (winPrefix (CleanJunctionRepresentatives.eAt D L
      (CleanJunctionRepresentatives.walkBack D t₀ m))
      ∈ CleanJunctionRepresentatives.jJunctions D L) ∧
      ∀ j, j < m → winPrefix (CleanJunctionRepresentatives.eAt D L
        (CleanJunctionRepresentatives.walkBack D t₀ j))
        ∉ CleanJunctionRepresentatives.jJunctions D L := by
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj hmem => ?_⟩
    have hle := Nat.find_min' hex hmem
    omega
  have havoid : ∀ j, j < m → winPrefix (CleanJunctionRepresentatives.eAt D L
      (CleanJunctionRepresentatives.walkBack D t₀ j)) ∉ supJunctions L E := by
    intro j hj
    have h := hmin j hj
    rw [← hJs] at h
    exact h
  have heq := repIter_eq_walk_le L E D hE t₀ w ht₀e m havoid m le_rfl
  refine ⟨m, ?_⟩
  have hmJ' : winPrefix (CleanJunctionRepresentatives.eAt D L
      (CleanJunctionRepresentatives.walkBack D t₀ m)) ∈ supJunctions L E := by
    rw [hJs]
    exact hmJ
  rwa [heq]

/-- Every edge is sent into the family with the same count, in every
witness genome. -/
theorem RepMap_cover (E : Finset (DNARead L)) (D : DNAGenome)
    (hE : E = supportEdges D L) (w : DNARead L) (hw : w ∈ E) :
    RepMap L E w ∈ RepFamily L E ∧ readCount D L w = readCount D L (RepMap L E w) := by
  have hwS : w ∈ supportEdges D L := hE ▸ hw
  have hpos : 0 < readCount D L w := (mem_supportEdges D L w).mp hwS
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp hpos
  have ht₀e : CleanJunctionRepresentatives.eAt D L t₀ = w :=
    (Finset.mem_filter.mp ht₀).2
  by_cases hJ : supJunctions L E = ∅
  · have hNe : E.Nonempty := ⟨w, hw⟩
    have hfb : supFallback L E ∈ E := supFallback_mem L hNe
    have hfbS : supFallback L E ∈ supportEdges D L := hE ▸ hfb
    have hp : 0 < readCount D L (supFallback L E) :=
      (mem_supportEdges D L _).mp hfbS
    obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp hp
    have hs₀e : CleanJunctionRepresentatives.eAt D L s₀ = supFallback L E :=
      (Finset.mem_filter.mp hs₀).2
    obtain ⟨i, _, hi⟩ := CleanJunctionRepresentatives.walkBack_cover D t₀ s₀
    have havoid : ∀ j, j < i → winPrefix (CleanJunctionRepresentatives.eAt D L
        (CleanJunctionRepresentatives.walkBack D t₀ j)) ∉ supJunctions L E := by
      intro j _
      rw [hJ]
      exact Finset.notMem_empty _
    have heqw := repIter_eq_walk_le L E D hE t₀ w ht₀e i havoid i le_rfl
    have hpres := CleanJunctionRepresentatives.walkBack_count_eq D L t₀ i (fun j hj => by
      have h := havoid j hj
      rw [← supJunctions_eq L E D hE]
      exact h)
    have heq : repIter L E w i = supFallback L E := by
      have h1 := heqw
      rw [hi] at h1
      rw [h1]
      exact hs₀e
    have hcount : readCount D L (supFallback L E) = readCount D L w := by
      have h := hpres
      rw [hi] at h
      rw [hs₀e] at h
      rw [ht₀e] at h
      exact h
    unfold RepMap
    rw [ite_eq_left hJ]
    refine ⟨?_, hcount.symm⟩
    unfold RepFamily
    rw [Finset.mem_filter]
    exact ⟨hfb, Or.inr ⟨hJ, rfl⟩⟩
  · have hex := repIter_hit L E D hE w hw hJ
    have hfind := Nat.find_spec hex
    have hmin : ∀ j, j < Nat.find hex →
        winPrefix (repIter L E w j) ∉ supJunctions L E := by
      intro j hj hmem
      have hle := Nat.find_min' hex hmem
      omega
    have heqN := repIter_eq_walk_find L E D hE t₀ w ht₀e
      (Nat.find hex) hmin (Nat.find hex) le_rfl
    have hmemR : repIter L E w (Nat.find hex) ∈ E :=
      repIter_mem L E w hw _
    have hpres := CleanJunctionRepresentatives.walkBack_count_eq D L t₀
      (Nat.find hex) (fun j hj => by
        have h1 := repIter_eq_walk_find L E D hE t₀ w ht₀e
          (Nat.find hex) hmin j (by omega)
        have h2 := hmin j hj
        rw [h1] at h2
        rw [← supJunctions_eq L E D hE]
        exact h2)
    have hcount : readCount D L w
        = readCount D L (repIter L E w (Nat.find hex)) := by
      have h := hpres
      rw [← heqN] at h
      rw [ht₀e] at h
      exact h.symm
    unfold RepMap
    rw [ite_eq_right hJ, dite_eq_left hex]
    refine ⟨?_, hcount⟩
    unfold RepFamily
    rw [Finset.mem_filter]
    exact ⟨hmemR, Or.inl hfind⟩

/-- Requested form: the map applied to the genome's own support. -/
theorem RepMap_cover' (D : DNAGenome) (w : DNARead L)
    (hw : w ∈ supportEdges D L) :
    RepMap L (supportEdges D L) w ∈ RepFamily L (supportEdges D L) ∧
    readCount D L w = readCount D L (RepMap L (supportEdges D L) w) :=
  RepMap_cover L _ D rfl w hw

/-! ## Bounds for the common family -/

theorem supJunctions_card_le (E : Finset (DNARead L)) (D : DNAGenome)
    (hE : E = supportEdges D L) :
    (supJunctions L E).card ≤ 2 * (E.card - (supVerts L E).card) := by
  rw [supJunctions_eq L E D hE, supVerts_eq L E D hE, hE]
  exact CleanJunctionRepresentatives.card_junctions_le D L

theorem RepFamily_card_le (E : Finset (DNARead L)) (D : DNAGenome)
    (hE : E = supportEdges D L) (hJ : supJunctions L E ≠ ∅) :
    (RepFamily L E).card ≤ 3 * (E.card - (supVerts L E).card) := by
  have hV := supVerts_eq L E D hE
  have hJs := supJunctions_eq L E D hE
  have hJ' : CleanJunctionRepresentatives.jJunctions D L ≠ ∅ := by
    rw [← hJs]
    exact hJ
  have heq : RepFamily L E = CleanJunctionRepresentatives.jReps D L := by
    rw [RepFamily_eq_filter L E hJ, hJs, hE,
      ← CleanJunctionRepresentatives.jReps_eq_filter D L hJ']
  rw [heq, hV, hE]
  exact CleanJunctionRepresentatives.card_jReps_le D L hJ'

theorem RepFamily_sum_le (E : Finset (DNARead L)) (D : DNAGenome)
    (hE : E = supportEdges D L)
    (hprim : PopulationReduction.IsPrimitive D.sym)
    (hL : 2 ≤ L) (hLG : L < D.len) :
    ∑ e ∈ RepFamily L E, readCount D L e ≤ 4 * (D.len - L) := by
  have hEge := CleanJunctionRepresentatives.card_edges_ge D L hprim hLG
  by_cases hJ : supJunctions L E = ∅
  · have hcard : 0 < (supportEdges D L).card := by omega
    have hNe : E.Nonempty := by
      have h2 : 0 < E.card := by
        rw [hE]
        exact hcard
      exact Finset.card_pos.mp h2
    rw [RepFamily_singleton L E hJ hNe, Finset.sum_singleton]
    have hfb := supFallback_mem L hNe
    have hfbS : supFallback L E ∈ supportEdges D L := hE ▸ hfb
    have h1 := Finset.single_le_sum
      (fun e _ => Nat.zero_le (readCount D L e - 1)) hfbS
    have hex := CleanAllLengthsStructure.excess_identity D L
    have h2 : readCount D L (supFallback L E) - 1
        ≤ D.len - (supportEdges D L).card := by
      rw [hex]
      exact h1
    have hpos : 1 ≤ readCount D L (supFallback L E) := by
      have hfbS : supFallback L E ∈ supportEdges D L := hE ▸ hfb
      have h := (mem_supportEdges D L (supFallback L E)).mp hfbS
      omega
    have hE' : L + 1 ≤ (supportEdges D L).card := hEge
    omega
  · have hV := supVerts_eq L E D hE
    have hJs := supJunctions_eq L E D hE
    have hJ' : CleanJunctionRepresentatives.jJunctions D L ≠ ∅ := by
      rw [← hJs]
      exact hJ
    have heq : RepFamily L E = CleanJunctionRepresentatives.jReps D L := by
      rw [RepFamily_eq_filter L E hJ, hJs, hE,
        ← CleanJunctionRepresentatives.jReps_eq_filter D L hJ']
    rw [heq]
    exact CleanJunctionRepresentatives.sum_jReps_le D L hprim hL hLG

/-- A count-one common representative exists. -/
theorem RepMap_count_one (E : Finset (DNARead L)) (D : DNAGenome)
    (hE : E = supportEdges D L)
    (hL : 2 ≤ L) (hp : D.IsPrimitive) (hf : spectrumFibreCard D L = 1) :
    ∃ r ∈ RepFamily L E, readCount D L r = 1 := by
  apply CleanAllLengthsStructure.count_one_rep_of_cover D L hL hp hf
  intro w hw
  have hwE : w ∈ E := by
    rw [hE]
    exact (mem_supportEdges D L w).mpr hw
  obtain ⟨hr, heq⟩ := RepMap_cover L E D hE w hwE
  exact ⟨RepMap L E w, hr, heq.symm⟩

#print axioms supVerts_eq
#print axioms supOutDeg_eq
#print axioms supInDeg_eq
#print axioms supJunctions_eq
#print axioms supStep_mem
#print axioms supStep_eq
#print axioms supStep_eq_genome
#print axioms repIter_mem
#print axioms repIter_eq_walk_le
#print axioms repIter_eq_walk_find
#print axioms RepMap_cover
#print axioms RepMap_cover'
#print axioms supJunctions_card_le
#print axioms RepFamily_card_le
#print axioms RepFamily_sum_le
#print axioms RepMap_count_one

end AssemblyP1.CleanSupportRepresentatives
