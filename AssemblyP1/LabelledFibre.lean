import AssemblyP1.SpectrumFibreBurnside

/-! # The labelling factor for spectrum enumeration

A labelled spelling uses each individual copy of each read type exactly once.
The factorial factor is proved by an equivalence on finite types, including
zero-count edge types and periodic circular spellings.
-/
namespace AssemblyP1.SpectrumLabelling
open GenomeOrbitAdapter SpectrumFibreBurnside
open scoped Classical BigOperators

section Generic
variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E]

/-- Each occurrence of a type is assigned its own distinct label. -/
def LabelAssignment (f : I → E) (c : E → ℕ) :=
  (e : E) → ({i : I // f i = e} ≃ Fin (c e))

noncomputable instance (f : I → E) (c : E → ℕ) :
    Fintype (LabelAssignment f c) := by
  unfold LabelAssignment
  infer_instance

theorem card_assignments (f : I → E) (c : E → ℕ)
    (hc : ∀ e, (Finset.univ.filter (fun i => f i = e)).card = c e) :
    Fintype.card (LabelAssignment f c) = ∏ e, (c e).factorial := by
  classical
  unfold LabelAssignment
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro e _
  have he : Fintype.card {i : I // f i = e} = Fintype.card (Fin (c e)) := by
    rw [Fintype.card_subtype,Fintype.card_fin]
    exact hc e
  let eq := Fintype.equivOfCardEq he
  rw [Fintype.card_congr (Equiv.equivCongr eq (Equiv.refl (Fin (c e)))),
    Fintype.card_perm,Fintype.card_fin]

/-- The same assignments expressed as a bijective sequence of labelled copies. -/
def LabelledSequence (f : I → E) (c : E → ℕ) :=
  { b : I ≃ (Σ e : E, Fin (c e)) // ∀ i, (b i).1 = f i }

noncomputable instance (f : I → E) (c : E → ℕ) :
    Fintype (LabelledSequence f c) := by
  unfold LabelledSequence
  infer_instance

noncomputable def assignmentToSequence (f : I → E) (c : E → ℕ)
    (a : LabelAssignment f c) : LabelledSequence f c :=
  ⟨(Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight a), fun _ => rfl⟩

noncomputable def sequenceToAssignment (f : I → E) (c : E → ℕ)
    (b : LabelledSequence f c) : LabelAssignment f c := fun e =>
  Equiv.ofBijective
    (fun i => Fin.cast (congrArg c ((b.property i.val).trans i.property)) (b.val i.val).2) (by
    constructor
    · intro x y h
      apply Subtype.ext
      apply b.val.injective
      apply Sigma.ext
      · exact (b.property x.val).trans (x.property.trans (y.property.symm.trans (b.property y.val).symm))
      · have hx : (b.val x.val).1 = e := (b.property x.val).trans x.property
        have hy : (b.val y.val).1 = e := (b.property y.val).trans y.property
        change Fin.cast (congrArg c hx) (b.val x.val).2 = Fin.cast (congrArg c hy) (b.val y.val).2 at h
        exact (cast_heq (congrArg (fun e => Fin (c e)) hx) (b.val x.val).2).symm.trans
          ((heq_of_eq (by simpa only [Fin.cast_eq_cast] using h)).trans
            (cast_heq (congrArg (fun e => Fin (c e)) hy) (b.val y.val).2))
    · intro j
      let i := b.val.symm ⟨e,j⟩
      have hi : b.val i = ⟨e,j⟩ := b.val.apply_symm_apply _
      have he : f i = e := (b.property i).symm.trans (congrArg Sigma.fst hi)
      refine ⟨⟨i,he⟩,?_⟩
      change Fin.cast _ (b.val i).2 = j
      have hh := congrArg (fun x : Σ e : E, Fin (c e) => x.2.val) hi
      apply Fin.ext
      simpa using hh)

noncomputable def assignmentsEquivSequences (f : I → E) (c : E → ℕ) :
    LabelAssignment f c ≃ LabelledSequence f c := by
  refine ⟨assignmentToSequence f c,sequenceToAssignment f c,?_,?_⟩
  · intro a
    funext e
    apply Equiv.ext
    intro i
    apply Fin.ext
    change (Fin.cast (congrArg c (((assignmentToSequence f c a).property i.val).trans i.property)) ((assignmentToSequence f c a).val i.val).2 : Fin (c e)).val = (a e i).val
    obtain ⟨i,hi⟩ := i
    subst e
    rfl
  · intro b
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply Sigma.ext
    · exact (b.property i).symm
    · change HEq (Fin.cast (congrArg c (b.property i)) (b.val i).2) (b.val i).2
      rw [Fin.cast_eq_cast]
      exact cast_heq _ _

theorem card_labelled_sequences (f : I → E) (c : E → ℕ)
    (hc : ∀ e, (Finset.univ.filter (fun i => f i = e)).card = c e) :
    Fintype.card (LabelledSequence f c) = ∏ e, (c e).factorial :=
  (Fintype.card_congr (assignmentsEquivSequences f c).symm).trans (card_assignments f c hc)
end Generic

section Genomes
variable {α : Type} [Fintype α] [DecidableEq α]

/-- A genome and a bijective labelling of all its windows. -/
def LabelledFibre (G L : ℕ) [NeZero G] (c : (Fin L → α) → ℕ) :=
  (S : Fibre G L c) × LabelledSequence (window S.val) c

noncomputable instance {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ) :
    Fintype (LabelledFibre G L c) := by
  unfold LabelledFibre
  infer_instance

theorem card_labelled_fibre {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ) :
    Fintype.card (LabelledFibre G L c) =
      Fintype.card (Fibre G L c) * ∏ e, (c e).factorial := by
  classical
  unfold LabelledFibre
  rw [Fintype.card_sigma]
  simp_rw [fun S : Fibre G L c => card_labelled_sequences (window S.val) c S.property]
  simp

#print axioms card_labelled_fibre
end Genomes
end AssemblyP1.SpectrumLabelling
