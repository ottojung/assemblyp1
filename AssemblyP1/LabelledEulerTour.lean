import AssemblyP1.LabelledFibre

/-! The labelled cyclic tour and labelled genome are equivalent, not
merely equinumerous by an assumed graph-spelling rule. -/
namespace AssemblyP1.LabelledEulerTour
open SpectrumLabelling SpectrumFibreBurnside GenomeOrbitAdapter
open OrientedRigidity hiding window
open scoped Classical BigOperators

variable {α : Type} [Fintype α] [DecidableEq α]

abbrev EdgeCopy {L : ℕ} (c : (Fin L → α) → ℕ) := Σ w, Fin (c w)

/-- A linearized directed Euler circuit, with each parallel edge
individually labelled. Position zero is distinguished. -/
def Tour (G L : ℕ) [NeZero G] (c : (Fin L → α) → ℕ) :=
  {b : ZMod G ≃ EdgeCopy c // ∀ i, winSuffix (b i).1 = winPrefix (b (i+1)).1}

noncomputable instance {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ) :
    Fintype (Tour G L c) := by
  unfold Tour
  infer_instance

omit [Fintype α] [DecidableEq α] in
theorem window_adj {G L : ℕ} [NeZero G] (S : ZMod G → α) (i : ZMod G) :
    winSuffix (window (L:=L) S i) = winPrefix (window S (i+1)) := by
  funext j
  unfold winSuffix winPrefix window
  congr 1
  push_cast
  ring

omit [Fintype α] [DecidableEq α] in
theorem spell_cyclic_window {G L : ℕ} [NeZero G] (hL : 0 < L)
    (w : ZMod G → Fin L → α)
    (ha : ∀ i, winSuffix (w i) = winPrefix (w (i+1))) (i : ZMod G) :
    window (fun j => w j ⟨0,hL⟩) i = w i := by
  have haux (d : ℕ) : ∀ (j : ZMod G) (k : ℕ) (hk : k < L) (hdk : d+k < L),
      w (j+(d:ZMod G)) ⟨k,hk⟩ = w j ⟨d+k,hdk⟩ := by
    induction d with
    | zero =>
      intro j k hk hdk
      simp
    | succ d ih =>
      intro j k hk hdk
      have hshift := congrFun (ha (j+(d:ZMod G))) ⟨k,by omega⟩
      change w (j+(d:ZMod G)) ⟨k+1,by omega⟩ =
        w (j+(d:ZMod G)+1) ⟨k,hk⟩ at hshift
      rw [Nat.cast_succ,← add_assoc,← hshift]
      have hh := ih j (k+1) (by omega) (by omega)
      exact hh.trans (congrArg (w j) (Fin.ext (by simp; omega)))
  funext d
  change w (i+(d.val:ZMod G)) ⟨0,hL⟩ = w i d
  simpa using haux d.val i 0 hL (by simp)

noncomputable def tourOfGenome {G L : ℕ} [NeZero G] {c : (Fin L → α) → ℕ}
    (S : LabelledFibre G L c) : Tour G L c :=
  ⟨S.2.val,fun i => by rw [S.2.property i,S.2.property (i+1)]; exact window_adj S.1.val i⟩

/-- Reading off the first letters gives the actual circular genome and
its exact spectrum, since the tour uses every labelled edge once. -/
noncomputable def genomeOfTour {G L : ℕ} [NeZero G] {c : (Fin L → α) → ℕ}
    (hL : 0 < L) (b : Tour G L c) : LabelledFibre G L c := by
  let S : ZMod G → α := fun i => (b.val i).1 ⟨0,hL⟩
  have hs (i : ZMod G) : window S i = (b.val i).1 :=
    spell_cyclic_window hL (fun i => (b.val i).1) b.property i
  have hspec (w : Fin L → α) : mult S w = c w := by
    let e := b.val.subtypeEquiv (p:=fun i => window S i=w)
      (q:=fun x => x.1=w) (fun i => by rw [hs])
    have h1 := Fintype.card_congr e
    let e' : {x : EdgeCopy c // x.1=w} ≃ Fin (c w) :=
      ⟨fun x => Fin.cast (congrArg c x.property) x.val.2,
        fun j => ⟨⟨w,j⟩,rfl⟩,
        fun x => by obtain ⟨⟨v,j⟩,h⟩ := x; dsimp at h; subst v; rfl,
        fun j => rfl⟩
    rw [Fintype.card_congr e',Fintype.card_fin,Fintype.card_subtype] at h1
    exact h1
  exact ⟨⟨S,hspec⟩,⟨b.val,fun i => (hs i).symm⟩⟩

noncomputable def labelledGenomeEquivTour {G L : ℕ} [NeZero G]
    (c : (Fin L → α) → ℕ) (hL : 0 < L) :
    LabelledFibre G L c ≃ Tour G L c := by
  refine ⟨tourOfGenome,genomeOfTour hL,?_,?_⟩
  · rintro ⟨S,b⟩
    have he : (genomeOfTour hL (tourOfGenome ⟨S,b⟩)).1 = S := by
      apply Subtype.ext
      funext i
      change (b.val i).1 ⟨0,hL⟩ = S.val i
      rw [b.property]
      simp [GenomeOrbitAdapter.window]
    apply Sigma.ext he
    have aux (T U : Fibre G L c) (x : LabelledSequence (window T.val) c)
        (y : LabelledSequence (window U.val) c) (h : T=U) (he : x.val=y.val) : HEq x y := by
      subst U
      exact heq_of_eq (Subtype.ext he)
    exact aux _ _ _ _ he rfl
  · intro b
    apply Subtype.ext
    rfl

theorem tour_count {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ) (hL : 0 < L) :
    Fintype.card (Tour G L c) =
      Fintype.card (Fibre G L c) * ∏ e, (c e).factorial :=
  (Fintype.card_congr (labelledGenomeEquivTour c hL).symm).trans (card_labelled_fibre c)

#print axioms tour_count
end AssemblyP1.LabelledEulerTour
