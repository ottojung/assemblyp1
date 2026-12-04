import AssemblyP1.HistoricalWindowExcursion

/-! Full historical matched-string support feasibility, with an
alternative direct window proof of the omitted-excursion reduction. -/
namespace AssemblyP1.HistoricalSupportFeasibility

open SourceFaithfulIs HistoricalCovers HistoricalSharedEndpoint
open HistoricalFeasibilityIngredients HistoricalWindowExcursion
open OrientedRigidity Finset

variable {α : Type} [DecidableEq α]

def incident {L : ℕ} (W : Finset (Fin L → α)) : Finset (Fin (L-1) → α) :=
  W.image winPrefix ∪ W.image winSuffix

theorem support_occurrence (S : Genome α) (L : ℕ)
    (w : Fin L → α) (hw : w ∈ support S.len_pos S.sym) :
    ∃ s : Fin S.len, S.window L s = w := by
  unfold support at hw
  obtain ⟨s,_,hs⟩ := Finset.mem_image.mp hw
  exact ⟨s,hs⟩

theorem selected_boundary (S : Genome α) (L : ℕ)
    (W : Finset (Fin L → α)) (hW : W.Nonempty)
    (hsub : W ⊆ support S.len_pos S.sym)
    (hne : W ≠ support S.len_pos S.sym) :
    ∃ s : Fin S.len, S.window L s ∈ W ∧ S.window L (advance S s 1) ∉ W := by
  by_contra! h
  obtain ⟨w,hw⟩ := hW
  obtain ⟨t,ht⟩ := support_occurrence S L w (hsub hw)
  have hall (i : ℕ) : S.window L (advance S t i) ∈ W := by
    induction i with
    | zero => rw [advance_zero,ht]; exact hw
    | succ i ih =>
      rw [← advance_add]
      exact h _ ih
  apply hne
  apply Finset.Subset.antisymm hsub
  intro v hv
  obtain ⟨u,hu⟩ := support_occurrence S L v hv
  simpa only [advance_distance,hu] using hall (distance S t u)

theorem reachable_outgoing {V E : Type} [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (A : Finset E) {x y : V}
    (h : Reachable tail head A x y) (hne : x ≠ y) :
    ∃ e ∈ A, tail e = x := by
  induction h with
  | refl => exact (hne rfl).elim
  | @step w z e hpred he ht hh ih =>
    by_cases heq : x=w
    · exact ⟨e,he,ht.trans heq.symm⟩
    · exact ih heq

theorem reachable_outside {V E : Type} [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (A : Finset E) (P : V → Prop)
    (hclosed : ∀ e ∈ A, P (head e) → P (tail e))
    {x y : V} (h : Reachable tail head A x y) (hx : ¬ P x) : ¬ P y := by
  induction h with
  | refl => exact hx
  | step e _ he ht hh ih =>
    intro hy
    apply ih
    rw [← ht]
    apply hclosed e he
    rwa [hh]

/-- The first missing start after a selected read has another occurrence
of its overlap label with a selected outgoing edge. -/
theorem boundary_repeat (S : Genome α) (L : ℕ) (hL : 2 ≤ L)
    (W : Finset (Fin L → α)) (hsub : W ⊆ support S.len_pos S.sym)
    (hconn : StronglyConnected winPrefix winSuffix (incident W) W)
    (s : Fin S.len) (hs : S.window L s ∈ W)
    (hmiss : S.window L (advance S s 1) ∉ W) :
    ∃ b : Fin S.len, advance S s 1 ≠ b ∧
      S.Agree (L-1) (advance S s 1) b ∧
      S.Following (L-1) (advance S s 1) ≠ S.Following (L-1) b := by
  let e := S.window L s
  have he : e ∈ W := hs
  have hx : winSuffix e ∈ incident W :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
  have hy : winPrefix e ∈ incident W :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
  have hout : ∃ f ∈ W, winPrefix f = winSuffix e := by
    by_cases h : winSuffix e = winPrefix e
    · exact ⟨e,he,h.symm⟩
    · exact reachable_outgoing winPrefix winSuffix W (hconn _ hx _ hy) h
  obtain ⟨f,hf,hfe⟩ := hout
  obtain ⟨b,hb⟩ := support_occurrence S L f (hsub hf)
  have hS : winSuffix e = S.window (L-1) (advance S s 1) := by
    have hh := lab_next_of_edge S L s 0
    simpa [edge,lab,advance_zero] using hh
  have hB : winPrefix f = S.window (L-1) b := by
    rw [← hb]
    funext k
    rfl
  have hA : S.Agree (L-1) (advance S s 1) b :=
    congrFun (hS.symm.trans (hfe.symm.trans hB))
  have hne : S.window L (advance S s 1) ≠ S.window L b := by
    intro h
    exact hmiss (h ▸ (hb ▸ hf))
  refine ⟨b,fun h => hne (congrArg (S.window L) h),hA,?_⟩
  intro hF
  apply hne
  funext k
  by_cases hk : k.val < L-1
  · exact hA ⟨k.val,hk⟩
  · have hk' : k.val=L-1 := by omega
    change S.cycl ((advance S s 1).val+k.val) = S.cycl (b.val+k.val)
    rw [hk']
    exact hF

theorem repeat_swap (S : Genome α) (e : ℕ) (a b : Fin S.len)
    (h : S.IsRepeat e a b) : S.IsRepeat e b a :=
  ⟨h.1,h.2.1,h.2.2.1.symm,fun k => (h.2.2.2.1 k).symm,
    h.2.2.2.2.1.symm,h.2.2.2.2.2.symm⟩

theorem repeat_disjoint_both (S : Genome α) (L : ℕ) (W : Finset (Fin L → α))
    (hf : Feasible S L W) (hL : 2 ≤ L) (hLS : L ≤ S.len)
    (t : Fin S.len) (d r : ℕ) (hd : 0 < d) (hdG : d < S.len)
    (hrep : S.IsRepeat (L-1+r) t (advance S t d)) :
    r < d ∧ d+r < S.len := by
  refine ⟨maximal_repeat_disjoint_forward S L W hf hL hLS t d r hd hdG hrep,?_⟩
  have hback : advance S (advance S t d) (S.len-d) = t := by
    rw [advance_add,show d+(S.len-d)=S.len by omega,advance_period]
  have hswap : S.IsRepeat (L-1+r) (advance S t d) (advance S (advance S t d) (S.len-d)) := by
    rw [hback]
    exact repeat_swap _ _ _ _ hrep
  have h := maximal_repeat_disjoint_forward S L W hf hL hLS _ (S.len-d) r
    (by omega) (by omega) hswap
  omega

/-- At a boundary between selected and omitted starts, the gap preceding
the second maximal repeat copy cannot contain any selected edge. -/
theorem entire_gap_omitted (S : Genome α) (L : ℕ) (W : Finset (Fin L → α))
    (hf : Feasible S L W) (hL : 2 ≤ L) (hLS : L ≤ S.len)
    (hsub : W ⊆ support S.len_pos S.sym)
    (hconn : StronglyConnected winPrefix winSuffix (incident W) W)
    (t : Fin S.len) (d r : ℕ) (hrd : r < d) (hdr : d+r < S.len)
    (hrep : S.IsRepeat (L-1+r) t (advance S t d))
    (hmiss : edge S L t r ∉ W)
    (e0 : Fin L → α) (he0 : e0 ∈ W) (hhead : winSuffix e0 = lab S L t r) :
    ∀ i : ℕ, r ≤ i → i < d → edge S L t i ∉ W := by
  let P : (Fin (L-1) → α) → Prop :=
    fun v => ∃ j : ℕ, r < j ∧ j < d ∧ lab S L t j = v
  have hP0 : ¬ P (lab S L t r) := by
    rintro ⟨j,hjr,hjd,hj⟩
    have hh := gap_label_closed S L W hf hL hLS t d r hrd hdr hrep j r
      hjr hjd (by omega) hj
    omega
  have hclosed : ∀ e ∈ W, P (winSuffix e) → P (winPrefix e) := by
    intro e he hP
    obtain ⟨s,hs⟩ := support_occurrence S L e (hsub he)
    let i := distance S t s
    have hi : i < S.len := distance_lt S t s
    have hE : edge S L t i = e := by
      unfold edge i
      rw [advance_distance,hs]
    obtain ⟨j,hjr,hjd,hj⟩ := hP
    rw [← hE,lab_next_of_edge] at hj
    have hi1 : i+1 < S.len := by
      by_contra! hn
      have hEq : i+1 = S.len := by omega
      have h0 : lab S L t S.len = lab S L t 0 := by
        unfold lab
        rw [advance_period,advance_zero]
      rw [hEq,h0] at hj
      have hh := gap_label_closed S L W hf hL hLS t d r hrd hdr hrep j 0
        hjr hjd S.len_pos hj
      omega
    obtain ⟨hir,hid⟩ := gap_label_closed S L W hf hL hLS t d r hrd hdr hrep
      j (i+1) hjr hjd hi1 hj
    have hir' : r < i := by
      by_contra! hn
      have heq : i=r := by omega
      exact hmiss (heq ▸ (hE ▸ he))
    refine ⟨i,hir',by omega,?_⟩
    rw [← hE,lab_of_edge]
  intro i hir hid hiW
  by_cases hi : i=r
  · exact hmiss (hi ▸ hiW)
  have hx : winSuffix e0 ∈ incident W :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e0,he0,rfl⟩)
  have hy : winPrefix (edge S L t i) ∈ incident W :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hiW,rfl⟩)
  have hreach := hconn _ hx _ hy
  have hPn : ¬ P (winSuffix e0) := by rw [hhead]; exact hP0
  apply reachable_outside winPrefix winSuffix W P hclosed hreach hPn
  rw [lab_of_edge]
  exact ⟨i,by omega,hid,rfl⟩

/-- Historical matched-string feasibility and strong connectivity of the
observed full-overlap graph force complete truth support. No candidate
length assumption is used. -/
theorem historical_feasible_support (S : Genome α) (L : ℕ)
    (W : Finset (Fin L → α)) (hL : 2 ≤ L) (hLS : L ≤ S.len)
    (hf : Feasible S L W) (hW : W.Nonempty)
    (hsub : W ⊆ support S.len_pos S.sym)
    (hconn : StronglyConnected winPrefix winSuffix (incident W) W) :
    W = support S.len_pos S.sym := by
  classical
  by_contra hne
  obtain ⟨s,hs,hmiss⟩ := selected_boundary S L W hW hsub hne
  obtain ⟨b,hne',hA,hF⟩ := boundary_repeat S L hL W hsub hconn s hs hmiss
  obtain ⟨t,u,r,hrep,ht,hu⟩ := maximal_repeat_ending S (advance S s 1) b
    (L-1) (by omega) (by omega) hne' hA hF
  let d := distance S t u
  have hdG : d < S.len := distance_lt _ _ _
  have hdu : advance S t d = u := advance_distance _ _ _
  have hd : 0 < d := by
    by_contra! hn
    have hd0 : d=0 := by omega
    rw [hd0,advance_zero] at hdu
    exact hrep.2.2.1 hdu
  rw [← hdu] at hrep
  obtain ⟨hrd,hdr⟩ := repeat_disjoint_both S L W hf hL hLS t d r hd hdG hrep
  have hmiss' : edge S L t r ∉ W := by
    unfold edge
    rw [ht]
    exact hmiss
  have hhead : winSuffix (S.window L s) = lab S L t r := by
    unfold lab
    rw [ht]
    have hh := lab_next_of_edge S L s 0
    simpa [edge,lab,advance_zero] using hh
  have homit := entire_gap_omitted S L W hf hL hLS hsub hconn t d r hrd hdr hrep
    hmiss' (S.window L s) hs hhead
  apply omitted_maximal_repeat_excursion_contradiction S L W hf hL hLS t d r hd hdG hrd hrep
  intro k hk hmem
  have hselected := (Finset.mem_filter.mp hmem).2
  exact homit (r+k) (by omega) (by omega) hselected

#print axioms historical_feasible_support

end AssemblyP1.HistoricalSupportFeasibility
