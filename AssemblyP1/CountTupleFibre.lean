import AssemblyP1.LabelledFibre
import AssemblyP1.FiniteReadRecovery

/-! Exact multinomial probabilities of count-vector events, derived by
labelling the observations rather than assuming a probability formula. -/
namespace AssemblyP1.CountTupleFibre
open SpectrumLabelling FiniteReadRecovery
open scoped Classical BigOperators

variable {E : Type} [Fintype E] [DecidableEq E]

def count {n : ℕ} (r : Fin n → E) (e : E) : ℕ :=
  (Finset.univ.filter (fun i => r i=e)).card

def CountFibre (n : ℕ) (c : E → ℕ) :=
  {r : Fin n → E // ∀ e, count r e=c e}

noncomputable instance (n : ℕ) (c : E → ℕ) : Fintype (CountFibre n c) := by
  unfold CountFibre
  infer_instance

abbrev Labelled (n : ℕ) (c : E → ℕ) :=
  (r : CountFibre n c) × LabelledSequence r.val c

/-- Labelling every occurrence gives an arbitrary bijection from the
sample positions to the disjoint union of the prescribed copies. -/
noncomputable def labelledEquiv (n : ℕ) (c : E → ℕ) :
    Labelled n c ≃ (Fin n ≃ (Σ e : E, Fin (c e))) := by
  let f : Labelled n c → (Fin n ≃ (Σ e : E, Fin (c e))) := fun x => x.2.val
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨r,b⟩ ⟨s,a⟩ h
    have hr : r=s := by
      apply Subtype.ext
      funext i
      exact (b.property i).symm.trans ((congrArg (fun x : Fin n ≃ (Σ e : E, Fin (c e)) => (x i).1) h).trans (a.property i))
    subst s
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))
  · intro b
    let r : Fin n → E := fun i => (b i).1
    have hc (e : E) : count r e = c e := by
      let eq := b.subtypeEquiv (p:=fun i => r i=e) (q:=fun x => x.1=e) (fun _ => Iff.rfl)
      have h := Fintype.card_congr eq
      let eq' : {x : Σ e : E, Fin (c e) // x.1=e} ≃ Fin (c e) :=
        ⟨fun x => Fin.cast (congrArg c x.property) x.val.2,
          fun j => ⟨⟨e,j⟩,rfl⟩,
          fun x => by obtain ⟨⟨v,j⟩,hv⟩ := x; dsimp at hv; subst v; rfl,
          fun _ => rfl⟩
      rw [Fintype.card_congr eq',Fintype.card_fin,Fintype.card_subtype] at h
      exact h
    exact ⟨⟨⟨r,hc⟩,⟨b,fun _ => rfl⟩⟩,rfl⟩

theorem card_countFibre_mul (n : ℕ) (c : E → ℕ) (hc : ∑ e, c e=n) :
    Fintype.card (CountFibre n c)*(∏ e, (c e).factorial) = n.factorial := by
  have hcopy : Fintype.card (Σ e : E, Fin (c e))=Fintype.card (Fin n) := by
    rw [Fintype.card_sigma]
    simp [hc]
  let eq := Fintype.equivOfCardEq hcopy
  have he := Fintype.card_congr (labelledEquiv n c)
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin n)) eq),
    Fintype.card_perm,Fintype.card_fin] at he
  change Fintype.card ((r : CountFibre n c) × LabelledSequence r.val c) = _ at he
  rw [Fintype.card_sigma] at he
  simp_rw [fun r : CountFibre n c => card_labelled_sequences r.val c r.property] at he
  simpa using he

/-- Product likelihood grouped by observed counts. -/
theorem tupleLikelihood_eq_prod_count (p : E → ℝ) (n : ℕ) (r : Fin n → E) :
    tupleLikelihood p n r = ∏ e, p e ^ count r e := by
  classical
  unfold tupleLikelihood count
  calc
    _ = ∏ e : E, ∏ i ∈ Finset.univ.filter (fun i : Fin n => r i=e), p (r i) := by
      symm
      exact Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    _ = _ := by
      apply Finset.prod_congr rfl
      intro e _
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]

/-- Exact probability of the entire count-vector event. -/
theorem count_event_probability (p : E → ℝ) (n : ℕ) (c : E → ℕ)
    (hc : ∑ e, c e=n) :
    eventProb p n (fun r => ∀ e, count r e=c e) =
      ((n.factorial:ℝ)/(∏ e, ((c e).factorial:ℝ))) * ∏ e, p e ^ c e := by
  classical
  have hcard := card_countFibre_mul n c hc
  have hcardR : (Fintype.card (CountFibre n c):ℝ) * (∏ e, ((c e).factorial:ℝ)) = n.factorial := by
    exact_mod_cast hcard
  have hpos : 0 < ∏ e, ((c e).factorial:ℝ) :=
    Finset.prod_pos (fun e _ => by exact_mod_cast Nat.factorial_pos (c e))
  have hcard' := (eq_div_iff hpos.ne').mpr hcardR
  unfold eventProb
  rw [← Finset.sum_filter,← hcard']
  have he : ∑ r ∈ (Finset.univ.filter (fun r : Fin n → E => ∀ e, count r e=c e)),
      tupleLikelihood p n r =
    ∑ _r ∈ (Finset.univ.filter (fun r : Fin n → E => ∀ e, count r e=c e)), ∏ e, p e ^ c e := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [tupleLikelihood_eq_prod_count]
    simp_rw [(Finset.mem_filter.mp hr).2]
  rw [he,Finset.sum_const,nsmul_eq_mul]
  have he' := Fintype.card_subtype (fun r : Fin n → E => ∀ e, count r e=c e)
  change Fintype.card (CountFibre n c) = _ at he'
  rw [← he']

#print axioms count_event_probability
end AssemblyP1.CountTupleFibre
