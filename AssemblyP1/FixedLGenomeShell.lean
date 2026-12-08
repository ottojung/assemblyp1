import AssemblyP1.FixedLShellCount
import AssemblyP1.PrimitiveP2FiniteClass

/-! Uniform local-ball bound for actual primitive singleton spectra.
A spectrum is a canonical identifier of its rotation class on the promise. -/
namespace AssemblyP1.FixedLGenomeShell

open Finset FixedLShellCount FiniteReadRecovery
open SourceFaithfulIs ResearchQuestions ResearchPopulation GenomeSpectrumFibre
open ExactReadLikelihood NoisyReadModel NoisyRecovery
open scoped Classical BigOperators

noncomputable def spectra (L B : ℕ) : Finset (DNARead L → ℕ) :=
  ((PrimitiveP2FiniteClass.shortGenomes (2*B)).filter
    (fun S : DNAGenome => L≤S.len ∧ S.IsPrimitive ∧ spectrumFibreCard S L=1)).image
      (fun S => readCount S L)

theorem mem_spectra (L B : ℕ) (c : DNARead L → ℕ) :
    c∈spectra L B ↔ ∃ S : DNAGenome, L≤S.len ∧ S.len≤2*B ∧
      S.IsPrimitive ∧ spectrumFibreCard S L=1 ∧ readCount S L=c := by
  unfold spectra
  rw [Finset.mem_image]
  constructor
  · rintro ⟨S,hS,rfl⟩
    obtain ⟨hs,hl,hp,hf⟩ := Finset.mem_filter.mp hS
    exact ⟨S,hl,(PrimitiveP2FiniteClass.mem_shortGenomes _ S).mp hs,hp,hf,rfl⟩
  · rintro ⟨S,hl,hs,hp,hf,rfl⟩
    exact ⟨S,Finset.mem_filter.mpr ⟨(PrimitiveP2FiniteClass.mem_shortGenomes _ S).mpr hs,
      hl,hp,hf⟩,rfl⟩

section Generic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Assemble the checked fine/coarse count inequalities using the scaled
coordinate estimate and common-support length comparison. -/
theorem shell_poly {C : Finset (ι → ℕ)} {S : ι → ℕ} {B : ℕ}
    (hB : 0<B) (hS : 0<countLen S) (hSB : countLen S≤B)
    (hC : ∀ c∈C, 0<countLen c ∧ countLen c≤2*B)
    (H : (ι → ℕ) → ℝ) (A K beta x : ℝ)
    (hA : 0<A) (hK : 0≤K) (hb : 0<beta)
    (hbB : (B:ℝ)≤beta^2) (hx : 0≤x) (hD : 0<Fintype.card ι)
    (hsup : ∀ c∈C, ∀ i, |countLaw c i-countLaw S i|≤ A*H c)
    (hlen : ∀ c∈C, (∀ i, c i=0 ↔ S i=0) →
      |(countLen c:ℝ)-(countLen S:ℝ)|≤K*((B:ℝ)*beta*H c)) :
    ((C.filter (fun c => (B:ℝ)*beta*H c≤x)).card:ℝ) ≤
      max (2*K+3) ((2/(1/(4*A))^2+1)^(Fintype.card ι)) *
        (1+x)^(2*Fintype.card ι) := by
  let x0 := 1/(4*A)
  let scale := (B:ℝ)*beta
  have hscale : 0<scale := by dsimp [scale]; positivity
  have hthreshold : x0*beta=scale/(4*A*(B:ℝ)) := by
    dsimp [x0,scale]; field_simp
  have hthreshold2 : scale/(4*A*(B:ℝ)) ≤ scale/(2*A*(B:ℝ)) := by
    apply div_le_div_of_nonneg_left hscale.le (by positivity)
    nlinarith [mul_nonneg hA.le (show (0:ℝ)≤B by positivity)]
  refine card_le_poly_of_split (B:=B) (D:=Fintype.card ι) (beta:=beta)
    (x0:=x0) hD hB (by dsimp [x0]; positivity) hb hbB hK hx ?_ ?_
  · intro hxT
    have hT : x<scale/(4*A*(B:ℝ)) := hthreshold ▸ hxT
    have h := fine_card_le (C:=C) (S:=S) (H:=H) (scale:=scale) hK hx
      (fun c hc hcball => by
        have hsupp := support_eq_of_small hB (hC c hc).1 hS (hC c hc).2 hSB hA
          hscale (hsup c hc) hcball (hT.trans_le hthreshold2)
        exact (hlen c hc hsupp).trans (mul_le_mul_of_nonneg_left hcball hK))
      (fun c hc d hd hcball hdball he =>
        count_eq_of_same_length hB (hC c hc).1 (hC d hd).1
          (hC c hc).2 (hC d hd).2 he hA hscale
          (hsup c hc) (hsup d hd) hcball hdball hT)
    exact_mod_cast h
  · intro _
    have h := (Finset.card_le_card (Finset.filter_subset (fun c => scale*H c≤x) C)).trans
      (coarse_card_le (C:=C) (B:=B) rfl (fun c hc => (hC c hc).2))
    exact_mod_cast h

end Generic

private theorem count_pos (S : DNAGenome) (L : ℕ) :
    0<countLen (readCount S L) := by rw [countLen_readCount]; exact S.len_pos

private theorem count_bound (L B : ℕ) (c : DNARead L → ℕ) (hc : c∈spectra L B) :
    0<countLen c ∧ countLen c≤2*B := by
  obtain ⟨S,_,hB,_,_,rfl⟩ := (mem_spectra L B c).mp hc
  rw [countLen_readCount]
  exact ⟨S.len_pos,hB⟩

private theorem support_law_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c s : ι → ℕ} (hc : 0<countLen c) (hs : 0<countLen s)
    (h : ∀ i, c i=0 ↔ s i=0) :
    ∀ i, countLaw s i=0 ↔ countLaw c i=0 := by
  intro i
  rw [countLaw_eq_zero_iff hs, countLaw_eq_zero_iff hc]
  exact (h i).symm

private theorem card_DNARead (L : ℕ) : Fintype.card (DNARead L)=4^L := by simp [DNARead,DNA]

/-- Clean radius polynomial shell count for the full class. -/
theorem clean_genome_shell (S : DNAGenome) (L B : ℕ) (hL : 2≤L)
    (hp : S.IsPrimitive) (hf : spectrumFibreCard S L=1) (hB : S.len≤B)
    (x : ℝ) (hx : 0≤x) :
    (( (spectra L B).filter (fun c => (B:ℝ)*Real.sqrt B*
      cleanRadius (readCount S L) c≤x)).card:ℝ) ≤
      max 19 ((2/(1/(4*Real.sqrt 2))^2+1)^(4^L))*(1+x)^(2*4^L) := by
  have hBp : 0<B := S.len_pos.trans_le hB
  have hS := count_pos S L
  have hSB : countLen (readCount S L)≤B := by rwa [countLen_readCount]
  have hsm := minimum_positive_mass_countLaw S L hL hp hf
  have h := shell_poly hBp hS hSB (count_bound L B)
    (cleanRadius (readCount S L)) (Real.sqrt 2) 8 (Real.sqrt B) x
    (by positivity) (by norm_num) (by positivity)
    (by rw [Real.sq_sqrt (by positivity)]) hx
    (by rw [card_DNARead]; positivity)
    (fun c hc i => by
      rw [abs_sub_comm]
      exact abs_countLaw_sub_le_cleanRadius (by omega) hS (count_bound L B c hc).1 i)
    (fun c hc hsupp => by
      obtain ⟨T,_,hT,hpT,hfT,rfl⟩ := (mem_spectra L B c).mp hc
      have ht := count_pos T L
      have htm := minimum_positive_mass_countLaw T L hL hpT hfT
      have hh := abs_inv_sqrt_len_sub_le hS ht (countLaw_isPmf hS) (countLaw_isPmf ht)
        hsm.1 hsm.2 htm.1 htm.2 (support_law_eq ht hS hsupp)
      exact (clean_length_diff hBp hS ht (count_bound L B _ hc).2 (by omega) hh).trans_eq
        (by unfold cleanRadius; ring))
  rw [card_DNARead] at h
  norm_num at h ⊢
  exact h

/-- Noisy radius polynomial shell count; no extra sample-size factor. -/
theorem noisy_genome_shell (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1) (hne : ε≠3/4)
    (S : DNAGenome) (L B : ℕ) (hL : 2≤L) (hp : S.IsPrimitive)
    (hf : spectrumFibreCard S L=1) (hB : S.len≤B) (x : ℝ) (hx : 0≤x) :
    let A := Real.sqrt 2 / |signal ε|^L
    (((spectra L B).filter (fun c => (B:ℝ)^2*
      noisyRadius ε (readCount S L) c≤x)).card:ℝ) ≤
      max (4*A+3) ((2/(1/(4*A))^2+1)^(4^L))*(1+x)^(2*4^L) := by
  let A := Real.sqrt 2 / |signal ε|^L
  have hsig : signal ε≠0 := by unfold signal; intro h; apply hne; linarith
  have hA : 0<A := by dsimp [A]; positivity
  have hBp : 0<B := S.len_pos.trans_le hB
  have hBR : (1:ℝ)≤B := by exact_mod_cast hBp
  have hS := count_pos S L
  have hSB : countLen (readCount S L)≤B := by rwa [countLen_readCount]
  have hsm := minimum_positive_mass_countLaw S L hL hp hf
  have h := shell_poly hBp hS hSB (count_bound L B)
    (noisyRadius ε (readCount S L)) A (2*A) (B:ℝ) x
    hA (by positivity) (by positivity) (by nlinarith) hx
    (by rw [card_DNARead]; positivity)
    (fun c hc i => by
      rw [abs_sub_comm]
      exact abs_countLaw_sub_le_noisyRadius ε h0 h1 hne (by omega)
        hS (count_bound L B c hc).1 i)
    (fun c hc hsupp => by
      obtain ⟨T,_,hT,hpT,hfT,rfl⟩ := (mem_spectra L B c).mp hc
      have ht := count_pos T L
      have htm := minimum_positive_mass_countLaw T L hL hpT hfT
      have hh := abs_inv_len_sub_le hS ht (countLaw_isPmf hS) (countLaw_isPmf ht)
        hsm.1 hsm.2 htm.1 htm.2 (support_law_eq ht hS hsupp)
        (fun i => abs_countLaw_sub_le_noisyRadius ε h0 h1 hne (by omega) hS ht i)
      exact (noisy_length_diff hS ht hSB (count_bound L B _ hc).2 hh).trans_eq
        (by ring))
  rw [card_DNARead] at h
  dsimp
  simpa only [pow_two,show 2*(2*A)+3=4*A+3 by ring] using h

#print axioms clean_genome_shell
#print axioms noisy_genome_shell

end AssemblyP1.FixedLGenomeShell
