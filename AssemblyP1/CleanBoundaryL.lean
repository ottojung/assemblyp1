import AssemblyP1.CleanAdjacentLower
import AssemblyP1.CleanFullLength
import AssemblyP1.UnbridgeableIdentifiability
import AssemblyP1.PublicReadModel
import AssemblyP1.SpectrumFibreBurnside
import AssemblyP1.GenomeSpectrumFibre
import AssemblyP1.ExactLengthCriteria

/-! The `B = L` boundary of the clean unknown-length problem (Milestone 1).

At `B = L` every genome of the class has length exactly `L`. One read
suffices (the full-length shortcut), while with zero reads no estimator can
be correct at both `A^(L-1)C` and `A^(L-1)G`, two genuinely distinct
primitive singleton classes at length `L`.

The class is `InClass B L S` (primitive, `L ≤ S.len ≤ B`, singleton
`L`-spectrum fibre). Both one-symbol genomes are proved to meet it.

Randomized estimators are probability masses over genomes supported in a
finite set (the output type is infinite, but every run is finitely supported).
At `B = L` with zero reads every such estimator has maximal error at least
`1/2` on the two classes. For `B > L`, any estimator whose error mass is at
most `δ` on every genome of the class needs
`B^2 (B-L)/L * log(1/δ) / 24` reads. -/

namespace AssemblyP1.CleanBoundaryL

open Finset FiniteReadRecovery
open FiniteReadRecoveryGenome
open SourceFaithfulIs ResearchQuestions UnbridgeableIdentifiability ResearchPopulation
open ExactReadLikelihood GenomeSpectrumFibre SpectrumFibreBurnside PublicReadModel
open KnownLengthIdentifiability ExactLengthCriteria DNAReadModel CleanAdjacentLower
open scoped Classical BigOperators

variable {W : Type*} [Fintype W]

/-- With no reads the observation is a single empty tuple. -/
theorem eventProb_zero (p : W → ℝ) (E : (Fin 0 → W) → Prop) [DecidablePred E] :
    eventProb p 0 E = if E (fun i => i.elim0) then 1 else 0 := by
  have huniv : (Finset.univ : Finset (Fin 0 → W)) = {fun i => i.elim0} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    constructor
    · exact Finset.mem_univ _
    · intro b _
      funext i
      exact i.elim0
  unfold eventProb
  rw [huniv, Finset.sum_singleton]
  have htl : tupleLikelihood p 0 (fun i => i.elim0) = 1 := by
    unfold tupleLikelihood
    rw [Finset.univ_eq_empty, Finset.prod_empty]
  by_cases h : E (fun i => i.elim0)
  · rw [ite_eq_left h, ite_eq_left h, htl]
  · rw [ite_eq_right h, ite_eq_right h]

/-! ## One-symbol genomes and their full-length statistics -/

/-- The one-symbol circular genome `A^m b`. -/
def runGenomeSym (b : DNA) (m : ℕ) : DNAGenome :=
  ⟨m+1, Nat.succ_pos m, fun i => if i.val = m then b else 0⟩

@[simp] theorem runGenomeSym_len (b : DNA) (m : ℕ) :
    (runGenomeSym b m).len = m + 1 := rfl

@[simp] theorem runGenomeSym_sym (b : DNA) (m : ℕ) (i : Fin (runGenomeSym b m).len) :
    (runGenomeSym b m).sym i = if i.val = m then b else 0 := rfl

/-- The all-`A` read word. -/
noncomputable def allA (L : ℕ) : DNARead L := fun _ => 0

/-- The read word with a single `b` at position `k`. -/
noncomputable def oneB (b : DNA) (L : ℕ) (k : Fin L) : DNARead L :=
  fun d => if d = k then b else 0

theorem oneB_injective (b : DNA) (hb : b ≠ 0) (L : ℕ) :
    Function.Injective (oneB b L) := by
  intro k₁ k₂ h
  by_contra he
  have h1 : oneB b L k₁ k₁ = b := by simp [oneB]
  have h2 : oneB b L k₂ k₁ = 0 := by simp [oneB, he]
  have hc := congrFun h k₁
  rw [h1, h2] at hc
  exact hb hc

theorem allA_ne_oneB (b : DNA) (hb : b ≠ 0) (L : ℕ) (k : Fin L) :
    allA L ≠ oneB b L k := by
  intro h
  have h1 : oneB b L k k = b := by simp [oneB]
  have h2 : allA L k = (0 : DNA) := rfl
  have hc := congrFun h k
  rw [h2, h1] at hc
  exact hb hc.symm

/-- Modular window arithmetic: with both offsets `≤ m`, hitting `m` mod
`m+1` means equality on the nose. -/
theorem add_mod_eq_last (m a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
    (a + b) % (m + 1) = m ↔ a + b = m := by
  constructor
  · intro h
    by_cases hlt : a + b < m + 1
    · rw [Nat.mod_eq_of_lt hlt] at h
      exact h
    · have hlt' : m + 1 ≤ a + b := by omega
      have h2 : (a + b) % (m + 1) = (a + b - (m + 1)) % (m + 1) :=
        Nat.mod_eq_sub_mod hlt'
      rw [h2] at h
      have h3 : a + b - (m + 1) < m + 1 := by omega
      rw [Nat.mod_eq_of_lt h3] at h
      omega
  · intro h
    rw [h, Nat.mod_eq_of_lt (by omega : m < m + 1)]

/-- At the full length every window of `A^m b` is a single-`b` word. -/
theorem runGenomeSym_window_full (b : DNA) (m : ℕ) (t : Fin (runGenomeSym b m).len)
    (d : Fin (m + 1)) :
    (runGenomeSym b m).window (m + 1) t d = if t.val + d.val = m then b else 0 := by
  have ht : t.val ≤ m := by
    have h : t.val < m + 1 := t.isLt
    omega
  have hmod : (t.val + d.val) % (m + 1) = m ↔ t.val + d.val = m :=
    add_mod_eq_last m _ _ ht (by omega)
  have hval : (runGenomeSym b m).window (m + 1) t d =
      (if (t.val + d.val) % (m + 1) = m then b else 0) := by
    dsimp [Genome.window, Genome.cycl, runGenomeSym]
  rw [hval]
  by_cases h : t.val + d.val = m
  · simp only [ite_eq_left (hmod.mpr h), ite_eq_left h]
  · simp only [ite_eq_right (fun hc => h (hmod.mp hc)), ite_eq_right h]

/-- The full-length window at start `t` has its `b` at position `m - t`. -/
theorem runGenomeSym_window_eq_oneB (b : DNA) (m : ℕ) (t : Fin (runGenomeSym b m).len) :
    (runGenomeSym b m).window (m + 1) t = oneB b (m + 1) ⟨m - t.val, by omega⟩ := by
  have ht : t.val ≤ m := by
    have h : t.val < m + 1 := t.isLt
    omega
  funext d
  rw [runGenomeSym_window_full]
  by_cases h : t.val + d.val = m
  · have hd : d = ⟨m - t.val, by omega⟩ := by
      apply Fin.ext
      show d.val = m - t.val
      omega
    rw [ite_eq_left h]
    simp only [oneB, ite_eq_left hd]
  · have hd : d ≠ ⟨m - t.val, by omega⟩ := by
      intro he
      apply h
      have hv := congrArg Fin.val he
      have h2 : (⟨m - t.val, by omega⟩ : Fin (m + 1)).val = m - t.val := rfl
      omega
    rw [ite_eq_right h]
    simp only [oneB, ite_eq_right hd]

/-- Every single-`b` word occurs exactly once at full length. -/
theorem runGenomeSym_readCount_oneB (b : DNA) (hb : b ≠ 0) (m : ℕ)
    (k : Fin (m + 1)) :
    readCount (runGenomeSym b m) (m + 1) (oneB b (m + 1) k) = 1 := by
  have hfilter : Finset.univ.filter
      (fun t : Fin (runGenomeSym b m).len =>
        (runGenomeSym b m).window (m + 1) t = oneB b (m + 1) k)
      = {⟨m - k.val, by rw [runGenomeSym_len]; omega⟩} := by
    ext t
    have ht : t.val ≤ m := by
      have := t.isLt
      change t.val < m + 1 at this
      omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [runGenomeSym_window_eq_oneB]
    constructor
    · intro h
      have hinj := oneB_injective b hb (m + 1) h
      apply Fin.ext
      have hv := congrArg Fin.val hinj
      have h2 : (⟨m - t.val, by omega⟩ : Fin (m + 1)).val = m - t.val := rfl
      show t.val = m - k.val
      omega
    · intro h
      rw [h]
      congr 1
      apply Fin.ext
      show m - (m - k.val) = k.val
      omega
  unfold readCount
  rw [hfilter, Finset.card_singleton]

/-- The all-`A` word does not occur at full length. -/
theorem runGenomeSym_readCount_allA (b : DNA) (hb : b ≠ 0) (m : ℕ) :
    readCount (runGenomeSym b m) (m + 1) (allA (m + 1)) = 0 := by
  have hempty : Finset.univ.filter
      (fun t : Fin (runGenomeSym b m).len =>
        (runGenomeSym b m).window (m + 1) t = allA (m + 1)) = ∅ := by
    ext t
    have ht : t.val ≤ m := by
      have := t.isLt
      change t.val < m + 1 at this
      omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    intro h
    have hw := congrFun h ⟨m - t.val, by omega⟩
    rw [runGenomeSym_window_eq_oneB] at hw
    have h2 : oneB b (m + 1) ⟨m - t.val, by omega⟩ ⟨m - t.val, by omega⟩ = b := by
      simp [oneB]
    rw [h2] at hw
    have h3 : allA (m + 1) ⟨m - t.val, by omega⟩ = (0 : DNA) := rfl
    rw [h3] at hw
    exact hb hw
  unfold readCount
  rw [hempty, Finset.card_empty]

/-- No other word occurs at full length. -/
theorem runGenomeSym_readCount_other (b : DNA) (m : ℕ) (w : DNARead (m + 1))
    (hall : w ≠ allA (m + 1)) (hone : ∀ k : Fin (m + 1), w ≠ oneB b (m + 1) k) :
    readCount (runGenomeSym b m) (m + 1) w = 0 := by
  have hempty : Finset.univ.filter
      (fun t : Fin (runGenomeSym b m).len =>
        (runGenomeSym b m).window (m + 1) t = w) = ∅ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    intro h
    rw [runGenomeSym_window_eq_oneB] at h
    by_cases ha : w = allA (m + 1)
    · exact hall ha
    · exact hone _ h.symm
  unfold readCount
  rw [hempty, Finset.card_empty]

/-- Every one-symbol genome is primitive. -/
theorem runGenomeSym_primitive (b : DNA) (hb : b ≠ 0) (m : ℕ) :
    (runGenomeSym b m).IsPrimitive := by
  rintro ⟨H, hH, U, q, hq, heq, hperiod⟩
  change H * q = m + 1 at heq
  have hm : H ≤ m := by nlinarith
  have h1 := hperiod ⟨m, by change m < m + 1; omega⟩
  have h2 := hperiod ⟨m - H, by change m - H < m + 1; omega⟩
  change (if m = m then b else 0) = U ⟨m % H, Nat.mod_lt _ hH⟩ at h1
  change (if m - H = m then b else 0) = U ⟨(m - H) % H, Nat.mod_lt _ hH⟩ at h2
  rw [ite_eq_left rfl] at h1
  rw [ite_eq_right (by omega : m - H ≠ m)] at h2
  have hidx : (⟨m % H, Nat.mod_lt _ hH⟩ : Fin H) = ⟨(m - H) % H, Nat.mod_lt _ hH⟩ := by
    apply Fin.ext
    exact Nat.mod_eq_sub_mod hm
  rw [hidx, ← h2] at h1
  exact hb h1

/-! ## Symbol counts -/

theorem runGenomeSym_count_b (b : DNA) (hb : b ≠ 0) (m : ℕ) :
    (Finset.univ.filter
      (fun i : Fin (runGenomeSym b m).len => (runGenomeSym b m).sym i = b)).card = 1 := by
  have h : Finset.univ.filter
      (fun i : Fin (runGenomeSym b m).len => (runGenomeSym b m).sym i = b)
      = {⟨m, by rw [runGenomeSym_len]; omega⟩} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hh
      apply Fin.ext
      by_contra hi
      have hb0 : b = 0 := by
        have := hh
        rw [runGenomeSym_sym] at this
        rw [ite_eq_right hi] at this
        exact this.2.symm
      exact hb hb0
    · intro hi
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hi, runGenomeSym_sym]
      simp
  rw [h, Finset.card_singleton]

theorem runGenomeSym_count_zero (b : DNA) (hb : b ≠ 0) (m : ℕ) :
    (Finset.univ.filter
      (fun i : Fin (runGenomeSym b m).len => (runGenomeSym b m).sym i = 0)).card = m := by
  have h : Finset.univ.filter
      (fun i : Fin (runGenomeSym b m).len => (runGenomeSym b m).sym i = 0)
      = Finset.univ.erase ⟨m, by rw [runGenomeSym_len]; omega⟩ := by
    ext i
    rw [Finset.mem_filter, Finset.mem_erase]
    constructor
    · intro hh
      refine ⟨?_, Finset.mem_univ _⟩
      intro hi
      have hb0 : b = 0 := by
        have h' := hh
        rw [hi, runGenomeSym_sym] at h'
        simpa using h'.2
      exact hb hb0
    · rintro ⟨hi, _⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [runGenomeSym_sym]
      rw [ite_eq_right]
      intro hv
      exact hi (Fin.ext hv)
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    runGenomeSym_len]
  omega

theorem runGenomeSym_count_other (b : DNA) (m : ℕ) (a : DNA)
    (hab : a ≠ b) (ha0 : a ≠ 0) :
    (Finset.univ.filter
      (fun i : Fin (runGenomeSym b m).len => (runGenomeSym b m).sym i = a)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  intro hh
  rw [runGenomeSym_sym] at hh
  by_cases hi : i.val = m
  · rw [ite_eq_left hi] at hh
    exact hab hh.symm
  · rw [ite_eq_right hi] at hh
    exact ha0 hh.symm

/-- At the full length a one-symbol genome has a singleton spectrum fibre. -/
theorem runGenomeSym_fibre_full (b : DNA) (hb : b ≠ 0) (m : ℕ) :
    spectrumFibreCard (runGenomeSym b m) (m + 1) = 1 := by
  rw [fibre_one_iff]
  intro D hlen hcount
  have hcnt (a : DNA) :
      (Finset.univ.filter (fun i : Fin D.len => D.sym i = a)).card =
      (Finset.univ.filter
        (fun i : Fin (runGenomeSym b m).len => (runGenomeSym b m).sym i = a)).card :=
    symbol_count_eq_of_spectrum (runGenomeSym b m) D (m + 1) (by omega) hcount a
  have hcb := hcnt b
  rw [runGenomeSym_count_b b hb m] at hcb
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcb
  have hc_iff (i : Fin D.len) : D.sym i = b ↔ i = j := by
    have hh := Finset.ext_iff.mp hj i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hh
    exact hh
  have hall (i : Fin D.len) : D.sym i = 0 ∨ D.sym i = b := by
    by_contra hn
    have h1 : D.sym i ≠ b := by
      intro h; exact hn (Or.inr h)
    have h2 : D.sym i ≠ 0 := by
      intro h; exact hn (Or.inl h)
    have hz := (hcnt (D.sym i)).trans (runGenomeSym_count_other b m (D.sym i) h1 h2)
    have hp : 0 < (Finset.univ.filter (fun j : Fin D.len => D.sym j = D.sym i)).card := by
      apply Finset.card_pos.mpr
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
  rcases D with ⟨G, hG, d⟩
  change G = m + 1 at hlen
  subst hlen
  let D : DNAGenome := ⟨m + 1, hG, d⟩
  have hc_iff' (i : Fin (m + 1)) : d i = b ↔ i = j := hc_iff i
  have hall' (i : Fin (m + 1)) : d i = 0 ∨ d i = b := hall i
  refine ⟨rfl, j.val + 1, ?_⟩
  intro i
  change d ⟨(i.val + (j.val + 1)) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ =
    if i.val = m then b else 0
  let x : Fin (m + 1) :=
    ⟨(i.val + (j.val + 1)) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  change d x = _
  have hiLt : i.val < m + 1 := i.isLt
  have hjLt : j.val < m + 1 := j.isLt
  have hx : x = j ↔ i.val = m := by
    constructor
    · intro he
      have he' := congrArg Fin.val he
      change (i.val + (j.val + 1)) % (m + 1) = j.val at he'
      by_cases hlt : i.val + (j.val + 1) < m + 1
      · rw [Nat.mod_eq_of_lt hlt] at he'
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : m + 1 ≤ i.val + (j.val + 1)),
          Nat.mod_eq_of_lt (by omega : i.val + (j.val + 1) - (m + 1) < m + 1)] at he'
        omega
    · intro hi
      apply Fin.ext
      change (i.val + (j.val + 1)) % (m + 1) = j.val
      rw [Nat.mod_eq_sub_mod (by omega : m + 1 ≤ i.val + (j.val + 1)),
        Nat.mod_eq_of_lt (by omega : i.val + (j.val + 1) - (m + 1) < m + 1)]
      omega
  by_cases hi : i.val = m
  · rw [ite_eq_left hi]
    exact (hc_iff' x).mpr (hx.mpr hi)
  · rw [ite_eq_right hi]
    rcases hall' x with hx0 | hxb
    · exact hx0
    · exact False.elim (hi (hx.mp ((hc_iff' x).mp hxb)))

#print axioms runGenomeSym_fibre_full
#print axioms runGenomeSym_primitive

/-- Rotations have the same uniform-start read law. -/
theorem readLaw_eq_of_isRotation {D S : DNAGenome} (h : IsRotation D S) (L : ℕ) :
    readLaw D L = readLaw S L := by
  have hc : rotationClass D = rotationClass S := (rotationClass_eq_iff D S).mpr h
  have h1 := rotationClass_readLaw D L
  have h2 := rotationClass_readLaw S L
  rw [hc] at h1
  exact h1.symm.trans h2

/-- `A^(L-1)G` has no `C` symbol, so no cyclic position equals `C`. -/
theorem runGenomeSym_cycl_ne_one (L : ℕ) (i : ℕ) :
    (runGenomeSym 2 (L - 1)).cycl i ≠ (1 : DNA) := by
  have h : (runGenomeSym 2 (L - 1)).cycl i =
      (if i % ((L - 1) + 1) = L - 1 then (2 : DNA) else 0) := rfl
  rw [h]
  by_cases hc : i % ((L - 1) + 1) = L - 1
  · rw [ite_eq_left hc]
    decide
  · rw [ite_eq_right hc]
    decide

/-- The single-`C` word has zero mass under `A^(L-1)G`, for every read length. -/
theorem runGenomeSym_readLaw_oneC_zero (L : ℕ) (k : Fin L) :
    readLaw (runGenomeSym 2 (L - 1)) L (oneC L k) = 0 := by
  have hcount : readCount (runGenomeSym 2 (L - 1)) L (oneC L k) = 0 := by
    apply Finset.card_eq_zero.mpr
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    intro h
    have hh := congrFun h k
    have hw : (runGenomeSym 2 (L - 1)).window L t k =
        (runGenomeSym 2 (L - 1)).cycl (t.val + k.val) := rfl
    rw [hw] at hh
    have h1 : oneC L k k = (1 : DNA) := by simp [oneC]
    rw [h1] at hh
    exact runGenomeSym_cycl_ne_one L _ hh
  calc readLaw (runGenomeSym 2 (L - 1)) L (oneC L k)
      = ((readCount (runGenomeSym 2 (L - 1)) L (oneC L k) : ℕ) : ℝ) /
          ((runGenomeSym 2 (L - 1)).len : ℝ) := circularReadPMF_eq_count _ _ _
    _ = 0 := by rw [hcount]; simp

/-- The single-`C` word has mass exactly `1/L` under `A^(L-1)C`. -/
theorem runGenome_readLaw_oneC_pos (L : ℕ) (hL : 2 ≤ L) (k : Fin L) :
    readLaw (runGenome (L - 1)) L (oneC L k) = 1 / (L : ℝ) := by
  have h := runGenome_readLaw_oneC (L - 1) L (by omega) k
  have hg1 : (L - 1) + 1 = L := by omega
  rwa [hg1] at h

/-- The two one-symbol genomes `A^(L-1)C` and `A^(L-1)G` are not rotations. -/
theorem not_rotation_runGenome_runGenomeSym (L : ℕ) (hL : 2 ≤ L) :
    ¬ IsRotation (runGenome (L - 1)) (runGenomeSym 2 (L - 1)) := by
  have hne : readLaw (runGenome (L - 1)) L ≠ readLaw (runGenomeSym 2 (L - 1)) L := by
    intro he
    have h1 := congrFun he (oneC L ⟨0, by omega⟩)
    rw [runGenome_readLaw_oneC_pos L hL ⟨0, by omega⟩,
      runGenomeSym_readLaw_oneC_zero L ⟨0, by omega⟩] at h1
    have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    exact absurd h1 (div_ne_zero one_ne_zero hL0)
  intro h
  exact hne (readLaw_eq_of_isRotation h L)

/-- The class of genomes at lengths `L..B`: primitive, and the `L`-spectrum
fibre is a singleton rotation class. -/
def InClass (B L : ℕ) (S : DNAGenome) : Prop :=
  S.IsPrimitive ∧ L ≤ S.len ∧ S.len ≤ B ∧ spectrumFibreCard S L = 1

/-- `A^(L-1)C` meets the class at `B = L`. -/
theorem runGenome_mem_class (L : ℕ) (hL : 2 ≤ L) :
    InClass L L (runGenome (L - 1)) := by
  refine ⟨run_primitive _, ?_, ?_, ?_⟩
  · show L ≤ (L - 1) + 1
    omega
  · show (L - 1) + 1 ≤ L
    omega
  · exact fibre_one_positive _ L (by omega)

/-- `A^(L-1)G` meets the class at `B = L`. -/
theorem runGenomeSym_mem_class (L : ℕ) (hL : 2 ≤ L) :
    InClass L L (runGenomeSym 2 (L - 1)) := by
  refine ⟨runGenomeSym_primitive 2 (by decide) (L - 1), by rw [runGenomeSym_len]; omega,
    by rw [runGenomeSym_len]; omega, ?_⟩
  have h := runGenomeSym_fibre_full 2 (by decide) (L - 1)
  rwa [show (L - 1) + 1 = L by omega] at h

#print axioms not_rotation_runGenome_runGenomeSym
#print axioms runGenome_mem_class
#print axioms runGenomeSym_mem_class

/-! ## Randomized estimators: mass of the output event

A randomized estimator is a probability mass over genomes, finitely
supported in a finite set `C`. This covers every algorithmic estimator
(the output space is infinite, but each run has finite support). -/

/-- Mass a randomized estimator puts on rotation classes of `S`. -/
noncomputable def outputMass {L n : ℕ} (A : (Fin n → DNARead L) → DNAGenome → ℝ)
    (C : Finset DNAGenome) (r : Fin n → DNARead L) (S : DNAGenome) : ℝ :=
  ∑ D ∈ C, A r D * (if IsRotation D S then 1 else 0)

/-- Error mass of a randomized estimator against `S`. -/
noncomputable def errorMass {L n : ℕ} (A : (Fin n → DNARead L) → DNAGenome → ℝ)
    (C : Finset DNAGenome) (r : Fin n → DNARead L) (S : DNAGenome) : ℝ :=
  ∑ D ∈ C, A r D * (if IsRotation D S then 0 else 1)

theorem outputMass_nonneg {L n : ℕ} (A : (Fin n → DNARead L) → DNAGenome → ℝ)
    (C : Finset DNAGenome)
    (hA : ∀ r, (∀ D, 0 ≤ A r D) ∧ ∑ D ∈ C, A r D = 1)
    (r : Fin n → DNARead L) (S : DNAGenome) : 0 ≤ outputMass A C r S :=
  Finset.sum_nonneg fun D _ =>
    mul_nonneg ((hA r).1 D) (by split_ifs <;> norm_num)

theorem errorMass_nonneg {L n : ℕ} (A : (Fin n → DNARead L) → DNAGenome → ℝ)
    (C : Finset DNAGenome)
    (hA : ∀ r, (∀ D, 0 ≤ A r D) ∧ ∑ D ∈ C, A r D = 1)
    (r : Fin n → DNARead L) (S : DNAGenome) : 0 ≤ errorMass A C r S :=
  Finset.sum_nonneg fun D _ =>
    mul_nonneg ((hA r).1 D) (by split_ifs <;> norm_num)

theorem outputMass_add_error {L n : ℕ} (A : (Fin n → DNARead L) → DNAGenome → ℝ)
    (C : Finset DNAGenome)
    (hA : ∀ r, (∀ D, 0 ≤ A r D) ∧ ∑ D ∈ C, A r D = 1)
    (r : Fin n → DNARead L) (S : DNAGenome) :
    outputMass A C r S + errorMass A C r S = 1 := by
  unfold outputMass errorMass
  rw [← Finset.sum_add_distrib]
  calc ∑ D ∈ C, (A r D * (if IsRotation D S then 1 else 0) +
        A r D * (if IsRotation D S then 0 else 1))
      = ∑ D ∈ C, A r D := by
        apply Finset.sum_congr rfl
        intro D _
        by_cases h : IsRotation D S <;> simp [h]
    _ = 1 := (hA r).2

theorem errorMass_eq_one_sub {L n : ℕ} (A : (Fin n → DNARead L) → DNAGenome → ℝ)
    (C : Finset DNAGenome)
    (hA : ∀ r, (∀ D, 0 ≤ A r D) ∧ ∑ D ∈ C, A r D = 1)
    (r : Fin n → DNARead L) (S : DNAGenome) :
    errorMass A C r S = 1 - outputMass A C r S := by
  have := outputMass_add_error A C hA r S
  linarith

/-- For two classes with different read laws, the rotation masses of any
randomized output sum to at most one. -/
theorem outputMass_add_le_one {L n : ℕ} (A : (Fin n → DNARead L) → DNAGenome → ℝ)
    (C : Finset DNAGenome)
    (hA : ∀ r, (∀ D, 0 ≤ A r D) ∧ ∑ D ∈ C, A r D = 1)
    (r : Fin n → DNARead L) (S T : DNAGenome)
    (hlaw : readLaw S L ≠ readLaw T L) :
    outputMass A C r S + outputMass A C r T ≤ 1 := by
  unfold outputMass
  rw [← Finset.sum_add_distrib]
  calc ∑ D ∈ C, (A r D * (if IsRotation D S then 1 else 0) +
        A r D * (if IsRotation D T then 1 else 0))
      ≤ ∑ D ∈ C, A r D := by
        apply Finset.sum_le_sum
        intro D _
        have hpt : (if IsRotation D S then (1 : ℝ) else 0) +
            (if IsRotation D T then (1 : ℝ) else 0) ≤ 1 := by
          by_cases h1 : IsRotation D S
          · have h2 : ¬ IsRotation D T := by
              intro h2
              apply hlaw
              exact (readLaw_eq_of_isRotation h1 L).symm.trans
                (readLaw_eq_of_isRotation h2 L)
            simp [h1, h2]
          · by_cases h2 : IsRotation D T <;> simp [h1, h2]
        calc A r D * (if IsRotation D S then 1 else 0) +
              A r D * (if IsRotation D T then 1 else 0)
            = A r D * ((if IsRotation D S then 1 else 0) +
                (if IsRotation D T then 1 else 0)) := by ring
          _ ≤ A r D * 1 := mul_le_mul_of_nonneg_left hpt ((hA r).1 D)
          _ = A r D := mul_one _
    _ = 1 := (hA r).2

theorem readLaw_ne_runGenome_runGenomeSym (L : ℕ) (hL : 2 ≤ L) :
    readLaw (runGenome (L - 1)) L ≠ readLaw (runGenomeSym 2 (L - 1)) L := by
  intro he
  have h1 := congrFun he (oneC L ⟨0, by omega⟩)
  rw [runGenome_readLaw_oneC_pos L hL ⟨0, by omega⟩,
    runGenomeSym_readLaw_oneC_zero L ⟨0, by omega⟩] at h1
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  exact absurd h1 (div_ne_zero one_ne_zero hL0)

/-- At `B = L` and zero reads, every finitely supported randomized estimator
has maximal error at least `1/2` on the two one-symbol classes. -/
theorem zero_read_randomized_lower (L : ℕ) (hL : 2 ≤ L)
    (A : (Fin 0 → DNARead L) → DNAGenome → ℝ) (C : Finset DNAGenome)
    (hA : ∀ r, (∀ D, 0 ≤ A r D) ∧ ∑ D ∈ C, A r D = 1) :
    (1 / 2 : ℝ) ≤
      max (errorMass A C (fun i => i.elim0) (runGenome (L - 1)))
        (errorMass A C (fun i => i.elim0) (runGenomeSym 2 (L - 1))) := by
  let r0 : Fin 0 → DNARead L := fun i => i.elim0
  let S := runGenome (L - 1)
  let T := runGenomeSym 2 (L - 1)
  have hlaw : readLaw S L ≠ readLaw T L := by
    dsimp [S, T]
    exact readLaw_ne_runGenome_runGenomeSym L hL
  have h := outputMass_add_le_one A C hA r0 S T hlaw
  have e1 := errorMass_eq_one_sub A C hA r0 S
  have e2 := errorMass_eq_one_sub A C hA r0 T
  have a1 := outputMass_nonneg A C hA r0 S
  have a2 := outputMass_nonneg A C hA r0 T
  have hmax : ((1 - outputMass A C r0 S) + (1 - outputMass A C r0 T)) / 2 ≤
      max (1 - outputMass A C r0 S) (1 - outputMass A C r0 T) := by
    rcases le_total (1 - outputMass A C r0 S) (1 - outputMass A C r0 T) with hc | hc
    · rw [max_eq_right hc]
      linarith
    · rw [max_eq_left hc]
      linarith
  rw [e1, e2]
  nlinarith

/-- Hence no randomized estimator has maximal error at most `δ ≤ 1/8` at
`B = L` with zero reads. -/
theorem zero_read_randomized_impossible (L : ℕ) (hL : 2 ≤ L)
    (δ : ℝ) (hδ : δ ≤ 1 / 8)
    (A : (Fin 0 → DNARead L) → DNAGenome → ℝ) (C : Finset DNAGenome)
    (hA : ∀ r, (∀ D, 0 ≤ A r D) ∧ ∑ D ∈ C, A r D = 1) :
    ¬ (max (errorMass A C (fun i => i.elim0) (runGenome (L - 1)))
        (errorMass A C (fun i => i.elim0) (runGenomeSym 2 (L - 1))) ≤ δ) := by
  have h := zero_read_randomized_lower L hL A C hA
  linarith

/-! ## Randomized comparator lower bound for `B > L` -/

/-- `A^(g-1)C` meets the class with ceiling `g+1`. -/
theorem runGenome_mem_class_of_le (g L : ℕ) (hL : 2 ≤ L) (hg : L ≤ g) :
    InClass (g + 1) L (runGenome (g - 1)) := by
  refine ⟨run_primitive _, ?_, ?_, fibre_one_positive _ L (by omega)⟩
  · show L ≤ (g - 1) + 1
    omega
  · show (g - 1) + 1 ≤ g + 1
    omega

/-- `A^gC` meets the class with ceiling `g+1`. -/
theorem runGenome_mem_class_of_le' (g L : ℕ) (hL : 2 ≤ L) (hg : L ≤ g) :
    InClass (g + 1) L (runGenome g) := by
  refine ⟨run_primitive _, ?_, ?_, fibre_one_positive _ L (by omega)⟩
  · show L ≤ g + 1
    omega
  · show g + 1 ≤ g + 1
    omega

/-- Exact randomized comparator lower bound: any finitely supported randomized
estimator whose error mass is at most `δ` on every genome of the class
`InClass (g+1) L` needs `log(1/(4δ)) g^2 (g+1-L)/(2L)` reads. -/
theorem clean_randomized_testing_lower (g L : ℕ) (hL : 2 ≤ L) (hg : L ≤ g)
    (δ : ℝ) (hδ0 : 0 < δ) (n : ℕ)
    (A : (Fin n → DNARead L) → DNAGenome → ℝ) (C : Finset DNAGenome)
    (hA : ∀ r, (∀ D, 0 ≤ A r D) ∧ ∑ D ∈ C, A r D = 1)
    (hsup : ∀ S, InClass (g + 1) L S →
      ∑ r, tupleLikelihood (readLaw S L) n r * errorMass A C r S ≤ δ) :
    Real.log (1 / (4 * δ)) * ((g : ℝ) ^ 2 * ((g + 1 - L : ℕ) : ℝ)) /
      (2 * (L : ℝ)) ≤ (n : ℝ) := by
  let S0 := runGenome (g - 1)
  let T0 := runGenome g
  let f : (Fin n → DNARead L) → ℝ := fun r => outputMass A C r S0
  have hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1 := by
    intro r
    refine ⟨outputMass_nonneg A C hA r S0, ?_⟩
    have h1 := outputMass_add_error A C hA r S0
    have h2 := errorMass_nonneg A C hA r S0
    linarith
  have hmain : max
      (∑ r, tupleLikelihood (readLaw S0 L) n r * (1 - f r))
      (∑ r, tupleLikelihood (readLaw T0 L) n r * f r) ≤ δ := by
    have h1 : ∑ r, tupleLikelihood (readLaw S0 L) n r * (1 - f r) =
        ∑ r, tupleLikelihood (readLaw S0 L) n r * errorMass A C r S0 := by
      apply Finset.sum_congr rfl
      intro r _
      have h := outputMass_add_error A C hA r S0
      have hf' : f r = outputMass A C r S0 := rfl
      rw [hf']
      have : 1 - outputMass A C r S0 = errorMass A C r S0 := by linarith
      rw [this]
    have h2 : ∑ r, tupleLikelihood (readLaw T0 L) n r * f r ≤
        ∑ r, tupleLikelihood (readLaw T0 L) n r * errorMass A C r T0 := by
      apply Finset.sum_le_sum
      intro r _
      apply mul_le_mul_of_nonneg_left _
        (tupleLikelihood_nonneg _ _ _ (circularReadPMF_isPmf _ _).1)
      have hlaw : readLaw S0 L ≠ readLaw T0 L := by
        intro he
        have hrot := SingletonLengthSeparation.equal_law_rotation S0 T0 L hL
          (run_primitive _) (fibre_one_positive _ L (by omega))
          (run_primitive _) (fibre_one_positive _ L (by omega)) he.symm
        have h1 := hrot.1
        have h2 : (runGenome g).len = g + 1 := rfl
        have h3 : (runGenome (g - 1)).len = g := by
          show (g - 1) + 1 = g
          omega
        dsimp [S0, T0] at h1
        omega
      have h := outputMass_add_le_one A C hA r S0 T0 hlaw
      have e := outputMass_add_error A C hA r T0
      have a := outputMass_nonneg A C hA r S0
      linarith
    rw [h1]
    exact max_le (hsup S0 (runGenome_mem_class_of_le g L hL hg))
      (h2.trans (hsup T0 (runGenome_mem_class_of_le' g L hL hg)))
  exact adjacent_testing_lower g L hL hg δ hδ0 n f hf hmain

/-- Packaged randomized comparator bound `B^2(B-L)/L log(1/δ)/24 ≤ n`,
`B = g+1`, `δ ≤ 1/8`. -/
theorem clean_randomized_minimax_lower (g L : ℕ) (hL : 2 ≤ L) (hg : L ≤ g)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (n : ℕ)
    (A : (Fin n → DNARead L) → DNAGenome → ℝ) (C : Finset DNAGenome)
    (hA : ∀ r, (∀ D, 0 ≤ A r D) ∧ ∑ D ∈ C, A r D = 1)
    (hsup : ∀ S, InClass (g + 1) L S →
      ∑ r, tupleLikelihood (readLaw S L) n r * errorMass A C r S ≤ δ) :
    ((g + 1 : ℕ) : ℝ) ^ 2 * (((g + 1) - L : ℕ) : ℝ) / (L : ℝ) *
      Real.log (1 / δ) / 24 ≤ (n : ℝ) := by
  have hexact := clean_randomized_testing_lower g L hL hg δ hδ0 n A C hA hsup
  have hlog : Real.log (1 / δ) / 3 ≤ Real.log (1 / (4 * δ)) := by
    have h4δ : Real.log (4 * δ) = Real.log 4 + Real.log δ :=
      Real.log_mul (by norm_num) hδ0.ne'
    have hinv : Real.log (1 / (4 * δ)) = -Real.log (4 * δ) := by
      rw [one_div, Real.log_inv]
    have hinvδ : Real.log (1 / δ) = -Real.log δ := by
      rw [one_div, Real.log_inv]
    have h8 : (8 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith
    have hlog8 : Real.log 8 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h8
    have hlog8' : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast
      ring
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [hinv, hinvδ, h4δ, hlog4]
    nlinarith [hlog8, hlog8']
  have hg2 : ((g + 1 : ℕ) : ℝ) ^ 2 / 4 ≤ (g : ℝ) ^ 2 := by
    have hcast : ((g + 1 : ℕ) : ℝ) = (g : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
    nlinarith [sq_nonneg ((g : ℝ) - 1)]
  have htarget : ((g + 1 : ℕ) : ℝ) ^ 2 * (((g + 1) - L : ℕ) : ℝ) / (L : ℝ) *
      Real.log (1 / δ) / 24
      = ((((g + 1 : ℕ) : ℝ) ^ 2 / 4) * (((g + 1) - L : ℕ) : ℝ) *
          (Real.log (1 / δ) / 3)) / (2 * (L : ℝ)) := by ring
  rw [htarget]
  have hstep : ((((g + 1 : ℕ) : ℝ) ^ 2 / 4) * (((g + 1) - L : ℕ) : ℝ) *
        (Real.log (1 / δ) / 3)) / (2 * (L : ℝ))
      ≤ ((g : ℝ) ^ 2 * ((g + 1 - L : ℕ) : ℝ) * Real.log (1 / (4 * δ))) /
        (2 * (L : ℝ)) := by
    have hlog0 : (0 : ℝ) ≤ Real.log (1 / δ) / 3 := by
      apply div_nonneg _ (by norm_num)
      apply Real.log_nonneg
      rw [le_div_iff₀ hδ0]
      linarith
    have hq0 : (0 : ℝ) ≤ ((g + 1 - L : ℕ) : ℝ) := by positivity
    apply div_le_div_of_nonneg_right _ (by positivity)
    gcongr
  refine hstep.trans ?_
  convert hexact using 1
  ring

#print axioms outputMass_add_le_one
#print axioms zero_read_randomized_lower
#print axioms zero_read_randomized_impossible
#print axioms clean_randomized_testing_lower
#print axioms clean_randomized_minimax_lower
end AssemblyP1.CleanBoundaryL
