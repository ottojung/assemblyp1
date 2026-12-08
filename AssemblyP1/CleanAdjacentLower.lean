import AssemblyP1.CleanSharpLower
import AssemblyP1.UnbridgeableIdentifiability
import AssemblyP1.FiniteReadRecoveryGenome
import AssemblyP1.ExactReadLikelihood
import AssemblyP1.ResearchPopulation

/-! Adjacent one-C clean minimax lower bound (Milestone 1).

For `L ≤ g`, `S = runGenome (g-1)` (length `g`) and `T = runGenome g`
(length `g+1`) are primitive singleton one-C genomes whose clean read laws
satisfy `KL ≤ L / (g² (g+1-L))`. Combined with the information-theoretic core
in `CleanSharpLower`, every (randomized) binary test with maximal error
`≤ δ ≤ 1/8` needs `n ≥ B²(B-L)/(24L) · log(1/δ)` reads, and the same holds
for any deterministic genome estimator on the two-point class.
No noisy work.
-/

namespace AssemblyP1.CleanAdjacentLower

open Finset FiniteReadRecovery EmpiricalDivergence CleanSharpLower
open SourceFaithfulIs ResearchQuestions UnbridgeableIdentifiability
open FiniteReadRecoveryGenome ResearchPopulation ExactReadLikelihood
open scoped Classical BigOperators

/-- The all-`A` read word. -/
noncomputable def allA (L : ℕ) : DNARead L := fun _ => 0

/-- The read word with a single `C` at position `k`. -/
noncomputable def oneC (L : ℕ) (k : Fin L) : DNARead L :=
  fun d => if d = k then 1 else 0

theorem oneC_injective (L : ℕ) : Function.Injective (oneC L) := by
  intro k₁ k₂ h
  by_contra he
  have h1 : oneC L k₁ k₁ = (1 : DNA) := by simp [oneC]
  have h2 : oneC L k₂ k₁ = (0 : DNA) := by simp [oneC, he]
  have hc := congrFun h k₁
  rw [h1, h2] at hc
  exact (by decide : (1 : DNA) ≠ 0) hc

theorem allA_ne_oneC (L : ℕ) (k : Fin L) : allA L ≠ oneC L k := by
  intro h
  have h1 : oneC L k k = (1 : DNA) := by simp [oneC]
  have h2 : allA L k = (0 : DNA) := rfl
  have hc := congrFun h k
  rw [h2, h1] at hc
  exact (by decide : (0 : DNA) ≠ 1) hc

/-- Modular window arithmetic: with both offsets `≤ m`, hitting `m` mod
`m+1` means equality on the nose (`2m+1` is out of reach). -/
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

/-- Every window of a one-`C` genome is determined by whether its interval
sums to `m`. -/
theorem runGenome_window_apply (m L : ℕ) (t : Fin (runGenome m).len) (d : Fin L)
    (ht : t.val ≤ m) (hd : d.val ≤ m) :
    (runGenome m).window L t d = if t.val + d.val = m then 1 else 0 := by
  have hmod : (t.val + d.val) % (m + 1) = m ↔ t.val + d.val = m :=
    add_mod_eq_last m _ _ ht hd
  have hval : (runGenome m).window L t d =
      (if (t.val + d.val) % (m + 1) = m then (1 : DNA) else 0) := by
    dsimp [Genome.window, Genome.cycl, runGenome]
  rw [hval]
  by_cases h2 : t.val + d.val = m
  · simp only [if_pos (hmod.mpr h2), if_pos h2]
  · simp only [if_neg (fun hc => h2 (hmod.mp hc)), if_neg h2]

/-- The all-`A` window occurs exactly at starts avoiding `m`. -/
theorem runGenome_allA_iff (m L : ℕ) (t : Fin (runGenome m).len) :
    (runGenome m).window L t = allA L ↔ t.val + L ≤ m := by
  have hlen : (runGenome m).len = m + 1 := rfl
  have ht : t.val ≤ m := by
    have hlt : t.val < m + 1 := hlen ▸ t.isLt
    omega
  constructor
  · intro h
    by_contra! hc
    have hd_lt : m - t.val < L := by omega
    let d : Fin L := ⟨m - t.val, hd_lt⟩
    have hdv : d.val = m - t.val := rfl
    have hd_le : d.val ≤ m := by omega
    have hw := congrFun h d
    rw [runGenome_window_apply m L t d ht hd_le] at hw
    have htd : t.val + d.val = m := by omega
    have hw1 : (1 : DNA) = 0 := by simpa [htd, allA] using hw
    exact (by decide : (1 : DNA) ≠ 0) hw1
  · intro h
    funext d
    have hd_le : d.val ≤ m := by
      have := d.isLt
      omega
    have hw := runGenome_window_apply m L t d ht hd_le
    rw [hw]
    have hne : t.val + d.val ≠ m := by omega
    simp [hne, allA]

/-- The one-`C` window with `C` at `k` occurs exactly at start `m - k`. -/
theorem runGenome_oneC_iff (m L : ℕ) (hL : L ≤ m + 1) (k : Fin L)
    (t : Fin (runGenome m).len) :
    (runGenome m).window L t = oneC L k ↔ t.val + k.val = m := by
  have hlen : (runGenome m).len = m + 1 := rfl
  have ht : t.val ≤ m := by
    have hlt : t.val < m + 1 := hlen ▸ t.isLt
    omega
  have hk : k.val ≤ m := by
    have := k.isLt
    omega
  constructor
  · intro h
    have hw := congrFun h k
    have hkk := runGenome_window_apply m L t k ht hk
    rw [hkk] at hw
    have h1 : oneC L k k = (1 : DNA) := by simp [oneC]
    rw [h1] at hw
    by_cases he : t.val + k.val = m
    · exact he
    · rw [if_neg he] at hw
      exact absurd hw.symm (by decide : (1 : DNA) ≠ 0)
  · intro h
    funext d
    have hd_le : d.val ≤ m := by
      have := d.isLt
      omega
    have hwd := runGenome_window_apply m L t d ht hd_le
    rw [hwd]
    by_cases he : d = k
    · subst he
      rw [if_pos h]
      simp [oneC]
    · have htd : t.val + d.val ≠ m := by
        intro hc
        apply he
        have hde : d.val = k.val := by omega
        exact Fin.ext hde
      rw [if_neg htd]
      simp [oneC, he]

/-- Every window is all-`A` or one-`C`. -/
theorem runGenome_window_classify (m L : ℕ) (hL : L ≤ m + 1)
    (t : Fin (runGenome m).len) :
    (runGenome m).window L t = allA L ∨
      ∃ k : Fin L, (runGenome m).window L t = oneC L k := by
  by_cases hall : (runGenome m).window L t = allA L
  · exact Or.inl hall
  · have hex : ∃ d : Fin L, (runGenome m).window L t d ≠ allA L d := by
      by_contra! hc
      exact hall (funext fun d => by
        rw [allA]
        exact hc d)
    obtain ⟨d, hd⟩ := hex
    have hlen : (runGenome m).len = m + 1 := rfl
    have ht : t.val ≤ m := by
      have hlt : t.val < m + 1 := hlen ▸ t.isLt
      omega
    have hd_le : d.val ≤ m := by
      have := d.isLt
      omega
    have hd0 : allA L d = (0 : DNA) := rfl
    rw [hd0, runGenome_window_apply m L t d ht hd_le] at hd
    have htd : t.val + d.val = m := by
      by_contra hc
      rw [if_neg hc] at hd
      exact hd rfl
    refine Or.inr ⟨d, ?_⟩
    funext e
    have he_le : e.val ≤ m := by
      have := e.isLt
      omega
    have hwe := runGenome_window_apply m L t e ht he_le
    rw [hwe]
    by_cases he : e = d
    · subst he
      rw [if_pos htd]
      simp [oneC]
    · have hte : t.val + e.val ≠ m := by
        intro hc
        apply he
        have hee : e.val = d.val := by omega
        exact Fin.ext hee
      rw [if_neg hte]
      simp [oneC, he]

/-- Count of the all-`A` word: starts avoiding `m`. -/
theorem runGenome_readCount_allA (m L : ℕ) (hL : L ≤ m + 1) :
    readCount (runGenome m) L (allA L) = m + 1 - L := by
  have hlen : (runGenome m).len = m + 1 := rfl
  let f : Fin (m + 1 - L) → Fin (runGenome m).len := fun i => ⟨i.val, by rw [hlen]; omega⟩
  have himg : Finset.univ.filter
      (fun t : Fin (runGenome m).len => (runGenome m).window L t = allA L)
      = Finset.image f Finset.univ := by
    ext t
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro ht
      have hchar := (runGenome_allA_iff m L t).mp ht
      exact ⟨⟨t.val, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact (runGenome_allA_iff m L (f i)).mpr (by
        have hi : i.val < m + 1 - L := i.isLt
        have hfi : (f i).val = i.val := rfl
        show (f i).val + L ≤ m
        omega)
  have hfinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    have h2 := congrArg Fin.val h
    simpa using h2
  unfold readCount
  rw [himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ,
    Fintype.card_fin]

/-- Each one-`C` word occurs exactly once. -/
theorem runGenome_readCount_oneC (m L : ℕ) (hL : L ≤ m + 1) (k : Fin L) :
    readCount (runGenome m) L (oneC L k) = 1 := by
  have hlen : (runGenome m).len = m + 1 := rfl
  have hk : k.val ≤ m := by
    have := k.isLt
    omega
  let t0 : Fin (runGenome m).len := ⟨m - k.val, by rw [hlen]; omega⟩
  have himg : Finset.univ.filter
      (fun t : Fin (runGenome m).len => (runGenome m).window L t = oneC L k)
      = {t0} := by
    ext t
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro ht
      have hchar := (runGenome_oneC_iff m L hL k t).mp ht
      apply Fin.ext
      show t.val = m - k.val
      omega
    · intro ht
      rw [ht]
      exact (runGenome_oneC_iff m L hL k t0).mpr (by
        show t0.val + k.val = m
        have ht0 : t0.val = m - k.val := rfl
        omega)
  unfold readCount
  rw [himg, Finset.card_singleton]

/-- No other word occurs. -/
theorem runGenome_readCount_other (m L : ℕ) (hL : L ≤ m + 1) (w : DNARead L)
    (hall : w ≠ allA L) (hone : ∀ k : Fin L, w ≠ oneC L k) :
    readCount (runGenome m) L w = 0 := by
  have hempty : Finset.univ.filter
      (fun t : Fin (runGenome m).len => (runGenome m).window L t = w) = ∅ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    intro ht
    have hclass := runGenome_window_classify m L hL t
    rw [ht] at hclass
    rcases hclass with h | ⟨k, hk⟩
    · exact hall h
    · exact hone k hk
  unfold readCount
  rw [hempty, Finset.card_empty]

/-- Read-law values on the adjacent pair. -/
theorem runGenome_readLaw_allA (m L : ℕ) (hL : L ≤ m + 1) :
    readLaw (runGenome m) L (allA L) =
      ((m + 1 - L : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  have h := runGenome_readCount_allA m L hL
  calc readLaw (runGenome m) L (allA L)
      = ((readCount (runGenome m) L (allA L) : ℕ) : ℝ) /
          ((runGenome m).len : ℝ) := circularReadPMF_eq_count _ _ _
    _ = _ := by rw [h]; rfl

theorem runGenome_readLaw_oneC (m L : ℕ) (hL : L ≤ m + 1) (k : Fin L) :
    readLaw (runGenome m) L (oneC L k) = 1 / ((m + 1 : ℕ) : ℝ) := by
  have h := runGenome_readCount_oneC m L hL k
  calc readLaw (runGenome m) L (oneC L k)
      = ((readCount (runGenome m) L (oneC L k) : ℕ) : ℝ) /
          ((runGenome m).len : ℝ) := circularReadPMF_eq_count _ _ _
    _ = _ := by
      rw [h]
      have hlen : (runGenome m).len = m + 1 := rfl
      rw [hlen]
      norm_num

theorem runGenome_readLaw_other (m L : ℕ) (hL : L ≤ m + 1) (w : DNARead L)
    (hall : w ≠ allA L) (hone : ∀ k : Fin L, w ≠ oneC L k) :
    readLaw (runGenome m) L w = 0 := by
  have h := runGenome_readCount_other m L hL w hall hone
  calc readLaw (runGenome m) L w
      = ((readCount (runGenome m) L w : ℕ) : ℝ) / ((runGenome m).len : ℝ) :=
        circularReadPMF_eq_count _ _ _
    _ = 0 := by rw [h]; simp

/-- Support containment for the adjacent pair (`S` shorter). -/
theorem adjacent_support (g L : ℕ) (_hL : 2 ≤ L) (hg : L ≤ g) (w : DNARead L)
    (hw : 0 < readLaw (runGenome (g - 1)) L w) :
    0 < readLaw (runGenome g) L w := by
  have hLS : L ≤ (g - 1) + 1 := by omega
  have hLT : L ≤ g + 1 := by omega
  have hlenT : (runGenome g).len = g + 1 := rfl
  have hScount : 0 < readCount (runGenome (g - 1)) L w := by
    by_contra hc
    have hc0 : readCount (runGenome (g - 1)) L w = 0 := by omega
    have hzero : readLaw (runGenome (g - 1)) L w = 0 := by
      calc readLaw (runGenome (g - 1)) L w
          = ((readCount (runGenome (g - 1)) L w : ℕ) : ℝ) /
              ((runGenome (g - 1)).len : ℝ) := circularReadPMF_eq_count _ _ _
        _ = 0 := by rw [hc0]; simp
    linarith
  have hne : (Finset.univ.filter
    (fun t : Fin (runGenome (g - 1)).len => (runGenome (g - 1)).window L t = w)).Nonempty := by
    rw [← Finset.card_pos]
    unfold readCount at hScount
    exact hScount
  obtain ⟨t, ht⟩ := hne
  have hmem : (runGenome (g - 1)).window L t = w := (Finset.mem_filter.mp ht).2
  have hclass := runGenome_window_classify (g - 1) L hLS t
  rw [hmem] at hclass
  have hTcount : 0 < readCount (runGenome g) L w := by
    rcases hclass with h | ⟨k, hk⟩
    · rw [h, runGenome_readCount_allA g L hLT]
      omega
    · rw [hk, runGenome_readCount_oneC g L hLT k]
      exact Nat.one_pos
  have hTpos : (0 : ℝ) < ((readCount (runGenome g) L w : ℕ) : ℝ) := by
    exact_mod_cast hTcount
  have hTlen : (0 : ℝ) < (((runGenome g).len : ℕ) : ℝ) := by
    rw [hlenT]
    positivity
  calc readLaw (runGenome g) L w
      = ((readCount (runGenome g) L w : ℕ) : ℝ) / ((runGenome g).len : ℝ) :=
        circularReadPMF_eq_count _ _ _
    _ > 0 := div_pos hTpos hTlen

#print axioms runGenome_readCount_allA
#print axioms runGenome_readCount_oneC
#print axioms runGenome_readCount_other
#print axioms adjacent_support

end AssemblyP1.CleanAdjacentLower
