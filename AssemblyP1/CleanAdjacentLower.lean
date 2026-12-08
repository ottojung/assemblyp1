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
`≤ δ` needs `n ≥ log(1/(4δ)) g²(g+1-L)/(2L)` reads, and no deterministic
genome estimator can have error `≤ δ` on both genomes below that size.
With `B = g+1`, `δ ≤ 1/8`, this gives `B²(B-L)/L · log(1/δ)/24 ≤ n`.

No noisy work.

## Exact gaps

* No Lean definition of the minimax risk `N*` (infimum over estimators,
  supremum over the class): the two-point estimator statement above is the
  standard sufficient form of the lower bound, and its reduction to `N*`
  is carried out only on paper.
* The own-length singleton-fibre promise of the class `C(B,L)` is not
  instantiated for the two witnesses; the lower-bound computation uses
  only primitivity and the one-C window structure.
* The matching upper bound is not part of this file.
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

/-! ## The chi-square between adjacent one-C laws -/

/-- Splitting a sum over all read words into the all-A word and the single-C words. -/
theorem sum_allA_oneC (L : ℕ) (f : DNARead L → ℝ)
    (hzero : ∀ w, w ≠ allA L → (∀ k : Fin L, w ≠ oneC L k) → f w = 0) :
    ∑ w, f w = f (allA L) + ∑ k : Fin L, f (oneC L k) := by
  have hnot : allA L ∉ Finset.univ.image (oneC L) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨k, hk⟩
    exact allA_ne_oneC L k hk.symm
  have hset : ∑ w, f w =
      (insert (allA L) (Finset.univ.image (oneC L))).sum f := by
    exact (Finset.sum_subset (Finset.subset_univ _) (by
      intro w _ hw
      apply hzero w
      · intro h
        apply hw
        rw [h]
        exact Finset.mem_insert_self _ _
      · intro k h
        apply hw
        rw [h]
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))).symm
  rw [hset, Finset.sum_insert hnot]
  congr 1
  exact Finset.sum_image (f := f) (g := oneC L) (s := Finset.univ)
    (fun a _ b _ h => oneC_injective L h)

/-- The chi-square contribution of the all-A word. -/
theorem allA_chi_term (g L : ℕ) (hL : 2 ≤ L) (hg : L ≤ g) :
    (((g - L : ℕ) : ℝ) / (g : ℝ) -
        ((g + 1 - L : ℕ) : ℝ) / ((g + 1 : ℕ) : ℝ)) ^ 2 /
      (((g + 1 - L : ℕ) : ℝ) / ((g + 1 : ℕ) : ℝ))
    = (L : ℝ) ^ 2 /
      ((g : ℝ) ^ 2 * ((g + 1 : ℕ) : ℝ) * ((g + 1 - L : ℕ) : ℝ)) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hg1 : (0 : ℝ) < ((g + 1 : ℕ) : ℝ) := by
    have : 0 < g + 1 := by omega
    exact_mod_cast this
  have hq : (0 : ℝ) < ((g + 1 - L : ℕ) : ℝ) := by
    have : 0 < g + 1 - L := by omega
    exact_mod_cast this
  have hsub : ((g - L : ℕ) : ℝ) = (g : ℝ) - L := Nat.cast_sub hg
  have hsub2 : ((g + 1 - L : ℕ) : ℝ) = ((g + 1 : ℕ) : ℝ) - L :=
    Nat.cast_sub (by omega : L ≤ g + 1)
  rw [hsub, hsub2]
  push_cast
  field_simp
  ring

/-- The chi-square contribution of each single-C word. -/
theorem oneC_chi_term (g : ℕ) (hg : 0 < g) :
    ((1 : ℝ) / (g : ℝ) - 1 / ((g + 1 : ℕ) : ℝ)) ^ 2 /
      (1 / ((g + 1 : ℕ) : ℝ)) =
    1 / ((g : ℝ) ^ 2 * ((g + 1 : ℕ) : ℝ)) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hg1 : (0 : ℝ) < ((g + 1 : ℕ) : ℝ) := by
    have : 0 < g + 1 := by omega
    exact_mod_cast this
  push_cast
  field_simp
  ring

/-- The two-word chi-square total. -/
theorem chi_total (g L : ℕ) (hL : 2 ≤ L) (hg : L ≤ g) :
    (L : ℝ) ^ 2 /
        ((g : ℝ) ^ 2 * ((g + 1 : ℕ) : ℝ) * ((g + 1 - L : ℕ) : ℝ)) +
      (L : ℝ) / ((g : ℝ) ^ 2 * ((g + 1 : ℕ) : ℝ)) =
    (L : ℝ) / ((g : ℝ) ^ 2 * ((g + 1 - L : ℕ) : ℝ)) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hg1 : (0 : ℝ) < ((g + 1 : ℕ) : ℝ) := by
    have : 0 < g + 1 := by omega
    exact_mod_cast this
  have hq : (0 : ℝ) < ((g + 1 - L : ℕ) : ℝ) := by
    have : 0 < g + 1 - L := by omega
    exact_mod_cast this
  have hqeq : ((g + 1 - L : ℕ) : ℝ) = ((g + 1 : ℕ) : ℝ) - (L : ℝ) :=
    Nat.cast_sub (by omega : L ≤ g + 1)
  have hq' : ((g + 1 : ℕ) : ℝ) - (L : ℝ) ≠ 0 := by
    rw [← hqeq]
    exact ne_of_gt hq
  rw [hqeq]
  field_simp
  ring

/-- Exact chi-square between the adjacent one-C read laws: `L/(g²(B-L))`
with `B = g+1`. -/
theorem chiSq_adjacent (g L : ℕ) (hL : 2 ≤ L) (hg : L ≤ g) :
    ∑ w : DNARead L,
      (readLaw (runGenome (g - 1)) L w - readLaw (runGenome g) L w) ^ 2 /
        readLaw (runGenome g) L w
    = (L : ℝ) / ((g : ℝ) ^ 2 * ((g + 1 - L : ℕ) : ℝ)) := by
  have hLS : L ≤ (g - 1) + 1 := by omega
  have hLT : L ≤ g + 1 := by omega
  have hzero : ∀ w, w ≠ allA L → (∀ k : Fin L, w ≠ oneC L k) →
      (readLaw (runGenome (g - 1)) L w - readLaw (runGenome g) L w) ^ 2 /
        readLaw (runGenome g) L w = 0 := by
    intro w h1 h2
    have hpw := runGenome_readLaw_other (g - 1) L hLS w h1 h2
    have hqw := runGenome_readLaw_other g L hLT w h1 h2
    rw [hpw, hqw]
    simp
  rw [sum_allA_oneC L _ hzero]
  have hSp : readLaw (runGenome (g - 1)) L (allA L) =
      ((g - L : ℕ) : ℝ) / (g : ℝ) := by
    have h := runGenome_readLaw_allA (g - 1) L hLS
    have hg1 : (g - 1) + 1 = g := by omega
    rw [hg1] at h
    exact h
  have hTp : readLaw (runGenome g) L (allA L) =
      ((g + 1 - L : ℕ) : ℝ) / ((g + 1 : ℕ) : ℝ) :=
    runGenome_readLaw_allA g L hLT
  have hSq : ∀ k : Fin L, readLaw (runGenome (g - 1)) L (oneC L k) = 1 / (g : ℝ) := by
    intro k
    have h := runGenome_readLaw_oneC (g - 1) L hLS k
    have hg1 : (g - 1) + 1 = g := by omega
    rw [hg1] at h
    exact h
  have hTq : ∀ k : Fin L, readLaw (runGenome g) L (oneC L k) =
      1 / ((g + 1 : ℕ) : ℝ) := fun k => runGenome_readLaw_oneC g L hLT k
  rw [hSp, hTp]
  have hsum : ∑ k : Fin L,
      (readLaw (runGenome (g - 1)) L (oneC L k) -
        readLaw (runGenome g) L (oneC L k)) ^ 2 /
        readLaw (runGenome g) L (oneC L k)
      = (L : ℝ) / ((g : ℝ) ^ 2 * ((g + 1 : ℕ) : ℝ)) := by
    have hconst : ∀ k : Fin L,
        (readLaw (runGenome (g - 1)) L (oneC L k) -
          readLaw (runGenome g) L (oneC L k)) ^ 2 /
          readLaw (runGenome g) L (oneC L k)
        = 1 / ((g : ℝ) ^ 2 * ((g + 1 : ℕ) : ℝ)) := by
      intro k
      rw [hSq k, hTq k]
      exact oneC_chi_term g (by omega)
    rw [Finset.sum_congr rfl (fun k _ => hconst k), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  rw [hsum, allA_chi_term g L hL hg]
  exact chi_total g L hL hg

/-- KL between the adjacent one-C read laws is at most `L/(g²(B-L))`,
`B = g+1`. -/
theorem adjacent_kl (g L : ℕ) (hL : 2 ≤ L) (hg : L ≤ g) :
    divergence (readLaw (runGenome (g - 1)) L) (readLaw (runGenome g) L) ≤
      (L : ℝ) / ((g : ℝ) ^ 2 * ((g + 1 - L : ℕ) : ℝ)) := by
  have h := kl_le_chiSq (readLaw (runGenome (g - 1)) L) (readLaw (runGenome g) L)
    (circularReadPMF_isPmf _ _) (circularReadPMF_isPmf _ _)
    (fun w hw => adjacent_support g L hL hg w hw)
  rwa [chiSq_adjacent g L hL hg] at h

/-- Exact sample lower bound for a randomized binary test on the adjacent
one-C pair. -/
theorem adjacent_testing_lower (g L : ℕ) (hL : 2 ≤ L) (hg : L ≤ g)
    (δ : ℝ) (hδ0 : 0 < δ) (n : ℕ)
    (f : (Fin n → DNARead L) → ℝ) (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1)
    (herr : max
      (∑ t, tupleLikelihood (readLaw (runGenome (g - 1)) L) n t * (1 - f t))
      (∑ t, tupleLikelihood (readLaw (runGenome g) L) n t * f t) ≤ δ) :
    Real.log (1 / (4 * δ)) * ((g : ℝ) ^ 2 * ((g + 1 - L : ℕ) : ℝ)) / (2 * (L : ℝ)) ≤
      (n : ℝ) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hq0 : (0 : ℝ) < ((g + 1 - L : ℕ) : ℝ) := by
    have : 0 < g + 1 - L := by omega
    exact_mod_cast this
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hc0 : (0 : ℝ) < (L : ℝ) / ((g : ℝ) ^ 2 * ((g + 1 - L : ℕ) : ℝ)) :=
    div_pos hL0 (by positivity)
  have hc1 : (L : ℝ) / ((g : ℝ) ^ 2 * ((g + 1 - L : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hgR : (L : ℝ) ≤ g := by exact_mod_cast hg
    have hq1 : (1 : ℝ) ≤ ((g + 1 - L : ℕ) : ℝ) := by
      have : 1 ≤ g + 1 - L := by omega
      exact_mod_cast this
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
    have hsq : (g : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
    have hmul : (g : ℝ) ^ 2 ≤ (g : ℝ) ^ 2 * ((g + 1 - L : ℕ) : ℝ) := by
      nlinarith [sq_nonneg (g : ℝ)]
    linarith
  have h := kl_testing_lower (readLaw (runGenome (g - 1)) L) (readLaw (runGenome g) L)
    (circularReadPMF_isPmf _ _) (circularReadPMF_isPmf _ _)
    (fun w hw => adjacent_support g L hL hg w hw)
    ((L : ℝ) / ((g : ℝ) ^ 2 * ((g + 1 - L : ℕ) : ℝ))) hc0 hc1
    (adjacent_kl g L hL hg) n f hf δ hδ0 herr
  have heq : Real.log (1 / (4 * δ)) /
        (2 * ((L : ℝ) / ((g : ℝ) ^ 2 * ((g + 1 - L : ℕ) : ℝ)))) =
      Real.log (1 / (4 * δ)) * ((g : ℝ) ^ 2 * ((g + 1 - L : ℕ) : ℝ)) /
        (2 * (L : ℝ)) := by
    field_simp
  rwa [heq] at h

/-- No deterministic genome estimator can have error at most `δ` on both
adjacent one-C genomes with fewer than the stated number of reads. -/
theorem adjacent_estimator_lower (g L : ℕ) (hL : 2 ≤ L) (hg : L ≤ g)
    (δ : ℝ) (hδ0 : 0 < δ) (n : ℕ)
    (A : (Fin n → DNARead L) → DNAGenome)
    (hS : eventProb (readLaw (runGenome (g - 1)) L) n
      (fun r => ¬ IsRotation (A r) (runGenome (g - 1))) ≤ δ)
    (hT : eventProb (readLaw (runGenome g) L) n
      (fun r => ¬ IsRotation (A r) (runGenome g)) ≤ δ) :
    Real.log (1 / (4 * δ)) * ((g : ℝ) ^ 2 * ((g + 1 - L : ℕ) : ℝ)) / (2 * (L : ℝ)) ≤
      (n : ℝ) := by
  let f : (Fin n → DNARead L) → ℝ :=
    fun r => if IsRotation (A r) (runGenome (g - 1)) then 1 else 0
  apply adjacent_testing_lower g L hL hg δ hδ0 n f
  · intro t
    dsimp [f]
    split_ifs <;> norm_num
  · have h1 : ∑ t, tupleLikelihood (readLaw (runGenome (g - 1)) L) n t * (1 - f t)
        = eventProb (readLaw (runGenome (g - 1)) L) n
            (fun r => ¬ IsRotation (A r) (runGenome (g - 1))) := by
      unfold eventProb
      apply Finset.sum_congr rfl
      intro t _
      by_cases hh : IsRotation (A t) (runGenome (g - 1)) <;> simp [f, hh]
    have h2 : ∑ t, tupleLikelihood (readLaw (runGenome g) L) n t * f t
        = eventProb (readLaw (runGenome g) L) n
            (fun r => IsRotation (A r) (runGenome (g - 1))) := by
      unfold eventProb
      apply Finset.sum_congr rfl
      intro t _
      by_cases hh : IsRotation (A t) (runGenome (g - 1)) <;> simp [f, hh]
    rw [h1, h2]
    apply max_le hS
    have hle := DirectSpectrumRecovery.eventProb_mono (readLaw (runGenome g) L)
      (circularReadPMF_isPmf _ _) n (fun r => IsRotation (A r) (runGenome (g - 1)))
      (fun r => ¬ IsRotation (A r) (runGenome g)) (by
        intro r hr hTrot
        have e1 : (A r).len = g := by
          rw [hr.1]
          show (g - 1) + 1 = g
          omega
        have e2 : (A r).len = g + 1 := hTrot.1
        omega)
    refine hle.trans ?_
    convert hT using 1
    exact event_dec_eq _ _ _ _ _

/-- Packaged uniform lower bound with `B = g+1`: an absolute constant times
`B^2 (B-L)/L * log(1/delta)` is a necessary sample size. -/
theorem adjacent_minimax_lower (g L : ℕ) (hL : 2 ≤ L) (hg : L ≤ g)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (n : ℕ)
    (A : (Fin n → DNARead L) → DNAGenome)
    (hS : eventProb (readLaw (runGenome (g - 1)) L) n
      (fun r => ¬ IsRotation (A r) (runGenome (g - 1))) ≤ δ)
    (hT : eventProb (readLaw (runGenome g) L) n
      (fun r => ¬ IsRotation (A r) (runGenome g)) ≤ δ) :
    ((g + 1 : ℕ) : ℝ) ^ 2 * (((g + 1) - L : ℕ) : ℝ) / (L : ℝ) *
      Real.log (1 / δ) / 24 ≤ (n : ℝ) := by
  have hexact := adjacent_estimator_lower g L hL hg δ hδ0 n A hS hT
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
  have hlog0 : (0 : ℝ) ≤ Real.log (1 / δ) / 3 := by
    apply div_nonneg _ (by norm_num)
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ0]
    linarith
  have htarget : ((g + 1 : ℕ) : ℝ) ^ 2 * (((g + 1) - L : ℕ) : ℝ) / (L : ℝ) *
      Real.log (1 / δ) / 24
      = ((((g + 1 : ℕ) : ℝ) ^ 2 / 4) * (((g + 1) - L : ℕ) : ℝ) *
          (Real.log (1 / δ) / 3)) / (2 * (L : ℝ)) := by ring
  rw [htarget]
  have hstep : ((((g + 1 : ℕ) : ℝ) ^ 2 / 4) * (((g + 1) - L : ℕ) : ℝ) *
        (Real.log (1 / δ) / 3)) / (2 * (L : ℝ))
      ≤ ((g : ℝ) ^ 2 * ((g + 1 - L : ℕ) : ℝ) * Real.log (1 / (4 * δ))) /
        (2 * (L : ℝ)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    gcongr
  refine hstep.trans ?_
  convert hexact using 1
  ring

#print axioms adjacent_testing_lower
#print axioms adjacent_estimator_lower
#print axioms adjacent_minimax_lower

end AssemblyP1.CleanAdjacentLower
