import AssemblyP1.CleanSuffixAppend

/-!
# Endpos equivalence and prefix chain partition for the actual builder (#506)

Builds on `AssemblyP1.CleanSuffixAppend` (transition fold, append
splitting, clone interval, live link/length facts, empty semantic base).
Proves only structural, kernel-checked facts about the *actual*
array-backed builder and its *live* forest. Nothing here restates the
abstract `IsSubstringIndex` contract.

Proved here:

* endpos on lists: `EndsAt` (occurrence ending at `i`), `EndposEq`
  (equal endpos sets as a pointwise iff), old ends persist under append
  (`take_append_old`, `endpos_old_mono`), and the end-splitting
  (`endpos_append_split`): every end in `xs ++ [c]` is old or the new end;
  `EndposEq` is an equivalence (`endposEq_refl/symm/trans`,
  `endposEq_equiv`);
* prefix suffix-link chain partition (`prefix_chain_cover`,
  `prefix_chain_unique`): for each built prefix `lastAt i` and each
  `k ≤ i`, exactly one ancestor `u` of `lastAt i` satisfies
  `len (link u) < k ≤ len u` — the threshold interval, instantiated at
  the actual live forest via `lastAt_len`;
* append induction (`step_last_len`, `buildAux_last_len`,
  `build_last_len`): each actual step (direct-link and clone branches
  alike) moves `last` to length `len + 1`, and so does every prefix of a
  whole build. This is the structural induction the clone-case semantic
  argument will extend.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanSuffixEndpos

open AssemblyP1.CleanSuffixAutomaton
open AssemblyP1.CleanSuffixExtend
open AssemblyP1.CleanSuffixStep
open AssemblyP1.CleanSuffixLinkThreshold
open AssemblyP1.CleanSuffixArrayBuild
open AssemblyP1.CleanSuffixLiveIndex
open AssemblyP1.CleanSuffixAppend
open AssemblyP1.CleanSuffixArrayWalk
open AssemblyP1.CleanSuffixArrayStep

variable {N : ℕ} [NeZero N]

/-! ## Endpos on lists -/

/-- `w` occurs in `xs` ending exactly at `i`: `i` is within `xs` and `w`
is a suffix of the length-`i` prefix. -/
def EndsAt (xs : List (Fin 4)) (i : ℕ) (w : List (Fin 4)) : Prop :=
  i ≤ xs.length ∧ ∃ pre : List (Fin 4), xs.take i = pre ++ w

/-- Equal endpos sets, as a pointwise iff over ends. -/
def EndposEq (xs : List (Fin 4)) (w₁ w₂ : List (Fin 4)) : Prop :=
  ∀ i : ℕ, EndsAt xs i w₁ ↔ EndsAt xs i w₂

theorem endposEq_refl (xs : List (Fin 4)) (w : List (Fin 4)) :
    EndposEq xs w w := fun _ => Iff.rfl

theorem endposEq_symm {xs : List (Fin 4)} {w₁ w₂ : List (Fin 4)}
    (h : EndposEq xs w₁ w₂) : EndposEq xs w₂ w₁ := fun i => (h i).symm

theorem endposEq_trans {xs : List (Fin 4)} {w₁ w₂ w₃ : List (Fin 4)}
    (h₁ : EndposEq xs w₁ w₂) (h₂ : EndposEq xs w₂ w₃) :
    EndposEq xs w₁ w₃ := fun i => (h₁ i).trans (h₂ i)

theorem endposEq_equiv (xs : List (Fin 4)) :
    Equivalence (fun w₁ w₂ : List (Fin 4) => EndposEq xs w₁ w₂) :=
  ⟨endposEq_refl xs, fun h => endposEq_symm h,
    fun h₁ h₂ => endposEq_trans h₁ h₂⟩

/-- Old prefix takes persist under a one-letter append. Proved by
induction to avoid library-name dependence. -/
theorem take_append_old (xs : List (Fin 4)) (i : ℕ) (c : Fin 4)
    (h : i ≤ xs.length) : (xs ++ [c]).take i = xs.take i := by
  induction xs generalizing i with
  | nil =>
    have hi0 : i = 0 := Nat.le_zero.mp h
    subst hi0
    rfl
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ n =>
      have hcons : (hd :: tl) ++ [c] = hd :: (tl ++ [c]) := by
        simp [List.cons_append]
      rw [hcons]
      simp only [List.take_succ_cons]
      have hn : n ≤ tl.length := by
        simpa using h
      rw [ih n hn]

/-- An old end stays an end after appending. -/
theorem endpos_old_mono {xs : List (Fin 4)} {c : Fin 4} {i : ℕ}
    {w : List (Fin 4)} (h : EndsAt xs i w) : EndsAt (xs ++ [c]) i w := by
  obtain ⟨hle, pre, hpre⟩ := h
  refine ⟨by simpa using Nat.le_trans hle (Nat.le_succ _), pre, ?_⟩
  rw [take_append_old xs i c hle, hpre]

/-- Every end in the extension is an old end or the fresh end. -/
theorem endpos_append_split (xs : List (Fin 4)) (c : Fin 4) (i : ℕ)
    (w : List (Fin 4)) (h : EndsAt (xs ++ [c]) i w) :
    EndsAt xs i w ∨ i = xs.length + 1 := by
  obtain ⟨hle, pre, hpre⟩ := h
  have hlen : (xs ++ [c]).length = xs.length + 1 := by simp
  rw [hlen] at hle
  rcases Nat.lt_or_ge i (xs.length + 1) with hlt | hge
  · left
    have hle' : i ≤ xs.length := by omega
    refine ⟨hle', pre, ?_⟩
    have htake := take_append_old xs i c hle'
    rw [htake] at hpre
    exact hpre
  · right
    omega

/-! ## Prefix suffix-link chain partition -/

/-- Cover: every `k ≤ i` lies in the threshold interval of some ancestor
of the `i`-th prefix state. -/
theorem prefix_chain_cover (b : Build N) (hb : Valid b) (i k : ℕ)
    (hi : i ≤ b.len) (hk : k ≤ i) :
    ∃ u : Fin b.live,
      (liveForest b hb).Ancestor u (lastAt b hb i) ∧
        k ≤ (liveForest b hb).len u ∧
        (u = (liveForest b hb).root ∨
          (liveForest b hb).len ((liveForest b hb).link u) < k) := by
  have hlen : (liveForest b hb).len (lastAt b hb i) = i := lastAt_len b hb i hi
  have hkle : k ≤ (liveForest b hb).len (lastAt b hb i) := by omega
  obtain ⟨u, hu⟩ := (liveForest b hb).exists_threshold hkle
  exact ⟨u, hu.1, hu.2.1, hu.2.2⟩

/-- Uniqueness: the ancestor whose interval contains `k` is unique. -/
theorem prefix_chain_unique (b : Build N) (hb : Valid b) (i k : ℕ)
    (u₁ u₂ : Fin b.live)
    (h₁ : (liveForest b hb).Ancestor u₁ (lastAt b hb i) ∧
      k ≤ (liveForest b hb).len u₁ ∧
      (u₁ = (liveForest b hb).root ∨
        (liveForest b hb).len ((liveForest b hb).link u₁) < k))
    (h₂ : (liveForest b hb).Ancestor u₂ (lastAt b hb i) ∧
      k ≤ (liveForest b hb).len u₂ ∧
      (u₂ = (liveForest b hb).root ∨
        (liveForest b hb).len ((liveForest b hb).link u₂) < k)) :
    u₁ = u₂ :=
  (liveForest b hb).threshold_unique
    ⟨h₁.1, h₁.2.1, h₁.2.2⟩ ⟨h₂.1, h₂.2.1, h₂.2.2⟩

/-! ## Append induction (both link and clone branches) -/

/-- One actual step moves `last` to the new text length. The proof uses
only `extendA_inv`; both `extendFinish` branches are covered. -/
theorem step_last_len (b : Build N) (hb : Valid b) (c : Fin 4)
    (h : b.live + 2 ≤ N) :
    ((step b c).store.toFun (step b c).last).len = (step b c).len := by
  unfold step
  rw [dite_eq_left h]
  simp only
  have hi := extendA_inv b.store b.last b.live b.len
    (⟨b.live, by omega⟩ : Fin N) (⟨b.live + 1, by omega⟩ : Fin N)
    c (b.len + 1) (b.len + 1)
    hb.1 rfl rfl h (by omega) (by omega)
  dsimp only at hi ⊢
  exact hi.last_len

/-- Whole-build induction: every built prefix state has its prefix length.
Holds uniformly over direct-link and clone steps. -/
theorem buildAux_last_len (b : Build N) (xs : List (Fin 4)) (hb : Valid b)
    (hcap : 2 * (b.len + xs.length) + 1 ≤ N) :
    ((buildAux b xs).store.toFun (buildAux b xs).last).len =
      (buildAux b xs).len := by
  induction xs generalizing b with
  | nil => exact hb.1.last_len
  | cons c cs ih =>
    have hs : b.live + 2 ≤ N := by
      have := hb.2.1
      simp at hcap
      omega
    have hv := step_valid b c hb
    have hlen := step_len b c hs
    have hcap' : 2 * ((step b c).len + cs.length) + 1 ≤ N := by
      rw [hlen]
      simp at hcap
      omega
    have hh := ih (step b c) hv hcap'
    simp only [buildAux, List.foldl_cons] at hh ⊢
    exact hh

theorem build_last_len (xs : List (Fin 4)) :
    letI : NeZero (2 * xs.length + 1) := ⟨by omega⟩
    ((build xs).store.toFun (build xs).last).len = (build xs).len := by
  let : NeZero (2 * xs.length + 1) := ⟨by omega⟩
  have hb := (build_valid xs).1
  have h := buildAux_last_len (start : Build (2 * xs.length + 1)) xs start_valid
    (by simp [start])
  simpa only [build] using h

/-! ## New-end class identification -/

/-- The fresh end sees exactly the suffixes of the extended text. This
identifies the new endpos class for the append induction: a word gains
the new end iff it is a suffix of the extension. Both the direct-link
and clone branches must place exactly these words; the clone case
splits them off the longest repeated suffix class
(`CleanSuffixPotential.split_class_is_longest_repeated_suffix`). -/
theorem endsAt_new_iff_suffix (xs : List (Fin 4)) (c : Fin 4) (w : List (Fin 4)) :
    EndsAt (xs ++ [c]) (xs.length + 1) w ↔
      CleanSuffixAppend.IsSuffix w (xs ++ [c]) := by
  have htake : (xs ++ [c]).take (xs.length + 1) = xs ++ [c] := by simp
  constructor
  · rintro ⟨_, pre, hpre⟩
    rw [htake] at hpre
    exact ⟨pre, hpre⟩
  · rintro ⟨pre, hpre⟩
    refine ⟨by simp, pre, ?_⟩
    rw [htake]
    exact hpre

/-- The full extended text ends at the fresh end. -/
theorem endsAt_new_full (xs : List (Fin 4)) (c : Fin 4) :
    EndsAt (xs ++ [c]) (xs.length + 1) (xs ++ [c]) :=
  (endsAt_new_iff_suffix xs c _).mpr ⟨[], by simp⟩

/-- Words at the fresh end fit in the extended text. Together with
`prefix_chain_cover`, this bounds the new-end class inside the
threshold interval of the new `last` state. -/
theorem endsAt_new_length_le (xs : List (Fin 4)) (c : Fin 4) (w : List (Fin 4))
    (h : EndsAt (xs ++ [c]) (xs.length + 1) w) : w.length ≤ xs.length + 1 := by
  rw [endsAt_new_iff_suffix] at h
  obtain ⟨pre, hpre⟩ := h
  have hl := congrArg List.length hpre
  simp at hl
  omega

#print axioms take_append_old
#print axioms endpos_append_split
#print axioms endposEq_equiv
#print axioms prefix_chain_cover
#print axioms prefix_chain_unique
#print axioms step_last_len
#print axioms buildAux_last_len
#print axioms build_last_len
#print axioms endsAt_new_iff_suffix
#print axioms endsAt_new_full
#print axioms endsAt_new_length_le

end AssemblyP1.CleanSuffixEndpos
