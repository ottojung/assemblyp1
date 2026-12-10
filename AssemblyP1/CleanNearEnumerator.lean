import AssemblyP1.CleanLinearRuntime

/-!
# Near candidate generation: executable placement enumerator (Milestone 1, #506)

Source: `docs/research/clean-linear-all-lengths-506.md` §3. Clean model only.
This module makes the near generator concrete rather than abstract:

* `win`/`shift`: length-`L` windows of a circular word and rotations;
* `placePair?`: an executable placement of two reads at displacements
  `0` and `d` on a circle of length `h`; it checks `d ≤ L`, `h ≤ d + L`
  (coverage) and agreement on the overlap, and returns `none` otherwise;
* `placePair?_genuine`: for genuine covering reads of a circular word the
  enumerator returns exactly the rotation `shift S a` (correctness);
* `coveringDisplacements`: the covering displacements `G-L ≤ d ≤ L`, with
  `2L-G+1 ≤ card` and fraction `≥ 1/3` for `G ≤ 3L/2` (coverage count);
* `nearPairList`: the executable `(h,d)` grid of the near generator,
  `h ∈ [L+1, L+rmax]`, `d ∈ [h-L, L]`, with proved membership and length
  `≤ rmax·L`;
* `nearCandidates`: the filtered candidate list, with
  `nearQ t * length ≤ nearPlacementBound` linking it to the runtime cost
  model of `CleanLinearRuntime`;
* executable large-generator guards with `= true ↔` prop lemmas.

The read-level statistical guarantee (a random pair covers with probability
`≥ 1/3`) is not re-proved here beyond the deterministic count; concentration
and selection remain in the statistical companion work.

Reuses the checked ideas of `CleanNearPair` on the selection branch
(`placePair`, genuine-pair rotation, covering-start count), restated here
self-contained on raw circular words so that this module only imports
`CleanLinearRuntime`.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanNearEnumerator

open Finset
open AssemblyP1.CleanLinearRuntime
open scoped BigOperators

variable {α : Type} [DecidableEq α]

/-! ## Circular words, windows and rotations -/

/-- Length-`L` window of a circular word `S` of length `G` at start `a`. -/
def win {G : ℕ} (hG : 0 < G) (S : Fin G → α) (L : ℕ) (a : Fin G) : Fin L → α :=
  fun i => S ⟨(a.val + i.val) % G, Nat.mod_lt _ hG⟩

/-- Rotation of a circular word by `a`. -/
def shift {G : ℕ} (hG : 0 < G) (S : Fin G → α) (a : Fin G) : Fin G → α :=
  fun i => S ⟨(i.val + a.val) % G, Nat.mod_lt _ hG⟩

/-- Start advanced by a circular displacement. -/
def advance {G : ℕ} (hG : 0 < G) (a d : Fin G) : Fin G :=
  ⟨(a.val + d.val) % G, Nat.mod_lt _ hG⟩

omit [DecidableEq α] in
/-- The `(i-d)`-th symbol of the window at `advance a d` is the `i`-th symbol
of the window at `a`, for `d ≤ i`. -/
theorem win_advance {G L : ℕ} (hG : 0 < G) (S : Fin G → α) (a d : Fin G)
    (i : Fin L) (hi : d.val ≤ i.val) :
    win hG S L (advance hG a d) ⟨i.val - d.val, by have := i.isLt; omega⟩ =
      win hG S L a i := by
  unfold win advance
  congr 1
  apply Fin.ext
  simp only
  rw [Nat.mod_add_mod]
  congr 1
  omega

/-! ## Executable placement -/

/-- Executable covering placement of two length-`L` reads `u`, `v` on a
circle of length `h`: `u` at position `0`, `v` at position `d`. It requires
`d ≤ L`, `h ≤ d + L` (the two windows cover the circle) and agreement on the
overlap; otherwise it returns `none`. -/
def placePair? (L h d : ℕ) (u v : Fin L → α) : Option (Fin h → α) :=
  if hd : d ≤ L then
    if hc : h ≤ d + L then
      if ha : ∀ (i : Fin L) (hi : d ≤ i.val), u i = v ⟨i.val - d, by have := i.isLt; omega⟩ then
        some (fun i =>
          if hi : i.val < L then u ⟨i.val, hi⟩
          else v ⟨i.val - d, by have := i.isLt; omega⟩)
      else none
    else none
  else none

/-- Any successful placement satisfies the coverage and agreement checks,
and its word reads `u` below `L` and `v` from `d` on. -/
theorem placePair?_eq_some_imp {L h d : ℕ} {u v : Fin L → α} {w : Fin h → α}
    (hp : placePair? L h d u v = some w) :
    ∃ (hd : d ≤ L) (hc : h ≤ d + L),
      (∀ (i : Fin L) (_hi : d ≤ i.val),
        u i = v ⟨i.val - d, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) ∧
      (∀ (i : Fin h) (hi : i.val < L), w i = u ⟨i.val, hi⟩) ∧
      (∀ (i : Fin h) (hi : L ≤ i.val),
        w i = v ⟨i.val - d,
          Nat.sub_lt_left_of_lt_add (by omega) (by have := i.isLt; omega)⟩) := by
  unfold placePair? at hp
  split_ifs at hp with hd hc ha
  · have hw : w = (fun i =>
        if hi : i.val < L then u ⟨i.val, hi⟩
        else v ⟨i.val - d, by have := i.isLt; omega⟩) := (Option.some.inj hp).symm
    refine ⟨hd, hc, ha, ?_, ?_⟩
    · intro i hi
      rw [hw]
      exact dite_eq_left hi
    · intro i hi
      rw [hw]
      exact dite_eq_right (by omega)

/-- **Correctness on genuine reads.** If `u`, `v` are windows of a circular
word `S` at starts `a` and `advance a d` with `d` covering (`d ≤ L`,
`G ≤ d + L`), the enumerator returns exactly the rotation `shift S a`. -/
theorem placePair?_genuine {G L : ℕ} (hG : 0 < G) (S : Fin G → α) (a d : Fin G)
    (hd : d.val ≤ L) (hc : G ≤ d.val + L) :
    placePair? L G d.val (win hG S L a) (win hG S L (advance hG a d))
      = some (shift hG S a) := by
  have ha : ∀ (i : Fin L) (hi : d.val ≤ i.val),
      win hG S L a i =
        win hG S L (advance hG a d) ⟨i.val - d.val, by have := i.isLt; omega⟩ :=
    fun i hi => (win_advance hG S a d i hi).symm
  unfold placePair?
  rw [dite_eq_left hd, dite_eq_left hc, dite_eq_left ha]
  congr 1
  funext i
  by_cases hi : i.val < L
  · rw [dite_eq_left hi]
    unfold win shift
    congr 1
    apply Fin.ext
    simp only
    rw [Nat.add_comm]
  · rw [dite_eq_right hi]
    unfold win shift advance
    congr 1
    apply Fin.ext
    simp only
    rw [Nat.mod_add_mod]
    congr 1
    omega

/-! ## Coverage count -/

/-- Displacements that make two length-`L` windows cover a circle of
length `G`: `G-L ≤ d ≤ L`. -/
def coveringDisplacements (G L : ℕ) : Finset (Fin G) :=
  Finset.univ.filter fun d => G - L ≤ d.val ∧ d.val ≤ L

/-- For `G ≤ 2L` there are at least `2L-G+1` covering displacements. -/
theorem coveringDisplacements_card_ge (G L : ℕ) (hL : L < G)
    (hGL : G ≤ 2 * L) :
    2 * L - G + 1 ≤ (coveringDisplacements G L).card := by
  classical
  have hG : 0 < G := by omega
  let f : ℕ → Fin G := fun x => ⟨x % G, Nat.mod_lt _ hG⟩
  have hinj : Set.InjOn f ↑(Finset.Icc (G - L) L) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_Icc.mp hx
    have hy' := Finset.mem_Icc.mp hy
    have hval : x % G = y % G := congrArg Fin.val hxy
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    exact hval
  have hsub : (Finset.Icc (G - L) L).image f ⊆ coveringDisplacements G L := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨x, hx, rfl⟩ := hd
    have hx' := Finset.mem_Icc.mp hx
    rw [coveringDisplacements, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    show G - L ≤ x % G ∧ x % G ≤ L
    rw [Nat.mod_eq_of_lt (by omega : x < G)]
    exact hx'
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard
  have heq : L + 1 - (G - L) = 2 * L - G + 1 := by omega
  rwa [heq] at hcard

/-- Covering fraction `≥ 1/3` in the near regime `2G ≤ 3L`. -/
theorem coveringDisplacements_fraction_ge (G L : ℕ) (hL : L < G)
    (hnear : 2 * G ≤ 3 * L) :
    (1 : ℝ) / 3 ≤ ((coveringDisplacements G L).card : ℝ) / G := by
  have hGL : G ≤ 2 * L := by omega
  have hc := coveringDisplacements_card_ge G L hL hGL
  have hcard : G ≤ 3 * (coveringDisplacements G L).card := by omega
  have hG' : (0 : ℝ) < G := by exact_mod_cast (by omega : 0 < G)
  rw [le_div_iff₀ hG']
  have hcR : (G : ℝ) ≤ 3 * ((coveringDisplacements G L).card : ℝ) := by
    exact_mod_cast hcard
  linarith

/-! ## The near `(h,d)` grid -/

/-- Executable grid of the near generator for one read pair:
`h = L+1+j` for `j < rmax` and `d = j+1+i` for `i < L-j`, i.e. exactly
`h ∈ [L+1, L+rmax]`, `d ∈ [h-L, L]`. -/
def nearPairList (L rmax : ℕ) : List (ℕ × ℕ) :=
  (List.range rmax).flatMap fun j =>
    (List.range (L - j)).map fun i => (L + 1 + j, j + 1 + i)

/-- Membership: every height in `[L+1, L+rmax]` and every covering
displacement `d ∈ [h-L, L]` is enumerated. -/
theorem mem_nearPairList {L rmax h d : ℕ} (hh1 : L + 1 ≤ h) (hh2 : h ≤ L + rmax)
    (hd1 : h - L ≤ d) (hd2 : d ≤ L) : (h, d) ∈ nearPairList L rmax := by
  let j := h - L - 1
  let i := d - (j + 1)
  have hj : j < rmax := by
    dsimp [j]
    omega
  have hi : i < L - j := by
    dsimp [i, j]
    omega
  have hh : h = L + 1 + j := by dsimp [j]; omega
  have hd : d = j + 1 + i := by dsimp [i]; omega
  unfold nearPairList
  rw [List.mem_flatMap]
  refine ⟨j, List.mem_range.mpr hj, ?_⟩
  rw [List.mem_map]
  exact ⟨i, List.mem_range.mpr hi, by rw [hh, hd]⟩

/-- Length of the grid is at most `rmax·L`. -/
theorem nearPairList_length_le (L rmax : ℕ) :
    (nearPairList L rmax).length ≤ rmax * L := by
  induction rmax with
  | zero => simp [nearPairList]
  | succ k ih =>
    have hsplit : nearPairList L (k + 1)
        = nearPairList L k ++ (List.range (L - k)).map (fun i => (L + 1 + k, k + 1 + i)) := by
      unfold nearPairList
      rw [List.range_succ, List.flatMap_append]
      simp
    rw [hsplit, List.length_append, List.length_map, List.length_range]
    have hsub : L - k ≤ L := Nat.sub_le _ _
    have : (k + 1) * L = k * L + L := by ring
    rw [this]
    omega

/-! ## Candidate list and work linkage -/

/-- Executable near candidate list: filter the grid through `placePair?`.
Candidates are processed one at a time by the caller; this list is the
mathematical enumeration, not a stored full list. -/
def nearCandidates (L rmax : ℕ) (u v : Fin L → α) :
    List (Σ h : ℕ, Fin h → α) :=
  (nearPairList L rmax).filterMap fun p =>
    (placePair? L p.1 p.2 u v).map fun w => ⟨p.1, w⟩

/-- The candidate list is no longer than the grid. -/
theorem nearCandidates_length_le (L rmax : ℕ) (u v : Fin L → α) :
    (nearCandidates L rmax u v).length ≤ rmax * L :=
  (List.length_filterMap_le ..).trans (nearPairList_length_le L rmax)

/-- **Coverage of the enumerator**: if the true length `G` lies in the
enumerated height range and `d` covers, the true rotation is among the
generated candidates. -/
theorem nearCandidates_coverage {G L rmax : ℕ} (hG : 0 < G)
    (S : Fin G → α) (a : Fin G) {d : Fin G} (hd : d.val ≤ L) (hc : G ≤ d.val + L)
    (hG1 : L + 1 ≤ G) (hGr : G ≤ L + rmax) :
    ⟨G, shift hG S a⟩ ∈
      nearCandidates L rmax (win hG S L a) (win hG S L (advance hG a d)) := by
  unfold nearCandidates
  rw [List.mem_filterMap]
  refine ⟨(G, d.val), mem_nearPairList hG1 hGr (by omega) hd, ?_⟩
  rw [placePair?_genuine hG S a d hd hc]
  simp

/-- **Work-model linkage**: for `rmax = nearRmax L n t`, the number of
placements actually enumerated is at most `nearPlacementBound`, the quantity
used by the runtime cost model. -/
theorem nearQ_mul_nearCandidates_length_le (L n t : ℕ) (u v : Fin L → α) :
    nearQ t * (nearCandidates L (nearRmax L n t) u v).length ≤
      nearPlacementBound L n t := by
  have h1 := nearCandidates_length_le L (nearRmax L n t) u v
  have h2 : nearQ t * (nearCandidates L (nearRmax L n t) u v).length
      ≤ nearQ t * (nearRmax L n t * L) := Nat.mul_le_mul_left _ h1
  have h3 : nearQ t * (nearRmax L n t * L) = nearPlacementBound L n t := by
    unfold nearPlacementBound
    ring
  linarith

/-- With per-placement budget `perPlacementBound`, the enumerated near work
is dominated by the near-generator cost model. -/
theorem nearWork_le_nearCost (P : StringPrimitiveBudget) (L n t : ℕ)
    (u v : Fin L → α) :
    nearQ t * (nearCandidates L (nearRmax L n t) u v).length *
        perPlacementBound P L ≤ nearCost P L n t := by
  have h := nearQ_mul_nearCandidates_length_le L n t u v
  unfold nearCost
  exact Nat.mul_le_mul_right _ h

/-! ## Executable large-generator guards -/

/-- Executable form of the statistical enable guard. -/
def largeStatGuardB (n L t K : ℕ) : Bool := decide (K * L ^ 2 * t ≤ n / 3)

theorem largeStatGuardB_eq_true_iff (n L t K : ℕ) :
    largeStatGuardB n L t K = true ↔ largeStatGuard n L t K := by
  rw [largeStatGuardB, decide_eq_true_iff]
  rfl

/-- Executable form of the work guard. -/
def largeWorkGuardB (hmax Ecard logN n L K' : ℕ) : Bool :=
  decide (hmax * (Ecard + logN) ≤ K' * n * L)

theorem largeWorkGuardB_eq_true_iff (hmax Ecard logN n L K' : ℕ) :
    largeWorkGuardB hmax Ecard logN n L K' = true ↔
      largeWorkGuard hmax Ecard logN n L K' := by
  rw [largeWorkGuardB, decide_eq_true_iff]
  rfl

/-- The guard-dependent branch cost is exactly the executable `if` on the
work guard. -/
theorem largeBranchCost_eq_ite (hmax Ecard n L K' C₁ : ℕ) :
    largeBranchCost hmax Ecard n L K' C₁ =
      if largeWorkGuardB hmax Ecard (Nat.log 2 (n + L + 2) + 1) n L K'
      then largeCost hmax Ecard (Nat.log 2 (n + L + 2) + 1)
        + largeLogTableCost hmax n L C₁
      else 1 := by
  unfold largeBranchCost
  by_cases h : largeWorkGuard hmax Ecard (Nat.log 2 (n + L + 2) + 1) n L K'
  · have hb : largeWorkGuardB hmax Ecard (Nat.log 2 (n + L + 2) + 1) n L K' = true :=
      (largeWorkGuardB_eq_true_iff ..).mpr h
    rw [ite_eq_left h, ite_eq_left hb]
  · have hb : ¬ (largeWorkGuardB hmax Ecard (Nat.log 2 (n + L + 2) + 1) n L K' = true) :=
      fun h1 => h ((largeWorkGuardB_eq_true_iff ..).mp h1)
    rw [ite_eq_right h, ite_eq_right hb]

/-! ## Concrete executable checks -/

/-- The enumerator really computes: a concrete pair on a length-5 circle
with `L = 3`, `d = 2`. -/
example :
    placePair? 3 5 2 (fun i : Fin 3 => ![0, 0, 1] i) (fun i : Fin 3 => ![1, 0, 1] i)
      = some (fun i : Fin 5 => ![0, 0, 1, 0, 1] i) := by decide

/-- Genuine reads of the circular word `00101` (length 5): pair at starts
`0` and `2` yields the rotation by `0`. -/
example :
    placePair? 3 5 2
      (win (by omega : 0 < 5) (fun i : Fin 5 => ![0, 0, 1, 0, 1] i) 3 ⟨0, by omega⟩)
      (win (by omega : 0 < 5) (fun i : Fin 5 => ![0, 0, 1, 0, 1] i) 3 ⟨2, by omega⟩)
      = some (shift (by omega : 0 < 5) (fun i : Fin 5 => ![0, 0, 1, 0, 1] i) ⟨0, by omega⟩) := by
  decide

/-- The near grid for `L = 3`, `rmax = 2` has `3 + 2 = 5` pairs. -/
example : (nearPairList 3 2).length = 5 := by decide

/-! ## Remaining gaps

* The statistical probability that a random independent pair covers
  (`≥ 1/3` from `coveringDisplacements_fraction_ge`) and the concentration
  of the frequency filter are not formalised here.
* The per-candidate suffix-tree / Aho–Corasick validation cost remains a
  `StringPrimitiveBudget` hypothesis (see `CleanLinearRuntime` G3).
* The large-generator enumeration is represented by its guards and cost
  model, not by a full executable enumerator.
-/

#print axioms placePair?_genuine
#print axioms coveringDisplacements_card_ge
#print axioms coveringDisplacements_fraction_ge
#print axioms mem_nearPairList
#print axioms nearPairList_length_le
#print axioms nearCandidates_coverage
#print axioms nearQ_mul_nearCandidates_length_le
#print axioms nearWork_le_nearCost
#print axioms largeStatGuardB_eq_true_iff
#print axioms largeWorkGuardB_eq_true_iff
#print axioms largeBranchCost_eq_ite

end AssemblyP1.CleanNearEnumerator
