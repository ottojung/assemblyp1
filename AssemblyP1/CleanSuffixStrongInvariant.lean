import AssemblyP1.CleanSuffixClassSplit
import AssemblyP1.CleanSuffixWalkTrace

/-!
# Strong reachable-state invariant for the append induction (#506)

Imports the selection-worker class-split module
(`AssemblyP1.CleanSuffixClassSplit`: repeated suffix, new-class singleton
endpos, old classes persist except the split class) instead of repeating
those list facts.

`StrongInv` is the invariant the actual `step` must preserve:

* `IsSubstringIndex` on the live forest with actual live labels `longest`;
* prefix representation of every text prefix at `lastAt`;
* substring membership of every represented word;
* the class characterization in both directions: a word is represented by
  `v` exactly when it is a suffix of `longest v`, fits `len v`, and has the
  same end-position set as `longest v`;
* adjacent link classes are distinct (so the class interval is exact);
* bidirectional transition spelling: a live `c`-transition from a state
  representing `z` exists exactly when `z ++ [c]` occurs in the text, and
  every such transition target represents `z ++ [c]`.

Proved here: `class_interval` (the class characterization recovers the
strict lower interval bound), `strongInv_semantic` (StrongInv discharges
the live `Semantic`/`SuffixValid` obligation), and `strongInv_nil` (base
case on the empty build, with the start store's absent transitions).
The append step preserving `StrongInv` remains the open obligation; its
clone branch only redirects `c`-transitions, which the bidirectional
spelling field records.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanSuffixStrongInvariant

open AssemblyP1.CleanSuffixEndpos
open AssemblyP1.CleanSuffixPotential
open AssemblyP1.CleanSuffixClassSplit
open AssemblyP1.CleanSuffixAppend
open AssemblyP1.CleanSuffixLiveIndex
open AssemblyP1.CleanSuffixAutomaton
open AssemblyP1.CleanSuffixExtend
open AssemblyP1.CleanSuffixLinkThreshold
open AssemblyP1.CleanSuffixArrayBuild
open AssemblyP1.CleanSuffixWalkTrace

variable {N : ℕ} [NeZero N]

/-- Transition spelling on live states, in both directions: for a state
representing `z`, a live `c`-transition exists exactly when `z ++ [c]`
occurs, and each target represents `z ++ [c]`. -/
def SpellsLive (b : Build N) (hb : Valid b) (xs : List (Fin 4))
    (longest : Fin b.live → List (Fin 4)) : Prop :=
  ∀ (v : Fin b.live) (z : List (Fin 4)) (c : Fin 4),
    Rep (liveForest b hb) longest v z →
      ((∃ q : Fin N,
          (b.store.toFun (Fin.castLE hb.1.n_le v)).next c = some q) ↔
        IsSubstring (z ++ [c]) xs) ∧
      (∀ q : Fin N,
        (b.store.toFun (Fin.castLE hb.1.n_le v)).next c = some q →
          ∃ u : Fin b.live, u.val = q.val ∧
            Rep (liveForest b hb) longest u (z ++ [c]))

/-- Strong reachable-state invariant for the actual builder. -/
def StrongInv (b : Build N) (hb : Valid b) (xs : List (Fin 4))
    (longest : Fin b.live → List (Fin 4)) : Prop :=
  b.len = xs.length ∧
  IsSubstringIndex (liveForest b hb) longest ∧
  (∀ i, i ≤ xs.length → Rep (liveForest b hb) longest (lastAt b hb i) (xs.take i)) ∧
  (∀ v w, Rep (liveForest b hb) longest v w → IsSubstring w xs) ∧
  (∀ v w, Rep (liveForest b hb) longest v w ↔
    w <:+ longest v ∧ w.length ≤ (liveForest b hb).len v ∧
      EndposEq xs w (longest v)) ∧
  (∀ v : Fin b.live, v ≠ (liveForest b hb).root →
    ¬ EndposEq xs (longest ((liveForest b hb).link v)) (longest v)) ∧
  SpellsLive b hb xs longest

/-- The class characterization plus distinct adjacent classes recovers the
strict interval lower bound of `Rep`: a represented word longer than the
link's length. This is the direction that makes the invariant usable by
the threshold theory. -/
theorem class_interval {b : Build N} {hb : Valid b} {xs : List (Fin 4)}
    {longest : Fin b.live → List (Fin 4)}
    (h : StrongInv b hb xs longest) {v : Fin b.live} {w : List (Fin 4)}
    (hw : w <:+ longest v) (hlen : w.length ≤ (liveForest b hb).len v)
    (he : EndposEq xs w (longest v)) :
    Rep (liveForest b hb) longest v w := by
  obtain ⟨_, hidx, _, _, hclass, hlink, _⟩ := h
  refine ⟨hw, hlen, ?_⟩
  intro hne
  by_contra hnot
  have hle : w.length ≤ (liveForest b hb).len ((liveForest b hb).link v) := by omega
  have hwl : longest ((liveForest b hb).link v) <:+ longest v :=
    hidx.longest_link_suffix v
  have hle' : w.length ≤ (longest ((liveForest b hb).link v)).length := by
    rw [hidx.longest_length]
    exact hle
  have hwlink : w <:+ longest ((liveForest b hb).link v) :=
    List.suffix_of_suffix_length_le hw hwl hle'
  have hbetween : EndposEq xs w (longest ((liveForest b hb).link v)) :=
    endpos_between hwlink hwl he
  exact hlink v hne (endposEq_trans (endposEq_symm hbetween) he)

/-- `StrongInv` discharges the live `Semantic` contract, i.e. the
`SuffixValid` obligation for this builder state. -/
theorem strongInv_semantic {b : Build N} {hb : Valid b} {xs : List (Fin 4)}
    {longest : Fin b.live → List (Fin 4)}
    (h : StrongInv b hb xs longest) : Semantic b hb xs := by
  obtain ⟨_, hidx, hrep, _, _, _, _⟩ := h
  exact ⟨longest, hidx, hrep⟩

/-- Empty-build base case: constant-`[]` labels satisfy the full strong
invariant. The start store has no transitions, so spelling is vacuous in
both directions. -/
theorem strongInv_empty (b : Build N) (hb : Valid b) (hlen : b.len = 0) :
    StrongInv b hb [] (fun _ => ([] : List (Fin 4))) := by
  have hlenv : ∀ v : Fin b.live,
      (liveForest b hb).len v = 0 := by
    intro v
    have hle := live_len_bound _ hb v
    rw [hlen] at hle
    exact Nat.le_zero.mp hle
  have hroot : ∀ v : Fin b.live, v = (liveForest b hb).root := by
    intro v
    have hv : v.val = 0 := by have := v.isLt; have h2 := hb.2.1; rw [hlen] at h2; omega
    have hr : ((liveForest b hb).root).val = 0 := by
      have := ((liveForest b hb).root).isLt
      have h2 := hb.2.1
      rw [hlen] at h2
      omega
    exact Fin.ext (by omega)
  have hlong : ∀ v : Fin b.live, (fun _ => ([] : List (Fin 4))) v = [] :=
    fun _ => rfl
  have hnone : ∀ v : Fin b.live,
      (b.store.toFun (Fin.castLE hb.1.n_le v)).next = fun _ => none := by
    intro v
    funext c
    have hu : (Fin.castLE hb.1.n_le v).val < b.live :=
      v.isLt
    cases hq : (b.store.toFun (Fin.castLE hb.1.n_le v)).next c with
    | none => rfl
    | some q =>
      exfalso
      have hqlt := hb.1.next_lt _ c q hu hq
      let q' : Fin b.live := ⟨q.val, hqlt⟩
      have h1 : (liveForest b hb).len v <
          (liveForest b hb).len q' :=
        hb.1.next_len _ c q hu hq
      have h2 : (liveForest b hb).len v = 0 := hlenv v
      have h3 : (liveForest b hb).len q' = 0 := hlenv q'
      omega
  have hidx : IsSubstringIndex (liveForest b hb)
      (fun _ => ([] : List (Fin 4))) := by
    refine ⟨?_, ?_, ?_⟩
    · intro v
      exact (hlenv v).symm
    · intro v
      exact List.suffix_refl _
    · intro v u w hv hu
      exact Fin.ext (by
        have hv0 : v.val = 0 := by have := v.isLt; have h2 := hb.2.1; rw [hlen] at h2; omega
        have hu0 : u.val = 0 := by have := u.isLt; have h2 := hb.2.1; rw [hlen] at h2; omega
        omega)
  have hrep : ∀ i, i ≤ ([] : List (Fin 4)).length →
      Rep (liveForest b hb) (fun _ => ([] : List (Fin 4)))
        (lastAt b hb i) (([] : List (Fin 4)).take i) := by
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp only [List.take_zero]
    refine ⟨List.suffix_refl _, ?_, ?_⟩
    · simp [hlenv]
    · intro hne
      have hlt := live_link_len_lt b hb _ hne
      rw [hlenv] at hlt
      have hz := hlenv (lastAt b hb 0)
      omega
  have hmem : ∀ v w,
      Rep (liveForest b hb) (fun _ => ([] : List (Fin 4))) v w →
        IsSubstring w ([] : List (Fin 4)) := by
    intro v w hr
    obtain ⟨p, hp⟩ := hr.1
    have hbeta : ([] : List (Fin 4)) = p ++ w := by
      rw [← hlong v]
      exact hp.symm
    have hlen0 : (p ++ w).length = 0 := by rw [← hbeta]; simp
    rw [List.length_append] at hlen0
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst hw0
    exact ⟨[], [], by simp⟩
  have hclass : ∀ v w,
      Rep (liveForest b hb) (fun _ => ([] : List (Fin 4))) v w ↔
        w <:+ (fun _ => ([] : List (Fin 4))) v ∧
          w.length ≤ (liveForest b hb).len v ∧
            EndposEq ([] : List (Fin 4)) w ((fun _ => ([] : List (Fin 4))) v) := by
    intro v w
    constructor
    · intro hr
      refine ⟨hr.1, hr.2.1, ?_⟩
      have hw0 : w = [] := by
        obtain ⟨p, hp⟩ := hr.1
        have hbeta : ([] : List (Fin 4)) = p ++ w := by
          rw [← hlong v]
          exact hp.symm
        have hlen0 : (p ++ w).length = 0 := by rw [← hbeta]; simp
        rw [List.length_append] at hlen0
        exact List.length_eq_zero_iff.mp (by omega)
      subst hw0
      exact endposEq_refl _ _
    · rintro ⟨hw, hlen', _⟩
      have hw0 : w = [] := by
        have := hw
        obtain ⟨p, hp⟩ := this
        have hlen0 : (p ++ w).length = 0 := by rw [hp]; simp
        rw [List.length_append] at hlen0
        exact List.length_eq_zero_iff.mp (by omega)
      subst hw0
      refine ⟨List.suffix_refl _, hlen', ?_⟩
      intro hne
      have hlt := live_link_len_lt b hb v hne
      have h0 := hlenv v
      omega
  have hlink : ∀ v : Fin b.live,
      v ≠ (liveForest b hb).root →
        ¬ EndposEq ([] : List (Fin 4))
          ((fun _ => ([] : List (Fin 4))) ((liveForest b hb).link v))
          ((fun _ => ([] : List (Fin 4))) v) := by
    intro v hne
    exact absurd (hroot v) hne
  have hspell : SpellsLive b hb [] (fun _ => ([] : List (Fin 4))) := by
    intro v z c hr
    have hz : z = [] := by
      obtain ⟨p, hp⟩ := hr.1
      have hbeta : ([] : List (Fin 4)) = p ++ z := by
        rw [← hlong v]
        exact hp.symm
      have hlen0 : (p ++ z).length = 0 := by rw [← hbeta]; simp
      rw [List.length_append] at hlen0
      exact List.length_eq_zero_iff.mp (by omega)
    subst hz
    constructor
    · constructor
      · rintro ⟨q, hq⟩
        exfalso
        simp [hnone v] at hq
      · intro hsub
        obtain ⟨pre, suf, heq⟩ := hsub
        have hl := congrArg List.length heq
        simp only [List.length_nil, List.length_append, List.length_cons] at hl
        omega
    · intro q hq
      exfalso
      simp [hnone v] at hq
  exact ⟨hlen, hidx, hrep, hmem, hclass, hlink, hspell⟩

/-- The initial store is a semantic base at every allocated capacity. -/
theorem strongInv_start :
    StrongInv (start : Build N) start_valid [] (fun _ => ([] : List (Fin 4))) :=
  strongInv_empty start start_valid rfl

theorem strongInv_nil :
    letI : NeZero (2 * ([] : List (Fin 4)).length + 1) := ⟨by simp⟩
    StrongInv (build []) (build_valid []).1 [] (fun _ => ([] : List (Fin 4))) :=
  strongInv_empty (build []) (build_valid []).1 (build_valid []).2

#print axioms strongInv_start
#print axioms class_interval
#print axioms strongInv_semantic
#print axioms strongInv_nil

end AssemblyP1.CleanSuffixStrongInvariant
