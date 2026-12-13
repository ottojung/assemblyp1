import AssemblyP1.OrientedRigidity
import AssemblyP1.P2Multiplicity
import AssemblyP1.ResearchQuestions
import AssemblyP1.DeBruijnLoop
import AssemblyP1.OneSidedP2LengthWindow

set_option autoImplicit false

/-!
# The order-15 inversion home class at `eps = 1/20` (#506 milestone 2)

This module formalizes the deterministic word-combinatorics of
`docs/research/x10-k14-506.md` §4.2 at the audited scope
(`docs/research/x10-k14-audit-506.md` §4.2): the home class `H_inv` of the
order-15 inversion branch, the level function `k*`, and the relation between
`H_inv`, `H_10` and `{k* <= 15}`.

The definitions are the note's, on a circular word `S : Fin L → DNA`:

* `H_10` is the slice class `C_506(L) = H_10(L)` of primitive length-`L`
  words (the note's (I-SPEC));
* `D k S` is the cyclic `k`-mer count vector `D_k(S)`, reusing
  `AssemblyP1.OrientedRigidity.specCount` (no new spectrum definition);
* `kStar` is `min {k >= 9 : the L cyclic k-windows of S are pairwise
  distinct}`;
* `HInv` is the note's `H_inv`: `S in H_10`, the `15`-mer counts force the
  successor map of the `14`-mer support, and that map is a single `L`-cycle.

**What this module proves.** The audit's `=>` direction
(`HInv -> {15-windows pairwise distinct}`, hence `HInv -> kStar <= 15`) is
kernel-checked (`hInv_imp_windowsDistinct`, `hInv_imp_kStar_le`). The
converse, asserted by the note's Lemma 4.2 and by the audit's Proposition
("`H_inv = H_10 cap {k* <= 15}`"), is **refuted** here by an explicit
kernel-checked counterexample (`not_hInv_of_windowsDistinct`): the primitive
length-`16` word `0000000000000001` has pairwise distinct cyclic
`15`-windows but its `14`-mer `0^14` has the two positive successors `0` and
`1`, so the successor map is not forced. Hence
`HInv` is a proper subset of `H_10 cap {k* <= 15}`
(`hInv_ne_levelFifteen`), not equal to it.
-/

namespace AssemblyP1.X10K14Inversion

open OrientedRigidity PopulationReduction ResearchQuestions Classical
open scoped BigOperators

noncomputable section

/-- The 5% channel is the only noise rate in this module; recorded so that a
reader sees the exact rate next to the word-combinatorics. -/
noncomputable def eps5 : ℝ := 1 / 20

/-! ## Cyclic `k`-mer counts and window distinctness -/

/-- `D_k(S)`: the cyclic `k`-mer multiplicity (the note's `D_k`), reusing
`OrientedRigidity.specCount`. -/
def D {L : ℕ} (hL : 0 < L) (k : ℕ) (S : Fin L → DNA) (w : Fin k → DNA) : ℕ :=
  specCount (L := k) hL S w

/-- The `L` cyclic `k`-windows of `S` are pairwise distinct. -/
def WindowsDistinct {L : ℕ} (hL : 0 < L) (k : ℕ) (S : Fin L → DNA) : Prop :=
  Function.Injective (fun r : Fin L => window (L := k) hL S r)

/-- Distinctness of cyclic `k`-windows is monotone in `k`: equal
`(k+1)`-windows have equal `k`-prefixes. -/
theorem windowsDistinct_mono {L : ℕ} (hL : 0 < L) {k k' : ℕ} (hkk' : k ≤ k')
    {S : Fin L → DNA} (hd : WindowsDistinct hL k S) : WindowsDistinct hL k' S := by
  intro a b hab
  apply hd
  funext i
  have := congrFun hab (Fin.castLE hkk' i)
  simpa [window, cyc] using this

/-! ## The level function `k*` -/

/-- `k*`: the least `k >= 9` at which the cyclic `k`-windows are pairwise
distinct (the note's `k*`). `0` when no such `k` exists, so the definition is
total; the theorems below always assume existence. -/
def kStar {L : ℕ} (hL : 0 < L) (S : Fin L → DNA) : ℕ :=
  if h : ∃ k, 9 ≤ k ∧ WindowsDistinct hL k S then Nat.find h else 0

theorem kStar_eq_find {L : ℕ} (hL : 0 < L) {S : Fin L → DNA}
    (h : ∃ k, 9 ≤ k ∧ WindowsDistinct hL k S) :
    kStar hL S = Nat.find h := by
  unfold kStar
  exact dite_eq_left h

theorem kStar_spec {L : ℕ} (hL : 0 < L) {S : Fin L → DNA}
    (h : ∃ k, 9 ≤ k ∧ WindowsDistinct hL k S) :
    9 ≤ kStar hL S ∧ WindowsDistinct hL (kStar hL S) S := by
  rw [kStar_eq_find hL h]
  exact Nat.find_spec h

/-- For `15 <= L` and an existing level, `k* <= 15` is exactly distinctness of
the `15`-windows. This is the note's monotonicity sentence in Lemma 4.2. -/
theorem kStar_le_fifteen_iff {L : ℕ} (hL : 0 < L) (_h15 : 15 ≤ L) {S : Fin L → DNA}
    (h : ∃ k, 9 ≤ k ∧ WindowsDistinct hL k S) :
    kStar hL S ≤ 15 ↔ WindowsDistinct hL 15 S := by
  constructor
  · intro hle
    exact windowsDistinct_mono hL hle (kStar_spec hL h).2
  · intro hd
    rw [kStar_eq_find hL h]
    exact Nat.find_min' h ⟨by norm_num, hd⟩

/-- `cyc` is unchanged by a whole turn. -/
theorem cyc_add_len {L : ℕ} (hL : 0 < L) (S : Fin L → DNA) (i : ℕ) :
    cyc hL S (i + L) = cyc hL S i := by
  unfold cyc
  exact congrArg S (Fin.ext (Nat.add_mod_right i L))

/-- `cyc` at `x + y` only depends on `y` modulo the genome length. -/
theorem cyc_add_mod {L : ℕ} (hL : 0 < L) (S : Fin L → DNA) (x y : ℕ) :
    cyc hL S (x + y) = cyc hL S (x + y % L) := by
  unfold cyc
  have h : x + y ≡ x + y % L [MOD L] :=
    (Nat.ModEq.refl x).add (Nat.mod_modEq y L).symm
  exact congrArg S (Fin.ext h)

/-- On a primitive word of length at least `15` the level exists (at `k = L`
the windows are rotations of a primitive word). -/
theorem kStar_exists_of_primitive {L : ℕ} (hL : 0 < L) (h15 : 15 ≤ L)
    {S : Fin L → DNA} (hprim : PopulationReduction.IsPrimitive S) :
    ∃ k, 9 ≤ k ∧ WindowsDistinct hL k S := by
  refine ⟨L, by omega, ?_⟩
  intro a b hab
  have hwin : ∀ d : ℕ, cyc hL S (a.val + d) = cyc hL S (b.val + d) := by
    intro d
    have := congrFun hab ⟨d % L, Nat.mod_lt _ hL⟩
    simpa [window, cyc, Nat.add_mod_mod] using this
  have hper : RepeatAdapter.ShiftInvariant hL S ((b.val + L - a.val) % L) := by
    intro i
    have h1 : cyc hL S i = cyc hL S (a.val + (i + L - a.val)) := by
      rw [show a.val + (i + L - a.val) = i + L by omega, cyc_add_len]
    have h2 : cyc hL S (b.val + (i + L - a.val)) =
        cyc hL S (i + (b.val + L - a.val) % L) := by
      rw [show b.val + (i + L - a.val) = i + (b.val + L - a.val) by omega,
        cyc_add_mod]
    exact h1.trans ((hwin (i + L - a.val)).trans h2)
  have hne : (b.val + L - a.val) % L = 0 := by
    by_contra hne
    have hpos : 0 < (b.val + L - a.val) % L := Nat.pos_of_ne_zero hne
    have hlt : (b.val + L - a.val) % L < L := Nat.mod_lt _ hL
    exact (P2Multiplicity.IsPrimitive.shiftPrimitive hL hprim) _ hpos hlt hper
  have hba : a.val = b.val := by
    have hb : b.val < L := b.isLt
    have ha : a.val < L := a.isLt
    by_cases hle : a.val ≤ b.val
    · have hsplit : b.val + L - a.val = L + (b.val - a.val) := by omega
      rw [hsplit, Nat.add_mod_left] at hne
      have := Nat.mod_eq_of_lt (by omega : b.val - a.val < L)
      omega
    · have hlt : b.val + L - a.val < L := by omega
      rw [Nat.mod_eq_of_lt hlt] at hne
      omega
  exact Fin.ext hba

/-! ## The home class `H_inv` -/

/-- `H_10` on the slice: the primitive length-`L` circular words. -/
def H10 {L : ℕ} (S : Fin L → DNA) : Prop := PopulationReduction.IsPrimitive S

/-- Append a letter to a `k`-mer (literal extension, `k+1` letters). -/
def extend {k : ℕ} (w : Fin k → DNA) (z : DNA) : Fin (k + 1) → DNA :=
  fun i => if h : i.val < k then w ⟨i.val, h⟩ else z

/-- Drop the first letter of a `(k+1)`-mer. -/
def dropFirst {k : ℕ} (w : Fin (k + 1) → DNA) : Fin k → DNA :=
  fun i => w i.succ

theorem extend_prefix {k : ℕ} (w : Fin k → DNA) (z : DNA) :
    (fun i : Fin k => extend w z i.castSucc) = w := by
  funext i
  simp [extend, Fin.val_castSucc]

theorem extend_last {k : ℕ} (w : Fin k → DNA) (z : DNA) :
    extend w z (Fin.last k) = z := by
  simp [extend]

theorem extend_injective {k : ℕ} {w : Fin k → DNA} {z z' : DNA}
    (h : extend w z = extend w z') : z = z' := by
  have := congrFun h (Fin.last k)
  simpa [extend_last] using this

/-- The cyclic `(k+1)`-window is the extension of the `k`-window by the next
letter. -/
theorem window_extend {L : ℕ} (hL : 0 < L) (k : ℕ) (S : Fin L → DNA) (r : Fin L) :
    window (L := k + 1) hL S r = extend (window (L := k) hL S r) (cyc hL S (r.val + k)) := by
  funext i
  unfold extend window
  by_cases h : i.val < k
  · simp [h]
  · have hi : i.val = k := by have := i.isLt; omega
    simp [hi, cyc]

/-- A positive `(k+1)`-count implies a positive `k`-count of the prefix. -/
theorem D_pos_prefix {L : ℕ} (hL : 0 < L) (k : ℕ) (S : Fin L → DNA)
    {w : Fin (k + 1) → DNA} (hw : 0 < D hL (k + 1) S w) :
    0 < D hL k S (fun i : Fin k => w i.castSucc) := by
  unfold D at *
  exact lt_of_lt_of_le hw (by
    unfold specCount
    apply Finset.card_le_card
    intro r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have := (Finset.mem_filter.mp hr).2
    rw [← this]
    funext i
    rfl)

/-- `cyc` is invariant under congruence of the index modulo the genome
length. -/
theorem cyc_modEq {L : ℕ} (hL : 0 < L) (S : Fin L → DNA) {x y : ℕ}
    (h : x ≡ y [MOD L]) : cyc hL S x = cyc hL S y := by
  unfold cyc
  exact congrArg S (Fin.ext h)

/-- Start `r + 1` as a start of the circular word. -/
def nextStart {L : ℕ} (hL : 0 < L) (r : Fin L) : Fin L :=
  ⟨(r.val + 1) % L, Nat.mod_lt _ hL⟩

theorem nextStart_injective {L : ℕ} (hL : 0 < L) :
    Function.Injective (nextStart hL) := by
  intro a b hab
  have hv : (a.val + 1) % L = (b.val + 1) % L := congrArg Fin.val hab
  have hmod : a.val + 1 ≡ b.val + 1 [MOD L] := hv
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' 1 hmod) a.isLt b.isLt)

/-- A positive `(k+1)`-count implies a positive `k`-count of the suffix. -/
theorem D_pos_suffix {L : ℕ} (hL : 0 < L) (k : ℕ) (S : Fin L → DNA)
    {w : Fin (k + 1) → DNA} (hw : 0 < D hL (k + 1) S w) :
    0 < D hL k S (dropFirst w) := by
  unfold D at *
  unfold specCount at *
  have hsub : (Finset.univ.filter (fun r : Fin L =>
        window (L := k + 1) hL S r = w)).image (nextStart hL) ⊆
      Finset.univ.filter (fun r : Fin L => window (L := k) hL S r = dropFirst w) := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have ht' : window (L := k + 1) hL S t = w := (Finset.mem_filter.mp ht).2
    rw [← ht']
    funext d
    show cyc hL S ((t.val + 1) % L + d.val) = cyc hL S (t.val + d.succ.val)
    apply cyc_modEq hL S
    have h1 : (t.val + 1) % L + d.val ≡ (t.val + 1) + d.val [MOD L] :=
      (Nat.mod_modEq (t.val + 1) L).add (Nat.ModEq.refl d.val)
    rwa [show t.val + 1 + d.val = t.val + (d.val + 1) by omega] at h1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (nextStart_injective hL)] at hcard
  exact lt_of_lt_of_le hw hcard

/-- The positive successors of a `14`-mer. -/
def succSet {L : ℕ} (hL : 0 < L) (S : Fin L → DNA) (e : Fin 14 → DNA) : Finset DNA :=
  Finset.univ.filter (fun z => 0 < D hL 15 S (extend e z))

/-- The `15`-mer counts force the successor map: every occurring `14`-mer has
exactly one positive successor letter. -/
def Forced {L : ℕ} (hL : 0 < L) (S : Fin L → DNA) : Prop :=
  ∀ e : Fin 14 → DNA, 0 < D hL 14 S e → (succSet hL S e).card = 1

/-- The successor node chosen by the forced map (the unique positive
successor's last letter is appended and the first letter dropped). -/
def succNode {L : ℕ} (hL : 0 < L) (S : Fin L → DNA) (hF : Forced hL S)
    (e : {e : Fin 14 → DNA // 0 < D hL 14 S e}) :
    {e : Fin 14 → DNA // 0 < D hL 14 S e} :=
  let z := Classical.choose (Finset.card_eq_one.mp (hF e.val e.property))
  have hz : z ∈ succSet hL S e.val := by
    rw [Classical.choose_spec (Finset.card_eq_one.mp (hF e.val e.property))]
    exact Finset.mem_singleton_self z
  ⟨dropFirst (extend e.val z), by
    have hpos : 0 < D hL 15 S (extend e.val z) := (Finset.mem_filter.mp hz).2
    exact D_pos_suffix hL 14 S hpos⟩

/-- The forced successor map is a single `L`-cycle: starting from some node,
the `L` iterates enumerate every node of the `14`-mer support exactly once. -/
def SingleCycle {L : ℕ} (hL : 0 < L) (S : Fin L → DNA) (hF : Forced hL S) : Prop :=
  ∃ e0 : {e : Fin 14 → DNA // 0 < D hL 14 S e},
    Function.Bijective (fun t : Fin L => (succNode hL S hF)^[t.val] e0)

/-- The note's `H_inv`: primitive, forced successor map, single `L`-cycle. -/
def HInv {L : ℕ} (hL : 0 < L) (S : Fin L → DNA) : Prop :=
  H10 S ∧ ∃ hF : Forced hL S, SingleCycle hL S hF

/-! ## The proved direction: `H_inv` implies distinct `15`-windows -/

/-- A cyclic `14`-window occurs at least once. -/
theorem window14_pos {L : ℕ} (hL : 0 < L) (S : Fin L → DNA) (r : Fin L) :
    0 < D hL 14 S (window (L := 14) hL S r) := by
  unfold D specCount
  exact Finset.card_pos.mpr ⟨r, by simp⟩

/-- The `14`-window is the prefix of the `15`-window. -/
theorem window15_prefix {L : ℕ} (hL : 0 < L) (S : Fin L → DNA) (r : Fin L) :
    (fun i : Fin 14 => window (L := 15) hL S r i.castSucc) = window (L := 14) hL S r := by
  rw [window_extend, extend_prefix]

/-- On `H_inv`, the `15`-windows are pairwise distinct: the forced successor
map is a single `L`-cycle, hence every node of the `14`-mer support occurs
exactly once, and equal `15`-windows would give equal repeated `14`-prefixes.
This is the audit's `=>` direction. -/
theorem hInv_imp_windows14Distinct {L : ℕ} (hL : 0 < L) {S : Fin L → DNA}
    (hS : HInv hL S) : WindowsDistinct hL 14 S := by
  obtain ⟨h10, hF, e0, hbij⟩ := hS
  have hcard : Fintype.card {e : Fin 14 → DNA // 0 < D hL 14 S e} = L := by
    have h := Fintype.card_congr (Equiv.ofBijective _ hbij)
    simpa using h.symm
  have hsurj : Function.Surjective
      (fun r : Fin L =>
        (⟨window (L := 14) hL S r, window14_pos hL S r⟩ :
          {e : Fin 14 → DNA // 0 < D hL 14 S e})) := by
    intro e
    have hp : 0 < (Finset.univ.filter
        (fun r : Fin L => window (L := 14) hL S r = e.val)).card := e.property
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hp
    exact ⟨r, Subtype.ext (Finset.mem_filter.mp hr).2⟩
  have hbijR : Function.Bijective
      (fun r : Fin L =>
        (⟨window (L := 14) hL S r, window14_pos hL S r⟩ :
          {e : Fin 14 → DNA // 0 < D hL 14 S e})) :=
    (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, by simp [hcard]⟩
  intro a b hab
  exact hbijR.1 (Subtype.ext hab)

theorem hInv_imp_windowsDistinct {L : ℕ} (hL : 0 < L) {S : Fin L → DNA}
    (hS : HInv hL S) : WindowsDistinct hL 15 S := by
  intro a b hab
  apply hInv_imp_windows14Distinct hL hS
  funext i
  have := congrFun hab i.castSucc
  simpa [window] using this

/-- The audit's `=>` in level form: on `H_inv`, `k* <= 15`. -/
theorem hInv_imp_kStar_le {L : ℕ} (hL : 0 < L) (h15 : 15 ≤ L) {S : Fin L → DNA}
    (hS : HInv hL S) : kStar hL S ≤ 15 :=
  (kStar_le_fifteen_iff hL h15 (kStar_exists_of_primitive hL h15 hS.1)).2
    (hInv_imp_windowsDistinct hL hS)

/-! ## `P2` from distinct `14`-windows, and `D_15` determination -/

/-- Agreement of `e`-windows at two starts gives agreement of the
`14`-windows when `14 <= e`. -/
theorem window14_eq_of_agree {L e : ℕ} (hL : 0 < L) (S : Fin L → DNA) (he : 14 ≤ e)
    {a b : Fin L} (h : (mkGenome hL S).Agree e a b) :
    window (L := 14) hL S a = window (L := 14) hL S b := by
  funext d
  have := h (Fin.castLE he d)
  simpa [window, cyc, mkGenome, SourceFaithfulIs.Genome.window,
    SourceFaithfulIs.Genome.cycl] using this

/-- Pairwise distinct `14`-windows imply `P2` at read length `15`. -/
theorem p2_of_windows14Distinct {L : ℕ} (hL : 0 < L) {S : Fin L → DNA}
    (hd : WindowsDistinct hL 14 S) : P2 hL 15 S := by
  constructor
  · intro e a b c htri
    rcases htri with ⟨he1, helt, hab, hac, hbc, hag, _, _, _, _⟩
    by_contra hge
    have hge' : 14 ≤ e.val := by omega
    have hw := window14_eq_of_agree hL S hge' hag
    exact hab (hd hw)
  · intro e1 e2 a b c d h1 h2 _
    rcases h1 with ⟨he11, he1lt, hab, hag, _, _⟩
    rcases h2 with ⟨he21, he2lt, hcd, hcg, _, _⟩
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    obtain ⟨h1ge, h2ge⟩ := hcon
    exact hab (hd (window14_eq_of_agree hL S (by omega : 14 ≤ e1.val) hag))

/-- **Determination.** On `H_inv`, the exact `15`-mer count vector determines
the truth up to rotation: any same-length word with the same `D_15` is a
rotation of `S`. -/
theorem d15_determines {L : ℕ} (hL : 0 < L) {S T : Fin L → DNA}
    (hS : HInv hL S) (hD : D hL 15 S = D hL 15 T) : RotEquiv hL T S :=
  OneSidedP2LengthWindow.complete_spectrum_unique hL (by norm_num) S T hS.1
    (p2_of_windows14Distinct hL (hInv_imp_windows14Distinct hL hS)) hD

/-- A decoder reading only `D_15`: the first (classically chosen) word with
that `15`-mer vector, or `none` if there is none. This is the determination
map of `d15_determines`; it is not the `O(nL)` cycle traversal of the note's
branch. -/
noncomputable def decode {L : ℕ} (hL : 0 < L) (Dv : (Fin 15 → DNA) → ℕ) :
    Option (Fin L → DNA) :=
  if h : ∃ T : Fin L → DNA, D hL 15 T = Dv then some (Classical.choose h) else none

/-- Correctness of the decoder on `H_inv`: its output is a rotation of the
truth. -/
theorem decode_correct {L : ℕ} (hL : 0 < L) {S : Fin L → DNA} (hS : HInv hL S) :
    ∃ g : Fin L → DNA, decode hL (D hL 15 S) = some g ∧ RotEquiv hL g S := by
  have hex : ∃ T : Fin L → DNA, D hL 15 T = D hL 15 S := ⟨S, rfl⟩
  have hspec : D hL 15 (Classical.choose hex) = D hL 15 S := Classical.choose_spec hex
  refine ⟨Classical.choose hex, ?_, d15_determines hL hS hspec.symm⟩
  unfold decode
  exact dite_eq_left hex

/-! ## The refuted converse: an explicit counterexample at `L = 16` -/

/-- The counterexample word `0000000000000001`. -/
def S16 : Fin 16 → DNA := fun i => if i.val = 15 then 1 else 0

theorem hL16 : 0 < 16 := by norm_num

theorem S16_primitive : H10 S16 := by
  rintro ⟨H, hH, U, q, hq, hlen, hrep⟩
  have h15 : S16 ⟨15, by norm_num⟩ = U ⟨15 % H, Nat.mod_lt _ hH⟩ := hrep _
  have h1 : (1 : DNA) = U ⟨15 % H, Nat.mod_lt _ hH⟩ := by
    simpa [S16] using h15
  have hHle : H ≤ 8 := by
    have hq2 : 2 ≤ q := hq
    nlinarith [hH, hq2, hlen]
  have hj16 : 15 % H < 16 := by
    have := Nat.mod_lt 15 hH
    omega
  have hrepr : S16 ⟨15 % H, hj16⟩ = U ⟨15 % H, Nat.mod_lt _ hH⟩ := by
    simpa [Nat.mod_eq_of_lt (Nat.mod_lt 15 hH)] using hrep ⟨15 % H, hj16⟩
  have hzero : S16 ⟨15 % H, hj16⟩ = 0 := by
    have hlt : 15 % H < 15 :=
      lt_of_lt_of_le (Nat.mod_lt 15 hH) (le_trans hHle (by norm_num))
    have hne : 15 % H ≠ 15 := ne_of_lt hlt
    simp [S16, hne]
  rw [hrepr, ← h1] at hzero
  exact one_ne_zero hzero


/-- The counterexample word has pairwise distinct cyclic `15`-windows. -/
theorem S16_windowsDistinct : WindowsDistinct hL16 15 S16 := by
  unfold WindowsDistinct
  decide

/-- The counterexample word is not in `H_inv`: the `14`-mer `0^14` has the
two positive successors `0` and `1`, so the successor map is not forced. -/
theorem S16_not_forced : ¬ Forced hL16 S16 := by
  intro hF
  have hcard := hF (fun _ => 0) (by decide : 0 < D hL16 14 S16 (fun _ => 0))
  have hsub : ({0, 1} : Finset DNA) ⊆ succSet hL16 S16 (fun _ => 0) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
    · rw [Finset.mem_singleton] at hz
      subst hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h2 := Finset.card_le_card hsub
  rw [hcard] at h2
  norm_num at h2

theorem S16_not_hInv : ¬ HInv hL16 S16 := by
  rintro ⟨-, hF, -⟩
  exact S16_not_forced hF

/-- The counterexample lies in `H_10 cap {k* <= 15}`. -/
theorem S16_mem_levelFifteen : H10 S16 ∧ kStar hL16 S16 ≤ 15 := by
  refine ⟨S16_primitive, ?_⟩
  exact (kStar_le_fifteen_iff hL16 (by norm_num)
    (kStar_exists_of_primitive hL16 (by norm_num) S16_primitive)).2 S16_windowsDistinct

/-- The counterexample lies in `H_10 cap {k* <= 15}` but not in `H_inv`. -/
theorem levelFifteen_not_hInv :
    H10 S16 ∧ kStar hL16 S16 ≤ 15 ∧ ¬ HInv hL16 S16 :=
  ⟨S16_primitive, S16_mem_levelFifteen.2, S16_not_hInv⟩

/-- The audited equivalence `H_inv = H_10 cap {k* <= 15}` is false: the
converse `H_10 cap {k* <= 15} -> H_inv` fails at `L = 16`. -/
theorem hInv_ne_levelFifteen :
    ¬ (HInv hL16 S16 ↔ H10 S16 ∧ WindowsDistinct hL16 15 S16) := by
  intro h
  exact S16_not_hInv (h.2 ⟨S16_primitive, S16_windowsDistinct⟩)

end

end AssemblyP1.X10K14Inversion
