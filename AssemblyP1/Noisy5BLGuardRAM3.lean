import AssemblyP1.Noisy5BLGuardRAM2

/-!
# Operational word-RAM refinement of the guard's primitivity stage
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`psiOK` decides primitivity by trial division (`primOK`: for every `H <= L`
with `H | L` and `H < L`, check `repAt`). That is quadratic in `L`. This
module refines the primitivity stage by an `O(L)` failure-function (KMP
border) pass:

* pure theory: borders of a list, the longest border `lb`, the border
  chain, the failure-function recurrence, and the decision
  `lb = 0 ∨ L % (L - lb) ≠ 0`, proved equivalent to
  `PopulationReduction.IsPrimitive` (hence to `primOK`);
* the fixed `CleanRAMMachine.Code` `primCode` computing the failure array
  and the decision, with a `Runs` derivation and a cost bound `O(L)`.

This is an operational refinement of one named stage only, not of the
whole guard; E43 stays OPEN.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM3

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.ResearchQuestions
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM
open AssemblyP1.Noisy5BLGuardRAM2

/-! ## 1. Borders of a word -/

/-- `t` is a border of `w`: the prefix of length `t` equals the suffix of
length `t`. `t = w.length` is allowed but trivial. -/
abbrev IsBorder {α : Type} (t : ℕ) (w : List α) : Prop :=
  t ≤ w.length ∧ w.take t = w.drop (w.length - t)

theorem isBorder_zero {α : Type} (w : List α) : IsBorder 0 w := by
  simp [IsBorder]

theorem isBorder_length {α : Type} (w : List α) : IsBorder w.length w := by
  simp [IsBorder]

theorem IsBorder.le {α : Type} {t : ℕ} {w : List α} (h : IsBorder t w) : t ≤ w.length := h.1

/-- Pointwise form: position `j` equals position `|w| - t + j` for `j < t`. -/
theorem isBorder_iff_getElem? {α : Type} {t : ℕ} {w : List α} :
    IsBorder t w ↔ t ≤ w.length ∧ ∀ j, j < t → w[j]? = w[w.length - t + j]? := by
  constructor
  · rintro ⟨ht, heq⟩
    refine ⟨ht, fun j hj => ?_⟩
    have h1 : w[j]? = (w.take t)[j]? := (List.getElem?_take_of_lt hj).symm
    have h2 : w[w.length - t + j]? = (w.drop (w.length - t))[j]? :=
      List.getElem?_drop.symm
    rw [h1, h2, heq]
  · rintro ⟨ht, h⟩
    refine ⟨ht, ?_⟩
    apply List.ext_getElem?
    intro j
    by_cases hj : j < t
    · rw [List.getElem?_take_of_lt hj, h j hj, List.getElem?_drop]
    · have hleft : (w.take t)[j]? = none := by
        rw [List.getElem?_eq_none_iff, List.length_take]
        omega
      have hright : (w.drop (w.length - t))[j]? = none := by
        rw [List.getElem?_eq_none_iff, List.length_drop]
        omega
      rw [hleft, hright]

/-- A border of a border is a border: if `b` is a border of `w` and
`t <= b`, then `t` is a border of `w` iff it is a border of the prefix of
length `b`. -/
theorem isBorder_take {α : Type} {t b : ℕ} {w : List α} (hb : IsBorder b w) (ht : t ≤ b) :
    IsBorder t w ↔ IsBorder t (w.take b) := by
  rw [isBorder_iff_getElem?, isBorder_iff_getElem?]
  have hbl : b ≤ w.length := hb.le
  have hbb : ∀ j, j < b → w[j]? = w[w.length - b + j]? := (isBorder_iff_getElem?.mp hb).2
  have hlen : (w.take b).length = b := by
    rw [List.length_take]; omega
  constructor
  · rintro ⟨-, h⟩
    refine ⟨by omega, fun j hj => ?_⟩
    rw [hlen, List.getElem?_take_of_lt (by omega : j < b),
      List.getElem?_take_of_lt (by omega : b - t + j < b)]
    rw [h j hj, hbb (b - t + j) (by omega),
      show w.length - b + (b - t + j) = w.length - t + j by omega]
  · rintro ⟨-, h⟩
    refine ⟨by omega, fun j hj => ?_⟩
    have h1 : w[j]? = (w.take b)[j]? := (List.getElem?_take_of_lt (by omega)).symm
    have h2 : w[w.length - t + j]? = (w.take b)[b - t + j]? := by
      rw [List.getElem?_take_of_lt (by omega : b - t + j < b)]
      rw [show w.length - t + j = w.length - b + (b - t + j) by omega]
      exact (hbb (b - t + j) (by omega)).symm
    rw [h1, h2]
    rw [show b - t + j = (w.take b).length - t + j by omega]
    exact h j hj

/-- A border is a period of the complementary length. -/
theorem isBorder_iff_hasPeriod {α : Type} {t : ℕ} {w : List α} (ht : t ≤ w.length) :
    IsBorder t w ↔ w.HasPeriod (w.length - t) := by
  constructor
  · intro hb
    rw [isBorder_iff_getElem?] at hb
    rw [List.hasPeriod_iff_getElem?]
    rintro i hi
    obtain ⟨-, h⟩ := hb
    rw [h i (by omega)]
    congr 1
    omega
  · intro hp
    rw [List.hasPeriod_iff_getElem?] at hp
    rw [isBorder_iff_getElem?]
    refine ⟨ht, fun j hj => ?_⟩
    have := hp j (by omega)
    rwa [show j + (w.length - t) = w.length - t + j by omega] at this

/-! ## 2. The longest border -/

/-- The longest proper border of `w` (`0` for the empty word). -/
def lb {α : Type} [DecidableEq α] (w : List α) : ℕ :=
  Nat.findGreatest (fun t => t < w.length ∧ IsBorder t w) (w.length - 1)

theorem lb_le {α : Type} [DecidableEq α] (w : List α) : lb w ≤ w.length - 1 :=
  Nat.findGreatest_le _

theorem lb_isBorder {α : Type} [DecidableEq α] (w : List α) : IsBorder (lb w) w := by
  cases w with
  | nil => exact isBorder_zero []
  | cons a l =>
    have h0 : 0 < (a :: l).length := by simp
    exact (Nat.findGreatest_spec (P := fun t => t < (a :: l).length ∧ IsBorder t (a :: l))
      (m := 0) (n := (a :: l).length - 1) (by omega) ⟨h0, isBorder_zero _⟩).2

theorem lb_lt {α : Type} [DecidableEq α] {w : List α} (hw : w ≠ []) : lb w < w.length := by
  have h0 : 0 < w.length := by cases w <;> simp_all
  have hp : (fun t => t < w.length ∧ IsBorder t w) 0 := ⟨h0, isBorder_zero w⟩
  have := Nat.findGreatest_spec (P := fun t => t < w.length ∧ IsBorder t w)
    (m := 0) (n := w.length - 1) (by omega) hp
  exact this.1

/-- Maximality of `lb`: every proper border is at most it. -/
theorem le_lb {α : Type} [DecidableEq α] {t : ℕ} {w : List α}
    (ht : IsBorder t w) (hlt : t < w.length) : t ≤ lb w :=
  Nat.le_findGreatest (by omega) ⟨hlt, ht⟩

/-- Walking one step down the border chain: a border of a border is a border. -/
theorem isBorder_lb_take {α : Type} [DecidableEq α] {t : ℕ} {w : List α} (ht : t ≤ lb w) :
    IsBorder t w ↔ IsBorder t (w.take (lb w)) :=
  isBorder_take (lb_isBorder w) ht

/-- Extending a border by one letter: `t+1` is a border of `w.take (i+1)` iff
`t` is a border of `w.take i` and the letters at `t` and `i` agree. -/
theorem isBorder_succ {α : Type} {t i : ℕ} {w : List α} (hi : i < w.length) :
    IsBorder (t + 1) (w.take (i + 1)) ↔ t < i + 1 ∧ IsBorder t (w.take i) ∧ w[t]? = w[i]? := by
  rw [isBorder_iff_getElem?, isBorder_iff_getElem?]
  have hlen1 : (w.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
  have hlen2 : (w.take i).length = i := by rw [List.length_take]; omega
  rw [hlen1, hlen2]
  have h1 : ∀ (d : ℕ), d < i + 1 → (w.take (i + 1))[d]? = w[d]? :=
    fun d hd => List.getElem?_take_of_lt hd
  have h2 : ∀ (d : ℕ), d < i → (w.take i)[d]? = w[d]? :=
    fun d hd => List.getElem?_take_of_lt hd
  constructor
  · rintro ⟨hle, h⟩
    have hh := h t (by omega)
    rw [show i + 1 - (t + 1) + t = i by omega] at hh
    refine ⟨by omega, ⟨by omega, fun j hj => ?_⟩, ?_⟩
    · have hj' := h j (by omega)
      rw [show i + 1 - (t + 1) + j = i - t + j by omega] at hj'
      rw [h2 j (by omega), h2 (i - t + j) (by omega), ← h1 j (by omega),
        ← h1 (i - t + j) (by omega)]
      exact hj'
    · rw [← h1 t (by omega), ← h1 i (by omega)]
      exact hh
  · rintro ⟨hlt, ⟨hle, h⟩, hlast⟩
    refine ⟨by omega, fun j hj => ?_⟩
    rw [show i + 1 - (t + 1) + j = i - t + j by omega]
    rw [h1 j (by omega), h1 (i - t + j) (by omega)]
    by_cases hjt : j < t
    · rw [← h2 j (by omega), ← h2 (i - t + j) (by omega)]
      exact h j hjt
    · have hje : j = t := by omega
      rw [hje, show i - t + t = i by omega]
      exact hlast

/-! ## 3. The failure recurrence -/

/-- One step of the failure recurrence. If `k` is a border of `w.take i`,
every larger border of `w.take i` has a different letter at `i`, and the
walk has stopped (`k = 0` or the letters agree), then the longest border of
`w.take (i+1)` is `k+1` in the agreeing case and `0` otherwise. -/
theorem lb_succ {α : Type} [DecidableEq α] {i k : ℕ} {w : List α} (hi : i < w.length)
    (hk : k < i) (hb : IsBorder k (w.take i))
    (hmax : ∀ t, k < t → t ≤ i → IsBorder t (w.take i) → w[t]? ≠ w[i]?)
    (hexit : w[k]? = w[i]? ∨ k = 0) :
    lb (w.take (i + 1)) = k + (if w[k]? = w[i]? then 1 else 0) := by
  have hlen : (w.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
  have hne : w.take (i + 1) ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [hlen] at this
    simp at this
  have hub : lb (w.take (i + 1)) ≤ k + 1 := by
    have hlt := lb_lt hne
    rw [hlen] at hlt
    rcases Nat.eq_zero_or_pos (lb (w.take (i + 1))) with h0 | hpos
    · omega
    · obtain ⟨m, hm⟩ : ∃ m, lb (w.take (i + 1)) = m + 1 := ⟨lb (w.take (i + 1)) - 1, by omega⟩
      rw [hm] at hlt ⊢
      have hbord : IsBorder (m + 1) (w.take (i + 1)) := by
        rw [← hm]; exact lb_isBorder (w.take (i + 1))
      obtain ⟨-, hmb, hletter⟩ := (isBorder_succ hi).mp hbord
      have hmle : m ≤ k := by
        by_contra hc
        exact hmax m (by omega) (by omega) hmb hletter
      omega
  by_cases hletters : w[k]? = w[i]?
  · rw [ite_eq_left hletters]
    have hbord : IsBorder (k + 1) (w.take (i + 1)) :=
      (isBorder_succ hi).mpr ⟨by omega, hb, hletters⟩
    have := le_lb hbord (by rw [hlen]; omega)
    omega
  · rw [ite_eq_right hletters]
    have hk0 : k = 0 := by
      rcases hexit with h | h
      · exact absurd h hletters
      · exact h
    subst hk0
    have hub' : lb (w.take (i + 1)) ≤ 0 + 1 := by simpa using hub
    have hne1 : lb (w.take (i + 1)) ≠ 1 := by
      intro h1
      have hbord : IsBorder 1 (w.take (i + 1)) := by
        have := lb_isBorder (w.take (i + 1))
        rwa [h1] at this
      obtain ⟨-, -, hl⟩ := (isBorder_succ hi).mp hbord
      exact hletters hl
    omega

/-! ## 4. The decision agrees with primitivity -/

theorem ofFn_getElem? {α : Type} {L : ℕ} (g : Fin L → α) {i : ℕ} (hi : i < L) :
    (List.ofFn g)[i]? = some (g ⟨i, hi⟩) := by
  rw [List.getElem?_ofFn]
  simp [hi]

theorem ofFn_length {α : Type} {L : ℕ} (g : Fin L → α) : (List.ofFn g).length = L :=
  List.length_ofFn

/-- A `Fin L` word whose entries repeat with period `H` (dividing `L`) is a
repetition of a shorter circular word. -/
theorem hasPeriod_rep_g {α : Type} {L H : ℕ} (g : Fin L → α) (hH : 0 < H) (hHL : H ≤ L)
    (hdvd : H ∣ L) (hlt : H < L) (hper : (List.ofFn g).HasPeriod H) :
    ∃ (U : Fin H → α) (q : ℕ), 1 < q ∧ H * q = L ∧
      ∀ i : Fin L, g i = U ⟨i.val % H, Nat.mod_lt i.val hH⟩ := by
  have hmod := List.hasPeriod_iff_forall_getElem?_mod.mp hper
  have hq : H * (L / H) = L := Nat.mul_div_cancel' hdvd
  refine ⟨fun j => g ⟨j.val, j.isLt.trans_le hHL⟩, L / H, ?_, hq, ?_⟩
  · have : H * 1 < H * (L / H) := by rw [hq]; simpa using hlt
    exact (Nat.mul_lt_mul_left hH).mp this
  · intro i
    have h := hmod i.val (by simp)
    rw [ofFn_getElem? g i.isLt, ofFn_getElem? g ((Nat.mod_lt i.val hH).trans_le hHL)] at h
    exact Option.some.inj h

/-- The failure-function decision agrees with primitivity. -/
theorem isPrimitive_iff_lb {α : Type} [DecidableEq α] {L : ℕ} (hL : 0 < L) (g : Fin L → α) :
    PopulationReduction.IsPrimitive g ↔
      lb (List.ofFn g) = 0 ∨ L % (L - lb (List.ofFn g)) ≠ 0 := by
  have hlen : (List.ofFn g).length = L := List.length_ofFn
  have hble : lb (List.ofFn g) ≤ L - 1 := by
    have h := lb_le (List.ofFn g)
    rwa [hlen] at h
  have hperiod : ∀ {t : ℕ}, t ≤ L →
      (IsBorder t (List.ofFn g) ↔ (List.ofFn g).HasPeriod (L - t)) := by
    intro t ht
    have h := isBorder_iff_hasPeriod (w := List.ofFn g) (t := t) (by rwa [hlen])
    rwa [hlen] at h
  constructor
  · intro hprim
    by_contra hcon
    push Not at hcon
    obtain ⟨hb0, hmod0⟩ := hcon
    have hbpos : 0 < lb (List.ofFn g) := by omega
    have hp : 0 < L - lb (List.ofFn g) := by omega
    have hpL : L - lb (List.ofFn g) ≤ L := by omega
    have hper : (List.ofFn g).HasPeriod (L - lb (List.ofFn g)) :=
      (hperiod (by omega)).mp (lb_isBorder _)
    have hdvd : L - lb (List.ofFn g) ∣ L := Nat.dvd_of_mod_eq_zero hmod0
    have hlt : L - lb (List.ofFn g) < L := by omega
    obtain ⟨U, q, hq, hHq, hrep⟩ := hasPeriod_rep_g g hp hpL hdvd hlt hper
    exact hprim ⟨L - lb (List.ofFn g), hp, U, q, hq, hHq, hrep⟩
  · intro hdec hex
    obtain ⟨H, hH, U, q, hq, hHq, hrep⟩ := hex
    have hdvd : H ∣ L := ⟨q, hHq.symm⟩
    have hHL : H ≤ L := Nat.le_of_dvd (by omega) hdvd
    have hlt : H < L := by
      have h2 : H * 1 < H * q := Nat.mul_lt_mul_of_pos_left hq hH
      rwa [hHq, Nat.mul_one] at h2
    have hper : (List.ofFn g).HasPeriod H := by
      rw [List.hasPeriod_iff_forall_getElem?_mod]
      intro i hi
      have hiL : i < L := by simpa using hi
      rw [ofFn_getElem? g hiL, ofFn_getElem? g ((Nat.mod_lt i hH).trans_le hHL)]
      have h1 : g ⟨i, hiL⟩ = U ⟨i % H, Nat.mod_lt i hH⟩ := hrep ⟨i, hiL⟩
      have h3 : U ⟨i % H, Nat.mod_lt i hH⟩ = U ⟨(i % H) % H, Nat.mod_lt (i % H) hH⟩ :=
        congrArg U (Fin.ext (Nat.mod_mod i H).symm)
      have h4 : g ⟨i % H, (Nat.mod_lt i hH).trans_le hHL⟩ =
          U ⟨(i % H) % H, Nat.mod_lt (i % H) hH⟩ :=
        hrep ⟨i % H, (Nat.mod_lt i hH).trans_le hHL⟩
      rw [h1, h3, h4]
    -- the border of the complementary length
    have hbordH : IsBorder (L - H) (List.ofFn g) :=
      (hperiod (by omega)).mpr (by rwa [show L - (L - H) = H by omega])
    have hbge : L - H ≤ lb (List.ofFn g) := le_lb hbordH (by rw [List.length_ofFn]; omega)
    have hp_le_H : L - lb (List.ofFn g) ≤ H := by omega
    have hp_pos : 0 < L - lb (List.ofFn g) := by omega
    have hperP : (List.ofFn g).HasPeriod (L - lb (List.ofFn g)) :=
      (hperiod (by omega)).mp (lb_isBorder _)
    have hmin : ∀ q', 0 < q' → (List.ofFn g).HasPeriod q' →
        L - lb (List.ofFn g) ≤ q' := by
      intro q' hq'0 hq'
      rcases Nat.lt_or_ge q' L with hlt' | hge'
      · have hbord : IsBorder (L - q') (List.ofFn g) :=
          (hperiod (by omega)).mpr (by rwa [show L - (L - q') = q' by omega])
        have := le_lb hbord (by rw [List.length_ofFn]; omega)
        omega
      · omega
    have hFW : (L - lb (List.ofFn g)) + H - (L - lb (List.ofFn g)).gcd H ≤ (List.ofFn g).length := by
      rw [List.length_ofFn]
      have h2 : 2 * H ≤ L := by
        rw [← hHq, mul_comm 2 H]
        exact Nat.mul_le_mul_left H (by omega)
      have hgcd : 1 ≤ (L - lb (List.ofFn g)).gcd H := Nat.gcd_pos_of_pos_left H hp_pos
      omega
    have hgcdper := hperP.gcd hper hFW
    have hle_gcd := hmin _ (Nat.gcd_pos_of_pos_left H hp_pos) hgcdper
    have hgcd_eq : (L - lb (List.ofFn g)).gcd H = L - lb (List.ofFn g) := by
      have := Nat.gcd_le_left H hp_pos
      omega
    have hpdvdH : L - lb (List.ofFn g) ∣ H := hgcd_eq ▸ Nat.gcd_dvd_right _ _
    have hpdvdL : L - lb (List.ofFn g) ∣ L := hpdvdH.trans hdvd
    have hmodp : L % (L - lb (List.ofFn g)) = 0 := Nat.mod_eq_zero_of_dvd hpdvdL
    have hb0 : lb (List.ofFn g) ≠ 0 := by omega
    rcases hdec with h | h
    · exact hb0 h
    · exact h hmodp
