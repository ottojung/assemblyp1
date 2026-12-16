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
open AssemblyP1.CleanScoreWidth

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
    (hmax : ∀ t, k < t → t < i → IsBorder t (w.take i) → w[t]? ≠ w[i]?)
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

/-! ## 5. The fixed primitivity program -/

/-- Input: base address of the candidate word `g` (one letter word per cell). -/
def rG : Reg := 2
/-- Index `i` of the outer failure loop. -/
def rI : Reg := 3
/-- Border length `k` of the inner walk. -/
def rK : Reg := 4
/-- Base of the failure array (`gBase + L`). -/
def rF : Reg := 5
/-- Address `gBase + k`. -/
def rDk : Reg := 6
/-- Address `fBase + k`. -/
def rFk : Reg := 7
/-- The letter `g i`. -/
def rA : Reg := 8
/-- The letter `g k`. -/
def rB : Reg := 9
/-- Constant one. -/
def rOne : Reg := 10
/-- Scratch. -/
def rTmp : Reg := 11
/-- Scratch. -/
def rTmp2 : Reg := 12
/-- Output: the decision bit. -/
def rOK : Reg := 13
/-- Remaining outer iterations (`L - i`). -/
def rRem : Reg := 14
/-- Address `gBase + i`. -/
def rDi : Reg := 15
/-- The complementary length `L - b`. -/
def rP : Reg := 16
/-- Address `fBase + i`. -/
def rFi : Reg := 17
/-- Inner-loop control: `1` while the walk continues. -/
def rCont : Reg := 18
/-- Constant zero. -/
def rZero : Reg := 19

attribute [local simp] rG rI rK rF rDk rFk rA rB rOne rTmp rTmp2 rOK rRem rDi rP rFi
  rCont rZero rL

/-- Setup: constants, `i = 1`, `k = 0`, `fBase = gBase + L`, `f[0] = 0`,
`rem = L - 1`. -/
def primSetup : List Instr :=
  [.imm rOne 1, .imm rZero 0, .imm rI 1, .imm rK 0,
   .bin .add rF rG rL, .store rF rZero, .bin .sub rRem rL rOne]

/-- Outer body, before the walk: load the two letters and the walk control. -/
def primPre : List Instr :=
  [.bin .add rTmp rG rI, .load rA rTmp,
   .bin .add rDk rG rK, .load rB rDk,
   .bin .lt rTmp2 rZero rK, .bin .eq rTmp rA rB,
   .bin .sub rTmp rOne rTmp, .bin .mul rCont rTmp2 rTmp]

/-- One step of the border walk: `k := f[k-1]`, reload `g k`, recompute the
control. -/
def primInner : List Instr :=
  [.bin .add rFk rF rK, .bin .sub rFk rFk rOne, .load rK rFk,
   .bin .add rDk rG rK, .load rB rDk,
   .bin .lt rTmp2 rZero rK, .bin .eq rTmp rA rB,
   .bin .sub rTmp rOne rTmp, .bin .mul rCont rTmp2 rTmp]

/-- Outer body, after the walk: `k := k + (g k = g i)`, `f[i] := k`, advance. -/
def primPost : List Instr :=
  [.bin .eq rTmp rA rB, .bin .add rK rK rTmp, .bin .add rFi rF rI,
   .store rFi rK, .bin .add rI rI rOne, .bin .sub rRem rRem rOne]

/-- The border walk (runs while the control flag is nonzero). -/
def primInnerCode : Code := .loop rCont (block primInner)

/-- One outer iteration. -/
def primOuterBody : Code :=
  .seq (block primPre) (.seq primInnerCode (block primPost))

/-- The outer loop over `i = 1, ..., L-1`. -/
def primOuterCode : Code := .loop rRem primOuterBody

/-- Final decision: `b = f[L-1]`, `p = L - b`,
`ok = (b = 0) + (L % p != 0)`. -/
def primFinal : List Instr :=
  [.bin .add rFi rF rL, .bin .sub rFi rFi rOne, .load rB rFi,
   .bin .sub rP rL rB, .bin .mod rTmp rL rP, .bin .eq rTmp rTmp rZero,
   .bin .sub rTmp rOne rTmp, .bin .eq rTmp2 rB rZero, .bin .add rOK rTmp rTmp2]

/-- The fixed primitivity program. -/
def primCode : Code := .seq (block primSetup) (.seq primOuterCode (block primFinal))

theorem primSetup_length : primSetup.length = 7 := rfl
theorem primPre_length : primPre.length = 8 := rfl
theorem primInner_length : primInner.length = 9 := rfl
theorem primPost_length : primPost.length = 6 := rfl
theorem primFinal_length : primFinal.length = 9 := rfl

/-! ## 6. Memory regions and letters -/

/-- The candidate word `g` occupies `L` consecutive cells from `gBase`. -/
def GMem {w L : ℕ} (s : State w) (gBase : ℕ) (g : DNARead L) : Prop :=
  ∀ j : Fin L, s.mem (encode w (gBase + j.val)) = encode w (g j).val

/-- The failure array at `fBase`: entries `j < i` equal the longest border of
the prefix of length `j+1`. -/
def FMem {w L : ℕ} (s : State w) (fBase i : ℕ) (g : DNARead L) : Prop :=
  ∀ j, j < i → s.mem (encode w (fBase + j)) = encode w (lb ((List.ofFn g).take (j + 1)))

/-- The letter of `g` at position `t` as a word (`0` outside the range). -/
def letter {L : ℕ} (g : DNARead L) (t : ℕ) : ℕ := ((List.ofFn g)[t]?).getD 0

theorem letter_eq {L : ℕ} (g : DNARead L) {t : ℕ} (ht : t < L) :
    letter g t = (g ⟨t, ht⟩).val := by
  simp [letter, ofFn_getElem? g ht]

theorem letter_lt {L : ℕ} (g : DNARead L) (t : ℕ) : letter g t < 4 := by
  by_cases ht : t < L
  · rw [letter_eq g ht]; exact (g ⟨t, ht⟩).isLt
  · have h : (List.ofFn g)[t]? = none := by
      rw [List.getElem?_eq_none_iff, List.length_ofFn]
      omega
    simp [letter, h]

theorem ofFn_getElem?_letter {L : ℕ} (g : DNARead L) {t : ℕ} (ht : t < L) :
    (List.ofFn g)[t]? = some (g ⟨t, ht⟩) := ofFn_getElem? g ht

theorem gMem_letter {w L : ℕ} {s : State w} {gBase : ℕ} {g : DNARead L}
    (h : GMem s gBase g) (j : Fin L) :
    s.mem (encode w (gBase + j.val)) = encode w (letter g j.val) := by
  rw [h j, letter_eq g j.isLt]

/-- Disjointness of the two regions: `g` lives below `gBase + L`, the failure
array at `gBase + L` and above. -/
theorem gaddr_ne_faddr {w L : ℕ} (gBase j t : ℕ) (hj : j < L)
    (h : gBase + L + t < 2 ^ w) :
    encode w (gBase + j) ≠ encode w (gBase + L + t) := by
  apply encode_ne
  · omega
  · omega
  · omega

/-! ## 7. Straight-line stepping -/

/-- The state after the first `k+1` instructions of a block, from the state
after the first `k`. -/
theorem execBlock_succ {w : ℕ} (is : List Instr) (s : State w) (k : ℕ) (hk : k < is.length) :
    execBlock (is.take (k + 1)) s =
      (is.get ⟨k, hk⟩).exec (execBlock (is.take k) s) := by
  show execBlock (is.take (k + 1)) s = _
  rw [List.take_add_one]
  simp only [execBlock, List.foldl_append]
  rw [List.getElem?_eq_getElem hk, List.get_eq_getElem]
  rfl

theorem bin_mod_val {w : ℕ} (s : State w) (d a b : Reg) (x y : ℕ)
    (ha : regVal s a = x) (hb : regVal s b = y) :
    regVal ((Instr.bin .mod d a b).exec s) d = x % y := by
  have h1 : regVal ((Instr.bin .mod d a b).exec s) d = (Bin.mod.eval (s.get a) (s.get b)).val :=
    at_put_same s d _
  rw [h1]
  show (CleanRAMArithmetic.mod (s.get a) (s.get b)).val = _
  rw [mod_exact]
  change regVal s a % regVal s b = _
  rw [ha, hb]

/-! ## 8. The setup block -/

/-- A register value carries across a span of instructions none of which
writes the register. -/
theorem regVal_carry {w : ℕ} (is : List Instr) (s : State w) {r : Reg} {j k x : ℕ}
    (hjk : j ≤ k) (h : regVal (execBlock (is.take j) s) r = x)
    (hpres : ((is.take k).drop j).all (fun i => decide (preservesInstr r i)) = true) :
    regVal (execBlock (is.take k) s) r = x := by
  rw [← execBlock_take_drop (is.take k) j s, List.take_take, min_eq_left hjk]
  exact (regVal_execBlock_of_preserves _ _ _ (preserves_of_all hpres)).trans h

theorem primSetup_runs {w L : ℕ} (s : State w) (g : DNARead L) (gBase : ℕ)
    (hL : regVal s rL = L) (hG : regVal s rG = gBase) (hL2 : 2 ≤ L)
    (hGw : gBase + 2 * L < 2 ^ w) (hGmem : GMem s gBase g) :
    ∃ t, Runs (block primSetup) s t 15 ∧
      regVal t rOne = 1 ∧ regVal t rZero = 0 ∧ regVal t rI = 1 ∧
      regVal t rK = 0 ∧ regVal t rF = gBase + L ∧ regVal t rRem = L - 1 ∧
      t.mem (encode w (gBase + L)) = encode w 0 ∧ GMem t gBase g := by
  have hlen : primSetup.length = 7 := primSetup_length
  have hone : 1 < 2 ^ w := by omega
  have hG4 : regVal (execBlock (primSetup.take 4) s) rG = gBase :=
    (regVal_execBlock_of_preserves _ _ _ (preserves_of_all (by decide))).trans hG
  have hL4 : regVal (execBlock (primSetup.take 4) s) rL = L :=
    (regVal_execBlock_of_preserves _ _ _ (preserves_of_all (by decide))).trans hL
  have vOne : regVal (execBlock (primSetup.take 1) s) rOne = 1 := by
    rw [execBlock_succ primSetup s 0 (by rw [hlen]; norm_num)]
    exact imm_val s rOne 1 (by omega)
  have vZero : regVal (execBlock (primSetup.take 2) s) rZero = 0 := by
    rw [execBlock_succ primSetup s 1 (by rw [hlen]; norm_num)]
    exact imm_val _ rZero 0 (by omega)
  have vI : regVal (execBlock (primSetup.take 3) s) rI = 1 := by
    rw [execBlock_succ primSetup s 2 (by rw [hlen]; norm_num)]
    exact imm_val _ rI 1 (by omega)
  have vK : regVal (execBlock (primSetup.take 4) s) rK = 0 := by
    rw [execBlock_succ primSetup s 3 (by rw [hlen]; norm_num)]
    exact imm_val _ rK 0 (by omega)
  have vF : regVal (execBlock (primSetup.take 5) s) rF = gBase + L := by
    rw [execBlock_succ primSetup s 4 (by rw [hlen]; norm_num)]
    exact bin_add_val _ rF rG rL gBase L hG4 hL4 (by omega)
  have vZero5 : regVal (execBlock (primSetup.take 5) s) rZero = 0 :=
    regVal_carry primSetup s (j := 2) (k := 5) (by norm_num) vZero (by decide)
  have vMem : (execBlock (primSetup.take 6) s).mem (encode w (gBase + L)) = encode w 0 := by
    rw [execBlock_succ primSetup s 5 (by rw [hlen]; norm_num)]
    change ((execBlock (primSetup.take 5) s).write
      ((execBlock (primSetup.take 5) s).get rF)
      ((execBlock (primSetup.take 5) s).get rZero)).mem (encode w (gBase + L)) = encode w 0
    have hF5 : (execBlock (primSetup.take 5) s).get rF = encode w (gBase + L) :=
      get_of_regVal _ _ (gBase + L) vF (by omega)
    rw [hF5, mem_write_same]
    exact get_of_regVal _ _ 0 vZero5 (by positivity)
  have hL6 : regVal (execBlock (primSetup.take 6) s) rL = L :=
    (regVal_execBlock_of_preserves _ _ _ (preserves_of_all (by decide))).trans hL
  have vOne6 : regVal (execBlock (primSetup.take 6) s) rOne = 1 :=
    regVal_carry primSetup s (j := 1) (k := 6) (by norm_num) vOne (by decide)
  have vRem : regVal (execBlock (primSetup.take 7) s) rRem = L - 1 := by
    rw [execBlock_succ primSetup s 6 (by rw [hlen]; norm_num)]
    exact bin_sub_val _ rRem rL rOne L 1 hL6 vOne6
  refine ⟨execBlock (primSetup.take 7) s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : Runs (block primSetup) s (execBlock primSetup s) (2 * primSetup.length + 1) :=
      block_runs _ _
    rw [hlen] at h
    rwa [show primSetup.take 7 = primSetup from List.take_of_length_le (by rw [hlen])]
  · exact regVal_carry primSetup s (j := 1) (k := 7) (by norm_num) vOne (by decide)
  · exact regVal_carry primSetup s (j := 2) (k := 7) (by norm_num) vZero (by decide)
  · exact regVal_carry primSetup s (j := 3) (k := 7) (by norm_num) vI (by decide)
  · exact regVal_carry primSetup s (j := 4) (k := 7) (by norm_num) vK (by decide)
  · exact regVal_carry primSetup s (j := 5) (k := 7) (by norm_num) vF (by decide)
  · exact vRem
  · rw [← execBlock_take_drop (primSetup.take 7) 6 s, List.take_take,
      min_eq_left (by norm_num : 6 ≤ 7)]
    rw [mem_execBlock_of_all _ _ (by decide)]
    exact vMem

  · intro j
    rw [show (execBlock (primSetup.take 7) s).mem (encode w (gBase + j.val)) =
        (execBlock (primSetup.take 6) s).mem (encode w (gBase + j.val)) from by
      rw [← execBlock_take_drop (primSetup.take 7) 6 s, List.take_take,
        min_eq_left (by norm_num : 6 ≤ 7)]
      exact congrFun (mem_execBlock_of_all _ _ (by decide)) _]
    rw [show (execBlock (primSetup.take 6) s).mem (encode w (gBase + j.val)) =
        ((execBlock (primSetup.take 5) s).write (encode w (gBase + L)) (encode w 0)).mem
          (encode w (gBase + j.val)) from by
      rw [show execBlock (primSetup.take 6) s =
        (Instr.store rF rZero).exec (execBlock (primSetup.take 5) s) from rfl]
      change ((execBlock (primSetup.take 5) s).write
        ((execBlock (primSetup.take 5) s).get rF)
        ((execBlock (primSetup.take 5) s).get rZero)).mem (encode w (gBase + j.val)) = _
      rw [show (execBlock (primSetup.take 5) s).get rF = encode w (gBase + L) from
          get_of_regVal _ _ _ vF (by omega),
        show (execBlock (primSetup.take 5) s).get rZero = encode w 0 from
          get_of_regVal _ _ _ vZero5 (by positivity)]]
    rw [mem_write_other _ _ _ _ (by
      apply encode_ne
      · omega
      · omega
      · omega)]
    rw [show (execBlock (primSetup.take 5) s).mem = s.mem from mem_execBlock_of_all _ _ (by decide)]
    exact hGmem j

/-! ## 9. Loop invariants -/

/-- The state at the top of an outer iteration `i`: constants, the index, the
current border `k`, the remaining count, and both memory regions. -/
structure PrimInv {w : ℕ} (L : ℕ) (s : State w) (g : DNARead L) (gBase i : ℕ) : Prop where
  hL : regVal s rL = L
  hG : regVal s rG = gBase
  hOne : regVal s rOne = 1
  hZero : regVal s rZero = 0
  hF : regVal s rF = gBase + L
  hI : regVal s rI = i
  hK : regVal s rK = lb ((List.ofFn g).take i)
  hRem : regVal s rRem = L - i
  hGmem : GMem s gBase g
  hFmem : FMem s (gBase + L) i g

/-- The state at the top of a walk iteration: `k < i` is a border of the prefix
of length `i`, every larger border has a different letter at `i`, and the
control flag says whether the walk continues. -/
structure WalkInv {w : ℕ} (L : ℕ) (s : State w) (g : DNARead L) (gBase i k : ℕ) : Prop where
  hL : regVal s rL = L
  hG : regVal s rG = gBase
  hOne : regVal s rOne = 1
  hZero : regVal s rZero = 0
  hF : regVal s rF = gBase + L
  hGmem : GMem s gBase g
  hFmem : FMem s (gBase + L) i g
  hI : regVal s rI = i
  hK : regVal s rK = k
  hRem : regVal s rRem = L - i
  hKlt : k < i
  hKbord : IsBorder k ((List.ofFn g).take i)
  hKmax : ∀ t, k < t → t < i → IsBorder t ((List.ofFn g).take i) → letter g t ≠ letter g i
  hA : regVal s rA = letter g i
  hB : regVal s rB = letter g k
  hCont : regVal s rCont = if 0 < k ∧ letter g k ≠ letter g i then 1 else 0

/-- The state at the end of the walk: `k` is the largest border of the prefix
of length `i` with `g k = g i`, or `0` if there is none, and the control flag
is zero. -/
structure WalkExit {w : ℕ} (L : ℕ) (s : State w) (g : DNARead L) (gBase i k : ℕ) : Prop where
  hL : regVal s rL = L
  hG : regVal s rG = gBase
  hOne : regVal s rOne = 1
  hZero : regVal s rZero = 0
  hF : regVal s rF = gBase + L
  hGmem : GMem s gBase g
  hFmem : FMem s (gBase + L) i g
  hI : regVal s rI = i
  hK : regVal s rK = k
  hRem : regVal s rRem = L - i
  hKle : k < i
  hKbord : IsBorder k ((List.ofFn g).take i)
  hKmax : ∀ t, k < t → t < i → IsBorder t ((List.ofFn g).take i) → letter g t ≠ letter g i
  hA : regVal s rA = letter g i
  hB : regVal s rB = letter g k
  hCont : regVal s rCont = 0
  hExit : 0 < k → letter g k = letter g i

/-! ## 10. The pre block -/

theorem primPre_runs {w L : ℕ} (s : State w) (g : DNARead L) (gBase i k : ℕ)
    (hi : i < L) (hk : k < i)
    (hL : regVal s rL = L) (hG : regVal s rG = gBase)
    (hOne : regVal s rOne = 1) (hZero : regVal s rZero = 0)
    (hI : regVal s rI = i) (hK : regVal s rK = k) (hF : regVal s rF = gBase + L)
    (hRem : regVal s rRem = L - i)
    (hGmem : GMem s gBase g)
    (hGw : gBase + 2 * L < 2 ^ w) (hLw : L < 2 ^ w) (hL2 : 2 ≤ L) :
    ∃ t, Runs (block primPre) s t 17 ∧
      regVal t rA = letter g i ∧ regVal t rB = letter g k ∧
      regVal t rCont = (if 0 < k ∧ letter g k ≠ letter g i then 1 else 0) ∧
      regVal t rI = i ∧ regVal t rK = k ∧ regVal t rL = L ∧ regVal t rG = gBase ∧
      regVal t rOne = 1 ∧ regVal t rZero = 0 ∧
      regVal t rF = gBase + L ∧ regVal t rRem = L - i ∧ t.mem = s.mem := by
  have hlen : primPre.length = 8 := primPre_length
  have hone : 1 < 2 ^ w := by omega
  have hli : letter g i < 2 ^ w := by have := letter_lt g i; omega
  have hlk : letter g k < 2 ^ w := by have := letter_lt g k; omega
  have hki : k < L := by omega
  have hGi : gBase + i < 2 ^ w := by omega
  have hGk : gBase + k < 2 ^ w := by omega
  have mem1 : (execBlock (primPre.take 1) s).mem = s.mem := mem_execBlock_of_all _ _ (by decide)
  have mem3 : (execBlock (primPre.take 3) s).mem = s.mem := mem_execBlock_of_all _ _ (by decide)
  have v0 : regVal (execBlock (primPre.take 1) s) rTmp = gBase + i := by
    rw [execBlock_succ primPre s 0 (by rw [hlen]; norm_num)]
    exact bin_add_val s rTmp rG rI gBase i hG hI (by omega)
  have v1 : regVal (execBlock (primPre.take 2) s) rA = letter g i := by
    rw [execBlock_succ primPre s 1 (by rw [hlen]; norm_num)]
    have htmp : regVal (execBlock (primPre.take 1) s) rTmp = gBase + i := v0
    refine load_val _ rA rTmp (gBase + i) (letter g i) htmp ?_ hli
    rw [mem1]
    exact gMem_letter hGmem ⟨i, hi⟩
  have v2 : regVal (execBlock (primPre.take 3) s) rDk = gBase + k := by
    have hG2 : regVal (execBlock (primPre.take 2) s) rG = gBase :=
      (regVal_execBlock_of_preserves _ _ _ (preserves_of_all (by decide))).trans hG
    have hK2 : regVal (execBlock (primPre.take 2) s) rK = k :=
      (regVal_execBlock_of_preserves _ _ _ (preserves_of_all (by decide))).trans hK
    rw [execBlock_succ primPre s 2 (by rw [hlen]; norm_num)]
    exact bin_add_val _ rDk rG rK gBase k hG2 hK2 (by omega)
  have v3 : regVal (execBlock (primPre.take 4) s) rB = letter g k := by
    rw [execBlock_succ primPre s 3 (by rw [hlen]; norm_num)]
    have hdk : regVal (execBlock (primPre.take 3) s) rDk = gBase + k := v2
    refine load_val _ rB rDk (gBase + k) (letter g k) hdk ?_ hlk
    rw [mem3]
    exact gMem_letter hGmem ⟨k, hki⟩
  have v4 : regVal (execBlock (primPre.take 5) s) rTmp2 = (if 0 < k then 1 else 0) := by
    have hK4 : regVal (execBlock (primPre.take 4) s) rK = k :=
      (regVal_execBlock_of_preserves _ _ _ (preserves_of_all (by decide))).trans hK
    have hZ4 : regVal (execBlock (primPre.take 4) s) rZero = 0 :=
      (regVal_execBlock_of_preserves _ _ _ (preserves_of_all (by decide))).trans hZero
    rw [execBlock_succ primPre s 4 (by rw [hlen]; norm_num)]
    show regVal ((Instr.bin .lt rTmp2 rZero rK).exec (execBlock (primPre.take 4) s)) rTmp2 =
      (if 0 < k then 1 else 0)
    rw [bin_lt_val _ rTmp2 rZero rK 0 k hZ4 hK4 hone]
  have v5 : regVal (execBlock (primPre.take 6) s) rTmp =
      (if letter g i = letter g k then 1 else 0) := by
    have hA5 : regVal (execBlock (primPre.take 5) s) rA = letter g i :=
      regVal_carry primPre s (j := 2) (k := 5) (by norm_num) v1 (by decide)
    have hB5 : regVal (execBlock (primPre.take 5) s) rB = letter g k :=
      regVal_carry primPre s (j := 4) (k := 5) (by norm_num) v3 (by decide)
    rw [execBlock_succ primPre s 5 (by rw [hlen]; norm_num)]
    exact bin_eq_val _ rTmp rA rB (letter g i) (letter g k) hA5 hB5 hone
  have v6 : regVal (execBlock (primPre.take 7) s) rTmp =
      (if letter g i = letter g k then 0 else 1) := by
    have hT5 : regVal (execBlock (primPre.take 6) s) rTmp =
        (if letter g i = letter g k then 1 else 0) := v5
    have hO6 : regVal (execBlock (primPre.take 6) s) rOne = 1 :=
      (regVal_execBlock_of_preserves _ _ _ (preserves_of_all (by decide))).trans hOne
    rw [execBlock_succ primPre s 6 (by rw [hlen]; norm_num)]
    show regVal ((Instr.bin .sub rTmp rOne rTmp).exec (execBlock (primPre.take 6) s)) rTmp =
      (if letter g i = letter g k then 0 else 1)
    rw [bin_sub_val _ rTmp rOne rTmp 1 _ hO6 hT5]
    split_ifs <;> omega
  have v7 : regVal (execBlock (primPre.take 8) s) rCont =
      (if 0 < k ∧ letter g k ≠ letter g i then 1 else 0) := by
    have hT26 : regVal (execBlock (primPre.take 7) s) rTmp2 = (if 0 < k then 1 else 0) :=
      regVal_carry primPre s (j := 5) (k := 7) (by norm_num) v4 (by decide)
    have hT7 := v6
    rw [execBlock_succ primPre s 7 (by rw [hlen]; norm_num)]
    show regVal ((Instr.bin .mul rCont rTmp2 rTmp).exec (execBlock (primPre.take 7) s)) rCont =
      (if 0 < k ∧ letter g k ≠ letter g i then 1 else 0)
    rw [bin_mul_val _ rCont rTmp2 rTmp _ _ hT26 hT7 (by split_ifs <;> omega)]
    split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; omega)
  refine ⟨execBlock (primPre.take 8) s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : Runs (block primPre) s (execBlock primPre s) (2 * primPre.length + 1) := block_runs _ _
    rw [hlen] at h
    rwa [show primPre.take 8 = primPre from List.take_of_length_le (by rw [hlen])]
  · exact regVal_carry primPre s (j := 2) (k := 8) (by norm_num) v1 (by decide)
  · exact regVal_carry primPre s (j := 4) (k := 8) (by norm_num) v3 (by decide)
  · exact v7
  · exact regVal_carry primPre s (j := 0) (k := 8) (by norm_num) hI (by decide)
  · exact regVal_carry primPre s (j := 0) (k := 8) (by norm_num) hK (by decide)
  · exact regVal_carry primPre s (j := 0) (k := 8) (by norm_num) hL (by decide)
  · exact regVal_carry primPre s (j := 0) (k := 8) (by norm_num) hG (by decide)
  · exact regVal_carry primPre s (j := 0) (k := 8) (by norm_num) hOne (by decide)
  · exact regVal_carry primPre s (j := 0) (k := 8) (by norm_num) hZero (by decide)
  · exact regVal_carry primPre s (j := 0) (k := 8) (by norm_num) hF (by decide)
  · exact ⟨regVal_carry primPre s (j := 0) (k := 8) (by norm_num) hRem (by decide),
      mem_execBlock_of_all _ _ (by decide)⟩

/-! ## 11. One walk step -/

theorem primInner_runs {w L : ℕ} (s : State w) (g : DNARead L) (gBase i k : ℕ)
    (hi : i < L) (hWalk : WalkInv L s g gBase i k)
    (hCont1 : regVal s rCont = 1)
    (hGw : gBase + 2 * L < 2 ^ w) (hLw : L < 2 ^ w) (hL2 : 2 ≤ L) :
    ∃ t, Runs (block primInner) s t 19 ∧
      WalkInv L t g gBase i (lb ((List.ofFn g).take k)) := by
  obtain ⟨hL, hG, hOne, hZero, hF, hGmem, hFmem, hI, hK, hRem, hKlt, hKbord, hKmax,
    hA, hB, hCont⟩ := hWalk
  have hlen : primInner.length = 9 := primInner_length
  have hone : 1 < 2 ^ w := by omega
  have hkpos : 0 < k := by
    by_contra hc
    have h0 : k = 0 := by omega
    have hc0 : regVal s rCont = 0 := by rw [hCont, h0]; simp
    omega
  have hkL : k < L := by omega
  set k' := lb ((List.ofFn g).take k) with hk'def
  have hk'lt : k' < k := by
    rw [hk'def]
    have hne : (List.ofFn g).take k ≠ [] := by
      intro h
      have hlen0 := congrArg List.length h
      simp only [List.length_take, List.length_ofFn, List.length_nil] at hlen0
      omega
    have hlt := lb_lt hne
    rw [List.length_take, List.length_ofFn, min_eq_left (le_of_lt hkL)] at hlt
    exact hlt
  have hk'i : k' < i := by omega
  have hk'L : k' < L := by omega
  have hmem : (execBlock (primInner.take 9) s).mem = s.mem := mem_execBlock_of_all _ _ (by decide)
  have hmem4 : (execBlock (primInner.take 4) s).mem = s.mem := mem_execBlock_of_all _ _ (by decide)
  have hmem2 : (execBlock (primInner.take 2) s).mem = s.mem := mem_execBlock_of_all _ _ (by decide)
  have v0 : regVal (execBlock (primInner.take 1) s) rFk = gBase + L + k := by
    rw [show execBlock (primInner.take 1) s =
      (Instr.bin .add rFk rF rK).exec (execBlock (primInner.take 0) s) from rfl]
    exact bin_add_val _ rFk rF rK (gBase + L) k hF hK (by omega)
  have v1 : regVal (execBlock (primInner.take 2) s) rFk = gBase + L + (k - 1) := by
    rw [show execBlock (primInner.take 2) s =
      (Instr.bin .sub rFk rFk rOne).exec (execBlock (primInner.take 1) s) from rfl]
    have h := bin_sub_val (s := execBlock (primInner.take 1) s) rFk rFk rOne (gBase + L + k) 1 v0 hOne
    rwa [show gBase + L + k - 1 = gBase + L + (k - 1) by omega] at h
  have v2 : regVal (execBlock (primInner.take 3) s) rK = k' := by
    rw [show execBlock (primInner.take 3) s =
      (Instr.load rK rFk).exec (execBlock (primInner.take 2) s) from rfl]
    refine load_val _ rK rFk (gBase + L + (k - 1)) k' v1 ?_ (by omega)
    rw [mem_execBlock_of_all _ _ (by decide)]
    have hfmem : s.mem (encode w (gBase + L + (k - 1))) = encode w (lb ((List.ofFn g).take k)) := by
      have h1 := hFmem (k - 1) (by omega)
      rwa [show k - 1 + 1 = k by omega] at h1
    rw [hfmem, hk'def]
  have v3 : regVal (execBlock (primInner.take 4) s) rDk = gBase + k' := by
    rw [show execBlock (primInner.take 4) s =
      (Instr.bin .add rDk rG rK).exec (execBlock (primInner.take 3) s) from rfl]
    have hG3 : regVal (execBlock (primInner.take 3) s) rG = gBase :=
      regVal_carry primInner s (j := 0) (k := 3) (by norm_num) hG (by decide)
    exact bin_add_val _ rDk rG rK gBase k' hG3 v2 (by omega)
  have v4 : regVal (execBlock (primInner.take 5) s) rB = letter g k' := by
    rw [show execBlock (primInner.take 5) s =
      (Instr.load rB rDk).exec (execBlock (primInner.take 4) s) from rfl]
    refine load_val _ rB rDk (gBase + k') (letter g k') v3 ?_ (by have := letter_lt g k'; omega)
    rw [mem_execBlock_of_all _ _ (by decide)]
    exact gMem_letter hGmem ⟨k', hk'L⟩
  have v5 : regVal (execBlock (primInner.take 6) s) rTmp2 = (if 0 < k' then 1 else 0) := by
    rw [show execBlock (primInner.take 6) s =
      (Instr.bin .lt rTmp2 rZero rK).exec (execBlock (primInner.take 5) s) from rfl]
    have hK5 : regVal (execBlock (primInner.take 5) s) rK = k' :=
      regVal_carry primInner s (j := 3) (k := 5) (by norm_num) v2 (by decide)
    have hZ5 : regVal (execBlock (primInner.take 5) s) rZero = 0 :=
      regVal_carry primInner s (j := 0) (k := 5) (by norm_num) hZero (by decide)
    exact bin_lt_val _ rTmp2 rZero rK 0 k' hZ5 hK5 hone
  have v6 : regVal (execBlock (primInner.take 7) s) rTmp =
      (if letter g i = letter g k' then 1 else 0) := by
    rw [show execBlock (primInner.take 7) s =
      (Instr.bin .eq rTmp rA rB).exec (execBlock (primInner.take 6) s) from rfl]
    have hA6 : regVal (execBlock (primInner.take 6) s) rA = letter g i :=
      regVal_carry primInner s (j := 0) (k := 6) (by norm_num) hA (by decide)
    have hB6 : regVal (execBlock (primInner.take 6) s) rB = letter g k' :=
      regVal_carry primInner s (j := 5) (k := 6) (by norm_num) v4 (by decide)
    exact bin_eq_val _ rTmp rA rB (letter g i) (letter g k') hA6 hB6 hone
  have v7 : regVal (execBlock (primInner.take 8) s) rTmp =
      (if letter g i = letter g k' then 0 else 1) := by
    rw [show execBlock (primInner.take 8) s =
      (Instr.bin .sub rTmp rOne rTmp).exec (execBlock (primInner.take 7) s) from rfl]
    have hO7 : regVal (execBlock (primInner.take 7) s) rOne = 1 :=
      regVal_carry primInner s (j := 0) (k := 7) (by norm_num) hOne (by decide)
    rw [bin_sub_val _ rTmp rOne rTmp 1 _ hO7 v6]
    split_ifs <;> omega
  have v8 : regVal (execBlock (primInner.take 9) s) rCont =
      (if 0 < k' ∧ letter g k' ≠ letter g i then 1 else 0) := by
    rw [show execBlock (primInner.take 9) s =
      (Instr.bin .mul rCont rTmp2 rTmp).exec (execBlock (primInner.take 8) s) from rfl]
    have hT28 : regVal (execBlock (primInner.take 8) s) rTmp2 = (if 0 < k' then 1 else 0) :=
      regVal_carry primInner s (j := 6) (k := 8) (by norm_num) v5 (by decide)
    rw [bin_mul_val _ rCont rTmp2 rTmp _ _ hT28 v7 (by split_ifs <;> omega)]
    split_ifs <;> omega
  have hk'le : k' ≤ k := le_of_lt hk'lt
  have hbord : IsBorder k' ((List.ofFn g).take i) := by
    rw [isBorder_take hKbord hk'le, List.take_take, min_eq_left (le_of_lt hKlt), hk'def]
    exact lb_isBorder _
  have hmax : ∀ t, k' < t → t < i → IsBorder t ((List.ofFn g).take i) → letter g t ≠ letter g i := by
    intro t hk't hti htb
    rcases lt_trichotomy t k with hlt | heq | hgt
    · exfalso
      have htbk : IsBorder t ((List.ofFn g).take k) := by
        have h := (isBorder_take hKbord (le_of_lt hlt)).mp htb
        rwa [List.take_take, min_eq_left (le_of_lt hKlt)] at h
      have := le_lb htbk (by rw [List.length_take, List.length_ofFn, min_eq_left (le_of_lt hkL)]; omega)
      omega
    · have hck : letter g k ≠ letter g i := by
        have hc : (if 0 < k ∧ letter g k ≠ letter g i then 1 else 0) = 1 := hCont.symm.trans hCont1
        by_contra hcon
        rw [ite_eq_right (by tauto : ¬ (0 < k ∧ letter g k ≠ letter g i))] at hc
        exact absurd hc (by norm_num)
      rw [heq]
      exact hck
    · exact hKmax t hgt hti htb
  refine ⟨execBlock (primInner.take 9) s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : Runs (block primInner) s (execBlock primInner s) (2 * primInner.length + 1) :=
      block_runs _ _
    rw [hlen] at h
    rwa [show primInner.take 9 = primInner from List.take_of_length_le (by rw [hlen])]
  · exact regVal_carry primInner s (j := 0) (k := 9) (by norm_num) hL (by decide)
  · exact regVal_carry primInner s (j := 0) (k := 9) (by norm_num) hG (by decide)
  · exact regVal_carry primInner s (j := 0) (k := 9) (by norm_num) hOne (by decide)
  · exact regVal_carry primInner s (j := 0) (k := 9) (by norm_num) hZero (by decide)
  · exact regVal_carry primInner s (j := 0) (k := 9) (by norm_num) hF (by decide)
  · intro j
    rw [hmem]
    exact hGmem j
  · intro j hj
    rw [hmem]
    exact hFmem j hj
  · exact regVal_carry primInner s (j := 0) (k := 9) (by norm_num) hI (by decide)
  · exact v2
  · exact regVal_carry primInner s (j := 0) (k := 9) (by norm_num) hRem (by decide)
  · exact hk'i
  · exact hbord
  · exact hmax
  · exact regVal_carry primInner s (j := 0) (k := 9) (by norm_num) hA (by decide)
  · exact v4
  · exact v8

/-! ## 12. The walk loop -/

/-- Every walk iteration strictly decreases `k`, so the whole walk costs at
most `20` per unit of decrease and ends with the exit invariant. -/
theorem primInnerLoop_runs {w L : ℕ} (s : State w) (g : DNARead L) (gBase i k : ℕ)
    (hi : i < L) (hWalk : WalkInv L s g gBase i k)
    (hGw : gBase + 2 * L < 2 ^ w) (hLw : L < 2 ^ w) (hL2 : 2 ≤ L) :
    ∃ t m K, Runs primInnerCode s t K ∧ K + 20 * m ≤ 20 * k + 1 ∧ m ≤ k ∧
      WalkExit L t g gBase i m := by
  have aux : ∀ k (s : State w), WalkInv L s g gBase i k →
      ∃ t m K, Runs primInnerCode s t K ∧ K + 20 * m ≤ 20 * k + 1 ∧ m ≤ k ∧
        WalkExit L t g gBase i m := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro s hWalk
      by_cases hc : regVal s rCont = 0
      · have h0 : (s.get rCont).val = 0 := hc
        have hexit : 0 < k → letter g k = letter g i := by
          intro hk0
          by_contra hcon
          have h1 : (if 0 < k ∧ letter g k ≠ letter g i then 1 else 0) = 1 :=
            ite_eq_left ⟨hk0, hcon⟩
          have h2 : regVal s rCont = 1 := hWalk.hCont.trans h1
          exact Nat.zero_ne_one (hc.symm.trans h2)
        exact ⟨s, k, 1, Runs.done h0, by omega, by omega,
          ⟨hWalk.hL, hWalk.hG, hWalk.hOne, hWalk.hZero, hWalk.hF, hWalk.hGmem,
            hWalk.hFmem, hWalk.hI, hWalk.hK, hWalk.hRem, hWalk.hKlt, hWalk.hKbord,
            hWalk.hKmax, hWalk.hA, hWalk.hB, hc, hexit⟩⟩
      · have hcont1 : regVal s rCont = 1 := by
          have h := hWalk.hCont
          have hle : regVal s rCont ≤ 1 := by rw [h]; split_ifs <;> omega
          omega
        have hne : (s.get rCont).val ≠ 0 := by
          intro hh
          exact hc hh
        have hkpos : 0 < k := by
          by_contra hkp
          have hk0 : k = 0 := by omega
          have hc0 : regVal s rCont = 0 := by rw [hWalk.hCont, hk0]; simp
          omega
        obtain ⟨t, hbody, hWalkT⟩ :=
          primInner_runs s g gBase i k hi hWalk hcont1 hGw hLw hL2
        have hk'lt : lb ((List.ofFn g).take k) < k := by
          have hne' : (List.ofFn g).take k ≠ [] := by
            intro h
            have hlen0 := congrArg List.length h
            simp only [List.length_take, List.length_ofFn, List.length_nil] at hlen0
            omega
          have hlt := lb_lt hne'
          rw [List.length_take, List.length_ofFn,
            min_eq_left (by have := hWalk.hKlt; omega)] at hlt
          exact hlt
        obtain ⟨t', m, K', hrest, hcost, hmle, hexit⟩ := ih _ hk'lt t hWalkT
        exact ⟨t', m, 1 + 19 + K', Runs.more hne hbody hrest, by omega, by omega, hexit⟩
  exact aux k s hWalk

/-! ## 13. The post block -/

theorem primPost_runs {w L : ℕ} (s : State w) (g : DNARead L) (gBase i k : ℕ)
    (hi : i < L) (hExit : WalkExit L s g gBase i k)
    (hGw : gBase + 2 * L < 2 ^ w) (hLw : L < 2 ^ w) (hL2 : 2 ≤ L) :
    ∃ t, Runs (block primPost) s t 13 ∧ PrimInv L t g gBase (i + 1) ∧
      lb ((List.ofFn g).take (i + 1)) ≤ k + 1 := by
  obtain ⟨hL, hG, hOne, hZero, hF, hGmem, hFmem, hI, hK, hRem, hKle, hKbord, hKmax,
    hA, hB, hCont, hExit⟩ := hExit
  have hlen : primPost.length = 6 := primPost_length
  have hone : 1 < 2 ^ w := by omega
  have hkL : k < L := by omega
  have hmem : (execBlock (primPost.take 3) s).mem = s.mem :=
    mem_execBlock_of_all _ _ (by decide)
  have v0 : regVal (execBlock (primPost.take 1) s) rTmp =
      (if letter g i = letter g k then 1 else 0) := by
    rw [show execBlock (primPost.take 1) s = (Instr.bin .eq rTmp rA rB).exec (execBlock (primPost.take 0) s) from rfl]
    exact bin_eq_val _ rTmp rA rB (letter g i) (letter g k) hA hB hone
  have v1 : regVal (execBlock (primPost.take 2) s) rK =
      k + (if letter g i = letter g k then 1 else 0) := by
    rw [show execBlock (primPost.take 2) s = (Instr.bin .add rK rK rTmp).exec (execBlock (primPost.take 1) s) from rfl]
    have hK1 : regVal (execBlock (primPost.take 1) s) rK = k :=
      regVal_carry primPost s (j := 0) (k := 1) (by norm_num) hK (by decide)
    exact bin_add_val _ rK rK rTmp k _ hK1 v0 (by
      have h1 : (if letter g i = letter g k then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega)
  have v2 : regVal (execBlock (primPost.take 3) s) rFi = gBase + L + i := by
    rw [show execBlock (primPost.take 3) s = (Instr.bin .add rFi rF rI).exec (execBlock (primPost.take 2) s) from rfl]
    have hF2 : regVal (execBlock (primPost.take 2) s) rF = gBase + L :=
      regVal_carry primPost s (j := 0) (k := 2) (by norm_num) hF (by decide)
    have hI2 : regVal (execBlock (primPost.take 2) s) rI = i :=
      regVal_carry primPost s (j := 0) (k := 2) (by norm_num) hI (by decide)
    exact bin_add_val _ rFi rF rI (gBase + L) i hF2 hI2 (by omega)
  have v3 : (execBlock (primPost.take 4) s).mem (encode w (gBase + L + i)) =
      encode w (k + (if letter g i = letter g k then 1 else 0)) := by
    rw [show execBlock (primPost.take 4) s = (Instr.store rFi rK).exec (execBlock (primPost.take 3) s) from rfl]
    change ((execBlock (primPost.take 3) s).write
      ((execBlock (primPost.take 3) s).get rFi)
      ((execBlock (primPost.take 3) s).get rK)).mem (encode w (gBase + L + i)) = _
    have hFi : (execBlock (primPost.take 3) s).get rFi = encode w (gBase + L + i) :=
      get_of_regVal _ _ _ v2 (by omega)
    have hK3 : regVal (execBlock (primPost.take 3) s) rK =
        k + (if letter g i = letter g k then 1 else 0) :=
      regVal_carry primPost s (j := 2) (k := 3) (by norm_num) v1 (by decide)
    rw [hFi, mem_write_same]
    exact get_of_regVal _ _ _ hK3 (by
      have h1 : (if letter g i = letter g k then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega)
  have v4 : regVal (execBlock (primPost.take 5) s) rI = i + 1 := by
    rw [show execBlock (primPost.take 5) s = (Instr.bin .add rI rI rOne).exec (execBlock (primPost.take 4) s) from rfl]
    have hI4 : regVal (execBlock (primPost.take 4) s) rI = i :=
      regVal_carry primPost s (j := 0) (k := 4) (by norm_num) hI (by decide)
    have hO4 : regVal (execBlock (primPost.take 4) s) rOne = 1 :=
      regVal_carry primPost s (j := 0) (k := 4) (by norm_num) hOne (by decide)
    exact bin_add_val _ rI rI rOne i 1 hI4 hO4 (by omega)
  have v5 : regVal (execBlock (primPost.take 6) s) rRem = L - (i + 1) := by
    rw [show execBlock (primPost.take 6) s = (Instr.bin .sub rRem rRem rOne).exec (execBlock (primPost.take 5) s) from rfl]
    have hR5 : regVal (execBlock (primPost.take 5) s) rRem = L - i :=
      regVal_carry primPost s (j := 0) (k := 5) (by norm_num) hRem (by decide)
    have hO5 : regVal (execBlock (primPost.take 5) s) rOne = 1 :=
      regVal_carry primPost s (j := 0) (k := 5) (by norm_num) hOne (by decide)
    have h := bin_sub_val (s := execBlock (primPost.take 5) s) rRem rRem rOne (L - i) 1 hR5 hO5
    rwa [show L - i - 1 = L - (i + 1) by omega] at h
  -- the exit fact in `w[t]?` form
  have hexitW : (List.ofFn g)[k]? = (List.ofFn g)[i]? ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · exact Or.inr h0
    · left
      have hlk : letter g k = letter g i := hExit hpos
      rw [show (List.ofFn g)[k]? = some (g ⟨k, hkL⟩) from ofFn_getElem? g hkL,
        show (List.ofFn g)[i]? = some (g ⟨i, hi⟩) from ofFn_getElem? g hi]
      have h2 : (g ⟨k, hkL⟩).val = (g ⟨i, hi⟩).val := by
        rw [← letter_eq g hkL, ← letter_eq g hi]
        exact hlk
      exact congrArg some (Fin.ext h2)
  have hmaxW : ∀ t, k < t → t < i → IsBorder t ((List.ofFn g).take i) →
      (List.ofFn g)[t]? ≠ (List.ofFn g)[i]? := by
    intro t hkt hti htb hcon
    have htiL : t < L := by omega
    have hcon' : g ⟨t, htiL⟩ = g ⟨i, hi⟩ := by
      have h2 : some (g ⟨t, htiL⟩) = some (g ⟨i, hi⟩) := by
        rwa [← ofFn_getElem? g htiL, ← ofFn_getElem? g hi]
      exact Option.some.inj h2
    have hlt : letter g t = letter g i := by
      rw [letter_eq g htiL, letter_eq g hi, hcon']
    exact hKmax t hkt hti htb hlt
  have hFi3 : (execBlock (primPost.take 3) s).get rFi = encode w (gBase + L + i) :=
    get_of_regVal _ _ _ v2 (by omega)
  have hlbsucc : lb ((List.ofFn g).take (i + 1)) =
      k + (if letter g i = letter g k then 1 else 0) := by
    have h := lb_succ (w := List.ofFn g) (by simpa using hi) hKle hKbord hmaxW hexitW
    have hif : (if (List.ofFn g)[k]? = (List.ofFn g)[i]? then 1 else 0) =
        (if letter g i = letter g k then 1 else 0) := by
      rw [show (List.ofFn g)[k]? = some (g ⟨k, hkL⟩) from ofFn_getElem? g hkL,
        show (List.ofFn g)[i]? = some (g ⟨i, hi⟩) from ofFn_getElem? g hi]
      have hcond : (some (g ⟨k, hkL⟩) = some (g ⟨i, hi⟩)) ↔ (letter g i = letter g k) := by
        rw [Option.some.injEq, Fin.ext_iff, ← letter_eq g hi, ← letter_eq g hkL]
        constructor <;> intro h <;> exact h.symm
      by_cases h2 : letter g i = letter g k
      · rw [ite_eq_left (hcond.mpr h2), ite_eq_left h2]
      · rw [ite_eq_right (fun hh => h2 (hcond.mp hh)), ite_eq_right h2]
    rwa [hif] at h
  refine ⟨execBlock (primPost.take 6) s, ?_, ?_, ?_⟩
  · have h : Runs (block primPost) s (execBlock primPost s) (2 * primPost.length + 1) := block_runs _ _
    rw [hlen] at h
    rwa [show primPost.take 6 = primPost from List.take_of_length_le (by rw [hlen])]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact regVal_carry primPost s (j := 0) (k := 6) (by norm_num) hL (by decide)
    · exact regVal_carry primPost s (j := 0) (k := 6) (by norm_num) hG (by decide)
    · exact regVal_carry primPost s (j := 0) (k := 6) (by norm_num) hOne (by decide)
    · exact regVal_carry primPost s (j := 0) (k := 6) (by norm_num) hZero (by decide)
    · exact regVal_carry primPost s (j := 0) (k := 6) (by norm_num) hF (by decide)
    · exact v4
    · rw [show regVal (execBlock (primPost.take 6) s) rK =
        k + (if letter g i = letter g k then 1 else 0) from
          regVal_carry primPost s (j := 2) (k := 6) (by norm_num) v1 (by decide)]
      exact hlbsucc.symm
    · exact v5
    · intro j
      have hdisj : encode w (gBase + j.val) ≠ encode w (gBase + L + i) := by
        apply encode_ne <;> omega
      have h6 : (execBlock (primPost.take 6) s).mem (encode w (gBase + j.val)) =
          (execBlock (primPost.take 4) s).mem (encode w (gBase + j.val)) := by
        rw [← execBlock_take_drop (primPost.take 6) 4 s, List.take_take,
          min_eq_left (by norm_num : 4 ≤ 6)]
        exact congrFun (mem_execBlock_of_all _ _ (by decide)) _
      have h4 : (execBlock (primPost.take 4) s).mem (encode w (gBase + j.val)) =
          (execBlock (primPost.take 3) s).mem (encode w (gBase + j.val)) := by
        rw [show execBlock (primPost.take 4) s =
          (Instr.store rFi rK).exec (execBlock (primPost.take 3) s) from rfl]
        exact mem_write_other _ _ _ _ (by rw [hFi3]; exact hdisj)
      rw [h6, h4, hmem]
      exact hGmem j
    · intro j hj
      have h6 : (execBlock (primPost.take 6) s).mem (encode w (gBase + L + j)) =
          (execBlock (primPost.take 4) s).mem (encode w (gBase + L + j)) := by
        rw [← execBlock_take_drop (primPost.take 6) 4 s, List.take_take,
          min_eq_left (by norm_num : 4 ≤ 6)]
        exact congrFun (mem_execBlock_of_all _ _ (by decide)) _
      rw [h6]
      by_cases hji : j = i
      · subst hji
        rw [v3, hlbsucc]
      · have hdisj : encode w (gBase + L + j) ≠ encode w (gBase + L + i) := by
          apply encode_ne <;> omega
        have h4 : (execBlock (primPost.take 4) s).mem (encode w (gBase + L + j)) =
            (execBlock (primPost.take 3) s).mem (encode w (gBase + L + j)) := by
          rw [show execBlock (primPost.take 4) s =
            (Instr.store rFi rK).exec (execBlock (primPost.take 3) s) from rfl]
          exact mem_write_other _ _ _ _ (by rw [hFi3]; exact hdisj)
        rw [h4, hmem]
        exact hFmem j (by omega)
  · rw [hlbsucc]
    have h1 : (if letter g i = letter g k then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega

/-! ## 14. One outer iteration -/

theorem primOuterBody_runs {w L : ℕ} (s : State w) (g : DNARead L) (gBase i : ℕ)
    (hi : i < L) (hi1 : 1 ≤ i) (hL2 : 2 ≤ L)
    (hGw : gBase + 2 * L < 2 ^ w) (hLw : L < 2 ^ w)
    (inv : PrimInv L s g gBase i) :
    ∃ t m K, Runs primOuterBody s t K ∧
      K + 20 * m ≤ 20 * lb ((List.ofFn g).take i) + 33 ∧
      PrimInv L t g gBase (i + 1) ∧ lb ((List.ofFn g).take (i + 1)) ≤ m + 1 ∧
      m ≤ lb ((List.ofFn g).take i) := by
  obtain ⟨hL, hG, hOne, hZero, hF, hI, hK, hRem, hGmem, hFmem⟩ := inv
  have htake_ne : (List.ofFn g).take i ≠ [] := by
    intro h
    have hlen0 := congrArg List.length h
    simp only [List.length_take, List.length_ofFn, List.length_nil] at hlen0
    omega
  have hklt : lb ((List.ofFn g).take i) < i := by
    have hlt := lb_lt htake_ne
    rw [List.length_take, List.length_ofFn, min_eq_left (by omega)] at hlt
    exact hlt
  obtain ⟨t1, hpre, hA, hB, hCont, hI1, hK1, hL1, hG1, hOne1, hZero1, hF1, hRem1, hmem1⟩ :=
    primPre_runs s g gBase i (lb ((List.ofFn g).take i)) hi hklt hL hG hOne hZero hI hK hF hRem
      hGmem hGw hLw hL2
  have hWalk : WalkInv L t1 g gBase i (lb ((List.ofFn g).take i)) := by
    refine ⟨hL1, hG1, hOne1, hZero1, hF1, ?_, ?_, hI1, hK1, hRem1, hklt, lb_isBorder _, ?_,
      hA, hB, hCont⟩
    · intro j
      rw [hmem1]
      exact hGmem j
    · intro j hj
      rw [hmem1]
      exact hFmem j hj
    · intro t hkt hti htb
      have hlen : (List.take i (List.ofFn g)).length = i := by
        rw [List.length_take, List.length_ofFn, min_eq_left (by omega)]
      exact absurd (le_lb htb (by omega)) (by omega)
  obtain ⟨t2, m, K2, hloop, hcost, hmle, hexit⟩ :=
    primInnerLoop_runs t1 g gBase i (lb ((List.ofFn g).take i)) hi hWalk hGw hLw hL2
  obtain ⟨t3, hpost, hinv, hnext⟩ := primPost_runs t2 g gBase i m hi hexit hGw hLw hL2
  exact ⟨t3, m, 1 + 17 + (1 + K2 + 13), Runs.seq hpre (Runs.seq hloop hpost), by omega, hinv,
    hnext, hmle⟩

/-! ## 15. The outer loop -/

theorem primOuterLoop_runs {w L : ℕ} (s : State w) (g : DNARead L) (gBase i : ℕ)
    (hi : i ≤ L) (hi1 : 1 ≤ i) (hL2 : 2 ≤ L)
    (hGw : gBase + 2 * L < 2 ^ w) (hLw : L < 2 ^ w)
    (inv : PrimInv L s g gBase i) :
    ∃ t K, Runs primOuterCode s t K ∧
      K + 20 * lb (List.ofFn g) ≤ 20 * lb ((List.ofFn g).take i) + 54 * (L - i) + 1 ∧
      PrimInv L t g gBase L := by
  have aux : ∀ m (s : State w) (i : ℕ), m = L - i → 1 ≤ i → i ≤ L →
      PrimInv L s g gBase i →
      ∃ t K, Runs primOuterCode s t K ∧
        K + 20 * lb (List.ofFn g) ≤ 20 * lb ((List.ofFn g).take i) + 54 * (L - i) + 1 ∧
        PrimInv L t g gBase L := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro s i hm hi1 hi hInv
      by_cases hdone : i = L
      · have hrem : regVal s rRem = 0 := by rw [hInv.hRem, hdone, Nat.sub_self]
        have h0 : (s.get rRem).val = 0 := hrem
        have htake : (List.ofFn g).take i = List.ofFn g := by
          rw [hdone, List.take_of_length_le (by simp)]
        refine ⟨s, 1, Runs.done h0, ?_, ?_⟩
        · rw [htake]
          omega
        · rwa [hdone] at hInv
      · have hlt : i < L := by omega
        obtain ⟨t, m', K1, hbody, hcost1, hinv, hnext, hmle⟩ :=
          primOuterBody_runs s g gBase i hlt hi1 hL2 hGw hLw hInv
        have hne : (s.get rRem).val ≠ 0 := by
          intro hh
          have h1 : (s.get rRem).val = L - i := hInv.hRem
          have h3 : 0 < L - i := Nat.sub_pos_of_lt hlt
          rw [h1] at hh
          omega
        have hm' : L - (i + 1) < m := by omega
        obtain ⟨t', K2, hrest, hcost2, hfinal⟩ :=
          ih (L - (i + 1)) hm' t (i + 1) rfl (by omega) (by omega) hinv
        refine ⟨t', 1 + K1 + K2, Runs.more hne hbody hrest, ?_, hfinal⟩
        have hsum : (K1 + 20 * m') + (K2 + 20 * lb (List.ofFn g)) ≤
            (20 * lb ((List.ofFn g).take i) + 33) +
              (20 * lb ((List.ofFn g).take (i + 1)) + 54 * (L - (i + 1)) + 1) :=
          Nat.add_le_add hcost1 hcost2
        have hnext20 : 20 * lb ((List.ofFn g).take (i + 1)) ≤ 20 * m' + 20 := by
          have := Nat.mul_le_mul_left 20 hnext
          omega
        have h54 : 54 * (L - i) = 54 * (L - (i + 1)) + 54 := by
          have h : L - i = (L - (i + 1)) + 1 := by omega
          rw [h]; ring
        rw [h54]
        omega
  exact aux (L - i) s i rfl hi1 hi inv

/-! ## 16. The final decision -/

/-- The failure-function decision is the guard's primitivity decision. -/
theorem primOK_eq_decision {L : ℕ} (hL : 0 < L) (g : DNARead L) :
    primOK g = true ↔
      lb (List.ofFn g) = 0 ∨ L % (L - lb (List.ofFn g)) ≠ 0 := by
  rw [primOK_iff, isPrimitive_iff_lb hL]

theorem primFinal_runs {w L : ℕ} (s : State w) (g : DNARead L) (gBase : ℕ)
    (hL : regVal s rL = L) (hOne : regVal s rOne = 1) (hZero: regVal s rZero = 0)
    (hF : regVal s rF = gBase + L)
    (hFmem : FMem s (gBase + L) L g)
    (hGw : gBase + 2 * L < 2 ^ w) (hL2 : 2 ≤ L) :
    ∃ t, Runs (block primFinal) s t 19 ∧
      regVal t rOK = (if primOK g then 1 else 0) := by
  have hlen : primFinal.length = 9 := primFinal_length
  have hone : 1 < 2 ^ w := by omega
  have hLpos : 0 < L := by omega
  have hbLt : lb (List.ofFn g) < L := by
    have hne : List.ofFn g ≠ [] := by
      intro h
      have := congrArg List.length h
      simp at this
      omega
    have := lb_lt hne
    rwa [List.length_ofFn] at this
  have hbLe : lb (List.ofFn g) ≤ L := le_of_lt hbLt
  have v0 : regVal (execBlock (primFinal.take 1) s) rFi = gBase + 2 * L := by
    rw [show execBlock (primFinal.take 1) s = (Instr.bin .add rFi rF rL).exec s from rfl]
    have h := bin_add_val s rFi rF rL (gBase + L) L hF hL (by omega)
    rwa [show gBase + L + L = gBase + 2 * L by omega] at h
  have v1 : regVal (execBlock (primFinal.take 2) s) rFi = gBase + L + (L - 1) := by
    rw [show execBlock (primFinal.take 2) s = (Instr.bin .sub rFi rFi rOne).exec (execBlock (primFinal.take 1) s) from rfl]
    have hO1 : regVal (execBlock (primFinal.take 1) s) rOne = 1 :=
      regVal_carry primFinal s (j := 0) (k := 1) (by norm_num) hOne (by decide)
    have h := bin_sub_val (s := execBlock (primFinal.take 1) s) rFi rFi rOne (gBase + 2 * L) 1 v0 hO1
    rwa [show gBase + 2 * L - 1 = gBase + L + (L - 1) by omega] at h
  have v2 : regVal (execBlock (primFinal.take 3) s) rB = lb (List.ofFn g) := by
    rw [show execBlock (primFinal.take 3) s = (Instr.load rB rFi).exec (execBlock (primFinal.take 2) s) from rfl]
    refine load_val _ rB rFi (gBase + L + (L - 1)) (lb (List.ofFn g)) v1 ?_ (by omega)
    rw [mem_execBlock_of_all _ _ (by decide)]
    have h := hFmem (L - 1) (by omega)
    rwa [show L - 1 + 1 = L by omega, List.take_of_length_le (by simp)] at h
  have v3 : regVal (execBlock (primFinal.take 4) s) rP = L - lb (List.ofFn g) := by
    rw [show execBlock (primFinal.take 4) s = (Instr.bin .sub rP rL rB).exec (execBlock (primFinal.take 3) s) from rfl]
    have hL3 : regVal (execBlock (primFinal.take 3) s) rL = L :=
      regVal_carry primFinal s (j := 0) (k := 3) (by norm_num) hL (by decide)
    exact bin_sub_val _ rP rL rB L _ hL3 v2
  have hpPos : 0 < L - lb (List.ofFn g) := by omega
  have v4 : regVal (execBlock (primFinal.take 5) s) rTmp = L % (L - lb (List.ofFn g)) := by
    rw [show execBlock (primFinal.take 5) s = (Instr.bin .mod rTmp rL rP).exec (execBlock (primFinal.take 4) s) from rfl]
    have hL4 : regVal (execBlock (primFinal.take 4) s) rL = L :=
      regVal_carry primFinal s (j := 0) (k := 4) (by norm_num) hL (by decide)
    exact bin_mod_val _ rTmp rL rP L _ hL4 v3
  have v5 : regVal (execBlock (primFinal.take 6) s) rTmp =
      (if L % (L - lb (List.ofFn g)) = 0 then 1 else 0) := by
    rw [show execBlock (primFinal.take 6) s = (Instr.bin .eq rTmp rTmp rZero).exec (execBlock (primFinal.take 5) s) from rfl]
    have hZ5 : regVal (execBlock (primFinal.take 5) s) rZero = 0 :=
      regVal_carry primFinal s (j := 0) (k := 5) (by norm_num) hZero (by decide)
    exact bin_eq_val _ rTmp rTmp rZero _ 0 v4 hZ5 hone
  have v6 : regVal (execBlock (primFinal.take 7) s) rTmp =
      (if L % (L - lb (List.ofFn g)) = 0 then 0 else 1) := by
    rw [show execBlock (primFinal.take 7) s = (Instr.bin .sub rTmp rOne rTmp).exec (execBlock (primFinal.take 6) s) from rfl]
    have hO6 : regVal (execBlock (primFinal.take 6) s) rOne = 1 :=
      regVal_carry primFinal s (j := 0) (k := 6) (by norm_num) hOne (by decide)
    rw [bin_sub_val _ rTmp rOne rTmp 1 _ hO6 v5]
    split_ifs <;> omega
  have v7 : regVal (execBlock (primFinal.take 8) s) rTmp2 =
      (if lb (List.ofFn g) = 0 then 1 else 0) := by
    rw [show execBlock (primFinal.take 8) s = (Instr.bin .eq rTmp2 rB rZero).exec (execBlock (primFinal.take 7) s) from rfl]
    have hB7 : regVal (execBlock (primFinal.take 7) s) rB = lb (List.ofFn g) :=
      regVal_carry primFinal s (j := 3) (k := 7) (by norm_num) v2 (by decide)
    have hZ7 : regVal (execBlock (primFinal.take 7) s) rZero = 0 :=
      regVal_carry primFinal s (j := 0) (k := 7) (by norm_num) hZero (by decide)
    exact bin_eq_val _ rTmp2 rB rZero _ 0 hB7 hZ7 hone
  have v8 : regVal (execBlock (primFinal.take 9) s) rOK =
      (if primOK g then 1 else 0) := by
    rw [show execBlock (primFinal.take 9) s = (Instr.bin .add rOK rTmp rTmp2).exec (execBlock (primFinal.take 8) s) from rfl]
    have hT8 : regVal (execBlock (primFinal.take 8) s) rTmp =
        (if L % (L - lb (List.ofFn g)) = 0 then 0 else 1) :=
      regVal_carry primFinal s (j := 7) (k := 8) (by norm_num) v6 (by decide)
    have h := bin_add_val (s := execBlock (primFinal.take 8) s) rOK rTmp rTmp2 _ _ hT8 v7 (by
      split_ifs <;> omega)
    rw [h]
    have hdec := primOK_eq_decision hLpos g
    by_cases hp : primOK g = true
    · rw [ite_eq_left hp]
      have h2 : lb (List.ofFn g) = 0 ∨ L % (L - lb (List.ofFn g)) ≠ 0 := hdec.mp hp
      rcases h2 with h2 | h2
      · rw [h2, Nat.sub_zero, Nat.mod_self, ite_eq_left rfl, ite_eq_left rfl]
      · have hb0 : lb (List.ofFn g) ≠ 0 := by
          intro hh
          exact h2 (by rw [hh, Nat.sub_zero, Nat.mod_self])
        rw [ite_eq_right h2, ite_eq_right hb0]
    · rw [ite_eq_right hp]
      have h2 : ¬ (lb (List.ofFn g) = 0 ∨ L % (L - lb (List.ofFn g)) ≠ 0) :=
        fun hh => hp (hdec.mpr hh)
      push Not at h2
      rw [ite_eq_left h2.2, ite_eq_right h2.1]
  exact ⟨execBlock primFinal s, block_runs _ _, by
    rwa [show primFinal.take 9 = primFinal from List.take_of_length_le (by rw [hlen])] at v8⟩

/-! ## 17. The assembly -/

/-- The whole primitivity stage: setup, the outer failure loop and the final
decision. Cost at most `64 (n L) + 64` words, the decision bit is
`primOK g`. -/
theorem primCode_runs {n L : ℕ} (s : State (width n L)) (g : DNARead L) (gBase : ℕ)
    (hn : 1 ≤ n) (hL2 : 2 ≤ L)
    (hL : regVal s rL = L) (hG : regVal s rG = gBase)
    (hGw : gBase + 2 * L < 2 ^ (width n L))
    (hGmem : GMem s gBase g) :
    ∃ t K, Runs primCode s t K ∧ regVal t rOK = (if primOK g then 1 else 0) ∧
      K ≤ 64 * (n * L) + 64 := by
  have hLw : L < 2 ^ (width n L) := by
    have h := nL_le_word n L
    have hW : W n L ≤ width n L := by unfold width; omega
    have h2 : 2 ^ W n L ≤ 2 ^ width n L := Nat.pow_le_pow_right (by norm_num) hW
    omega
  obtain ⟨t1, hsetup, hOne1, hZero1, hI1, hK1, hF1, hRem1, hmemF1, hGmem1⟩ :=
    primSetup_runs s g gBase hL hG hL2 hGw hGmem
  have hL1 : regVal t1 rL = L := by
    have h : t1.get rL = s.get rL := run_frame hsetup (preserves_block rL primSetup (by decide))
    show (t1.get rL).val = L
    rw [h]
    exact hL
  have hG1 : regVal t1 rG = gBase := by
    have h : t1.get rG = s.get rG := run_frame hsetup (preserves_block rG primSetup (by decide))
    show (t1.get rG).val = gBase
    rw [h]
    exact hG
  have hlb1 : lb ((List.ofFn g).take 1) = 0 := by
    have h := lb_le ((List.ofFn g).take 1)
    rw [List.length_take, List.length_ofFn] at h
    omega
  have inv1 : PrimInv L t1 g gBase 1 := by
    refine ⟨hL1, hG1, hOne1, hZero1, hF1, hI1, ?_, hRem1, hGmem1, ?_⟩
    · rw [hK1, hlb1]
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [show gBase + L + 0 = gBase + L by omega, hmemF1, hlb1]
  obtain ⟨t2, K2, houter, hcost2, hinv2⟩ :=
    primOuterLoop_runs t1 g gBase 1 (by omega) (by omega) hL2 hGw hLw inv1
  obtain ⟨t3, hfinal, hOK3⟩ :=
    primFinal_runs t2 g gBase hinv2.hL hinv2.hOne hinv2.hZero hinv2.hF hinv2.hFmem hGw hL2
  refine ⟨t3, 1 + 15 + (1 + K2 + 19), Runs.seq hsetup (Runs.seq houter hfinal), hOK3, ?_⟩
  have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L (by omega)
  have hk20 : 20 * lb (List.ofFn g) ≥ 0 := by omega
  have hK2 : K2 ≤ 54 * L := by
    have := hcost2
    rw [hlb1] at this
    omega
  omega
