import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-!
# L-mer spectrum of a cyclic-word power

This module proves the elementary `L`-spectrum scaling facts used by Lemma UNIT
in `docs/research/long-exact-repeat-proposer-506.md`:

* the `g`-fold power of a cyclic word has every `L`-window count multiplied by
  `g`;
* for `g ≥ 2` that power is a nontrivial rotation of itself, hence not
  primitive;
* therefore a primitive cyclic word is not a rotation of a proper power.

The Euler-circuit / de Bruijn existence converse is intentionally not proved
here; it is the remaining step of Lemma UNIT.
-/

namespace AssemblyP1.SpectrumPower

open scoped BigOperators

variable {β : Type*}

/-- The cyclic `L`-window starting at `i` in a word `w : ZMod m → β`. -/
def window {m : ℕ} (w : ZMod m → β) (L : ℕ) (i : ZMod m) : Fin L → β :=
  fun j => w (i + (j.val : ZMod m))

/-- The `L`-spectrum count of a window `u` in a cyclic word `w`. -/
noncomputable def specCount {m : ℕ} [Fintype (ZMod m)] [DecidableEq β]
    (w : ZMod m → β) (L : ℕ) (u : Fin L → β) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : ZMod m => window w L i = u).card

/-- The `g`-fold power of a cyclic word of length `m`: index `i` reads the
letter of `w` at `i mod m`. -/
def powWord {m g : ℕ} [NeZero m] (w : ZMod m → β) : ZMod (g * m) → β :=
  fun i => w (ZMod.castHom (dvd_mul_left m g) (ZMod m) i)

@[simp] theorem powWord_apply {m g : ℕ} [NeZero m] (w : ZMod m → β) (i : ZMod (g * m)) :
    powWord (g := g) w i = w (ZMod.castHom (dvd_mul_left m g) (ZMod m) i) := rfl

/-- A window in a `g`-fold power is the corresponding window in the base word at
the index reduced modulo `m`. -/
theorem window_powWord {m g : ℕ} [NeZero m] (w : ZMod m → β) (L : ℕ) (i : ZMod (g * m)) :
    window (powWord (g := g) w) L i =
      window w L (ZMod.castHom (dvd_mul_left m g) (ZMod m) i) := by
  funext j
  simp [window, powWord]

/-- The fiber of reduction `ZMod (g * m) → ZMod m` over any point has cardinality
`g`. -/
theorem card_fiber_castHom_mul_left {m g : ℕ} [NeZero m] [NeZero g] (j : ZMod m) :
    (Finset.univ.filter fun i : ZMod (g * m) =>
      ZMod.castHom (dvd_mul_left m g) (ZMod m) i = j).card = g := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hbij : (Finset.univ : Finset (Fin g)).card =
      (Finset.univ.filter fun i : ZMod (g * m) =>
        ZMod.castHom (dvd_mul_left m g) (ZMod m) i = j).card := by
    refine Finset.card_bij (fun k _ => (j.val + k.val * m : ZMod (g * m))) ?_ ?_ ?_
    · intro k _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change ZMod.castHom (dvd_mul_left m g) (ZMod m)
        ((j.val : ZMod (g * m)) + (k.val * m : ZMod (g * m))) = j
      rw [map_add]
      have hj : ZMod.castHom (dvd_mul_left m g) (ZMod m) (j.val : ZMod (g * m)) = j := by
        rw [map_natCast]
        exact ZMod.natCast_zmod_val j
      have hk0 : (ZMod.castHom (dvd_mul_left m g) (ZMod m)) (((k.val * m) : Nat) : ZMod (g * m)) = 0 := by
        simpa [ZMod.natCast_self] using
          (map_natCast (ZMod.castHom (dvd_mul_left m g) (ZMod m)) ((k : Fin g).val * m))
      have hk0' : (ZMod.castHom (dvd_mul_left m g) (ZMod m)) (↑↑k * ↑m) = 0 := by
        simpa [Nat.cast_mul] using hk0
      rw [hj, hk0', add_zero]
    · intro k1 _ k2 _ h
      have h1 : j.val + k1.val * m < g * m := by
        have hk1 : k1.val < g := k1.isLt
        have hjv : j.val < m := ZMod.val_lt j
        calc j.val + k1.val * m
            < m + k1.val * m := Nat.add_lt_add_right hjv (k1.val * m)
          _ = k1.val * m + m := Nat.add_comm m (k1.val * m)
          _ = (k1.val + 1) * m := (Nat.succ_mul k1.val m).symm
          _ ≤ g * m := Nat.mul_le_mul_right m hk1
      have h2 : j.val + k2.val * m < g * m := by
        have hk2 : k2.val < g := k2.isLt
        have hjv : j.val < m := ZMod.val_lt j
        calc j.val + k2.val * m
            < m + k2.val * m := Nat.add_lt_add_right hjv (k2.val * m)
          _ = k2.val * m + m := Nat.add_comm m (k2.val * m)
          _ = (k2.val + 1) * m := (Nat.succ_mul k2.val m).symm
          _ ≤ g * m := Nat.mul_le_mul_right m hk2
      have hval : j.val + k1.val * m = j.val + k2.val * m := by
        have hveq := congrArg ZMod.val h
        simp only [← Nat.cast_add, ← Nat.cast_mul] at hveq
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hveq
        exact hveq
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm (Nat.add_left_cancel hval))
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hi⟩
      have hi' : ((i.val : Nat) : ZMod m) = j := by
        rw [ZMod.castHom_apply] at hi
        simpa using hi
      have hmod : i.val % m = j.val := by
        have hveq := congrArg ZMod.val hi'
        rwa [ZMod.val_natCast] at hveq
      have hdiv : i.val / m < g := by
        refine (Nat.div_lt_iff_lt_mul hm).mpr ?_
        simpa [mul_comm] using i.val_lt
      refine ⟨⟨i.val / m, hdiv⟩, Finset.mem_univ _, ?_⟩
      apply ZMod.val_injective
      have hdecomp : j.val + i.val / m * m = i.val := by
        have hmd := Nat.mod_add_div i.val m
        rw [hmod, Nat.mul_comm] at hmd
        exact hmd
      have hlt : j.val + i.val / m * m < g * m := by
        rw [hdecomp]; exact i.val_lt
      simp only [← Nat.cast_add, ← Nat.cast_mul]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      exact hdecomp
  rw [Finset.card_fin g] at hbij
  exact hbij.symm

/-- (1) The `g`-fold power multiplies every `L`-window count by `g`. -/
theorem spec_pow {m g : ℕ} [NeZero m] [NeZero g] [DecidableEq β]
    (w : ZMod m → β) (L : ℕ) (u : Fin L → β) :
    specCount (powWord (g := g) w) L u = g * specCount w L u := by
  classical
  let φ : ZMod (g * m) → ZMod m := ZMod.castHom (dvd_mul_left m g) (ZMod m)
  unfold specCount
  simp_rw [window_powWord]
  have hpart : (Finset.univ.filter fun i : ZMod (g * m) => window w L (φ i) = u)
      = (Finset.univ.filter fun j : ZMod m => window w L j = u).biUnion (fun j =>
          Finset.univ.filter fun i : ZMod (g * m) => φ i = j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hi
      exact ⟨φ i, hi, rfl⟩
    · rintro ⟨j, hj, hij⟩
      simpa [hij] using hj
  rw [hpart, Finset.card_biUnion]
  · have hsum : ∀ j ∈ Finset.univ.filter (fun j : ZMod m => window w L j = u),
        (Finset.univ.filter fun i : ZMod (g * m) => φ i = j).card = g := by
      intro j _
      exact card_fiber_castHom_mul_left (m := m) (g := g) j
    rw [Finset.sum_congr rfl hsum]
    simp only [Finset.sum_const, smul_eq_mul]
    rw [mul_comm]
  · intro j _ k _ hjk
    refine Finset.disjoint_filter.mpr ?_
    intro i _ hij hik
    exact hjk (hij.symm.trans hik)

/-- A cyclic word is primitive when no nontrivial rotation fixes it.
`0 < r.val` means `r` is a nonzero rotation by less than the word length. -/
def IsPrimitive {m : ℕ} (w : ZMod m → β) : Prop :=
  ∀ r : ZMod m, 0 < r.val → (fun i => w (i + r)) ≠ w

/-- The `g`-fold power is fixed by rotation by `m` (viewed in `ZMod (g*m)`). -/
theorem powWord_rotate_m {m g : ℕ} [NeZero m] (w : ZMod m → β) (i : ZMod (g * m)) :
    powWord (g := g) w (i + (m : ZMod (g * m))) = powWord (g := g) w i := by
  simp only [powWord_apply, map_add]
  have hm : ZMod.castHom (dvd_mul_left m g) (ZMod m) ((m : Nat) : ZMod (g * m)) = 0 := by
    rw [map_natCast]
    exact ZMod.natCast_self m
  rw [hm, add_zero]

/-- (2) For `g ≥ 2`, the `g`-fold power equals its own rotation by `m`, and this
rotation is nontrivial (`0 < m < g*m`), so `w^g` is not primitive. -/
theorem pow_not_primitive {m g : ℕ} [NeZero m] [NeZero g] (w : ZMod m → β)
    (hg : 2 ≤ g) : ¬ IsPrimitive (powWord (g := g) w) := by
  intro hprim
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : m < g * m := by
    have hg1 : 1 < g := by omega
    simpa using Nat.mul_lt_mul_of_pos_right hg1 hm_pos
  have hval : ((m : Nat) : ZMod (g * m)).val = m := ZMod.val_natCast_of_lt hlt
  refine hprim ((m : Nat) : ZMod (g * m)) ?_ ?_
  · rw [hval]
    exact hm_pos
  · funext i
    simp only [powWord_rotate_m (g := g) w i]

/-- (3) A primitive cyclic word is not a rotation of a proper power. -/
theorem not_rotation_of_primitive {m g : ℕ} [NeZero m] [NeZero g]
    {w : ZMod m → β} {S : ZMod (g * m) → β}
    (hS : IsPrimitive S) (hg : 2 ≤ g) :
    ¬ ∃ r : ZMod (g * m), S = fun i => powWord (g := g) w (i + r) := by
  rintro ⟨r, hr⟩
  refine pow_not_primitive (g := g) (w := w) hg ?_
  intro r' hr' hfix
  refine hS r' hr' ?_
  funext i
  simp only [hr]
  have := congr_fun hfix (i + r)
  simpa [add_assoc, add_left_comm, add_comm] using this

end AssemblyP1.SpectrumPower
