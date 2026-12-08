import Mathlib
import AssemblyP1.SourceFaithfulIs
import AssemblyP1.ResearchQuestions

set_option autoImplicit false

/-!
# Linear minimal rotation for the clean no-junction representative (#506)

Clean model only. In the no-junction case the support is a simple directed
cycle and every edge has the same count, so any edge works statistically.
For canonicity the representative must be the lexicographically least
length-`L` circular window, not an arbitrary classical choice and not an
`O(h·L)` scan comparing all windows.

This module implements Booth's two-candidate elimination over the actual
indexed genome (`Fin h → DNA`, i.e. `D.sym`) with fuel `3 * h`:

* at most two letter comparisons per step, at most `3 * h` steps
  (`booth_done`), and at most `6 * h` comparisons (`booth_comps_linear`);
* the returned index is the least rotation (`booth_minimal`);
* when `L ≤ h` its first `L` letters are the least circular `L`-window
  (`booth_window_least`), hence a linear-time canonical no-junction choice.

No noisy extensions. No full builds: check with the shared cached oleans.
-/

namespace AssemblyP1.CleanMinRotation

open AssemblyP1.SourceFaithfulIs AssemblyP1.ResearchQuestions

/-- Circular access into an indexed genome row. -/
def get {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (i k : ℕ) : DNA :=
  s ⟨(i + k) % h, Nat.mod_lt _ hpos⟩

/-- Full circular rotation as a list. -/
def rotWord {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (i : ℕ) : List DNA :=
  List.ofFn (fun d : Fin h => s ⟨(i + d.val) % h, Nat.mod_lt _ hpos⟩)

theorem rotWord_length {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (i : ℕ) :
    (rotWord s hpos i).length = h := List.length_ofFn

theorem rotWord_period {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (i : ℕ) :
    rotWord s hpos (i + h) = rotWord s hpos i := by
  unfold rotWord
  congr 1
  funext d
  congr 1
  apply Fin.ext
  show ((i + h + d.val) % h) = ((i + d.val) % h)
  have : i + h + d.val = (i + d.val) + h := by omega
  rw [this, Nat.add_mod_right]

theorem rotWord_mod {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (i : ℕ) :
    rotWord s hpos i = rotWord s hpos (i % h) := by
  unfold rotWord
  congr 1
  funext d
  congr 1
  apply Fin.ext
  show ((i + d.val) % h) = ((i % h + d.val) % h)
  rw [Nat.mod_add_mod]

theorem rotWord_getElem {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (i p : ℕ)
    (hp : p < h) :
    (rotWord s hpos i)[p]'(by rw [rotWord_length]; exact hp) = get s hpos i p := by
  unfold rotWord get
  rw [List.getElem_ofFn]

theorem get_add {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (i d p : ℕ) :
    get s hpos (i + d) p = get s hpos i (d + p) := by
  unfold get
  congr 1
  apply Fin.ext
  show (((i + d) + p) % h) = ((i + (d + p)) % h)
  congr 1
  omega

/-- Booth state: two candidates and shared-prefix length. -/
structure State where
  i : ℕ
  j : ℕ
  k : ℕ
deriving DecidableEq, Repr

def measure (st : State) : ℕ := st.i + st.j + st.k

def done {h : ℕ} (st : State) : Prop := h ≤ st.i ∨ h ≤ st.j ∨ h ≤ st.k

instance {h : ℕ} (st : State) : Decidable (done (h := h) st) := by
  unfold done
  infer_instance

/-- One Booth step: equality and, only if unequal, a strict letter comparison.
On a full match
(`k + 1 = h`) the larger index is discarded beyond `h` (same minimal value
kept), so termination is always via `i ≥ h ∨ j ≥ h`; `k` never reaches `h`. -/
def next {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (st : State) : State :=
  if get s hpos st.i st.k = get s hpos st.j st.k then
    if st.k + 1 < h then { st with k := st.k + 1 }
    else if st.i < st.j then ⟨st.i, st.j + h, 0⟩ else ⟨st.i + h, st.j, 0⟩
  else if get s hpos st.i st.k < get s hpos st.j st.k then
    if st.j + st.k + 1 ≤ st.i then ⟨st.i, st.i + 1, 0⟩ else ⟨st.i, st.j + st.k + 1, 0⟩
  else
    if st.i + st.k + 1 ≤ st.j then ⟨st.j + 1, st.j, 0⟩ else ⟨st.i + st.k + 1, st.j, 0⟩

def loop {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) : ℕ → State → State
  | 0, st => st
  | fuel + 1, st =>
    if _ : done (h := h) st then st
    else loop s hpos fuel (next s hpos st)

def init : State := ⟨0, 1, 0⟩

def boothMin {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) : ℕ :=
  let st := loop s hpos (3 * h) init
  min st.i st.j

theorem next_measure {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (st : State)
    (hnd : ¬ done (h := h) st) : measure (next s hpos st) ≥ measure st + 1 := by
  have hi : st.i < h := by
    by_contra hc
    exact hnd (Or.inl (by omega))
  have hj : st.j < h := by
    by_contra hc
    exact hnd (Or.inr (Or.inl (by omega)))
  have hk : st.k < h := by
    by_contra hc
    exact hnd (Or.inr (Or.inr (by omega)))
  unfold next measure
  by_cases heq : get s hpos st.i st.k = get s hpos st.j st.k
  · simp only [heq, ↓reduceIte]
    by_cases hkh : st.k + 1 < h
    · simp only [hkh, ↓reduceIte]
      omega
    · simp only [hkh, ↓reduceIte]
      by_cases hij : st.i < st.j
      · simp only [hij, ↓reduceIte]
        omega
      · simp only [hij, ↓reduceIte]
        omega
  · simp only [heq, ↓reduceIte]
    by_cases hlt : get s hpos st.i st.k < get s hpos st.j st.k
    · simp only [hlt, ↓reduceIte]
      by_cases hb : st.j + st.k + 1 ≤ st.i
      · simp only [hb, ↓reduceIte]
        omega
      · simp only [hb, ↓reduceIte]
        omega
    · simp only [hlt, ↓reduceIte]
      by_cases hb : st.i + st.k + 1 ≤ st.j
      · simp only [hb, ↓reduceIte]
        omega
      · simp only [hb, ↓reduceIte]
        omega

theorem loop_done_or_grew {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (fuel : ℕ)
    (st : State) :
    done (h := h) (loop s hpos fuel st) ∨
      measure (loop s hpos fuel st) ≥ measure st + fuel := by
  induction fuel generalizing st with
  | zero =>
    exact Or.inr (by simp [loop, measure])
  | succ fuel ih =>
    unfold loop
    by_cases hd : done (h := h) st
    · rw [dite_eq_left hd]
      exact Or.inl hd
    · rw [dite_eq_right hd]
      rcases ih (next s hpos st) with hdone | hgrow
      · exact Or.inl hdone
      · right
        have hstep := next_measure s hpos st hd
        omega

/-- Linear budget: `3 * h` steps (one comparison each) always finish. -/
theorem booth_done {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) :
    done (h := h) (loop s hpos (3 * h) init) := by
  rcases loop_done_or_grew s hpos (3 * h) init with hdone | hgrow
  · exact hdone
  · by_cases hd : done (h := h) (loop s hpos (3 * h) init)
    · exact hd
    · exfalso
      have hi : (loop s hpos (3 * h) init).i < h := by
        by_contra hc
        exact hd (Or.inl (by omega))
      have hj : (loop s hpos (3 * h) init).j < h := by
        by_contra hc
        exact hd (Or.inr (Or.inl (by omega)))
      have hk : (loop s hpos (3 * h) init).k < h := by
        by_contra hc
        exact hd (Or.inr (Or.inr (by omega)))
      have hmeas : measure (loop s hpos (3 * h) init) < 3 * h := by
        unfold measure
        omega
      have h0 : measure init = 1 := rfl
      omega

/-- The equality test in `next` is always evaluated, and its strict
comparison is evaluated exactly when the two letters differ. -/
def stepComparisons {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h)
    (st : State) : ℕ :=
  if get s hpos st.i st.k = get s hpos st.j st.k then 1 else 2

theorem stepComparisons_le {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h)
    (st : State) : stepComparisons s hpos st ≤ 2 := by
  unfold stepComparisons
  split <;> omega

/-- Instrument the actual loop with a comparison count. In particular,
this counts no comparisons for an already terminated state. -/
def loopCounted {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) :
    ℕ → State → State × ℕ
  | 0, st => (st, 0)
  | fuel + 1, st =>
    if _ : done (h := h) st then (st, 0)
    else
      let r := loopCounted s hpos fuel (next s hpos st)
      (r.1, stepComparisons s hpos st + r.2)

theorem loopCounted_state {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h)
    (fuel : ℕ) (st : State) :
    (loopCounted s hpos fuel st).1 = loop s hpos fuel st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ k ih =>
    simp only [loopCounted, loop]
    split_ifs <;> simp [ih]

theorem loopCounted_le {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h)
    (fuel : ℕ) (st : State) :
    (loopCounted s hpos fuel st).2 ≤ 2 * fuel := by
  induction fuel generalizing st with
  | zero => simp [loopCounted]
  | succ k ih =>
    simp only [loopCounted]
    split_ifs
    · simp
    · have hstep := stepComparisons_le s hpos st
      have hrest := ih (next s hpos st)
      dsimp only
      omega

/-- The comparison count follows the concrete run, not a postulated
linear cost function. Each comparison requires at most two letter accesses. -/
def boothComps {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) : ℕ :=
  (loopCounted s hpos (3 * h) init).2

theorem booth_comps_linear {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) :
    boothComps s hpos ≤ 6 * h := by
  unfold boothComps
  have hbound := loopCounted_le s hpos (3 * h) init
  omega

#print axioms loopCounted_state
#print axioms booth_comps_linear

/-! ## Lex helpers: `take` preserves `≤` -/

theorem take_le_of_lt {α : Type} [LinearOrder α] (a b : List α) (h : a < b) :
    ∀ L, List.take L a ≤ List.take L b := by
  intro L
  induction L generalizing a b with
  | zero => simp
  | succ L ih =>
    cases a with
    | nil =>
      cases htb : List.take (L + 1) b with
      | nil => exact le_rfl
      | cons y ys =>
        exact le_of_lt (List.Lex.nil : ([] : List α) < (y :: ys))
    | cons x xs =>
      cases b with
      | nil =>
        exfalso
        have hlex : List.Lex (· < ·) (x :: xs) ([] : List α) := h
        cases hlex
      | cons y ys =>
        simp only [List.take_succ_cons]
        have hlex : List.Lex (· < ·) (x :: xs) (y :: ys) := h
        cases hlex with
        | rel hxy =>
          exact le_of_lt (List.Lex.rel hxy : (x :: List.take L xs) < (y :: List.take L ys))
        | cons htail =>
          exact List.cons_le_cons x (ih _ _ htail)

theorem take_le_of_le {α : Type} [LinearOrder α] (a b : List α) (h : a ≤ b) :
    ∀ L, List.take L a ≤ List.take L b := by
  rcases le_iff_lt_or_eq.mp h with hlt | rfl
  · exact take_le_of_lt a b hlt
  · intro L; exact le_rfl

/-! ## First-difference gives `Lex` -/

theorem lex_of_prefix {α : Type} [LinearOrder α] (a b : List α)
    (hlen : a.length = b.length) (k : ℕ)
    (hk : k < a.length)
    (heq : ∀ p (hp : p < a.length), p < k → a[p]'hp = b[p]'(hlen ▸ hp))
    (hlt : a[k]'hk < b[k]'(hlen ▸ hk)) : a < b := by
  induction k generalizing a b with
  | zero =>
    cases a with
    | nil =>
      simp at hk
    | cons x xs =>
      cases b with
      | nil =>
        simp at hlen
      | cons y ys =>
        have hxy : x < y := by
          have he := hlt
          simp only [List.getElem_cons_zero] at he
          exact he
        exact List.Lex.rel hxy
  | succ k ih =>
    cases a with
    | nil =>
      simp at hk
    | cons x xs =>
      cases b with
      | nil =>
        simp at hlen
      | cons y ys =>
        have hlenT : xs.length = ys.length := by simp at hlen; exact hlen
        have hxy : x = y := by
          have h0 : (0 : ℕ) < (x :: xs).length := by simp
          have he := heq 0 h0 (by omega)
          simp only [List.getElem_cons_zero] at he
          exact he
        subst hxy
        have htail : xs < ys := by
          apply ih xs ys hlenT (by simp at hk; omega)
          · intro p hp hp_lt
            have hpS : p + 1 < (x :: xs).length := by simp; omega
            have he := heq (p+1) hpS (by omega)
            simp only [List.getElem_cons_succ] at he
            exact he
          · have he := hlt
            simp only [List.getElem_cons_succ] at he
            exact he
        exact List.Lex.cons htail

/-! ## Two-candidate elimination is sound -/

theorem rot_lt_of_eq_lt {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h)
    (i j k : ℕ) (hk : k < h)
    (heq : ∀ p, p < k → get s hpos i p = get s hpos j p)
    (hlt : get s hpos i k < get s hpos j k)
    (d : ℕ) (hd : d ≤ k) :
    rotWord s hpos (i + d) < rotWord s hpos (j + d) := by
  have hlen : (rotWord s hpos (i + d)).length = (rotWord s hpos (j + d)).length := by
    rw [rotWord_length, rotWord_length]
  apply lex_of_prefix _ _ hlen (k - d) (by rw [rotWord_length]; omega)
  · intro p hp hp_lt
    have hp_h : p < h := by rw [rotWord_length] at hp; exact hp
    have hdp : d + p < k := by omega
    have he := heq (d + p) hdp
    have hl : (rotWord s hpos (i + d))[p]'hp = get s hpos (i + d) p := by
      have := rotWord_getElem s hpos (i + d) p hp_h
      exact this
    have hr : (rotWord s hpos (j + d))[p]'(hlen ▸ hp) = get s hpos (j + d) p := by
      have := rotWord_getElem s hpos (j + d) p hp_h
      exact this
    rw [hl, hr, get_add, get_add]
    exact he
  · have hp_h : k - d < h := by omega
    have hl : (rotWord s hpos (i + d))[k - d]'(by simp [rotWord_length]; exact hp_h) =
        get s hpos (i + d) (k - d) := rotWord_getElem s hpos (i + d) (k - d) hp_h
    have hr : (rotWord s hpos (j + d))[k - d]'(by simp [rotWord_length]; exact hp_h) =
        get s hpos (j + d) (k - d) := rotWord_getElem s hpos (j + d) (k - d) hp_h
    rw [hl, hr]
    have h1 : get s hpos (i + d) (k - d) = get s hpos i k := by
      unfold get
      congr 1
      apply Fin.ext
      show (((i + d) + (k - d)) % h) = (((i + k) % h))
      congr 1
      omega
    have h2 : get s hpos (j + d) (k - d) = get s hpos j k := by
      unfold get
      congr 1
      apply Fin.ext
      show (((j + d) + (k - d)) % h) = (((j + k) % h))
      congr 1
      omega
    rw [h1, h2]
    exact hlt

/-- Eliminated starts are strictly non-minimal (witnessed by the winner's shift). -/
theorem elim_nonmin {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h)
    (i j k d t : ℕ) (hk : k < h)
    (heq : ∀ p, p < k → get s hpos i p = get s hpos j p)
    (hlt : get s hpos i k < get s hpos j k)
    (hd : d ≤ k) (ht : t = j + d) (hth : t < h) :
    ∃ u, u < h ∧ rotWord s hpos u < rotWord s hpos t := by
  refine ⟨(i + d) % h, Nat.mod_lt _ hpos, ?_⟩
  have hlt' := rot_lt_of_eq_lt s hpos i j k hk heq hlt d hd
  rw [rotWord_mod s hpos (i + d), rotWord_mod s hpos (j + d)] at hlt'
  have htmod : t % h = t := Nat.mod_eq_of_lt hth
  have hmod : (j + d) % h = t % h := by rw [← ht]
  rw [hmod, htmod] at hlt'
  exact hlt'

/-- Full rotations agree when all letters agree. -/
theorem rotWord_eq_of_get_eq {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h)
    (i j : ℕ) (heq : ∀ p, p < h → get s hpos i p = get s hpos j p) :
    rotWord s hpos i = rotWord s hpos j := by
  apply List.ext_getElem
  · rw [rotWord_length, rotWord_length]
  · intro p hp1 hp2
    have hp_h : p < h := by rw [rotWord_length] at hp1; exact hp1
    have hl := rotWord_getElem s hpos i p hp_h
    have hr := rotWord_getElem s hpos j p hp_h
    rw [hl, hr]
    exact heq p hp_h

/-- Period from a full match. -/
theorem full_period {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h)
    (i j : ℕ) (hi : i < h) (hj : j < h) (hij : i < j)
    (hfull : ∀ p, p < h → get s hpos i p = get s hpos j p) :
    ∀ u : Fin h, s u = s ⟨(u.val + (j - i)) % h, Nat.mod_lt _ hpos⟩ := by
  intro u
  have hex : ∃ p, p < h ∧ (i + p) % h = u.val := by
    refine ⟨(u.val + h - i) % h, Nat.mod_lt _ hpos, ?_⟩
    have hu_lt : u.val < h := u.isLt
    have h_i_le : i ≤ u.val + h := by omega
    calc (i + ((u.val + h - i) % h)) % h
        = (((u.val + h - i) % h) + i) % h := by rw [Nat.add_comm]
      _ = ((u.val + h - i) + i) % h := by rw [Nat.mod_add_mod]
      _ = (u.val + h) % h := by
          have e : (u.val + h - i) + i = u.val + h := by omega
          rw [e]
      _ = u.val % h := by rw [Nat.add_mod_right]
      _ = u.val := by rw [Nat.mod_eq_of_lt hu_lt]
  obtain ⟨p, hp_lt, hp_eq⟩ := hex
  have he := hfull p hp_lt
  unfold get at he
  have e1 : (⟨((i + p) % h), Nat.mod_lt _ hpos⟩ : Fin h) = u := by
    apply Fin.ext
    exact hp_eq
  have eji : j = i + (j - i) := by omega
  have hji_lt : j - i < h := by omega
  have e2 : ((j + p) % h) = ((u.val + (j - i)) % h) := by
    calc ((j + p) % h) = (((i + (j - i)) + p) % h) := by rw [← eji]
      _ = (((i + p) + (j - i)) % h) := by congr 1; omega
      _ = ((((i + p) % h) + ((j - i) % h)) % h) := by rw [Nat.add_mod]
      _ = ((((i + p) % h) + (j - i)) % h) := by
          rw [Nat.mod_eq_of_lt hji_lt]
      _ = ((u.val + (j - i)) % h) := by rw [hp_eq]
  rw [e1] at he
  have he2 : (⟨((j + p) % h), Nat.mod_lt _ hpos⟩ : Fin h) =
      (⟨((u.val + (j - i)) % h), Nat.mod_lt _ hpos⟩ : Fin h) := by
    apply Fin.ext
    exact e2
  rw [he2] at he
  exact he

theorem rotWord_shift_period {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h)
    (i j : ℕ) (hi : i < h) (hj : j < h) (hij : i < j)
    (hfull : ∀ p, p < h → get s hpos i p = get s hpos j p)
    (t : ℕ) (ht_ge : j - i ≤ t) (ht_lt : t < h) :
    rotWord s hpos (t - (j - i)) = rotWord s hpos t := by
  have hper := full_period s hpos i j hi hj hij hfull
  apply List.ext_getElem
  · rw [rotWord_length, rotWord_length]
  · intro p hp1 hp2
    have hp_h : p < h := by rw [rotWord_length] at hp1; exact hp1
    have hl := rotWord_getElem s hpos (t - (j - i)) p hp_h
    have hr := rotWord_getElem s hpos t p hp_h
    rw [hl, hr]
    have e_val : ((((t - (j - i) + p) % h) + (j - i)) % h) = ((t + p) % h) := by
      have e : ((t - (j - i) + p) + (j - i)) = t + p := by omega
      calc ((((t - (j - i) + p) % h) + (j - i)) % h)
          = ((((t - (j - i) + p) + (j - i)) % h)) := by rw [Nat.mod_add_mod]
        _ = (((t + p) % h)) := by rw [e]
    have hper_u := hper ⟨(((t - (j - i) + p) % h)), Nat.mod_lt _ hpos⟩
    have e_fin : (⟨((((t - (j - i) + p) % h) + (j - i)) % h), Nat.mod_lt _ hpos⟩ : Fin h) =
        (⟨(((t + p) % h)), Nat.mod_lt _ hpos⟩ : Fin h) := by
      apply Fin.ext
      exact e_val
    exact hper_u.trans (congrArg s e_fin)

/-! ## Least minimal index (for the correctness invariant) -/

def minVal {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) : List DNA :=
  (Finset.image (rotWord s hpos) (Finset.range h)).min'
    (by
      rw [Finset.image_nonempty]
      exact ⟨0, Finset.mem_range.mpr hpos⟩)

theorem minVal_mem {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) :
    minVal s hpos ∈ Finset.image (rotWord s hpos) (Finset.range h) :=
  Finset.min'_mem _ _

theorem minVal_le {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (v : List DNA)
    (hv : v ∈ Finset.image (rotWord s hpos) (Finset.range h)) :
    minVal s hpos ≤ v :=
  Finset.min'_le _ _ hv

def mStarPred {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (m : ℕ) : Prop :=
  m < h ∧ rotWord s hpos m = minVal s hpos

instance {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) :
    DecidablePred (mStarPred s hpos) := by
  unfold mStarPred
  infer_instance

theorem mStar_exists {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) :
    ∃ m, mStarPred s hpos m := by
  obtain ⟨m, hm_range, hm_eq⟩ := Finset.mem_image.mp (minVal_mem s hpos)
  have hm_lt : m < h := Finset.mem_range.mp hm_range
  exact ⟨m, hm_lt, hm_eq⟩

noncomputable def mStar {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) : ℕ :=
  Nat.find (mStar_exists s hpos)

theorem mStar_lt {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) :
    mStar s hpos < h :=
  (Nat.find_spec (mStar_exists s hpos)).1

theorem mStar_eq {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) :
    rotWord s hpos (mStar s hpos) = minVal s hpos :=
  (Nat.find_spec (mStar_exists s hpos)).2

theorem mStar_least {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (t : ℕ)
    (ht : mStarPred s hpos t) : mStar s hpos ≤ t :=
  Nat.find_min' (mStar_exists s hpos) ht

theorem mStar_minimal {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (t : ℕ)
    (ht : t < h) :
    rotWord s hpos (mStar s hpos) ≤ rotWord s hpos t := by
  rw [mStar_eq]
  apply minVal_le
  exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩

theorem ne_mStar_of_elim {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h)
    (i j k d t : ℕ) (hk : k < h)
    (heq : ∀ p, p < k → get s hpos i p = get s hpos j p)
    (hlt : get s hpos i k < get s hpos j k)
    (hd : d ≤ k) (ht : t = j + d) (hth : t < h) (hne_ti : t ≠ i) :
    t ≠ mStar s hpos := by
  intro htm
  obtain ⟨u, hu_lt, hu_lt_rot⟩ := elim_nonmin s hpos i j k d t hk heq hlt hd ht hth
  rw [htm] at hu_lt_rot
  have hle := mStar_minimal s hpos u hu_lt
  exact absurd (lt_of_lt_of_le hu_lt_rot hle) (lt_irrefl _)

/-- Prefix agreement invariant. -/
def Pref {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (st : State) : Prop :=
  ∀ p, p < st.k → get s hpos st.i p = get s hpos st.j p

theorem pref_init {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) : Pref s hpos init := by
  intro p hp
  simp [init] at hp

theorem pref_next {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (st : State)
    (hnd : ¬ done (h := h) st) (hpref : Pref s hpos st) :
    Pref s hpos (next s hpos st) := by
  unfold next
  by_cases heq : get s hpos st.i st.k = get s hpos st.j st.k
  · simp only [heq, ↓reduceIte]
    by_cases hkh : st.k + 1 < h
    · simp only [hkh, ↓reduceIte]
      intro p hp
      simp only
      by_cases hpk : p < st.k
      · exact hpref p hpk
      · have hp' : p < st.k + 1 := hp
        have : p = st.k := by omega
        subst this
        exact heq
    · simp only [hkh, ↓reduceIte]
      by_cases hij : st.i < st.j
      · simp only [hij, ↓reduceIte]
        intro p hp
        exact False.elim (Nat.not_lt_zero _ hp)
      · simp only [hij, ↓reduceIte]
        intro p hp
        exact False.elim (Nat.not_lt_zero _ hp)
  · simp only [heq, ↓reduceIte]
    by_cases hlt : get s hpos st.i st.k < get s hpos st.j st.k
    · simp only [hlt, ↓reduceIte]
      by_cases hb : st.j + st.k + 1 ≤ st.i
      · simp only [hb, ↓reduceIte]
        intro p hp
        exact False.elim (Nat.not_lt_zero _ hp)
      · simp only [hb, ↓reduceIte]
        intro p hp
        exact False.elim (Nat.not_lt_zero _ hp)
    · simp only [hlt, ↓reduceIte]
      by_cases hb : st.i + st.k + 1 ≤ st.j
      · simp only [hb, ↓reduceIte]
        intro p hp
        exact False.elim (Nat.not_lt_zero _ hp)
      · simp only [hb, ↓reduceIte]
        intro p hp
        exact False.elim (Nat.not_lt_zero _ hp)

/-- Membership invariant: the least minimal index stays alive. -/
def Mem {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (st : State) : Prop :=
  mStar s hpos = st.i ∨ mStar s hpos = st.j ∨ max st.i st.j ≤ mStar s hpos

theorem mem_init {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) : Mem s hpos init := by
  unfold Mem init
  by_cases h0 : mStar s hpos = 0
  · exact Or.inl h0
  · by_cases h1 : mStar s hpos = 1
    · exact Or.inr (Or.inl h1)
    · right
      have hm := mStar_lt s hpos
      simp only [max_def]
      split
      · omega
      · have : 1 ≤ mStar s hpos := by omega
        omega

theorem mem_next {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (st : State)
    (hnd : ¬ done (h := h) st)
    (hpref : Pref s hpos st)
    (hne : st.i ≠ st.j)
    (hmem : Mem s hpos st) :
    Mem s hpos (next s hpos st) := by
  have hi : st.i < h := by
    by_contra hc
    exact hnd (Or.inl (by omega))
  have hj : st.j < h := by
    by_contra hc
    exact hnd (Or.inr (Or.inl (by omega)))
  have hk : st.k < h := by
    by_contra hc
    exact hnd (Or.inr (Or.inr (by omega)))
  unfold next
  by_cases heq : get s hpos st.i st.k = get s hpos st.j st.k
  · simp only [heq, ↓reduceIte]
    by_cases hkh : st.k + 1 < h
    · simp only [hkh, ↓reduceIte]
      unfold Mem at hmem ⊢
      exact hmem
    · simp only [hkh, ↓reduceIte]
      -- full match: k+1 = h (since k<h and ¬(k+1<h))
      have hkh_eq : st.k + 1 = h := by omega
      have hfull : ∀ p, p < h → get s hpos st.i p = get s hpos st.j p := by
        intro p hp
        by_cases hpk : p < st.k
        · exact hpref p hpk
        · have : p = st.k := by omega
          subst this
          exact heq
      have hrot_eq : rotWord s hpos st.i = rotWord s hpos st.j :=
        rotWord_eq_of_get_eq s hpos st.i st.j hfull
      by_cases hij : st.i < st.j
      · simp only [hij, ↓reduceIte]
        -- new (i, j+h): must show mStar = i (others impossible since ≥h)
        have hmax_new : max st.i (st.j + h) = st.j + h :=
          Nat.max_eq_right (by omega)
        unfold Mem
        rw [hmax_new]
        -- goal: mStar = i ∨ mStar = j+h ∨ j+h ≤ mStar. Last two impossible since mStar<h≤j+h.
        have hm_lt := mStar_lt s hpos
        have hne2 : mStar s hpos ≠ st.j + h := by omega
        have hle_false : ¬ (st.j + h ≤ mStar s hpos) := by omega
        simp only [hne2, hle_false, false_or, or_false]
        -- goal: mStar = i. From old hmem.
        unfold Mem at hmem
        rcases hmem with hmi | hmj | hge
        · exact hmi
        · -- mStar = j: then i also minimal equal, contradicting leastness (i<j)
          exfalso
          have h1 : rotWord s hpos st.j = minVal s hpos := hmj ▸ mStar_eq s hpos
          have hmi_pred : mStarPred s hpos st.i := ⟨hi, by rw [hrot_eq, h1]⟩
          -- Actually rot i = rot j = minVal? Since mStar=j gives rot j = minVal, and rot i = rot j, so rot i = minVal. Good!
          -- Then mStar ≤ i by leastness, but i<j=mStar → contradiction.
          have hle := mStar_least s hpos st.i hmi_pred
          omega
        · -- mStar ≥ maxOld = j (since i<j): if mStar = j, previous case; else mStar>j, then mStar ∈ (j,h) ⊆ elim interval → contradiction via ne_mStar_of_elim.
          have hmax_old : max st.i st.j = st.j := by simp [max_def, hij.le]
          rw [hmax_old] at hge
          by_cases hmj : mStar s hpos = st.j
          · exfalso
            have h1 : rotWord s hpos st.j = minVal s hpos := hmj ▸ mStar_eq s hpos
            have hmi_pred : mStarPred s hpos st.i := ⟨hi, by rw [hrot_eq, h1]⟩
            have hle := mStar_least s hpos st.i hmi_pred
            omega
          · -- mStar > j, use periodicity to get smaller minimal, contradicting leastness.
            have hgt : st.j < mStar s hpos := lt_of_le_of_ne hge (Ne.symm hmj)
            have hd_pos : 0 < st.j - st.i := by omega
            have hd_le : st.j - st.i ≤ mStar s hpos := by omega
            have hth : mStar s hpos < h := mStar_lt s hpos
            have hshift := rotWord_shift_period s hpos st.i st.j hi hj hij hfull
              (mStar s hpos) hd_le hth
            have hmin_eq : rotWord s hpos (mStar s hpos - (st.j - st.i)) =
                minVal s hpos := by
              rw [hshift, mStar_eq s hpos]
            have hpred : mStarPred s hpos (mStar s hpos - (st.j - st.i)) := by
              refine ⟨by omega, hmin_eq⟩
            have hle := mStar_least s hpos _ hpred
            have hlt_small : mStar s hpos - (st.j - st.i) < mStar s hpos := by omega
            omega
      · simp only [hij, ↓reduceIte]
        -- new (i+h, j): must show mStar = j (others impossible since ≥h)
        have hmax_new : max (st.i + h) st.j = st.i + h := by
          apply Nat.max_eq_left
          omega
        unfold Mem
        rw [hmax_new]
        have hm_lt := mStar_lt s hpos
        have hne1 : mStar s hpos ≠ st.i + h := by omega
        have hle_false : ¬ (st.i + h ≤ mStar s hpos) := by omega
        simp only [hne1, hle_false, false_or, or_false]
        -- goal: mStar = j. From old hmem with maxOld = i (since j<i).
        unfold Mem at hmem
        have hmax_old : max st.i st.j = st.i := by
          apply Nat.max_eq_left
          omega
        -- symmetric full match: get j = get i, so rot j = rot i
        have hfull_symm : ∀ p, p < h → get s hpos st.j p = get s hpos st.i p := by
          intro p hp
          exact Eq.symm (hfull p hp)
        have hrot_eq_symm : rotWord s hpos st.j = rotWord s hpos st.i :=
          rotWord_eq_of_get_eq s hpos st.j st.i hfull_symm
        rcases hmem with hmi | hmj | hge
        · -- mStar = i: then j also minimal equal, contradicting leastness (j<i)
          exfalso
          have h1 : rotWord s hpos st.i = minVal s hpos := hmi ▸ mStar_eq s hpos
          have hmj_pred : mStarPred s hpos st.j := ⟨hj, by rw [hrot_eq_symm, h1]⟩
          have hle := mStar_least s hpos st.j hmj_pred
          omega
        · exact hmj
        · rw [hmax_old] at hge
          by_cases hmi : mStar s hpos = st.i
          · exfalso
            have h1 : rotWord s hpos st.i = minVal s hpos := hmi ▸ mStar_eq s hpos
            have hmj_pred : mStarPred s hpos st.j := ⟨hj, by rw [hrot_eq_symm, h1]⟩
            have hle := mStar_least s hpos st.j hmj_pred
            omega
          · -- mStar > i, use periodicity with d = i-j to get smaller minimal
            have hgt : st.i < mStar s hpos := lt_of_le_of_ne hge (Ne.symm hmi)
            have hd_pos : 0 < st.i - st.j := by omega
            have hd_le : st.i - st.j ≤ mStar s hpos := by omega
            have hshift := rotWord_shift_period s hpos st.j st.i hj hi (by omega) hfull_symm
              (mStar s hpos) hd_le (mStar_lt s hpos)
            have hmin_eq : rotWord s hpos (mStar s hpos - (st.i - st.j)) =
                minVal s hpos := by
              rw [hshift, mStar_eq s hpos]
            have hpred : mStarPred s hpos (mStar s hpos - (st.i - st.j)) := by
              refine ⟨by omega, hmin_eq⟩
            have hle := mStar_least s hpos _ hpred
            have hlt_small : mStar s hpos - (st.i - st.j) < mStar s hpos := by omega
            omega
  · simp only [heq, ↓reduceIte]
    by_cases hlt : get s hpos st.i st.k < get s hpos st.j st.k
    · simp only [hlt, ↓reduceIte]
      -- i wins, j eliminated over [j, j+k]
      have helim : ∀ d, d ≤ st.k → ∀ t, t = st.j + d → t < h →
          t ≠ st.i → t ≠ (if st.j + st.k + 1 ≤ st.i then st.i + 1 else st.j + st.k + 1) →
          ∃ u, u < h ∧ rotWord s hpos u < rotWord s hpos t := by
        intro d hd t ht tht hne1 hne2
        refine ⟨(st.i + d) % h, Nat.mod_lt _ hpos, ?_⟩
        have hlt' := rot_lt_of_eq_lt s hpos st.i st.j st.k hk
          (fun p hp => hpref p hp) hlt d hd
        rw [rotWord_mod s hpos (st.i + d), ← ht] at hlt'
        exact hlt'
      -- mStar cannot be eliminated since it is minimal (no strictly smaller)
      unfold Mem at hmem ⊢
      by_cases hb : st.j + st.k + 1 ≤ st.i
      · simp only [hb, ↓reduceIte]
        -- new j = i+1, new max = max(i, i+1) = i+1
        -- old j eliminated (d=0 gives rot i < rot j, so j NonMin)
        -- Suppose mStar eliminated: mStar = j+d for some d≤k or in gap? Show contradiction.
        rcases hmem with hmi | hmj | hge
        · exact Or.inl hmi
        · -- mStar = j: then rot i < rot j = rot mStar, contradicting minimality
          have hcon := rot_lt_of_eq_lt s hpos st.i st.j st.k hk
            (fun p hp => hpref p hp) hlt 0 (by omega)
          have hcon' : rotWord s hpos st.i < rotWord s hpos st.j := by simpa using hcon
          have h1 : rotWord s hpos st.j = minVal s hpos := hmj ▸ mStar_eq s hpos
          have hlt_min : rotWord s hpos st.i < minVal s hpos := h1 ▸ hcon'
          have hle_min : minVal s hpos ≤ rotWord s hpos st.i := by
            apply minVal_le
            exact Finset.mem_image.mpr ⟨st.i, Finset.mem_range.mpr hi, rfl⟩
          exact absurd (lt_of_lt_of_le hlt_min hle_min) (lt_irrefl _)
        · -- mStar ≥ maxOld: show mStar preserved (either =i or ≥ new max)
          by_cases hmi : mStar s hpos = st.i
          · exact Or.inl hmi
          · right
            have hmax_old_le : max st.i st.j ≤ mStar s hpos := hge
            have : max st.i (st.i + 1) ≤ mStar s hpos := by
              simp only [max_def]
              split
              · omega
              · omega
            -- Need max st.i (st.i+1) = st.i+1? Actually max(i,i+1)=i+1.
            -- Show i+1 ≤ mStar? Since maxOld ≤ mStar and maxOld = max(i,j).
            -- If j < i (since j+k+1 ≤ i implies j < i), maxOld = i, so i ≤ mStar.
            -- If mStar ≠ i, then i < mStar (since i ≤ mStar and ≠), so i+1 ≤ mStar. Good!
            have hji : st.j < st.i := by omega
            have hmax_old_eq : max st.i st.j = st.i := by simp [max_def, hji.le]
            rw [hmax_old_eq] at hmax_old_le
            have : st.i < mStar s hpos := lt_of_le_of_ne hmax_old_le (Ne.symm hmi)
            omega
      · simp only [hb, ↓reduceIte]
        -- new j = j+k+1, maxNew = max(i, j+k+1)
        rcases hmem with hmi | hmj | hge
        · exact Or.inl hmi
        · -- mStar = j eliminated as above
          have hcon := rot_lt_of_eq_lt s hpos st.i st.j st.k hk
            (fun p hp => hpref p hp) hlt 0 (by omega)
          have hcon' : rotWord s hpos st.i < rotWord s hpos st.j := by simpa using hcon
          have h1 : rotWord s hpos st.j = minVal s hpos := hmj ▸ mStar_eq s hpos
          have hlt_min : rotWord s hpos st.i < minVal s hpos := h1 ▸ hcon'
          have hle_min : minVal s hpos ≤ rotWord s hpos st.i := by
            apply minVal_le
            exact Finset.mem_image.mpr ⟨st.i, Finset.mem_range.mpr hi, rfl⟩
          exact absurd (lt_of_lt_of_le hlt_min hle_min) (lt_irrefl _)
        · -- mStar ≥ maxOld: show mStar = i ∨ mStar = j' ∨ maxNew ≤ mStar.
          -- Here j' = j+k+1, maxNew = max(i, j') = j' (since ¬(j' ≤ i) i.e. j' > i from hb false).
          have hji_lt : st.i < st.j + st.k + 1 := by omega
          have hmax_new_eq : max st.i (st.j + st.k + 1) = st.j + st.k + 1 := by
            apply Nat.max_eq_right
            omega
          by_cases hmi : mStar s hpos = st.i
          · exact Or.inl hmi
          · -- mStar ≠ i. If mStar < j', then mStar ∈ [maxOld, j') ⊆ elim interval → contradiction via ne_mStar.
            -- Else mStar ≥ j' = maxNew, giving third disjunct.
            by_cases hlt_new : mStar s hpos < st.j + st.k + 1
            · -- gap: maxOld ≤ mStar < j', with mStar ≠ i. Show mStar = j+d, d≤k, then ne_mStar gives False.
              exfalso
              have hmax_old_ge_j : st.j ≤ max st.i st.j := Nat.le_max_right _ _
              have hm_ge_j : st.j ≤ mStar s hpos := le_trans hmax_old_ge_j hge
              have hd_le : mStar s hpos - st.j ≤ st.k := by omega
              have ht_eq : mStar s hpos = st.j + (mStar s hpos - st.j) := by
                have : st.j ≤ mStar s hpos := hm_ge_j
                omega
              have hth : mStar s hpos < h := mStar_lt s hpos
              exact absurd rfl (ne_mStar_of_elim s hpos st.i st.j st.k
                (mStar s hpos - st.j) (mStar s hpos) hk
                (fun p hp => hpref p hp) hlt hd_le ht_eq hth hmi)
            · -- mStar ≥ j' = maxNew, giving third disjunct (maxNew ≤ mStar).
              right
              rw [hmax_new_eq]
              omega
    · simp only [hlt, ↓reduceIte]
      -- j wins (greater): get j k < get i k, i eliminated over [i, i+k]. Symmetric to i-wins.
      have hlt' : get s hpos st.j st.k < get s hpos st.i st.k := by
        rcases lt_trichotomy (get s hpos st.i st.k) (get s hpos st.j st.k) with h | h | h
        · exact absurd h hlt
        · exact absurd h heq
        · exact h
      have hpref_symm : ∀ p, p < st.k → get s hpos st.j p = get s hpos st.i p := by
        intro p hp
        exact Eq.symm (hpref p hp)
      have helim_symm : ∀ d, d ≤ st.k → ∀ t, t = st.i + d → t < h →
          t ≠ st.j → t ≠ (if st.i + st.k + 1 ≤ st.j then st.j + 1 else st.i + st.k + 1) →
          ∃ u, u < h ∧ rotWord s hpos u < rotWord s hpos t := by
        intro d hd t ht tht hne1 hne2
        refine ⟨(st.j + d) % h, Nat.mod_lt _ hpos, ?_⟩
        have hlt'' := rot_lt_of_eq_lt s hpos st.j st.i st.k hk
          hpref_symm hlt' d hd
        rw [rotWord_mod s hpos (st.j + d), ← ht] at hlt''
        exact hlt''
      unfold Mem at hmem ⊢
      by_cases hb : st.i + st.k + 1 ≤ st.j
      · simp only [hb, ↓reduceIte]
        -- new i = j+1, new max = max(j+1, j) = j+1. Old j kept? Actually new (j+1, j), keeps j.
        rcases hmem with hmi | hmj | hge
        · -- mStar = i eliminated (d=0 gives rot j < rot i)
          exfalso
          have hcon := rot_lt_of_eq_lt s hpos st.j st.i st.k hk hpref_symm hlt' 0 (by omega)
          have hcon' : rotWord s hpos st.j < rotWord s hpos st.i := by simpa using hcon
          have h1 : rotWord s hpos st.i = minVal s hpos := hmi ▸ mStar_eq s hpos
          have hlt_min : rotWord s hpos st.j < minVal s hpos := h1 ▸ hcon'
          have hle_min : minVal s hpos ≤ rotWord s hpos st.j := by
            apply minVal_le
            exact Finset.mem_image.mpr ⟨st.j, Finset.mem_range.mpr hj, rfl⟩
          exact absurd (lt_of_lt_of_le hlt_min hle_min) (lt_irrefl _)
        · exact Or.inr (Or.inl hmj)
        · -- mStar ≥ maxOld: show preserved (either =j or ≥ new max=j+1)
          by_cases hmj : mStar s hpos = st.j
          · exact Or.inr (Or.inl hmj)
          · right
            have hmax_old_le : max st.i st.j ≤ mStar s hpos := hge
            have hji : st.i < st.j := by omega
            have hmax_old_eq : max st.i st.j = st.j := by simp [max_def, hji.le]
            rw [hmax_old_eq] at hmax_old_le
            have : st.j < mStar s hpos := lt_of_le_of_ne hmax_old_le (Ne.symm hmj)
            omega
      · simp only [hb, ↓reduceIte]
        -- new i = i+k+1, maxNew = max(i+k+1, j)
        rcases hmem with hmi | hmj | hge
        · -- mStar = i eliminated
          exfalso
          have hcon := rot_lt_of_eq_lt s hpos st.j st.i st.k hk hpref_symm hlt' 0 (by omega)
          have hcon' : rotWord s hpos st.j < rotWord s hpos st.i := by simpa using hcon
          have h1 : rotWord s hpos st.i = minVal s hpos := hmi ▸ mStar_eq s hpos
          have hlt_min : rotWord s hpos st.j < minVal s hpos := h1 ▸ hcon'
          have hle_min : minVal s hpos ≤ rotWord s hpos st.j := by
            apply minVal_le
            exact Finset.mem_image.mpr ⟨st.j, Finset.mem_range.mpr hj, rfl⟩
          exact absurd (lt_of_lt_of_le hlt_min hle_min) (lt_irrefl _)
        · exact Or.inr (Or.inl hmj)
        · -- mStar ≥ maxOld: need mStar = j ∨ mStar = i' ∨ maxNew ≤ mStar, with i' = i+k+1.
          have hmax_new_eq : max (st.i + st.k + 1) st.j = st.i + st.k + 1 := by
            apply Nat.max_eq_left
            omega
          by_cases hmj : mStar s hpos = st.j
          · exact Or.inr (Or.inl hmj)
          · by_cases hlt_new : mStar s hpos < st.i + st.k + 1
            · exfalso
              have hmax_old_ge_i : st.i ≤ max st.i st.j := Nat.le_max_left _ _
              have hm_ge_i : st.i ≤ mStar s hpos := le_trans hmax_old_ge_i hge
              have hd_le : mStar s hpos - st.i ≤ st.k := by omega
              have ht_eq : mStar s hpos = st.i + (mStar s hpos - st.i) := by
                have : st.i ≤ mStar s hpos := hm_ge_i
                omega
              have hth : mStar s hpos < h := mStar_lt s hpos
              exact absurd rfl (ne_mStar_of_elim s hpos st.j st.i st.k
                (mStar s hpos - st.i) (mStar s hpos) hk
                hpref_symm hlt' hd_le ht_eq hth hmj)
            · right
              rw [hmax_new_eq]
              omega

/-- Distinctness is preserved (needed for `mem_next`). -/
theorem ne_next {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (st : State)
    (hnd : ¬ done (h := h) st) (hne : st.i ≠ st.j) :
    (next s hpos st).i ≠ (next s hpos st).j := by
  have hi : st.i < h := by
    by_contra hc
    exact hnd (Or.inl (by omega))
  have hj : st.j < h := by
    by_contra hc
    exact hnd (Or.inr (Or.inl (by omega)))
  unfold next
  by_cases heq : get s hpos st.i st.k = get s hpos st.j st.k
  · simp only [heq, ↓reduceIte]
    by_cases hkh : st.k + 1 < h
    · simp only [hkh, ↓reduceIte]
      exact hne
    · simp only [hkh, ↓reduceIte]
      by_cases hij : st.i < st.j
      · simp only [hij, ↓reduceIte]
        omega
      · simp only [hij, ↓reduceIte]
        omega
  · simp only [heq, ↓reduceIte]
    by_cases hlt : get s hpos st.i st.k < get s hpos st.j st.k
    · simp only [hlt, ↓reduceIte]
      by_cases hb : st.j + st.k + 1 ≤ st.i
      · simp only [hb, ↓reduceIte]
        omega
      · simp only [hb, ↓reduceIte]
        omega
    · simp only [hlt, ↓reduceIte]
      by_cases hb : st.i + st.k + 1 ≤ st.j
      · simp only [hb, ↓reduceIte]
        omega
      · simp only [hb, ↓reduceIte]
        omega

/-- `k` stays below `h` (so `done` is always via `i`/`j`). -/
theorem k_lt_next {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (st : State)
    (hnd : ¬ done (h := h) st) :
    (next s hpos st).k < h := by
  unfold next
  by_cases heq : get s hpos st.i st.k = get s hpos st.j st.k
  · simp only [heq, ↓reduceIte]
    by_cases hkh : st.k + 1 < h
    · simp only [hkh, ↓reduceIte]
    · simp only [hkh, ↓reduceIte]
      by_cases hij : st.i < st.j
      · simp only [hij, ↓reduceIte]
        exact hpos
      · simp only [hij, ↓reduceIte]
        exact hpos
  · simp only [heq, ↓reduceIte]
    by_cases hlt : get s hpos st.i st.k < get s hpos st.j st.k
    · simp only [hlt, ↓reduceIte]
      by_cases hb : st.j + st.k + 1 ≤ st.i
      · simp only [hb, ↓reduceIte]
        exact hpos
      · simp only [hb, ↓reduceIte]
        exact hpos
    · simp only [hlt, ↓reduceIte]
      by_cases hb : st.i + st.k + 1 ≤ st.j
      · simp only [hb, ↓reduceIte]
        exact hpos
      · simp only [hb, ↓reduceIte]
        exact hpos

theorem ne_init {h : ℕ} (_hpos : 0 < h) : init.i ≠ init.j := by
  decide

theorem k_lt_init {h : ℕ} (hpos : 0 < h) : (init).k < h := by
  unfold init
  omega

/-- All invariants hold for the fuel-bounded run from any start satisfying them. -/
theorem loop_pref {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (fuel : ℕ) (st : State)
    (hpref : Pref s hpos st) :
    Pref s hpos (loop s hpos fuel st) := by
  induction fuel generalizing st with
  | zero =>
    simpa [loop] using hpref
  | succ fuel ih =>
    unfold loop
    by_cases hd : done (h := h) st
    · rw [dite_eq_left hd]
      exact hpref
    · rw [dite_eq_right hd]
      exact ih _ (pref_next s hpos st hd hpref)

theorem loop_ne {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (fuel : ℕ) (st : State)
    (hne : st.i ≠ st.j) :
    (loop s hpos fuel st).i ≠ (loop s hpos fuel st).j := by
  induction fuel generalizing st with
  | zero =>
    simpa [loop] using hne
  | succ fuel ih =>
    unfold loop
    by_cases hd : done (h := h) st
    · rw [dite_eq_left hd]
      exact hne
    · rw [dite_eq_right hd]
      exact ih _ (ne_next s hpos st hd hne)

theorem loop_k_lt {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (fuel : ℕ) (st : State)
    (hk : st.k < h) :
    (loop s hpos fuel st).k < h := by
  induction fuel generalizing st with
  | zero =>
    simpa [loop] using hk
  | succ fuel ih =>
    unfold loop
    by_cases hd : done (h := h) st
    · rw [dite_eq_left hd]
      exact hk
    · rw [dite_eq_right hd]
      exact ih _ (k_lt_next s hpos st hd)

theorem loop_mem {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (fuel : ℕ) (st : State)
    (hpref : Pref s hpos st) (hne : st.i ≠ st.j) (hmem : Mem s hpos st) :
    Mem s hpos (loop s hpos fuel st) := by
  induction fuel generalizing st with
  | zero =>
    simpa [loop] using hmem
  | succ fuel ih =>
    unfold loop
    by_cases hd : done (h := h) st
    · rw [dite_eq_left hd]
      exact hmem
    · rw [dite_eq_right hd]
      exact ih _ (pref_next s hpos st hd hpref) (ne_next s hpos st hd hne)
        (mem_next s hpos st hd hpref hne hmem)

/-- The executable Booth index equals the least minimal index. -/
theorem booth_eq_mStar {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) :
    boothMin s hpos = mStar s hpos := by
  unfold boothMin
  set st := loop s hpos (3 * h) init with hst
  have hdone : done (h := h) st := booth_done s hpos
  have hmem : Mem s hpos st :=
    loop_mem s hpos _ _ (pref_init s hpos) (ne_init hpos) (mem_init s hpos)
  have hk_lt : st.k < h :=
    loop_k_lt s hpos _ _ (k_lt_init hpos)
  -- done = i≥h ∨ j≥h (k≥h impossible since k<h)
  have h_or : h ≤ st.i ∨ h ≤ st.j := by
    rcases hdone with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · omega
  have hm_lt := mStar_lt s hpos
  -- max(i,j) ≥ h > mStar, so third disjunct impossible
  have hmax_ge : h ≤ max st.i st.j := by
    rcases h_or with h | h
    · exact le_trans h (Nat.le_max_left _ _)
    · exact le_trans h (Nat.le_max_right _ _)
  have hmax_not_le : ¬ (max st.i st.j ≤ mStar s hpos) := by omega
  unfold Mem at hmem
  simp only [hmax_not_le, or_false] at hmem
  -- hmem : mStar = i ∨ mStar = j
  rcases hmem with hmi | hmj
  · -- mStar = i: then i < h (since mStar<h), so j ≥ h (since done via i≥h ∨ j≥h and i<h)? Actually mStar=i<h, so i<h, hence j≥h (since done i≥h ∨ j≥h and i<h → j≥h). Good! Then min(i,j)=i=mStar.
    have hi_lt : st.i < h := by rw [← hmi]; exact hm_lt
    have hj_ge : h ≤ st.j := by
      rcases h_or with h | h
      · -- i≥h contradicts i<h (since mStar=i<h)
        omega
      · exact h
    have hmin_eq : min st.i st.j = mStar s hpos := by
      rw [hmi]
      apply Nat.min_eq_left
      omega
    exact hmin_eq
  · -- mStar = j: symmetric, i ≥ h, min = j = mStar.
    have hj_lt : st.j < h := by rw [← hmj]; exact hm_lt
    have hi_ge : h ≤ st.i := by
      rcases h_or with h | h
      · exact h
      · omega
    have hmin_eq : min st.i st.j = mStar s hpos := by
      rw [hmj]
      apply Nat.min_eq_right
      omega
    exact hmin_eq

/-- The executable index is below `h` (genuine circular start). -/
theorem booth_lt {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) : boothMin s hpos < h := by
  rw [booth_eq_mStar s hpos]
  exact mStar_lt s hpos

/-- Minimum: the Booth rotation is lex-least among full rotations. -/
theorem booth_minimal {h : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (t : ℕ) (ht : t < h) :
    rotWord s hpos (boothMin s hpos) ≤ rotWord s hpos t := by
  rw [booth_eq_mStar s hpos]
  exact mStar_minimal s hpos t ht

theorem take_le_of_lt' {α : Type} [LinearOrder α] (a b : List α) (h : a < b) (L : ℕ) :
    List.take L a ≤ List.take L b :=
  take_le_of_lt a b h L

theorem take_le_of_le' {α : Type} [LinearOrder α] (a b : List α) (h : a ≤ b) (L : ℕ) :
    List.take L a ≤ List.take L b :=
  take_le_of_le a b h L

/-- The first `L` letters of the minimal rotation are the least `L`-window when `L ≤ h`. -/
theorem booth_window_least {h L : ℕ} (s : Fin h → DNA) (hpos : 0 < h) (hL : L ≤ h)
    (t : ℕ) (ht : t < h) :
    (rotWord s hpos (boothMin s hpos)).take L ≤ (rotWord s hpos t).take L := by
  apply take_le_of_le _ _ (booth_minimal s hpos t ht)

/-- Genome version: `List.ofFn (D.window L r)` is the length-`L` circular window. -/
theorem genome_window_eq_take {D : DNAGenome} {L : ℕ} (hL : L ≤ D.len)
    (r : Fin D.len) :
    List.ofFn (D.window L r) =
      (rotWord D.sym D.len_pos r.val).take L := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_take, rotWord_length]
    omega
  · intro i h1 h2
    have hiL : i < L := by simpa only [List.length_ofFn] using h1
    have hi_lt : i < D.len := hiL.trans_le hL
    rw [List.getElem_take, List.getElem_ofFn]
    rw [rotWord_getElem D.sym D.len_pos r.val i hi_lt]
    rfl

/-- Clean no-junction representative: linear-time least `L`-window. -/
theorem booth_genome_least {D : DNAGenome} {L : ℕ} (hL : L ≤ D.len)
    (r : Fin D.len) :
    let m := boothMin D.sym D.len_pos
    let r0 : Fin D.len := ⟨m, booth_lt D.sym D.len_pos⟩
    List.ofFn (D.window L r0) ≤ List.ofFn (D.window L r) := by
  intro m r0
  rw [genome_window_eq_take hL r0, genome_window_eq_take hL r]
  exact booth_window_least D.sym D.len_pos hL r.val r.isLt

#print axioms booth_done
#print axioms booth_minimal
#print axioms booth_lt
#print axioms booth_genome_least

end AssemblyP1.CleanMinRotation
