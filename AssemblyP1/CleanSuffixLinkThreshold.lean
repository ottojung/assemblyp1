import Mathlib.Tactic

/-!
# Suffix-link threshold mapping (Milestone 1, #506)

Source: `docs/research/clean-linear-all-lengths-506.md` §3, per-candidate
graph extraction.  For a candidate circular word of length `h` we index the
doubled word of length `2h` once, and then read off the type of every length
`L` and length `L-1` window by a *suffix-link threshold query*: from the state
of the prefix ending at the window, follow suffix links until the state whose
interval `(len (link v), len v]` contains the window length.

This module isolates the order-theoretic core, with no automaton
implementation detail:

* `LinkForest` is the abstract suffix-link structure: a root, lengths that
  strictly decrease along every non-root link, and the root fixed by its own
  link.  Nothing here assumes that the links come from a suffix automaton.
* `Ancestor` is "reachable by following links"; `IsThreshold v u ell` says
  `u` is the deepest ancestor of `v` whose length is still at least `ell`.
* `exists_threshold` and `threshold_unique` show that this state exists and
  is unique whenever `ell ≤ len v`; `threshold` is that state.
* `threshold_link_lt` is the key threshold-mapping invariant:
  `len (link (threshold v ell)) < ell ≤ len (threshold v ell)`.
* `threshold_ancestor_of_le` records monotonicity in `ell`.
* `IsSubstringIndex` is the representation contract of a suffix automaton
  (`Rep`): state `v` represents precisely the suffixes of `longest v` whose
  lengths lie in `(len (link v), len v]`, and a string determines its state.
  Under this contract, two windows of the *same* length have the same
  threshold state exactly when the windows are equal
  (`window_eq_iff_of_threshold_eq`).

The contract is deliberately explicit: everything below it is proved, while
the concrete automaton construction that discharges it is a separate module.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanSuffixLinkThreshold

variable {N : ℕ}

/-- Abstract suffix-link forest.  `len` is the longest-string length of a
state and `link` its suffix link; away from the root the length strictly
decreases. -/
structure LinkForest (N : ℕ) where
  len : Fin N → ℕ
  link : Fin N → Fin N
  root : Fin N
  len_root : len root = 0
  link_root : link root = root
  len_link_lt : ∀ v, v ≠ root → len (link v) < len v

namespace LinkForest

variable (F : LinkForest N)

/-- `u` is an ancestor of `v`: following links from `v` reaches `u`. -/
def Ancestor (u v : Fin N) : Prop := ∃ k : ℕ, F.link^[k] v = u

theorem ancestor_refl (v : Fin N) : F.Ancestor v v := ⟨0, rfl⟩

theorem ancestor_link (v : Fin N) : F.Ancestor (F.link v) v := ⟨1, rfl⟩

theorem ancestor_trans {u v w : Fin N} (huv : F.Ancestor u v)
    (hvw : F.Ancestor v w) : F.Ancestor u w := by
  obtain ⟨a, ha⟩ := huv
  obtain ⟨b, hb⟩ := hvw
  refine ⟨a + b, ?_⟩
  rw [Function.iterate_add_apply, hb, ha]

theorem len_link_le (v : Fin N) : F.len (F.link v) ≤ F.len v := by
  by_cases hv : v = F.root
  · subst hv
    rw [F.link_root]
  · exact (F.len_link_lt v hv).le

theorem root_ancestor_of_len_le (k : ℕ) : ∀ v : Fin N, F.len v ≤ k → F.Ancestor F.root v := by
  induction k with
  | zero =>
    intro v hv
    have hzero : F.len v = 0 := Nat.le_zero.mp hv
    have hroot : v = F.root := by
      by_contra hne
      have hlt := F.len_link_lt v hne
      omega
    subst hroot
    exact F.ancestor_refl _
  | succ k ih =>
    intro v hv
    by_cases hroot : v = F.root
    · subst hroot
      exact F.ancestor_refl _
    · have hlt : F.len (F.link v) ≤ k := by
        have := F.len_link_lt v hroot
        omega
      obtain ⟨m, hm⟩ := ih (F.link v) hlt
      exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩

theorem root_ancestor (v : Fin N) : F.Ancestor F.root v :=
  F.root_ancestor_of_len_le (F.len v) v le_rfl

theorem ancestor_len_le {u v : Fin N} (h : F.Ancestor u v) : F.len u ≤ F.len v := by
  obtain ⟨k, hk⟩ := h
  revert u v
  induction k with
  | zero =>
    intro u v hk
    simp only [Function.iterate_zero] at hk
    subst hk
    exact le_rfl
  | succ k ih =>
    intro u v hk
    rw [Function.iterate_succ_apply] at hk
    exact (ih hk).trans (F.len_link_le v)

theorem iterate_root (k : ℕ) : F.link^[k] F.root = F.root := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, F.link_root]
    exact ih

theorem ancestor_len_lt {u v : Fin N} (h : F.Ancestor u v) (hne : u ≠ v) :
    F.len u < F.len v := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact absurd hk.symm hne
  | succ k =>
    rw [Function.iterate_succ_apply] at hk
    have hle : F.len u ≤ F.len (F.link v) := F.ancestor_len_le ⟨k, hk⟩
    have hlt : F.len (F.link v) < F.len v := by
      by_cases hv : v = F.root
      · exfalso
        subst hv
        refine hne ?_
        rw [← hk, F.link_root]
        exact F.iterate_root k
      · exact F.len_link_lt v hv
    exact hle.trans_lt hlt

/-- Any two ancestors of the same state are comparable on the link chain. -/
theorem ancestor_total {u u' v : Fin N} (hu : F.Ancestor u v) (hu' : F.Ancestor u' v) :
    F.Ancestor u u' ∨ F.Ancestor u' u := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hu'
  rcases le_total a b with hab | hba
  · right
    refine ⟨b - a, ?_⟩
    have h : F.link^[b - a] (F.link^[a] v) = F.link^[b] v := by
      rw [← Function.iterate_add_apply (f := F.link) (m := b - a) (n := a) (x := v),
        Nat.sub_add_cancel hab]
    rw [ha, hb] at h
    exact h
  · left
    refine ⟨a - b, ?_⟩
    have h : F.link^[a - b] (F.link^[b] v) = F.link^[a] v := by
      rw [← Function.iterate_add_apply (f := F.link) (m := a - b) (n := b) (x := v),
        Nat.sub_add_cancel hba]
    rw [hb, ha] at h
    exact h

theorem ancestor_link_of_ne {u v : Fin N} (h : F.Ancestor u v) (hne : u ≠ v) :
    F.Ancestor u (F.link v) := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact absurd hk.symm hne
  | succ k =>
    rw [Function.iterate_succ_apply] at hk
    exact ⟨k, hk⟩

theorem ancestor_root_eq {u : Fin N} (h : F.Ancestor u F.root) : u = F.root := by
  obtain ⟨k, hk⟩ := h
  revert u
  induction k with
  | zero => intro u hk; exact hk.symm
  | succ k ih =>
    intro u hk
    rw [Function.iterate_succ_apply, F.link_root] at hk
    exact ih hk

/-- `u` is the threshold state of `v` at depth `ell`: the deepest ancestor
whose length is still at least `ell`.  At the root the length condition is
only possible for `ell = 0`; the disjunction keeps the root case literal. -/
def IsThreshold (v u : Fin N) (ell : ℕ) : Prop :=
  F.Ancestor u v ∧ ell ≤ F.len u ∧ (u = F.root ∨ F.len (F.link u) < ell)

private theorem exists_threshold_aux :
    ∀ (k : ℕ) (v : Fin N) (ell : ℕ), F.len v = k → ell ≤ F.len v →
      ∃ u, F.IsThreshold v u ell := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v ell hv hle
    by_cases hroot : v = F.root
    · subst hroot
      refine ⟨F.root, F.ancestor_refl _, ?_, Or.inl rfl⟩
      rw [F.len_root] at hle ⊢
      exact hle
    · by_cases hstep : ell ≤ F.len (F.link v)
      · have hlt : F.len (F.link v) < k := by
          rw [← hv]
          exact F.len_link_lt v hroot
        obtain ⟨u, hu⟩ := ih (F.len (F.link v)) hlt (F.link v) ell rfl hstep
        exact ⟨u, F.ancestor_trans hu.1 (F.ancestor_link v), hu.2⟩
      · exact ⟨v, F.ancestor_refl _, hle, Or.inr (Nat.lt_of_not_le hstep)⟩

theorem exists_threshold {v : Fin N} {ell : ℕ} (h : ell ≤ F.len v) :
    ∃ u, F.IsThreshold v u ell :=
  exists_threshold_aux F (F.len v) v ell rfl h

theorem threshold_unique {v u u' : Fin N} {ell : ℕ}
    (hu : F.IsThreshold v u ell) (hu' : F.IsThreshold v u' ell) : u = u' := by
  by_contra hne
  rcases F.ancestor_total hu.1 hu'.1 with h | h
  · -- `u` is an ancestor of `u'`, properly
    have hstep : F.Ancestor u (F.link u') := F.ancestor_link_of_ne h hne
    have h1 : F.len u ≤ F.len (F.link u') := F.ancestor_len_le hstep
    have h2 : F.len (F.link u') < ell := by
      rcases hu'.2.2 with hroot | hlt
      · exact absurd hroot.symm (fun he => by
          subst he
          exact hne (F.ancestor_root_eq h))
      · exact hlt
    exact absurd (le_trans hu.2.1 h1) (Nat.not_le.mpr h2)
  · have hne' : u' ≠ u := fun he => hne he.symm
    have hstep : F.Ancestor u' (F.link u) := F.ancestor_link_of_ne h hne'
    have h1 : F.len u' ≤ F.len (F.link u) := F.ancestor_len_le hstep
    have h2 : F.len (F.link u) < ell := by
      rcases hu.2.2 with hroot | hlt
      · exact absurd hroot.symm (fun he => by
          subst he
          exact hne' (F.ancestor_root_eq h))
      · exact hlt
    exact absurd (le_trans hu'.2.1 h1) (Nat.not_le.mpr h2)

/-- The threshold state; junk (the root) when `ell` exceeds the state length. -/
noncomputable def threshold (v : Fin N) (ell : ℕ) : Fin N :=
  if h : ell ≤ F.len v then Classical.choose (F.exists_threshold h) else F.root

theorem threshold_spec (F : LinkForest N) {v : Fin N} {ell : ℕ} (h : ell ≤ F.len v) :
    F.IsThreshold v (F.threshold v ell) ell := by
  unfold threshold
  rw [dite_eq_left h]
  exact Classical.choose_spec (F.exists_threshold h)

theorem threshold_ancestor {v : Fin N} {ell : ℕ} (h : ell ≤ F.len v) :
    F.Ancestor (F.threshold v ell) v := (F.threshold_spec h).1

/-- **Threshold length bound**: the returned state still has length at least
`ell`. -/
theorem threshold_len_ge {v : Fin N} {ell : ℕ} (h : ell ≤ F.len v) :
    ell ≤ F.len (F.threshold v ell) := (F.threshold_spec h).2.1

/-- **Threshold link bound**: unless the state is the root, its link already
fell below `ell`.  Together with `threshold_len_ge` this pins the interval
`(len (link u), len u]` around `ell`. -/
theorem threshold_link_lt {v : Fin N} {ell : ℕ} (h : ell ≤ F.len v)
    (hne : F.threshold v ell ≠ F.root) :
    F.len (F.link (F.threshold v ell)) < ell :=
  (F.threshold_spec h).2.2.resolve_left hne

/-- For `ell = 0` the threshold is the root. -/
theorem threshold_zero (v : Fin N) : F.threshold v 0 = F.root := by
  have h0 : 0 ≤ F.len v := Nat.zero_le _
  exact F.threshold_unique (F.threshold_spec h0)
    ⟨F.root_ancestor v, by rw [F.len_root], Or.inl rfl⟩

/-- Thresholding is idempotent. -/
theorem threshold_threshold {v : Fin N} {ell : ℕ} (h : ell ≤ F.len v) :
    F.threshold (F.threshold v ell) ell = F.threshold v ell := by
  have hs := F.threshold_spec h
  exact F.threshold_unique (F.threshold_spec hs.2.1)
    ⟨F.ancestor_refl _, hs.2.1, hs.2.2⟩

theorem threshold_eq_self {v : Fin N} {ell : ℕ}
    (h1 : F.len (F.link v) < ell) (h2 : ell ≤ F.len v) : F.threshold v ell = v :=
  F.threshold_unique (F.threshold_spec h2)
    ⟨F.ancestor_refl _, h2, Or.inr h1⟩

/-- **Monotone threshold mapping**: a smaller depth gives a state at least as
deep on the suffix-link chain. -/
theorem threshold_ancestor_of_le {v : Fin N} {ell' ell : ℕ}
    (hle : ell' ≤ ell) (h : ell ≤ F.len v) :
    F.Ancestor (F.threshold v ell') (F.threshold v ell) := by
  have hs : F.IsThreshold v (F.threshold v ell) ell := F.threshold_spec h
  have hlen' : ell' ≤ F.len (F.threshold v ell) := le_trans hle hs.2.1
  have hs' := threshold_spec F (v := F.threshold v ell) (ell := ell') hlen'
  have hspec : F.IsThreshold v (F.threshold (F.threshold v ell) ell') ell' :=
    ⟨F.ancestor_trans hs'.1 hs.1, hs'.2.1, hs'.2.2⟩
  have heq : F.threshold (F.threshold v ell) ell' = F.threshold v ell' :=
    F.threshold_unique hspec (F.threshold_spec (le_trans hle h))
  rw [← heq]
  exact hs'.1

/-- Executable threshold walk with explicit fuel.  The forest is an explicit
argument so that the recursive call is unambiguous. -/
def thresholdFuel (F : LinkForest N) (v : Fin N) (ell : ℕ) : ℕ → Fin N
  | 0 => v
  | fuel + 1 =>
    if v = F.root then F.root
    else if ell ≤ F.len (F.link v) then thresholdFuel F (F.link v) ell fuel
    else v

/-- With fuel `len v` the executable walk is the threshold state. -/
theorem thresholdFuel_spec (F : LinkForest N) {v : Fin N} {ell : ℕ}
    (h : ell ≤ F.len v) :
    F.IsThreshold v (thresholdFuel F v ell (F.len v)) ell := by
  suffices H : ∀ (fuel : ℕ) (v : Fin N), F.len v ≤ fuel → ell ≤ F.len v →
      F.IsThreshold v (thresholdFuel F v ell fuel) ell by
    exact H (F.len v) v le_rfl h
  intro fuel
  induction fuel with
  | zero =>
    intro v hv hle
    have hzero : F.len v = 0 := Nat.le_zero.mp hv
    have hroot : v = F.root := by
      by_contra hne
      have hlt := F.len_link_lt v hne
      omega
    subst hroot
    have hell : ell = 0 := by rw [F.len_root] at hle; omega
    subst hell
    have hval : thresholdFuel F F.root 0 0 = F.root := rfl
    rw [hval]
    exact ⟨F.ancestor_refl _, by rw [F.len_root], Or.inl rfl⟩
  | succ fuel ih =>
    intro v hv hle
    by_cases hroot : v = F.root
    · subst hroot
      have hval : thresholdFuel F F.root ell (fuel + 1) = F.root := by
        unfold thresholdFuel
        rw [ite_eq_left rfl]
      rw [hval]
      refine ⟨F.ancestor_refl _, ?_, Or.inl rfl⟩
      rw [F.len_root] at hle ⊢
      exact hle
    · have hval : thresholdFuel F v ell (fuel + 1) =
          if ell ≤ F.len (F.link v) then thresholdFuel F (F.link v) ell fuel else v := by
        conv_lhs => rw [thresholdFuel]
        rw [ite_eq_right hroot]
      rw [hval]
      by_cases hstep : ell ≤ F.len (F.link v)
      · rw [ite_eq_left hstep]
        have hv' : F.len (F.link v) ≤ fuel := by
          have := F.len_link_lt v hroot
          omega
        obtain ⟨hanc, hrest⟩ := ih (F.link v) hv' hstep
        exact ⟨F.ancestor_trans hanc (F.ancestor_link v), hrest⟩
      · rw [ite_eq_right hstep]
        exact ⟨F.ancestor_refl _, hle, Or.inr (Nat.lt_of_not_le hstep)⟩

/-- The executable walk agrees with the specification. -/
theorem thresholdFuel_eq_threshold (F : LinkForest N) {v : Fin N} {ell : ℕ}
    (h : ell ≤ F.len v) :
    thresholdFuel F v ell (F.len v) = F.threshold v ell :=
  F.threshold_unique (thresholdFuel_spec F h) (F.threshold_spec h)

end LinkForest

/-! ## Representation contract and equal-length window equality -/

section Represent

variable {A : Type} {F : LinkForest N}

/-- State `v` represents the string `w`: `w` is a suffix of the longest
string of `v`, its length lies in `(len (link v), len v]`, and the root only
represents the empty word. -/
def Rep (F : LinkForest N) (longest : Fin N → List A) (v : Fin N) (w : List A) : Prop :=
  w <:+ longest v ∧ w.length ≤ F.len v ∧ (v ≠ F.root → F.len (F.link v) < w.length)

/-- The representation contract of a suffix automaton, stated as data rather
than as an axiom.  It is exactly what the threshold argument needs; the
concrete automaton construction has to discharge it separately. -/
structure IsSubstringIndex (F : LinkForest N) (longest : Fin N → List A) : Prop where
  /-- the longest string of a state has length `len`. -/
  longest_length : ∀ v, (longest v).length = F.len v
  /-- linking moves to a suffix. -/
  longest_link_suffix : ∀ v, longest (F.link v) <:+ longest v
  /-- a represented string determines its state. -/
  state_unique : ∀ v u w, Rep F longest v w → Rep F longest u w → v = u

theorem Rep.length_le {longest : Fin N → List A} {v : Fin N} {w : List A}
    (h : Rep F longest v w) : w.length ≤ F.len v := h.2.1

theorem Rep.suffix_longest {longest : Fin N → List A} {v : Fin N} {w : List A}
    (h : Rep F longest v w) : w <:+ longest v := h.1

/-- Two strings of the same length represented by the same state are equal:
they are suffixes of one string with equal length. -/
theorem Rep.eq_of_length_eq {longest : Fin N → List A} {v : Fin N} {w₁ w₂ : List A}
    (h₁ : Rep F longest v w₁) (h₂ : Rep F longest v w₂) (hlen : w₁.length = w₂.length) :
    w₁ = w₂ :=
  (List.suffix_of_suffix_length_le h₁.1 h₂.1 (le_of_eq hlen)).eq_of_length hlen

/-- Longest strings shrink along the suffix-link chain. -/
theorem longest_ancestor_suffix {longest : Fin N → List A}
    (I : IsSubstringIndex F longest) {u v : Fin N} (h : F.Ancestor u v) :
    longest u <:+ longest v := by
  obtain ⟨k, hk⟩ := h
  revert u v
  induction k with
  | zero =>
    intro u v hk
    simp only [Function.iterate_zero] at hk
    subst hk
    exact List.suffix_refl _
  | succ k ih =>
    intro u v hk
    rw [Function.iterate_succ_apply] at hk
    exact (ih hk).trans (I.longest_link_suffix v)

/-- The threshold state of a prefix represents every suffix of the requested
length. -/
theorem threshold_rep {longest : Fin N → List A} (I : IsSubstringIndex F longest)
    {last : Fin N} {text : List A} {end_ ell : ℕ}
    (hrep : Rep F longest last (text.take end_)) (hell : ell ≤ end_)
    (hend : end_ ≤ text.length) :
    Rep F longest (F.threshold last ell) ((text.take end_).drop (end_ - ell)) := by
  have hpref_len : (text.take end_).length = end_ := by
    rw [List.length_take, Nat.min_eq_left hend]
  have hellen : ell ≤ F.len last := by
    have := hrep.2.1
    omega
  have hs := F.threshold_spec hellen
  have hwin : (text.take end_).drop (end_ - ell) <:+ text.take end_ :=
    List.drop_suffix (end_ - ell) (text.take end_)
  have hsub : end_ - (end_ - ell) = ell := Nat.sub_sub_self hell
  refine ⟨?_, ?_, ?_⟩
  · -- window is a suffix of the threshold state's longest string
    have hlong : longest (F.threshold last ell) <:+ longest last :=
      longest_ancestor_suffix I hs.1
    have hlen : ((text.take end_).drop (end_ - ell)).length ≤
        (longest (F.threshold last ell)).length := by
      rw [List.length_drop, hpref_len, hsub, I.longest_length]
      exact hs.2.1
    exact List.suffix_of_suffix_length_le (hwin.trans hrep.1) hlong hlen
  · rw [List.length_drop, hpref_len, hsub]
    exact hs.2.1
  · intro hne
    rw [List.length_drop, hpref_len, hsub]
    exact F.threshold_link_lt hellen hne

/-- **Equal-length window equality through threshold identifiers.**  If
`lastAt end` represents the prefix of length `end`, then for two ends with the
same window length, the threshold identifiers agree exactly when the windows
agree. -/
theorem window_eq_iff_of_threshold_eq {longest : Fin N → List A}
    (I : IsSubstringIndex F longest) (text : List A) (lastAt : ℕ → Fin N)
    (hlast : ∀ i, i ≤ text.length → Rep F longest (lastAt i) (text.take i))
    {i j ell : ℕ} (hi : ell ≤ i) (hj : ell ≤ j)
    (hi' : i ≤ text.length) (hj' : j ≤ text.length) :
    F.threshold (lastAt i) ell = F.threshold (lastAt j) ell ↔
      (text.take i).drop (i - ell) = (text.take j).drop (j - ell) := by
  constructor
  · intro heq
    have h1 := threshold_rep I (hlast i hi') hi hi'
    have h2 := threshold_rep I (hlast j hj') hj hj'
    rw [heq] at h1
    apply Rep.eq_of_length_eq h1 h2
    rw [List.length_drop, List.length_drop, List.length_take, List.length_take,
      Nat.min_eq_left hi', Nat.min_eq_left hj']
    omega
  · intro hwin
    have h1 := threshold_rep I (hlast i hi') hi hi'
    have h2 := threshold_rep I (hlast j hj') hj hj'
    rw [hwin] at h1
    exact I.state_unique _ _ _ h1 h2

/-- Equal-length windows with distinct threshold identifiers are distinct. -/
theorem window_ne_of_threshold_ne {longest : Fin N → List A}
    (I : IsSubstringIndex F longest) (text : List A) (lastAt : ℕ → Fin N)
    (hlast : ∀ i, i ≤ text.length → Rep F longest (lastAt i) (text.take i))
    {i j ell : ℕ} (hi : ell ≤ i) (hj : ell ≤ j)
    (hi' : i ≤ text.length) (hj' : j ≤ text.length)
    (hne : F.threshold (lastAt i) ell ≠ F.threshold (lastAt j) ell) :
    (text.take i).drop (i - ell) ≠ (text.take j).drop (j - ell) :=
  fun h => hne ((window_eq_iff_of_threshold_eq I text lastAt hlast hi hj hi' hj').mpr h)

end Represent

end AssemblyP1.CleanSuffixLinkThreshold
