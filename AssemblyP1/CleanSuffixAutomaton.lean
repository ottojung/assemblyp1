import AssemblyP1.CleanSuffixLinkThreshold

/-!
# Concrete suffix-automaton extension: store invariant and link walk
(Milestone 1, #506)

Source: `docs/research/clean-linear-all-lengths-506.md` §3.  This module is
the concrete automaton side of `AssemblyP1.CleanSuffixLinkThreshold`.

Representation: a store is a total function `Fin N → State` (a fixed-capacity
array of states), with `n` the number of live states.  Every operation below
touches `O(1)` states, so the word-operation count is the number of logical
reads/writes; the fixed-capacity array realizes each in `O(1)`.

Proved here:

* `Inv`: the structural well-formedness invariant of the store (root,
  strictly decreasing suffix links, transition target and length bounds,
  live prefix closed under links, `last` has the current text length);
* `push_inv`: allocating the new `last` state preserves the invariant and
  increases the text length by one;
* `Inv.setNext`: one suffix-link walk step (writing `cur` into a missing
  `c`-transition) preserves the invariant;
* the executable walk `walk` with explicit fuel and its `WalkInv` statement.

Explicit remaining contracts (not proved here):

* the full walk specification (walk from `p` with sufficient fuel preserves
  `Inv`, ends on the suffix-link chain, writes `cur` exactly into the
  visited missing-transition states);
* the final link assignment (clone creation, transition redirection and
  `link q := clone`) and its invariant preservation;
* semantic correctness of the automaton (the `IsSubstringIndex`
  representation contract of `CleanSuffixLinkThreshold`);
* the amortised linear bound for the suffix-link walks over a whole build.

No claim of full suffix-automaton correctness is made here.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanSuffixAutomaton

open AssemblyP1.CleanSuffixLinkThreshold

/-- A suffix-automaton state: longest length, suffix link, transitions. -/
structure State (N : ℕ) where
  len : ℕ
  link : Fin N
  next : Fin 4 → Option (Fin N)

/-- Fixed-capacity state store. -/
abbrev Store (N : ℕ) := Fin N → State N

variable {N : ℕ} [NeZero N]

/-- Root state and junk-state initialisation.  Non-root junk states have
length one and link to the root, so the global link invariant holds. -/
def initial (N : ℕ) [NeZero N] : Store N :=
  fun v => if v = 0 then ⟨0, 0, fun _ => none⟩ else ⟨1, 0, fun _ => none⟩

/-- Well-formedness of a store with `n` live states after `m` text symbols.
Links always point below `n`; lengths strictly decrease away from the root
for *every* index (junk indices included), and live transitions increase
length and stay below `n`. -/
structure Inv (S : Store N) (n m : ℕ) (last : Fin N) : Prop where
  n_pos : 0 < n
  n_le : n ≤ N
  last_lt : last.val < n
  root_len : (S 0).len = 0
  root_link : (S 0).link = 0
  link_lt : ∀ v : Fin N, v ≠ 0 → (S (S v).link).len < (S v).len
  link_lt_n : ∀ v : Fin N, (S v).link.val < n
  len_le : ∀ v : Fin N, v.val < n → (S v).len ≤ m
  next_lt : ∀ v c q, v.val < n → (S v).next c = some q → q.val < n
  next_len : ∀ v c q, v.val < n → (S v).next c = some q → (S v).len < (S q).len
  last_len : (S last).len = m

/-- One-point store update. -/
def setState (S : Store N) (v : Fin N) (st : State N) : Store N :=
  Function.update S v st

omit [NeZero N] in
@[simp] theorem setState_self (S : Store N) (v : Fin N) (st : State N) :
    setState S v st v = st := by
  simp [setState]

omit [NeZero N] in
theorem setState_of_ne {S : Store N} {v u : Fin N} (h : u ≠ v) (st : State N) :
    setState S v st u = S u := by
  simp [setState, Function.update_of_ne h]

/-- Allocate the new `last` state with length `m+1`. -/
def push (S : Store N) (cur : Fin N) (m : ℕ) : Store N :=
  setState S cur ⟨m + 1, 0, fun _ => none⟩

theorem push_of_ne {S : Store N} {cur v : Fin N} (h : v ≠ cur) (m : ℕ) :
    push S cur m v = S v :=
  setState_of_ne h _

theorem push_self (S : Store N) (cur : Fin N) (m : ℕ) :
    push S cur m cur = ⟨m + 1, 0, fun _ => none⟩ :=
  setState_self _ _ _

/-- Allocating `cur` (a fresh index `n`) preserves the store invariant,
with `n+1` live states and text length `m+1`. -/
theorem push_inv {S : Store N} {n m : ℕ} {last cur : Fin N}
    (h : Inv S n m last) (hcur : cur.val = n) (hN : n + 1 ≤ N) :
    Inv (push S cur m) (n + 1) (m + 1) cur := by
  have hne : cur ≠ 0 := by
    intro he
    have hv : cur.val = 0 := by rw [he]; rfl
    have hpos : 0 < n := h.n_pos
    omega
  have h0ne : (0 : Fin N) ≠ cur := fun he => hne he.symm
  refine ⟨by omega, hN, by rw [hcur]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [push_of_ne h0ne, h.root_len]
  · rw [push_of_ne h0ne, h.root_link]
  · intro v hv
    by_cases hvc : v = cur
    · subst hvc
      rw [push_self]
      have := h.root_len
      simp only
      rw [push_of_ne h0ne, this]
      omega
    · rw [push_of_ne hvc]
      have hlink_ne : (S v).link ≠ cur := by
        intro he
        have := h.link_lt_n v
        rw [he, hcur] at this
        omega
      rw [push_of_ne hlink_ne]
      exact h.link_lt v hv
  · intro v
    by_cases hvc : v = cur
    · subst hvc
      rw [push_self]
      exact Nat.zero_lt_of_lt (by omega : 0 < n + 1)
    · rw [push_of_ne hvc]
      have := h.link_lt_n v
      omega
  · intro v hv
    by_cases hvc : v = cur
    · subst hvc
      rw [push_self]
    · rw [push_of_ne hvc]
      exact (h.len_le v (by
        have : v.val ≠ n := by
          intro he
          apply hvc
          exact Fin.ext (he.trans hcur.symm)
        omega)).trans (by omega)
  · intro v c q hv hnext
    by_cases hvc : v = cur
    · subst hvc
      rw [push_self] at hnext
      simp at hnext
    · rw [push_of_ne hvc] at hnext
      have := h.next_lt v c q (by
        have : v.val ≠ n := by
          intro he
          apply hvc
          exact Fin.ext (he.trans hcur.symm)
        omega) hnext
      omega
  · intro v c q hv hnext
    by_cases hvc : v = cur
    · subst hvc
      rw [push_self] at hnext
      simp at hnext
    · rw [push_of_ne hvc] at hnext
      have hv' : v.val < n := by
        have : v.val ≠ n := by
          intro he
          apply hvc
          exact Fin.ext (he.trans hcur.symm)
        omega
      have hq := h.next_lt v c q hv' hnext
      rw [push_of_ne hvc]
      have hqne : q ≠ cur := by
        intro he
        rw [he, hcur] at hq
        omega
      rw [push_of_ne hqne]
      exact h.next_len v c q hv' hnext
  · rw [push_self]

/-! ## Suffix-link walk

The walk from `p` writes `cur` into every missing `c`-transition on the
suffix-link chain until it finds an existing one (or reaches the root).
Links and lengths are never modified, so a `LinkForest` built from the
initial store stays valid throughout.
-/

/-- The store after a walk still satisfies `Inv`, the walk end is still on
the suffix-link chain of the old `last`, and the walk invariant for links and
lengths is untouched. -/
structure WalkInv (F : LinkForest N) (S : Store N) (n m : ℕ) (last cur p : Fin N) :
    Prop where
  inv : Inv S (n + 1) (m + 1) cur
  len_eq : ∀ v, F.len v = (S v).len
  link_eq : ∀ v, F.link v = (S v).link
  p_chain : F.Ancestor p last
  last_len : (S last).len = m

/-- Executable suffix-link walk with explicit fuel. -/
def walk (S : Store N) (cur : Fin N) (c : Fin 4) : ℕ → Fin N → Store N × Fin N
  | 0, p => (S, p)
  | fuel + 1, p =>
    match _h : (S p).next c with
    | some _ => (S, p)
    | none =>
      let S' := setState S p { S p with next := Function.update (S p).next c (some cur) }
      if _hp : p = 0 then (S', 0)
      else walk S' cur c fuel (S p).link

omit [NeZero N] in
theorem setNext_len (S : Store N) (p : Fin N) (c : Fin 4) (cur r : Fin N) :
    (setState S p { S p with next := Function.update (S p).next c (some cur) } r).len
      = (S r).len := by
  by_cases h : r = p
  · subst h
    rw [setState_self]
  · rw [setState_of_ne h]

omit [NeZero N] in
theorem setNext_link (S : Store N) (p : Fin N) (c : Fin 4) (cur r : Fin N) :
    (setState S p { S p with next := Function.update (S p).next c (some cur) } r).link
      = (S r).link := by
  by_cases h : r = p
  · subst h
    rw [setState_self]
  · rw [setState_of_ne h]

/-- One walk step preserves `Inv`: the new transition goes to the fresh
`cur`, which is longer than every chain state. -/
theorem Inv.setNext {S : Store N} {n m : ℕ} {last : Fin N}
    (h : Inv S n m last) {p : Fin N} {cur : Fin N} {c : Fin 4}
    (hp : p.val < n) (hcur : cur.val = n) (hcurlen : (S cur).len = m + 1)
    (hcurnext : ∀ a, (S cur).next a = none) (hlen : (S p).len < m + 1) :
    Inv (setState S p { S p with next := Function.update (S p).next c (some cur) })
      (n + 1) (m + 1) cur := by
  have hroot : (S 0).len = 0 := h.root_len
  have hrootlink : (S 0).link = 0 := h.root_link
  have hcurN : cur.val < N := cur.isLt
  refine ⟨by omega, by omega, by rw [hcur]; omega,
    by rw [setNext_len]; exact hroot,
    by rw [setNext_link]; exact hrootlink, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    simpa only [setNext_len, setNext_link] using h.link_lt v hv
  · intro v
    rw [setNext_link]
    have := h.link_lt_n v
    omega
  · intro v hv
    rw [setNext_len]
    by_cases hvc : v = cur
    · subst hvc
      rw [hcurlen]
    · have hv' : v.val < n := by
        have hne : v.val ≠ n := by
          intro he
          exact hvc (Fin.ext (he.trans hcur.symm))
        omega
      exact (h.len_le v hv').trans (by omega)
  · intro v cc q hv hnext
    by_cases hvp : v = p
    · subst hvp
      by_cases hcc : cc = c
      · subst hcc
        rw [setState_self] at hnext
        simp only [Function.update_self] at hnext
        injection hnext with hq
        subst hq
        rw [hcur]
        omega
      · rw [setState_self] at hnext
        simp only [Function.update_of_ne hcc] at hnext
        have := h.next_lt v cc q hp hnext
        omega
    · rw [setState_of_ne hvp] at hnext
      by_cases hvc : v = cur
      · subst hvc
        rw [hcurnext cc] at hnext
        exact absurd hnext (by simp)
      · have hv' : v.val < n := by
          have hne : v.val ≠ n := by
            intro he
            exact hvc (Fin.ext (he.trans hcur.symm))
          omega
        have := h.next_lt v cc q hv' hnext
        omega
  · intro v cc q hv hnext
    by_cases hvp : v = p
    · subst hvp
      by_cases hcc : cc = c
      · subst hcc
        rw [setState_self] at hnext
        simp only [Function.update_self] at hnext
        cases hnext
        have hpc : v ≠ cur := by
          intro he
          rw [he, hcur] at hp
          omega
        rw [setNext_len, setNext_len, hcurlen]
        exact hlen
      · rw [setState_self] at hnext
        simp only [Function.update_of_ne hcc] at hnext
        rw [setNext_len, setNext_len]
        exact h.next_len v cc q hp hnext
    · rw [setState_of_ne hvp] at hnext
      by_cases hvc : v = cur
      · subst hvc
        rw [hcurnext cc] at hnext
        exact absurd hnext (by simp)
      · have hv' : v.val < n := by
          have hne : v.val ≠ n := by
            intro he
            exact hvc (Fin.ext (he.trans hcur.symm))
          omega
        have hq := h.next_lt v cc q hv' hnext
        rw [setNext_len, setNext_len]
        exact h.next_len v cc q hv' hnext
  · rw [setNext_len]
    exact hcurlen

end AssemblyP1.CleanSuffixAutomaton
