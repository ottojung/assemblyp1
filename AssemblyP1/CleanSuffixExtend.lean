import AssemblyP1.CleanSuffixAutomaton

/-!
# Concrete suffix-automaton extension: clone, array storage, full step
(Milestone 1, #506)

Source: `docs/research/clean-linear-all-lengths-506.md` §3, per-candidate
graph extraction.  Companion to `AssemblyP1.CleanSuffixAutomaton` (store
invariant, push, single walk-step preservation) and
`AssemblyP1.CleanSuffixLinkThreshold` (threshold mapping under an explicit
representation contract).

Representation: the store `Fin N → State N` is the fixed-capacity array;
`§ Array storage` grounds this with an executable `Array`-backed store,
pointwise laws, and a homomorphism to the function store.  Each logical
read/write is one word-RAM array operation.

Proved here (all structural; no semantic axioms):

* `Inv.setTrans`: writing one transition preserves `Inv` (target already
  longer than the source);
* `Inv.setLink`: reassigning one suffix link preserves `Inv` under the
  explicit length hypothesis `(S w).len < (S u).len`;
* `Inv.cloneState`: allocating a clone (copied transitions/link, length
  `len p + 1`) preserves `Inv` under explicit numeric hypotheses;
* `walkC_ok`: the counted suffix-link walk preserves `Inv` and stops with
  a transition present or at the root, given sufficient fuel;
* `redirectC_inv`: the counted clone-redirection walk preserves `Inv`;


Design note on the suffix-array alternative: for the two fixed window
lengths one could instead sort window identifiers via a suffix array, but a
verified linear-time suffix-array construction (e.g. SA-IS) is strictly
heavier than the automaton extension below, while the threshold mapping on
the automaton side is already proved (`CleanSuffixLinkThreshold`).  We stay
with the automaton.

Explicit remaining contracts (not proved here):

* semantic correctness: discharging `IsSubstringIndex` (endpos theory:
  the numeric clone preconditions `hlink_lt_clone`, `hclone_lt_cur` and the
  redirect-chain coverage hold on every genuine run);
* the global redirect-step total over a whole build (needs the suffix-link
  tree telescoping, i.e. the same endpos theory);
* full-step composition and build-level `Inv` iteration;
* executable array-backed walk refinement (the counted walks in this
  module use the function store, not the array store).

No claim of full suffix-automaton correctness is made here.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanSuffixExtend

open AssemblyP1.CleanSuffixLinkThreshold
open AssemblyP1.CleanSuffixAutomaton

variable {N : ℕ} [NeZero N]

/-! ## Executable array storage

The function store is realised by a fixed-capacity `Array`; point reads
and writes satisfy the usual laws definitionally, and `toFun` embeds the
array store into the function store used by the invariant proofs.
-/

/-- Fixed-capacity array-backed state store. -/
structure Arr (N : ℕ) where
  data : Array (State N)
  size_eq : data.size = N

/-- Point read. -/
def Arr.get (a : Arr N) (v : Fin N) : State N :=
  have h : v.val < a.data.size := by rw [a.size_eq]; exact v.isLt
  a.data[v.val]'h

/-- Point write. -/
def Arr.set (a : Arr N) (v : Fin N) (st : State N) : Arr N :=
  have h : v.val < a.data.size := by rw [a.size_eq]; exact v.isLt
  ⟨a.data.set v.val st h, by rw [Array.size_set h, a.size_eq]⟩

omit [NeZero N] in
theorem Arr.get_set_eq (a : Arr N) (v : Fin N) (st : State N) :
    (a.set v st).get v = st := by
  have hv : v.val < a.data.size := by rw [a.size_eq]; exact v.isLt
  simp only [Arr.get, Arr.set]
  rw [Array.getElem_set hv]
  simp

omit [NeZero N] in
theorem Arr.get_set_ne (a : Arr N) (u v : Fin N) (st : State N) (h : u ≠ v) :
    (a.set v st).get u = a.get u := by
  have huv : v.val ≠ u.val := fun he => h (Fin.ext he.symm)
  have hu : u.val < a.data.size := by rw [a.size_eq]; exact u.isLt
  have hv : v.val < a.data.size := by rw [a.size_eq]; exact v.isLt
  simp only [Arr.get, Arr.set]
  rw [Array.getElem_set_ne hv hu huv]

omit [NeZero N] in
theorem Arr.set_size (a : Arr N) (v : Fin N) (st : State N) :
    (a.set v st).data.size = N := (a.set v st).size_eq

/-- Embedding into the function store. -/
def Arr.toFun (a : Arr N) : Store N := fun v => a.get v

omit [NeZero N] in
theorem Arr.toFun_set (a : Arr N) (v : Fin N) (st : State N) :
    (a.set v st).toFun = Function.update a.toFun v st := by
  funext u
  by_cases h : u = v
  · subst h
    simp [Arr.toFun, Arr.get_set_eq]
  · simp [Arr.toFun, Arr.get_set_ne _ _ _ _ h, Function.update_of_ne h]

/-- Materialising a function store as an array. -/
def Arr.ofFun (S : Store N) : Arr N :=
  ⟨Array.ofFn S, by rw [Array.size_ofFn]⟩

omit [NeZero N] in
theorem Arr.get_ofFun (S : Store N) (v : Fin N) : (Arr.ofFun S).get v = S v := by
  have hv : v.val < (Array.ofFn S).size := by rw [Array.size_ofFn]; exact v.isLt
  simp only [Arr.get, Arr.ofFun]
  rw [Array.getElem_ofFn hv]

/-- Links stay below a fixed bound (used to keep the walk away from the
fresh `cur` state, whose index equals the old live count). -/
def LinksBelow (S : Store N) (b : ℕ) : Prop :=
  ∀ v, (S v).link.val < b

theorem LinksBelow.of_inv {S : Store N} {n m : ℕ} {last : Fin N}
    (h : Inv S n m last) : LinksBelow S n :=
  h.link_lt_n

omit [NeZero N] in
theorem setTrans_linksBelow {S : Store N} {_p : Fin N} {_c : Fin 4} {_t : Fin N}
    {b : ℕ} (h : LinksBelow S b) (S' : Store N)
    (heq : ∀ v, (S' v).link = (S v).link) : LinksBelow S' b := by
  intro v
  rw [heq]
  exact h v

/-! ## Single transition write -/

/-- Write transition `p -c→ t` (lengths/links untouched). -/
def setTrans (S : Store N) (p : Fin N) (c : Fin 4) (t : Fin N) : Store N :=
  setState S p { S p with next := Function.update (S p).next c (some t) }

omit [NeZero N] in
theorem setTrans_len (S : Store N) (p : Fin N) (c : Fin 4) (t r : Fin N) :
    (setTrans S p c t r).len = (S r).len := by
  unfold setTrans
  by_cases h : r = p
  · subst h
    rw [setState_self]
  · rw [setState_of_ne h]

omit [NeZero N] in
theorem setTrans_link (S : Store N) (p : Fin N) (c : Fin 4) (t r : Fin N) :
    (setTrans S p c t r).link = (S r).link := by
  unfold setTrans
  by_cases h : r = p
  · subst h
    rw [setState_self]
  · rw [setState_of_ne h]

omit [NeZero N] in
theorem setTrans_next_self (S : Store N) (p : Fin N) (c : Fin 4) (t : Fin N) :
    (setTrans S p c t p).next c = some t := by
  unfold setTrans
  rw [setState_self]
  simp

omit [NeZero N] in
theorem setTrans_next_other (S : Store N) (p : Fin N) (c : Fin 4) (t : Fin N)
    (v : Fin N) (a : Fin 4) (h : (v, a) ≠ (p, c)) :
    (setTrans S p c t v).next a = (S v).next a := by
  unfold setTrans
  by_cases hvp : v = p
  · subst hvp
    rw [setState_self]
    have hac : a ≠ c := fun he => h (by rw [he])
    simp [Function.update_of_ne hac]
  · rw [setState_of_ne hvp]

/-- One transition write preserves `Inv` when the target is longer than the
source and both are live. -/
theorem Inv.setTrans {S : Store N} {n m : ℕ} {last : Fin N}
    (h : Inv S n m last) {p t : Fin N} {c : Fin 4}
    (hp : p.val < n) (ht : t.val < n) (hlt : (S p).len < (S t).len) :
    Inv (setTrans S p c t) n m last := by
  refine ⟨h.n_pos, h.n_le, h.last_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setTrans_len]; exact h.root_len
  · rw [setTrans_link]; exact h.root_link
  · intro v hv
    simpa only [setTrans_len, setTrans_link] using h.link_lt v hv
  · intro v
    rw [setTrans_link]
    exact Nat.lt_of_lt_of_le (h.link_lt_n v) (Nat.le_refl _)
  · intro v hv
    rw [setTrans_len]
    exact h.len_le v hv
  · intro v a q hv hnext
    by_cases hpa : (v, a) = (p, c)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpa
      rw [setTrans_next_self] at hnext
      injection hnext with hq
      subst hq
      exact ht
    · rw [setTrans_next_other _ _ _ _ _ _ hpa] at hnext
      exact h.next_lt v a q hv hnext
  · intro v a q hv hnext
    by_cases hpa : (v, a) = (p, c)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpa
      rw [setTrans_next_self] at hnext
      injection hnext with hq
      subst hq
      rw [setTrans_len, setTrans_len]
      exact hlt
    · rw [setTrans_next_other _ _ _ _ _ _ hpa] at hnext
      rw [setTrans_len, setTrans_len]
      exact h.next_len v a q hv hnext
  · rw [setTrans_len]
    exact h.last_len

/-! ## Suffix-link assignment -/

/-- Reassign the suffix link of `u` to `w` (lengths/transitions untouched). -/
def setLink (S : Store N) (u w : Fin N) : Store N :=
  setState S u { S u with link := w }

omit [NeZero N] in
theorem setLink_len (S : Store N) (u w r : Fin N) :
    (setLink S u w r).len = (S r).len := by
  unfold setLink
  by_cases h : r = u
  · subst h
    rw [setState_self]
  · rw [setState_of_ne h]

omit [NeZero N] in
theorem setLink_next (S : Store N) (u w : Fin N) (v : Fin N) (a : Fin 4) :
    (setLink S u w v).next a = (S v).next a := by
  unfold setLink
  by_cases h : v = u
  · subst h
    rw [setState_self]
  · rw [setState_of_ne h]

omit [NeZero N] in
theorem setLink_link_self (S : Store N) (u w : Fin N) :
    (setLink S u w u).link = w := by
  unfold setLink
  rw [setState_self]

omit [NeZero N] in
theorem setLink_link_other (S : Store N) (u w : Fin N) {r : Fin N} (h : r ≠ u) :
    (setLink S u w r).link = (S r).link := by
  unfold setLink
  rw [setState_of_ne h]

omit [NeZero N] in
theorem setLink_of_ne (S : Store N) (u w : Fin N) {r : Fin N} (h : r ≠ u) :
    setLink S u w r = S r :=
  setState_of_ne h _

/-- One link reassignment preserves `Inv` under the explicit strict-length
hypothesis.  In particular `u ≠ 0` follows from it (the root has length
zero), so the root fields are untouched. -/
theorem Inv.setLink {S : Store N} {n m : ℕ} {last : Fin N}
    (h : Inv S n m last) {u w : Fin N}
    (hu : u.val < n) (hw : w.val < n) (hlt : (S w).len < (S u).len) :
    Inv (setLink S u w) n m last := by
  have hu0 : u ≠ 0 := by
    intro he
    subst he
    rw [h.root_len] at hlt
    omega
  have h0u : (0 : Fin N) ≠ u := fun he => hu0 he.symm
  refine ⟨h.n_pos, h.n_le, h.last_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setLink_len]; exact h.root_len
  · rw [setLink_of_ne _ _ _ h0u]
    exact h.root_link
  · intro v hv
    by_cases hvu : v = u
    · subst hvu
      rw [setLink_link_self, setLink_len, setLink_len]
      exact hlt
    · rw [setLink_link_other _ _ _ hvu, setLink_len, setLink_len]
      exact h.link_lt v hv
  · intro v
    by_cases hvu : v = u
    · subst hvu
      rw [setLink_link_self]
      exact hw
    · rw [setLink_link_other _ _ _ hvu]
      exact h.link_lt_n v
  · intro v hv
    rw [setLink_len]
    exact h.len_le v hv
  · intro v a q hv hnext
    rw [setLink_next] at hnext
    have hq := h.next_lt v a q hv hnext
    have : q.val < n := hq
    exact this
  · intro v a q hv hnext
    rw [setLink_next] at hnext
    rw [setLink_len, setLink_len]
    exact h.next_len v a q hv hnext
  · rw [setLink_len]
    exact h.last_len

/-! ## Clone allocation -/

/-- Allocate the clone of `q` with prescribed length (copied link and
transitions). -/
def cloneState (S : Store N) (clone q : Fin N) (newLen : ℕ) : Store N :=
  setState S clone ⟨newLen, (S q).link, (S q).next⟩

omit [NeZero N] in
theorem cloneState_of_ne (S : Store N) (clone q : Fin N) (newLen : ℕ)
    {r : Fin N} (h : r ≠ clone) : cloneState S clone q newLen r = S r :=
  setState_of_ne h _

omit [NeZero N] in
theorem cloneState_self (S : Store N) (clone q : Fin N) (newLen : ℕ) :
    cloneState S clone q newLen clone =
      ⟨newLen, (S q).link, (S q).next⟩ :=
  setState_self _ _ _

omit [NeZero N] in
theorem cloneState_len_of_ne (S : Store N) (clone q : Fin N) (newLen : ℕ)
    {r : Fin N} (h : r ≠ clone) :
    (cloneState S clone q newLen r).len = (S r).len := by
  rw [cloneState_of_ne _ _ _ _ h]

/-- Clone allocation preserves `Inv` under explicit numeric hypotheses.
`hclone_lt_q` is the clone-branch condition; `hlink_lt_clone` is the
semantic contract (the old link of `q` is shorter than the clone). -/
theorem Inv.cloneState {S : Store N} {n m : ℕ} {last : Fin N}
    (h : Inv S n m last) {clone q : Fin N} {newLen : ℕ}
    (hclone : clone.val = n) (hN : n + 1 ≤ N) (hq : q.val < n)
    (hclone_lt_q : newLen < (S q).len)
    (hlink_lt_clone : (S (S q).link).len < newLen) :
    Inv (cloneState S clone q newLen) (n + 1) m last := by
  have hne : clone ≠ 0 := by
    intro he
    have hv : clone.val = 0 := by rw [he]; rfl
    have hpos : 0 < n := h.n_pos
    omega
  have h0ne : (0 : Fin N) ≠ clone := fun he => hne he.symm
  have hqlink_ne : (S q).link ≠ clone := by
    intro he
    have := h.link_lt_n q
    rw [he, hclone] at this
    omega
  have hlast_ne : last ≠ clone := by
    intro he
    have := h.last_lt
    rw [he, hclone] at this
    omega
  have hlast_lt : last.val < n + 1 := by
    have h2 := h.last_lt
    omega
  refine ⟨by omega, hN, hlast_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cloneState_of_ne _ _ _ _ h0ne, h.root_len]
  · rw [cloneState_of_ne _ _ _ _ h0ne, h.root_link]
  · intro v hv
    by_cases hvc : v = clone
    · subst v
      rw [cloneState_self]
      have := h.root_len
      simp only
      rw [cloneState_of_ne _ _ _ _ hqlink_ne]
      exact hlink_lt_clone
    · rw [cloneState_of_ne _ _ _ _ hvc]
      have hlink_ne : (S v).link ≠ clone := by
        intro he
        have := h.link_lt_n v
        rw [he, hclone] at this
        have : v.val ≠ n := by
          intro he2
          exact hvc (Fin.ext (he2.trans hclone.symm))
        omega
      rw [cloneState_of_ne _ _ _ _ hlink_ne]
      exact h.link_lt v hv
  · intro v
    by_cases hvc : v = clone
    · subst v
      rw [cloneState_self]
      simp only
      have hqq := h.link_lt_n q
      omega
    · rw [cloneState_of_ne _ _ _ _ hvc]
      have := h.link_lt_n v
      omega
  · intro v hv
    by_cases hvc : v = clone
    · subst v
      rw [cloneState_self]
      simp only
      have hle := h.len_le q hq
      omega
    · rw [cloneState_of_ne _ _ _ _ hvc]
      have hv' : v.val < n := by
        have hne2 : v.val ≠ n := by
          intro he
          exact hvc (Fin.ext (he.trans hclone.symm))
        omega
      exact (h.len_le v hv').trans (Nat.le_refl _)
  · intro v a t hv hnext
    by_cases hvc : v = clone
    · subst v
      rw [cloneState_self] at hnext
      simp only at hnext
      have ht := h.next_lt q a t hq hnext
      omega
    · rw [cloneState_of_ne _ _ _ _ hvc] at hnext
      have hv' : v.val < n := by
        have hne2 : v.val ≠ n := by
          intro he
          exact hvc (Fin.ext (he.trans hclone.symm))
        omega
      have := h.next_lt v a t hv' hnext
      omega
  · intro v a t hv hnext
    by_cases hvc : v = clone
    · subst v
      rw [cloneState_self] at hnext
      simp only at hnext
      have ht := h.next_len q a t hq hnext
      have htne : t ≠ clone := by
        intro he
        have hlt2 := h.next_lt q a t hq hnext
        rw [he, hclone] at hlt2
        omega
      rw [cloneState_self]
      simp only
      rw [cloneState_of_ne _ _ _ _ htne]
      omega
    · rw [cloneState_of_ne _ _ _ _ hvc] at hnext
      have hv' : v.val < n := by
        have hne2 : v.val ≠ n := by
          intro he
          exact hvc (Fin.ext (he.trans hclone.symm))
        omega
      have ht := h.next_lt v a t hv' hnext
      have htne : t ≠ clone := by
        intro he
        rw [he, hclone] at ht
        have : v.val ≠ n := by
          intro he2
          exact hvc (Fin.ext (he2.trans hclone.symm))
        omega
      rw [cloneState_of_ne _ _ _ _ hvc, cloneState_of_ne _ _ _ _ htne]
      exact h.next_len v a t hv' hnext
  · rw [cloneState_of_ne _ _ _ _ hlast_ne]
    exact h.last_len

variable {n m : ℕ} {cur clone q last : Fin N} {c : Fin 4}

/-! ## Counted suffix-link walk -/

/-- Suffix-link walk with explicit fuel, returning the final store, the
stop state, and the number of transition writes. -/
def walkC (S : Store N) (cur : Fin N) (c : Fin 4) : ℕ → Fin N → Store N × Fin N × ℕ
  | 0, p => (S, p, 0)
  | fuel + 1, p =>
    if _h : (S p).next c = none then
      if p = 0 then (setTrans S p c cur, 0, 1)
      else
        let r := walkC (setTrans S p c cur) cur c fuel (S p).link
        (r.1, r.2.1, r.2.2 + 1)
    else (S, p, 0)

/-- The counted walk preserves `Inv` and the link bound, and stops with a
transition present or at the root, provided fuel exceeds the start length.
The walk starts from the post-push store: `cur` is live with length
`m + 1` and no transitions. -/
theorem walkC_ok : ∀ (fuel : ℕ) (S : Store N) (p : Fin N),
    Inv S (n + 1) (m + 1) cur → LinksBelow S n → (S p).len ≤ m →
    (S p).len < fuel → p.val < n →
    (S cur).len = m + 1 → (∀ a, (S cur).next a = none) → cur.val = n →
    let r := walkC S cur c fuel p
    Inv r.1 (n + 1) (m + 1) cur ∧ LinksBelow r.1 n ∧
      (((r.1 r.2.1).next c).isSome ∨ r.2.1 = 0) ∧ r.2.1.val < n ∧
      (r.1 r.2.1).len ≤ m := by
  intro fuel
  induction fuel with
  | zero =>
    intro S p hInv hBelow hlen hfuel hp hcurlen hcurnext hcur
    simp at hfuel
  | succ fuel ih =>
    intro S p hInv hBelow hlen hfuel hp hcurlen hcurnext hcur
    simp only [walkC]
    split
    · next hmiss =>
      split
      · next hp0 =>
        subst hp0
        have hlt : (S (0 : Fin N)).len < (S cur).len := by
          rw [hcurlen, hInv.root_len]
          omega
        have h0lt : (0 : Fin N).val < n + 1 := by
          have := hInv.n_pos
          omega
        have hInv' := Inv.setTrans (c := c) hInv h0lt (by rw [hcur]; omega) hlt
        have hBelow' : LinksBelow (setTrans S 0 c cur) n := by
          intro v
          rw [setTrans_link]
          exact hBelow v
        refine ⟨hInv', hBelow', ?_, ?_, ?_⟩
        · left
          rw [setTrans_next_self]
          simp
        · have h2 := hp
          have h3 := hInv.n_pos
          omega
        · rw [setTrans_len]
          have h0len : (S (0 : Fin N)).len ≤ m := by
            rw [hInv.root_len]
            omega
          exact h0len
      · next hp0 =>
        have hlt : (S p).len < (S cur).len := by
          rw [hcurlen]
          omega
        have hplt : p.val < n + 1 := by omega
        have hInv' := Inv.setTrans (c := c) hInv hplt (by rw [hcur]; omega) hlt
        have hBelow' : LinksBelow (setTrans S p c cur) n := by
          intro v
          rw [setTrans_link]
          exact hBelow v
        have hpne : p ≠ cur := by
          intro he
          rw [he, hcur] at hp
          omega
        have hcurnext' : ∀ a, ((setTrans S p c cur) cur).next a = none := by
          intro a
          have hne : (cur, a) ≠ (p, c) := by
            intro he
            obtain ⟨h1, _⟩ := Prod.mk.inj he
            exact hpne h1.symm
          rw [setTrans_next_other _ _ _ _ _ _ hne]
          exact hcurnext a
        have hcurlen' : ((setTrans S p c cur) cur).len = m + 1 := by
          rw [setTrans_len]
          exact hcurlen
        have hlink_len : ((setTrans S p c cur) (S p).link).len ≤ m := by
          rw [setTrans_len]
          have := hInv.link_lt p (by
            intro he
            exact hp0 (Fin.ext (by rw [he])))
          omega
        have hlink_fuel : ((setTrans S p c cur) (S p).link).len < fuel := by
          rw [setTrans_len]
          have hlt2 := hInv.link_lt p (by
            intro he
            exact hp0 (Fin.ext (by rw [he])))
          omega
        have hlink_lt : ((S p).link).val < n := hBelow p
        obtain ⟨hI, hB, hstop, hltN, hlenN⟩ :=
          ih (setTrans S p c cur) (S p).link hInv' hBelow' hlink_len hlink_fuel
            hlink_lt hcurlen' hcurnext' hcur
        refine ⟨hI, hB, hstop, hltN, hlenN⟩
    · next hmiss =>
      refine ⟨hInv, hBelow, ?_, hp, hlen⟩
      left
      rw [Option.ne_none_iff_isSome.mp hmiss]

/-! ## Counted clone redirection -/

/-- Follow suffix links from `p`, retargeting `c`-transitions that point to
`q` into `clone`.  Returns the final store, stop state and write count. -/
def redirectC (S : Store N) (clone q : Fin N) (c : Fin 4) :
    ℕ → Fin N → Store N × Fin N × ℕ
  | 0, p => (S, p, 0)
  | fuel + 1, p =>
    if _h : (S p).next c = some q then
      if p = 0 then (setTrans S p c clone, 0, 1)
      else
        let r := redirectC (setTrans S p c clone) clone q c fuel (S p).link
        (r.1, r.2.1, r.2.2 + 1)
    else (S, p, 0)

/-- Redirection preserves `Inv` while every visited state is shorter than
the clone.  Lengths strictly decrease along links, so fuel exceeding the
start length suffices. -/
theorem redirectC_inv : ∀ (fuel : ℕ) (S : Store N) (p : Fin N),
    Inv S n m last → (S p).len < (S clone).len → p.val < n →
    clone.val < n → (S p).len < fuel →
    Inv (redirectC S clone q c fuel p).1 n m last := by
  intro fuel
  induction fuel with
  | zero =>
    intro S p hInv hlt hp hclone hfuel
    simp at hfuel
  | succ fuel ih =>
    intro S p hInv hlt hp hclone hfuel
    simp only [redirectC]
    split
    · next hq =>
      have hInv' := Inv.setTrans (c := c) hInv hp hclone hlt
      split
      · next hp0 =>
        exact hInv'
      · next hp0 =>
        have hlen_link : ((setTrans S p c clone) (S p).link).len < fuel := by
          rw [setTrans_len]
          have hlt2 := hInv.link_lt p (by
            intro he
            exact hp0 (Fin.ext (by rw [he])))
          omega
        have hlt_link : ((setTrans S p c clone) (S p).link).len <
            ((setTrans S p c clone) clone).len := by
          rw [setTrans_len, setTrans_len]
          have hlt2 := hInv.link_lt p (by
            intro he
            exact hp0 (Fin.ext (by rw [he])))
          omega
        have hlink_lt : ((S p).link).val < n := hInv.link_lt_n p
        exact ih (setTrans S p c clone) (S p).link hInv' hlt_link hlink_lt
          hclone hlen_link
    · next hq =>
      exact hInv

end AssemblyP1.CleanSuffixExtend
