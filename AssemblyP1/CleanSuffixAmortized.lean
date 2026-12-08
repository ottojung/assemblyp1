import AssemblyP1.CleanSuffixStep

/-!
# Amortized suffix-automaton construction bound (Milestone 1, #506)

Builds on `AssemblyP1.CleanSuffixStep` (full extension step with
unconditional `Inv` preservation).  This module counts transition writes
and proves the amortized linear bound for the walk phase over a whole
build.

Measure: `presentTrans S n` is the set of live `(state, letter)` pairs
with a transition present.  Every walk write adds exactly one pair
(`presentTrans_setTrans_add`); redirection, link assignment and push
preserve the set (`redirectC_present_eq`, `setLink_present_eq`,
`push_present_eq`); cloning only adds pairs (`clone_present_sub`).
Hence over a whole build the walk-write total is at most the final
number of present pairs, which is at most four times the final
live-state count (`card_presentTrans_le`).  Redirect writes are counted
separately (`redirectC` returns its count); the global redirect total
needs the suffix-link-tree telescoping (endpos theory) and stays an
explicit remaining contract.

Proved here (all structural, no semantic axioms):

* per-operation presence facts (`presentTrans_setTrans_add`,
  `presentTrans_setTrans_same`, `push_present_eq`,
  `clone_present_sub`, `setLink_present_eq`);
* `walkC_count`: walk writes add exactly the returned count;
* `extendFinish_card_ge`, `extendC_card_ge`: finish/extension steps never
  shrink presence (by at least the walk count);
* `extendFinish_nlive_le`, `extendC_nlive_le`, `extendC_nlive_ge`:
  per-step live-count bounds;
* `buildC`, `buildC_ok`: whole-build loop with `Inv` preservation,
  live-count cap, walk total, and exact text-length accounting;
* `buildC_walks_bound`: walk-write total `≤ 4 * nlive_final`.

No claim of full suffix-automaton semantic correctness is made here.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanSuffixAmortized

open AssemblyP1.CleanSuffixLinkThreshold
open AssemblyP1.CleanSuffixAutomaton
open AssemblyP1.CleanSuffixExtend
open AssemblyP1.CleanSuffixStep

variable {N : ℕ} [NeZero N]
variable {n m : ℕ} {cur clone q last : Fin N} {c : Fin 4}

/-! ## Transition presence -/

/-- Live `(state, letter)` pairs with a transition present. -/
def presentTrans (S : Store N) (n : ℕ) : Finset (Fin N × Fin 4) :=
  Finset.univ.filter (fun x => x.1.val < n && ((S x.1).next x.2).isSome)

omit [NeZero N] in
theorem mem_presentTrans (S : Store N) (n : ℕ) (x : Fin N × Fin 4) :
    x ∈ presentTrans S n ↔ x.1.val < n ∧ (((S x.1).next x.2).isSome = true) := by
  simp [presentTrans, Bool.and_eq_true]

omit [NeZero N] in
/-- States below `n` are exactly `n` in number. -/
theorem card_liveVals (hn : n ≤ N) :
    (Finset.univ.filter (fun v : Fin N => v.val < n)).card = n := by
  have himg : Finset.univ.filter (fun v : Fin N => v.val < n) =
      Finset.image (fun i : Fin n => (⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩ : Fin N))
        Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv
      exact ⟨⟨v.val, hv⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    simp only [Fin.mk.injEq] at hab
    exact Fin.ext hab

omit [NeZero N] in
/-- At most four present pairs per live state. -/
theorem card_presentTrans_le (S : Store N) (n : ℕ) (hn : n ≤ N) :
    (presentTrans S n).card ≤ 4 * n := by
  have hsub : presentTrans S n ⊆
      (Finset.univ.filter (fun v : Fin N => v.val < n)) ×ˢ (Finset.univ : Finset (Fin 4)) := by
    intro x hx
    rw [mem_presentTrans] at hx
    rw [Finset.mem_product, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, hx.1⟩, Finset.mem_univ _⟩
  calc (presentTrans S n).card
      ≤ (((Finset.univ.filter (fun v : Fin N => v.val < n)) ×ˢ (Finset.univ : Finset (Fin 4))).card) :=
        Finset.card_le_card hsub
    _ = 4 * n := by
        rw [Finset.card_product, card_liveVals hn, Finset.card_univ, Fintype.card_fin]
        ring

omit [NeZero N] in
/-- Writing a missing transition adds exactly one present pair. -/
theorem presentTrans_setTrans_add (S : Store N) (p : Fin N) (c : Fin 4) (t : Fin N)
    (n : ℕ) (hmiss : (S p).next c = none) (hp : p.val < n) :
    (presentTrans (setTrans S p c t) n).card = (presentTrans S n).card + 1 := by
  have hset : presentTrans (setTrans S p c t) n = insert (p, c) (presentTrans S n) := by
    ext ⟨v, a⟩
    simp only [mem_presentTrans, Finset.mem_insert, Prod.mk.injEq]
    by_cases hpa : (v, a) = (p, c)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpa
      simp only [true_and, setTrans_next_self, Option.isSome_some]
      constructor
      · intro _; exact Or.inl trivial
      · intro _; exact ⟨hp, trivial⟩
    · have hne : (v, a) ≠ (p, c) := hpa
      rw [setTrans_next_other _ _ _ _ _ _ hne]
      constructor
      · intro hcon
        exact Or.inr hcon
      · intro hcon
        rcases hcon with heq | hcon
        · exact absurd heq (by simpa using hpa)
        · exact hcon
  rw [hset]
  apply Finset.card_insert_of_notMem
  rw [mem_presentTrans]
  simp [hmiss]

omit [NeZero N] in
/-- Retargeting an existing transition preserves the present set. -/
theorem presentTrans_setTrans_same (S : Store N) (p : Fin N) (c : Fin 4) (t q : Fin N)
    (n : ℕ) (hq : (S p).next c = some q) :
    presentTrans (setTrans S p c t) n = presentTrans S n := by
  ext ⟨v, a⟩
  simp only [mem_presentTrans]
  by_cases hpa : (v, a) = (p, c)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpa
    rw [setTrans_next_self, hq]
    simp
  · rw [setTrans_next_other _ _ _ _ _ _ hpa]

/-- Push preserves the present set (the fresh state has no transitions). -/
theorem push_present_eq (S : Store N) (cur : Fin N) (m n : ℕ)
    (hcur : cur.val = n) :
    presentTrans (push S cur m) (n + 1) = presentTrans S n := by
  ext ⟨v, a⟩
  simp only [mem_presentTrans]
  by_cases hvc : v = cur
  · subst v
    rw [push_self]
    simp only [Option.isSome_none]
    have : ¬ (↑cur < n) := by rw [hcur]; exact Nat.lt_irrefl _
    simp [this]
  · rw [push_of_ne hvc]
    have hne : v.val ≠ n := fun he => hvc (Fin.ext (he.trans hcur.symm))
    constructor
    · intro ⟨hlt, hs⟩
      have : v.val < n := by omega
      exact ⟨this, hs⟩
    · intro ⟨hlt, hs⟩
      exact ⟨by omega, hs⟩

omit [NeZero N] in
/-- Cloning only adds present pairs. -/
theorem clone_present_sub (S : Store N) (clone q : Fin N) (newLen n : ℕ)
    (hclone : clone.val = n) :
    presentTrans S n ⊆ presentTrans (cloneState S clone q newLen) (n + 1) := by
  intro x hx
  obtain ⟨v, a⟩ := x
  rw [mem_presentTrans] at hx ⊢
  obtain ⟨hlt, hs⟩ := hx
  have hne : v ≠ clone := by
    intro he
    rw [he, hclone] at hlt
    omega
  rw [cloneState_of_ne _ _ _ _ hne]
  exact ⟨by omega, hs⟩

omit [NeZero N] in
/-- Link assignment preserves the present set. -/
theorem setLink_present_eq (S : Store N) (u w : Fin N) (n : ℕ) :
    presentTrans (setLink S u w) n = presentTrans S n := by
  ext ⟨v, a⟩
  simp only [mem_presentTrans, setLink_next]

/-! ## Walk counting -/

/-- Walk writes add exactly the returned count.  Same context as
`walkC_ok`; only the counting conclusion is new. -/
theorem walkC_count :
    ∀ (fuel : ℕ) (S : Store N) (p : Fin N),
    Inv S (n + 1) (m + 1) cur → LinksBelow S n → (S p).len ≤ m →
    p.val < n → (S cur).len = m + 1 → (∀ a, (S cur).next a = none) →
    cur.val = n →
    (presentTrans (walkC S cur c fuel p).1 (n + 1)).card =
      (presentTrans S (n + 1)).card + (walkC S cur c fuel p).2.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro S p hInv hBelow hlen hp hcurlen hcurnext hcur
    simp only [walkC, Nat.add_zero]
  | succ fuel ih =>
    intro S p hInv hBelow hlen hp hcurlen hcurnext hcur
    simp only [walkC]
    split
    · next hmiss =>
      split
      · next hp0 =>
        exact presentTrans_setTrans_add _ _ _ _ _ hmiss (by omega)
      · next hp0 =>
        dsimp only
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
          have hlt2 := hInv.link_lt p (by
            intro he
            exact hp0 (Fin.ext (by rw [he])))
          omega
        have hlink_lt : ((S p).link).val < n := hBelow p
        have hih := ih (setTrans S p c cur) (S p).link hInv' hBelow' hlink_len
          hlink_lt hcurlen' hcurnext' hcur
        rw [hih, presentTrans_setTrans_add _ _ _ _ _ hmiss (by omega)]
        omega
    · next hmiss =>
      simp

/-- Redirection preserves the present set (retargeting only). -/
theorem redirectC_present_eq (clone q : Fin N) :
    ∀ (fuel : ℕ) (S : Store N) (p : Fin N) (n : ℕ),
    presentTrans (redirectC S clone q c fuel p).1 n = presentTrans S n := by
  intro fuel
  induction fuel with
  | zero =>
    intro S p n
    simp only [redirectC]
  | succ fuel ih =>
    intro S p n
    simp only [redirectC]
    split
    · next hq =>
      split
      · next hp0 =>
        exact presentTrans_setTrans_same _ _ _ _ _ _ hq
      · next hp0 =>
        dsimp only
        rw [ih, presentTrans_setTrans_same _ _ _ _ _ _ hq]
    · next hq => rfl

/-! ## Single-extension count -/

/-- The finish step never shrinks presence. -/
theorem extendFinish_card_ge (S1 : Store N) (pstop : Fin N) (n m : ℕ)
    (cur clone : Fin N) (c : Fin 4) (rfuel k : ℕ)
    (hclone : clone.val = n + 1) :
    (presentTrans S1 (n + 1)).card ≤
      (presentTrans (extendFinish S1 pstop n m cur clone c rfuel k).1
        (extendFinish S1 pstop n m cur clone c rfuel k).2.1).card := by
  unfold extendFinish
  cases hq : (S1 pstop).next c with
  | some q =>
    dsimp only
    split
    · next hqc =>
      rw [setLink_present_eq]
    · next hqc =>
      split
      · next heq =>
        rw [setLink_present_eq]
      · next heq =>
        split
        · next hc1 =>
          split
          · next hc2 =>
            dsimp only
            have hsub := clone_present_sub S1 clone q ((S1 pstop).len + 1) (n + 1) hclone
            have hle : (presentTrans S1 (n + 1)).card ≤
                (presentTrans (cloneState S1 clone q ((S1 pstop).len + 1)) (n + 2)).card :=
              Finset.card_le_card hsub
            have e1 : (presentTrans (setLink (setLink (redirectC (cloneState S1 clone q ((S1 pstop).len + 1)) clone q c rfuel pstop).1 q clone) cur clone) (n + 2)).card
                = (presentTrans ((redirectC (cloneState S1 clone q ((S1 pstop).len + 1)) clone q c rfuel pstop).1) (n + 2)).card := by
              rw [setLink_present_eq, setLink_present_eq]
            have e2 : (presentTrans ((redirectC (cloneState S1 clone q ((S1 pstop).len + 1)) clone q c rfuel pstop).1) (n + 2)).card
                = (presentTrans (cloneState S1 clone q ((S1 pstop).len + 1)) (n + 2)).card := by
              rw [redirectC_present_eq]
            omega
          · next hc2 =>
            rw [setLink_present_eq]
        · next hc1 =>
          rw [setLink_present_eq]
  | none =>
    dsimp only
    split
    · next h0 =>
      rw [setLink_present_eq]
    · next h0 => rfl

/-- One extension grows presence by at least its walk count. -/
theorem extendC_card_ge (S : Store N) (last : Fin N) (wfuel rfuel : ℕ)
    (h : Inv S n m last)
    (hcur : cur.val = n) (hclone : clone.val = n + 1) :
    (presentTrans S n).card + (extendC S last n m cur clone c wfuel rfuel).2.2.2.1 ≤
      (presentTrans (extendC S last n m cur clone c wfuel rfuel).1
        (extendC S last n m cur clone c wfuel rfuel).2.2.1).card := by
  have hlast_ne : last ≠ cur := by
    intro he
    have hlt := h.last_lt
    rw [he, hcur] at hlt
    have := h.n_pos
    omega
  have hSpush : (presentTrans (push S cur m) (n + 1)).card =
      (presentTrans S n).card := by
    rw [push_present_eq _ _ _ _ hcur]
  have hW : (presentTrans (walkC (push S cur m) cur c wfuel last).1 (n + 1)).card =
      (presentTrans (push S cur m) (n + 1)).card +
        (walkC (push S cur m) cur c wfuel last).2.2 := by
    apply walkC_count (c := c)
    · exact push_inv h hcur (by have := h.n_le; omega)
    · exact push_linksBelow h h.link_lt_n hcur
    · rw [push_of_ne hlast_ne]
      exact h.len_le last h.last_lt
    · have := h.last_lt
      omega
    · rw [push_self]
    · intro a
      rw [push_self]
    · exact hcur
  have hF := extendFinish_card_ge
    (walkC (push S cur m) cur c wfuel last).1
    (walkC (push S cur m) cur c wfuel last).2.1
    n m cur clone c rfuel (walkC (push S cur m) cur c wfuel last).2.2 hclone
  simp only [extendC]
  omega

/-- The finish step adds at most one live state on top of the walk's one. -/
theorem extendFinish_nlive_le (S1 : Store N) (pstop : Fin N) (n m : ℕ)
    (cur clone : Fin N) (c : Fin 4) (rfuel k : ℕ) :
    (extendFinish S1 pstop n m cur clone c rfuel k).2.1 ≤ n + 2 := by
  unfold extendFinish
  cases hq : (S1 pstop).next c with
  | some q =>
    dsimp only
    split
    · next hqc =>
      dsimp only
      omega
    · next hqc =>
      split
      · next heq =>
        dsimp only
        omega
      · next heq =>
        split
        · next hc1 =>
          split
          · next hc2 =>
            dsimp only
            omega
          · next hc2 =>
            dsimp only
            omega
        · next hc1 =>
          dsimp only
          omega
  | none =>
    dsimp only
    split
    · next h0 =>
      dsimp only
      omega
    · next h0 =>
      dsimp only
      omega

/-- One extension adds at most two live states. -/
theorem extendC_nlive_le (S : Store N) (last : Fin N) (n m : ℕ) (cur clone : Fin N)
    (c : Fin 4) (wfuel rfuel : ℕ) :
    (extendC S last n m cur clone c wfuel rfuel).2.2.1 ≤ n + 2 := by
  simp only [extendC]
  exact extendFinish_nlive_le _ _ _ _ _ _ _ _ _

/-- One extension adds at least one live state. -/
theorem extendC_nlive_ge (S : Store N) (last : Fin N) (n m : ℕ) (cur clone : Fin N)
    (c : Fin 4) (wfuel rfuel : ℕ) :
    n + 1 ≤ (extendC S last n m cur clone c wfuel rfuel).2.2.1 := by
  simp only [extendC]
  unfold extendFinish
  cases hq : ((walkC (push S cur m) cur c wfuel last).1
      (walkC (push S cur m) cur c wfuel last).2.1).next c with
  | some q =>
    dsimp only
    split
    · next hqc => dsimp only; omega
    · next hqc =>
      split
      · next heq => dsimp only; omega
      · next heq =>
        split
        · next hc1 =>
          split
          · next hc2 => dsimp only; omega
          · next hc2 => dsimp only; omega
        · next hc1 => dsimp only; omega
  | none =>
    dsimp only
    split
    · next h0 => dsimp only; omega
    · next h0 => dsimp only; omega

/-! ## Whole-build loop -/

/-- Build accumulator. -/
structure BState (N : ℕ) where
  store : Store N
  last : Fin N
  nlive : ℕ
  mlen : ℕ
  walks : ℕ
  redirs : ℕ

/-- Whole-build loop over the text.  Each character extends by at most two
states; capacity failure stops early (then bounds hold trivially). -/
def buildC (s : BState N) : List (Fin 4) → BState N
  | [] => s
  | c :: cs =>
    if h : s.nlive + 2 ≤ N then
      let cur : Fin N := ⟨s.nlive, by omega⟩
      let clone : Fin N := ⟨s.nlive + 1, by omega⟩
      let r := extendC s.store s.last s.nlive s.mlen cur clone c (s.mlen + 1) (s.mlen + 1)
      buildC ⟨r.1, r.2.1, r.2.2.1, s.mlen + 1, s.walks + r.2.2.2.1, s.redirs + r.2.2.2.2⟩ cs
    else s

/-- Whole-build correctness, live cap, text length and walk bound. -/
theorem buildC_ok (s : BState N) (cs : List (Fin 4))
    (hn : s.nlive ≤ N) (hcap : s.nlive + 2 * cs.length ≤ N)
    (hpos : 1 ≤ s.nlive)
    (hInv : Inv s.store s.nlive s.mlen s.last) :
    Inv (buildC s cs).store (buildC s cs).nlive (buildC s cs).mlen (buildC s cs).last ∧
    (buildC s cs).walks + (presentTrans s.store s.nlive).card ≤
      s.walks + (presentTrans (buildC s cs).store (buildC s cs).nlive).card ∧
    (buildC s cs).nlive ≤ s.nlive + 2 * cs.length ∧
    (buildC s cs).mlen = s.mlen + cs.length := by
  induction cs generalizing s with
  | nil =>
    simp only [buildC]
    exact ⟨hInv, Nat.le_refl _, by simp, by simp⟩
  | cons c cs ih =>
    simp only [buildC]
    split
    · next hcap1 =>
      have hcur : (⟨s.nlive, by omega⟩ : Fin N).val = s.nlive := rfl
      have hclone : (⟨s.nlive + 1, by omega⟩ : Fin N).val = s.nlive + 1 := rfl
      have hN : s.nlive + 1 ≤ N := by omega
      have hN2 : s.nlive + 2 ≤ N := hcap1
      have hwfuel : (s.store s.last).len < s.mlen + 1 := by
        have := hInv.last_len
        omega
      have hrfuel : s.mlen < s.mlen + 1 := Nat.lt_succ_self _
      have hstep := extendC_inv (c := c) (s.mlen + 1) (s.mlen + 1) hInv hcur hN hwfuel hrfuel hclone hN2
      simp only at hstep
      obtain ⟨hInvStep, hlastStep⟩ := hstep
      have hcard := extendC_card_ge (c := c) s.store s.last (s.mlen + 1) (s.mlen + 1)
        hInv hcur hclone
      have hnlive := extendC_nlive_le s.store s.last s.nlive s.mlen (⟨s.nlive, by omega⟩ : Fin N) (⟨s.nlive + 1, by omega⟩ : Fin N) c (s.mlen + 1) (s.mlen + 1)
      have hcap' : (extendC s.store s.last s.nlive s.mlen (⟨s.nlive, by omega⟩ : Fin N) (⟨s.nlive + 1, by omega⟩ : Fin N) c (s.mlen + 1) (s.mlen + 1)).2.2.1
          + 2 * cs.length ≤ N := by
        have hlen : (c :: cs).length = cs.length + 1 := rfl
        have := hcap
        have hnn := hnlive
        omega
      have hnge := extendC_nlive_ge s.store s.last s.nlive s.mlen (⟨s.nlive, by omega⟩ : Fin N) (⟨s.nlive + 1, by omega⟩ : Fin N) c (s.mlen + 1) (s.mlen + 1)
      have hpos' : 1 ≤ (extendC s.store s.last s.nlive s.mlen (⟨s.nlive, by omega⟩ : Fin N) (⟨s.nlive + 1, by omega⟩ : Fin N) c (s.mlen + 1) (s.mlen + 1)).2.2.1 := by
        have := hpos
        omega
      have hInv' : Inv (extendC s.store s.last s.nlive s.mlen (⟨s.nlive, by omega⟩ : Fin N) (⟨s.nlive + 1, by omega⟩ : Fin N) c (s.mlen + 1) (s.mlen + 1)).1
          (extendC s.store s.last s.nlive s.mlen (⟨s.nlive, by omega⟩ : Fin N) (⟨s.nlive + 1, by omega⟩ : Fin N) c (s.mlen + 1) (s.mlen + 1)).2.2.1
          (s.mlen + 1)
          (extendC s.store s.last s.nlive s.mlen (⟨s.nlive, by omega⟩ : Fin N) (⟨s.nlive + 1, by omega⟩ : Fin N) c (s.mlen + 1) (s.mlen + 1)).2.1 := by
        exact hInvStep
      obtain ⟨hI, hW, hN', hM⟩ := ih
        ⟨(extendC s.store s.last s.nlive s.mlen (⟨s.nlive, by omega⟩ : Fin N) (⟨s.nlive + 1, by omega⟩ : Fin N) c (s.mlen + 1) (s.mlen + 1)).1,
         (extendC s.store s.last s.nlive s.mlen (⟨s.nlive, by omega⟩ : Fin N) (⟨s.nlive + 1, by omega⟩ : Fin N) c (s.mlen + 1) (s.mlen + 1)).2.1,
         (extendC s.store s.last s.nlive s.mlen (⟨s.nlive, by omega⟩ : Fin N) (⟨s.nlive + 1, by omega⟩ : Fin N) c (s.mlen + 1) (s.mlen + 1)).2.2.1,
         s.mlen + 1,
         s.walks + (extendC s.store s.last s.nlive s.mlen (⟨s.nlive, by omega⟩ : Fin N) (⟨s.nlive + 1, by omega⟩ : Fin N) c (s.mlen + 1) (s.mlen + 1)).2.2.2.1,
         s.redirs + (extendC s.store s.last s.nlive s.mlen (⟨s.nlive, by omega⟩ : Fin N) (⟨s.nlive + 1, by omega⟩ : Fin N) c (s.mlen + 1) (s.mlen + 1)).2.2.2.2⟩
        (by dsimp only; omega) hcap' hpos' hInv'
      refine ⟨hI, ?_, ?_, ?_⟩
      · dsimp only at hW hcard
        omega
      · dsimp only at hN'
        have hnn := hnlive
        have hlen : (c :: cs).length = cs.length + 1 := rfl
        omega
      · dsimp only at hM
        have hlen : (c :: cs).length = cs.length + 1 := rfl
        omega
    · next hcap1 =>
      have hlen : (c :: cs).length = cs.length + 1 := rfl
      have hfalse : False := by omega
      exact False.elim hfalse

/-- Walk-write total over a build from the empty store: at most four times
the final live count, hence linear in the text length. -/
theorem buildC_walks_bound (s : BState N) (cs : List (Fin 4))
    (hn : s.nlive ≤ N) (hcap : s.nlive + 2 * cs.length ≤ N)
    (hpos : 1 ≤ s.nlive) (hwalks : s.walks = 0)
    (hInv : Inv s.store s.nlive s.mlen s.last) :
    (buildC s cs).walks ≤ 4 * (buildC s cs).nlive := by
  obtain ⟨hI, hW, hN, hM⟩ := buildC_ok s cs hn hcap hpos hInv
  have hle := card_presentTrans_le (buildC s cs).store (buildC s cs).nlive
    (by have := hI.n_le; exact this)
  omega

end AssemblyP1.CleanSuffixAmortized
