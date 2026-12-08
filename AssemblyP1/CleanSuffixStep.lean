import AssemblyP1.CleanSuffixExtend

/-!
# Full suffix-automaton extension step (Milestone 1, #506)

Builds on `AssemblyP1.CleanSuffixExtend` (array storage, single writes,
clone, counted walks with invariant preservation).  This module composes
one full extension: push the fresh `last` state, run the suffix-link
walk, then either link directly or allocate a clone and redirect.

Design: the two numeric clone preconditions
(`len (link q) < len p + 1`, `len p + 1 < m + 1`) are checked at runtime
(decidable `Nat` comparisons).  When a check fails the step falls back to
linking `cur` to `q`, which preserves `Inv` unconditionally.  Hence
`extendC_inv` is unconditional (given capacity and walk fuel); the
semantic contract is only that on genuine runs the checks never fail and
the links chosen are the endpos-correct ones.

Proved here:

* `push_linksBelow`: allocation preserves the link bound;
* `redirectC_len`: redirection preserves all state lengths;
* `extendFinish_inv`: the link/clone decision preserves `Inv` on every
  path, with no semantic hypotheses;
* `extendC` / `extendC_inv`: one full extension preserves `Inv` (needs
  only capacity and walk fuel `m < wfuel`, both discharged structurally
  by callers with `wfuel := m + 1`).

No claim of full suffix-automaton semantic correctness is made here.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanSuffixStep

open AssemblyP1.CleanSuffixLinkThreshold
open AssemblyP1.CleanSuffixAutomaton
open AssemblyP1.CleanSuffixExtend

variable {N : ℕ} [NeZero N]
variable {n m : ℕ} {cur clone q last : Fin N} {c : Fin 4}

/-- Allocation preserves the link bound below the old live count (the new
state links to the root). -/
theorem push_linksBelow {S : Store N} {last : Fin N}
    (h : Inv S n m last) (hlb : LinksBelow S n) {cur : Fin N}
    (_hcur : cur.val = n) :
    LinksBelow (push S cur m) n := by
  intro v
  by_cases hvc : v = cur
  · subst v
    rw [push_self]
    simp only [Fin.val_zero]
    have hpos : 0 < n := h.n_pos
    omega
  · rw [push_of_ne hvc]
    exact hlb v

/-- Redirection preserves every state's length (only transitions move). -/
theorem redirectC_len (S : Store N) (clone q : Fin N) (c : Fin 4) :
    ∀ (fuel : ℕ) (p v : Fin N),
    ((redirectC S clone q c fuel p).1 v).len = (S v).len := by
  intro fuel p v
  induction fuel generalizing S p with
  | zero =>
    simp only [redirectC]
  | succ fuel ih =>
    simp only [redirectC]
    split
    · next hqq =>
      split
      · next hp0 =>
        rw [setTrans_len]
      · next hp0 =>
        rw [ih, setTrans_len]
    · next hqq =>
      rfl

/-- Link/clone decision after the walk.  `S1` is the post-walk store,
`pstop` the stop state, `k` the walk write count.  Returns the final
store, the new live count and the redirect write count. -/
def extendFinish (S1 : Store N) (pstop : Fin N) (n m : ℕ) (cur clone : Fin N)
    (c : Fin 4) (rfuel _k : ℕ) : Store N × ℕ × ℕ :=
  match _hq : (S1 pstop).next c with
  | some q =>
    if _hqc : q = cur then (setLink S1 cur 0, n + 1, 0)
    else if _heq : (S1 pstop).len + 1 = (S1 q).len then
      (setLink S1 cur q, n + 1, 0)
    else if _hc1 : (S1 (S1 q).link).len < (S1 pstop).len + 1 then
      if _hc2 : (S1 pstop).len + 1 < m + 1 then
        (setLink (setLink (redirectC (cloneState S1 clone q ((S1 pstop).len + 1))
          clone q c rfuel pstop).1 q clone) cur clone, n + 2,
          (redirectC (cloneState S1 clone q ((S1 pstop).len + 1))
            clone q c rfuel pstop).2.2)
      else (setLink S1 cur q, n + 1, 0)
    else (setLink S1 cur q, n + 1, 0)
  | none =>
    if _h0 : pstop = 0 then (setLink S1 cur 0, n + 1, 0)
    else (S1, n + 1, 0)

/-- Walk preserves every state length (only transitions move). -/
theorem walkC_len (S : Store N) (cur : Fin N) (c : Fin 4) :
    ∀ (fuel : ℕ) (p v : Fin N),
    ((walkC S cur c fuel p).1 v).len = (S v).len := by
  intro fuel p v
  induction fuel generalizing S p with
  | zero =>
    simp only [walkC]
  | succ fuel ih =>
    simp only [walkC]
    split
    · next hmiss =>
      split
      · next hp0 => rw [setTrans_len]
      · next hp0 => rw [ih, setTrans_len]
    · next hmiss => rfl

/-- The link/clone decision preserves `Inv` on every path.  All numeric
facts are either structural (from `hInv1` and `hold`) or runtime-checked.
`hold` says old states kept length `≤ m`; callers discharge it from
length preservation through push and walk. -/
theorem extendFinish_inv {S1 : Store N} {pstop : Fin N} (rfuel k : ℕ)
    (hInv1 : Inv S1 (n + 1) (m + 1) cur) (hpstop : pstop.val < n + 1)
    (hcur : cur.val = n) (hclone : clone.val = n + 1) (hN2 : n + 2 ≤ N)
    (hold : ∀ v, v.val < n → (S1 v).len ≤ m)
    (hfuel : (S1 pstop).len < rfuel) :
    Inv (extendFinish S1 pstop n m cur clone c rfuel k).1
      (extendFinish S1 pstop n m cur clone c rfuel k).2.1 (m + 1) cur := by
  unfold extendFinish
  cases hq : (S1 pstop).next c with
  | some q =>
    dsimp only
    split
    · next hqc =>
      subst q
      refine Inv.setLink hInv1 (by rw [hcur]; omega)
        (by simp only [Fin.val_zero]; omega) ?_
      rw [hInv1.root_len, hInv1.last_len]
      omega
    · next hqc =>
      have hq_lt : q.val < n + 1 := hInv1.next_lt pstop c q hpstop hq
      have hq_old : q.val < n := by
        have hne : q.val ≠ n := fun he => hqc (Fin.ext (he.trans hcur.symm))
        omega
      have hqlen : (S1 q).len ≤ m := hold q hq_old
      have hcurlen : (S1 cur).len = m + 1 := hInv1.last_len
      split
      · next heq =>
        refine Inv.setLink hInv1 (by rw [hcur]; omega) hq_lt ?_
        omega
      · next heq =>
        split
        · next hc1 =>
          split
          · next hc2 =>
            have hpstop_ne : pstop ≠ clone := by
              intro he
              rw [he, hclone] at hpstop
              omega
            have hq_ne : q ≠ clone := by
              intro he
              rw [he, hclone] at hq_lt
              omega
            have hcur_ne : cur ≠ clone := by
              intro he
              rw [he, hclone] at hcur
              omega
            have hltpq := hInv1.next_len pstop c q hpstop hq
            have hclone_lt_q : (S1 pstop).len + 1 < (S1 q).len := by omega
            have hSc :
                Inv (cloneState S1 clone q ((S1 pstop).len + 1)) (n + 2) (m + 1) cur :=
              Inv.cloneState hInv1 hclone hN2 hq_lt hclone_lt_q hc1
            have hlt0 : ((cloneState S1 clone q ((S1 pstop).len + 1)) pstop).len
                < ((cloneState S1 clone q ((S1 pstop).len + 1)) clone).len := by
              rw [cloneState_of_ne _ _ _ _ hpstop_ne, cloneState_self]
              simp only
              omega
            have hp0 : pstop.val < n + 2 := by omega
            have hc0 : clone.val < n + 2 := by omega
            have hfuel0 : ((cloneState S1 clone q ((S1 pstop).len + 1)) pstop).len
                < rfuel := by
              rw [cloneState_of_ne _ _ _ _ hpstop_ne]
              exact hfuel
            have hrdir := redirectC_inv (c := c) (q := q) rfuel
              (cloneState S1 clone q ((S1 pstop).len + 1)) pstop
              hSc hlt0 hp0 hc0 hfuel0
            have hrr : ∀ v, (((redirectC (cloneState S1 clone q ((S1 pstop).len + 1))
                clone q c rfuel pstop).1) v).len
                = ((cloneState S1 clone q ((S1 pstop).len + 1)) v).len :=
              fun v => redirectC_len (cloneState S1 clone q ((S1 pstop).len + 1))
                clone q c rfuel pstop v
            have hclonelen : (((redirectC (cloneState S1 clone q ((S1 pstop).len + 1))
                clone q c rfuel pstop).1) clone).len = (S1 pstop).len + 1 := by
              rw [hrr, cloneState_self]
            have hqlen2 : (((redirectC (cloneState S1 clone q ((S1 pstop).len + 1))
                clone q c rfuel pstop).1) q).len = (S1 q).len := by
              rw [hrr, cloneState_of_ne _ _ _ _ hq_ne]
            have hcurlen2 : (((redirectC (cloneState S1 clone q ((S1 pstop).len + 1))
                clone q c rfuel pstop).1) cur).len = m + 1 := by
              rw [hrr, cloneState_of_ne _ _ _ _ hcur_ne, hInv1.last_len]
            have hq_lt2 : q.val < n + 2 := by omega
            have hlt_q : ((((redirectC (cloneState S1 clone q ((S1 pstop).len + 1))
                clone q c rfuel pstop).1)) clone).len
                < ((((redirectC (cloneState S1 clone q ((S1 pstop).len + 1))
                clone q c rfuel pstop).1)) q).len := by
              rw [hclonelen, hqlen2]
              exact hclone_lt_q
            have h1 : Inv (setLink ((redirectC (cloneState S1 clone q ((S1 pstop).len + 1))
                clone q c rfuel pstop).1) q clone) (n + 2) (m + 1) cur :=
              Inv.setLink hrdir hq_lt2 (by omega) hlt_q
            have hlt_cur : ((setLink ((redirectC (cloneState S1 clone q ((S1 pstop).len + 1))
                clone q c rfuel pstop).1) q clone) clone).len
                < ((setLink ((redirectC (cloneState S1 clone q ((S1 pstop).len + 1))
                clone q c rfuel pstop).1) q clone) cur).len := by
              rw [setLink_len, setLink_len, hclonelen, hcurlen2]
              exact hc2
            have h2 : Inv (setLink (setLink ((redirectC (cloneState S1 clone q
                ((S1 pstop).len + 1)) clone q c rfuel pstop).1) q clone) cur clone)
                (n + 2) (m + 1) cur :=
              Inv.setLink h1 (by rw [hcur]; omega) (by omega) hlt_cur
            exact h2
          · next hc2 =>
            refine Inv.setLink hInv1 (by rw [hcur]; omega) hq_lt ?_
            omega
        · next hc1 =>
          refine Inv.setLink hInv1 (by rw [hcur]; omega) hq_lt ?_
          omega
  | none =>
    dsimp only
    split
    · next h0 =>
      refine Inv.setLink hInv1 (by rw [hcur]; omega)
        (by simp only [Fin.val_zero]; omega) ?_
      rw [hInv1.root_len, hInv1.last_len]
      omega
    · next h0 =>
      exact hInv1

/-- One full extension: push, walk, then link or clone.  Returns the final
store, the new `last` (always `cur`), the new live count, the walk write
count and the redirect write count. -/
def extendC (S : Store N) (last : Fin N) (n m : ℕ) (cur clone : Fin N)
    (c : Fin 4) (wfuel rfuel : ℕ) : Store N × Fin N × ℕ × ℕ × ℕ :=
  let S0 := push S cur m
  let r := walkC S0 cur c wfuel last
  let f := extendFinish r.1 r.2.1 n m cur clone c rfuel r.2.2
  (f.1, cur, f.2.1, r.2.2, f.2.2)

/-- One full extension preserves `Inv`.  Besides capacity, the only
hypothesis is walk fuel exceeding the old text length (`m < wfuel`),
which callers discharge with `wfuel := m + 1`. -/
theorem extendC_inv {S : Store N} {last : Fin N} (wfuel rfuel : ℕ)
    (h : Inv S n m last)
    (hcur : cur.val = n) (hN : n + 1 ≤ N)
    (hwfuel : (S last).len < wfuel) (hrfuel : m < rfuel)
    (hclone : clone.val = n + 1) (hN2 : n + 2 ≤ N) :
    let r := extendC S last n m cur clone c wfuel rfuel
    Inv r.1 r.2.2.1 (m + 1) r.2.1 ∧ r.2.1 = cur := by
  have hS0 : Inv (push S cur m) (n + 1) (m + 1) cur :=
    push_inv h hcur hN
  have hlast_ne : last ≠ cur := by
    intro he
    have hlt := h.last_lt
    rw [he, hcur] at hlt
    have := h.n_pos
    omega
  have hlast_len : ((push S cur m) last).len ≤ m := by
    rw [push_of_ne hlast_ne]
    exact h.len_le last h.last_lt
  have hlast_lt : last.val < n := h.last_lt
  have hBelow0 : LinksBelow (push S cur m) n :=
    push_linksBelow h h.link_lt_n hcur
  have hcurlen0 : ((push S cur m) cur).len = m + 1 := by
    rw [push_self]
  have hcurnext0 : ∀ a, ((push S cur m) cur).next a = none := by
    intro a
    rw [push_self]
  have hS0len : ((push S cur m) last).len < wfuel := by
    rw [push_of_ne hlast_ne]
    exact hwfuel
  obtain ⟨hInv1, hBelow1, hstop, hpstop, hlenstop⟩ :=
    walkC_ok (c := c) wfuel (push S cur m) last hS0 hBelow0 hlast_len hS0len
      hlast_lt hcurlen0 hcurnext0 hcur
  have hpstop' : (walkC (push S cur m) cur c wfuel last).2.1.val < n + 1 := by
    have := hpstop
    omega
  have hhold : ∀ v, v.val < n →
      ((walkC (push S cur m) cur c wfuel last).1 v).len ≤ m := by
    intro v hv
    have hvne : v ≠ cur := by
      intro he
      rw [he, hcur] at hv
      omega
    rw [walkC_len _ _ _ _ _ _, push_of_ne hvne]
    exact h.len_le v hv
  have hrfuel' : ((walkC (push S cur m) cur c wfuel last).1
      (walkC (push S cur m) cur c wfuel last).2.1).len < rfuel := by
    have := hlenstop
    omega
  have hfin := extendFinish_inv (c := c) (rfuel := rfuel) (k := (walkC (push S cur m) cur c wfuel last).2.2)
    (S1 := (walkC (push S cur m) cur c wfuel last).1)
    (pstop := (walkC (push S cur m) cur c wfuel last).2.1)
    hInv1 hpstop' hcur hclone hN2 hhold hrfuel'
  simp only [extendC]
  exact ⟨hfin, trivial⟩

end AssemblyP1.CleanSuffixStep
