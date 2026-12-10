import AssemblyP1.CleanSignedBalanceOffset
import AssemblyP1.CleanLargeCountVector
import AssemblyP1.CleanCounterWidth
import AssemblyP1.CleanRAMRegisterFrame

/-!
# Fixed-loop offset balance scan over flat edge records

Issue #506, clean model only.  This module refines the dense balance update of
`CleanArrayBalance.updateTwo` by one fixed `Code` loop that reads edge records
from flat addressed memory and updates the shifted balance words of
`CleanSignedBalanceOffset` at an arbitrary balance base, disjoint from the
edge region.

The loop body is fixed: nine instructions load the two endpoints and the
weight of the current record, form the two balance addresses, advance the
record pointer and decrement the remaining count; then the existing
six-instruction `updateCode` of `CleanRAMGraphBalance` performs the two-endpoint
update.  There is no input-dependent code generation.

The induction matches `CleanLargeCountVector.indexedWeights` with the
`CleanArrayFold.foldUpdates` fold.  It does not use candidate validity: every
edge weight is at most `h`, so the prefix bound `k*h` holds for rejected
candidates as well.  Self loops, the intermediate addition fit and the
read-only edge region are all covered.

This is an operational refinement statement for the clean RAM model only.  It
does not claim a compiler correctness theorem, an end-to-end O(nL)
certificate, or any statistical result, and it does not touch the estimator
or the noisy model.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace AssemblyP1.CleanBalanceScanRAM

open CleanRAMMachine CleanRAMArithmetic CleanRAMGraphBalance CleanArrayBalance
open CleanArrayFold CleanArrayFlow CleanSignedBalanceOffset
open CleanRAMSparseAccum CleanLargeCountVector CleanCounterWidth CleanRAMRegisterFrame
open CleanObservedGraph

/-! ## Registers and fixed code -/

/-- Remaining edge records. -/
def rRem : Reg := 4
/-- Current edge record address. -/
def rPtr : Reg := 5
/-- Balance array base address. -/
def rBase : Reg := 6
/-- Address scratch. -/
def rTmp : Reg := 7
def rOne : Reg := 10
def rTwo : Reg := 11
def rThree : Reg := 12

attribute [local simp] rRem rPtr rBase rTmp rOne rTwo rThree rI rJ rW rVal
attribute [local simp] Function.update_of_ne

/-- One record step: load the two endpoints and the weight from consecutive
flat words, form the two balance addresses, advance the record pointer and
decrement the remaining count.  The following `updateCode` uses registers
`rI`, `rJ`, `rW` as its two addresses and weight. -/
def scanStep : List Instr :=
  [.load rTmp rPtr,
   .bin .add rI rBase rTmp,
   .bin .add rTmp rPtr rOne,
   .load rJ rTmp,
   .bin .add rJ rBase rJ,
   .bin .add rTmp rPtr rTwo,
   .load rW rTmp,
   .bin .add rPtr rPtr rThree,
   .bin .sub rRem rRem rOne]

def scanBody : Code := .seq (block scanStep) updateCode

def scanCode : Code := .loop rRem scanBody

theorem scanStep_length : scanStep.length = 9 := by decide

/-! ## Invariants -/

/-- The balance words at `base + v` hold the shifted encoding of the array
entry `a[v]`, for the `K` balance entries. -/
def BalMem {w : ℕ} (s : State w) (base M K : ℕ) (a : Array ℤ) : Prop :=
  ∀ v : Fin K,
    s.mem (encode w (base + v.val)) = encode w (shift M a[v.val]!)

/-- Flat edge records: three consecutive words per edge, starting at `ptr`. -/
def FlatEdges {w K : ℕ} (s : State w) (ptr : ℕ) :
    List (Fin K × Fin K × ℕ) → Prop
  | [] => True
  | (i, j, wt) :: rest =>
      s.mem (encode w ptr) = encode w i.val ∧
      s.mem (encode w (ptr + 1)) = encode w j.val ∧
      s.mem (encode w (ptr + 2)) = encode w wt ∧
      FlatEdges s (ptr + 3) rest

/-- The balance region `[base, base+K)` and the edge region
`[ptr, ptr+3m)` do not overlap. -/
def RegionsDisjoint (base K ptr m : ℕ) : Prop :=
  base + K ≤ ptr ∨ ptr + 3 * m ≤ base

/-- Every balance entry is bounded by `b`. -/
def Bound (K : ℕ) (a : Array ℤ) (b : ℕ) : Prop :=
  ∀ v : Fin K, |a[v.val]!| ≤ (b : ℤ)

/-- Natural record weights read from memory, viewed as the integer weights of
the source balance fold. -/
def withInt {K : ℕ} (es : List (Fin K × Fin K × ℕ)) : List (Fin K × Fin K × ℤ) :=
  es.map fun e => (e.1, e.2.1, (e.2.2 : ℤ))

/-- Register and constant invariant of the scan loop. -/
structure Ready {w : ℕ} (s : State w) (base ptr rem : ℕ) : Prop where
  rem : regVal s rRem = rem
  ptr : regVal s rPtr = ptr
  base : regVal s rBase = base
  one : regVal s rOne = 1
  two : regVal s rTwo = 2
  three : regVal s rThree = 3

/-! ## Region arithmetic -/

theorem regions_disjoint_point {base K ptr m : ℕ}
    (h : RegionsDisjoint base K ptr m) :
    ∀ v : Fin K, ∀ t : ℕ, t < 3 * m → base + v.val ≠ ptr + t := by
  intro v t ht he
  rcases h with h | h
  · have : base + v.val < ptr := by omega
    omega
  · have : ptr + t < base := by omega
    omega

theorem regions_disjoint_step {base K ptr m : ℕ}
    (h : RegionsDisjoint base K ptr (m + 1)) :
    RegionsDisjoint base K (ptr + 3) m := by
  unfold RegionsDisjoint at *
  omega

/-! ## Update at an arbitrary base

The existing signed-offset lemmas are stated at address `encode w v`.  The
scan addresses are `encode w (base + v)`, so the endpoint relation, the
memory relation and the magnitude bound are restated at a base. -/

/-- Signed-offset relation for a distinct edge at an arbitrary base. -/
theorem offset_updateTwo_distinct_base {w : ℕ} (s : State w) (a : Array ℤ)
    (base i j wt M : ℕ)
    (hiw : base + i < 2 ^ w) (hjw : base + j < 2 ^ w) (hwt : wt < 2 ^ w)
    (hia : i < a.size) (hja : j < a.size) (hij : i ≠ j)
    (hMi : |a[i]'hia| ≤ (M : ℤ)) (hMi' : |a[i]'hia + (wt : ℤ)| ≤ (M : ℤ))
    (hMj : |a[j]'hja| ≤ (M : ℤ)) (hMj' : |a[j]'hja - (wt : ℤ)| ≤ (M : ℤ))
    (hshift_i : shift M (a[i]'hia) < 2 ^ w)
    (hshift_j : shift M (a[j]'hja) < 2 ^ w)
    (hadd : shift M (a[i]'hia) + wt < 2 ^ w)
    (hsub : wt ≤ shift M (a[j]'hja))
    (hi : regVal s rI = base + i) (hj : regVal s rJ = base + j)
    (hw : regVal s rW = wt)
    (hmi : s.mem (encode w (base + i)) = encode w (shift M (a[i]'hia)))
    (hmj : s.mem (encode w (base + j)) = encode w (shift M (a[j]'hja))) :
    ∃ t, Runs updateCode s t (2 * updateInstrs.length + 1) ∧
      t.mem (encode w (base + i)) = encode w (shift M
        ((updateTwo a ⟨i, hia⟩ ⟨j, hja⟩ (wt : ℤ))[i]'
          (by rw [size_updateTwo]; exact hia))) ∧
      t.mem (encode w (base + j)) = encode w (shift M
        ((updateTwo a ⟨i, hia⟩ ⟨j, hja⟩ (wt : ℤ))[j]'
          (by rw [size_updateTwo]; exact hja))) ∧
      (∀ addr, addr ≠ encode w (base + i) →
        addr ≠ encode w (base + j) → t.mem addr = s.mem addr) := by
  have hijA : base + i ≠ base + j := by omega
  obtain ⟨t, hrun, hti, htj, hframe⟩ :=
    update_runs_distinct s (base + i) (base + j) wt
      (shift M (a[i]'hia)) (shift M (a[j]'hja))
      hijA hiw hjw hwt hshift_i hshift_j hi hj hw hmi hmj hadd hsub
  have hijF : (⟨i, hia⟩ : Fin a.size) ≠ ⟨j, hja⟩ := by
    intro hc
    exact hij (congrArg Fin.val hc)
  refine ⟨t, hrun, ?_, ?_, hframe⟩
  · rw [get_updateTwo_left _ _ _ _ hijF, shift_add hMi hMi']
    exact hti
  · rw [get_updateTwo_right _ _ _ _ hijF, shift_sub hMj hMj']
    exact htj

/-- Signed-offset relation at a self-loop at an arbitrary base: the RAM body
restores memory and the entry is unchanged. -/
theorem offset_updateTwo_same_base {w : ℕ} (s : State w) (a : Array ℤ)
    (base i wt M : ℕ) (hiw : base + i < 2 ^ w) (hwt : wt < 2 ^ w)
    (hia : i < a.size)
    (hshift : shift M (a[i]'hia) < 2 ^ w)
    (hadd : shift M (a[i]'hia) + wt < 2 ^ w)
    (hi : regVal s rI = base + i) (hj : regVal s rJ = base + i)
    (hw : regVal s rW = wt)
    (hmi : s.mem (encode w (base + i)) = encode w (shift M (a[i]'hia))) :
    ∃ t, Runs updateCode s t (2 * updateInstrs.length + 1) ∧ t.mem = s.mem ∧
      (updateTwo a ⟨i, hia⟩ ⟨i, hia⟩ (wt : ℤ))[i]'
        (by rw [size_updateTwo]; exact hia) = a[i]'hia := by
  obtain ⟨t, hrun, hmem⟩ :=
    update_runs_same s (base + i) wt (shift M (a[i]'hia)) hiw hwt hshift
      hi hj hw hmi hadd
  exact ⟨t, hrun, hmem, get_updateTwo_same a ⟨i, hia⟩ (wt : ℤ)⟩

/-- Pointwise, a self-loop update is the identity. -/
theorem updateTwo_same_entry (a : Array ℤ) (i : Fin a.size) (wt : ℤ)
    (v : Fin a.size) :
    (updateTwo a i i wt)[v.val]! = a[v.val]! := by
  rw [updateTwo_at]
  by_cases h : i = v
  · subst h; simp
  · simp [h]

/-- Shifted memory relation at both endpoints and a frame determine the
shifted relation for the whole array after one `updateTwo`, at an arbitrary
base. -/
theorem shift_mem_updateTwo_K {w M K : ℕ} (s t : State w) (a : Array ℤ)
    (hm : a.size = K) (base : ℕ) (i j : Fin K) (wt : ℤ)
    (hbase : base + K ≤ 2 ^ w)
    (hmem : ∀ v : Fin K,
      s.mem (encode w (base + v.val)) = encode w (shift M a[v.val]!))
    (hti : t.mem (encode w (base + i.val)) = encode w (shift M
      ((updateTwo a ⟨i.val, by rw [hm]; exact i.isLt⟩
        ⟨j.val, by rw [hm]; exact j.isLt⟩ wt)[i.val]!)))
    (htj : t.mem (encode w (base + j.val)) = encode w (shift M
      ((updateTwo a ⟨i.val, by rw [hm]; exact i.isLt⟩
        ⟨j.val, by rw [hm]; exact j.isLt⟩ wt)[j.val]!)))
    (hframe : ∀ addr, addr ≠ encode w (base + i.val) →
      addr ≠ encode w (base + j.val) → t.mem addr = s.mem addr) :
    ∀ v : Fin K, t.mem (encode w (base + v.val)) = encode w (shift M
      ((updateTwo a ⟨i.val, by rw [hm]; exact i.isLt⟩
        ⟨j.val, by rw [hm]; exact j.isLt⟩ wt)[v.val]!)) := by
  intro v
  by_cases hvi : v = i
  · subst v; exact hti
  · by_cases hvj : v = j
    · subst v; exact htj
    · have hv : v.val < a.size := by rw [hm]; exact v.isLt
      have hi : i.val < a.size := by rw [hm]; exact i.isLt
      have hj : j.val < a.size := by rw [hm]; exact j.isLt
      have hbasev : base + v.val < 2 ^ w := by omega
      have hbasei : base + i.val < 2 ^ w := by omega
      have hbasej : base + j.val < 2 ^ w := by omega
      have hnei : encode w (base + v.val) ≠ encode w (base + i.val) := by
        intro hc
        apply hvi
        apply Fin.ext
        have hval := congrArg Fin.val hc
        rw [encode_exact _ _ hbasev, encode_exact _ _ hbasei] at hval
        omega
      have hnej : encode w (base + v.val) ≠ encode w (base + j.val) := by
        intro hc
        apply hvj
        apply Fin.ext
        have hval := congrArg Fin.val hc
        rw [encode_exact _ _ hbasev, encode_exact _ _ hbasej] at hval
        omega
      rw [hframe _ hnei hnej, hmem v]
      rw [getElem!_pos a v.val hv,
        getElem!_pos (updateTwo a ⟨i.val, hi⟩ ⟨j.val, hj⟩ wt) v.val
          (by rw [size_updateTwo]; exact hv)]
      rw [get_updateTwo_other a ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨v.val, hv⟩ wt
        (fun hc => hvi (Fin.ext (congrArg (fun x : Fin a.size => x.val) hc)))
        (fun hc => hvj (Fin.ext (congrArg (fun x : Fin a.size => x.val) hc)))]

/-- One update keeps every entry inside `(k+1)*h` when the input entries are
inside `k*h` and the weight is a nonnegative integer of size at most `h`.
This is the bound part of `step_invariant`, independent of addressing. -/
theorem updateTwo_bound_K {K : ℕ} (a : Array ℤ) (hm : a.size = K)
    (i j : Fin K) (wt : ℤ) (h k : ℕ)
    (hbound : ∀ v : Fin K, |a[v.val]!| ≤ ((k * h : ℕ) : ℤ))
    (hwt : wt ≤ (h : ℤ)) (hwt0 : 0 ≤ wt) :
    ∀ v : Fin K, |(updateTwo a ⟨i.val, by rw [hm]; exact i.isLt⟩
      ⟨j.val, by rw [hm]; exact j.isLt⟩ wt)[v.val]!| ≤ (((k + 1) * h : ℕ) : ℤ) := by
  intro v
  have hv : v.val < a.size := by rw [hm]; exact v.isLt
  have hvw := updateTwo_at a ⟨i.val, by rw [hm]; exact i.isLt⟩
    ⟨j.val, by rw [hm]; exact j.isLt⟩ ⟨v.val, hv⟩ wt
  have hi : (⟨i.val, by rw [hm]; exact i.isLt⟩ : Fin a.size) = ⟨v.val, hv⟩ ↔ i = v := by
    simp [Fin.ext_iff]
  have hj : (⟨j.val, by rw [hm]; exact j.isLt⟩ : Fin a.size) = ⟨v.val, hv⟩ ↔ j = v := by
    simp [Fin.ext_iff]
  simp only [hi, hj] at hvw
  have hv' := hbound v
  have hnonneg : (0 : ℤ) ≤ (h : ℤ) := by exact_mod_cast Nat.zero_le h
  have habs : |wt| ≤ (h : ℤ) := abs_le.mpr ⟨by linarith, hwt⟩
  have hterm : |(if i = v then wt else 0) - (if j = v then wt else 0)| ≤ (h : ℤ) := by
    by_cases hi' : i = v <;> by_cases hj' : j = v
    · simp only [hi', hj', ite_true, sub_self, abs_zero]
      exact_mod_cast Nat.zero_le h
    · simp only [hi', hj', ite_true, ite_false, sub_zero]
      exact habs
    · simp only [hi', hj', ite_true, ite_false, zero_sub]
      rw [abs_neg]
      exact habs
    · simp only [hi', hj', ite_false, sub_self, abs_zero]
      exact_mod_cast Nat.zero_le h
  have hcast : (((k + 1) * h : ℕ) : ℤ) = ((k * h : ℕ) : ℤ) + (h : ℤ) := by
    push_cast; ring
  have hgroup : a[v.val]! + (if i = v then wt else 0) - (if j = v then wt else 0)
      = a[v.val]! + ((if i = v then wt else 0) - (if j = v then wt else 0)) := by
    ring
  rw [hvw, hgroup, hcast]
  exact (abs_add_le _ _).trans (add_le_add hv' hterm)

/-- All arithmetic fits needed by one signed balance update at the actual
clean machine width, from the prefix magnitude bound and the weight bound.
The last two components use the actual weight `wt`, not merely `h`. -/
theorem update_fit_bundle {n L h : ℕ} (hL : 2 ≤ L) (hh : h ≤ n) (vi : ℤ)
    (wt : ℕ) (hvi : |vi| ≤ ((n * h : ℕ) : ℤ)) (hwt : wt ≤ h) :
    shift (n * h + h) vi < 2 ^ width n L ∧
    h ≤ shift (n * h + h) vi ∧
    shift (n * h + h) vi + wt < 2 ^ width n L ∧
    |vi| ≤ ((n * h + h : ℕ) : ℤ) ∧
    |vi + (wt : ℤ)| ≤ ((n * h + h : ℕ) : ℤ) ∧
    |vi - (wt : ℤ)| ≤ ((n * h + h : ℕ) : ℤ) := by
  have hs := shift_actual_fits n L h hL hh vi hvi
  have hb := offset_abs_bounds vi hvi
  have hwtZ : (wt : ℤ) ≤ (h : ℤ) := by exact_mod_cast hwt
  have hwt0 : (0 : ℤ) ≤ (wt : ℤ) := Nat.cast_nonneg wt
  have hM : ((n * h : ℕ) : ℤ) ≤ ((n * h + h : ℕ) : ℤ) := by
    exact_mod_cast Nat.le_add_right (n * h) h
  have hMc : ((n * h : ℕ) : ℤ) + (h : ℤ) = ((n * h + h : ℕ) : ℤ) := by
    push_cast; ring
  refine ⟨hs.1, hs.2.2, by omega, hvi.trans hM, ?_, ?_⟩
  · have h1 : |vi + (wt : ℤ)| ≤ |vi| + (wt : ℤ) := by
      simpa [abs_of_nonneg hwt0] using abs_add_le vi (wt : ℤ)
    calc |vi + (wt : ℤ)| ≤ |vi| + (wt : ℤ) := h1
      _ ≤ ((n * h : ℕ) : ℤ) + (h : ℤ) := add_le_add hvi hwtZ
      _ = ((n * h + h : ℕ) : ℤ) := hMc
  · have hsub : vi - (wt : ℤ) = vi + (-(wt : ℤ)) := by ring
    have h1 : |vi - (wt : ℤ)| ≤ |vi| + (wt : ℤ) := by
      rw [hsub]
      simpa [abs_neg, abs_of_nonneg hwt0] using abs_add_le vi (-(wt : ℤ))
    calc |vi - (wt : ℤ)| ≤ |vi| + (wt : ℤ) := h1
      _ ≤ ((n * h : ℕ) : ℤ) + (h : ℤ) := add_le_add hvi hwtZ
      _ = ((n * h + h : ℕ) : ℤ) := hMc

/-! ## The fixed setup block

The setup block reads the current record and leaves `rI`, `rJ`, `rW` holding
the two balance addresses and the weight, advances the record pointer and
decrements the remaining count.  It never writes memory. -/

theorem setup_runs {n L K : ℕ} (s : State (width n L))
    (base ptr : ℕ) (i j : Fin K) (wt m : ℕ)
    (hbase : base + K ≤ 2 ^ width n L)
    (hptr : ptr + 3 < 2 ^ width n L)
    (hwtw : wt < 2 ^ width n L)
    (hrem : regVal s rRem = m + 1)
    (hptrR : regVal s rPtr = ptr)
    (hbaseR : regVal s rBase = base)
    (hone : regVal s rOne = 1)
    (htwo : regVal s rTwo = 2)
    (hthree : regVal s rThree = 3)
    (h0 : s.mem (encode (width n L) ptr) = encode (width n L) i.val)
    (h1 : s.mem (encode (width n L) (ptr + 1)) = encode (width n L) j.val)
    (h2 : s.mem (encode (width n L) (ptr + 2)) = encode (width n L) wt) :
    ∃ t, Runs (block scanStep) s t (2 * scanStep.length + 1) ∧
      regVal t rI = base + i.val ∧ regVal t rJ = base + j.val ∧
      regVal t rW = wt ∧ regVal t rRem = m ∧ regVal t rPtr = ptr + 3 ∧
      regVal t rBase = base ∧ regVal t rOne = 1 ∧ regVal t rTwo = 2 ∧
      regVal t rThree = 3 ∧ t.mem = s.mem := by
  have hKw : K ≤ 2 ^ width n L := by omega
  have hiw : i.val < 2 ^ width n L := lt_of_lt_of_le i.isLt hKw
  have hjw : j.val < 2 ^ width n L := lt_of_lt_of_le j.isLt hKw
  have hptrs : ptr < 2 ^ width n L := by omega
  have hptr1 : ptr + 1 < 2 ^ width n L := by omega
  have hptr2 : ptr + 2 < 2 ^ width n L := by omega
  have hbasei : base + i.val < 2 ^ width n L := by omega
  have hbasej : base + j.val < 2 ^ width n L := by omega
  have hp : s.get rPtr = encode (width n L) ptr := get_of_regVal s rPtr ptr hptrR hptrs
  let b1 := (Instr.load rTmp rPtr).exec s
  let b2 := (Instr.bin .add rI rBase rTmp).exec b1
  let b3 := (Instr.bin .add rTmp rPtr rOne).exec b2
  let b4 := (Instr.load rJ rTmp).exec b3
  let b5 := (Instr.bin .add rJ rBase rJ).exec b4
  let b6 := (Instr.bin .add rTmp rPtr rTwo).exec b5
  let b7 := (Instr.load rW rTmp).exec b6
  let b8 := (Instr.bin .add rPtr rPtr rThree).exec b7
  let b9 := (Instr.bin .sub rRem rRem rOne).exec b8
  have hstep : execBlock scanStep s = b9 := rfl
  have p1base : regVal b1 rBase = base := by
    have h : regVal b1 rBase = regVal s rBase := by
      simp [b1, Instr.exec, State.put, regVal, State.get]
    rw [h, hbaseR]
  have m1 : regVal b1 rTmp = i.val := by
    show ((s.put rTmp (s.mem (s.get rPtr))).get rTmp).val = _
    rw [get_put_same, hp, h0, encode_exact _ _ hiw]
  have m2 : regVal b2 rI = base + i.val := by
    show (CleanRAMArithmetic.add (b1.get rBase) (b1.get rTmp)).val = _
    have hfit : (b1.get rBase).val + (b1.get rTmp).val < 2 ^ width n L := by
      change regVal b1 rBase + regVal b1 rTmp < 2 ^ width n L
      rw [p1base, m1]; exact hbasei
    rw [add_exact _ _ hfit]
    change regVal b1 rBase + regVal b1 rTmp = _
    rw [p1base, m1]
  have p2ptr : regVal b2 rPtr = ptr := by
    have h : regVal b2 rPtr = regVal b1 rPtr := by
      simp [b2, Instr.exec, State.put, regVal, State.get]
    have h1' : regVal b1 rPtr = regVal s rPtr := by
      simp [b1, Instr.exec, State.put, regVal, State.get]
    rw [h, h1', hptrR]
  have p2one : regVal b2 rOne = 1 := by
    have h : regVal b2 rOne = regVal b1 rOne := by
      simp [b2, Instr.exec, State.put, regVal, State.get]
    have h1' : regVal b1 rOne = regVal s rOne := by
      simp [b1, Instr.exec, State.put, regVal, State.get]
    rw [h, h1', hone]
  have m3 : regVal b3 rTmp = ptr + 1 := by
    show (CleanRAMArithmetic.add (b2.get rPtr) (b2.get rOne)).val = _
    have hfit : (b2.get rPtr).val + (b2.get rOne).val < 2 ^ width n L := by
      change regVal b2 rPtr + regVal b2 rOne < 2 ^ width n L
      rw [p2ptr, p2one]; omega
    rw [add_exact _ _ hfit]
    change regVal b2 rPtr + regVal b2 rOne = _
    rw [p2ptr, p2one]
  have m4 : regVal b4 rJ = j.val := by
    show ((b3.put rJ (b3.mem (b3.get rTmp))).get rJ).val = _
    rw [get_put_same]
    have hmem3 : b3.mem = s.mem := by
      simp [b3, b2, b1, Instr.exec, State.put]
    have hget : b3.get rTmp = encode (width n L) (ptr + 1) :=
      get_of_regVal b3 rTmp (ptr + 1) m3 hptr1
    rw [hget, hmem3, h1, encode_exact _ _ hjw]
  have p4base : regVal b4 rBase = base := by
    have h : regVal b4 rBase = regVal b3 rBase := by
      simp [b4, Instr.exec, State.put, regVal, State.get]
    have h3 : regVal b3 rBase = regVal b2 rBase := by
      simp [b3, Instr.exec, State.put, regVal, State.get]
    have h2' : regVal b2 rBase = regVal b1 rBase := by
      simp [b2, Instr.exec, State.put, regVal, State.get]
    rw [h, h3, h2', p1base]
  have m5 : regVal b5 rJ = base + j.val := by
    show (CleanRAMArithmetic.add (b4.get rBase) (b4.get rJ)).val = _
    have hfit : (b4.get rBase).val + (b4.get rJ).val < 2 ^ width n L := by
      change regVal b4 rBase + regVal b4 rJ < 2 ^ width n L
      rw [p4base, m4]; exact hbasej
    rw [add_exact _ _ hfit]
    change regVal b4 rBase + regVal b4 rJ = _
    rw [p4base, m4]
  have p5ptr : regVal b5 rPtr = ptr := by
    have h : regVal b5 rPtr = regVal b4 rPtr := by
      simp [b5, Instr.exec, State.put, regVal, State.get]
    have h4 : regVal b4 rPtr = regVal b3 rPtr := by
      simp [b4, Instr.exec, State.put, regVal, State.get]
    have h3 : regVal b3 rPtr = regVal b2 rPtr := by
      simp [b3, Instr.exec, State.put, regVal, State.get]
    rw [h, h4, h3, p2ptr]
  have p5two : regVal b5 rTwo = 2 := by
    have h : regVal b5 rTwo = regVal b4 rTwo := by
      simp [b5, Instr.exec, State.put, regVal, State.get]
    have h4 : regVal b4 rTwo = regVal b3 rTwo := by
      simp [b4, Instr.exec, State.put, regVal, State.get]
    have h3 : regVal b3 rTwo = regVal b2 rTwo := by
      simp [b3, Instr.exec, State.put, regVal, State.get]
    have h2' : regVal b2 rTwo = regVal b1 rTwo := by
      simp [b2, Instr.exec, State.put, regVal, State.get]
    have h1' : regVal b1 rTwo = regVal s rTwo := by
      simp [b1, Instr.exec, State.put, regVal, State.get]
    rw [h, h4, h3, h2', h1', htwo]
  have m6 : regVal b6 rTmp = ptr + 2 := by
    show (CleanRAMArithmetic.add (b5.get rPtr) (b5.get rTwo)).val = _
    have hfit : (b5.get rPtr).val + (b5.get rTwo).val < 2 ^ width n L := by
      change regVal b5 rPtr + regVal b5 rTwo < 2 ^ width n L
      rw [p5ptr, p5two]; omega
    rw [add_exact _ _ hfit]
    change regVal b5 rPtr + regVal b5 rTwo = _
    rw [p5ptr, p5two]
  have m7 : regVal b7 rW = wt := by
    show ((b6.put rW (b6.mem (b6.get rTmp))).get rW).val = _
    rw [get_put_same]
    have hmem6 : b6.mem = s.mem := by
      simp [b6, b5, b4, b3, b2, b1, Instr.exec, State.put]
    have hget : b6.get rTmp = encode (width n L) (ptr + 2) :=
      get_of_regVal b6 rTmp (ptr + 2) m6 hptr2
    rw [hget, hmem6, h2, encode_exact _ _ hwtw]
  have p7ptr : regVal b7 rPtr = ptr := by
    have h : regVal b7 rPtr = regVal b6 rPtr := by
      simp [b7, Instr.exec, State.put, regVal, State.get]
    have h6 : regVal b6 rPtr = regVal b5 rPtr := by
      simp [b6, Instr.exec, State.put, regVal, State.get]
    rw [h, h6, p5ptr]
  have p7three : regVal b7 rThree = 3 := by
    have h : regVal b7 rThree = regVal b6 rThree := by
      simp [b7, Instr.exec, State.put, regVal, State.get]
    have h6 : regVal b6 rThree = regVal b5 rThree := by
      simp [b6, Instr.exec, State.put, regVal, State.get]
    have h5 : regVal b5 rThree = regVal b4 rThree := by
      simp [b5, Instr.exec, State.put, regVal, State.get]
    have h4 : regVal b4 rThree = regVal b3 rThree := by
      simp [b4, Instr.exec, State.put, regVal, State.get]
    have h3 : regVal b3 rThree = regVal b2 rThree := by
      simp [b3, Instr.exec, State.put, regVal, State.get]
    have h2' : regVal b2 rThree = regVal b1 rThree := by
      simp [b2, Instr.exec, State.put, regVal, State.get]
    have h1' : regVal b1 rThree = regVal s rThree := by
      simp [b1, Instr.exec, State.put, regVal, State.get]
    rw [h, h6, h5, h4, h3, h2', h1', hthree]
  have m8 : regVal b8 rPtr = ptr + 3 := by
    show (CleanRAMArithmetic.add (b7.get rPtr) (b7.get rThree)).val = _
    have hfit : (b7.get rPtr).val + (b7.get rThree).val < 2 ^ width n L := by
      change regVal b7 rPtr + regVal b7 rThree < 2 ^ width n L
      rw [p7ptr, p7three]; omega
    rw [add_exact _ _ hfit]
    change regVal b7 rPtr + regVal b7 rThree = _
    rw [p7ptr, p7three]
  have p8rem : regVal b8 rRem = m + 1 := by
    have h : regVal b8 rRem = regVal s rRem := by
      simp [b8, b7, b6, b5, b4, b3, b2, b1, Instr.exec, State.put, regVal, State.get]
    rw [h, hrem]
  have p8one : regVal b8 rOne = 1 := by
    have h : regVal b8 rOne = regVal s rOne := by
      simp [b8, b7, b6, b5, b4, b3, b2, b1, Instr.exec, State.put, regVal, State.get]
    rw [h, hone]
  have m9 : regVal b9 rRem = m := by
    show (CleanRAMArithmetic.sub (b8.get rRem) (b8.get rOne)).val = _
    rw [sub_exact]
    change regVal b8 rRem - regVal b8 rOne = _
    rw [p8rem, p8one]
    omega
  have fI : regVal b9 rI = base + i.val := by
    have h : regVal b9 rI = regVal b2 rI := by
      simp [b9, b8, b7, b6, b5, b4, b3, Instr.exec, State.put, regVal, State.get]
    rw [h, m2]
  have fJ : regVal b9 rJ = base + j.val := by
    have h : regVal b9 rJ = regVal b5 rJ := by
      simp [b9, b8, b7, b6, Instr.exec, State.put, regVal, State.get]
    rw [h, m5]
  have fW : regVal b9 rW = wt := by
    have h : regVal b9 rW = regVal b7 rW := by
      simp [b9, b8, Instr.exec, State.put, regVal, State.get]
    rw [h, m7]
  have fBase : regVal b9 rBase = base := by
    have h : regVal b9 rBase = regVal s rBase := by
      simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, Instr.exec, State.put, regVal, State.get]
    rw [h, hbaseR]
  have fOne : regVal b9 rOne = 1 := by
    have h : regVal b9 rOne = regVal s rOne := by
      simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, Instr.exec, State.put, regVal, State.get]
    rw [h, hone]
  have fTwo : regVal b9 rTwo = 2 := by
    have h : regVal b9 rTwo = regVal s rTwo := by
      simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, Instr.exec, State.put, regVal, State.get]
    rw [h, htwo]
  have fThree : regVal b9 rThree = 3 := by
    have h : regVal b9 rThree = regVal s rThree := by
      simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, Instr.exec, State.put, regVal, State.get]
    rw [h, hthree]
  have fMem : b9.mem = s.mem := by
    simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, Instr.exec, State.put]
  refine ⟨b9, ?_, fI, fJ, fW, m9, m8, fBase, fOne, fTwo, fThree, fMem⟩
  rw [← hstep]
  exact block_runs scanStep s

/-- The six-instruction update writes only the four update registers, so it
preserves every register of the scan invariant (all numbered at least 4). -/
theorem update_preserves (r : Reg) (hr : 4 ≤ r.val) : preserves r updateCode := by
  rw [updateCode, updateInstrs, block, preserves]
  repeat' apply And.intro
  all_goals
    first
    | trivial
    | (intro hc
       rw [hc] at hr
       simp at hr)

/-- `updateCode` keeps the scan registers, hence the `Ready` invariant. -/
theorem ready_after_update {w : ℕ} {s t : State w} {base ptr m : ℕ}
    (h : Runs updateCode s t (2 * updateInstrs.length + 1))
    (hs : Ready s base ptr m) : Ready t base ptr m :=
  ⟨(congrArg Fin.val (run_frame h (update_preserves rRem (by decide)))).trans hs.rem,
   (congrArg Fin.val (run_frame h (update_preserves rPtr (by decide)))).trans hs.ptr,
   (congrArg Fin.val (run_frame h (update_preserves rBase (by decide)))).trans hs.base,
   (congrArg Fin.val (run_frame h (update_preserves rOne (by decide)))).trans hs.one,
   (congrArg Fin.val (run_frame h (update_preserves rTwo (by decide)))).trans hs.two,
   (congrArg Fin.val (run_frame h (update_preserves rThree (by decide)))).trans hs.three⟩

/-! ## One loop-body step

The body reads the head record, performs the signed update at the two
balance addresses and leaves the record region untouched. -/

theorem body_step {n L h K : ℕ} (hL : 2 ≤ L) (hh : h ≤ n)
    (s : State (width n L)) (a : Array ℤ) (hm : a.size = K)
    (base ptr k m : ℕ) (i j : Fin K) (wt : ℕ)
    (hbase : base + K ≤ 2 ^ width n L)
    (hptr : ptr + 3 < 2 ^ width n L)
    (hrem : regVal s rRem = m + 1)
    (hptrR : regVal s rPtr = ptr)
    (hbaseR : regVal s rBase = base)
    (hone : regVal s rOne = 1)
    (htwo : regVal s rTwo = 2)
    (hthree : regVal s rThree = 3)
    (hmem : BalMem s base (n * h + h) K a)
    (h0 : s.mem (encode (width n L) ptr) = encode (width n L) i.val)
    (h1 : s.mem (encode (width n L) (ptr + 1)) = encode (width n L) j.val)
    (h2 : s.mem (encode (width n L) (ptr + 2)) = encode (width n L) wt)
    (hbound : Bound K a (k * h)) (hwt : wt ≤ h) (hk : k ≤ n) :
    ∃ t, Runs scanBody s t 33 ∧ Ready t base (ptr + 3) m ∧
      BalMem t base (n * h + h) K
        (updateTwo a ⟨i.val, by rw [hm]; exact i.isLt⟩
          ⟨j.val, by rw [hm]; exact j.isLt⟩ (wt : ℤ)) ∧
      Bound K (updateTwo a ⟨i.val, by rw [hm]; exact i.isLt⟩
        ⟨j.val, by rw [hm]; exact j.isLt⟩ (wt : ℤ)) ((k + 1) * h) ∧
      (∀ addr : Word (width n L), addr ≠ encode (width n L) (base + i.val) →
        addr ≠ encode (width n L) (base + j.val) → t.mem addr = s.mem addr) := by
  have hiw : base + i.val < 2 ^ width n L := by omega
  have hjw : base + j.val < 2 ^ width n L := by omega
  have hhlt : h < 2 ^ width n L := by
    have := two_mul_offset_fit n L h hL hh
    omega
  have hwtW : wt < 2 ^ width n L := lt_of_le_of_lt hwt hhlt
  obtain ⟨t1, hrun1, hI, hJ, hW, hrem1, hptr1, hbase1, hone1, htwo1, hthree1, hmem1⟩ :=
    setup_runs s base ptr i j wt m hbase hptr hwtW hrem hptrR hbaseR hone htwo hthree h0 h1 h2
  have hwtZ : (wt : ℤ) ≤ (h : ℤ) := by exact_mod_cast hwt
  have hwt0 : (0 : ℤ) ≤ (wt : ℤ) := Nat.cast_nonneg wt
  have hkh : k * h ≤ n * h := Nat.mul_le_mul_right h hk
  have hbound_n : ∀ v : Fin K, |a[v.val]!| ≤ ((n * h : ℕ) : ℤ) :=
    fun v => (hbound v).trans (by exact_mod_cast hkh)
  obtain ⟨hshi, hhshi, haddi, hMi, hMiw, hMiw'⟩ :=
    update_fit_bundle hL hh a[i.val]! wt (hbound_n i) hwt
  obtain ⟨hshj, hhshj, haddj, hMj, hMjw, hMjw'⟩ :=
    update_fit_bundle hL hh a[j.val]! wt (hbound_n j) hwt
  have hia : i.val < a.size := by rw [hm]; exact i.isLt
  have hja : j.val < a.size := by rw [hm]; exact j.isLt
  have hshi' : shift (n * h + h) (a[i.val]'hia) < 2 ^ width n L := by
    rw [← getElem!_pos a i.val hia]; exact hshi
  have haddi' : shift (n * h + h) (a[i.val]'hia) + wt < 2 ^ width n L := by
    rw [← getElem!_pos a i.val hia]; exact haddi
  have hMiP : |a[i.val]'hia| ≤ (((n * h + h : ℕ)) : ℤ) := by
    rw [← getElem!_pos a i.val hia]; exact hMi
  have hMiAdd : |a[i.val]'hia + (wt : ℤ)| ≤ (((n * h + h : ℕ)) : ℤ) := by
    rw [← getElem!_pos a i.val hia]; exact hMiw
  have hshj' : shift (n * h + h) (a[j.val]'hja) < 2 ^ width n L := by
    rw [← getElem!_pos a j.val hja]; exact hshj
  have hMjP : |a[j.val]'hja| ≤ (((n * h + h : ℕ)) : ℤ) := by
    rw [← getElem!_pos a j.val hja]; exact hMj
  have hMjSub : |a[j.val]'hja - (wt : ℤ)| ≤ (((n * h + h : ℕ)) : ℤ) := by
    rw [← getElem!_pos a j.val hja]; exact hMjw'
  have hsubj : wt ≤ shift (n * h + h) (a[j.val]'hja) := by
    rw [← getElem!_pos a j.val hja]
    exact le_trans hwt hhshj
  have hmem_i : t1.mem (encode (width n L) (base + i.val)) =
      encode (width n L) (shift (n * h + h) (a[i.val]'hia)) := by
    rw [hmem1]
    have := hmem i
    simpa [getElem!_pos a i.val hia] using this
  have hmem_j : t1.mem (encode (width n L) (base + j.val)) =
      encode (width n L) (shift (n * h + h) (a[j.val]'hja)) := by
    rw [hmem1]
    have := hmem j
    simpa [getElem!_pos a j.val hja] using this
  have hcost : 1 + (2 * scanStep.length + 1) + (2 * updateInstrs.length + 1) = 33 := by
    rw [scanStep_length, updateInstrs_length]
  by_cases hij : i = j
  · subst j
    obtain ⟨t, hrun2, hmemEq, hget⟩ :=
      offset_updateTwo_same_base t1 a base i.val wt (n * h + h) hiw hwtW hia
        hshi' haddi' hI hJ hW hmem_i
    have hbal : BalMem t base (n * h + h) K
        (updateTwo a ⟨i.val, hia⟩ ⟨i.val, hia⟩ (wt : ℤ)) := by
      intro v
      have hv : v.val < a.size := by rw [hm]; exact v.isLt
      have hentry : (updateTwo a ⟨i.val, hia⟩ ⟨i.val, hia⟩ (wt : ℤ))[v.val]! =
          a[v.val]! := by
        simpa using updateTwo_same_entry a ⟨i.val, hia⟩ (wt : ℤ) ⟨v.val, hv⟩
      rw [hentry, hmemEq, hmem1]
      exact hmem v
    have hbd : Bound K (updateTwo a ⟨i.val, hia⟩ ⟨i.val, hia⟩ (wt : ℤ)) ((k + 1) * h) := by
      intro v
      have hv : v.val < a.size := by rw [hm]; exact v.isLt
      have hentry : (updateTwo a ⟨i.val, hia⟩ ⟨i.val, hia⟩ (wt : ℤ))[v.val]! =
          a[v.val]! := by
        simpa using updateTwo_same_entry a ⟨i.val, hia⟩ (wt : ℤ) ⟨v.val, hv⟩
      rw [hentry]
      refine (hbound v).trans ?_
      have hk1 : k * h ≤ (k + 1) * h := Nat.mul_le_mul_right h (by omega)
      exact_mod_cast hk1
    have readyT : Ready t base (ptr + 3) m :=
      ready_after_update hrun2 ⟨hrem1, hptr1, hbase1, hone1, htwo1, hthree1⟩
    refine ⟨t, ?_, readyT, hbal, hbd, ?_⟩
    · have hrun := Runs.seq hrun1 hrun2
      rwa [hcost] at hrun
    · intro addr _ _
      exact (congrFun hmemEq addr).trans (congrFun hmem1 addr)
  · obtain ⟨t, hrun2, hti, htj, hframe2⟩ :=
      offset_updateTwo_distinct_base t1 a base i.val j.val wt (n * h + h) hiw hjw
        hwtW hia hja (fun hc => hij (Fin.ext hc)) hMiP hMiAdd hMjP hMjSub
        hshi' hshj' haddi' hsubj hI hJ hW hmem_i hmem_j
    have hti' : t.mem (encode (width n L) (base + i.val)) = encode (width n L)
        (shift (n * h + h) ((updateTwo a ⟨i.val, hia⟩ ⟨j.val, hja⟩ (wt : ℤ))[i.val]!)) := by
      rw [hti, getElem!_pos (updateTwo a ⟨i.val, hia⟩ ⟨j.val, hja⟩ (wt : ℤ)) i.val
        (by rw [size_updateTwo]; exact hia)]
    have htj' : t.mem (encode (width n L) (base + j.val)) = encode (width n L)
        (shift (n * h + h) ((updateTwo a ⟨i.val, hia⟩ ⟨j.val, hja⟩ (wt : ℤ))[j.val]!)) := by
      rw [htj, getElem!_pos (updateTwo a ⟨i.val, hia⟩ ⟨j.val, hja⟩ (wt : ℤ)) j.val
        (by rw [size_updateTwo]; exact hja)]
    have hbal : BalMem t base (n * h + h) K
        (updateTwo a ⟨i.val, hia⟩ ⟨j.val, hja⟩ (wt : ℤ)) :=
      shift_mem_updateTwo_K t1 t a hm base i j (wt : ℤ) hbase
        (fun v => by rw [hmem1]; exact hmem v) hti' htj' hframe2
    have hbd : Bound K (updateTwo a ⟨i.val, hia⟩ ⟨j.val, hja⟩ (wt : ℤ)) ((k + 1) * h) :=
      updateTwo_bound_K a hm i j (wt : ℤ) h k hbound hwtZ hwt0
    have readyT : Ready t base (ptr + 3) m :=
      ready_after_update hrun2 ⟨hrem1, hptr1, hbase1, hone1, htwo1, hthree1⟩
    refine ⟨t, ?_, readyT, hbal, hbd, ?_⟩
    · have hrun := Runs.seq hrun1 hrun2
      rwa [hcost] at hrun
    · intro addr h1' h2'
      exact (hframe2 addr h1' h2').trans (congrFun hmem1 addr)

/-! ## Loop induction -/

/-- Disjointness of the numeric regions gives disjointness of the encoded
addresses inside one machine word. -/
theorem regions_disjoint_encode {w K base ptr m : ℕ}
    (hbase : base + K ≤ 2 ^ w) (hptr : ptr + 3 * m ≤ 2 ^ w)
    (h : RegionsDisjoint base K ptr m) :
    ∀ v : Fin K, ∀ q : ℕ, q < 3 * m →
      encode w (base + v.val) ≠ encode w (ptr + q) := by
  intro v q hq he
  have hv : base + v.val < 2 ^ w := by omega
  have hq' : ptr + q < 2 ^ w := by omega
  exact regions_disjoint_point h v q hq (by
    have hval := congrArg Fin.val he
    rwa [encode_exact _ _ hv, encode_exact _ _ hq'] at hval)

/-- The flat record relation is read-only: it depends only on the words of
the edge region, so it is preserved by any update outside that region. -/
theorem flat_edges_congr {w K : ℕ} {s t : State w} {base ptr : ℕ}
    (es : List (Fin K × Fin K × ℕ)) (h : FlatEdges s ptr es)
    (hframe : ∀ addr : Word w, (∀ v : Fin K, addr ≠ encode w (base + v.val)) →
      t.mem addr = s.mem addr)
    (hdisj : ∀ v : Fin K, ∀ q : ℕ, q < 3 * es.length →
      encode w (base + v.val) ≠ encode w (ptr + q)) :
    FlatEdges t ptr es := by
  induction es generalizing ptr with
  | nil => exact trivial
  | cons e rest ih =>
    obtain ⟨i, j, wt⟩ := e
    obtain ⟨h0, h1, h2, htail⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hframe _ (fun v => (hdisj v 0 (by simp)).symm)).trans h0
    · exact (hframe _ (fun v => (hdisj v 1 (by simp only [List.length_cons]; omega)).symm)).trans h1
    · exact (hframe _ (fun v => (hdisj v 2 (by simp only [List.length_cons]; omega)).symm)).trans h2
    · exact ih htail (fun v q hq => by
        have h := hdisj v (q + 3) (by simp only [List.length_cons]; omega)
        have heq : ptr + (q + 3) = (ptr + 3) + q := by omega
        rwa [← heq])

/-- Complete fixed-loop balance scan.  The record list is read from flat
memory at `ptr`, the `K` balance words live at `base`, and the two regions are
disjoint.  Every edge weight is at most `h`; the magnitude bound after `k`
processed edges is `k*h`, so it holds for rejected candidates too.  The final
memory is the shifted encoding of the `foldUpdates` fold and all entries are
bounded by `n*h`.  The edge region is unchanged. -/
theorem loop_runs {n L h K : ℕ} (hL : 2 ≤ L) (hh : h ≤ n) :
    ∀ (es : List (Fin K × Fin K × ℕ)) (s : State (width n L))
      (a : Array ℤ) (hm : a.size = K) (base ptr k : ℕ),
      RegionsDisjoint base K ptr es.length →
      k + es.length ≤ n →
      (∀ e ∈ es, e.2.2 ≤ h) →
      Ready s base ptr es.length →
      Bound K a (k * h) →
      BalMem s base (n * h + h) K a →
      FlatEdges s ptr es →
      base + K ≤ 2 ^ width n L →
      ptr + 3 * es.length < 2 ^ width n L →
      ∃ t, Runs scanCode s t (34 * es.length + 1) ∧
        BalMem t base (n * h + h) K (foldUpdates K (withInt es) a hm) ∧
        Bound K (foldUpdates K (withInt es) a hm) (n * h) ∧
        (∀ addr : Word (width n L),
          (∀ v : Fin K, addr ≠ encode (width n L) (base + v.val)) →
          t.mem addr = s.mem addr) ∧
        FlatEdges t ptr es
  | [], s, a, hm, base, ptr, k, _hdisj, hk, _hweight, hready, hbound, hmem, hflat, _hbase, _hptr => by
      have hk_le : k ≤ n := by simpa using hk
      have hkh : k * h ≤ n * h := Nat.mul_le_mul_right h hk_le
      have hbound_n : Bound K a (n * h) :=
        fun v => (hbound v).trans (by exact_mod_cast hkh)
      exact ⟨s, Runs.done hready.rem, hmem, hbound_n, fun _ _ => rfl, hflat⟩
  | (i, j, wt) :: rest, s, a, hm, base, ptr, k, hdisj, hk, hweight, hready,
      hbound, hmem, hflat, hbase, hptr => by
      have hrem : regVal s rRem = rest.length + 1 := by
        simpa [List.length_cons] using hready.rem
      have hwt : wt ≤ h := hweight (i, j, wt) (List.mem_cons_self ..)
      have hwrest : ∀ e ∈ rest, e.2.2 ≤ h :=
        fun e he => hweight e (List.mem_cons_of_mem _ he)
      have hk' : k + 1 + rest.length ≤ n := by
        have h : k + (rest.length + 1) ≤ n := by simpa using hk
        omega
      have hk_le : k ≤ n := by omega
      have hgo : (s.get rRem).val ≠ 0 := by
        have h := hrem
        simp only [regVal] at h
        rw [h]
        omega
      obtain ⟨h0, h1, h2, htail⟩ := hflat
      obtain ⟨t, hbody, hready1, hbal1, hbound1, hframe1⟩ :=
        body_step hL hh s a hm base ptr k rest.length i j wt hbase
          (by have h := hptr; simp only [List.length_cons] at h; omega)
          hrem hready.ptr hready.base hready.one hready.two hready.three
          hmem h0 h1 h2 hbound hwt hk_le
      have hdisj_rest : RegionsDisjoint base K (ptr + 3) rest.length :=
        regions_disjoint_step hdisj
      have hptr_rest : (ptr + 3) + 3 * rest.length < 2 ^ width n L := by
        have h : ptr + 3 * (rest.length + 1) < 2 ^ width n L := hptr
        omega
      have hflat_t : FlatEdges t (ptr + 3) rest :=
        flat_edges_congr rest htail
          (fun addr hout => hframe1 addr (hout i) (hout j))
          (fun v q hq => by
            have h := regions_disjoint_encode hbase (le_of_lt hptr) hdisj v (q + 3)
              (by simp only [List.length_cons]; omega)
            convert h using 2
            omega)
      obtain ⟨u, hrun_rest, hbal_rest, hbound_rest, hframe_rest, hflat_rest⟩ :=
        loop_runs hL hh rest t
          (updateTwo a ⟨i.val, by rw [hm]; exact i.isLt⟩
            ⟨j.val, by rw [hm]; exact j.isLt⟩ (wt : ℤ))
          (by rw [size_updateTwo]; exact hm) base (ptr + 3) (k + 1)
          hdisj_rest hk' hwrest hready1 hbound1 hbal1 hflat_t hbase hptr_rest
      refine ⟨u, ?_, hbal_rest, hbound_rest, ?_, ?_⟩
      · have hrun := Runs.more hgo hbody hrun_rest
        have hcost : 1 + 33 + (34 * rest.length + 1) = 34 * (rest.length + 1) + 1 := by
          ring
        rw [hcost] at hrun
        simpa [List.length_cons, scanCode] using hrun
      · intro addr hout
        exact (hframe_rest addr hout).trans (hframe1 addr (hout i) (hout j))
      · have hhead : ∀ q : ℕ, q < 3 →
            u.mem (encode (width n L) (ptr + q)) = s.mem (encode (width n L) (ptr + q)) := by
          intro q hq
          have hout : ∀ v : Fin K,
              encode (width n L) (ptr + q) ≠ encode (width n L) (base + v.val) :=
            fun v => (regions_disjoint_encode hbase hptr.le hdisj v q
              (by simp only [List.length_cons]; omega)).symm
          exact (hframe_rest _ hout).trans (hframe1 _ (hout i) (hout j))
        refine ⟨?_, ?_, ?_, hflat_rest⟩
        · exact (hhead 0 (by omega)).trans h0
        · exact (hhead 1 (by omega)).trans h1
        · exact (hhead 2 (by omega)).trans h2

/-! ## Matching the source count-vector fold -/

/-- Natural edge records of a weighted count vector, as stored in flat
memory: tail, head, weight. -/
def recordOf {L K : ℕ} (xs : Weighted L K) : List (Fin K × Fin K × ℕ) :=
  xs.map fun p => (p.1.tail, p.1.head, p.2)

theorem recordOf_length {L K : ℕ} (xs : Weighted L K) :
    (recordOf xs).length = xs.length := by simp [recordOf]

/-- Casting the stored natural weights gives exactly the source indexed
weights of `CleanLargeCountVector.indexedWeights`. -/
theorem withInt_recordOf {L K : ℕ} (xs : Weighted L K) :
    withInt (recordOf xs) = indexedWeights xs := by
  rw [withInt, recordOf, indexedWeights, List.map_map]
  rfl

/-- The fixed-loop scan refines the `updateTwo` fold over the source indexed
weights.  No candidate validity is assumed, so this covers rejected
candidates as well. -/
theorem scan_matches {n L h K : ℕ} (hL : 2 ≤ L) (hh : h ≤ n)
    (s : State (width n L)) (base ptr k : ℕ) (a : Array ℤ) (hm : a.size = K)
    (xs : Weighted L K)
    (hbase : base + K ≤ 2 ^ width n L)
    (hptr : ptr + 3 * xs.length < 2 ^ width n L)
    (hdisj : RegionsDisjoint base K ptr xs.length)
    (hk : k + xs.length ≤ n)
    (hweight : ∀ p ∈ xs, p.2 ≤ h)
    (hready : Ready s base ptr xs.length)
    (hbound : Bound K a (k * h))
    (hmem : BalMem s base (n * h + h) K a)
    (hflat : FlatEdges s ptr (recordOf xs)) :
    ∃ t, Runs scanCode s t (34 * xs.length + 1) ∧
      BalMem t base (n * h + h) K (foldUpdates K (indexedWeights xs) a hm) ∧
      Bound K (foldUpdates K (indexedWeights xs) a hm) (n * h) ∧
      (∀ addr : Word (width n L),
        (∀ v : Fin K, addr ≠ encode (width n L) (base + v.val)) →
        t.mem addr = s.mem addr) ∧
      FlatEdges t ptr (recordOf xs) := by
  have h := loop_runs hL hh (recordOf xs) s a hm base ptr k
    (by simpa [recordOf] using hdisj) (by simpa [recordOf] using hk)
    (by intro e he
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        exact hweight p hp)
    (by simpa [recordOf] using hready) hbound hmem hflat hbase
    (by simpa [recordOf] using hptr)
  rw [recordOf_length xs] at h
  simpa [withInt_recordOf xs] using h

/-- A balance region holding the offset of a zero entry represents the zero
array. -/
theorem balMem_replicate_zero {w K : ℕ} (s : State w) (base M : ℕ)
    (h : ∀ v : Fin K, s.mem (encode w (base + v.val)) = encode w M) :
    BalMem s base M K (Array.replicate K 0) := by
  intro v
  simpa [shift] using h v

theorem bound_replicate_zero (K : ℕ) :
    Bound K (Array.replicate K (0 : ℤ)) 0 := by
  intro v
  simp

/-- The scan started from the zero balance array, stored as the offset `M` in
every balance word, computes exactly the `foldUpdates` balance used by
`CleanArrayFlow.balanced`. -/
theorem scan_zero_matches {n L h K : ℕ} (hL : 2 ≤ L) (hh : h ≤ n)
    (s : State (width n L)) (base ptr : ℕ) (xs : Weighted L K)
    (hbase : base + K ≤ 2 ^ width n L)
    (hptr : ptr + 3 * xs.length < 2 ^ width n L)
    (hdisj : RegionsDisjoint base K ptr xs.length)
    (hxs : xs.length ≤ n)
    (hweight : ∀ p ∈ xs, p.2 ≤ h)
    (hready : Ready s base ptr xs.length)
    (hzero : ∀ v : Fin K, s.mem (encode (width n L) (base + v.val)) =
      encode (width n L) (n * h + h))
    (hflat : FlatEdges s ptr (recordOf xs)) :
    ∃ t, Runs scanCode s t (34 * xs.length + 1) ∧
      BalMem t base (n * h + h) K
        (foldUpdates K (indexedWeights xs) (Array.replicate K 0) (by simp)) ∧
      Bound K (foldUpdates K (indexedWeights xs) (Array.replicate K 0) (by simp)) (n * h) ∧
      (∀ addr : Word (width n L),
        (∀ v : Fin K, addr ≠ encode (width n L) (base + v.val)) →
        t.mem addr = s.mem addr) ∧
      FlatEdges t ptr (recordOf xs) :=
  scan_matches hL hh s base ptr 0 (Array.replicate K 0) (by simp) xs hbase hptr
    hdisj (by simpa using hxs) hweight hready (by simpa using bound_replicate_zero K)
    (balMem_replicate_zero s base (n * h + h) hzero) hflat

/-- Every weight of an actual count vector is at most `h`, with no validity
assumption: the observed multiplicities are at most `n`. -/
theorem vector_weight_le {L K : ℕ} (n h : ℕ) (hn : 0 < n) (es : List (Arc L K))
    (observed : Arc L K → ℕ) (hobs : ∀ e ∈ es, observed e ≤ n) :
    ∀ p ∈ vector n h es observed, p.2 ≤ h := by
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact roundDiv_le h _ _ hn (hobs e he)

#guard (scanStep.length, updateInstrs.length) = (9, 6)

#print axioms offset_updateTwo_distinct_base
#print axioms offset_updateTwo_same_base
#print axioms shift_mem_updateTwo_K
#print axioms updateTwo_bound_K
#print axioms update_fit_bundle
#print axioms setup_runs
#print axioms body_step
#print axioms loop_runs
#print axioms withInt_recordOf
#print axioms scan_matches
#print axioms scan_zero_matches
#print axioms vector_weight_le

end AssemblyP1.CleanBalanceScanRAM

