import AssemblyP1.CleanRAMMachine
import AssemblyP1.CleanRAMCallSites
import AssemblyP1.CleanSparseCoverageScore
import AssemblyP1.CleanCappedScore

/-! Fixed word-RAM sparse accumulator over flat pairs and a shared log array.

The statistical estimator is untouched: `accumulate` and `tableLookup`
are the existing definitions. This module proves that one fixed `Code`
loop body implements a single unsigned (mass, dot) accumulation step
with explicit arithmetic and memory accesses, under concrete word fits
from `CleanRAMCallSites`.
-/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMSparseAccum
open CleanRAMMachine CleanRAMArithmetic
open CleanSparseCoverageScore CleanCappedScore CleanRAMCallSites

def regVal {w : ℕ} (s : State w) (r : Reg) : ℕ := (s.get r).val

@[simp] theorem at_put_same {w : ℕ} (s : State w) (r : Reg) (v : Word w) :
    regVal (s.put r v) r = v.val := by simp [regVal]

theorem at_put_other {w : ℕ} (s : State w) (r q : Reg) (v : Word w)
    (h : q ≠ r) : regVal (s.put r v) q = regVal s q := by
  unfold regVal
  rw [get_put_other _ _ _ _ h]

theorem get_of_regVal {w : ℕ} (s : State w) (r : Reg) (x : ℕ)
    (h : regVal s r = x) (hx : x < 2 ^ w) : s.get r = encode w x := by
  apply Fin.ext
  exact h.trans (encode_exact _ _ hx).symm

/-- Registers: 0 rem, 1 cur pair address, 2 log base, 3 mass, 4 dot,
    5 scratch address, 6 freq, 7 mult index, 8 log value, 9 product,
    10 constant one. -/
def step : List Instr :=
  [.load 6 1,
   .bin .add 5 1 10,
   .load 7 5,
   .bin .add 3 3 6,
   .bin .add 5 2 7,
   .load 8 5,
   .bin .mul 9 6 8,
   .bin .add 4 4 9,
   .bin .add 1 1 10,
   .bin .add 1 1 10,
   .bin .sub 0 0 10]

def body : Code := block step

def code : Code := .loop 0 body

theorem step_length : step.length = 11 := by decide

/-- Flat pair memory: `cur + 2*i` holds frequency, `cur + 2*i+1` holds
the shared-table index, for the remaining suffix `ys`. -/
def FlatMem {w : ℕ} (s : State w) (cur : ℕ) (ys : List (ℕ × ℕ)) : Prop :=
  ∀ i : ℕ, ∀ hi : i < ys.length,
    s.mem (encode w (cur + 2 * i)) = encode w (ys[i].1) ∧
    s.mem (encode w (cur + 2 * i + 1)) = encode w (ys[i].2)

/-- Shared log array: `logBase + j` holds `tableLookup n L cap j`. -/
def LogMem {w n L cap : ℕ} (s : State w) (logBase : ℕ) (js : List ℕ) : Prop :=
  ∀ j ∈ js, s.mem (encode w (logBase + j)) =
    encode w (tableLookup n L cap j)

theorem step_mem {w : ℕ} (s : State w) :
    (execBlock step s).mem = s.mem := by
  simp [execBlock, step, Instr.exec, State.put]

theorem step_bits {w : ℕ} (s : State w) :
    (execBlock step s).bits = s.bits := by
  simp [execBlock, step, Instr.exec, State.put]

/-- One fixed-instruction body step over the head pair. This is the
unsigned (mass, dot) update with explicit word arithmetic and memory
accesses. No estimator definition is changed. -/
theorem body_step {w n L cap : ℕ} (s : State w)
    (cur logBase m d : ℕ) (p : ℕ × ℕ) (ys : List (ℕ × ℕ))
    (hRem : regVal s 0 = ys.length + 1)
    (hCur : regVal s 1 = cur)
    (hLogBase : regVal s 2 = logBase)
    (hMass : regVal s 3 = m)
    (hDot : regVal s 4 = d)
    (hOne : regVal s 10 = 1)
    (hcur : cur < 2 ^ w)
    (hcur1 : cur + 1 < 2 ^ w)
    (hcur2fit : cur + 2 < 2 ^ w)
    (hlogaddr : logBase + p.2 < 2 ^ w)
    (hfreq : p.1 < 2 ^ w)
    (hlog : tableLookup n L cap p.2 < 2 ^ w)
    (hmem0 : s.mem (encode w cur) = encode w p.1)
    (hmem1 : s.mem (encode w (cur + 1)) = encode w p.2)
    (hlogmem : s.mem (encode w (logBase + p.2)) =
      encode w (tableLookup n L cap p.2))
    (hMassFit : m + p.1 < 2 ^ w)
    (hProdFit : p.1 * tableLookup n L cap p.2 < 2 ^ w)
    (hDotFit : d + p.1 * tableLookup n L cap p.2 < 2 ^ w) :
    ∃ t k, Runs body s t k ∧
      regVal t 3 = m + p.1 ∧
      regVal t 4 = d + p.1 * tableLookup n L cap p.2 ∧
      regVal t 1 = cur + 2 ∧
      regVal t 0 = ys.length ∧
      regVal t 2 = logBase ∧
      regVal t 10 = 1 ∧
      t.mem = s.mem ∧ t.bits = s.bits ∧ k = 2 * step.length + 1 := by
  have hpos : 0 < 2 ^ w := by positivity
  let a0 := (Instr.load 6 1).exec s
  let a1 := (Instr.bin .add 5 1 10).exec a0
  let a2 := (Instr.load 7 5).exec a1
  let a3 := (Instr.bin .add 3 3 6).exec a2
  let a4 := (Instr.bin .add 5 2 7).exec a3
  let a5 := (Instr.load 8 5).exec a4
  let a6 := (Instr.bin .mul 9 6 8).exec a5
  let a7 := (Instr.bin .add 4 4 9).exec a6
  let a8 := (Instr.bin .add 1 1 10).exec a7
  let a9 := (Instr.bin .add 1 1 10).exec a8
  let t := (Instr.bin .sub 0 0 10).exec a9
  have hs0 : s.get 1 = encode w cur := get_of_regVal s 1 cur hCur hcur
  have hf : regVal a0 6 = p.1 := by
    show ((s.put 6 (s.mem (s.get 1))).get 6).val = _
    rw [get_put_same, hs0, hmem0, encode_exact _ _ hfreq]
  have ha0cur : regVal a0 1 = cur := by
    simpa [a0, Instr.exec, at_put_other] using hCur
  have ha0one : regVal a0 10 = 1 := by
    simpa [a0, Instr.exec, at_put_other] using hOne
  have hfit1 : (a0.get 1).val + (a0.get 10).val < 2 ^ w := by
    have e1 : (a0.get 1).val = regVal a0 1 := rfl
    have e2 : (a0.get 10).val = regVal a0 10 := rfl
    rw [e1, e2, ha0cur, ha0one]
    omega
  have ha1addr : regVal a1 5 = cur + 1 := by
    show (CleanRAMArithmetic.add (a0.get 1) (a0.get 10)).val = _
    rw [add_exact _ _ hfit1]
    have e1 : (a0.get 1).val = regVal a0 1 := rfl
    have e2 : (a0.get 10).val = regVal a0 10 := rfl
    rw [e1, e2, ha0cur, ha0one]
  have ha1freq : regVal a1 6 = p.1 := by
    simpa [a1, Instr.exec, at_put_other] using hf
  have ha1cur : regVal a1 1 = cur := by
    simpa [a1, Instr.exec, at_put_other] using ha0cur
  have ha1base : regVal a1 2 = logBase := by
    simpa [a1, a0, Instr.exec, at_put_other] using hLogBase
  have ha1mass : regVal a1 3 = m := by
    simpa [a1, a0, Instr.exec, at_put_other] using hMass
  have ha1dot : regVal a1 4 = d := by
    simpa [a1, a0, Instr.exec, at_put_other] using hDot
  have ha1one : regVal a1 10 = 1 := by
    simpa [a1, Instr.exec, at_put_other] using ha0one
  have ha1mem : a1.mem = s.mem := by simp [a1, a0, Instr.exec, State.put]
  have ha1addr_mem : a1.mem (a1.get 5) = encode w p.2 := by
    have hget : a1.get 5 = encode w (cur + 1) :=
      get_of_regVal a1 5 (cur + 1) ha1addr hcur1
    rw [hget, ha1mem, hmem1]
  have hmult : regVal a2 7 = p.2 := by
    show ((a1.put 7 (a1.mem (a1.get 5))).get 7).val = _
    rw [get_put_same, ha1addr_mem, encode_exact _ _ (by omega)]
  have ha2freq : regVal a2 6 = p.1 := by
    simpa [a2, Instr.exec, at_put_other] using ha1freq
  have ha2mass : regVal a2 3 = m := by
    simpa [a2, a1, Instr.exec, at_put_other] using ha1mass
  have ha2dot : regVal a2 4 = d := by
    simpa [a2, a1, Instr.exec, at_put_other] using ha1dot
  have ha2cur : regVal a2 1 = cur := by
    simpa [a2, a1, Instr.exec, at_put_other] using ha1cur
  have ha2base : regVal a2 2 = logBase := by
    simpa [a2, a1, Instr.exec, at_put_other] using ha1base
  have ha2one : regVal a2 10 = 1 := by
    simpa [a2, Instr.exec, at_put_other] using ha1one
  have ha2mem : a2.mem = s.mem := by simp [a2, a1, a0, Instr.exec, State.put]
  have hfit3 : (a2.get 3).val + (a2.get 6).val < 2 ^ w := by
    have e1 : (a2.get 3).val = regVal a2 3 := rfl
    have e2 : (a2.get 6).val = regVal a2 6 := rfl
    rw [e1, e2, ha2mass, ha2freq]
    exact hMassFit
  have hmass : regVal a3 3 = m + p.1 := by
    show (CleanRAMArithmetic.add (a2.get 3) (a2.get 6)).val = _
    rw [add_exact _ _ hfit3]
    have e1 : (a2.get 3).val = regVal a2 3 := rfl
    have e2 : (a2.get 6).val = regVal a2 6 := rfl
    rw [e1, e2, ha2mass, ha2freq]
  have ha3freq : regVal a3 6 = p.1 := by
    simpa [a3, Instr.exec, at_put_other] using ha2freq
  have ha3mult : regVal a3 7 = p.2 := by
    simpa [a3, Instr.exec, at_put_other] using hmult
  have ha3base : regVal a3 2 = logBase := by
    simpa [a3, a2, Instr.exec, at_put_other] using ha2base
  have ha3dot : regVal a3 4 = d := by
    simpa [a3, a2, Instr.exec, at_put_other] using ha2dot
  have ha3cur : regVal a3 1 = cur := by
    simpa [a3, a2, Instr.exec, at_put_other] using ha2cur
  have ha3one : regVal a3 10 = 1 := by
    simpa [a3, Instr.exec, at_put_other] using ha2one
  have hfit4 : (a3.get 2).val + (a3.get 7).val < 2 ^ w := by
    have e1 : (a3.get 2).val = regVal a3 2 := rfl
    have e2 : (a3.get 7).val = regVal a3 7 := rfl
    rw [e1, e2, ha3base, ha3mult]
    exact hlogaddr
  have hlogaddr_eq : regVal a4 5 = logBase + p.2 := by
    show (CleanRAMArithmetic.add (a3.get 2) (a3.get 7)).val = _
    rw [add_exact _ _ hfit4]
    have e1 : (a3.get 2).val = regVal a3 2 := rfl
    have e2 : (a3.get 7).val = regVal a3 7 := rfl
    rw [e1, e2, ha3base, ha3mult]
  have ha4mass : regVal a4 3 = m + p.1 := by
    simpa [a4, Instr.exec, at_put_other] using hmass
  have ha4freq : regVal a4 6 = p.1 := by
    simpa [a4, a3, Instr.exec, at_put_other] using ha3freq
  have ha4dot : regVal a4 4 = d := by
    simpa [a4, a3, Instr.exec, at_put_other] using ha3dot
  have ha4cur : regVal a4 1 = cur := by
    simpa [a4, a3, Instr.exec, at_put_other] using ha3cur
  have ha4one : regVal a4 10 = 1 := by
    simpa [a4, Instr.exec, at_put_other] using ha3one
  have ha4mem : a4.mem = s.mem := by simp [a4, a3, a2, a1, a0, Instr.exec, State.put]
  have ha4logget : a4.get 5 = encode w (logBase + p.2) :=
    get_of_regVal a4 5 (logBase + p.2) hlogaddr_eq hlogaddr
  have hlogval : regVal a5 8 = tableLookup n L cap p.2 := by
    show ((a4.put 8 (a4.mem (a4.get 5))).get 8).val = _
    rw [get_put_same, ha4logget, ha4mem, hlogmem, encode_exact _ _ hlog]
  have ha5freq : regVal a5 6 = p.1 := by
    simpa [a5, a4, Instr.exec, at_put_other] using ha4freq
  have ha5mass : regVal a5 3 = m + p.1 := by
    simpa [a5, a4, Instr.exec, at_put_other] using ha4mass
  have ha5dot : regVal a5 4 = d := by
    simpa [a5, a4, Instr.exec, at_put_other] using ha4dot
  have ha5cur : regVal a5 1 = cur := by
    simpa [a5, a4, Instr.exec, at_put_other] using ha4cur
  have ha5one : regVal a5 10 = 1 := by
    simpa [a5, Instr.exec, at_put_other] using ha4one
  have hfit6 : (a5.get 6).val * (a5.get 8).val < 2 ^ w := by
    have e1 : (a5.get 6).val = regVal a5 6 := rfl
    have e2 : (a5.get 8).val = regVal a5 8 := rfl
    rw [e1, e2, ha5freq, hlogval]
    exact hProdFit
  have hprod : regVal a6 9 = p.1 * tableLookup n L cap p.2 := by
    show (CleanRAMArithmetic.mul (a5.get 6) (a5.get 8)).val = _
    rw [mul_exact _ _ hfit6]
    have e1 : (a5.get 6).val = regVal a5 6 := rfl
    have e2 : (a5.get 8).val = regVal a5 8 := rfl
    rw [e1, e2, ha5freq, hlogval]
  have ha6dot : regVal a6 4 = d := by
    simpa [a6, a5, Instr.exec, at_put_other] using ha5dot
  have ha6mass : regVal a6 3 = m + p.1 := by
    simpa [a6, a5, Instr.exec, at_put_other] using ha5mass
  have ha6cur : regVal a6 1 = cur := by
    simpa [a6, a5, Instr.exec, at_put_other] using ha5cur
  have ha6one : regVal a6 10 = 1 := by
    simpa [a6, Instr.exec, at_put_other] using ha5one
  have hfit7 : (a6.get 4).val + (a6.get 9).val < 2 ^ w := by
    have e1 : (a6.get 4).val = regVal a6 4 := rfl
    have e2 : (a6.get 9).val = regVal a6 9 := rfl
    rw [e1, e2, ha6dot, hprod]
    exact hDotFit
  have hdot : regVal a7 4 = d + p.1 * tableLookup n L cap p.2 := by
    show (CleanRAMArithmetic.add (a6.get 4) (a6.get 9)).val = _
    rw [add_exact _ _ hfit7]
    have e1 : (a6.get 4).val = regVal a6 4 := rfl
    have e2 : (a6.get 9).val = regVal a6 9 := rfl
    rw [e1, e2, ha6dot, hprod]
  have ha7mass : regVal a7 3 = m + p.1 := by
    simpa [a7, a6, Instr.exec, at_put_other] using ha6mass
  have ha7cur : regVal a7 1 = cur := by
    simpa [a7, a6, Instr.exec, at_put_other] using ha6cur
  have ha7one : regVal a7 10 = 1 := by
    simpa [a7, Instr.exec, at_put_other] using ha6one
  have ha7rem : regVal a7 0 = ys.length + 1 := by
    simpa [a7, a6, a5, a4, a3, a2, a1, a0, Instr.exec, at_put_other] using hRem
  have hfit8 : (a7.get 1).val + (a7.get 10).val < 2 ^ w := by
    have e1 : (a7.get 1).val = regVal a7 1 := rfl
    have e2 : (a7.get 10).val = regVal a7 10 := rfl
    rw [e1, e2, ha7cur, ha7one]
    omega
  have hcur1eq : regVal a8 1 = cur + 1 := by
    show (CleanRAMArithmetic.add (a7.get 1) (a7.get 10)).val = _
    rw [add_exact _ _ hfit8]
    have e1 : (a7.get 1).val = regVal a7 1 := rfl
    have e2 : (a7.get 10).val = regVal a7 10 := rfl
    rw [e1, e2, ha7cur, ha7one]
  have ha8mass : regVal a8 3 = m + p.1 := by
    simpa [a8, a7, Instr.exec, at_put_other] using ha7mass
  have ha8dot : regVal a8 4 = d + p.1 * tableLookup n L cap p.2 := by
    simpa [a8, a7, Instr.exec, at_put_other] using hdot
  have ha8one : regVal a8 10 = 1 := by
    simpa [a8, Instr.exec, at_put_other] using ha7one
  have ha8rem : regVal a8 0 = ys.length + 1 := by
    simpa [a8, Instr.exec, at_put_other] using ha7rem
  have hfit9 : (a8.get 1).val + (a8.get 10).val < 2 ^ w := by
    have e1 : (a8.get 1).val = regVal a8 1 := rfl
    have e2 : (a8.get 10).val = regVal a8 10 := rfl
    rw [e1, e2, hcur1eq, ha8one]
    omega
  have hcur2 : regVal a9 1 = cur + 2 := by
    show (CleanRAMArithmetic.add (a8.get 1) (a8.get 10)).val = _
    rw [add_exact _ _ hfit9]
    have e1 : (a8.get 1).val = regVal a8 1 := rfl
    have e2 : (a8.get 10).val = regVal a8 10 := rfl
    rw [e1, e2, hcur1eq, ha8one]
  have ha9mass : regVal a9 3 = m + p.1 := by
    simpa [a9, a8, Instr.exec, at_put_other] using ha8mass
  have ha9dot : regVal a9 4 = d + p.1 * tableLookup n L cap p.2 := by
    simpa [a9, a8, Instr.exec, at_put_other] using ha8dot
  have ha9base : regVal a9 2 = logBase := by
    simpa [a9, a8, a7, a6, a5, a4, a3, a2, a1, a0, Instr.exec, at_put_other] using hLogBase
  have ha9one : regVal a9 10 = 1 := by
    simpa [a9, Instr.exec, at_put_other] using ha8one
  have ha9rem : regVal a9 0 = ys.length + 1 := by
    simpa [a9, Instr.exec, at_put_other] using ha8rem
  have hrem : regVal t 0 = ys.length := by
    show (CleanRAMArithmetic.sub (a9.get 0) (a9.get 10)).val = _
    rw [sub_exact]
    have e1 : (a9.get 0).val = regVal a9 0 := rfl
    have e2 : (a9.get 10).val = regVal a9 10 := rfl
    rw [e1, e2, ha9rem, ha9one]
    omega
  have htmass : regVal t 3 = m + p.1 := by
    simpa [t, Instr.exec, at_put_other] using ha9mass
  have htdot : regVal t 4 = d + p.1 * tableLookup n L cap p.2 := by
    simpa [t, Instr.exec, at_put_other] using ha9dot
  have htcur : regVal t 1 = cur + 2 := by
    simpa [t, Instr.exec, at_put_other] using hcur2
  have htbase : regVal t 2 = logBase := by
    simpa [t, Instr.exec, at_put_other] using ha9base
  have htone : regVal t 10 = 1 := by
    simpa [t, Instr.exec, at_put_other] using ha9one
  have hmem : t.mem = s.mem := by
    simp [t, a9, a8, a7, a6, a5, a4, a3, a2, a1, a0, Instr.exec, State.put]
  have hbits : t.bits = s.bits := by
    simp [t, a9, a8, a7, a6, a5, a4, a3, a2, a1, a0, Instr.exec, State.put]
  have hrun : Runs body s t (2 * step.length + 1) :=
    block_runs step s
  exact ⟨t, 2 * step.length + 1, hrun, htmass, htdot, htcur, hrem,
    htbase, htone, hmem, hbits, rfl⟩

#print axioms body_step

/-- First-prefix projection of the sparse fold: `take 1` of `p :: ys`
is the singleton, so the unsigned mass/dot are exactly the head pair's
contribution. -/
theorem take1_mass {logs : ℕ → ℕ} {p : ℕ × ℕ} {ys : List (ℕ × ℕ)} :
    (accumulate logs ((p :: ys).take 1)).1 = p.1 := by
  unfold accumulate
  simp

theorem take1_dot {logs : ℕ → ℕ} {p : ℕ × ℕ} {ys : List (ℕ × ℕ)} :
    (accumulate logs ((p :: ys).take 1)).2 =
      (p.1 : ℤ) * (logs p.2 : ℤ) := by
  unfold accumulate
  simp

/-- Concrete word fit from `CleanRAMCallSites`: the verified
`RAMScoreFits` bound at the actual call sites supplies the exact
unsigned arithmetic fits needed by `body_step` for the head pair
starting from zero accumulators. -/
theorem head_fits_from_ram {n L cap h : ℕ} {p : ℕ × ℕ} {ys : List (ℕ × ℕ)}
    (hFit : RAMScoreFits n L cap h (p :: ys)) :
    p.1 < 2 ^ width n L ∧
    p.1 * tableLookup n L cap p.2 < 2 ^ width n L := by
  obtain ⟨hm, hd, _, _⟩ := hFit 1
  rw [take1_mass] at hm
  rw [take1_dot] at hd
  refine ⟨hm, ?_⟩
  have h1 : (0 : ℤ) ≤ (p.1 : ℤ) := by exact_mod_cast Nat.zero_le p.1
  have h2 : (0 : ℤ) ≤ (tableLookup n L cap p.2 : ℤ) := by
    exact_mod_cast Nat.zero_le _
  have hnn : (0 : ℤ) ≤ (p.1 : ℤ) * (tableLookup n L cap p.2 : ℤ) :=
    mul_nonneg h1 h2
  rw [abs_of_nonneg hnn] at hd
  have heq : ((p.1 * tableLookup n L cap p.2 : ℕ) : ℤ) =
      (p.1 : ℤ) * (tableLookup n L cap p.2 : ℤ) := by push_cast; ring
  have hlt : ((p.1 * tableLookup n L cap p.2 : ℕ) : ℤ) <
      ((2 ^ width n L : ℕ) : ℤ) := by
    rw [heq]; exact hd
  exact_mod_cast hlt

#print axioms head_fits_from_ram
end AssemblyP1.CleanRAMSparseAccum
