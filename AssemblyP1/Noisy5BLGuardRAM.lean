import AssemblyP1.Noisy5BLGuardExact
import AssemblyP1.Noisy5BLGuardCost
import AssemblyP1.CleanRAMMachine
import AssemblyP1.CleanRAMRegisterFrame
import AssemblyP1.CleanRAMSparseAccum

/-!
# Operational word-RAM refinement of the guard's letter pass and `(U')` stage
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

This module gives a fixed `CleanRAMMachine.Code` program for the shared
letter pass of the guard `Psi_U'` of `AssemblyP1.Noisy5BLGuardExact`
(the stage that produces `letterSum` and `letterSqSum` for the four letters)
and for the `(U')` decision `uOK` built from it.  It proves, by a `Runs`
derivation in the operational cost model of `AssemblyP1.CleanRAMMachine`:

* the program terminates on every flat read input of `n` reads of length
  `L` (the reads stored as `n * L` consecutive letter words), with the four
  sum registers holding `letterSum r a` and the four square-sum registers
  holding `letterSqSum r a`;
* the `(U')` decision register holds `if uOK r then 1 else 0`, i.e. the same
  accept/reject bit as the `(U')` stage of `psiOK`;
* the derivation costs at most `64 * (n * L) + 64` primitive RAM steps.

This is an operational refinement of *named stages only* (the letter pass and
`(U')`), not of the whole guard; the remaining stages are listed in
`docs/research/lean-506-guard-q9-506.md`, and E43 stays OPEN.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.Noisy5BLGuardCore
open AssemblyP1.ResearchQuestions
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open scoped BigOperators

/-! ## 1. Registers -/

/-- Input: number of reads. -/
def rN : Reg := 0
/-- Input: read length. -/
def rL : Reg := 1
/-- Outer loop counter: reads still to process. -/
def rI : Reg := 2
/-- Inner loop counter: letters still to process in the current read. -/
def rJ : Reg := 3
/-- Address of the next read letter. -/
def rPtr : Reg := 4
/-- Base address of the read region. -/
def rBase : Reg := 5
/-- Base address of the four read counters. -/
def rCnt : Reg := 6
/-- Scratch word. -/
def rTmp : Reg := 7
/-- Scratch word: the current letter. -/
def rA : Reg := 8
/-- Scratch address. -/
def rAdr : Reg := 9
/-- Constant one. -/
def rOne : Reg := 10
/-- Scratch word: a square. -/
def rTmp2 : Reg := 11
/-- Decision register of the `(U')` stage. -/
def rOK : Reg := 12
/-- Letter index of the accumulation loop. -/
def rA2 : Reg := 13
/-- Scratch address of the accumulation loop. -/
def rAdr2 : Reg := 14
/-- Base of the four sum words. -/
def rSumBase : Reg := 15
/-- Base of the four square-sum words. -/
def rSqBase : Reg := 16
/-- Accumulated left-hand side of the `(U')` comparison. -/
def rLHS : Reg := 17
/-- Accumulated right-hand side of the `(U')` comparison. -/
def rRHS : Reg := 18
/-- Scratch word of the `(U')` arithmetic. -/
def rU : Reg := 19

attribute [local simp] rN rL rI rJ rPtr rBase rCnt rTmp rA rAdr rOne rTmp2
  rOK rA2 rAdr2 rSumBase rSqBase rLHS rRHS rU

/-! ## 2. Basic word and memory helpers -/

theorem encode_inj {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (h : encode w x = encode w y) : x = y := by
  have := congrArg Fin.val h
  simpa [encode_exact w x hx, encode_exact w y hy] using this

theorem encode_ne {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (h : x ≠ y) : encode w x ≠ encode w y :=
  fun he => h (encode_inj hx hy he)

theorem regVal_put {w : ℕ} (s : State w) (r q : Reg) (v : Word w) :
    regVal (s.put r v) q = if q = r then v.val else regVal s q := by
  unfold regVal State.get State.put
  by_cases h : q = r
  · subst h; simp
  · simp [h]

theorem regVal_write {w : ℕ} (s : State w) (a v : Word w) (r : Reg) :
    regVal (s.write a v) r = regVal s r := rfl

theorem mem_put {w : ℕ} (s : State w) (r : Reg) (v : Word w) (a : Word w) :
    (s.put r v).mem a = s.mem a := rfl

/-! ## 3. Input encoding -/

/-- Flat read memory: the reads `rs` are stored consecutively from `base`,
each read as `L` letter words (the numeric value of the `DNA` letter). -/
def ReadsMem {w L : ℕ} (s : State w) (base : ℕ) : List (DNARead L) → Prop
  | [] => True
  | Y :: rest =>
      (∀ j : Fin L, s.mem (encode w (base + j.val)) = encode w (Y j).val) ∧
      ReadsMem s (base + L) rest

/-- Concrete flat input: read `i` letter `j` is stored at `base + i*L + j`. -/
def ReadsFlat {w L n : ℕ} (s : State w) (base : ℕ) (r : Fin n → DNARead L) : Prop :=
  ∀ (i : Fin n) (j : Fin L),
    s.mem (encode w (base + i.val * L + j.val)) = encode w (r i j).val

/-- Four counters at `base`: `s.mem (base + a) = c a`. -/
def CntMem {w : ℕ} (s : State w) (base : ℕ) (c : DNA → ℕ) : Prop :=
  ∀ a : DNA, s.mem (encode w (base + a.val)) = encode w (c a)

/-- Accumulator memory: the four sums at `sumBase` and the four square sums
at `sqBase`. -/
def AccMem {w : ℕ} (s : State w) (sumBase sqBase : ℕ) (sums sqs : DNA → ℕ) : Prop :=
  (∀ a : DNA, s.mem (encode w (sumBase + a.val)) = encode w (sums a)) ∧
  (∀ a : DNA, s.mem (encode w (sqBase + a.val)) = encode w (sqs a))

/-- Letter counts of a prefix of a read, as a list count. -/
def prefixCount {L : ℕ} (Y : DNARead L) (j : ℕ) : DNA → ℕ :=
  fun a => ((List.ofFn Y).take j).count a

/-- Total letter counts over a list of reads. -/
def sumL {L : ℕ} (rs : List (DNARead L)) (a : DNA) : ℕ :=
  (rs.map (fun Y => readCount Y a)).sum

/-- Total squared letter counts over a list of reads. -/
def sqL {L : ℕ} (rs : List (DNARead L)) (a : DNA) : ℕ :=
  (rs.map (fun Y => (readCount Y a) ^ 2)).sum

theorem card_filter_eq_sum {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

theorem list_count_eq_sum {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    l.count a = (l.map (fun x => if x = a then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.count_cons, ih, List.map_cons, List.sum_cons]
      by_cases h : x = a <;> simp [h, Nat.add_comm]

theorem count_ofFn_eq_readCount {L : ℕ} (Y : DNARead L) (a : DNA) :
    (List.ofFn Y).count a = readCount Y a := by
  rw [list_count_eq_sum, readCount, card_filter_eq_sum, List.map_ofFn, List.sum_ofFn]
  rfl

theorem take_succ_eq {α : Type*} (l : List α) {j : ℕ} (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l[j]] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
      cases j with
      | zero => rfl
      | succ j =>
          have hj' : j < xs.length := by simpa using hj
          simp only [List.take_succ_cons]
          rw [ih hj']
          rfl

theorem prefixCount_zero {L : ℕ} (Y : DNARead L) : prefixCount Y 0 = fun _ => 0 := by
  funext a; simp [prefixCount]

theorem prefixCount_succ {L : ℕ} (Y : DNARead L) {j : ℕ} (hj : j < L) (a : DNA) :
    prefixCount Y (j + 1) a = prefixCount Y j a + if a = Y ⟨j, hj⟩ then 1 else 0 := by
  unfold prefixCount
  rw [take_succ_eq (List.ofFn Y) (by simpa using hj), List.count_append,
    List.count_singleton, List.getElem_ofFn]
  by_cases h : a = Y ⟨j, hj⟩
  · simp [h]
  · have h' : ¬ Y ⟨j, hj⟩ = a := fun hh => h hh.symm
    simp [h, h']

theorem prefixCount_eq {L : ℕ} (Y : DNARead L) :
    prefixCount Y L = fun a => readCount Y a := by
  funext a
  rw [prefixCount, show List.take L (List.ofFn Y) = List.ofFn Y from List.take_of_length_le (by simp)]
  exact count_ofFn_eq_readCount Y a

theorem sumL_cons {L : ℕ} (Y : DNARead L) (rs : List (DNARead L)) (a : DNA) :
    sumL (Y :: rs) a = readCount Y a + sumL rs a := by
  simp [sumL]

theorem sqL_cons {L : ℕ} (Y : DNARead L) (rs : List (DNARead L)) (a : DNA) :
    sqL (Y :: rs) a = (readCount Y a) ^ 2 + sqL rs a := by
  simp [sqL]

theorem sumL_ofFn {L n : ℕ} (r : Fin n → DNARead L) (a : DNA) :
    sumL (List.ofFn r) a = letterSum r a := by
  unfold sumL letterSum
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

theorem sqL_ofFn {L n : ℕ} (r : Fin n → DNARead L) (a : DNA) :
    sqL (List.ofFn r) a = letterSqSum r a := by
  unfold sqL letterSqSum
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

theorem readsMem_ofFn {w L n : ℕ} {s : State w} {base : ℕ} {r : Fin n → DNARead L}
    (h : ReadsFlat s base r) : ReadsMem s base (List.ofFn r) := by
  induction n generalizing base with
  | zero => trivial
  | succ n ih =>
      have hY : List.ofFn r = r 0 :: List.ofFn (fun i : Fin n => r i.succ) := by
        conv_lhs => rw [← Fin.cons_self_tail r]
        exact List.ofFn_succ
      rw [hY]
      change (∀ j : Fin L, s.mem (encode w (base + j.val)) = encode w (r 0 j).val) ∧
        ReadsMem s (base + L) (List.ofFn fun i : Fin n => r i.succ)
      refine ⟨?_, ?_⟩
      · intro j
        simpa using h 0 j
      · apply ih (base := base + L)
        intro i j
        have := h i.succ j
        have hidx : base + L + i.val * L + j.val = base + i.succ.val * L + j.val := by
          rw [Fin.val_succ, Nat.succ_mul]; ring
        rwa [← hidx] at this

/-! ## 4. The fixed program -/

/-- One letter step of the inner loop: read the letter, increment its
counter at `cntBase + a`, advance the pointer and decrement the remaining
letters. -/
def innerStep : List Instr :=
  [.load rA rPtr,
   .bin .add rAdr rCnt rA,
   .load rTmp rAdr,
   .bin .add rTmp rTmp rOne,
   .store rAdr rTmp,
   .bin .add rPtr rPtr rOne,
   .bin .sub rJ rJ rOne]

theorem innerStep_length : innerStep.length = 7 := rfl

def innerBody : Code := block innerStep

def innerCode : Code := .loop rJ innerBody

/-- One accumulation step, processing letter `a` when `rA2 = a + 1`:
add the counter to the sum word, its square to the square-sum word, and
reset the counter. -/
def afterStep : List Instr :=
  [.bin .sub rA2 rA2 rOne,
   .bin .add rAdr rCnt rA2,
   .load rTmp rAdr,
   .bin .add rAdr2 rSumBase rA2,
   .load rTmp2 rAdr2,
   .bin .add rTmp2 rTmp2 rTmp,
   .store rAdr2 rTmp2,
   .bin .mul rTmp rTmp rTmp,
   .bin .add rAdr2 rSqBase rA2,
   .load rTmp2 rAdr2,
   .bin .add rTmp2 rTmp2 rTmp,
   .store rAdr2 rTmp2,
   .imm rTmp 0,
   .store rAdr rTmp]

theorem afterStep_length : afterStep.length = 14 := rfl

def afterBody : Code := block afterStep

def afterCode : Code := .loop rA2 afterBody

/-- One read: reset the inner counter, count its letters, accumulate. -/
def outerBody : Code :=
  .seq (block [.mov rJ rL])
    (.seq innerCode
      (.seq (block [.imm rA2 4])
        (.seq afterCode (block [.bin .sub rI rI rOne]))))

def outerCode : Code := .loop rI outerBody

/-- Move the inputs to the loop registers, load the constant one and zero
the scratch word. -/
def setupInit : List Instr :=
  [.mov rI rN, .mov rJ rL, .mov rPtr rBase, .imm rOne 1, .imm rTmp 0]

/-- Zero the four counters at `rCnt`. -/
def setupCounters : List Instr :=
  [.store rCnt rTmp,
   .bin .add rAdr rCnt rOne, .store rAdr rTmp,
   .bin .add rAdr rAdr rOne, .store rAdr rTmp,
   .bin .add rAdr rAdr rOne, .store rAdr rTmp]

/-- Zero the four sums at `rSumBase`. -/
def setupSums : List Instr :=
  [.store rSumBase rTmp,
   .bin .add rAdr rSumBase rOne, .store rAdr rTmp,
   .bin .add rAdr rAdr rOne, .store rAdr rTmp,
   .bin .add rAdr rAdr rOne, .store rAdr rTmp]

/-- Zero the four square sums at `rSqBase`. -/
def setupSqs : List Instr :=
  [.store rSqBase rTmp,
   .bin .add rAdr rSqBase rOne, .store rAdr rTmp,
   .bin .add rAdr rAdr rOne, .store rAdr rTmp,
   .bin .add rAdr rAdr rOne, .store rAdr rTmp]

def setupCode : Code := block setupInit

/-- The letter pass program: setup then scan every read. -/
def letterPass : Code := .seq setupCode outerCode

/-! ## 5. Inner loop: count the letters of one read -/

theorem prefixCount_le {L : ℕ} (Y : DNARead L) (j : ℕ) (a : DNA) : prefixCount Y j a ≤ j := by
  unfold prefixCount
  exact (List.count_le_length).trans (List.length_take_le j (List.ofFn Y))

theorem addr_ne_of_disj {x y a b : ℕ} (ha : a < 4) (hb : b < 4)
    (h : x + 4 ≤ y ∨ y + 4 ≤ x) : x + a ≠ y + b := by omega

/-- Registers and memory at the top of one inner iteration, after `j`
letters of `Y` have been counted from `start`.  The accumulator memories
are untouched by the inner loop (they live above the counter region), and
every memory cell outside the counter region still equals `refMem`. -/
structure InnerReady {w L : ℕ} (s : State w) (Y : DNARead L) (start cntBase j : ℕ)
    (sumBase sqBase : ℕ) (sums sqs : DNA → ℕ) (refMem : Word w → Word w) : Prop where
  hJ : regVal s rJ = L - j
  hPtr : regVal s rPtr = start + j
  hCnt : CntMem s cntBase (prefixCount Y j)
  hCntReg : regVal s rCnt = cntBase
  hOne : regVal s rOne = 1
  hRead : ∀ t : Fin L, s.mem (encode w (start + t.val)) = encode w (Y t).val
  hAcc : AccMem s sumBase sqBase sums sqs
  hFrame : ∀ x : Word w, (∀ b : DNA, x ≠ encode w (cntBase + b.val)) →
    s.mem x = refMem x

theorem innerBody_runs {w L : ℕ} (s : State w) (Y : DNARead L) (start cntBase j : ℕ)
    (sumBase sqBase : ℕ) (sums sqs : DNA → ℕ) (refMem : Word w → Word w)
    (hj : j < L) (hLw : L < 2 ^ w) (hstart : start + L < 2 ^ w)
    (_hcnt : cntBase + 4 ≤ 2 ^ w)
    (hdisj : start + L ≤ cntBase ∨ cntBase + 4 ≤ start)
    (hCS : cntBase + 4 ≤ sumBase) (hCQ : cntBase + 4 ≤ sqBase)
    (hsum4 : sumBase + 4 ≤ 2 ^ w) (hsq4 : sqBase + 4 ≤ 2 ^ w)
    (hReady : InnerReady s Y start cntBase j sumBase sqBase sums sqs refMem) :
    ∃ t, Runs innerBody s t (2 * innerStep.length + 1) ∧
      InnerReady t Y start cntBase (j + 1) sumBase sqBase sums sqs refMem := by
  obtain ⟨hJ, hPtr, hCnt, hCntReg, hOne, hRead, hAcc, hFrame⟩ := hReady
  have hptr_lt : start + j < 2 ^ w := by omega
  have hletter_lt : (Y ⟨j, hj⟩).val < 2 ^ w := by have := (Y ⟨j, hj⟩).isLt; omega
  have haddr_lt : cntBase + (Y ⟨j, hj⟩).val < 2 ^ w := by
    have := (Y ⟨j, hj⟩).isLt; omega
  have hcnt_le : prefixCount Y j (Y ⟨j, hj⟩) ≤ j := prefixCount_le Y j _
  have hcnt_lt : prefixCount Y j (Y ⟨j, hj⟩) < 2 ^ w := by omega
  let a0 := (Instr.load rA rPtr).exec s
  let a1 := (Instr.bin .add rAdr rCnt rA).exec a0
  let a2 := (Instr.load rTmp rAdr).exec a1
  let a3 := (Instr.bin .add rTmp rTmp rOne).exec a2
  let a4 := (Instr.store rAdr rTmp).exec a3
  let a5 := (Instr.bin .add rPtr rPtr rOne).exec a4
  let a6 := (Instr.bin .sub rJ rJ rOne).exec a5
  have hbody : Runs innerBody s a6 (2 * innerStep.length + 1) := by
    have h := block_runs innerStep s
    have he : execBlock innerStep s = a6 := rfl
    rw [he] at h
    exact h
  -- a0: load the letter
  have p0A : regVal a0 rA = (Y ⟨j, hj⟩).val := by
    show ((s.put rA (s.mem (s.get rPtr))).get rA).val = _
    rw [get_put_same]
    have hp : s.get rPtr = encode w (start + j) := get_of_regVal s rPtr _ hPtr hptr_lt
    rw [hp, hRead ⟨j, hj⟩]
    exact encode_exact _ _ hletter_lt
  have p0Cnt : regVal a0 rCnt = cntBase := by
    have h : regVal a0 rCnt = regVal s rCnt := by
      simp [a0, Instr.exec, State.put, regVal, State.get]
    rw [h, hCntReg]
  have p0One : regVal a0 rOne = 1 := by
    have h : regVal a0 rOne = regVal s rOne := by
      simp [a0, Instr.exec, State.put, regVal, State.get]
    rw [h, hOne]
  have p0Ptr : regVal a0 rPtr = start + j := by
    have h : regVal a0 rPtr = regVal s rPtr := by
      simp [a0, Instr.exec, State.put, regVal, State.get]
    rw [h, hPtr]
  have p0J : regVal a0 rJ = L - j := by
    have h : regVal a0 rJ = regVal s rJ := by
      simp [a0, Instr.exec, State.put, regVal, State.get]
    rw [h, hJ]
  have p0mem : a0.mem = s.mem := rfl
  -- a1: address of the counter
  have p1Adr : regVal a1 rAdr = cntBase + (Y ⟨j, hj⟩).val := by
    show (CleanRAMArithmetic.add (a0.get rCnt) (a0.get rA)).val = _
    have hfit : (a0.get rCnt).val + (a0.get rA).val < 2 ^ w := by
      change regVal a0 rCnt + regVal a0 rA < 2 ^ w
      rw [p0Cnt, p0A]; exact haddr_lt
    rw [add_exact _ _ hfit]
    change regVal a0 rCnt + regVal a0 rA = _
    rw [p0Cnt, p0A]
  have p1Cnt : regVal a1 rCnt = cntBase := by
    have h : regVal a1 rCnt = regVal a0 rCnt := by
      simp [a1, Instr.exec, State.put, regVal, State.get]
    rw [h, p0Cnt]
  have p1One : regVal a1 rOne = 1 := by
    have h : regVal a1 rOne = regVal a0 rOne := by
      simp [a1, Instr.exec, State.put, regVal, State.get]
    rw [h, p0One]
  have p1Ptr : regVal a1 rPtr = start + j := by
    have h : regVal a1 rPtr = regVal a0 rPtr := by
      simp [a1, Instr.exec, State.put, regVal, State.get]
    rw [h, p0Ptr]
  have p1J : regVal a1 rJ = L - j := by
    have h : regVal a1 rJ = regVal a0 rJ := by
      simp [a1, Instr.exec, State.put, regVal, State.get]
    rw [h, p0J]
  have p1mem : a1.mem = s.mem := by rw [show a1.mem = a0.mem from rfl, p0mem]
  -- a2: load the counter
  have p2Tmp : regVal a2 rTmp = prefixCount Y j (Y ⟨j, hj⟩) := by
    show ((a1.put rTmp (a1.mem (a1.get rAdr))).get rTmp).val = _
    rw [get_put_same]
    have ha : a1.get rAdr = encode w (cntBase + (Y ⟨j, hj⟩).val) :=
      get_of_regVal a1 rAdr _ p1Adr haddr_lt
    rw [ha, p1mem, hCnt (Y ⟨j, hj⟩)]
    exact encode_exact _ _ hcnt_lt
  have p2Adr : regVal a2 rAdr = cntBase + (Y ⟨j, hj⟩).val := by
    have h : regVal a2 rAdr = regVal a1 rAdr := by
      simp [a2, Instr.exec, State.put, regVal, State.get]
    rw [h, p1Adr]
  have p2Cnt : regVal a2 rCnt = cntBase := by
    have h : regVal a2 rCnt = regVal a1 rCnt := by
      simp [a2, Instr.exec, State.put, regVal, State.get]
    rw [h, p1Cnt]
  have p2One : regVal a2 rOne = 1 := by
    have h : regVal a2 rOne = regVal a1 rOne := by
      simp [a2, Instr.exec, State.put, regVal, State.get]
    rw [h, p1One]
  have p2Ptr : regVal a2 rPtr = start + j := by
    have h : regVal a2 rPtr = regVal a1 rPtr := by
      simp [a2, Instr.exec, State.put, regVal, State.get]
    rw [h, p1Ptr]
  have p2J : regVal a2 rJ = L - j := by
    have h : regVal a2 rJ = regVal a1 rJ := by
      simp [a2, Instr.exec, State.put, regVal, State.get]
    rw [h, p1J]
  have p2mem : a2.mem = s.mem := by rw [show a2.mem = a1.mem from rfl, p1mem]
  -- a3: increment
  have p3Tmp : regVal a3 rTmp = prefixCount Y j (Y ⟨j, hj⟩) + 1 := by
    show (CleanRAMArithmetic.add (a2.get rTmp) (a2.get rOne)).val = _
    have hfit : (a2.get rTmp).val + (a2.get rOne).val < 2 ^ w := by
      change regVal a2 rTmp + regVal a2 rOne < 2 ^ w
      rw [p2Tmp, p2One]; omega
    rw [add_exact _ _ hfit]
    change regVal a2 rTmp + regVal a2 rOne = _
    rw [p2Tmp, p2One]
  have p3Tmp_lt : prefixCount Y j (Y ⟨j, hj⟩) + 1 < 2 ^ w := by omega
  have p3Adr : regVal a3 rAdr = cntBase + (Y ⟨j, hj⟩).val := by
    have h : regVal a3 rAdr = regVal a2 rAdr := by
      simp [a3, Instr.exec, State.put, regVal, State.get]
    rw [h, p2Adr]
  have p3Cnt : regVal a3 rCnt = cntBase := by
    have h : regVal a3 rCnt = regVal a2 rCnt := by
      simp [a3, Instr.exec, State.put, regVal, State.get]
    rw [h, p2Cnt]
  have p3One : regVal a3 rOne = 1 := by
    have h : regVal a3 rOne = regVal a2 rOne := by
      simp [a3, Instr.exec, State.put, regVal, State.get]
    rw [h, p2One]
  have p3Ptr : regVal a3 rPtr = start + j := by
    have h : regVal a3 rPtr = regVal a2 rPtr := by
      simp [a3, Instr.exec, State.put, regVal, State.get]
    rw [h, p2Ptr]
  have p3J : regVal a3 rJ = L - j := by
    have h : regVal a3 rJ = regVal a2 rJ := by
      simp [a3, Instr.exec, State.put, regVal, State.get]
    rw [h, p2J]
  have p3mem : a3.mem = s.mem := by rw [show a3.mem = a2.mem from rfl, p2mem]
  -- a4: store the incremented counter
  have p4Adr : regVal a4 rAdr = cntBase + (Y ⟨j, hj⟩).val := by
    have h : regVal a4 rAdr = regVal a3 rAdr := by
      simp [a4, Instr.exec, State.write, regVal, State.get]
    rw [h, p3Adr]
  have p4Cnt : regVal a4 rCnt = cntBase := by
    have h : regVal a4 rCnt = regVal a3 rCnt := by
      simp [a4, Instr.exec, State.write, regVal, State.get]
    rw [h, p3Cnt]
  have p4One : regVal a4 rOne = 1 := by
    have h : regVal a4 rOne = regVal a3 rOne := by
      simp [a4, Instr.exec, State.write, regVal, State.get]
    rw [h, p3One]
  have p4Ptr : regVal a4 rPtr = start + j := by
    have h : regVal a4 rPtr = regVal a3 rPtr := by
      simp [a4, Instr.exec, State.write, regVal, State.get]
    rw [h, p3Ptr]
  have p4J : regVal a4 rJ = L - j := by
    have h : regVal a4 rJ = regVal a3 rJ := by
      simp [a4, Instr.exec, State.write, regVal, State.get]
    rw [h, p3J]
  have p4mem : a4.mem (encode w (cntBase + (Y ⟨j, hj⟩).val)) =
      encode w (prefixCount Y j (Y ⟨j, hj⟩) + 1) := by
    show (a3.write (a3.get rAdr) (a3.get rTmp)).mem _ = _
    have ha : a3.get rAdr = encode w (cntBase + (Y ⟨j, hj⟩).val) :=
      get_of_regVal a3 rAdr _ p3Adr (by omega)
    have hv : a3.get rTmp = encode w (prefixCount Y j (Y ⟨j, hj⟩) + 1) :=
      get_of_regVal a3 rTmp _ p3Tmp p3Tmp_lt
    rw [ha, hv, mem_write_same]
  have p4other : ∀ b : Word w, b ≠ encode w (cntBase + (Y ⟨j, hj⟩).val) →
      a4.mem b = a3.mem b := by
    intro b hb
    show (a3.write (a3.get rAdr) (a3.get rTmp)).mem b = _
    have ha : a3.get rAdr = encode w (cntBase + (Y ⟨j, hj⟩).val) :=
      get_of_regVal a3 rAdr _ p3Adr (by omega)
    rw [ha]
    exact mem_write_other _ _ _ _ hb
  -- a5: advance the pointer
  have p5Ptr : regVal a5 rPtr = start + j + 1 := by
    show (CleanRAMArithmetic.add (a4.get rPtr) (a4.get rOne)).val = _
    have hfit : (a4.get rPtr).val + (a4.get rOne).val < 2 ^ w := by
      change regVal a4 rPtr + regVal a4 rOne < 2 ^ w
      rw [p4Ptr, p4One]; omega
    rw [add_exact _ _ hfit]
    change regVal a4 rPtr + regVal a4 rOne = _
    rw [p4Ptr, p4One]
  have p5J : regVal a5 rJ = L - j := by
    have h : regVal a5 rJ = regVal a4 rJ := by
      simp [a5, Instr.exec, State.put, regVal, State.get]
    rw [h, p4J]
  have p5One : regVal a5 rOne = 1 := by
    have h : regVal a5 rOne = regVal a4 rOne := by
      simp [a5, Instr.exec, State.put, regVal, State.get]
    rw [h, p4One]
  have p5mem : a5.mem = a4.mem := rfl
  -- a6: decrement the remaining letters
  have p6J : regVal a6 rJ = L - (j + 1) := by
    show (CleanRAMArithmetic.sub (a5.get rJ) (a5.get rOne)).val = _
    rw [sub_exact]
    change regVal a5 rJ - regVal a5 rOne = _
    rw [p5J, p5One]; omega
  have p6Ptr : regVal a6 rPtr = start + (j + 1) := by
    have h : regVal a6 rPtr = regVal a5 rPtr := by
      simp [a6, Instr.exec, State.put, regVal, State.get]
    rw [h, p5Ptr]; omega
  have p6CntReg : regVal a6 rCnt = cntBase := by
    have h : regVal a6 rCnt = regVal a5 rCnt := by
      simp [a6, Instr.exec, State.put, regVal, State.get]
    have h2 : regVal a5 rCnt = regVal a4 rCnt := by
      simp [a5, Instr.exec, State.put, regVal, State.get]
    rw [h, h2, p4Cnt]
  have p6One : regVal a6 rOne = 1 := by
    have h : regVal a6 rOne = regVal a5 rOne := by
      simp [a6, Instr.exec, State.put, regVal, State.get]
    have h2 : regVal a5 rOne = regVal a4 rOne := by
      simp [a5, Instr.exec, State.put, regVal, State.get]
    rw [h, h2, p4One]
  have p6mem : a6.mem = a4.mem := rfl
  have hCnt6 : CntMem a6 cntBase (prefixCount Y (j + 1)) := by
    intro b
    rw [p6mem]
    by_cases hb : b = Y ⟨j, hj⟩
    · subst hb
      rw [p4mem, prefixCount_succ Y hj (Y ⟨j, hj⟩)]
      simp
    · have hne : encode w (cntBase + b.val) ≠ encode w (cntBase + (Y ⟨j, hj⟩).val) := by
        apply encode_ne
        · have := b.isLt; omega
        · have := (Y ⟨j, hj⟩).isLt; omega
        · intro h
          exact hb (Fin.ext (by omega))
      rw [p4other _ hne, p3mem, hCnt b, prefixCount_succ Y hj b]
      simp [hb]
  have hRead6 : ∀ t : Fin L, a6.mem (encode w (start + t.val)) = encode w (Y t).val := by
    intro t
    rw [p6mem]
    have hne : encode w (start + t.val) ≠ encode w (cntBase + (Y ⟨j, hj⟩).val) := by
      apply encode_ne
      · omega
      · have := (Y ⟨j, hj⟩).isLt; omega
      · have := t.isLt
        rcases hdisj with h | h <;> omega
    rw [p4other _ hne, p3mem]
    exact hRead t
  have hAcc6 : AccMem a6 sumBase sqBase sums sqs := by
    constructor
    · intro b
      have hne : encode w (sumBase + b.val) ≠ encode w (cntBase + (Y ⟨j, hj⟩).val) :=
        encode_ne (lt_of_lt_of_le (Nat.add_lt_add_left b.isLt _) hsum4) haddr_lt
          (addr_ne_of_disj b.isLt (Y ⟨j, hj⟩).isLt (Or.inr hCS))
      rw [p6mem, p4other _ hne, p3mem]
      exact hAcc.1 b
    · intro b
      have hne : encode w (sqBase + b.val) ≠ encode w (cntBase + (Y ⟨j, hj⟩).val) :=
        encode_ne (lt_of_lt_of_le (Nat.add_lt_add_left b.isLt _) hsq4) haddr_lt
          (addr_ne_of_disj b.isLt (Y ⟨j, hj⟩).isLt (Or.inr hCQ))
      rw [p6mem, p4other _ hne, p3mem]
      exact hAcc.2 b
  have hFrame6 : ∀ x : Word w, (∀ b : DNA, x ≠ encode w (cntBase + b.val)) →
      a6.mem x = refMem x := by
    intro x hx
    rw [p6mem, p4other _ (hx (Y ⟨j, hj⟩)), p3mem]
    exact hFrame x hx
  exact ⟨a6, hbody, p6J, p6Ptr, hCnt6, p6CntReg, p6One, hRead6, hAcc6, hFrame6⟩

theorem innerCode_runs {w L : ℕ} (s : State w) (Y : DNARead L) (start cntBase : ℕ)
    (sumBase sqBase : ℕ) (sums sqs : DNA → ℕ)
    (hLw : L < 2 ^ w) (hstart : start + L < 2 ^ w) (hcnt : cntBase + 4 ≤ 2 ^ w)
    (hdisj : start + L ≤ cntBase ∨ cntBase + 4 ≤ start)
    (hCS : cntBase + 4 ≤ sumBase) (hCQ : cntBase + 4 ≤ sqBase)
    (hsum4 : sumBase + 4 ≤ 2 ^ w) (hsq4 : sqBase + 4 ≤ 2 ^ w)
    (hJ : regVal s rJ = L) (hPtr : regVal s rPtr = start)
    (hCnt : CntMem s cntBase (fun _ => 0))
    (hCntReg : regVal s rCnt = cntBase) (hOne : regVal s rOne = 1)
    (hRead : ∀ t : Fin L, s.mem (encode w (start + t.val)) = encode w (Y t).val)
    (hAcc : AccMem s sumBase sqBase sums sqs) :
    ∃ t, Runs innerCode s t (16 * L + 1) ∧
      regVal t rJ = 0 ∧ regVal t rPtr = start + L ∧
      CntMem t cntBase (fun a => readCount Y a) ∧
      regVal t rCnt = cntBase ∧ regVal t rOne = 1 ∧
      (∀ u : Fin L, t.mem (encode w (start + u.val)) = encode w (Y u).val) ∧
      AccMem t sumBase sqBase sums sqs ∧
      (∀ x : Word w, (∀ b : DNA, x ≠ encode w (cntBase + b.val)) → t.mem x = s.mem x) := by
  have hzero : prefixCount Y 0 = fun _ => 0 := prefixCount_zero Y
  have aux : ∀ k (s : State w) j (refMem : Word w → Word w), j + k = L →
      InnerReady s Y start cntBase j sumBase sqBase sums sqs refMem →
      ∃ t, Runs innerCode s t (16 * k + 1) ∧ regVal t rJ = 0 ∧
        regVal t rPtr = start + L ∧ CntMem t cntBase (fun a => readCount Y a) ∧
        regVal t rCnt = cntBase ∧ regVal t rOne = 1 ∧
        (∀ u : Fin L, t.mem (encode w (start + u.val)) = encode w (Y u).val) ∧
        AccMem t sumBase sqBase sums sqs ∧
        (∀ x : Word w, (∀ b : DNA, x ≠ encode w (cntBase + b.val)) → t.mem x = refMem x) := by
    intro k
    induction k with
    | zero =>
        intro s j refMem hj hReady
        obtain ⟨hJs, hPtrs, hCnts, hCntRegs, hOnes, hReads, hAccs, hFrames⟩ := hReady
        have hjl : j = L := by omega
        have h0 : (s.get rJ).val = 0 := hJs.trans (by omega)
        refine ⟨s, Runs.done h0, h0, ?_, ?_, hCntRegs, hOnes, hReads, hAccs, hFrames⟩
        · rw [hPtrs, hjl]
        · rw [hjl] at hCnts
          rw [prefixCount_eq] at hCnts
          exact hCnts
    | succ k ih =>
        intro s j refMem hj hReady
        have hjL : j < L := by
          have := hReady.hJ
          omega
        obtain ⟨t, hbody, hReadyT⟩ :=
          innerBody_runs s Y start cntBase j sumBase sqBase sums sqs refMem
            hjL hLw hstart hcnt hdisj hCS hCQ hsum4 hsq4 hReady
        obtain ⟨u, hrest, rest⟩ := ih t (j + 1) refMem (by omega) hReadyT
        have hne : regVal s rJ ≠ 0 := by
          have := hReady.hJ
          omega
        have hm : Runs innerCode s u (1 + (2 * innerStep.length + 1) + (16 * k + 1)) :=
          Runs.more hne hbody hrest
        have hcost : 1 + (2 * innerStep.length + 1) + (16 * k + 1) = 16 * (k + 1) + 1 := by
          rw [innerStep_length]; ring
        rw [hcost] at hm
        exact ⟨u, hm, rest⟩
  obtain ⟨t, h, hJ', hPtr', hC', hCr', hO', hR', hA', hF'⟩ :=
    aux L s 0 s.mem (by omega)
      ⟨hJ, hPtr, by rw [hzero]; exact hCnt, hCntReg, hOne, hRead, hAcc, fun x _ => rfl⟩
  exact ⟨t, h, hJ', hPtr', hC', hCr', hO', hR', hA', hF'⟩

/-! ## 6. Accumulation after one read -/

/-- The counter, sum and square-sum regions are pairwise disjoint. -/
def Regions3 (c su sq : ℕ) : Prop :=
  (c + 4 ≤ su ∨ su + 4 ≤ c) ∧ (c + 4 ≤ sq ∨ sq + 4 ≤ c) ∧
    (su + 4 ≤ sq ∨ sq + 4 ≤ su)

set_option maxHeartbeats 1600000 in
/-- One accumulation step: with `rA2 = a + 1`, add the counter of `a` to
the sum word, add its square to the square-sum word, and reset the counter. -/
theorem afterBody_runs {w : ℕ} (s : State w) (a : DNA)
    (cntBase sumBase sqBase : ℕ) (sums sqs c : DNA → ℕ)
    (hA2 : regVal s rA2 = a.val + 1)
    (hCnt : regVal s rCnt = cntBase) (hSumB : regVal s rSumBase = sumBase)
    (hSqB : regVal s rSqBase = sqBase) (hOne : regVal s rOne = 1)
    (hC : CntMem s cntBase c) (hAcc : AccMem s sumBase sqBase sums sqs)
    (hreg : Regions3 cntBase sumBase sqBase)
    (hcw : cntBase + a.val < 2 ^ w) (hsw : sumBase + a.val < 2 ^ w)
    (hqw : sqBase + a.val < 2 ^ w)
    (hcw4 : cntBase + 4 ≤ 2 ^ w) (hsw4 : sumBase + 4 ≤ 2 ^ w)
    (hqw4 : sqBase + 4 ≤ 2 ^ w)
    (hc : c a < 2 ^ w) (hcs : sums a + c a < 2 ^ w)
    (hcq : c a * c a < 2 ^ w) (hqs : sqs a + c a * c a < 2 ^ w) :
    ∃ t, Runs afterBody s t (2 * afterStep.length + 1) ∧
      regVal t rA2 = a.val ∧
      CntMem t cntBase (Function.update c a 0) ∧
      AccMem t sumBase sqBase (Function.update sums a (sums a + c a))
        (Function.update sqs a (sqs a + (c a) ^ 2)) ∧
      (∀ x : Word w, x ≠ encode w (cntBase + a.val) →
        x ≠ encode w (sumBase + a.val) → x ≠ encode w (sqBase + a.val) →
        t.mem x = s.mem x) ∧
      regVal t rOne = 1 := by
  obtain ⟨hreg_cs, hreg_cq, hreg_sq⟩ := hreg
  obtain ⟨hSumMem, hSqMem⟩ := hAcc
  have hval : a.val < 4 := a.isLt
  have hcsAddr : cntBase + a.val ≠ sumBase + a.val := addr_ne_of_disj hval hval hreg_cs
  have hcqAddr : cntBase + a.val ≠ sqBase + a.val := addr_ne_of_disj hval hval hreg_cq
  have hsqAddr : sumBase + a.val ≠ sqBase + a.val := addr_ne_of_disj hval hval hreg_sq
  have hltC : ∀ b : DNA, cntBase + b.val < 2 ^ w :=
    fun b => lt_of_lt_of_le (Nat.add_lt_add_left b.isLt _) hcw4
  have hltS : ∀ b : DNA, sumBase + b.val < 2 ^ w :=
    fun b => lt_of_lt_of_le (Nat.add_lt_add_left b.isLt _) hsw4
  have hltQ : ∀ b : DNA, sqBase + b.val < 2 ^ w :=
    fun b => lt_of_lt_of_le (Nat.add_lt_add_left b.isLt _) hqw4
  have hneC : ∀ {x y : DNA}, x ≠ y → cntBase + x.val ≠ cntBase + y.val :=
    fun h he => h (Fin.ext (Nat.add_left_cancel he))
  have hneS : ∀ {x y : DNA}, x ≠ y → sumBase + x.val ≠ sumBase + y.val :=
    fun h he => h (Fin.ext (Nat.add_left_cancel he))
  have hneQ : ∀ {x y : DNA}, x ≠ y → sqBase + x.val ≠ sqBase + y.val :=
    fun h he => h (Fin.ext (Nat.add_left_cancel he))
  have hneCS : ∀ x y : DNA, cntBase + x.val ≠ sumBase + y.val :=
    fun x y => addr_ne_of_disj x.isLt y.isLt hreg_cs
  have hneCQ : ∀ x y : DNA, cntBase + x.val ≠ sqBase + y.val :=
    fun x y => addr_ne_of_disj x.isLt y.isLt hreg_cq
  have hneSC : ∀ x y : DNA, sumBase + x.val ≠ cntBase + y.val :=
    fun x y => addr_ne_of_disj x.isLt y.isLt hreg_cs.symm
  have hneQC : ∀ x y : DNA, sqBase + x.val ≠ cntBase + y.val :=
    fun x y => addr_ne_of_disj x.isLt y.isLt hreg_cq.symm
  have hneSQ : ∀ x y : DNA, sumBase + x.val ≠ sqBase + y.val :=
    fun x y => addr_ne_of_disj x.isLt y.isLt hreg_sq
  have hneQS : ∀ x y : DNA, sqBase + x.val ≠ sumBase + y.val :=
    fun x y => addr_ne_of_disj x.isLt y.isLt hreg_sq.symm
  let a0 := (Instr.bin .sub rA2 rA2 rOne).exec s
  let a1 := (Instr.bin .add rAdr rCnt rA2).exec a0
  let a2 := (Instr.load rTmp rAdr).exec a1
  let a3 := (Instr.bin .add rAdr2 rSumBase rA2).exec a2
  let a4 := (Instr.load rTmp2 rAdr2).exec a3
  let a5 := (Instr.bin .add rTmp2 rTmp2 rTmp).exec a4
  let a6 := (Instr.store rAdr2 rTmp2).exec a5
  let a7 := (Instr.bin .mul rTmp rTmp rTmp).exec a6
  let a8 := (Instr.bin .add rAdr2 rSqBase rA2).exec a7
  let a9 := (Instr.load rTmp2 rAdr2).exec a8
  let a10 := (Instr.bin .add rTmp2 rTmp2 rTmp).exec a9
  let a11 := (Instr.store rAdr2 rTmp2).exec a10
  let a12 := (Instr.imm rTmp 0).exec a11
  let a13 := (Instr.store rAdr rTmp).exec a12
  have hbody : Runs afterBody s a13 (2 * afterStep.length + 1) := by
    have h := block_runs afterStep s
    have he : execBlock afterStep s = a13 := rfl
    rw [he] at h
    exact h
  -- a0: decrement the letter index
  have p0A2 : regVal a0 rA2 = a.val := by
    have h : regVal a0 rA2 = (Bin.sub.eval (s.get rA2) (s.get rOne)).val := at_put_same s rA2 _
    rw [h]
    show (CleanRAMArithmetic.sub (s.get rA2) (s.get rOne)).val = _
    rw [sub_exact]
    change regVal s rA2 - regVal s rOne = _
    rw [hA2, hOne]; omega
  have p0Cnt : regVal a0 rCnt = cntBase := by simpa [a0, Instr.exec, at_put_other] using hCnt
  have p0SumB : regVal a0 rSumBase = sumBase := by simpa [a0, Instr.exec, at_put_other] using hSumB
  have p0SqB : regVal a0 rSqBase = sqBase := by simpa [a0, Instr.exec, at_put_other] using hSqB
  have p0One : regVal a0 rOne = 1 := by simpa [a0, Instr.exec, at_put_other] using hOne
  have p0mem : a0.mem = s.mem := rfl
  -- a1: address of the counter
  have p1Adr : regVal a1 rAdr = cntBase + a.val := by
    have h : regVal a1 rAdr = (Bin.add.eval (a0.get rCnt) (a0.get rA2)).val := at_put_same a0 rAdr _
    rw [h]
    show (CleanRAMArithmetic.add (a0.get rCnt) (a0.get rA2)).val = _
    have hfit : (a0.get rCnt).val + (a0.get rA2).val < 2 ^ w := by
      change regVal a0 rCnt + regVal a0 rA2 < 2 ^ w
      rw [p0Cnt, p0A2]; omega
    rw [add_exact _ _ hfit]
    change regVal a0 rCnt + regVal a0 rA2 = _
    rw [p0Cnt, p0A2]
  have p1Cnt : regVal a1 rCnt = cntBase := by simpa [a1, Instr.exec, at_put_other] using p0Cnt
  have p1SumB : regVal a1 rSumBase = sumBase := by simpa [a1, Instr.exec, at_put_other] using p0SumB
  have p1SqB : regVal a1 rSqBase = sqBase := by simpa [a1, Instr.exec, at_put_other] using p0SqB
  have p1One : regVal a1 rOne = 1 := by simpa [a1, Instr.exec, at_put_other] using p0One
  have p1mem : a1.mem = s.mem := p0mem
  -- a2: load the counter
  have p2Tmp : regVal a2 rTmp = c a := by
    have h : regVal a2 rTmp = (a1.mem (a1.get rAdr)).val := at_put_same a1 rTmp _
    rw [h]
    have ha : a1.get rAdr = encode w (cntBase + a.val) := get_of_regVal a1 rAdr _ p1Adr hcw
    rw [ha, p1mem, hC a]
    exact encode_exact _ _ hc
  have p2Adr : regVal a2 rAdr = cntBase + a.val := by
    have h : regVal a2 rAdr = regVal a1 rAdr := at_put_other a1 rTmp rAdr _ (by decide)
    rw [h, p1Adr]
  have p2Cnt : regVal a2 rCnt = cntBase := by
    have h : regVal a2 rCnt = regVal a1 rCnt := at_put_other a1 rTmp rCnt _ (by decide)
    rw [h, p1Cnt]
  have p2SumB : regVal a2 rSumBase = sumBase := by
    have h : regVal a2 rSumBase = regVal a1 rSumBase := at_put_other a1 rTmp rSumBase _ (by decide)
    rw [h, p1SumB]
  have p2SqB : regVal a2 rSqBase = sqBase := by
    have h : regVal a2 rSqBase = regVal a1 rSqBase := at_put_other a1 rTmp rSqBase _ (by decide)
    rw [h, p1SqB]
  have p2One : regVal a2 rOne = 1 := by
    have h : regVal a2 rOne = regVal a1 rOne := at_put_other a1 rTmp rOne _ (by decide)
    rw [h, p1One]
  have p2mem : a2.mem = s.mem := p1mem
  -- a3: address of the sum
  have p2A2 : regVal a2 rA2 = a.val := by
    have h : regVal a2 rA2 = regVal a1 rA2 := at_put_other a1 rTmp rA2 _ (by decide)
    have h1 : regVal a1 rA2 = regVal a0 rA2 := at_put_other a0 rAdr rA2 _ (by decide)
    rw [h, h1, p0A2]
  have p3Adr2 : regVal a3 rAdr2 = sumBase + a.val := by
    have h : regVal a3 rAdr2 = (Bin.add.eval (a2.get rSumBase) (a2.get rA2)).val := at_put_same a2 rAdr2 _
    rw [h]
    show (CleanRAMArithmetic.add (a2.get rSumBase) (a2.get rA2)).val = _
    have hfit : (a2.get rSumBase).val + (a2.get rA2).val < 2 ^ w := by
      change regVal a2 rSumBase + regVal a2 rA2 < 2 ^ w
      rw [p2SumB, p2A2]; omega
    rw [add_exact _ _ hfit]
    change regVal a2 rSumBase + regVal a2 rA2 = _
    rw [p2SumB, p2A2]
  have p3Tmp : regVal a3 rTmp = c a := by
    have h : regVal a3 rTmp = regVal a2 rTmp := at_put_other a2 rAdr2 rTmp _ (by decide)
    rw [h, p2Tmp]
  have p3Adr : regVal a3 rAdr = cntBase + a.val := by
    have h : regVal a3 rAdr = regVal a2 rAdr := at_put_other a2 rAdr2 rAdr _ (by decide)
    rw [h, p2Adr]
  have p3Cnt : regVal a3 rCnt = cntBase := by
    have h : regVal a3 rCnt = regVal a2 rCnt := at_put_other a2 rAdr2 rCnt _ (by decide)
    rw [h, p2Cnt]
  have p3SumB : regVal a3 rSumBase = sumBase := by
    have h : regVal a3 rSumBase = regVal a2 rSumBase := at_put_other a2 rAdr2 rSumBase _ (by decide)
    rw [h, p2SumB]
  have p3SqB : regVal a3 rSqBase = sqBase := by
    have h : regVal a3 rSqBase = regVal a2 rSqBase := at_put_other a2 rAdr2 rSqBase _ (by decide)
    rw [h, p2SqB]
  have p3One : regVal a3 rOne = 1 := by
    have h : regVal a3 rOne = regVal a2 rOne := at_put_other a2 rAdr2 rOne _ (by decide)
    rw [h, p2One]
  have p3mem : a3.mem = s.mem := p2mem
  -- a4: load the sum
  have p4Tmp2 : regVal a4 rTmp2 = sums a := by
    have h : regVal a4 rTmp2 = (a3.mem (a3.get rAdr2)).val := at_put_same a3 rTmp2 _
    rw [h]
    have ha : a3.get rAdr2 = encode w (sumBase + a.val) := get_of_regVal a3 rAdr2 _ p3Adr2 hsw
    rw [ha, p3mem, hSumMem a]
    exact encode_exact _ _ (by omega)
  have p4Adr2 : regVal a4 rAdr2 = sumBase + a.val := by
    have h : regVal a4 rAdr2 = regVal a3 rAdr2 := at_put_other a3 rTmp2 rAdr2 _ (by decide)
    rw [h, p3Adr2]
  have p4Tmp : regVal a4 rTmp = c a := by
    have h : regVal a4 rTmp = regVal a3 rTmp := at_put_other a3 rTmp2 rTmp _ (by decide)
    rw [h, p3Tmp]
  have p4Adr : regVal a4 rAdr = cntBase + a.val := by
    have h : regVal a4 rAdr = regVal a3 rAdr := at_put_other a3 rTmp2 rAdr _ (by decide)
    rw [h, p3Adr]
  have p4Cnt : regVal a4 rCnt = cntBase := by
    have h : regVal a4 rCnt = regVal a3 rCnt := at_put_other a3 rTmp2 rCnt _ (by decide)
    rw [h, p3Cnt]
  have p4SumB : regVal a4 rSumBase = sumBase := by
    have h : regVal a4 rSumBase = regVal a3 rSumBase := at_put_other a3 rTmp2 rSumBase _ (by decide)
    rw [h, p3SumB]
  have p4SqB : regVal a4 rSqBase = sqBase := by
    have h : regVal a4 rSqBase = regVal a3 rSqBase := at_put_other a3 rTmp2 rSqBase _ (by decide)
    rw [h, p3SqB]
  have p4One : regVal a4 rOne = 1 := by
    have h : regVal a4 rOne = regVal a3 rOne := at_put_other a3 rTmp2 rOne _ (by decide)
    rw [h, p3One]
  have p4A2 : regVal a4 rA2 = a.val := by
    have h4 : regVal a4 rA2 = regVal a3 rA2 := at_put_other a3 rTmp2 rA2 _ (by decide)
    have h3 : regVal a3 rA2 = regVal a2 rA2 := at_put_other a2 rAdr2 rA2 _ (by decide)
    have h2 : regVal a2 rA2 = regVal a1 rA2 := at_put_other a1 rTmp rA2 _ (by decide)
    have h1 : regVal a1 rA2 = regVal a0 rA2 := at_put_other a0 rAdr rA2 _ (by decide)
    rw [h4, h3, h2, h1, p0A2]
  have p4mem : a4.mem = s.mem := p3mem
  -- a5: square-sum word += counter
  have p5Tmp2 : regVal a5 rTmp2 = sums a + c a := by
    have h : regVal a5 rTmp2 = (Bin.add.eval (a4.get rTmp2) (a4.get rTmp)).val := at_put_same a4 rTmp2 _
    rw [h]
    show (CleanRAMArithmetic.add (a4.get rTmp2) (a4.get rTmp)).val = _
    have hfit : (a4.get rTmp2).val + (a4.get rTmp).val < 2 ^ w := by
      change regVal a4 rTmp2 + regVal a4 rTmp < 2 ^ w
      rw [p4Tmp2, p4Tmp]; exact hcs
    rw [add_exact _ _ hfit]
    change regVal a4 rTmp2 + regVal a4 rTmp = _
    rw [p4Tmp2, p4Tmp]
  have p5Adr2 : regVal a5 rAdr2 = sumBase + a.val := by
    have h : regVal a5 rAdr2 = regVal a4 rAdr2 := at_put_other a4 rTmp2 rAdr2 _ (by decide)
    rw [h, p4Adr2]
  have p5Tmp : regVal a5 rTmp = c a := by
    have h : regVal a5 rTmp = regVal a4 rTmp := at_put_other a4 rTmp2 rTmp _ (by decide)
    rw [h, p4Tmp]
  have p5Adr : regVal a5 rAdr = cntBase + a.val := by
    have h : regVal a5 rAdr = regVal a4 rAdr := at_put_other a4 rTmp2 rAdr _ (by decide)
    rw [h, p4Adr]
  have p5Cnt : regVal a5 rCnt = cntBase := by
    have h : regVal a5 rCnt = regVal a4 rCnt := at_put_other a4 rTmp2 rCnt _ (by decide)
    rw [h, p4Cnt]
  have p5SumB : regVal a5 rSumBase = sumBase := by
    have h : regVal a5 rSumBase = regVal a4 rSumBase := at_put_other a4 rTmp2 rSumBase _ (by decide)
    rw [h, p4SumB]
  have p5SqB : regVal a5 rSqBase = sqBase := by
    have h : regVal a5 rSqBase = regVal a4 rSqBase := at_put_other a4 rTmp2 rSqBase _ (by decide)
    rw [h, p4SqB]
  have p5One : regVal a5 rOne = 1 := by
    have h : regVal a5 rOne = regVal a4 rOne := at_put_other a4 rTmp2 rOne _ (by decide)
    rw [h, p4One]
  have p5A2 : regVal a5 rA2 = a.val := by
    have h : regVal a5 rA2 = regVal a4 rA2 := at_put_other a4 rTmp2 rA2 _ (by decide)
    rw [h, p4A2]
  have p5mem : a5.mem = s.mem := p4mem
  -- a6: store the new sum
  have p6mem : a6.mem (encode w (sumBase + a.val)) = encode w (sums a + c a) := by
    have ha : a5.get rAdr2 = encode w (sumBase + a.val) := get_of_regVal a5 rAdr2 _ p5Adr2 hsw
    have hv : a5.get rTmp2 = encode w (sums a + c a) := get_of_regVal a5 rTmp2 _ p5Tmp2 (by omega)
    show (a5.write (a5.get rAdr2) (a5.get rTmp2)).mem (encode w (sumBase + a.val)) = _
    rw [ha, mem_write_same, hv]
  have p6other : ∀ x : Word w, x ≠ encode w (sumBase + a.val) → a6.mem x = s.mem x := by
    intro x hx
    have ha : a5.get rAdr2 = encode w (sumBase + a.val) := get_of_regVal a5 rAdr2 _ p5Adr2 hsw
    have h : a6.mem x = (a5.write (a5.get rAdr2) (a5.get rTmp2)).mem x := rfl
    rw [h, ha, mem_write_other _ _ _ _ hx, p5mem]
  have p6Tmp : regVal a6 rTmp = c a := by
    have h : regVal a6 rTmp = regVal a5 rTmp := rfl
    rw [h, p5Tmp]
  have p6Adr : regVal a6 rAdr = cntBase + a.val := by
    have h : regVal a6 rAdr = regVal a5 rAdr := rfl
    rw [h, p5Adr]
  have p6A2 : regVal a6 rA2 = a.val := by
    have h : regVal a6 rA2 = regVal a5 rA2 := rfl
    rw [h, p5A2]
  have p6Cnt : regVal a6 rCnt = cntBase := by
    have h : regVal a6 rCnt = regVal a5 rCnt := rfl
    rw [h, p5Cnt]
  have p6SumB : regVal a6 rSumBase = sumBase := by
    have h : regVal a6 rSumBase = regVal a5 rSumBase := rfl
    rw [h, p5SumB]
  have p6SqB : regVal a6 rSqBase = sqBase := by
    have h : regVal a6 rSqBase = regVal a5 rSqBase := rfl
    rw [h, p5SqB]
  have p6One : regVal a6 rOne = 1 := by
    have h : regVal a6 rOne = regVal a5 rOne := rfl
    rw [h, p5One]
  -- a7: square the counter
  have p7Tmp : regVal a7 rTmp = c a * c a := by
    have h : regVal a7 rTmp = (Bin.mul.eval (a6.get rTmp) (a6.get rTmp)).val := at_put_same a6 rTmp _
    rw [h]
    show (CleanRAMArithmetic.mul (a6.get rTmp) (a6.get rTmp)).val = _
    have hfit : (a6.get rTmp).val * (a6.get rTmp).val < 2 ^ w := by
      change regVal a6 rTmp * regVal a6 rTmp < 2 ^ w
      rw [p6Tmp]; exact hcq
    rw [mul_exact _ _ hfit]
    change regVal a6 rTmp * regVal a6 rTmp = _
    rw [p6Tmp]
  have p7Adr : regVal a7 rAdr = cntBase + a.val := by
    have h : regVal a7 rAdr = regVal a6 rAdr := at_put_other a6 rTmp rAdr _ (by decide)
    rw [h, p6Adr]
  have p7A2 : regVal a7 rA2 = a.val := by
    have h : regVal a7 rA2 = regVal a6 rA2 := at_put_other a6 rTmp rA2 _ (by decide)
    rw [h, p6A2]
  have p7Cnt : regVal a7 rCnt = cntBase := by
    have h : regVal a7 rCnt = regVal a6 rCnt := at_put_other a6 rTmp rCnt _ (by decide)
    rw [h, p6Cnt]
  have p7SumB : regVal a7 rSumBase = sumBase := by
    have h : regVal a7 rSumBase = regVal a6 rSumBase := at_put_other a6 rTmp rSumBase _ (by decide)
    rw [h, p6SumB]
  have p7SqB : regVal a7 rSqBase = sqBase := by
    have h : regVal a7 rSqBase = regVal a6 rSqBase := at_put_other a6 rTmp rSqBase _ (by decide)
    rw [h, p6SqB]
  have p7One : regVal a7 rOne = 1 := by
    have h : regVal a7 rOne = regVal a6 rOne := at_put_other a6 rTmp rOne _ (by decide)
    rw [h, p6One]
  have p7mem : a7.mem = a6.mem := rfl
  -- a8: address of the square sum
  have p8Adr2 : regVal a8 rAdr2 = sqBase + a.val := by
    have h : regVal a8 rAdr2 = (Bin.add.eval (a7.get rSqBase) (a7.get rA2)).val := at_put_same a7 rAdr2 _
    rw [h]
    show (CleanRAMArithmetic.add (a7.get rSqBase) (a7.get rA2)).val = _
    have hfit : (a7.get rSqBase).val + (a7.get rA2).val < 2 ^ w := by
      change regVal a7 rSqBase + regVal a7 rA2 < 2 ^ w
      rw [p7SqB, p7A2]; omega
    rw [add_exact _ _ hfit]
    change regVal a7 rSqBase + regVal a7 rA2 = _
    rw [p7SqB, p7A2]
  have p8Tmp : regVal a8 rTmp = c a * c a := by
    have h : regVal a8 rTmp = regVal a7 rTmp := at_put_other a7 rAdr2 rTmp _ (by decide)
    rw [h, p7Tmp]
  have p8A2 : regVal a8 rA2 = a.val := by
    have h : regVal a8 rA2 = regVal a7 rA2 := at_put_other a7 rAdr2 rA2 _ (by decide)
    rw [h, p7A2]
  have p8Adr : regVal a8 rAdr = cntBase + a.val := by
    have h : regVal a8 rAdr = regVal a7 rAdr := at_put_other a7 rAdr2 rAdr _ (by decide)
    rw [h, p7Adr]
  have p8Cnt : regVal a8 rCnt = cntBase := by
    have h : regVal a8 rCnt = regVal a7 rCnt := at_put_other a7 rAdr2 rCnt _ (by decide)
    rw [h, p7Cnt]
  have p8SumB : regVal a8 rSumBase = sumBase := by
    have h : regVal a8 rSumBase = regVal a7 rSumBase := at_put_other a7 rAdr2 rSumBase _ (by decide)
    rw [h, p7SumB]
  have p8SqB : regVal a8 rSqBase = sqBase := by
    have h : regVal a8 rSqBase = regVal a7 rSqBase := at_put_other a7 rAdr2 rSqBase _ (by decide)
    rw [h, p7SqB]
  have p8One : regVal a8 rOne = 1 := by
    have h : regVal a8 rOne = regVal a7 rOne := at_put_other a7 rAdr2 rOne _ (by decide)
    rw [h, p7One]
  have p8mem : a8.mem = a6.mem := p7mem
  -- a9: load the square sum
  have p9Tmp2 : regVal a9 rTmp2 = sqs a := by
    have h : regVal a9 rTmp2 = (a8.mem (a8.get rAdr2)).val := at_put_same a8 rTmp2 _
    rw [h]
    have ha : a8.get rAdr2 = encode w (sqBase + a.val) := get_of_regVal a8 rAdr2 _ p8Adr2 hqw
    have hne : encode w (sqBase + a.val) ≠ encode w (sumBase + a.val) :=
      encode_ne hqw hsw (addr_ne_of_disj hval hval hreg_sq.symm)
    rw [ha, p8mem, p6other _ hne, hSqMem a]
    exact encode_exact _ _ (by omega)
  have p9Adr : regVal a9 rAdr = cntBase + a.val := by
    have h : regVal a9 rAdr = regVal a8 rAdr := at_put_other a8 rTmp2 rAdr _ (by decide)
    rw [h, p8Adr]
  have p9Tmp : regVal a9 rTmp = c a * c a := by
    have h : regVal a9 rTmp = regVal a8 rTmp := at_put_other a8 rTmp2 rTmp _ (by decide)
    rw [h, p8Tmp]
  -- a10: square sum += square
  have p10Tmp2 : regVal a10 rTmp2 = sqs a + c a * c a := by
    have h : regVal a10 rTmp2 = (Bin.add.eval (a9.get rTmp2) (a9.get rTmp)).val := at_put_same a9 rTmp2 _
    rw [h]
    show (CleanRAMArithmetic.add (a9.get rTmp2) (a9.get rTmp)).val = _
    have hfit : (a9.get rTmp2).val + (a9.get rTmp).val < 2 ^ w := by
      change regVal a9 rTmp2 + regVal a9 rTmp < 2 ^ w
      rw [p9Tmp2, p9Tmp]; exact hqs
    rw [add_exact _ _ hfit]
    change regVal a9 rTmp2 + regVal a9 rTmp = _
    rw [p9Tmp2, p9Tmp]
  -- a11: store the new square sum
  have p10Adr2 : regVal a10 rAdr2 = sqBase + a.val := by
    have h : regVal a10 rAdr2 = regVal a9 rAdr2 := at_put_other a9 rTmp2 rAdr2 _ (by decide)
    have h2 : regVal a9 rAdr2 = regVal a8 rAdr2 := at_put_other a8 rTmp2 rAdr2 _ (by decide)
    rw [h, h2, p8Adr2]
  have p11mem : a11.mem (encode w (sqBase + a.val)) = encode w (sqs a + c a * c a) := by
    have ha : a10.get rAdr2 = encode w (sqBase + a.val) := get_of_regVal a10 rAdr2 _ p10Adr2 hqw
    have hv : a10.get rTmp2 = encode w (sqs a + c a * c a) := get_of_regVal a10 rTmp2 _ p10Tmp2 (by omega)
    show (a10.write (a10.get rAdr2) (a10.get rTmp2)).mem (encode w (sqBase + a.val)) = _
    rw [ha, mem_write_same, hv]
  have p11other : ∀ x : Word w, x ≠ encode w (sqBase + a.val) → a11.mem x = a6.mem x := by
    intro x hx
    have ha : a10.get rAdr2 = encode w (sqBase + a.val) := get_of_regVal a10 rAdr2 _ p10Adr2 hqw
    have h : a11.mem x = (a10.write (a10.get rAdr2) (a10.get rTmp2)).mem x := rfl
    rw [h, ha, mem_write_other _ _ _ _ hx]
    have h10 : a10.mem = a6.mem := p8mem
    rw [h10]
  have p11Tmp : regVal a11 rTmp = c a * c a := by
    have h : regVal a11 rTmp = regVal a10 rTmp := rfl
    have h10 : regVal a10 rTmp = regVal a9 rTmp := at_put_other a9 rTmp2 rTmp _ (by decide)
    rw [h, h10, p9Tmp]
  have p11One : regVal a11 rOne = 1 := by
    have h11 : regVal a11 rOne = regVal a10 rOne := rfl
    have h10 : regVal a10 rOne = regVal a9 rOne := at_put_other a9 rTmp2 rOne _ (by decide)
    have h9 : regVal a9 rOne = regVal a8 rOne := at_put_other a8 rTmp2 rOne _ (by decide)
    rw [h11, h10, h9, p8One]
  -- a12: load zero
  have p12Tmp : regVal a12 rTmp = 0 := by
    show (encode w 0).val = 0
    exact encode_exact _ _ (by positivity)
  have p12Adr : regVal a12 rAdr = cntBase + a.val := by
    have h : regVal a12 rAdr = regVal a11 rAdr := at_put_other a11 rTmp rAdr _ (by decide)
    have h11 : regVal a11 rAdr = regVal a10 rAdr := rfl
    have h10 : regVal a10 rAdr = regVal a9 rAdr := at_put_other a9 rTmp2 rAdr _ (by decide)
    rw [h, h11, h10, p9Adr]
  have p12One : regVal a12 rOne = 1 := by
    have h : regVal a12 rOne = regVal a11 rOne := at_put_other a11 rTmp rOne _ (by decide)
    rw [h, p11One]
  -- a13: store zero in the counter
  have p13mem : a13.mem (encode w (cntBase + a.val)) = encode w 0 := by
    have ha : a12.get rAdr = encode w (cntBase + a.val) := get_of_regVal a12 rAdr _ p12Adr hcw
    have hv : a12.get rTmp = encode w 0 := get_of_regVal a12 rTmp _ p12Tmp (by positivity)
    show (a12.write (a12.get rAdr) (a12.get rTmp)).mem (encode w (cntBase + a.val)) = _
    rw [ha, mem_write_same, hv]
  have p13other : ∀ x : Word w, x ≠ encode w (cntBase + a.val) → a13.mem x = a11.mem x := by
    intro x hx
    have ha : a12.get rAdr = encode w (cntBase + a.val) := get_of_regVal a12 rAdr _ p12Adr hcw
    have h : a13.mem x = (a12.write (a12.get rAdr) (a12.get rTmp)).mem x := rfl
    have hmem : a12.mem = a11.mem := rfl
    rw [h, ha, mem_write_other _ _ _ _ hx, hmem]
  have p13A2 : regVal a13 rA2 = a.val := by
    have h13 : regVal a13 rA2 = regVal a12 rA2 := rfl
    have h12 : regVal a12 rA2 = regVal a11 rA2 := at_put_other a11 rTmp rA2 _ (by decide)
    have h11 : regVal a11 rA2 = regVal a10 rA2 := rfl
    have h10 : regVal a10 rA2 = regVal a9 rA2 := at_put_other a9 rTmp2 rA2 _ (by decide)
    have h9 : regVal a9 rA2 = regVal a8 rA2 := at_put_other a8 rTmp2 rA2 _ (by decide)
    rw [h13, h12, h11, h10, h9, p8A2]
  have p13One : regVal a13 rOne = 1 := by
    have h : regVal a13 rOne = regVal a12 rOne := rfl
    rw [h, p12One]
  refine ⟨a13, hbody, p13A2, ?_, ?_, ?_, p13One⟩
  · intro b
    have hb4 : b.val < 4 := b.isLt
    by_cases hb : b = a
    · subst hb
      rw [p13mem, Function.update_self]
    · have hbv : b ≠ a := hb
      have h1 : encode w (cntBase + b.val) ≠ encode w (cntBase + a.val) :=
        encode_ne (hltC b) (hltC a) (hneC hbv)
      have h2 : encode w (cntBase + b.val) ≠ encode w (sqBase + a.val) :=
        encode_ne (hltC b) (hltQ a) (hneCQ b a)
      have h3 : encode w (cntBase + b.val) ≠ encode w (sumBase + a.val) :=
        encode_ne (hltC b) (hltS a) (hneCS b a)
      rw [p13other _ h1, p11other _ h2, p6other _ h3, hC b, Function.update_of_ne hb]
  · constructor
    · intro b
      have hb4 : b.val < 4 := b.isLt
      by_cases hb : b = a
      · subst hb
        have h1 : encode w (sumBase + b.val) ≠ encode w (cntBase + b.val) :=
          encode_ne (hltS b) (hltC b) (hneSC b b)
        have h2 : encode w (sumBase + b.val) ≠ encode w (sqBase + b.val) :=
          encode_ne (hltS b) (hltQ b) (hneSQ b b)
        rw [p13other _ h1, p11other _ h2, p6mem, Function.update_self]
      · have hbv : b ≠ a := hb
        have h1 : encode w (sumBase + b.val) ≠ encode w (cntBase + a.val) :=
          encode_ne (hltS b) (hltC a) (hneSC b a)
        have h2 : encode w (sumBase + b.val) ≠ encode w (sqBase + a.val) :=
          encode_ne (hltS b) (hltQ a) (hneSQ b a)
        have h3 : encode w (sumBase + b.val) ≠ encode w (sumBase + a.val) :=
          encode_ne (hltS b) (hltS a) (hneS hbv)
        rw [p13other _ h1, p11other _ h2, p6other _ h3, hSumMem b, Function.update_of_ne hb]
    · intro b
      have hb4 : b.val < 4 := b.isLt
      by_cases hb : b = a
      · subst hb
        have h1 : encode w (sqBase + b.val) ≠ encode w (cntBase + b.val) :=
          encode_ne (hltQ b) (hltC b) (hneQC b b)
        rw [p13other _ h1, p11mem, Function.update_self, pow_two]
      · have hbv : b ≠ a := hb
        have h1 : encode w (sqBase + b.val) ≠ encode w (cntBase + a.val) :=
          encode_ne (hltQ b) (hltC a) (hneQC b a)
        have h2 : encode w (sqBase + b.val) ≠ encode w (sqBase + a.val) :=
          encode_ne (hltQ b) (hltQ a) (hneQ hbv)
        have h3 : encode w (sqBase + b.val) ≠ encode w (sumBase + a.val) :=
          encode_ne (hltQ b) (hltS a) (hneQS b a)
        rw [p13other _ h1, p11other _ h2, p6other _ h3, hSqMem b, Function.update_of_ne hb]
  · intro x h1 h2 h3
    rw [p13other _ h1, p11other _ h3, p6other _ h2]

/-! ## 7. Register preservation -/

theorem afterBody_preserves {r : Reg} (h1 : r ≠ rA2) (h2 : r ≠ rAdr) (h3 : r ≠ rTmp)
    (h4 : r ≠ rAdr2) (h5 : r ≠ rTmp2) : preserves r afterBody := by
  apply preserves_block
  intro i hi
  simp only [afterStep, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | trivial

theorem afterCode_preserves {r : Reg} (h1 : r ≠ rA2) (h2 : r ≠ rAdr) (h3 : r ≠ rTmp)
    (h4 : r ≠ rAdr2) (h5 : r ≠ rTmp2) : preserves r afterCode :=
  afterBody_preserves h1 h2 h3 h4 h5

theorem innerBody_preserves {r : Reg} (h1 : r ≠ rA) (h2 : r ≠ rAdr) (h3 : r ≠ rTmp)
    (h4 : r ≠ rPtr) (h5 : r ≠ rJ) : preserves r innerBody := by
  apply preserves_block
  intro i hi
  simp only [innerStep, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | trivial

theorem innerCode_preserves {r : Reg} (h1 : r ≠ rA) (h2 : r ≠ rAdr) (h3 : r ≠ rTmp)
    (h4 : r ≠ rPtr) (h5 : r ≠ rJ) : preserves r innerCode :=
  innerBody_preserves h1 h2 h3 h4 h5

theorem regVal_of_preserves {w : ℕ} {c : Code} {s t : State w} {k : ℕ} {r : Reg}
    (h : Runs c s t k) (hp : preserves r c) : regVal t r = regVal s r :=
  congrArg Fin.val (run_frame h hp)

/-! ## 8. Accumulation loop over the four letters -/

set_option maxHeartbeats 800000 in
theorem afterCode_runs {w : ℕ} (s : State w) (cntBase sumBase sqBase : ℕ)
    (sums sqs c : DNA → ℕ)
    (hA2 : regVal s rA2 = 4)
    (hCntR : regVal s rCnt = cntBase) (hSumB : regVal s rSumBase = sumBase)
    (hSqB : regVal s rSqBase = sqBase) (hOne : regVal s rOne = 1)
    (hC : CntMem s cntBase c) (hAcc : AccMem s sumBase sqBase sums sqs)
    (hreg : Regions3 cntBase sumBase sqBase)
    (hcb : cntBase + 4 ≤ 2 ^ w) (hsb : sumBase + 4 ≤ 2 ^ w) (hqb : sqBase + 4 ≤ 2 ^ w)
    (hcB : ∀ b : DNA, c b < 2 ^ w) (hcsB : ∀ b : DNA, sums b + c b < 2 ^ w)
    (hcqB : ∀ b : DNA, c b * c b < 2 ^ w) (hqsB : ∀ b : DNA, sqs b + (c b) ^ 2 < 2 ^ w) :
    ∃ t, Runs afterCode s t 121 ∧ regVal t rA2 = 0 ∧
      CntMem t cntBase (fun _ => 0) ∧
      AccMem t sumBase sqBase (fun b => sums b + c b) (fun b => sqs b + (c b) ^ 2) ∧
      regVal t rOne = 1 ∧
      (∀ x : Word w, (∀ b : DNA, x ≠ encode w (cntBase + b.val)) →
        (∀ b : DNA, x ≠ encode w (sumBase + b.val)) →
        (∀ b : DNA, x ≠ encode w (sqBase + b.val)) → t.mem x = s.mem x) ∧
      (∀ r : Reg, r ∉ [rA2, rAdr, rTmp, rAdr2, rTmp2] → regVal t r = regVal s r) := by
  have hltC : ∀ b : DNA, cntBase + b.val < 2 ^ w :=
    fun b => lt_of_lt_of_le (Nat.add_lt_add_left b.isLt _) hcb
  have hltS : ∀ b : DNA, sumBase + b.val < 2 ^ w :=
    fun b => lt_of_lt_of_le (Nat.add_lt_add_left b.isLt _) hsb
  have hltQ : ∀ b : DNA, sqBase + b.val < 2 ^ w :=
    fun b => lt_of_lt_of_le (Nat.add_lt_add_left b.isLt _) hqb
  have hA2_3 : regVal s rA2 = (3 : DNA).val + 1 := hA2.trans (by decide)
  obtain ⟨t1, hb1, hA2_1, hC1, hAcc1, hFrame1, hOne1⟩ :=
    afterBody_runs s (3 : DNA) cntBase sumBase sqBase sums sqs c
      hA2_3 hCntR hSumB hSqB hOne hC hAcc hreg (hltC 3) (hltS 3) (hltQ 3)
      hcb hsb hqb (hcB 3) (hcsB 3) (hcqB 3) (by rw [← pow_two]; exact hqsB 3)
  have hpCnt1 : regVal t1 rCnt = cntBase :=
    (regVal_of_preserves hb1 (afterBody_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hCntR
  have hpSum1 : regVal t1 rSumBase = sumBase :=
    (regVal_of_preserves hb1 (afterBody_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hSumB
  have hpSq1 : regVal t1 rSqBase = sqBase :=
    (regVal_of_preserves hb1 (afterBody_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hSqB
  have hs2 : (Function.update sums (3 : DNA) (sums 3 + c 3)) (2 : DNA) = sums 2 :=
    Function.update_of_ne (by decide) _ _
  have hsqs2 : (Function.update sqs (3 : DNA) (sqs 3 + (c 3) ^ 2)) (2 : DNA) = sqs 2 :=
    Function.update_of_ne (by decide) _ _
  have hc2 : (Function.update c (3 : DNA) 0) (2 : DNA) = c 2 :=
    Function.update_of_ne (by decide) _ _
  have hA2_2 : regVal t1 rA2 = (2 : DNA).val + 1 := hA2_1.trans (by decide)
  obtain ⟨t2, hb2, hA2_2', hC2, hAcc2, hFrame2, hOne2⟩ :=
    afterBody_runs t1 (2 : DNA) cntBase sumBase sqBase _ _ _
      hA2_2 hpCnt1 hpSum1 hpSq1 hOne1 hC1 hAcc1 hreg (hltC 2) (hltS 2) (hltQ 2)
      hcb hsb hqb (by rw [hc2]; exact hcB 2) (by rw [hs2, hc2]; exact hcsB 2)
      (by rw [hc2]; exact hcqB 2) (by rw [hsqs2, hc2, ← pow_two]; exact hqsB 2)
  have hpCnt2 : regVal t2 rCnt = cntBase :=
    (regVal_of_preserves hb2 (afterBody_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hpCnt1
  have hpSum2 : regVal t2 rSumBase = sumBase :=
    (regVal_of_preserves hb2 (afterBody_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hpSum1
  have hpSq2 : regVal t2 rSqBase = sqBase :=
    (regVal_of_preserves hb2 (afterBody_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hpSq1
  have hs3 : (Function.update (Function.update sums (3 : DNA) (sums 3 + c 3)) (2 : DNA)
      ((Function.update sums (3 : DNA) (sums 3 + c 3)) 2 + (Function.update c (3 : DNA) 0) 2)) (1 : DNA)
      = sums 1 := by
    rw [Function.update_of_ne (show (1 : DNA) ≠ 2 by decide),
      Function.update_of_ne (show (1 : DNA) ≠ 3 by decide)]
  have hsqs3 : (Function.update (Function.update sqs (3 : DNA) (sqs 3 + (c 3) ^ 2)) (2 : DNA)
      ((Function.update sqs (3 : DNA) (sqs 3 + (c 3) ^ 2)) 2 + ((Function.update c (3 : DNA) 0) 2) ^ 2)) (1 : DNA)
      = sqs 1 := by
    rw [Function.update_of_ne (show (1 : DNA) ≠ 2 by decide),
      Function.update_of_ne (show (1 : DNA) ≠ 3 by decide)]
  have hc3 : (Function.update (Function.update c (3 : DNA) 0) (2 : DNA) 0) (1 : DNA) = c 1 := by
    rw [Function.update_of_ne (show (1 : DNA) ≠ 2 by decide),
      Function.update_of_ne (show (1 : DNA) ≠ 3 by decide)]
  have hA2_1' : regVal t2 rA2 = (1 : DNA).val + 1 := hA2_2'.trans (by decide)
  obtain ⟨t3, hb3, hA2_3', hC3, hAcc3, hFrame3, hOne3⟩ :=
    afterBody_runs t2 (1 : DNA) cntBase sumBase sqBase _ _ _
      hA2_1' hpCnt2 hpSum2 hpSq2 hOne2 hC2 hAcc2 hreg (hltC 1) (hltS 1) (hltQ 1)
      hcb hsb hqb (by rw [hc3]; exact hcB 1) (by rw [hs3, hc3]; exact hcsB 1)
      (by rw [hc3]; exact hcqB 1) (by rw [hsqs3, hc3, ← pow_two]; exact hqsB 1)
  have hpCnt3 : regVal t3 rCnt = cntBase :=
    (regVal_of_preserves hb3 (afterBody_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hpCnt2
  have hpSum3 : regVal t3 rSumBase = sumBase :=
    (regVal_of_preserves hb3 (afterBody_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hpSum2
  have hpSq3 : regVal t3 rSqBase = sqBase :=
    (regVal_of_preserves hb3 (afterBody_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hpSq2
  have hs4 : ∀ (f : DNA → ℕ) (x y z : DNA → ℕ), True := fun _ _ _ _ => trivial
  have hA2_0' : regVal t3 rA2 = (0 : DNA).val + 1 := hA2_3'.trans (by decide)
  obtain ⟨t4, hb4, hA2_4, hC4, hAcc4, hFrame4, hOne4⟩ :=
    afterBody_runs t3 (0 : DNA) cntBase sumBase sqBase _ _ _
      hA2_0' hpCnt3 hpSum3 hpSq3 hOne3 hC3 hAcc3 hreg (hltC 0) (hltS 0) (hltQ 0)
      hcb hsb hqb
      (by
        rw [Function.update_of_ne (show (0 : DNA) ≠ 1 by decide),
          Function.update_of_ne (show (0 : DNA) ≠ 2 by decide),
          Function.update_of_ne (show (0 : DNA) ≠ 3 by decide)]
        exact hcB 0)
      (by
        simp only [Function.update_of_ne (show (0 : DNA) ≠ 1 by decide),
          Function.update_of_ne (show (0 : DNA) ≠ 2 by decide),
          Function.update_of_ne (show (0 : DNA) ≠ 3 by decide)]
        exact hcsB 0)
      (by
        rw [Function.update_of_ne (show (0 : DNA) ≠ 1 by decide),
          Function.update_of_ne (show (0 : DNA) ≠ 2 by decide),
          Function.update_of_ne (show (0 : DNA) ≠ 3 by decide)]
        exact hcqB 0)
      (by
        simp only [Function.update_of_ne (show (0 : DNA) ≠ 1 by decide),
          Function.update_of_ne (show (0 : DNA) ≠ 2 by decide),
          Function.update_of_ne (show (0 : DNA) ≠ 3 by decide)]
        rw [← pow_two]
        exact hqsB 0)
  have hne1 : (s.get rA2).val ≠ 0 := by
    intro hh
    have h0 : regVal s rA2 = 0 := hh
    rw [hA2] at h0
    exact absurd h0 (by decide)
  have hne2 : (t1.get rA2).val ≠ 0 := by
    intro hh
    have h0 : regVal t1 rA2 = 0 := hh
    rw [hA2_1] at h0
    exact absurd h0 (by decide)
  have hne3 : (t2.get rA2).val ≠ 0 := by
    intro hh
    have h0 : regVal t2 rA2 = 0 := hh
    rw [hA2_2'] at h0
    exact absurd h0 (by decide)
  have hne4 : (t3.get rA2).val ≠ 0 := by
    intro hh
    have h0 : regVal t3 rA2 = 0 := hh
    rw [hA2_3'] at h0
    exact absurd h0 (by decide)
  have hdone : (t4.get rA2).val = 0 := hA2_4.trans (by decide)
  have hm0 : Runs afterCode s t4
      (1 + (2 * afterStep.length + 1) + (1 + (2 * afterStep.length + 1) +
        (1 + (2 * afterStep.length + 1) + (1 + (2 * afterStep.length + 1) + 1)))) :=
    Runs.more hne1 hb1 (Runs.more hne2 hb2 (Runs.more hne3 hb3
      (Runs.more hne4 hb4 (Runs.done hdone))))
  have hm : Runs afterCode s t4 121 := by
    have hcost : (1 + (2 * afterStep.length + 1) + (1 + (2 * afterStep.length + 1) +
        (1 + (2 * afterStep.length + 1) + (1 + (2 * afterStep.length + 1) + 1)))) = 121 := by
      rw [afterStep_length]
    rwa [hcost] at hm0
  have hfin_cases : ∀ b : DNA, b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by
    intro b
    have hv : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by
      have := b.isLt; omega
    rcases hv with h | h | h | h
    · exact Or.inl (Fin.ext (by simp [h]))
    · exact Or.inr (Or.inl (Fin.ext (by simp [h])))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp [h]))))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext (by simp [h]))))
  refine ⟨t4, hm, hA2_4.trans (by decide), ?_, ?_, hOne4, ?_, ?_⟩
  · intro b
    rw [hC4 b]
    congr 1
    rcases hfin_cases b with rfl | rfl | rfl | rfl
    · simp only [Function.update_self]
    · simp only [Function.update_of_ne (show (1 : DNA) ≠ 0 by decide), Function.update_self]
    · simp only [Function.update_of_ne (show (2 : DNA) ≠ 0 by decide),
        Function.update_of_ne (show (2 : DNA) ≠ 1 by decide), Function.update_self]
    · simp only [Function.update_of_ne (show (3 : DNA) ≠ 0 by decide),
        Function.update_of_ne (show (3 : DNA) ≠ 1 by decide),
        Function.update_of_ne (show (3 : DNA) ≠ 2 by decide), Function.update_self]
  · constructor
    · intro b
      rw [hAcc4.1 b]
      congr 1
      rcases hfin_cases b with rfl | rfl | rfl | rfl
      · simp only [Function.update_self,
          Function.update_of_ne (show (0 : DNA) ≠ 1 by decide),
          Function.update_of_ne (show (0 : DNA) ≠ 2 by decide),
          Function.update_of_ne (show (0 : DNA) ≠ 3 by decide)]
      · simp only [Function.update_of_ne (show (1 : DNA) ≠ 0 by decide), Function.update_self,
          Function.update_of_ne (show (1 : DNA) ≠ 2 by decide),
          Function.update_of_ne (show (1 : DNA) ≠ 3 by decide)]
      · simp only [Function.update_of_ne (show (2 : DNA) ≠ 0 by decide),
          Function.update_of_ne (show (2 : DNA) ≠ 1 by decide), Function.update_self,
          Function.update_of_ne (show (2 : DNA) ≠ 3 by decide)]
      · simp only [Function.update_of_ne (show (3 : DNA) ≠ 0 by decide),
          Function.update_of_ne (show (3 : DNA) ≠ 1 by decide),
          Function.update_of_ne (show (3 : DNA) ≠ 2 by decide), Function.update_self]
    · intro b
      rw [hAcc4.2 b]
      congr 1
      rcases hfin_cases b with rfl | rfl | rfl | rfl
      · simp only [Function.update_self,
          Function.update_of_ne (show (0 : DNA) ≠ 1 by decide),
          Function.update_of_ne (show (0 : DNA) ≠ 2 by decide),
          Function.update_of_ne (show (0 : DNA) ≠ 3 by decide)]
      · simp only [Function.update_of_ne (show (1 : DNA) ≠ 0 by decide), Function.update_self,
          Function.update_of_ne (show (1 : DNA) ≠ 2 by decide),
          Function.update_of_ne (show (1 : DNA) ≠ 3 by decide)]
      · simp only [Function.update_of_ne (show (2 : DNA) ≠ 0 by decide),
          Function.update_of_ne (show (2 : DNA) ≠ 1 by decide), Function.update_self,
          Function.update_of_ne (show (2 : DNA) ≠ 3 by decide)]
      · simp only [Function.update_of_ne (show (3 : DNA) ≠ 0 by decide),
          Function.update_of_ne (show (3 : DNA) ≠ 1 by decide),
          Function.update_of_ne (show (3 : DNA) ≠ 2 by decide), Function.update_self]
  · intro x hc hs hq
    rw [hFrame4 x (hc 0) (hs 0) (hq 0), hFrame3 x (hc 1) (hs 1) (hq 1),
      hFrame2 x (hc 2) (hs 2) (hq 2), hFrame1 x (hc 3) (hs 3) (hq 3)]
  · intro r hr
    have hp : preserves r afterCode :=
      afterCode_preserves
        (fun h => hr (by rw [h]; simp)) (fun h => hr (by rw [h]; simp))
        (fun h => hr (by rw [h]; simp)) (fun h => hr (by rw [h]; simp))
        (fun h => hr (by rw [h]; simp))
    exact regVal_of_preserves hm hp


/-! ## 9. Count bounds, setup, and read-region framing -/

theorem readCount_le {L : ℕ} (Y : DNARead L) (a : DNA) : readCount Y a ≤ L := by
  have h := prefixCount_le Y L a
  rw [prefixCount_eq] at h
  exact h

theorem sumL_le {L : ℕ} (rs : List (DNARead L)) (a : DNA) :
    sumL rs a ≤ rs.length * L := by
  induction rs with
  | nil => simp [sumL]
  | cons Y rs ih =>
      rw [sumL_cons]
      have h1 := readCount_le Y a
      have h2 := ih
      rw [List.length_cons, Nat.add_mul, one_mul]
      omega

theorem sqL_le {L : ℕ} (rs : List (DNARead L)) (a : DNA) :
    sqL rs a ≤ rs.length * (L * L) := by
  induction rs with
  | nil => simp [sqL]
  | cons Y rs ih =>
      rw [sqL_cons]
      have h1 : (readCount Y a) ^ 2 ≤ L * L := by
        rw [pow_two (readCount Y a)]
        exact Nat.mul_le_mul (readCount_le Y a) (readCount_le Y a)
      have h2 := ih
      rw [List.length_cons, Nat.add_mul, one_mul]
      omega

theorem ReadsMem_frame {w L : ℕ} {s t : State w} {cb sb qb : ℕ}
    (hframe : ∀ x : Word w, (∀ b : DNA, x ≠ encode w (cb + b.val)) →
      (∀ b : DNA, x ≠ encode w (sb + b.val)) →
      (∀ b : DNA, x ≠ encode w (qb + b.val)) → t.mem x = s.mem x)
    (hcb : ∀ b : DNA, cb + b.val < 2 ^ w) (hsb : ∀ b : DNA, sb + b.val < 2 ^ w)
    (hqb : ∀ b : DNA, qb + b.val < 2 ^ w) (hsbge : cb ≤ sb) (hqbge : cb ≤ qb) :
    ∀ {rs : List (DNARead L)} {start : ℕ}, start + rs.length * L ≤ cb →
      start + rs.length * L < 2 ^ w → ReadsMem s start rs → ReadsMem t start rs
  | [], _, _, _, _ => trivial
  | Y :: rs, start, hle, hlt, hRead => by
      obtain ⟨hY, hRest⟩ := hRead
      have hlen : (Y :: rs).length * L = L + rs.length * L := by
        simp only [List.length_cons, Nat.add_mul, one_mul]
        ring
      refine ⟨?_, ?_⟩
      · intro j
        have hjlt : start + j.val < 2 ^ w := by
          rw [hlen] at hlt
          have := j.isLt
          omega
        have h1 : ∀ b : DNA, encode w (start + j.val) ≠ encode w (cb + b.val) := by
          intro b
          apply encode_ne hjlt (hcb b)
          rw [hlen] at hle
          have := j.isLt
          have := b.isLt
          omega
        have h2 : ∀ b : DNA, encode w (start + j.val) ≠ encode w (sb + b.val) := by
          intro b
          apply encode_ne hjlt (hsb b)
          rw [hlen] at hle
          have := j.isLt
          have := b.isLt
          omega
        have h3 : ∀ b : DNA, encode w (start + j.val) ≠ encode w (qb + b.val) := by
          intro b
          apply encode_ne hjlt (hqb b)
          rw [hlen] at hle
          have := j.isLt
          have := b.isLt
          omega
        rw [hframe _ h1 h2 h3]
        exact hY j
      · apply ReadsMem_frame hframe hcb hsb hqb hsbge hqbge (rs := rs) (start := start + L)
        · rw [hlen] at hle
          omega
        · rw [hlen] at hlt
          omega
        · exact hRest

theorem setup_runs {w : ℕ} (s : State w) (n L rb cb sb qb : ℕ)
    (hN : regVal s rN = n) (hLr : regVal s rL = L) (hBase : regVal s rBase = rb)
    (hCntR : regVal s rCnt = cb) (hSumB : regVal s rSumBase = sb)
    (hSqB : regVal s rSqBase = qb) (hw1 : 1 < 2 ^ w) :
    ∃ t, Runs setupCode s t 11 ∧
      regVal t rI = n ∧ regVal t rJ = L ∧ regVal t rPtr = rb ∧ regVal t rOne = 1 ∧
      regVal t rCnt = cb ∧ regVal t rSumBase = sb ∧ regVal t rSqBase = qb ∧
      regVal t rL = L ∧ regVal t rN = n ∧ regVal t rBase = rb ∧ t.mem = s.mem := by
  have hlen : setupInit.length = 5 := rfl
  let a0 := (Instr.mov rI rN).exec s
  let a1 := (Instr.mov rJ rL).exec a0
  let a2 := (Instr.mov rPtr rBase).exec a1
  let a3 := (Instr.imm rOne 1).exec a2
  let a4 := (Instr.imm rTmp 0).exec a3
  have hbody : Runs setupCode s a4 11 := by
    have h := block_runs setupInit s
    have he : execBlock setupInit s = a4 := rfl
    rw [he, hlen] at h
    exact h
  have p0I : regVal a0 rI = n := by
    have h : regVal a0 rI = (s.get rN).val := at_put_same s rI _
    rw [h]; exact hN
  have p0Cnt : regVal a0 rCnt = cb := by
    simpa [a0, Instr.exec, at_put_other] using hCntR
  have p0SumB : regVal a0 rSumBase = sb := by
    simpa [a0, Instr.exec, at_put_other] using hSumB
  have p0SqB : regVal a0 rSqBase = qb := by
    simpa [a0, Instr.exec, at_put_other] using hSqB
  have p0L : regVal a0 rL = L := by
    simpa [a0, Instr.exec, at_put_other] using hLr
  have p0N : regVal a0 rN = n := by
    simpa [a0, Instr.exec, at_put_other] using hN
  have p0Base : regVal a0 rBase = rb := by
    simpa [a0, Instr.exec, at_put_other] using hBase
  have p1J : regVal a1 rJ = L := by
    have h : regVal a1 rJ = (a0.get rL).val := at_put_same a0 rJ _
    rw [h]
    exact p0L
  have p1I : regVal a1 rI = n := by
    simpa [a1, Instr.exec, at_put_other] using p0I
  have p1Cnt : regVal a1 rCnt = cb := by
    simpa [a1, Instr.exec, at_put_other] using p0Cnt
  have p1SumB : regVal a1 rSumBase = sb := by
    simpa [a1, Instr.exec, at_put_other] using p0SumB
  have p1SqB : regVal a1 rSqBase = qb := by
    simpa [a1, Instr.exec, at_put_other] using p0SqB
  have p1L : regVal a1 rL = L := by
    simpa [a1, Instr.exec, at_put_other] using p0L
  have p1N : regVal a1 rN = n := by
    simpa [a1, Instr.exec, at_put_other] using p0N
  have p1Base : regVal a1 rBase = rb := by
    simpa [a1, Instr.exec, at_put_other] using p0Base
  have p2Ptr : regVal a2 rPtr = rb := by
    have h : regVal a2 rPtr = (a1.get rBase).val := at_put_same a1 rPtr _
    rw [h]
    exact p1Base
  have p2I : regVal a2 rI = n := by
    simpa [a2, Instr.exec, at_put_other] using p1I
  have p2J : regVal a2 rJ = L := by
    simpa [a2, Instr.exec, at_put_other] using p1J
  have p2Cnt : regVal a2 rCnt = cb := by
    simpa [a2, Instr.exec, at_put_other] using p1Cnt
  have p2SumB : regVal a2 rSumBase = sb := by
    simpa [a2, Instr.exec, at_put_other] using p1SumB
  have p2SqB : regVal a2 rSqBase = qb := by
    simpa [a2, Instr.exec, at_put_other] using p1SqB
  have p2L : regVal a2 rL = L := by
    simpa [a2, Instr.exec, at_put_other] using p1L
  have p2N : regVal a2 rN = n := by
    simpa [a2, Instr.exec, at_put_other] using p1N
  have p2Base : regVal a2 rBase = rb := by
    simpa [a2, Instr.exec, at_put_other] using p1Base
  have p3One : regVal a3 rOne = 1 := by
    have h : regVal a3 rOne = (encode w 1).val := at_put_same a2 rOne _
    rw [h]
    exact encode_exact w 1 hw1
  have p3I : regVal a3 rI = n := by
    simpa [a3, Instr.exec, at_put_other] using p2I
  have p3J : regVal a3 rJ = L := by
    simpa [a3, Instr.exec, at_put_other] using p2J
  have p3Ptr : regVal a3 rPtr = rb := by
    simpa [a3, Instr.exec, at_put_other] using p2Ptr
  have p3Cnt : regVal a3 rCnt = cb := by
    simpa [a3, Instr.exec, at_put_other] using p2Cnt
  have p3SumB : regVal a3 rSumBase = sb := by
    simpa [a3, Instr.exec, at_put_other] using p2SumB
  have p3SqB : regVal a3 rSqBase = qb := by
    simpa [a3, Instr.exec, at_put_other] using p2SqB
  have p3L : regVal a3 rL = L := by
    simpa [a3, Instr.exec, at_put_other] using p2L
  have p3N : regVal a3 rN = n := by
    simpa [a3, Instr.exec, at_put_other] using p2N
  have p3Base : regVal a3 rBase = rb := by
    simpa [a3, Instr.exec, at_put_other] using p2Base
  have fI : regVal a4 rI = n := by
    simpa [a4, Instr.exec, at_put_other] using p3I
  have fJ : regVal a4 rJ = L := by
    simpa [a4, Instr.exec, at_put_other] using p3J
  have fPtr : regVal a4 rPtr = rb := by
    simpa [a4, Instr.exec, at_put_other] using p3Ptr
  have fOne : regVal a4 rOne = 1 := by
    simpa [a4, Instr.exec, at_put_other] using p3One
  have fCnt : regVal a4 rCnt = cb := by
    simpa [a4, Instr.exec, at_put_other] using p3Cnt
  have fSumB : regVal a4 rSumBase = sb := by
    simpa [a4, Instr.exec, at_put_other] using p3SumB
  have fSqB : regVal a4 rSqBase = qb := by
    simpa [a4, Instr.exec, at_put_other] using p3SqB
  have fL : regVal a4 rL = L := by
    simpa [a4, Instr.exec, at_put_other] using p3L
  have fN : regVal a4 rN = n := by
    simpa [a4, Instr.exec, at_put_other] using p3N
  have fBase : regVal a4 rBase = rb := by
    simpa [a4, Instr.exec, at_put_other] using p3Base
  have fmem : a4.mem = s.mem := rfl
  exact ⟨a4, hbody, fI, fJ, fPtr, fOne, fCnt, fSumB, fSqB, fL, fN, fBase, fmem⟩

/-! ## 10. One read: count its letters and accumulate -/

set_option maxHeartbeats 800000 in
theorem outerBody_runs {w L : ℕ} (s : State w) (Y : DNARead L)
    (start cb sb qb i : ℕ) (sums sqs : DNA → ℕ)
    (hLw : L < 2 ^ w) (hstart : start + L < 2 ^ w) (hdisjRead : start + L ≤ cb)
    (hcb4 : cb + 4 ≤ 2 ^ w) (hsb4 : sb + 4 ≤ 2 ^ w) (hqb4 : qb + 4 ≤ 2 ^ w)
    (hCS : cb + 4 ≤ sb) (hCQ : cb + 4 ≤ qb) (hSQ : sb + 4 ≤ qb)
    (hLr : regVal s rL = L) (hPtr : regVal s rPtr = start) (hI : regVal s rI = i)
    (hCntR : regVal s rCnt = cb) (hSumB : regVal s rSumBase = sb)
    (hSqB : regVal s rSqBase = qb) (hOne : regVal s rOne = 1)
    (hCnt0 : CntMem s cb (fun _ => 0)) (hAcc : AccMem s sb qb sums sqs)
    (hRead : ∀ t : Fin L, s.mem (encode w (start + t.val)) = encode w (Y t).val)
    (hcsB : ∀ b : DNA, sums b + readCount Y b < 2 ^ w)
    (hqsB : ∀ b : DNA, sqs b + (readCount Y b) ^ 2 < 2 ^ w)
    (hc2 : L * L < 2 ^ w) (h4w : 4 < 2 ^ w) :
    ∃ t, Runs outerBody s t (16 * L + 135) ∧
      regVal t rI = i - 1 ∧ regVal t rPtr = start + L ∧
      AccMem t sb qb (fun b => sums b + readCount Y b) (fun b => sqs b + (readCount Y b) ^ 2) ∧
      CntMem t cb (fun _ => 0) ∧ regVal t rOne = 1 ∧
      regVal t rCnt = cb ∧ regVal t rSumBase = sb ∧ regVal t rSqBase = qb ∧
      regVal t rL = L ∧
      (∀ x : Word w, (∀ b : DNA, x ≠ encode w (cb + b.val)) →
        (∀ b : DNA, x ≠ encode w (sb + b.val)) →
        (∀ b : DNA, x ≠ encode w (qb + b.val)) → t.mem x = s.mem x) := by
  -- A: mov rJ rL
  let tA := execBlock [.mov rJ rL] s
  have hA : Runs (block [.mov rJ rL]) s tA 3 := block_runs [.mov rJ rL] s
  have hAJ : regVal tA rJ = L := by
    have h : regVal tA rJ = (s.get rL).val := at_put_same s rJ _
    rw [h]; exact hLr
  have hAPtr : regVal tA rPtr = start :=
    (at_put_other s rJ rPtr _ (by decide)).trans hPtr
  have hACnt : regVal tA rCnt = cb :=
    (at_put_other s rJ rCnt _ (by decide)).trans hCntR
  have hASumB : regVal tA rSumBase = sb :=
    (at_put_other s rJ rSumBase _ (by decide)).trans hSumB
  have hASqB : regVal tA rSqBase = qb :=
    (at_put_other s rJ rSqBase _ (by decide)).trans hSqB
  have hAOne : regVal tA rOne = 1 :=
    (at_put_other s rJ rOne _ (by decide)).trans hOne
  have hAI : regVal tA rI = i :=
    (at_put_other s rJ rI _ (by decide)).trans hI
  have hAL : regVal tA rL = L :=
    (at_put_other s rJ rL _ (by decide)).trans hLr
  have hAmem : tA.mem = s.mem := rfl
  -- B: inner loop
  obtain ⟨tB, hB, hBJ, hBPtr, hBCnt, hBCntR, hBOne, hBRead, hBAcc, hBFrame⟩ :=
    innerCode_runs tA Y start cb sb qb sums sqs hLw hstart hcb4 (Or.inl hdisjRead)
      hCS hCQ hsb4 hqb4 hAJ hAPtr hCnt0 hACnt hAOne hRead hAcc
  have hBSumB : regVal tB rSumBase = sb :=
    (regVal_of_preserves hB (innerCode_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hASumB
  have hBSqB : regVal tB rSqBase = qb :=
    (regVal_of_preserves hB (innerCode_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hASqB
  have hBL : regVal tB rL = L :=
    (regVal_of_preserves hB (innerCode_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hAL
  have hBI : regVal tB rI = i :=
    (regVal_of_preserves hB (innerCode_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hAI
  -- C: imm rA2 4
  let tC := execBlock [.imm rA2 4] tB
  have hC : Runs (block [.imm rA2 4]) tB tC 3 := block_runs [.imm rA2 4] tB
  have hCA2 : regVal tC rA2 = 4 := by
    have h : regVal tC rA2 = (encode w 4).val := at_put_same tB rA2 _
    rw [h]
    exact encode_exact w 4 h4w
  have hCCnt : regVal tC rCnt = cb :=
    (at_put_other tB rA2 rCnt _ (by decide)).trans hBCntR
  have hCSumB : regVal tC rSumBase = sb :=
    (at_put_other tB rA2 rSumBase _ (by decide)).trans hBSumB
  have hCSqB : regVal tC rSqBase = qb :=
    (at_put_other tB rA2 rSqBase _ (by decide)).trans hBSqB
  have hCOne : regVal tC rOne = 1 :=
    (at_put_other tB rA2 rOne _ (by decide)).trans hBOne
  have hCPtr : regVal tC rPtr = start + L :=
    (at_put_other tB rA2 rPtr _ (by decide)).trans hBPtr
  have hCI : regVal tC rI = i :=
    (at_put_other tB rA2 rI _ (by decide)).trans hBI
  have hCL : regVal tC rL = L :=
    (at_put_other tB rA2 rL _ (by decide)).trans hBL
  have hCmem : tC.mem = tB.mem := rfl
  -- D: accumulation loop
  obtain ⟨tD, hD, hDA2, hDCnt, hDAcc, hDOne, hDFrame, hDPres⟩ :=
    afterCode_runs tC cb sb qb sums sqs (readCount Y) hCA2 hCCnt hCSumB hCSqB hCOne
      hBCnt hBAcc ⟨Or.inl hCS, Or.inl hCQ, Or.inl hSQ⟩ hcb4 hsb4 hqb4
      (fun b => lt_of_le_of_lt (readCount_le Y b) hLw) hcsB
      (fun b => lt_of_le_of_lt (Nat.mul_le_mul (readCount_le Y b) (readCount_le Y b)) hc2)
      hqsB
  have hDPtr : regVal tD rPtr = start + L :=
    (hDPres rPtr (by decide)).trans hCPtr
  have hDCntR : regVal tD rCnt = cb :=
    (hDPres rCnt (by decide)).trans hCCnt
  have hDSumB : regVal tD rSumBase = sb :=
    (hDPres rSumBase (by decide)).trans hCSumB
  have hDSqB : regVal tD rSqBase = qb :=
    (hDPres rSqBase (by decide)).trans hCSqB
  have hDL : regVal tD rL = L :=
    (hDPres rL (by decide)).trans hCL
  have hDI : regVal tD rI = i :=
    (hDPres rI (by decide)).trans hCI
  -- E: sub rI
  let tE := execBlock [.bin .sub rI rI rOne] tD
  have hE : Runs (block [.bin .sub rI rI rOne]) tD tE 3 :=
    block_runs [.bin .sub rI rI rOne] tD
  have hEI : regVal tE rI = i - 1 := by
    have h : regVal tE rI = (Bin.sub.eval (tD.get rI) (tD.get rOne)).val :=
      at_put_same tD rI _
    rw [h]
    show (CleanRAMArithmetic.sub (tD.get rI) (tD.get rOne)).val = _
    rw [sub_exact]
    change regVal tD rI - regVal tD rOne = _
    rw [hDI, hDOne]
  have hEPtr : regVal tE rPtr = start + L :=
    (at_put_other tD rI rPtr _ (by decide)).trans hDPtr
  have hEOne : regVal tE rOne = 1 :=
    (at_put_other tD rI rOne _ (by decide)).trans hDOne
  have hECnt : regVal tE rCnt = cb :=
    (at_put_other tD rI rCnt _ (by decide)).trans hDCntR
  have hESumB : regVal tE rSumBase = sb :=
    (at_put_other tD rI rSumBase _ (by decide)).trans hDSumB
  have hESqB : regVal tE rSqBase = qb :=
    (at_put_other tD rI rSqBase _ (by decide)).trans hDSqB
  have hEL : regVal tE rL = L :=
    (at_put_other tD rI rL _ (by decide)).trans hDL
  have hEmem : tE.mem = tD.mem := rfl
  have hm0 : Runs outerBody s tE
      (1 + 3 + (1 + (16 * L + 1) + (1 + 3 + (1 + 121 + 3)))) :=
    Runs.seq hA (Runs.seq hB (Runs.seq hC (Runs.seq hD hE)))
  have hm : Runs outerBody s tE (16 * L + 135) := by
    have hcost : (1 + 3 + (1 + (16 * L + 1) + (1 + 3 + (1 + 121 + 3)))) = 16 * L + 135 := by ring
    rwa [hcost] at hm0
  refine ⟨tE, hm, hEI, hEPtr, hDAcc, hDCnt, hEOne, hECnt, hESumB, hESqB, hEL, ?_⟩
  intro x hc hs hq
  rw [hEmem, hDFrame x hc hs hq, hCmem, hBFrame x hc, hAmem]


/-! ## 11. The letter pass over all reads -/

set_option maxHeartbeats 1200000 in
theorem letterPass_runs {w L n : ℕ} (s : State w) (r : Fin n → DNARead L) (rb : ℕ)
    (hLw : L < 2 ^ w) (hlayout : rb + n * L + 12 ≤ 2 ^ w)
    (hfitS : n * L + L < 2 ^ w) (hfitQ : n * (L * L) + L * L < 2 ^ w)
    (hfit2 : L * L < 2 ^ w) (hw1 : 1 < 2 ^ w)
    (hN : regVal s rN = n) (hLr : regVal s rL = L) (hBase : regVal s rBase = rb)
    (hCntR : regVal s rCnt = rb + n * L) (hSumB : regVal s rSumBase = rb + n * L + 4)
    (hSqB : regVal s rSqBase = rb + n * L + 8)
    (hReads : ReadsFlat s rb r) (hCnt0 : CntMem s (rb + n * L) (fun _ => 0))
    (hAcc0 : AccMem s (rb + n * L + 4) (rb + n * L + 8) (fun _ => 0) (fun _ => 0)) :
    ∃ t, Runs letterPass s t (16 * (n * L) + 136 * n + 13) ∧
      AccMem t (rb + n * L + 4) (rb + n * L + 8) (letterSum r) (letterSqSum r) ∧
      CntMem t (rb + n * L) (fun _ => 0) ∧ regVal t rOne = 1 ∧
      regVal t rCnt = rb + n * L ∧ regVal t rSumBase = rb + n * L + 4 ∧
      regVal t rSqBase = rb + n * L + 8 ∧ regVal t rL = L ∧ regVal t rI = 0 := by
  obtain ⟨t0, hsetup, hI0, hJ0, hPtr0, hOne0, hCntR0, hSumB0, hSqB0, hL0, _hN0, _hBase0,
      hmem0⟩ :=
    setup_runs s n L rb (rb + n * L) (rb + n * L + 4) (rb + n * L + 8)
      hN hLr hBase hCntR hSumB hSqB hw1
  have hReads0 : ReadsFlat t0 rb r := by
    intro i j
    rw [hmem0]
    exact hReads i j
  have hCnt00 : CntMem t0 (rb + n * L) (fun _ => 0) := by
    intro b
    rw [hmem0]
    exact hCnt0 b
  have hAcc00 : AccMem t0 (rb + n * L + 4) (rb + n * L + 8) (fun _ => 0) (fun _ => 0) := by
    constructor
    · intro b
      rw [hmem0]
      exact hAcc0.1 b
    · intro b
      rw [hmem0]
      exact hAcc0.2 b
  have readsMem0 : ReadsMem t0 rb (List.ofFn r) := readsMem_ofFn hReads0
  have aux : ∀ (rs : List (DNARead L)) (done : List (DNARead L)) (s : State w),
      done ++ rs = List.ofFn r → regVal s rI = rs.length →
      regVal s rPtr = rb + done.length * L → regVal s rCnt = rb + n * L →
      regVal s rSumBase = rb + n * L + 4 → regVal s rSqBase = rb + n * L + 8 →
      regVal s rL = L → regVal s rOne = 1 → CntMem s (rb + n * L) (fun _ => 0) →
      AccMem s (rb + n * L + 4) (rb + n * L + 8) (fun a => sumL done a)
        (fun a => sqL done a) →
      ReadsMem s (rb + done.length * L) rs →
      ∃ t, Runs outerCode s t ((16 * L + 136) * rs.length + 1) ∧
        AccMem t (rb + n * L + 4) (rb + n * L + 8) (letterSum r) (letterSqSum r) ∧
        CntMem t (rb + n * L) (fun _ => 0) ∧ regVal t rOne = 1 ∧
        regVal t rCnt = rb + n * L ∧ regVal t rSumBase = rb + n * L + 4 ∧
        regVal t rSqBase = rb + n * L + 8 ∧ regVal t rL = L ∧ regVal t rI = 0 := by
    intro rs
    induction rs with
    | nil =>
        intro done s hdone hI hPtr hCntR hSumB hSqB hLr hOne hCnt0 hAcc _hReads
        have hdone' : done = List.ofFn r := by simpa using hdone
        have hf1 : (fun a => sumL done a) = letterSum r :=
          funext fun a => by rw [hdone']; exact sumL_ofFn r a
        have hf2 : (fun a => sqL done a) = letterSqSum r :=
          funext fun a => by rw [hdone']; exact sqL_ofFn r a
        rw [hf1, hf2] at hAcc
        exact ⟨s, Runs.done hI, hAcc, hCnt0, hOne, hCntR, hSumB, hSqB, hLr, hI⟩
    | cons Y rs ih =>
        intro done s hdone hI hPtr hCntR hSumB hSqB hLr hOne hCnt0 hAcc hReads
        obtain ⟨hYwords, hRest⟩ := hReads
        have hlen : done.length + (Y :: rs).length = n := by
          have h := congrArg List.length hdone
          simpa using h
        have hdn : done.length + 1 ≤ n := by
          have h := hlen
          simp only [List.length_cons] at h
          omega
        have hstartL : (rb + done.length * L) + L ≤ rb + n * L := by
          have h1 : (done.length + 1) * L ≤ n * L := Nat.mul_le_mul_right L hdn
          have h2 : (rb + done.length * L) + L = rb + (done.length + 1) * L := by ring
          omega
        obtain ⟨t1, hOuter, hI1, hPtr1, hAcc1, hCnt1, hOne1, hCntR1, hSumB1, hSqB1,
            hL1, hFrame1⟩ :=
          outerBody_runs s Y (rb + done.length * L) (rb + n * L) (rb + n * L + 4)
            (rb + n * L + 8) ((Y :: rs).length) (fun a => sumL done a) (fun a => sqL done a)
            hLw (by omega) hstartL (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) hLr hPtr hI hCntR hSumB hSqB hOne
            hCnt0 hAcc hYwords
            (fun b => by
              show sumL done b + readCount Y b < 2 ^ w
              have h1 := sumL_le done b
              have h2 := readCount_le Y b
              have h3 : done.length * L ≤ n * L := Nat.mul_le_mul_right L (by omega)
              omega)
            (fun b => by
              show sqL done b + (readCount Y b) ^ 2 < 2 ^ w
              have h1 := sqL_le done b
              have h2 : (readCount Y b) ^ 2 ≤ L * L := by
                rw [pow_two (readCount Y b)]
                exact Nat.mul_le_mul (readCount_le Y b) (readCount_le Y b)
              have h3 : done.length * (L * L) ≤ n * (L * L) :=
                Nat.mul_le_mul_right (L * L) (by omega)
              omega)
            hfit2 (by omega)
        have hAcc1' : AccMem t1 (rb + n * L + 4) (rb + n * L + 8)
            (fun a => sumL (done ++ [Y]) a) (fun a => sqL (done ++ [Y]) a) := by
          obtain ⟨hA1, hA2⟩ := hAcc1
          refine ⟨fun b => ?_, fun b => ?_⟩
          · rw [hA1 b]
            congr 1
            simp [sumL]
          · rw [hA2 b]
            congr 1
            simp [sqL]
        have hRest1 : ReadsMem t1 (rb + (done ++ [Y]).length * L) rs := by
          have hlen2 : rb + (done ++ [Y]).length * L = rb + done.length * L + L := by
            simp
            ring
          rw [hlen2]
          have hstartEq : (rb + done.length * L + L) + rs.length * L = rb + n * L := by
            have h2 : done.length + rs.length + 1 = n := by
              have h := hlen
              simp only [List.length_cons] at h
              omega
            calc (rb + done.length * L + L) + rs.length * L
                = rb + (done.length + rs.length + 1) * L := by ring
              _ = rb + n * L := by rw [h2]
          exact ReadsMem_frame hFrame1
            (fun b => by have := b.isLt; omega) (fun b => by have := b.isLt; omega)
            (fun b => by have := b.isLt; omega) (by omega) (by omega)
            (le_of_eq hstartEq) (by rw [hstartEq]; omega) hRest
        have hI1' : regVal t1 rI = rs.length := by
          rw [hI1]
          simp
        have hPtr1' : regVal t1 rPtr = rb + (done ++ [Y]).length * L := by
          rw [hPtr1]
          simp
          ring
        obtain ⟨t2, hRest2, hAcc2, hCnt2, hOne2, hCntR2, hSumB2, hSqB2, hL2, hI2⟩ :=
          ih (done ++ [Y]) t1 (by rw [List.append_assoc]; exact hdone) hI1' hPtr1'
            hCntR1 hSumB1 hSqB1 hL1 hOne1 hCnt1 hAcc1' hRest1
        have hne : (s.get rI).val ≠ 0 := by
          intro hh
          have h0 : regVal s rI = 0 := hh
          rw [hI] at h0
          simp at h0
        have hm0 : Runs outerCode s t2
            (1 + (16 * L + 135) + ((16 * L + 136) * rs.length + 1)) :=
          Runs.more hne hOuter hRest2
        have hm : Runs outerCode s t2 ((16 * L + 136) * (Y :: rs).length + 1) := by
          have hcost : (1 + (16 * L + 135) + ((16 * L + 136) * rs.length + 1)) =
              (16 * L + 136) * (Y :: rs).length + 1 := by
            simp only [List.length_cons]
            ring
          rwa [hcost] at hm0
        exact ⟨t2, hm, hAcc2, hCnt2, hOne2, hCntR2, hSumB2, hSqB2, hL2, hI2⟩
  have hAccInit : AccMem t0 (rb + n * L + 4) (rb + n * L + 8)
      (fun a => sumL ([] : List (DNARead L)) a) (fun a => sqL ([] : List (DNARead L)) a) := by
    simpa [sumL, sqL] using hAcc00
  obtain ⟨t1, houter, hAcc1, hCnt1, hOne1, hCntR1, hSumB1, hSqB1, hL1, hI1⟩ :=
    aux (List.ofFn r) [] t0 (by simp)
      (by rw [hI0]; simp) (by simpa using hPtr0) hCntR0 hSumB0 hSqB0 hL0 hOne0
      hCnt00 hAccInit (by simpa using readsMem0)
  have hm0 : Runs letterPass s t1 (1 + 11 + ((16 * L + 136) * (List.ofFn r).length + 1)) :=
    Runs.seq hsetup houter
  have hm : Runs letterPass s t1 (16 * (n * L) + 136 * n + 13) := by
    have hcost : (1 + 11 + ((16 * L + 136) * (List.ofFn r).length + 1)) =
        16 * (n * L) + 136 * n + 13 := by
      rw [List.length_ofFn]
      ring
    rwa [hcost] at hm0
  exact ⟨t1, hm, hAcc1, hCnt1, hOne1, hCntR1, hSumB1, hSqB1, hL1, hI1⟩


end AssemblyP1.Noisy5BLGuardRAM
