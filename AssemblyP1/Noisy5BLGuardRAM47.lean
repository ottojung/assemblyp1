import AssemblyP1.Noisy5BLGuardRAM46

/-!
# The scratch-cell store phase (#506 milestone 3, exactly
`epsilon = 1/20`, E43)

`Noisy5BLGuardRAM46` computes the layout base `SBw n L = Pw n L ^ 2` from `n`
and `L` and proves that the `B2` word fit cannot be discharged in general.
This module formalizes the next part of the outer setup: the store phase that
writes the high scratch cells `SBw n L + k` of `GuardIn20W0` with the layout
values and keeps registers `0 = n`, `1 = L`.

The store phase is driven by a generic engine (`cells_runs`): a list of
`(offset, code)` specifications, where each code computes the address
`SBw n L + k` into `rAdr` and the cell value into `rV` from a small source
invariant `Src` (registers `0 = n`, `1 = L`, `16 = SBw n L`).  The engine
proves all the cell values at once and the frame of the untouched memory.
The concrete specification list (`specs`) has one entry per scratch cell;
the high cell `SBw n L + 6` is not a field of the bundles (the `B2` value is
the low cell `cellB2 = 2`, written later by `b2Code`) and the `bT` cell
`SBw n L + 11` is still a prepared input.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM47

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val
  regVal_execBlock_of_preserves mem_execBlock_of_all preserves_of_all)
open AssemblyP1.Noisy5BLGuardRAM4 (mov_val)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def memVal_store_same memVal_store_other
  load_memVal one_lt_pow_width lt_pow_width)
open AssemblyP1.CleanRAMRegisterFrame (preservesInstr)
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw SBw_add_lt_width)
open AssemblyP1.Noisy5BLGuardRAM30 (LayoutW layoutW_facts cbW qBaseW gBaseW rbW gbW bndBaseW
  nL_ge)
open AssemblyP1.Noisy5BLGuardRAM (ReadsFlat CntMem)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM19 (cellN cellRb cellGb)
open AssemblyP1.Noisy5BLGuardRAM45 (GuardIn20W0)
open AssemblyP1.Noisy5BLGuardRAM37 (mem_eq_of_memVal_eq)
open AssemblyP1.Noisy5BLGuardRAM46 (powCode powCode_runs)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.Noisy5BLGuardRAM7 (bT bDen GB)
open AssemblyP1.Noisy5BLGuardPsi (GQ)
open AssemblyP1.ResearchQuestions (DNA DNARead)

/-! ## 1. Registers and the source invariant -/

abbrev rN : Reg := 0
abbrev rL : Reg := 1
abbrev rU : Reg := 3
abbrev rV : Reg := 4
abbrev rT : Reg := 12
abbrev rSB : Reg := 16
abbrev rK : Reg := 17
abbrev rAdr : Reg := 18
abbrev rW : Reg := 19
abbrev rY : Reg := 21

/-- The source registers a cell computation may read: `n`, `L` and the layout
base.  Every cell code preserves all three. -/
structure Src {w : ℕ} (s : State w) (n L u : ℕ) (base : ℕ) : Prop where
  hN : regVal s rN = n
  hL : regVal s rL = L
  hSB : regVal s rSB = base
  hU : regVal s rU = u

/-- A block that does not write the source registers preserves the invariant. -/
theorem Src.execBlock {w : ℕ} {c : List Instr} {s : State w} {n L u : ℕ} {base : ℕ}
    (h : Src s n L u base)
    (hc : ∀ i ∈ c, preservesInstr rN i ∧ preservesInstr rL i ∧ preservesInstr rSB i ∧
      preservesInstr rU i) :
    Src (execBlock c s) n L u base :=
  ⟨(regVal_execBlock_of_preserves c s rN (fun i hi => (hc i hi).1)).trans h.hN,
   (regVal_execBlock_of_preserves c s rL (fun i hi => (hc i hi).2.1)).trans h.hL,
   (regVal_execBlock_of_preserves c s rSB (fun i hi => (hc i hi).2.2.1)).trans h.hSB,
   (regVal_execBlock_of_preserves c s rU (fun i hi => (hc i hi).2.2.2)).trans h.hU⟩

/-- `preservesInstr` of an immediate is the register inequality (the literal
is irrelevant, so this form avoids a free variable in `decide`). -/
theorem preservesInstr_imm {r d : Reg} (k : ℕ) (h : r ≠ d) : preservesInstr r (.imm d k) := h

/-- `preservesInstr` of a binary operation. -/
theorem preservesInstr_bin {r d a b : Reg} {op : Bin} (h : r ≠ d) :
    preservesInstr r (.bin op d a b) := h

/-- `preservesInstr` of a load. -/
theorem preservesInstr_load {r d a : Reg} (h : r ≠ d) : preservesInstr r (.load d a) := h

/-- `preservesInstr` of a move. -/
theorem preservesInstr_mov {r d a : Reg} (h : r ≠ d) : preservesInstr r (.mov d a) := h

/-- A store changes no register. -/
theorem regVal_store {w : ℕ} (s : State w) (a r q : Reg) :
    regVal ((Instr.store a r).exec s) q = regVal s q := rfl

/-! ## 2. The generic store engine -/

/-- Address code of one cell: `rAdr := base + k`. -/
def addrCode (k : ℕ) : List Instr := [.imm rK k, .bin .add rAdr rSB rK]

/-- The address code computes `rAdr = base + k`. -/
theorem addrCode_runs {w : ℕ} (s : State w) (base k : ℕ) (hSB : regVal s rSB = base)
    (hkW : k < 2 ^ w) (hbaseW : base + k < 2 ^ w) :
    regVal (execBlock (addrCode k) s) rAdr = base + k := by
  have h1 : regVal ((Instr.imm rK k).exec s) rK = k := imm_val s rK k hkW
  have h2 : regVal ((Instr.imm rK k).exec s) rSB = base :=
    (regVal_execBlock_of_preserves [Instr.imm rK k] s rSB
      (by intro i hi; fin_cases hi; show rSB ≠ rK; decide)).trans hSB
  exact bin_add_val ((Instr.imm rK k).exec s) rAdr rSB rK base k h2 h1 hbaseW

/-- The flattened store phase: for each specification, its code, then the
store of `rV` at `rAdr`. -/
def flat (specs : List (ℕ × List Instr)) : List Instr :=
  specs.flatMap (fun p => p.2 ++ [Instr.store rAdr rV])

/-- **The store engine.**  If every specification computes its address and
value from `Src`, preserves `Src` and does not touch the memory, then the
flattened store phase writes every cell value, preserves `Src` and changes
nothing else.  `done` collects the cells already written (they stay correct
and untouched). -/
theorem cells_exec {w n L u : ℕ} (base : ℕ) (val : ℕ → ℕ)
    (specs : List (ℕ × List Instr))
    (hnd : (specs.map Prod.fst).Nodup)
    (haddrW : ∀ k ∈ specs.map Prod.fst, base + k < 2 ^ w)
    (hbase1 : ∀ k ∈ specs.map Prod.fst, 1 ≠ base + k)
    (hstep : ∀ (k : ℕ) (c : List Instr), (k, c) ∈ specs → ∀ s : State w,
      Src s n L u base →
      regVal (execBlock c s) rAdr = base + k ∧
      regVal (execBlock c s) rV = val k ∧
      Src (execBlock c s) n L u base ∧
      (execBlock c s).mem = s.mem) :
    ∀ (s s0 : State w) (done : List ℕ),
      Src s n L u base →
      (∀ j ∈ done, j ∉ specs.map Prod.fst) →
      (∀ j ∈ done, base + j < 2 ^ w) →
      (∀ j ∈ done, memVal s (base + j) = val j) →
      (∀ x, x < 2 ^ w → (∀ j ∈ done, x ≠ base + j) → memVal s x = memVal s0 x) →
      Src (execBlock (flat specs) s) n L u base ∧
      (∀ j ∈ done ++ specs.map Prod.fst, memVal (execBlock (flat specs) s) (base + j) = val j) ∧
      (∀ x, x < 2 ^ w → (∀ j ∈ done ++ specs.map Prod.fst, x ≠ base + j) →
        memVal (execBlock (flat specs) s) x = memVal s0 x) := by
  induction specs with
  | nil =>
      intro s s0 done hs _hdisj _hW hdone hframe
      refine ⟨hs, ?_, ?_⟩
      · rw [show List.map Prod.fst ([] : List (ℕ × List Instr)) = [] from rfl, List.append_nil,
          show execBlock (flat []) s = s from rfl]
        exact hdone
      · rw [show List.map Prod.fst ([] : List (ℕ × List Instr)) = [] from rfl, List.append_nil,
          show execBlock (flat []) s = s from rfl]
        exact hframe
  | cons p rest ih =>
      obtain ⟨k, c⟩ := p
      intro s s0 done hs hdisj hdoneW hdone hframe
      have hkrest : k ∉ rest.map Prod.fst := by
        have h := hnd
        simp only [List.map_cons, List.nodup_cons] at h
        exact h.1
      have hndrest : (rest.map Prod.fst).Nodup := by
        have h := hnd
        simp only [List.map_cons, List.nodup_cons] at h
        exact h.2
      have hdisj' : ∀ j ∈ done, j ≠ k ∧ j ∉ rest.map Prod.fst := by
        intro j hj
        have h := hdisj j hj
        simp only [List.map_cons, List.mem_cons, not_or] at h
        exact h
      obtain ⟨hAdr, hV, hs1, hmem1⟩ := hstep k c (by simp) s hs
      have hstoreVal : memVal ((Instr.store rAdr rV).exec (execBlock c s)) (base + k) = val k :=
        memVal_store_same (execBlock c s) rAdr rV (base + k) (val k) hAdr hV
      have hstoreFrame : ∀ x, x < 2 ^ w → x ≠ base + k →
          memVal ((Instr.store rAdr rV).exec (execBlock c s)) x =
            memVal (execBlock c s) x := by
        intro x hx hne
        exact memVal_store_other (execBlock c s) rAdr rV (base + k) (val k) x hAdr hV hne hx
      have hs2 : Src ((Instr.store rAdr rV).exec (execBlock c s)) n L u base := by
        obtain ⟨h1, h2, h3, h4⟩ := hs1
        exact ⟨by rw [regVal_store]; exact h1, by rw [regVal_store]; exact h2,
          by rw [regVal_store]; exact h3, by rw [regVal_store]; exact h4⟩
      have hdone' : ∀ j ∈ done ++ [k],
          memVal ((Instr.store rAdr rV).exec (execBlock c s)) (base + j) = val j := by
        intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · have hjk : j ≠ k := (hdisj' j hj).1
          rw [hstoreFrame (base + j) (hdoneW j hj) (by omega)]
          have hmem1' : memVal (execBlock c s) (base + j) = memVal s (base + j) := by
            unfold memVal
            rw [hmem1]
          rw [hmem1']
          exact hdone j hj
        · have hjk : j = k := by simpa using hj
          rw [hjk]
          exact hstoreVal
      have hdoneW' : ∀ j ∈ done ++ [k], base + j < 2 ^ w := by
        intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · exact hdoneW j hj
        · have hjk : j = k := by simpa using hj
          rw [hjk]
          exact haddrW k (by simp)
      have hframe' : ∀ x, x < 2 ^ w → (∀ j ∈ done ++ [k], x ≠ base + j) →
          memVal ((Instr.store rAdr rV).exec (execBlock c s)) x = memVal s0 x := by
        intro x hx hne
        rw [hstoreFrame x hx (fun h => hne k (by simp) h)]
        have hmem1' : memVal (execBlock c s) x = memVal s x := by
          unfold memVal
          rw [hmem1]
        rw [hmem1']
        exact hframe x hx (fun j hj => hne j (by simp [hj]))
      obtain ⟨hs3, hmem3, hframe3⟩ :=
        ih hndrest (fun j hj => haddrW j (by simp [hj]))
          (fun j hj => hbase1 j (by simp [hj]))
          (fun k' c' hkc => hstep k' c' (by simp [hkc]))
          ((Instr.store rAdr rV).exec (execBlock c s)) s0 (done ++ [k]) hs2
          (fun j hj => by
            rcases List.mem_append.mp hj with hj | hj
            · exact (hdisj' j hj).2
            · have hjk : j = k := by simpa using hj
              rw [hjk]
              exact hkrest)
          hdoneW' hdone' hframe'
      have he : execBlock (flat ((k, c) :: rest)) s =
          execBlock (flat rest) ((Instr.store rAdr rV).exec (execBlock c s)) := by
        rw [show flat ((k, c) :: rest) = (c ++ [Instr.store rAdr rV]) ++ flat rest from rfl,
          AssemblyP1.Noisy5BLGuardRAM6.execBlock_append]
        rw [AssemblyP1.Noisy5BLGuardRAM6.execBlock_append]
        rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [he]
        exact hs3
      · intro j hj
        rw [he]
        exact hmem3 j (by simpa [List.singleton_append] using hj)
      · intro x hx hne
        rw [he]
        exact hframe3 x hx (fun j hj => hne j (by simpa [List.singleton_append] using hj))

/-- The run form of the store engine: an exact `Runs` cost, all cell values
and the frame. -/
theorem cells_runs {w n L u : ℕ} (base : ℕ) (val : ℕ → ℕ)
    (specs : List (ℕ × List Instr))
    (hnd : (specs.map Prod.fst).Nodup)
    (haddrW : ∀ k ∈ specs.map Prod.fst, base + k < 2 ^ w)
    (hbase1 : ∀ k ∈ specs.map Prod.fst, 1 ≠ base + k)
    (hstep : ∀ (k : ℕ) (c : List Instr), (k, c) ∈ specs → ∀ s : State w,
      Src s n L u base →
      regVal (execBlock c s) rAdr = base + k ∧
      regVal (execBlock c s) rV = val k ∧
      Src (execBlock c s) n L u base ∧
      (execBlock c s).mem = s.mem)
    (s : State w) (hs : Src s n L u base) :
    ∃ t, Runs (block (flat specs)) s t (2 * (flat specs).length + 1) ∧
      Src t n L u base ∧
      (∀ j ∈ specs.map Prod.fst, memVal t (base + j) = val j) ∧
      (∀ x, x < 2 ^ w → (∀ j ∈ specs.map Prod.fst, x ≠ base + j) →
        memVal t x = memVal s x) := by
  have h := cells_exec base val specs hnd haddrW hbase1 hstep s s [] hs
    (by simp) (by simp) (by simp) (by simp)
  obtain ⟨hs1, hmem, hframe⟩ := h
  refine ⟨_, block_runs (flat specs) s, hs1, ?_, ?_⟩
  · simpa using hmem
  · intro x hx hne
    exact hframe x hx (by simpa using hne)

/-! ## 3. The preparation block -/

/-- Load `u` from cell `1` into `rU`. -/
def prepCode : List Instr := [.imm rK 1, .load rU rK]

theorem prepCode_length : prepCode.length = 2 := rfl

/-- The preparation block establishes `Src` from the low input cells. -/
theorem prep_runs {n L u : ℕ} (s : State (width n L)) (hLa : LayoutW n L u)
    (hN : regVal s rN = n) (hL : regVal s rL = L) (hSB : regVal s rSB = SBw n L)
    (hMem1 : memVal s 1 = u) :
    Runs (block prepCode) s (execBlock prepCode s) 5 ∧
      Src (execBlock prepCode s) n L u (SBw n L) := by
  have h1w : 1 < 2 ^ width n L := one_lt_pow_width n L
  have hK : regVal ((Instr.imm rK 1).exec s) rK = 1 := imm_val (w := width n L) s rK 1 h1w
  have hMem1' : memVal ((Instr.imm rK 1).exec s) 1 = u := by
    unfold memVal
    rw [show ((Instr.imm rK 1).exec s).mem = s.mem from rfl]
    exact hMem1
  have hU : regVal ((Instr.load rU rK).exec ((Instr.imm rK 1).exec s)) rU = u :=
    load_memVal _ rU rK 1 u hK hMem1' hLa.huW
  refine ⟨?_, ?_, ?_, ?_, hU⟩
  · have h := block_runs prepCode s
    rw [prepCode_length] at h
    exact h
  · exact (regVal_execBlock_of_preserves prepCode s rN (by decide)).trans hN
  · exact (regVal_execBlock_of_preserves prepCode s rL (by decide)).trans hL
  · exact (regVal_execBlock_of_preserves prepCode s rSB (by decide)).trans hSB

/-! ## 4. The concrete cell values -/

/-- The value computed by `valCode k` for the high cell `SBw n L + k`.  The
`B2` value is the low cell `cellB2`, the `bndBase` cell `8` stays a prepared
input (its code exists but is not in `specs`) and the `bT` cell `11` is not
computed yet. -/
def cellValue (n L u : ℕ) : ℕ → ℕ
  | 0 => 17
  | 1 => gBaseW n L u
  | 2 => qBaseW n L
  | 3 => n * L + 4
  | 4 => n * L + 8
  | 5 => u + 2
  | 7 => 1
  | 8 => bndBaseW n L u
  | 9 => 3481 * L
  | 10 => 59 * L
  | 12 => bDen n L
  | 13 => GB L
  | 14 => 0
  | 15 => 1
  | 16 => L
  | _ => 0

/-- The value code of each cell: it computes `cellValue n L u k` into `rV`
from the sources `rN = n`, `rL = L`, `rU = u`, `rSB = SBw n L`. -/
def valCode : ℕ → List Instr
  | 0 => [.imm rV 17]
  | 1 => [.bin .mul rT rN rL, .imm rV 16, .bin .add rV rT rV,
          .imm rK 6, .bin .mul rW rU rK, .imm rK 25, .bin .add rW rW rK,
          .imm rK 9, .bin .mul rW rW rK, .bin .add rV rV rW]
  | 2 => [.bin .mul rT rN rL, .imm rV 16, .bin .add rV rT rV]
  | 3 => [.bin .mul rT rN rL, .imm rV 4, .bin .add rV rT rV]
  | 4 => [.bin .mul rT rN rL, .imm rV 8, .bin .add rV rT rV]
  | 5 => [.imm rV 2, .bin .add rV rU rV]
  | 7 => [.imm rV 1]
  | 8 => [.bin .mul rT rN rL, .imm rK 2, .bin .mul rY rL rK,
          .imm rK 6, .bin .mul rW rU rK, .imm rK 25, .bin .add rW rW rK,
          .imm rK 9, .bin .mul rW rW rK,
          .imm rV 102, .bin .add rV rW rV, .bin .add rV rV rY,
          .bin .add rV rV rT, .bin .add rV rV rSB]
  | 9 => [.imm rV 3481, .bin .mul rV rL rV]
  | 10 => [.imm rV 59, .bin .mul rV rL rV]
  | 12 => [.bin .mul rT rN rL, .imm rV 3136, .bin .mul rV rT rV]
  | 13 => [.imm rV 1, .bin .sub rV rL rV, .imm rK 16, .bin .mul rV rV rK]
  | 14 => [.imm rV 0]
  | 15 => [.imm rV 1]
  | 16 => [.mov rV rL]
  | _ => []

/-- One cell: the address code and the value code. -/
def cellCode (k : ℕ) : List Instr := addrCode k ++ valCode k

/-- The offsets the store phase writes (all high cells of `GuardIn20W0` except
the `B2` cell `6`, the `bndBase` cell `8` and the `bT` cell `11`). -/
def offsets : List ℕ := [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13, 14, 15, 16]

/-- The cells of the store phase. -/
def specs : List (ℕ × List Instr) := offsets.map (fun k => (k, cellCode k))

theorem specs_fst : specs.map Prod.fst = offsets := by
  simp [specs, List.map_map, Function.comp_def]

/-- `9 * GQ u` fits a word. -/
theorem nine_GQ_lt {n L u : ℕ} (hLa : LayoutW n L u) : 9 * GQ u < 2 ^ width n L :=
  lt_of_le_of_lt (Nat.le_add_left (9 * GQ u) (qBaseW n L)) hLa.hQw

theorem GQ_lt {n L u : ℕ} (hLa : LayoutW n L u) : GQ u < 2 ^ width n L :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left (GQ u) (by norm_num)) (nine_GQ_lt hLa)

theorem six_u_lt {n L u : ℕ} (hLa : LayoutW n L u) : 6 * u < 2 ^ width n L :=
  lt_of_le_of_lt (by unfold GQ; omega) (nine_GQ_lt hLa)

theorem two_L_lt {n L u : ℕ} (hLa : LayoutW n L u) : 2 * L < 2 ^ width n L :=
  lt_of_le_of_lt (Nat.le_add_left (2 * L) (gBaseW n L u)) hLa.hGw

/-- `rV := n*L + c` by `mul, imm, add`. -/
theorem val_nL_add {w : ℕ} (s : State w) {n L : ℕ} (c : ℕ)
    (hN : regVal s rN = n) (hL : regVal s rL = L) (hfit : n * L + c < 2 ^ w) :
    regVal (execBlock [.bin .mul rT rN rL, .imm rV c, .bin .add rV rT rV] s) rV =
      n * L + c := by
  have hT : regVal ((Instr.bin .mul rT rN rL).exec s) rT = n * L :=
    bin_mul_val s rT rN rL n L hN hL (lt_of_le_of_lt (Nat.le_add_right _ _) hfit)
  have hcW : c < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left c (n * L)) hfit
  have hV : regVal ((Instr.imm rV c).exec ((Instr.bin .mul rT rN rL).exec s)) rV = c :=
    imm_val _ rV c hcW
  have hT' : regVal ((Instr.imm rV c).exec ((Instr.bin .mul rT rN rL).exec s)) rT = n * L :=
    (regVal_execBlock_of_preserves [Instr.imm rV c] _ rT
      (by intro i hi; fin_cases hi; show rT ≠ rV; decide)).trans hT
  exact bin_add_val _ rV rT rV (n * L) c hT' hV hfit

/-- `rV := u + 2`. -/
theorem val_u_add {w : ℕ} (s : State w) {u : ℕ} (hU : regVal s rU = u)
    (hfit : u + 2 < 2 ^ w) :
    regVal (execBlock [.imm rV 2, .bin .add rV rU rV] s) rV = u + 2 := by
  have h2W : 2 < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left 2 u) hfit
  have hV : regVal ((Instr.imm rV 2).exec s) rV = 2 := imm_val s rV 2 h2W
  have hU' : regVal ((Instr.imm rV 2).exec s) rU = u :=
    (regVal_execBlock_of_preserves [Instr.imm rV 2] s rU (by decide)).trans hU
  exact bin_add_val _ rV rU rV u 2 hU' hV hfit

/-- `rV := c * L` by `imm, mul`. -/
theorem val_const_mul_L {w : ℕ} (s : State w) {L : ℕ} (c : ℕ) (hL : regVal s rL = L)
    (hcW : c < 2 ^ w) (hfit : c * L < 2 ^ w) :
    regVal (execBlock [.imm rV c, .bin .mul rV rL rV] s) rV = c * L := by
  have hV : regVal ((Instr.imm rV c).exec s) rV = c := imm_val s rV c hcW
  have hL' : regVal ((Instr.imm rV c).exec s) rL = L :=
    (regVal_execBlock_of_preserves [Instr.imm rV c] s rL
      (by intro i hi; fin_cases hi; show rL ≠ rV; decide)).trans hL
  rw [mul_comm c L]
  exact bin_mul_val ((Instr.imm rV c).exec s) rV rL rV L c hL' hV (by rw [mul_comm]; exact hfit)


/-- `17 < 2^w`. -/
theorem cbW_lt {n L u : ℕ} (hLa : LayoutW n L u) : 17 < 2 ^ width n L := by
  have h := hLa.hCbW
  unfold cbW at h
  exact h

/-- `n*L + 16 < 2^w`. -/
theorem qBase_lt {n L u : ℕ} (hLa : LayoutW n L u) : n * L + 16 < 2 ^ width n L := by
  have h := hLa.hqbW
  unfold qBaseW at h
  exact h

/-- `rV := n*L + 16 + 9*GQ u = gBase`. -/
theorem val_gBase {n L u : ℕ} (hLa : LayoutW n L u) (s : State (width n L))
    (hN : regVal s rN = n) (hL : regVal s rL = L) (hU : regVal s rU = u) :
    regVal (execBlock (valCode 1) s) rV = gBaseW n L u := by
  let s1 := (Instr.bin .mul rT rN rL).exec s
  let s2 := (Instr.imm rV 16).exec s1
  let s3 := (Instr.bin .add rV rT rV).exec s2
  let s4 := (Instr.imm rK 6).exec s3
  let s5 := (Instr.bin .mul rW rU rK).exec s4
  let s6 := (Instr.imm rK 25).exec s5
  let s7 := (Instr.bin .add rW rW rK).exec s6
  let s8 := (Instr.imm rK 9).exec s7
  let s9 := (Instr.bin .mul rW rW rK).exec s8
  let s10 := (Instr.bin .add rV rV rW).exec s9
  have hT1 : regVal s1 rT = n * L := bin_mul_val (w := width n L) s rT rN rL n L hN hL hLa.hNLW
  have hV2 : regVal s2 rV = 16 := imm_val (w := width n L) s1 rV 16 (lt_pow_width (by norm_num))
  have hT2 : regVal s2 rT = n * L :=
    (regVal_execBlock_of_preserves [Instr.imm rV 16] s1 rT (by decide)).trans hT1
  have hV3 : regVal s3 rV = n * L + 16 :=
    bin_add_val (w := width n L) s2 rV rT rV (n * L) 16 hT2 hV2 (qBase_lt hLa)
  have hK4 : regVal s4 rK = 6 := imm_val (w := width n L) s3 rK 6 (lt_pow_width (by norm_num))
  have hU4 : regVal s4 rU = u :=
    (regVal_execBlock_of_preserves
      [Instr.bin .mul rT rN rL, Instr.imm rV 16, Instr.bin .add rV rT rV, Instr.imm rK 6]
      s rU (by decide)).trans hU
  have hW5 : regVal s5 rW = 6 * u :=
    (bin_mul_val (w := width n L) s4 rW rU rK u 6 hU4 hK4 (by rw [mul_comm]; exact six_u_lt hLa)).trans
      (by rw [mul_comm])
  have hK6 : regVal s6 rK = 25 := imm_val (w := width n L) s5 rK 25 (lt_pow_width (by norm_num))
  have hW6 : regVal s6 rW = 6 * u :=
    (regVal_execBlock_of_preserves [Instr.imm rK 25] s5 rW (by decide)).trans hW5
  have hW7 : regVal s7 rW = GQ u := by
    have h := bin_add_val (w := width n L) s6 rW rW rK (6 * u) 25 hW6 hK6 (GQ_lt hLa)
    rw [show GQ u = 6 * u + 25 from rfl]
    exact h
  have hK8 : regVal s8 rK = 9 := imm_val (w := width n L) s7 rK 9 (lt_pow_width (by norm_num))
  have hW8 : regVal s8 rW = GQ u :=
    (regVal_execBlock_of_preserves [Instr.imm rK 9] s7 rW (by decide)).trans hW7
  have h9GQ' : GQ u * 9 < 2 ^ width n L := by rw [mul_comm]; exact nine_GQ_lt hLa
  have hW9 : regVal s9 rW = 9 * GQ u :=
    (bin_mul_val (w := width n L) s8 rW rW rK (GQ u) 9 hW8 hK8 h9GQ').trans (by rw [mul_comm])
  have hV9 : regVal s9 rV = n * L + 16 :=
    (regVal_execBlock_of_preserves
      [Instr.imm rK 6, Instr.bin .mul rW rU rK, Instr.imm rK 25, Instr.bin .add rW rW rK,
       Instr.imm rK 9, Instr.bin .mul rW rW rK] s3 rV (by decide)).trans hV3
  have hV10 : regVal s10 rV = (n * L + 16) + 9 * GQ u :=
    bin_add_val (w := width n L) s9 rV rV rW (n * L + 16) (9 * GQ u) hV9 hW9 (hLa.hgW)
  rw [show gBaseW n L u = n * L + 16 + 9 * GQ u from rfl]
  exact hV10

/-- `rV := 3136 * (n*L) = bDen`. -/
theorem val_bDen {n L u : ℕ} (hLa : LayoutW n L u) (s : State (width n L))
    (hN : regVal s rN = n) (hL : regVal s rL = L) :
    regVal (execBlock (valCode 12) s) rV = bDen n L := by
  have hT : regVal ((Instr.bin .mul rT rN rL).exec s) rT = n * L :=
    bin_mul_val (w := width n L) s rT rN rL n L hN hL hLa.hNLW
  have hV : regVal ((Instr.imm rV 3136).exec ((Instr.bin .mul rT rN rL).exec s)) rV = 3136 :=
    imm_val (w := width n L) _ rV 3136 (lt_pow_width (by norm_num))
  have hT' : regVal ((Instr.imm rV 3136).exec ((Instr.bin .mul rT rN rL).exec s)) rT = n * L :=
    (regVal_execBlock_of_preserves [Instr.imm rV 3136] _ rT (by decide)).trans hT
  have h := bin_mul_val ((Instr.imm rV 3136).exec ((Instr.bin .mul rT rN rL).exec s))
    rV rT rV (n * L) 3136 hT' hV (by
      have hle : 3136 * (n * L) = bDen n L := by unfold bDen; ring
      rw [mul_comm (n * L) 3136, hle]
      exact hLa.hbDenW)
  exact h.trans (by unfold bDen; ring)

/-- `rV := 16 * (L - 1) = GB`. -/
theorem val_GB {n L u : ℕ} (hLa : LayoutW n L u) (s : State (width n L))
    (hL : regVal s rL = L) :
    regVal (execBlock (valCode 13) s) rV = GB L := by
  let s1 := (Instr.imm rV 1).exec s
  let s2 := (Instr.bin .sub rV rL rV).exec s1
  let s3 := (Instr.imm rK 16).exec s2
  let s4 := (Instr.bin .mul rV rV rK).exec s3
  have hV1 : regVal s1 rV = 1 := imm_val (w := width n L) s rV 1 (one_lt_pow_width n L)
  have hL1 : regVal s1 rL = L :=
    (regVal_execBlock_of_preserves [Instr.imm rV 1] s rL (by decide)).trans hL
  have hV2 : regVal s2 rV = L - 1 :=
    bin_sub_val (w := width n L) s1 rV rL rV L 1 hL1 hV1
  have hK3 : regVal s3 rK = 16 := imm_val (w := width n L) s2 rK 16 (lt_pow_width (by norm_num))
  have hV3 : regVal s3 rV = L - 1 :=
    (regVal_execBlock_of_preserves [Instr.imm rK 16] s2 rV (by decide)).trans hV2
  have hmul : regVal s4 rV = (L - 1) * 16 :=
    bin_mul_val (w := width n L) s3 rV rV rK (L - 1) 16 hV3 hK3 (by
      have h := hLa.hGBW
      unfold GB at h
      rw [show (L - 1) * 16 = 16 * (L - 1) by ring]
      exact h)
  exact hmul.trans (by unfold GB; ring)


/-! ## 5. The store phase on the concrete cells -/

/-- The address code is store-free and preserves the sources. -/
theorem addrCode_src {w : ℕ} (s : State w) (n L u base : ℕ) (k : ℕ)
    (hs : Src s n L u base) :
    Src (execBlock (addrCode k) s) n L u base := by
  apply hs.execBlock
  intro i hi
  simp only [addrCode, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl
  · exact ⟨preservesInstr_imm _ (by decide), preservesInstr_imm _ (by decide),
      preservesInstr_imm _ (by decide), preservesInstr_imm _ (by decide)⟩
  · exact ⟨preservesInstr_bin (by decide), preservesInstr_bin (by decide),
      preservesInstr_bin (by decide), preservesInstr_bin (by decide)⟩

theorem addrCode_memSafe (k : ℕ) : (addrCode k).all AssemblyP1.Noisy5BLGuardRAM2.memSafe = true := by
  simp [addrCode, AssemblyP1.Noisy5BLGuardRAM2.memSafe]

/-- One concrete cell: the address is `SBw n L + k`, the value is `v`, and the
source invariant and the rest of the memory are preserved. -/
theorem cell_spec {n L u : ℕ} (k : ℕ) (hk32 : k < 32)
    (s' : State (width n L)) (hs' : Src s' n L u (SBw n L)) (v : ℕ)
    (hV : regVal (execBlock (valCode k) (execBlock (addrCode k) s')) rV = v)
    (hVmem : (valCode k).all AssemblyP1.Noisy5BLGuardRAM2.memSafe = true)
    (hVadr : ∀ i ∈ valCode k, preservesInstr rAdr i)
    (hVsrc : ∀ i ∈ valCode k, preservesInstr rN i ∧ preservesInstr rL i ∧
      preservesInstr rSB i ∧ preservesInstr rU i) :
    regVal (execBlock (cellCode k) s') rAdr = SBw n L + k ∧
    regVal (execBlock (cellCode k) s') rV = v ∧
    Src (execBlock (cellCode k) s') n L u (SBw n L) ∧
    (execBlock (cellCode k) s').mem = s'.mem := by
  have hAdr := addrCode_runs s' (SBw n L) k hs'.hSB (lt_pow_width (by omega))
    (SBw_add_lt_width n L k hk32)
  have hs1 : Src (execBlock (addrCode k) s') n L u (SBw n L) := addrCode_src s' n L u _ k hs'
  rw [show cellCode k = addrCode k ++ valCode k from rfl,
    AssemblyP1.Noisy5BLGuardRAM6.execBlock_append]
  exact ⟨(regVal_execBlock_of_preserves (valCode k) _ rAdr hVadr).trans hAdr, hV,
    hs1.execBlock hVsrc,
    (mem_execBlock_of_all (valCode k) _ hVmem).trans
      (mem_execBlock_of_all (addrCode k) s' (addrCode_memSafe k))⟩

/-- **The store phase.**  From a state with `Src`, `flat specs` writes the
computed high cells of `GuardIn20W0` (all but the `B2` cell `6`, the prepared
`bndBase` cell `8` and the prepared `bT` cell `11`), preserves `Src` and
changes no other cell. -/
theorem scratch_runs {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (s : State (width n L)) (hs : Src s n L u (SBw n L)) :
    ∃ t, Runs (block (flat specs)) s t (2 * (flat specs).length + 1) ∧
      Src t n L u (SBw n L) ∧
      (∀ j ∈ specs.map Prod.fst, memVal t (SBw n L + j) = cellValue n L u j) ∧
      (∀ x, x < 2 ^ width n L → (∀ j ∈ specs.map Prod.fst, x ≠ SBw n L + j) →
        memVal t x = memVal s x) := by
  have hLa := layoutW_facts hF hL2
  have hOff : ∀ k ∈ specs.map Prod.fst, k ∈ offsets := by
    intro k hk
    simpa [specs_fst] using hk
  refine cells_runs (SBw n L) (cellValue n L u) specs (by decide) ?_ ?_ ?_ s hs
  · intro k hk
    exact SBw_add_lt_width n L k (by
      have hmem := hOff k hk
      simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega)
  · intro k hk
    have := SBw_add_lt_width n L k (by
      have hmem := hOff k hk
      simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega)
    have h17 : 17 ≤ SBw n L := hLa.hSB17
    omega
  · intro k c hkc s' hs'
    obtain ⟨k0, hk0, hkc0⟩ := List.mem_map.mp hkc
    have hk32 : k0 < 32 := by
      have hmem := hk0
      simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega
    have hmem' : k0 ∈ [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13, 14, 15, 16] := by
      simpa [offsets] using hk0
    obtain ⟨rfl, rfl⟩ := hkc0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
    rcases hmem' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cell_spec 0 (by norm_num) s' hs' 17
        (by show regVal (execBlock [.imm rV 17] (execBlock (addrCode 0) s')) rV = 17
            exact imm_val _ rV 17 (cbW_lt hLa))
        (by decide) (by decide) (by decide)
    · exact cell_spec 1 (by norm_num) s' hs' (gBaseW n L u)
        (by show regVal (execBlock (valCode 1) (execBlock (addrCode 1) s')) rV = gBaseW n L u
            exact val_gBase hLa _ hs'.hN hs'.hL hs'.hU)
        (by decide) (by decide) (by decide)
    · exact cell_spec 2 (by norm_num) s' hs' (qBaseW n L)
        (by show regVal (execBlock (valCode 2) (execBlock (addrCode 2) s')) rV = qBaseW n L
            rw [show qBaseW n L = n * L + 16 from rfl]
            exact val_nL_add _ 16 hs'.hN hs'.hL (qBase_lt hLa))
        (by decide) (by decide) (by decide)
    · exact cell_spec 3 (by norm_num) s' hs' (n * L + 4)
        (by show regVal (execBlock (valCode 3) (execBlock (addrCode 3) s')) rV = n * L + 4
            exact val_nL_add _ 4 hs'.hN hs'.hL hLa.hnL4W)
        (by decide) (by decide) (by decide)
    · exact cell_spec 4 (by norm_num) s' hs' (n * L + 8)
        (by show regVal (execBlock (valCode 4) (execBlock (addrCode 4) s')) rV = n * L + 8
            exact val_nL_add _ 8 hs'.hN hs'.hL hLa.hnL8W)
        (by decide) (by decide) (by decide)
    · exact cell_spec 5 (by norm_num) s' hs' (u + 2)
        (by show regVal (execBlock (valCode 5) (execBlock (addrCode 5) s')) rV = u + 2
            exact val_u_add _ hs'.hU hLa.hu2W)
        (by decide) (by decide) (by decide)
    · exact cell_spec 7 (by norm_num) s' hs' 1
        (by show regVal (execBlock [.imm rV 1] (execBlock (addrCode 7) s')) rV = 1
            exact imm_val _ rV 1 (one_lt_pow_width n L))
        (by decide) (by decide) (by decide)
    · exact cell_spec 9 (by norm_num) s' hs' (3481 * L)
        (by show regVal (execBlock (valCode 9) (execBlock (addrCode 9) s')) rV = 3481 * L
            exact val_const_mul_L _ 3481 hs'.hL (lt_pow_width (by norm_num)) hLa.h3481W)
        (by decide) (by decide) (by decide)
    · exact cell_spec 10 (by norm_num) s' hs' (59 * L)
        (by show regVal (execBlock (valCode 10) (execBlock (addrCode 10) s')) rV = 59 * L
            exact val_const_mul_L _ 59 hs'.hL (lt_pow_width (by norm_num)) hLa.h59W)
        (by decide) (by decide) (by decide)
    · exact cell_spec 12 (by norm_num) s' hs' (bDen n L)
        (by show regVal (execBlock (valCode 12) (execBlock (addrCode 12) s')) rV = bDen n L
            exact val_bDen hLa _ hs'.hN hs'.hL)
        (by decide) (by decide) (by decide)
    · exact cell_spec 13 (by norm_num) s' hs' (GB L)
        (by show regVal (execBlock (valCode 13) (execBlock (addrCode 13) s')) rV = GB L
            exact val_GB hLa _ hs'.hL)
        (by decide) (by decide) (by decide)
    · exact cell_spec 14 (by norm_num) s' hs' 0
        (by show regVal (execBlock [.imm rV 0] (execBlock (addrCode 14) s')) rV = 0
            exact imm_val _ rV 0 (by positivity))
        (by decide) (by decide) (by decide)
    · exact cell_spec 15 (by norm_num) s' hs' 1
        (by show regVal (execBlock [.imm rV 1] (execBlock (addrCode 15) s')) rV = 1
            exact imm_val _ rV 1 (one_lt_pow_width n L))
        (by decide) (by decide) (by decide)
    · exact cell_spec 16 (by norm_num) s' hs' L
        (by show regVal (execBlock [.mov rV rL] (execBlock (addrCode 16) s')) rV = L
            exact (mov_val _ rV rL).trans hs'.hL)
        (by decide) (by decide) (by decide)


/-! ## 6. The setup program and the reassembled bundle -/

/-- The outer setup: the layout base, the source registers and the store
phase. -/
def setupCode : Code := .seq powCode (.seq (block prepCode) (block (flat specs)))

/-- The low input layout the setup starts from: registers `n`, `L`, the low
cells `u`, `n`, `rb`, `gb`, the two high cells the setup does not compute
(`bndBase`, `bT`), the read family, the genome copy, the genome region and the
count table.  Everything else of `GuardIn20W0` is written by `setupCode`. -/
structure GuardIn20Pre {w : ℕ} (st : State w) (L n u : ℕ) (g : DNARead L)
    (rr : Fin n → DNARead L) : Prop where
  hN : regVal st 0 = n
  hL : regVal st 1 = L
  hU : memVal st 1 = u
  hMem0 : memVal st cellN = n
  hMemRb : memVal st cellRb = rbW n L u
  hMemGb : memVal st cellGb = gbW n L u
  hBnd : memVal st (SBw n L + 8) = bndBaseW n L u
  hBT : memVal st (SBw n L + 11) = bT L u
  hReads : ReadsFlat st (rbW n L u) rr
  hGenome : GenomeFlat st (gbW n L u) g
  hGMem : GMem st (gBaseW n L u) g
  hCnt : CntMem st cbW (fun a => readCount g a)

/-- No cell of the store phase is the prepared `bndBase` cell. -/
theorem hOffNe8 {k : ℕ} (hk : k ∈ specs.map Prod.fst) : k ≠ 8 := by
  have hmem : k ∈ offsets := by simpa [specs_fst] using hk
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega

/-- No cell of the store phase is the prepared `bT` cell. -/
theorem hOffNe11 {k : ℕ} (hk : k ∈ specs.map Prod.fst) : k ≠ 11 := by
  have hmem : k ∈ offsets := by simpa [specs_fst] using hk
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega

/-- The offsets are at most `16`. -/
theorem hOffLe {k : ℕ} (hk : k ∈ specs.map Prod.fst) : k ≤ 16 := by
  have hmem : k ∈ offsets := by simpa [specs_fst] using hk
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega

/-- **The setup writes the scratch layout.**  From the low input layout (and
the two high cells `bndBase` and `bT`), `setupCode` computes `SBw` and writes
the fourteen computed high cells, and the result satisfies `GuardIn20W0`. -/
theorem setup_runs {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hpre : GuardIn20Pre st L n u g rr) :
    ∃ t, Runs setupCode st t
        (1 + (11 * Nat.log 2 (n * L + L + 2) + 36) +
          (1 + 5 + (2 * (flat specs).length + 1))) ∧
      GuardIn20W0 t L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
        (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr := by
  have hLa := layoutW_facts hF hL2
  have hnL : 17 ≤ n * L := nL_ge hF.hW hL2 hF.hLN
  obtain ⟨s1, hpow, _hPw1, hSB1, hN1, hL1, hmem1⟩ :=
    powCode_runs hF hL2 st hpre.hN hpre.hL
  have hMem1 : memVal s1 1 = u := by
    unfold memVal
    rw [hmem1]
    exact hpre.hU
  obtain ⟨hprep, hs2⟩ := prep_runs s1 hLa hN1 hL1 hSB1 hMem1
  let s2 := execBlock prepCode s1
  have hprep' : Runs (block prepCode) s1 s2 5 := hprep
  have hs2' : Src s2 n L u (SBw n L) := hs2
  obtain ⟨s3, hcells, hs3, hcellMem, hcellsFrame⟩ := scratch_runs hF hL2 s2 hs2'
  have hprepMem : s2.mem = s1.mem :=
    mem_execBlock_of_all prepCode s1 (by decide)
  have hframe : ∀ x, x < 2 ^ width n L → (∀ j ∈ specs.map Prod.fst, x ≠ SBw n L + j) →
      memVal s3 x = memVal st x := by
    intro x hx hne
    have h1 : memVal s3 x = memVal s2 x := hcellsFrame x hx hne
    have h2 : memVal s2 x = memVal s1 x := by unfold memVal; rw [hprepMem]
    have h3 : memVal s1 x = memVal st x := by unfold memVal; rw [hmem1]
    exact h1.trans (h2.trans h3)
  have hnotcell : ∀ x, x < SBw n L → ∀ j ∈ specs.map Prod.fst, x ≠ SBw n L + j := by
    intro x hx j _ h
    omega
  have hcell : ∀ k ∈ offsets, memVal s3 (SBw n L + k) = cellValue n L u k := by
    intro k hk
    exact hcellMem k (by simpa [specs_fst] using hk)
  have hfar : ∀ x, SBw n L + 17 ≤ x → x < 2 ^ width n L →
      memVal s3 x = memVal st x := by
    intro x hx hxW
    exact hframe x hxW (fun j hj => by
      have hmem := hOffLe hj
      omega)
  have hlow : ∀ x, x < SBw n L → x < 2 ^ width n L → memVal s3 x = memVal st x := by
    intro x hx hxW
    exact hframe x hxW (hnotcell x hx)
  refine ⟨s3, ?_, ?_⟩
  · have h1 := Runs.seq hprep' hcells
    have h2 := Runs.seq hpow h1
    exact h2
  · have hmem3 : ∀ x, x < 2 ^ width n L → (∀ j ∈ specs.map Prod.fst, x ≠ SBw n L + j) →
        memVal s3 x = memVal st x := hframe
    have hU3 : memVal s3 1 = u := by
      have h1 : memVal s3 1 = memVal st 1 :=
        hlow 1 (by have := hLa.hSB17; omega) (lt_pow_width (by norm_num))
      exact h1.trans hpre.hU
    have hBnd3 : memVal s3 (SBw n L + 8) = bndBaseW n L u :=
      (hframe _ (SBw_add_lt_width n L 8 (by norm_num))
        (fun j hj h => by have := hOffNe8 hj; omega)).trans hpre.hBnd
    have hBT3 : memVal s3 (SBw n L + 11) = bT L u :=
      (hframe _ (SBw_add_lt_width n L 11 (by norm_num))
        (fun j hj h => by have := hOffNe11 hj; omega)).trans hpre.hBT
    refine
      { hN := hs3.hN, hL := hs3.hL, hU := hU3
        hCb := (hcell 0 (by simp [offsets])).trans (by rfl)
        hGBase := (hcell 1 (by simp [offsets])).trans (by rfl)
        hQBase := (hcell 2 (by simp [offsets])).trans (by rfl)
        hNL4 := (hcell 3 (by simp [offsets])).trans (by rfl)
        hNL8 := (hcell 4 (by simp [offsets])).trans (by rfl)
        hU2 := (hcell 5 (by simp [offsets])).trans (by rfl)
        hOne := (hcell 7 (by simp [offsets])).trans (by rfl)
        hReads := ?_
        hGenome := ?_
        hGMem := ?_
        hCnt := ?_
        hCb4 := hLa.hCb4, hQw := hLa.hQw, hGw := hLa.hGw
        hMem0 := (hlow 0 (by have := hLa.hSB17; omega) (lt_pow_width (by norm_num))).trans hpre.hMem0
        hMemRb := (hlow 3 (by have := hLa.hSB17; omega) (lt_pow_width (by norm_num))).trans hpre.hMemRb
        hMemGb := (hlow 4 (by have := hLa.hSB17; omega) (lt_pow_width (by norm_num))).trans hpre.hMemGb
        hMemL := (hcell 16 (by simp [offsets])).trans (by rfl)
        hBndBase := hBnd3
        hC0v := (hcell 9 (by simp [offsets])).trans (by rfl)
        hL59v := (hcell 10 (by simp [offsets])).trans (by rfl)
        hBTv := hBT3
        hBDenv := (hcell 12 (by simp [offsets])).trans (by rfl)
        hGBv := (hcell 13 (by simp [offsets])).trans (by rfl)
        hZero := (hcell 14 (by simp [offsets])).trans (by rfl)
        hOnev := (hcell 15 (by simp [offsets])).trans (by rfl)
        hBndDisjR := hLa.hBndDisjR, hDisjG := hLa.hDisjG, hBndW := hLa.hBndW
        hRbW := hLa.hRbW, hGbW := hLa.hGbW, hLow := hLa.hLow, hSB := hLa.hSB
        hCbOut := Or.inl (by have := hLa.hSB; have := hLa.hSB17; unfold cbW; omega)
        hAcc4Out := Or.inl (by have h1 := hLa.hSB; have h2 := hLa.hnL12_SB; omega)
        hAcc8Out := Or.inl (by have h1 := hLa.hSB; have h2 := hLa.hnL12_SB; omega)
        hAccW := hLa.hAccW
        hQOut := Or.inl (by have h1 := hLa.hSB; have h2 := hLa.hq_SB; omega)
        hGBaseOut := Or.inl (by have h1 := hLa.hg_SB; unfold bndBaseW; omega) }
    · -- the read family
      intro i j
      have hi : i.val < n := i.isLt
      have hj : j.val < L := j.isLt
      have hx : rbW n L u + i.val * L + j.val < 2 ^ width n L := by
        have hlt : i.val * L + j.val < n * L := by
          calc i.val * L + j.val < i.val * L + L := by omega
            _ = (i.val + 1) * L := by ring
            _ ≤ n * L := Nat.mul_le_mul_right _ (by omega)
        have := hLa.hRbW
        omega
      have hxG : SBw n L + 17 ≤ rbW n L u + i.val * L + j.val := by
        have := hLa.hrbSB
        omega
      calc s3.mem (encode (width n L) (rbW n L u + i.val * L + j.val))
          = st.mem (encode (width n L) (rbW n L u + i.val * L + j.val)) :=
            mem_eq_of_memVal_eq (hfar _ hxG hx)
        _ = encode (width n L) (rr i j).val := hpre.hReads i j
    · -- the genome copy
      intro j
      have hj : j.val < L := j.isLt
      have hx : gbW n L u + j.val < 2 ^ width n L := by have := hLa.hGbW; omega
      have hxG : SBw n L + 17 ≤ gbW n L u + j.val := by
        have := hLa.hgbSB
        omega
      calc s3.mem (encode (width n L) (gbW n L u + j.val))
          = st.mem (encode (width n L) (gbW n L u + j.val)) :=
            mem_eq_of_memVal_eq (hfar _ hxG hx)
        _ = encode (width n L) (g j).val := hpre.hGenome j
    · -- the genome region
      intro j
      have hj : j.val < L := j.isLt
      have hx : gBaseW n L u + j.val < 2 ^ width n L := by have := hLa.hGw; omega
      have hxS : gBaseW n L u + j.val < SBw n L := by
        have := hLa.hg_SB
        omega
      calc s3.mem (encode (width n L) (gBaseW n L u + j.val))
          = st.mem (encode (width n L) (gBaseW n L u + j.val)) :=
            mem_eq_of_memVal_eq (hlow _ hxS hx)
        _ = encode (width n L) (g j).val := hpre.hGMem j
    · -- the count table
      intro a
      have ha : a.val < 4 := a.isLt
      have hx : cbW + a.val < 2 ^ width n L := by have := hLa.hCb4; omega
      have hxS : cbW + a.val < SBw n L := by
        have h1 := hLa.hnL12_SB
        have h2 : cbW + a.val < n * L + 12 := by
          unfold cbW
          omega
        omega
      calc s3.mem (encode (width n L) (cbW + a.val))
          = st.mem (encode (width n L) (cbW + a.val)) :=
            mem_eq_of_memVal_eq (hlow _ hxS hx)
        _ = encode (width n L) (readCount g a) := hpre.hCnt a


end AssemblyP1.Noisy5BLGuardRAM47
