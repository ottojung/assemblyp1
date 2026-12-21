import AssemblyP1.Noisy5BLGuardRAM47

/-!
# The `bndBase` scratch cell (#506 milestone 3, exactly `epsilon = 1/20`, E43)

`Noisy5BLGuardRAM47` writes fourteen of the sixteen high scratch cells of
`GuardIn20W0` and reassembles the bundle from a low input layout.  This module
computes the `bndBase` cell `SBw n L + 8` from the same source invariant, with
the value code `valCode 8` of that module.

The value code is a fourteen-instruction straight-line program with long
register lifetimes (`rT` is written first and read at the thirteenth
instruction, `rY` is written third and read at the twelfth).  The proof is
checkpointed: the code is split
into six chunks, each chunk is proved against an arbitrary state, and only the
values that cross a chunk boundary are carried.  `SBw` is kept opaque, so no
step unfolds `Pw = 2^W`.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM48

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val
  regVal_execBlock_of_preserves mem_execBlock_of_all preserves_of_all)
open AssemblyP1.Noisy5BLGuardRAM6 (execBlock_append)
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
open AssemblyP1.Noisy5BLGuardRAM47 (Src rN rL rU rV rT rSB rK rAdr rW rY addrCode valCode
  cellCode cellValue specs offsets cell_spec scratch_runs hOffLe GuardIn20Pre setupCode
  prepCode prep_runs specs_fst two_L_lt six_u_lt GQ_lt nine_GQ_lt flat cells_runs
  val_gBase val_nL_add val_u_add val_const_mul_L val_bDen val_GB cbW_lt qBase_lt)
open AssemblyP1.Noisy5BLGuardRAM7 (bT bDen GB)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.Noisy5BLGuardPsi (GQ ceilLog2)
open AssemblyP1.ResearchQuestions (DNA DNARead)

/-! ## 1. The `bndBase` value as a sum -/

/-- The `bndBase` value written as the sum the value code builds. -/
theorem bndBaseW_eq {n L u : ℕ} :
    bndBaseW n L u = SBw n L + n * L + 2 * L + 102 + 9 * GQ u := by
  unfold bndBaseW
  ring

/-! ## 2. The six chunks of `valCode 8` -/

/-- `rT := n*L`, `rY := 2*L`. -/
def bndA : List Instr := [.bin .mul rT rN rL, .imm rK 2, .bin .mul rY rL rK]

/-- `rW := 9*GQ u`. -/
def bndB : List Instr :=
  [.imm rK 6, .bin .mul rW rU rK, .imm rK 25, .bin .add rW rW rK,
   .imm rK 9, .bin .mul rW rW rK]

/-- `rV := 102 + 9*GQ u`. -/
def bndC : List Instr := [.imm rV 102, .bin .add rV rW rV]

/-- `rV := rV + 2*L`. -/
def bndD : List Instr := [.bin .add rV rV rY]

/-- `rV := rV + n*L`. -/
def bndE : List Instr := [.bin .add rV rV rT]

/-- `rV := rV + SBw`. -/
def bndF : List Instr := [.bin .add rV rV rSB]

theorem valCode8_eq :
    valCode 8 = bndA ++ bndB ++ bndC ++ bndD ++ bndE ++ bndF := rfl

/-! ## 3. The chunks, proved against an arbitrary state -/

/-- The first chunk computes `rT = n*L` and `rY = 2*L`. -/
theorem bndA_val {w : ℕ} (s : State w) {n L : ℕ}
    (hN : regVal s rN = n) (hL : regVal s rL = L)
    (hNL : n * L < 2 ^ w) (h2L : 2 * L < 2 ^ w) (h2w : 2 < 2 ^ w) :
    regVal (execBlock bndA s) rT = n * L ∧
    regVal (execBlock bndA s) rY = 2 * L := by
  have hK : regVal (execBlock [Instr.imm rK 2] (execBlock [Instr.bin .mul rT rN rL] s)) rK = 2 :=
    imm_val _ rK 2 h2w
  have hL2 : regVal (execBlock [Instr.imm rK 2] (execBlock [Instr.bin .mul rT rN rL] s)) rL = L :=
    (regVal_execBlock_of_preserves [Instr.imm rK 2] _ rL (by decide)).trans
      ((regVal_execBlock_of_preserves [Instr.bin .mul rT rN rL] s rL (by decide)).trans hL)
  constructor
  · show regVal ((Instr.bin .mul rY rL rK).exec
      (execBlock [Instr.imm rK 2] (execBlock [Instr.bin .mul rT rN rL] s))) rT = n * L
    exact (regVal_execBlock_of_preserves [Instr.bin .mul rY rL rK] _ rT (by decide)).trans
      ((regVal_execBlock_of_preserves [Instr.imm rK 2] _ rT (by decide)).trans
        (bin_mul_val s rT rN rL n L hN hL hNL))
  · show regVal ((Instr.bin .mul rY rL rK).exec
      (execBlock [Instr.imm rK 2] (execBlock [Instr.bin .mul rT rN rL] s))) rY = 2 * L
    exact (bin_mul_val _ rY rL rK L 2 hL2 hK (by rw [mul_comm]; exact h2L)).trans
      (by rw [mul_comm])

/-- The first chunk does not touch the source registers `rU` and `rSB`. -/
theorem bndA_frame {w : ℕ} (s : State w) :
    regVal (execBlock bndA s) rU = regVal s rU ∧
    regVal (execBlock bndA s) rSB = regVal s rSB :=
  ⟨regVal_execBlock_of_preserves bndA s rU (by decide),
   regVal_execBlock_of_preserves bndA s rSB (by decide)⟩

/-- The second chunk computes `rW = 9*GQ u`. -/
theorem bndB_val {w : ℕ} (s : State w) {u : ℕ} (hU : regVal s rU = u)
    (h6u : 6 * u < 2 ^ w) (hGQ : GQ u < 2 ^ w) (h9GQ : 9 * GQ u < 2 ^ w)
    (h6w : 6 < 2 ^ w) (h25w : 25 < 2 ^ w) (h9w : 9 < 2 ^ w) :
    regVal (execBlock bndB s) rW = 9 * GQ u := by
  let s1 := (Instr.imm rK 6).exec s
  let s2 := (Instr.bin .mul rW rU rK).exec s1
  let s3 := (Instr.imm rK 25).exec s2
  let s4 := (Instr.bin .add rW rW rK).exec s3
  let s5 := (Instr.imm rK 9).exec s4
  have hK1 : regVal s1 rK = 6 := imm_val s rK 6 h6w
  have hU1 : regVal s1 rU = u :=
    (regVal_execBlock_of_preserves [Instr.imm rK 6] s rU (by decide)).trans hU
  have hW2 : regVal s2 rW = 6 * u :=
    (bin_mul_val s1 rW rU rK u 6 hU1 hK1 (by rw [mul_comm]; exact h6u)).trans (by rw [mul_comm])
  have hK3 : regVal s3 rK = 25 := imm_val s2 rK 25 h25w
  have hW3 : regVal s3 rW = 6 * u :=
    (regVal_execBlock_of_preserves [Instr.imm rK 25] s2 rW (by decide)).trans hW2
  have hW4 : regVal s4 rW = GQ u := by
    have h := bin_add_val s3 rW rW rK (6 * u) 25 hW3 hK3 hGQ
    rw [show GQ u = 6 * u + 25 from rfl]
    exact h
  have hK5 : regVal s5 rK = 9 := imm_val s4 rK 9 h9w
  have hW5 : regVal s5 rW = GQ u :=
    (regVal_execBlock_of_preserves [Instr.imm rK 9] s4 rW (by decide)).trans hW4
  have h9' : GQ u * 9 < 2 ^ w := by rw [mul_comm]; exact h9GQ
  have h := bin_mul_val s5 rW rW rK (GQ u) 9 hW5 hK5 h9'
  rw [mul_comm] at h
  exact h

/-- The second chunk does not touch `rT`, `rY` or `rSB`. -/
theorem bndB_frame {w : ℕ} (s : State w) :
    regVal (execBlock bndB s) rT = regVal s rT ∧
    regVal (execBlock bndB s) rY = regVal s rY ∧
    regVal (execBlock bndB s) rSB = regVal s rSB :=
  ⟨regVal_execBlock_of_preserves bndB s rT (by decide),
   regVal_execBlock_of_preserves bndB s rY (by decide),
   regVal_execBlock_of_preserves bndB s rSB (by decide)⟩

/-- The third chunk adds `102` to `9*GQ u`. -/
theorem bndC_val {w : ℕ} (s : State w) {x : ℕ} (hW : regVal s rW = x)
    (hfit : 102 + x < 2 ^ w) (h102w : 102 < 2 ^ w) :
    regVal (execBlock bndC s) rV = 102 + x := by
  have hV : regVal (execBlock [Instr.imm rV 102] s) rV = 102 :=
    imm_val s rV 102 h102w
  have hW' : regVal (execBlock [Instr.imm rV 102] s) rW = x :=
    (regVal_execBlock_of_preserves [Instr.imm rV 102] s rW (by decide)).trans hW
  have h := bin_add_val (execBlock [Instr.imm rV 102] s) rV rW rV x 102 hW' hV
    (by rw [Nat.add_comm]; exact hfit)
  rw [Nat.add_comm] at h
  exact h

/-- The third chunk does not touch `rW`, `rT`, `rY` or `rSB`. -/
theorem bndC_frame {w : ℕ} (s : State w) :
    regVal (execBlock bndC s) rW = regVal s rW ∧
    regVal (execBlock bndC s) rT = regVal s rT ∧
    regVal (execBlock bndC s) rY = regVal s rY ∧
    regVal (execBlock bndC s) rSB = regVal s rSB :=
  ⟨regVal_execBlock_of_preserves bndC s rW (by decide),
   regVal_execBlock_of_preserves bndC s rT (by decide),
   regVal_execBlock_of_preserves bndC s rY (by decide),
   regVal_execBlock_of_preserves bndC s rSB (by decide)⟩

/-- The fourth chunk adds `2*L`. -/
theorem bndD_val {w : ℕ} (s : State w) {x y : ℕ} (hV : regVal s rV = x)
    (hY : regVal s rY = y) (hfit : x + y < 2 ^ w) :
    regVal (execBlock bndD s) rV = x + y :=
  bin_add_val s rV rV rY x y hV hY hfit

/-- The fourth chunk does not touch `rT` or `rSB`. -/
theorem bndD_frame {w : ℕ} (s : State w) :
    regVal (execBlock bndD s) rT = regVal s rT ∧
    regVal (execBlock bndD s) rSB = regVal s rSB :=
  ⟨regVal_execBlock_of_preserves bndD s rT (by decide),
   regVal_execBlock_of_preserves bndD s rSB (by decide)⟩

/-- The fifth chunk adds `n*L`. -/
theorem bndE_val {w : ℕ} (s : State w) {x y : ℕ} (hV : regVal s rV = x)
    (hT : regVal s rT = y) (hfit : x + y < 2 ^ w) :
    regVal (execBlock bndE s) rV = x + y :=
  bin_add_val s rV rV rT x y hV hT hfit

/-- The fifth chunk does not touch `rSB`. -/
theorem bndE_frame {w : ℕ} (s : State w) :
    regVal (execBlock bndE s) rSB = regVal s rSB :=
  regVal_execBlock_of_preserves bndE s rSB (by decide)

/-- The sixth chunk adds `SBw`. -/
theorem bndF_val {w : ℕ} (s : State w) {x y : ℕ} (hV : regVal s rV = x)
    (hSB : regVal s rSB = y) (hfit : x + y < 2 ^ w) :
    regVal (execBlock bndF s) rV = x + y :=
  bin_add_val s rV rV rSB x y hV hSB hfit

/-! ## 4. The whole value code -/

/-- `102 + 9 GQ u <= bndBase`. -/
theorem bnd_head_le {n L u : ℕ} : 102 + 9 * GQ u ≤ bndBaseW n L u := by
  rw [bndBaseW_eq]
  omega

/-- `102 + 9 GQ u + 2 L <= bndBase`. -/
theorem bnd_headY_le {n L u : ℕ} : 102 + 9 * GQ u + 2 * L ≤ bndBaseW n L u := by
  rw [bndBaseW_eq]
  omega

/-- `102 + 9 GQ u + 2 L + n L <= bndBase`. -/
theorem bnd_headYT_le {n L u : ℕ} : 102 + 9 * GQ u + 2 * L + n * L ≤ bndBaseW n L u := by
  rw [bndBaseW_eq]
  omega

/-- **The `bndBase` value code.**  From the source invariant, `valCode 8`
computes `bndBaseW n L u` into `rV`.  The proof is checkpointed at the six
chunk boundaries; only the crossed values are carried. -/
theorem val_bndBase {n L u : ℕ} (hLa : LayoutW n L u) (s : State (width n L))
    (hN : regVal s rN = n) (hL : regVal s rL = L) (hU : regVal s rU = u)
    (hSB : regVal s rSB = SBw n L) :
    regVal (execBlock (valCode 8) s) rV = bndBaseW n L u := by
  have hNL : n * L < 2 ^ width n L := hLa.hNLW
  have h2L : 2 * L < 2 ^ width n L := two_L_lt hLa
  have h6u : 6 * u < 2 ^ width n L := six_u_lt hLa
  have hGQ : GQ u < 2 ^ width n L := GQ_lt hLa
  have h9GQ : 9 * GQ u < 2 ^ width n L := nine_GQ_lt hLa
  have hbnd : bndBaseW n L u < 2 ^ width n L := hLa.hbndW
  have h102 : 102 + 9 * GQ u < 2 ^ width n L := lt_of_le_of_lt bnd_head_le hbnd
  have h102Y : 102 + 9 * GQ u + 2 * L < 2 ^ width n L := lt_of_le_of_lt bnd_headY_le hbnd
  have h102YT : 102 + 9 * GQ u + 2 * L + n * L < 2 ^ width n L :=
    lt_of_le_of_lt bnd_headYT_le hbnd
  rw [valCode8_eq, execBlock_append, execBlock_append, execBlock_append,
    execBlock_append, execBlock_append]
  let sA := execBlock bndA s
  let sB := execBlock bndB sA
  let sC := execBlock bndC sB
  let sD := execBlock bndD sC
  let sE := execBlock bndE sD
  let sF := execBlock bndF sE
  change regVal sF rV = bndBaseW n L u
  have h2w : 2 < 2 ^ width n L := lt_pow_width (by norm_num)
  have h6w : 6 < 2 ^ width n L := lt_pow_width (by norm_num)
  have h25w : 25 < 2 ^ width n L := lt_pow_width (by norm_num)
  have h9w : 9 < 2 ^ width n L := lt_pow_width (by norm_num)
  have h102w : 102 < 2 ^ width n L := lt_pow_width (by norm_num)
  have hAT : regVal sA rT = n * L := (bndA_val s hN hL hNL h2L h2w).1
  have hAY : regVal sA rY = 2 * L := (bndA_val s hN hL hNL h2L h2w).2
  have hAU : regVal sA rU = u := (bndA_frame s).1.trans hU
  have hASB : regVal sA rSB = SBw n L := (bndA_frame s).2.trans hSB
  have hBW : regVal sB rW = 9 * GQ u := bndB_val sA hAU h6u hGQ h9GQ h6w h25w h9w
  have hBT : regVal sB rT = n * L := (bndB_frame sA).1.trans hAT
  have hBY : regVal sB rY = 2 * L := (bndB_frame sA).2.1.trans hAY
  have hBSB : regVal sB rSB = SBw n L := (bndB_frame sA).2.2.trans hASB
  have hCV : regVal sC rV = 102 + 9 * GQ u := bndC_val sB hBW h102 h102w
  have hCW : regVal sC rW = 9 * GQ u := (bndC_frame sB).1.trans hBW
  have hCY : regVal sC rY = 2 * L := (bndC_frame sB).2.2.1.trans hBY
  have hCSB : regVal sC rSB = SBw n L := (bndC_frame sB).2.2.2.trans hBSB
  have hDV : regVal sD rV = 102 + 9 * GQ u + 2 * L := bndD_val sC hCV hCY h102Y
  have hDSB : regVal sD rSB = SBw n L := (bndD_frame sC).2.trans hCSB
  have hDT : regVal sD rT = n * L := (bndD_frame sC).1.trans ((bndC_frame sB).2.1.trans hBT)
  have hESB : regVal sE rSB = SBw n L := (bndE_frame sD).trans hDSB
  have hEV : regVal sE rV = 102 + 9 * GQ u + 2 * L + n * L :=
    bndE_val sD hDV hDT h102YT
  have hFV : regVal sF rV = (102 + 9 * GQ u + 2 * L + n * L) + SBw n L :=
    bndF_val sE hEV hESB (by
      have h : (102 + 9 * GQ u + 2 * L + n * L) + SBw n L = bndBaseW n L u := by
        rw [bndBaseW_eq]; ring
      exact h ▸ hbnd)
  rw [hFV, show (102 + 9 * GQ u + 2 * L + n * L) + SBw n L = bndBaseW n L u from by
    rw [bndBaseW_eq]; ring]


/-! ## 5. The store phase including the `bndBase` cell -/

/-- The offsets the store phase writes: fifteen of the sixteen high cells of
`GuardIn20W0`, all except the `bT` cell `11`.  (Cell `6` is not a field of the
bundle: the `B2` value is the low cell `cellB2 = 2`.) -/
def offsets48 : List ℕ := [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16]

/-- The cells of the extended store phase. -/
def specs48 : List (ℕ × List Instr) := offsets48.map (fun k => (k, cellCode k))

theorem specs48_fst : specs48.map Prod.fst = offsets48 := by
  simp [specs48, List.map_map, Function.comp_def]

/-- No cell of the store phase is the prepared `bT` cell. -/
theorem hOffNe11_48 {k : ℕ} (hk : k ∈ specs48.map Prod.fst) : k ≠ 11 := by
  have hmem : k ∈ offsets48 := by simpa [specs48_fst] using hk
  simp only [offsets48, List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega

/-- The offsets are at most `16`. -/
theorem hOffLe48 {k : ℕ} (hk : k ∈ specs48.map Prod.fst) : k ≤ 16 := by
  have hmem : k ∈ offsets48 := by simpa [specs48_fst] using hk
  simp only [offsets48, List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega

/-- **The extended store phase.**  From a state with `Src`, `flat specs48`
writes fifteen high cells of `GuardIn20W0` (all but the `bT` cell `11`,
including the `bndBase` cell `8`; the `B2` value is the low cell `2`, not a
bundle high cell), preserves `Src` and changes no other cell. -/
theorem scratch_runs48 {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (s : State (width n L)) (hs : Src s n L u (SBw n L)) :
    ∃ t, Runs (block (flat specs48)) s t (2 * (flat specs48).length + 1) ∧
      Src t n L u (SBw n L) ∧
      (∀ j ∈ specs48.map Prod.fst, memVal t (SBw n L + j) = cellValue n L u j) ∧
      (∀ x, x < 2 ^ width n L → (∀ j ∈ specs48.map Prod.fst, x ≠ SBw n L + j) →
        memVal t x = memVal s x) := by
  have hLa := layoutW_facts hF hL2
  have hOff : ∀ k ∈ specs48.map Prod.fst, k ∈ offsets48 := by
    intro k hk
    simpa [specs48_fst] using hk
  refine cells_runs (SBw n L) (cellValue n L u) specs48 (by decide) ?_ ?_ ?_ s hs
  · intro k hk
    exact SBw_add_lt_width n L k (by
      have hmem := hOff k hk
      simp only [offsets48, List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega)
  · intro k hk
    have := SBw_add_lt_width n L k (by
      have hmem := hOff k hk
      simp only [offsets48, List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega)
    have h17 : 17 ≤ SBw n L := hLa.hSB17
    omega
  · intro k c hkc s' hs'
    obtain ⟨k0, hk0, hkc0⟩ := List.mem_map.mp hkc
    have hk32 : k0 < 32 := by
      have hmem := hk0
      simp only [offsets48, List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega
    have hmem' : k0 ∈ [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16] := by
      simpa [offsets48] using hk0
    obtain ⟨rfl, rfl⟩ := hkc0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
    rcases hmem' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact cell_spec 8 (by norm_num) s' hs' (bndBaseW n L u)
        (by show regVal (execBlock (valCode 8) (execBlock (addrCode 8) s')) rV = bndBaseW n L u
            exact val_bndBase hLa _ hs'.hN hs'.hL hs'.hU hs'.hSB)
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
phase, which now includes the `bndBase` cell. -/
def setupCode48 : Code := .seq powCode (.seq (block prepCode) (block (flat specs48)))

/-- The low input layout the setup starts from: registers `n`, `L`, the low
cells `u`, `n`, `rb`, `gb`, the `bT` high cell, the read family, the genome
copy, the genome region and the count table.  The `bndBase` cell is no longer
prepared: `setupCode48` writes it. -/
structure GuardIn20Pre48 {w : ℕ} (st : State w) (L n u : ℕ) (g : DNARead L)
    (rr : Fin n → DNARead L) : Prop where
  hN : regVal st 0 = n
  hL : regVal st 1 = L
  hU : memVal st 1 = u
  hMem0 : memVal st cellN = n
  hMemRb : memVal st cellRb = rbW n L u
  hMemGb : memVal st cellGb = gbW n L u
  hBT : memVal st (SBw n L + 11) = bT L u
  hReads : ReadsFlat st (rbW n L u) rr
  hGenome : GenomeFlat st (gbW n L u) g
  hGMem : GMem st (gBaseW n L u) g
  hCnt : CntMem st cbW (fun a => readCount g a)

/-- **The setup writes the scratch layout, including `bndBase`.**  From the
low input layout (and the `bT` high cell), `setupCode48` computes `SBw` and
writes fifteen high cells, and the result satisfies `GuardIn20W0`. -/
theorem setup_runs48 {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hpre : GuardIn20Pre48 st L n u g rr) :
    ∃ t, Runs setupCode48 st t
        (1 + (11 * Nat.log 2 (n * L + L + 2) + 36) +
          (1 + 5 + (2 * (flat specs48).length + 1))) ∧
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
  obtain ⟨s3, hcells, hs3, hcellMem, hcellsFrame⟩ := scratch_runs48 hF hL2 s2 hs2'
  have hprepMem : s2.mem = s1.mem :=
    mem_execBlock_of_all prepCode s1 (by decide)
  have hframe : ∀ x, x < 2 ^ width n L → (∀ j ∈ specs48.map Prod.fst, x ≠ SBw n L + j) →
      memVal s3 x = memVal st x := by
    intro x hx hne
    have h1 : memVal s3 x = memVal s2 x := hcellsFrame x hx hne
    have h2 : memVal s2 x = memVal s1 x := by unfold memVal; rw [hprepMem]
    have h3 : memVal s1 x = memVal st x := by unfold memVal; rw [hmem1]
    exact h1.trans (h2.trans h3)
  have hnotcell : ∀ x, x < SBw n L → ∀ j ∈ specs48.map Prod.fst, x ≠ SBw n L + j := by
    intro x hx j _ h
    omega
  have hcell : ∀ k ∈ offsets48, memVal s3 (SBw n L + k) = cellValue n L u k := by
    intro k hk
    exact hcellMem k (by simpa [specs48_fst] using hk)
  have hfar : ∀ x, SBw n L + 17 ≤ x → x < 2 ^ width n L →
      memVal s3 x = memVal st x := by
    intro x hx hxW
    exact hframe x hxW (fun j hj => by
      have hmem := hOffLe48 hj
      omega)
  have hlow : ∀ x, x < SBw n L → x < 2 ^ width n L → memVal s3 x = memVal st x := by
    intro x hx hxW
    exact hframe x hxW (hnotcell x hx)
  refine ⟨s3, ?_, ?_⟩
  · have h1 := Runs.seq hprep' hcells
    have h2 := Runs.seq hpow h1
    exact h2
  · have hU3 : memVal s3 1 = u := by
      have h1 : memVal s3 1 = memVal st 1 :=
        hlow 1 (by have := hLa.hSB17; omega) (lt_pow_width (by norm_num))
      exact h1.trans hpre.hU
    have hBT3 : memVal s3 (SBw n L + 11) = bT L u :=
      (hframe _ (SBw_add_lt_width n L 11 (by norm_num))
        (fun j hj h => by have := hOffNe11_48 hj; omega)).trans hpre.hBT
    refine
      { hN := hs3.hN, hL := hs3.hL, hU := hU3
        hCb := (hcell 0 (by simp [offsets48])).trans (by rfl)
        hGBase := (hcell 1 (by simp [offsets48])).trans (by rfl)
        hQBase := (hcell 2 (by simp [offsets48])).trans (by rfl)
        hNL4 := (hcell 3 (by simp [offsets48])).trans (by rfl)
        hNL8 := (hcell 4 (by simp [offsets48])).trans (by rfl)
        hU2 := (hcell 5 (by simp [offsets48])).trans (by rfl)
        hOne := (hcell 7 (by simp [offsets48])).trans (by rfl)
        hReads := ?_
        hGenome := ?_
        hGMem := ?_
        hCnt := ?_
        hCb4 := hLa.hCb4, hQw := hLa.hQw, hGw := hLa.hGw
        hMem0 := (hlow 0 (by have := hLa.hSB17; omega) (lt_pow_width (by norm_num))).trans hpre.hMem0
        hMemRb := (hlow 3 (by have := hLa.hSB17; omega) (lt_pow_width (by norm_num))).trans hpre.hMemRb
        hMemGb := (hlow 4 (by have := hLa.hSB17; omega) (lt_pow_width (by norm_num))).trans hpre.hMemGb
        hMemL := (hcell 16 (by simp [offsets48])).trans (by rfl)
        hBndBase := (hcell 8 (by simp [offsets48])).trans (by rfl)
        hC0v := (hcell 9 (by simp [offsets48])).trans (by rfl)
        hL59v := (hcell 10 (by simp [offsets48])).trans (by rfl)
        hBTv := hBT3
        hBDenv := (hcell 12 (by simp [offsets48])).trans (by rfl)
        hGBv := (hcell 13 (by simp [offsets48])).trans (by rfl)
        hZero := (hcell 14 (by simp [offsets48])).trans (by rfl)
        hOnev := (hcell 15 (by simp [offsets48])).trans (by rfl)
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

end AssemblyP1.Noisy5BLGuardRAM48
