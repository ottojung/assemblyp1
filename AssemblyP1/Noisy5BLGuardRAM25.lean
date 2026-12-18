import AssemblyP1.Noisy5BLGuardRAM24

/-!
# The scratch-below layout as a real guard bundle (#506 milestone 3, E43)

The q33 follow-up: `GuardIn20High` is `GuardIn20` with the scratch region
below the `(BND)` table (`SB + 32 <= bndBase` instead of
`bndBase + 2 * GB L <= SB`), the direction that `exists_scratchBelowLayout`
shows is satisfiable for every admissible `n, L`.  The `(BND)` chain and the
`L`-conditional guard are re-proved for it:
`bndSetup20_specHigh`, `GuardIn.of_frameHigh`, `bndGuard_runsHigh`,
`GuardIn20High.of_mem_eq` and `lGuard_runsWHigh`.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM25

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (encode_inj encode_ne ReadsFlat CntMem AccMem
  regVal_of_preserves mem_put)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_lt_val
  regVal_execBlock_of_preserves mem_execBlock_of_all preserves_of_all VumFits
  vumFits_of_gate lePw_of_pow)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ mov_val)
open AssemblyP1.Noisy5BLGuardRAM7 (GB)
open AssemblyP1.Noisy5BLGuardRAM8 (rBi)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM10 (bndStage_cost_le wOK)
open AssemblyP1.Noisy5BLGuardRAM15 (SupIn memVal memVal_def memVal_store_same
  memVal_store_other load_memVal lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM18 (sConjCode sConj_runs sConj_runsW)
open AssemblyP1.Noisy5BLGuardRAM19 (SB SB_add_lt_width ldList ldList_length ldList_spec
  cellN cellRb cellGb outOK GuardIn)
open AssemblyP1.Noisy5BLGuardRAM20 (GuardIn20 GuardIn.of_mem_eq bndSetup20
  bndSetup20_length bndSetup20_split bndSetup20_reg bndLd bndVals BndRegs
  memVal_frame mem_frame bndStage_runs_frame guardLd_spec guardLd guardLd_length)
open AssemblyP1.Noisy5BLGuardRAM21 (bndGuardCode bndGuard_runs allOK midOK tail_runs
  cost_arith)
open AssemblyP1.Noisy5BLGuardRAM22 (sBranchCode bumpU bumpU_runs bumpU_spec
  mem_eq_of_memVal_eq lGuardCode testL17 testL17_runs testL17_val rLt SupIn.of_mem_eq
  GuardIn20.of_mem_eq)
open AssemblyP1.Noisy5BLGuardRAM23 (gateSmall_facts gateSmall_facts_at_u34
  vumFits_at_u34_of_gateSmall)
open AssemblyP1.Noisy5BLGuardRAM24 (GateFacts.of_gateSmall sBranch_runsW lGuard_runsW
  psiOK_small_iff psiOK_big_iff)
open AssemblyP1.Noisy5BLGuardCost (GateFacts Pw pw_pow_lt_width add_le_pw_succ
  two_mul_pw_le const_le_pw le_pw_of_le two_le_pw letterSum_le)
open AssemblyP1.Noisy5BLGuardQ7 (SconjSmall gateSmall gateSmall_eq_true_iff)
open AssemblyP1.Noisy5BLGuardPsi (gate gate_eq_true_iff ceilLog2 GQ)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum psiOK smallConjOK
  smallConjOK_iff primOK uOK vConjOK bndConjOK qConjOK umConjOK)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.ResearchQuestions (DNARead DNA)

/-! ## 1. The corrected bundle -/

structure GuardIn20High {w : ℕ} (st : State w) (L n u : ℕ)
    (B2 rb gb cb gBase qbase bndBase : ℕ)
    (g : DNARead L) (rr : Fin n → DNARead L) : Prop
    extends GuardIn st L n u B2 rb gb cb gBase qbase g rr where
  /-- The register `0` scratch cell also holds `n` in memory. -/
  hMem0 : memVal st cellN = n
  /-- The `rb` scratch cell holds the read base. -/
  hMemRb : memVal st cellRb = rb
  /-- The `gb` scratch cell holds the genome base. -/
  hMemGb : memVal st cellGb = gb
  /-- The high scratch cell `SB + 16` holds `L`. -/
  hMemL : memVal st (SB + 16) = L
  hBndBase : memVal st (SB + 8) = bndBase
  hC0v : memVal st (SB + 9) = 3481 * L
  hL59v : memVal st (SB + 10) = 59 * L
  hBTv : memVal st (SB + 11) = AssemblyP1.Noisy5BLGuardRAM7.bT L u
  hBDenv : memVal st (SB + 12) = AssemblyP1.Noisy5BLGuardRAM7.bDen n L
  hGBv : memVal st (SB + 13) = GB L
  hZero : memVal st (SB + 14) = 0
  hOnev : memVal st (SB + 15) = 1
  /-- The `(BND)` table lies below the read region. -/
  hBndDisjR : bndBase + 2 * GB L ≤ rb
  /-- The read region lies below the genome region. -/
  hDisjG : rb + n * L ≤ gb
  hBndW : bndBase + 2 * GB L < 2 ^ width n L
  hRbW : rb + n * L + L < 2 ^ width n L
  hGbW : gb + L ≤ 2 ^ width n L
  /-- The low scratch cells are below the table. -/
  hLow : 17 ≤ bndBase
  /-- The high scratch region is below the table. -/
  hSB : SB + 32 ≤ bndBase
  /-- The count table is outside the table. -/
  hCbOut : cb + 4 ≤ bndBase ∨ bndBase + 2 * GB L ≤ cb
  /-- The first letter accumulator interval is outside the table. -/
  hAcc4Out : n * L + 8 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 4
  /-- The second letter accumulator interval is outside the table. -/
  hAcc8Out : n * L + 12 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 8
  /-- The letter accumulator cells fit a word. -/
  hAccW : n * L + 12 < 2 ^ width n L
  /-- The `(Q)` table is outside the table. -/
  hQOut : qbase + 9 * AssemblyP1.Noisy5BLGuardPsi.GQ u ≤ bndBase ∨
    bndBase + 2 * GB L ≤ qbase
  /-- The genome-copy region used by primitivity is outside the table. -/
  hGBaseOut : gBase + 2 * L ≤ bndBase ∨ bndBase + 2 * GB L ≤ gBase

theorem bndSetup20_specHigh {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hin : GuardIn20High st L n u B2 rb gb cb gBase qbase bndBase g rr) :
    BndRegs (execBlock bndSetup20 st) n L u bndBase rb gb ∧
      (execBlock bndSetup20 st).mem = st.mem := by
  have h := ldList_spec st bndLd (bndVals n L u bndBase rb gb) (by decide) (by decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [bndLd, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact lt_pow_width (by norm_num)
      · exact SB_add_lt_width n L 16 (by norm_num)
      · exact SB_add_lt_width n L 15 (by norm_num)
      · exact SB_add_lt_width n L 14 (by norm_num)
      · exact SB_add_lt_width n L 9 (by norm_num)
      · exact SB_add_lt_width n L 10 (by norm_num)
      · exact SB_add_lt_width n L 8 (by norm_num)
      · exact lt_pow_width (by norm_num)
      · exact lt_pow_width (by norm_num)
      · exact SB_add_lt_width n L 11 (by norm_num)
      · exact SB_add_lt_width n L 12 (by norm_num)
      · exact lt_pow_width (by norm_num)
      · exact SB_add_lt_width n L 14 (by norm_num)
      · exact SB_add_lt_width n L 8 (by norm_num)
      · exact SB_add_lt_width n L 13 (by norm_num))
    (by
      intro r a hr
      simp only [bndLd, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩
      · rw [hin.hMem0]; rfl
      · rw [hin.hMemL]; rfl
      · rw [hin.hOnev]; rfl
      · rw [hin.hZero]; rfl
      · rw [hin.hC0v]; rfl
      · rw [hin.hL59v]; rfl
      · rw [hin.hBndBase]; rfl
      · rw [hin.hMemRb]; rfl
      · rw [hin.hMemGb]; rfl
      · rw [hin.hBTv]; rfl
      · rw [hin.hBDenv]; rfl
      · rw [hin.hU]; rfl
      · rw [hin.hZero]; rfl
      · rw [hin.hBndBase]; rfl
      · rw [hin.hGBv]; rfl)
  have hmem : (execBlock bndSetup20 st).mem = st.mem := by
    rw [bndSetup20_split]
    exact funext (fun a => mem_put _ rBi _ a) |>.trans h.2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hmem⟩
  · rw [bndSetup20_reg st (by decide)]; exact h.1 0 0 (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 1 (SB + 16) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 2 (SB + 15) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 3 (SB + 14) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 8 (SB + 9) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 9 (SB + 10) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 23 (SB + 8) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 24 3 (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 25 4 (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 29 (SB + 11) (by decide)
  · rw [bndSetup20_split]
    show regVal ((execBlock (ldList bndLd) st).put rBi ((execBlock (ldList bndLd) st).get 7)) rBi = _
    rw [at_put_same]
    exact h.1 7 (SB + 12) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 31 1 (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 28 (SB + 14) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 26 (SB + 8) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 27 (SB + 13) (by decide)

theorem GuardIn.of_frameHigh {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    {st t : State (width n L)} {g : DNARead L} {rr : Fin n → DNARead L}
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hfr : ∀ a : ℕ, a < 2 ^ width n L →
      (∀ j : Fin (GB L), a ≠ bndBase + 2 * j.val ∧ a ≠ bndBase + 2 * j.val + 1) →
      t.mem (encode (width n L) a) = st.mem (encode (width n L) a))
    (_hLow : 17 ≤ bndBase) (hSB : SB + 32 ≤ bndBase)
    (hDisjR : bndBase + 2 * GB L ≤ rb) (hDisjG : rb + n * L ≤ gb)
    (hRbW : rb + n * L + L < 2 ^ width n L) (hGbW : gb + L ≤ 2 ^ width n L)
    (hGw : gBase + 2 * L < 2 ^ width n L)
    (hCbOut : cb + 4 ≤ bndBase ∨ bndBase + 2 * GB L ≤ cb)
    (hAcc4Out : n * L + 8 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 4)
    (hAcc8Out : n * L + 12 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 8)
    (hAccW : n * L + 12 < 2 ^ width n L)
    (hQOut : qbase + 9 * AssemblyP1.Noisy5BLGuardPsi.GQ u ≤ bndBase ∨
      bndBase + 2 * GB L ≤ qbase)
    (hQw : qbase + 9 * AssemblyP1.Noisy5BLGuardPsi.GQ u < 2 ^ width n L)
    (hGBaseOut : gBase + 2 * L ≤ bndBase ∨ bndBase + 2 * GB L ≤ gBase)
    (hN : regVal t 0 = n) (hL : regVal t 1 = L) :
    GuardIn t L n u B2 rb gb cb gBase qbase g rr := by
  have hcell : ∀ a : ℕ, a < 17 → a < 2 ^ width n L := fun a ha => lt_pow_width (by omega)
  have hSBcell : ∀ k : ℕ, k < 32 → SB + k < 2 ^ width n L := fun k hk => SB_add_lt_width n L k hk
  have hlow : ∀ a : ℕ, a < 17 → a < bndBase ∨ bndBase + 2 * GB L ≤ a :=
    fun a ha => Or.inl (by omega)
  have hhigh : ∀ a : ℕ, a < SB + 32 → a < bndBase ∨ bndBase + 2 * GB L ≤ a :=
    fun a ha => Or.inl (lt_of_lt_of_le ha hSB)
  refine ⟨hN, hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [memVal_frame hfr (hcell 1 (by norm_num)) (hlow 1 (by norm_num))]
    exact hin.hU
  · rw [memVal_frame hfr (hSBcell 0 (by norm_num)) (hhigh SB (by omega))]
    exact hin.hCb
  · rw [memVal_frame hfr (hSBcell 1 (by norm_num)) (hhigh (SB + 1) (by omega))]
    exact hin.hGBase
  · rw [memVal_frame hfr (hSBcell 2 (by norm_num)) (hhigh (SB + 2) (by omega))]
    exact hin.hQBase
  · rw [memVal_frame hfr (hSBcell 3 (by norm_num)) (hhigh (SB + 3) (by omega))]
    exact hin.hNL4
  · rw [memVal_frame hfr (hSBcell 4 (by norm_num)) (hhigh (SB + 4) (by omega))]
    exact hin.hNL8
  · rw [memVal_frame hfr (hSBcell 5 (by norm_num)) (hhigh (SB + 5) (by omega))]
    exact hin.hU2
  · rw [memVal_frame hfr (hSBcell 7 (by norm_num)) (hhigh (SB + 7) (by omega))]
    exact hin.hOne
  · intro a b
    have hlt : rb + a.val * L + b.val < 2 ^ width n L := by
      have h1 : a.val * L + b.val < n * L := by
        have h2 : a.val * L + b.val < (a.val + 1) * L := by
          rw [Nat.add_mul, one_mul]; omega
        have h3 : a.val + 1 ≤ n := by have := a.isLt; omega
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right L h3)
      omega
    have hout : rb + a.val * L + b.val < bndBase ∨
        bndBase + 2 * GB L ≤ rb + a.val * L + b.val :=
      Or.inr (by have := a.isLt; have := b.isLt; omega)
    rw [mem_frame hfr hlt hout]
    exact hin.hReads a b
  · intro j
    have hout : gb + j.val < bndBase ∨ bndBase + 2 * GB L ≤ gb + j.val :=
      Or.inr (by have := j.isLt; omega)
    rw [mem_frame hfr (by have := j.isLt; omega) hout]
    exact hin.hGenome j
  · intro j
    have hout : gBase + j.val < bndBase ∨ bndBase + 2 * GB L ≤ gBase + j.val := by
      rcases hGBaseOut with h | h
      · exact Or.inl (by have := j.isLt; omega)
      · exact Or.inr (by have := j.isLt; omega)
    rw [mem_frame hfr (by have := j.isLt; omega) hout]
    exact hin.hGMem j
  · intro a
    have hout : cb + a.val < bndBase ∨ bndBase + 2 * GB L ≤ cb + a.val := by
      rcases hCbOut with h | h
      · exact Or.inl (by have := a.isLt; omega)
      · exact Or.inr (by have := a.isLt; omega)
    rw [mem_frame hfr (by have := a.isLt; have := hin.hCb4; omega) hout]
    exact hin.hCnt a
  · obtain ⟨h1, h2⟩ := hin.hAcc
    constructor
    · intro a
      have hout : n * L + 4 + a.val < bndBase ∨ bndBase + 2 * GB L ≤ n * L + 4 + a.val := by
        rcases hAcc4Out with h | h
        · exact Or.inl (by have := a.isLt; omega)
        · exact Or.inr (by have := a.isLt; omega)
      rw [mem_frame hfr (by have := a.isLt; omega) hout]
      exact h1 a
    · intro a
      have hout : n * L + 8 + a.val < bndBase ∨ bndBase + 2 * GB L ≤ n * L + 8 + a.val := by
        rcases hAcc8Out with h | h
        · exact Or.inl (by have := a.isLt; omega)
        · exact Or.inr (by have := a.isLt; omega)
      rw [mem_frame hfr (by have := a.isLt; omega) hout]
      exact h2 a
  · intro j
    obtain ⟨h0, h1, h2⟩ := hin.hQTab j
    have hj := j.isLt
    have hQ1 : qbase + 9 * j.val < qbase + 9 * AssemblyP1.Noisy5BLGuardPsi.GQ u := by
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_frame hfr (by omega) (by
        rcases hQOut with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))]
      exact h0
    · intro a
      rw [mem_frame hfr (by omega) (by
        rcases hQOut with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))]
      exact h1 a
    · intro a
      rw [mem_frame hfr (by omega) (by
        rcases hQOut with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))]
      exact h2 a
  · exact hin.hCb4
  · exact hin.hQw
  · exact hin.hGw

/-- `GuardIn` is determined by the memory image plus the two register values. -/
theorem GuardIn.of_mem_eq {L n u B2 rb gb cb gBase qbase : ℕ}
    {st t : State (width n L)} {g : DNARead L} {rr : Fin n → DNARead L}
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hmem : t.mem = st.mem)
    (hN : regVal t 0 = n) (hL : regVal t 1 = L) :
    GuardIn t L n u B2 rb gb cb gBase qbase g rr := by
  refine ⟨hN, hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [memVal_def, hmem]; exact hin.hU
  · rw [memVal_def, hmem]; exact hin.hCb
  · rw [memVal_def, hmem]; exact hin.hGBase
  · rw [memVal_def, hmem]; exact hin.hQBase
  · rw [memVal_def, hmem]; exact hin.hNL4
  · rw [memVal_def, hmem]; exact hin.hNL8
  · rw [memVal_def, hmem]; exact hin.hU2
  · rw [memVal_def, hmem]; exact hin.hOne
  · intro a b; rw [hmem]; exact hin.hReads a b
  · intro j; rw [hmem]; exact hin.hGenome j
  · intro j; rw [hmem]; exact hin.hGMem j
  · intro a; rw [hmem]; exact hin.hCnt a
  · obtain ⟨h1, h2⟩ := hin.hAcc
    exact ⟨fun a => by rw [hmem]; exact h1 a, fun a => by rw [hmem]; exact h2 a⟩
  · intro j; rw [hmem]; exact hin.hQTab j
  · exact hin.hCb4
  · exact hin.hQw
  · exact hin.hGw

theorem bndGuard_runsHigh {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 6 ≤ u) (hgate : gate L u n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20High st L n u B2 rb gb cb gBase qbase bndBase g rr) :
    ∃ t K, Runs bndGuardCode st t K ∧ K ≤ 7000 * (n * L + 1) ∧
      regVal t outOK = (if allOK L n u hn hL0 g rr then 1 else 0) := by
  obtain ⟨hreg, hmem⟩ := bndSetup20_specHigh st g rr hbin
  have hR0 : Runs (block bndSetup20) st (execBlock bndSetup20 st) 63 := by
    have h := block_runs bndSetup20 st
    rwa [show 2 * bndSetup20.length + 1 = 63 by rw [bndSetup20_length]] at h
  obtain ⟨t1, K1, hR1, hK1, hiff, hfr⟩ :=
    bndStage_runs_frame hgate hL2 (by omega) hn hL0 g rr (execBlock bndSetup20 st)
      hreg.hN hreg.hLr hreg.hOne hreg.hZero hreg.hC0 hreg.hL59 hreg.hBase hreg.hRb
      hreg.hGb hreg.hAi hreg.hBi hreg.hTwo hreg.hS0 hreg.hOut0 hreg.hRem0
      hbin.hRbW hbin.hGbW hbin.hBndW hbin.hBndDisjR hbin.hDisjG hbin.hReads hbin.hGenome
  have hLn : L ≤ n := by
    have h := (gate_eq_true_iff L u n).mp hgate
    have h1 : L ≤ 10 ^ 7 * L := Nat.le_mul_of_pos_left L (by norm_num)
    have hpos : 0 < u + ceilLog2 L + 3 := by positivity
    have h2 : 10 ^ 7 * L ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) :=
      Nat.le_mul_of_pos_right (10 ^ 7 * L) hpos
    exact le_trans h1 (le_trans h2 h)
  have hK1le : K1 ≤ 2944 * n * L + 25 := by
    rw [hK1]
    exact bndStage_cost_le hL2 hLn
  have hbase0 : memVal (execBlock bndSetup20 st) cellN = memVal st cellN := by
    unfold memVal; rw [hmem]
  have hbaseL : memVal (execBlock bndSetup20 st) (SB + 16) = memVal st (SB + 16) := by
    unfold memVal; rw [hmem]
  have hmem0 : memVal t1 cellN = n :=
    (memVal_frame (a := cellN) hfr (lt_pow_width (by norm_num))
      (Or.inl (by have h := hbin.hLow; simp only [cellN]; omega))).trans (hbase0.trans hbin.hMem0)
  have hmemL : memVal t1 (SB + 16) = L :=
    (memVal_frame (a := SB + 16) hfr (SB_add_lt_width n L 16 (by norm_num))
      (Or.inl (by have := hbin.hSB; omega))).trans (hbaseL.trans hbin.hMemL)
  have hR2' : Runs (block (ldList guardLd)) t1 (execBlock (ldList guardLd) t1) 9 := by
    have h := block_runs (ldList guardLd) t1
    rw [show 2 * (ldList guardLd).length + 1 = 9 by rw [ldList_length, guardLd_length]] at h
    exact h
  obtain ⟨hN2, hL2', _hmem2⟩ := guardLd_spec t1 hmem0 hmemL
  have hwOK2 : regVal (execBlock (ldList guardLd) t1) wOK = regVal t1 wOK := by
    show ((execBlock (ldList guardLd) t1).get wOK).val = (t1.get wOK).val
    rw [run_frame hR2' (preserves_block wOK (ldList guardLd) (by decide))]
  have hgin : GuardIn (execBlock (ldList guardLd) t1) L n u B2 rb gb cb gBase qbase g rr :=
    GuardIn.of_frameHigh hin hfr hbin.hLow hbin.hSB hbin.hBndDisjR hbin.hDisjG hbin.hRbW
      hbin.hGbW hin.hGw hbin.hCbOut hbin.hAcc4Out hbin.hAcc8Out hbin.hAccW hbin.hQOut
      hin.hQw hbin.hGBaseOut hN2 hL2'
  obtain ⟨t2, K2, hR2, hK2, hout2⟩ :=
    tail_runs hn hL0 hL2 hu (execBlock (ldList guardLd) t1) g rr hgin
      (bndConjOK hn hL0 u g rr) rfl (by rw [hwOK2]; exact hiff)
  refine ⟨t2, _, Runs.seq hR0 (Runs.seq hR1 (Runs.seq hR2' hR2)), ?_, ?_⟩
  · exact cost_arith K1 K2 (n * L) (by rwa [show 2944 * (n * L) = 2944 * n * L by ring]) hK2
  · rw [hout2]
    rfl

theorem GuardIn20High.of_mem_eq {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    {st t : State (width n L)} {g : DNARead L} {rr : Fin n → DNARead L}
    (hin : GuardIn20High st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hmem : t.mem = st.mem) (hN : regVal t 0 = n) (hL : regVal t 1 = L) :
    GuardIn20High t L n u B2 rb gb cb gBase qbase bndBase g rr := by
  have hbase : GuardIn t L n u B2 rb gb cb gBase qbase g rr :=
    GuardIn.of_mem_eq hin.toGuardIn hmem hN hL
  refine ⟨hbase, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [memVal_def, hmem]; exact hin.hMem0
  · rw [memVal_def, hmem]; exact hin.hMemRb
  · rw [memVal_def, hmem]; exact hin.hMemGb
  · rw [memVal_def, hmem]; exact hin.hMemL
  · rw [memVal_def, hmem]; exact hin.hBndBase
  · rw [memVal_def, hmem]; exact hin.hC0v
  · rw [memVal_def, hmem]; exact hin.hL59v
  · rw [memVal_def, hmem]; exact hin.hBTv
  · rw [memVal_def, hmem]; exact hin.hBDenv
  · rw [memVal_def, hmem]; exact hin.hGBv
  · rw [memVal_def, hmem]; exact hin.hZero
  · rw [memVal_def, hmem]; exact hin.hOnev
  · exact hin.hBndDisjR
  · exact hin.hDisjG
  · exact hin.hBndW
  · exact hin.hRbW
  · exact hin.hGbW
  · exact hin.hLow
  · exact hin.hSB
  · exact hin.hCbOut
  · exact hin.hAcc4Out
  · exact hin.hAcc8Out
  · exact hin.hAccW
  · exact hin.hQOut
  · exact hin.hGBaseOut

theorem lGuard_runsWHigh {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu6 : 6 ≤ u)
    (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20High st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs lGuardCode st t K ∧ K ≤ 400000 * (n * L + 1) ∧
      regVal t outOK = (if L ≤ 17 then
          (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)
        else (if allOK L n u hn hL0 g rr then 1 else 0)) := by
  have hrun0 := testL17_runs st
  have hmem0 : (execBlock testL17 st).mem = st.mem :=
    mem_execBlock_of_all testL17 st (by decide)
  have hN0 : regVal (execBlock testL17 st) 0 = n :=
    (regVal_execBlock_of_preserves testL17 st 0 (by decide)).trans hbin.hN
  have hL0r : regVal (execBlock testL17 st) 1 = L :=
    (regVal_execBlock_of_preserves testL17 st 1 (by decide)).trans hbin.hL
  have hbin0 : GuardIn20High (execBlock testL17 st) L n u B2 rb gb cb gBase qbase bndBase g rr :=
    GuardIn20High.of_mem_eq hbin hmem0 hN0 hL0r
  have hsup0 : SupIn (execBlock testL17 st) L n u B2 rb gb g rr :=
    SupIn.of_mem_eq hsup hmem0
      (regVal_execBlock_of_preserves testL17 st 1 (by decide))
  have hCb0 : memVal (execBlock testL17 st) (SB + 0) = cb := by
    rw [memVal_def, hmem0]; exact hbin.hCb
  have hCnt0 : CntMem (execBlock testL17 st) cb (fun a => readCount g a) := by
    intro a
    rw [hmem0]
    exact hbin.hCnt a
  have hAcc0 : AccMem (execBlock testL17 st) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    obtain ⟨hA1, hA2⟩ := hbin.hAcc
    constructor
    · intro a; rw [hmem0]; exact hA1 a
    · intro a; rw [hmem0]; exact hA2 a
  have hval := testL17_val st
  by_cases h17 : L ≤ 17
  · have hone : regVal (execBlock testL17 st) rLt = 1 := by
      rw [hval, ite_eq_left (by rw [hbin.hL]; omega)]
    obtain ⟨t, K, hrun1, hK1, hout1⟩ :=
      sBranch_runsW hn hL0 hL2 hu6 h17 hgateS (execBlock testL17 st) g rr hB2def
        hbin.hGbW hbin.hRbW hsup0 hN0 hCb0 hbin.hCb4 hCb1 hCnt0 hAcc0 hbin.hAccW hUw
    have hone' : ((execBlock testL17 st).get rLt).val = 1 := hone
    refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.yes (by rw [hone']; norm_num) hrun1),
      ?_, ?_⟩
    · omega
    · rw [hout1, ite_eq_left h17]
  · have hlt : ¬ regVal st 1 < 18 := by rw [hbin.hL]; omega
    have hzero : regVal (execBlock testL17 st) rLt = 0 := by rw [hval, ite_eq_right hlt]
    have hzero' : ((execBlock testL17 st).get rLt).val = 0 := hzero
    obtain ⟨t, K, hrun1, hK1, hout1⟩ :=
      bndGuard_runsHigh hn hL0 hL2 hu6 hgate (execBlock testL17 st) g rr
        (GuardIn.of_mem_eq hin hmem0 hN0 hL0r) hbin0
    refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.no hzero' hrun1), ?_, ?_⟩
    · omega
    · rw [hout1, ite_eq_right h17]

/-! ## 3. The `psiOK` interface of the branch output -/

/-- On the small branch `psiOK` is exactly the conjunction the guard has to
compute there: the three common bits, the `(U')` bit and the `(S)` bit at
`u + 34` (which `lGuard_runsW` leaves in `outOK`). -/
theorem psiOK_small_iff {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ)
    (g : DNARead L) (r : Fin n → DNARead L) (h17 : L ≤ 17) :
    psiOK hn hL hL2 u g r = true ↔
      gate L u n = true ∧ primOK g = true ∧ vConjOK hn (u + 2) g r = true ∧
        uOK r = true ∧ SconjSmall hL hL2 (u + 34) n g r := by
  have hc := smallConjOK_iff hn hL hL2 (u + 34) g r
  unfold psiOK
  rw [ite_eq_left h17, ite_eq_right (by omega)]
  simp only [Bool.and_eq_true]
  tauto

/-- On the large branch `psiOK` is exactly `allOK` (gate, `(Q)`, `(V)`,
`(UM)`, primitivity and `(BND)`) together with `(U')`; `lGuard_runsW` leaves
`allOK` in `outOK`. -/
theorem psiOK_big_iff {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ)
    (g : DNARead L) (r : Fin n → DNARead L) (h18 : 18 ≤ L) :
    psiOK hn hL hL2 u g r = true ↔ allOK L n u hn hL g r = true ∧ uOK r = true := by
  unfold psiOK allOK midOK
  rw [ite_eq_right (by omega), ite_eq_left h18]
  simp only [Bool.and_eq_true]
  tauto

/-! ## 4. The layout with the scratch region below the `(BND)` table -/

/-- The address-only layout fields of `GuardIn20`, with the scratch region
moved below the `(BND)` table: `SB + 32 <= bndBase` instead of
`bndBase + 2 * GB L <= SB`.  This is the direction that can be met for every
admissible `n, L`; the fields are exactly those of `GuardIn20` (and
`GuardIn`) that constrain addresses. -/
structure ScratchBelowLayout (n L u bndBase rb gb cb qbase gBase : ℕ) : Prop where
  hLow : 17 ≤ bndBase
  hSB : SB + 32 ≤ bndBase
  hBndDisjR : bndBase + 2 * GB L ≤ rb
  hDisjG : rb + n * L ≤ gb
  hBndW : bndBase + 2 * GB L < 2 ^ width n L
  hRbW : rb + n * L + L < 2 ^ width n L
  hGbW : gb + L ≤ 2 ^ width n L
  hCbOut : cb + 4 ≤ bndBase ∨ bndBase + 2 * GB L ≤ cb
  hAcc4Out : n * L + 8 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 4
  hAcc8Out : n * L + 12 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 8
  hAccW : n * L + 12 < 2 ^ width n L
  hQOut : qbase + 9 * GQ u ≤ bndBase ∨ bndBase + 2 * GB L ≤ qbase
  hQw : qbase + 9 * GQ u < 2 ^ width n L
  hGBaseOut : gBase + 2 * L ≤ bndBase ∨ bndBase + 2 * GB L ≤ gBase
  hGw : gBase + 2 * L < 2 ^ width n L

/-- The explicit scratch-below layout: the table sits just above `SB` and
above every low region, the read and genome regions above it. -/
def scratchBelowBase (n L u : ℕ) : ℕ :=
  SB + 32 + (n * L + 16) + (2 * L + 32) + (22 + 9 * GQ u)

set_option maxHeartbeats 800000 in
/-- **The layout is not vacuous in the corrected direction.**  For every
admissible `n, L` (the `GateFacts` bundle) there are `bndBase`, `rb`, `gb`,
`cb`, `qbase`, `gBase` satisfying every address field of `GuardIn20` with the
scratch region below the table.  This is the arithmetic core of packet item
(3); it does not construct a state nor port the `Runs` theorems. -/
theorem exists_scratchBelowLayout {n L u : ℕ} (hF : GateFacts n L u) :
    ∃ bndBase rb gb cb qbase gBase : ℕ,
      ScratchBelowLayout n L u bndBase rb gb cb qbase gBase := by
  have hW := hF.hW
  have hP2 : 2 ≤ Pw n L := lePw_of_pow hW
  have hPpos : 0 < Pw n L := by omega
  have hP35 : (2 : ℕ) ^ 35 ≤ Pw n L := hF.h235
  have hP301 : 301 ≤ Pw n L := (by norm_num : 301 ≤ 2 ^ 35).trans hP35
  -- the four summand bounds
  have hSB3 : SB + 32 ≤ Pw n L ^ 3 := by
    have h1 : SB + 32 ≤ (2 : ℕ) ^ 105 := by unfold SB; norm_num
    have h2 : (2 : ℕ) ^ 105 ≤ Pw n L ^ 3 := by
      have h := Nat.pow_le_pow_left hP35 3
      rwa [show ((2 : ℕ) ^ 35) ^ 3 = 2 ^ 105 by rw [← pow_mul]] at h
    exact h1.trans h2
  have hnL2 : n * L + 16 ≤ Pw n L ^ 2 := by
    have h16 : 16 ≤ Pw n L := (by norm_num : 16 ≤ 2 ^ 35).trans hP35
    calc n * L + 16 ≤ Pw n L + Pw n L := by
          have := hF.hnLP; omega
      _ = Pw n L * 2 := by ring
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_left _ hP2
      _ = Pw n L ^ 2 := by ring
  have h2L2 : 2 * L + 32 ≤ Pw n L ^ 2 := by
    have h3 : 3 ≤ Pw n L := by omega
    calc 2 * L + 32 ≤ Pw n L + Pw n L + Pw n L := by
          have := hF.hLP
          have h32 : 32 ≤ Pw n L := le_trans (by norm_num : 32 ≤ 301) hP301
          omega
      _ = 3 * Pw n L := by ring
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul (by omega) le_rfl
      _ = Pw n L ^ 2 := by ring
  have hGQ2 : 22 + 9 * GQ u ≤ Pw n L ^ 2 := by
    have huP := hF.huP
    have hGQ : GQ u ≤ 6 * Pw n L + 25 := by
      unfold GQ
      nlinarith
    calc 22 + 9 * GQ u ≤ 22 + 9 * (6 * Pw n L + 25) := by
          exact Nat.add_le_add_left (Nat.mul_le_mul_left 9 hGQ) 22
      _ = 54 * Pw n L + 247 := by ring
      _ ≤ 55 * Pw n L := by
          have h247 : 247 ≤ Pw n L := le_trans (by norm_num : 247 ≤ 301) hP301
          omega
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul (by omega) le_rfl
      _ = Pw n L ^ 2 := by ring
  have hGB2 : 2 * GB L ≤ Pw n L ^ 2 := by
    have h32 : 32 ≤ Pw n L := le_trans (by norm_num : 32 ≤ 301) hP301
    have h32L : 32 * L ≤ Pw n L ^ 2 := by
      calc 32 * L ≤ Pw n L * Pw n L := Nat.mul_le_mul h32 hF.hLP
        _ = Pw n L ^ 2 := by ring
    have heq : 2 * GB L = 32 * (L - 1) := by unfold GB; ring
    rw [heq]
    exact (Nat.mul_le_mul_left 32 (by omega : L - 1 ≤ L)).trans h32L
  -- the table fits below the word: bndBase + 2 GB <= Pw^4
  have hbase4 : scratchBelowBase n L u + 2 * GB L ≤ Pw n L ^ 4 := by
    unfold scratchBelowBase
    have h5 : Pw n L ^ 3 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2 ≤
        Pw n L ^ 4 := by
      have h1 : Pw n L ^ 2 ≤ Pw n L ^ 3 :=
        Nat.pow_le_pow_right hPpos (by norm_num : 2 ≤ 3)
      calc Pw n L ^ 3 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2
          ≤ Pw n L ^ 3 + Pw n L ^ 3 + Pw n L ^ 3 + Pw n L ^ 3 + Pw n L ^ 3 := by omega
        _ = 5 * Pw n L ^ 3 := by ring
        _ ≤ Pw n L * Pw n L ^ 3 := Nat.mul_le_mul_right _ (by omega : 5 ≤ Pw n L)
        _ = Pw n L ^ 4 := by ring
    have hsum : SB + 32 + (n * L + 16) + (2 * L + 32) + (22 + 9 * GQ u) + 2 * GB L ≤
        Pw n L ^ 3 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2 := by
      have := hSB3
      have := hnL2
      have := h2L2
      have := hGQ2
      have := hGB2
      omega
    exact hsum.trans h5
  refine ⟨scratchBelowBase n L u, scratchBelowBase n L u + 2 * GB L,
    scratchBelowBase n L u + 2 * GB L + n * L, 17, 21, 25, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hLow
    unfold scratchBelowBase
    omega
  · -- hSB
    unfold scratchBelowBase
    omega
  · -- hBndDisjR
    omega
  · -- hDisjG
    omega
  · -- hBndW
    exact lt_of_le_of_lt hbase4 (pw_pow_lt_width (n := n) (L := L) (a := 4) (by norm_num) (by omega))
  · -- hRbW
    have h6 : Pw n L ^ 4 + n * L + L ≤ Pw n L ^ 5 := by
      have h1 : n * L + L ≤ Pw n L + Pw n L := by have := hF.hnLP; have := hF.hLP; omega
      have h2 : Pw n L ^ 4 + Pw n L ^ 4 ≤ Pw n L ^ 5 := by
        calc Pw n L ^ 4 + Pw n L ^ 4 = Pw n L ^ 4 * 2 := by ring
          _ ≤ Pw n L ^ 4 * Pw n L := Nat.mul_le_mul_left _ hP2
          _ = Pw n L ^ 5 := by ring
      have h3 : Pw n L + Pw n L ≤ Pw n L ^ 4 := by
        have h5 : Pw n L ^ 4 = Pw n L ^ 2 * Pw n L ^ 2 := by ring
        nlinarith [hP2, hPpos]
      omega
    have := hbase4
    exact lt_of_le_of_lt (show (scratchBelowBase n L u + 2 * GB L) + n * L + L ≤ Pw n L ^ 5 by omega)
      (pw_pow_lt_width (n := n) (L := L) (a := 5) (by norm_num) (by omega))
  · -- hGbW
    have h6 : Pw n L ^ 4 + n * L + L ≤ Pw n L ^ 5 := by
      have h1 : n * L + L ≤ Pw n L + Pw n L := by have := hF.hnLP; have := hF.hLP; omega
      have h2 : Pw n L ^ 4 + Pw n L ^ 4 ≤ Pw n L ^ 5 := by
        calc Pw n L ^ 4 + Pw n L ^ 4 = Pw n L ^ 4 * 2 := by ring
          _ ≤ Pw n L ^ 4 * Pw n L := Nat.mul_le_mul_left _ hP2
          _ = Pw n L ^ 5 := by ring
      have h3 : Pw n L + Pw n L ≤ Pw n L ^ 4 := by
        have h5 : Pw n L ^ 4 = Pw n L ^ 2 * Pw n L ^ 2 := by ring
        nlinarith [hP2, hPpos]
      omega
    have := hbase4
    exact le_of_lt (lt_of_le_of_lt
      (show (scratchBelowBase n L u + 2 * GB L) + n * L + L ≤ Pw n L ^ 5 by omega)
      (pw_pow_lt_width (n := n) (L := L) (a := 5) (by norm_num) (by omega)))
  · -- hCbOut
    exact Or.inl (by unfold scratchBelowBase; omega)
  · -- hAcc4Out
    exact Or.inl (by unfold scratchBelowBase; omega)
  · -- hAcc8Out
    exact Or.inl (by unfold scratchBelowBase; omega)
  · -- hAccW
    have : n * L + 12 ≤ Pw n L ^ 2 := by
      calc n * L + 12 ≤ Pw n L + Pw n L := by have := hF.hnLP; omega
        _ = Pw n L * 2 := by ring
        _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_left _ hP2
        _ = Pw n L ^ 2 := by ring
    exact lt_of_le_of_lt this (pw_pow_lt_width (n := n) (L := L) (a := 2) (by norm_num) (by omega))
  · -- hQOut
    exact Or.inl (by unfold scratchBelowBase; omega)
  · -- hQw
    have : 21 + 9 * GQ u ≤ Pw n L ^ 2 := by
      have := hGQ2
      omega
    exact lt_of_le_of_lt this (pw_pow_lt_width (n := n) (L := L) (a := 2) (by norm_num) (by omega))
  · -- hGBaseOut
    exact Or.inl (by unfold scratchBelowBase; omega)
  · -- hGw
    have : 25 + 2 * L ≤ Pw n L ^ 2 := by
      have := h2L2
      omega
    exact lt_of_le_of_lt this (pw_pow_lt_width (n := n) (L := L) (a := 2) (by norm_num) (by omega))

/-! ## 2. The accumulator/scratch clash at the fixed `SB` -/

/-- The fixed scratch cell `SB + 3` and the letter accumulator at `n L + 4`
collide when `n L = SB - 1`: `GuardIn20High` then demands two values of the
same memory cell.  This is why `SB` has to depend on the word width. -/
theorem GuardIn20High.not_of_acc_clash {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    {st : State (width n L)}
    {g : DNARead L} {rr : Fin n → DNARead L}
    (hin : GuardIn20High st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (h : SB + 3 = n * L + 4) (hsum : letterSum rr 0 ≠ n * L + 4) : False := by
  have h1 : memVal st (SB + 3) = n * L + 4 := hin.hNL4
  rw [h] at h1
  have hlt : letterSum rr 0 < 2 ^ width n L :=
    lt_of_le_of_lt (letterSum_le rr 0) (by have := hin.hRbW; omega)
  have h2 : memVal st (n * L + 4) = letterSum rr 0 := by
    unfold memVal
    simpa [encode_exact (width n L) (letterSum rr 0) hlt] using congrArg Fin.val (hin.hAcc.1 0)
  exact hsum (h2.symm.trans h1)

/-- The clash is realizable: for `n = 1`, `L = 2 ^ 100 - 1` and the constant
read of letter `1`, no `GuardIn20High` bundle is inhabited, although
`L >= 2` and `n >= 1`.  (The statement is uniform in `u` and the table bases;
the bundle is a hypothesis of every `RAM25` endpoint.) -/
theorem GuardIn20High.not_inhabited_at (u : ℕ) :
    ¬ ∃ (st : State (width 1 (2 ^ 100 - 1))) (B2 rb gb cb gBase qbase bndBase : ℕ)
        (g : DNARead (2 ^ 100 - 1)),
      GuardIn20High st (2 ^ 100 - 1) 1 u B2 rb gb cb gBase qbase bndBase g
        (fun _ _ => (1 : DNA)) := by
  rintro ⟨st, B2, rb, gb, cb, gBase, qbase, bndBase, g, hin⟩
  have h : SB + 3 = 1 * (2 ^ 100 - 1) + 4 := by unfold SB; norm_num
  have hsum : letterSum (L := 2 ^ 100 - 1) (n := 1) (fun _ _ => (1 : DNA)) (0 : DNA) ≠
      1 * (2 ^ 100 - 1) + 4 := by
    have h0 : letterSum (L := 2 ^ 100 - 1) (n := 1) (fun _ _ => (1 : DNA)) (0 : DNA) = 0 := by
      simp [letterSum, readCount]
    rw [h0]
    norm_num
  exact GuardIn20High.not_of_acc_clash (n := 1) (L := 2 ^ 100 - 1) hin h hsum

end AssemblyP1.Noisy5BLGuardRAM25
