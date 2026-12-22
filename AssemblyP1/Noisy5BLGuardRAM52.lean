import AssemblyP1.Noisy5BLGuardRAM51

/-!
# `B2` is read only on the small-`L` branch: the fit is not a pipeline input
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM51.lean` left the word fit
`B2Fits n L` (`2 * 56 ^ (L - 1) < 2 ^ width n L`) as the conditional
hypothesis of the global guard theorem `e43_global_runsW_cond`, and proved it
for `L <= 97` (width) and `L <= 135` (gate).  It also proved that the fit is
*intrinsic to the statistic* `diffSmall` (`diffSmall_den_eq`,
`den_lt_width_implies_b2Fits`).  This module refines that picture
operationally:

* the `(S)` chain, the only consumer of the value `B2` in low cell `2`, runs
  only when `L <= 17` (`lGuard_runs_big`: for `18 <= L` the `lGuardCodeW`
  branch takes the `(BND)` path, which never reads cell `2`);
* `b2Code_runs_any` runs the `56 ^ (L - 1)` loop at *any* width: the loop
  counter is independent of the running product, so the program terminates
  in `6 L + 11` steps even when `B2` overflows the word (the stored value is
  then a residue, which the `L >= 18` branch never reads);
* consequently the whole pipeline `b2Code; letterAccCode; qTabCode;
  preCodeW; e43CodeW` runs in `O(nL)` with `C = 803542` for `18 <= L`
  (`e43_global_runsW52`), and with the setup in `C = 803843`
  (`e43_global_runsW52_of_setup`), with **no** `B2Fits` hypothesis;
* combined with the `L <= 97` branch of q55 (`e43_global_runsW_small97`),
  `e43_global_runsW_all` gives the unconditional statement for every `L`.

The fit is *not* provable in general (`gate135_sharp` shows it false at
`L = 136`); what this module shows is that the pipeline theorem does not
need it, so no multi-word or modular arithmetic is required for E43.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM52

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val
  regVal_execBlock_of_preserves mem_execBlock_of_all preserves_of_all)
open AssemblyP1.Noisy5BLGuardRAM4 (mov_val)
open AssemblyP1.Noisy5BLGuardRAM6 (Runs.mem_eq)
open AssemblyP1.Noisy5BLGuardRAM11 (if_eq_if)
open AssemblyP1.Noisy5BLGuardRAM14 (rL)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def memVal_store_same memVal_store_other
  lt_pow_width one_lt_pow_width SupIn b2_lt_width)
open AssemblyP1.Noisy5BLGuardRAM19 (cellRb cellGb cellN outOK)
open AssemblyP1.Noisy5BLGuardRAM22 (testL17 testL17_runs testL17_val rLt)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw SBw_add_lt_width nL_lt_SBw)
open AssemblyP1.Noisy5BLGuardRAM30 (GuardIn20W GuardInW LayoutW cbW qBaseW gBaseW rbW
  gbW bndBaseW guardState layoutW_facts nL_ge le_two_pow)
open AssemblyP1.Noisy5BLGuardRAM33 (lGuardCodeW lGuard_runsW bigCodeW bigCode_runsW
  bndGuard_runsW bndGuardCodeW GuardIn20W.of_mem_eq GuardInW.of_mem_eq uSetupW
  uSetupW_length uSetupW_spec)
open AssemblyP1.Noisy5BLGuardRAM (uCode uCode_runs uWordFits_of_gate uStatFits_of_gate
  uOK_value rN rSumBase rSqBase regVal_of_preserves AccMem ReadsFlat)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM19 (failCode fail_runs fail_val ldList ldList_length
  ldList_preserves)
open AssemblyP1.Noisy5BLGuardRAM26 (uCode_preserves_zero_one)
open AssemblyP1.Noisy5BLGuardRAM21 (allOK)
open AssemblyP1.Noisy5BLGuardRAM34 (e43CodeW e43_runsW smallCodeW smallCode_runsW)
open AssemblyP1.Noisy5BLGuardRAM37 (DataDisj guardIn20W_frame regVal_zero_one_of_runs
  PassFrame readsFlat_frame genomeFlat_frame frame_scratch frame_below_cb accMem_frame
  qTabMem_frame supIn_frame mem_eq_of_memVal_eq)
open AssemblyP1.Noisy5BLGuardRAM39 (letterAccCode letterAcc_runs
  letterPassAt_runs_frame letterSetup letterSetup_runs_of zeroAll zeroAll_runs ldList_runs_of
  dataDisj_layout regVal_zeroAll_of)
open AssemblyP1.Noisy5BLGuardRAM41 (b2Code b2Code_runs b2Code_runs_small rKB rAccB rC56
  rAdr b2Setup b2Body b2Loop b2Store b2Setup_length b2Body_length b2Store_length)
open AssemblyP1.Noisy5BLGuardRAM42 (rG rGptr rGr rGt rU2 rCard qTabMem_iff)
open AssemblyP1.Noisy5BLGuardRAM43 (rQBase rNine qBody qAdv QInv QInv_zero QInv_step
  qTabMem_of_QInv qtab_out qPreCode_runs qPreCode_written_sub qReadAdv_runs
  readsFlat_of_memEqExcept reads_disj_qtab regVal_of_run_frame preserves_of_subset
  MemEqExcept memEqExcept_trans memEqExcept_weaken memEqExcept_refl)
open AssemblyP1.Noisy5BLGuardRAM44 (qTabLoad qTabArith qTabCode qTabLoop qTabCode_runs
  qTab_pre_bundle_runs qTabLoop_aux qTabLoop_runs qBody_runs QInv_frame qTabLoad_runs
  qTabArith_runs)
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.Noisy5BLGuardRAM45 (GuardInW0 GuardIn20W0 globalCode e43_global_runsW
  preCode pre_cost_bound qTabCode_memEqExcept not_regions_SBw not_regions_low not_gbase_region_of_ge
  not_cb_region_of_ge not_acc_of_ge not_qtab_of_ge not_qtab_of_ge_end not_qtab_low)
open AssemblyP1.Noisy5BLGuardRAM47 (Src valCode cellCode cellValue flat specs offsets
  prepCode prep_runs)
open AssemblyP1.Noisy5BLGuardRAM48 (offsets48 specs48 specs48_fst hOffNe11_48 hOffLe48
  scratch_runs48)
open AssemblyP1.Noisy5BLGuardRAM49 (setupCode49 btCode_runs flat_specs48_length)
open AssemblyP1.Noisy5BLGuardRAM50 (GuardIn20W1 GuardIn20Pre50 setup_runs50 e43_global_runsW1
  e43_global_runsW_small1 of_mem_eq_at_two1 guardIn20W_frame_of1
  letterAcc_reduced_runs1)
open AssemblyP1.Noisy5BLGuardRAM51 (e43_global_runsW_small97)
open AssemblyP1.Noisy5BLGuardRAM36 (preCodeW preCodeW_runs)
open AssemblyP1.Noisy5BLGuardPsi (GQ qGroup qStart qStop gate ceilLog2)
open AssemblyP1.Noisy5BLGuardQ7 (gateSmall)
open AssemblyP1.Noisy5BLGuardRAM26 (gateSmall_at_u34_of_gate)
open AssemblyP1.Noisy5BLGuardRAM24 (psiOK_big_iff)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum psiOK)
open AssemblyP1.CleanRAMRegisterFrame (preserves preservesInstr preserves_block run_frame)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.ResearchQuestions (DNA DNARead)

/-- The `B2` loop's constant-one register (register `2`), disambiguated from
the guard's own `rOne`. -/
abbrev b2One : Reg := AssemblyP1.Noisy5BLGuardRAM41.rOne

/-! ## 1. The `B2` loop without a word fit -/

/-- One iteration of the `B2` loop without any value hypothesis: the counter
decrements and everything but the counter and the running product is
preserved.  The product is not tracked (it may overflow the word). -/
theorem b2Body_runs_any {w : ℕ} (s : State w) (k : ℕ)
    (hK : regVal s rKB = k + 1) (hC : regVal s rC56 = 56) (hOne : regVal s b2One = 1) :
    ∃ t, Runs (block b2Body) s t 5 ∧ regVal t rKB = k ∧ regVal t rC56 = 56 ∧
      regVal t b2One = 1 ∧ (∀ r : Reg, r ∉ [rKB, rAccB] → regVal t r = regVal s r) ∧
      t.mem = s.mem := by
  let s1 := (Instr.bin .mul rAccB rAccB rC56).exec s
  let s2 := (Instr.bin .sub rKB rKB b2One).exec s1
  have hrun : Runs (block b2Body) s s2 5 := by
    have h := block_runs b2Body s
    have he : execBlock b2Body s = s2 := rfl
    rw [he, b2Body_length] at h
    exact h
  have hK1 : regVal s1 rKB = k + 1 :=
    (regVal_execBlock_of_preserves [Instr.bin .mul rAccB rAccB rC56] s rKB (by decide)).trans hK
  have hOne1 : regVal s1 b2One = 1 :=
    (regVal_execBlock_of_preserves [Instr.bin .mul rAccB rAccB rC56] s b2One (by decide)).trans hOne
  have hC1 : regVal s1 rC56 = 56 :=
    (regVal_execBlock_of_preserves [Instr.bin .mul rAccB rAccB rC56] s rC56 (by decide)).trans hC
  have hK2 : regVal s2 rKB = k := by
    have h := bin_sub_val s1 rKB rKB b2One (k + 1) 1 hK1 hOne1
    show regVal s2 rKB = k
    rw [h]
    omega
  have hOne2 : regVal s2 b2One = 1 :=
    (regVal_execBlock_of_preserves [Instr.bin .sub rKB rKB b2One] s1 b2One (by decide)).trans hOne1
  have hC2 : regVal s2 rC56 = 56 :=
    (regVal_execBlock_of_preserves [Instr.bin .sub rKB rKB b2One] s1 rC56 (by decide)).trans hC1
  have hFr : ∀ r : Reg, r ∉ [rKB, rAccB] → regVal s2 r = regVal s r := by
    intro r hr
    have hr' : r ≠ rKB ∧ r ≠ rAccB := by
      simpa only [List.mem_cons, List.mem_nil_iff, or_false, not_or] using hr
    have h2 : regVal s2 r = regVal s1 r :=
      regVal_execBlock_of_preserves [Instr.bin .sub rKB rKB b2One] s1 r (by
        intro i hi
        simp only [List.mem_singleton] at hi
        subst hi
        exact hr'.1)
    have h1 : regVal s1 r = regVal s r :=
      regVal_execBlock_of_preserves [Instr.bin .mul rAccB rAccB rC56] s r (by
        intro i hi
        simp only [List.mem_singleton] at hi
        subst hi
        exact hr'.2)
    exact h2.trans h1
  have hMem : s2.mem = s.mem := mem_execBlock_of_all b2Body s (by decide)
  exact ⟨s2, hrun, hK2, hC2, hOne2, hFr, hMem⟩

/-- **The exponentiation loop terminates at any width.**  From `rKB = k`,
`rC56 = 56` and `b2One = 1` the countdown loop runs `6 k + 1` steps and leaves
`rKB = 0`, preserving `rC56`, `b2One`, every register outside `[rKB, rAccB]`
and the memory.  No word fit is needed: the control flow depends only on the
counter. -/
theorem b2Loop_runs_any {w : ℕ} (s : State w) (k : ℕ) (hK : regVal s rKB = k)
    (hC : regVal s rC56 = 56) (hOne : regVal s b2One = 1) :
    ∃ t, Runs b2Loop s t (6 * k + 1) ∧ regVal t rKB = 0 ∧ regVal t rC56 = 56 ∧
      regVal t b2One = 1 ∧ (∀ r : Reg, r ∉ [rKB, rAccB] → regVal t r = regVal s r) ∧
      t.mem = s.mem := by
  induction k generalizing s with
  | zero =>
      have h0 : regVal s rKB = 0 := by rw [hK]
      exact ⟨s, Runs.done h0, h0, hC, hOne, fun r _ => rfl, rfl⟩
  | succ k ih =>
      obtain ⟨t1, hbody, hK1, hC1, hOne1, hFr1, hMem1⟩ :=
        b2Body_runs_any s k hK hC hOne
      have hne : regVal s rKB ≠ 0 := by rw [hK]; omega
      obtain ⟨t2, hrest, hK2, hC2, hOne2, hFr2, hMem2⟩ := ih t1 hK1 hC1 hOne1
      refine ⟨t2, ?_, hK2, hC2, hOne2, ?_, hMem2.trans hMem1⟩
      · have hc : 1 + 5 + (6 * k + 1) = 6 * (k + 1) + 1 := by ring
        exact hc ▸ Runs.more hne hbody hrest
      · intro r hr
        exact (hFr2 r hr).trans (hFr1 r hr)

/-- **`b2Code` runs at any width.**  From `rL = L` with `1 <= L` and
`56 < 2 ^ w`, the program `b2Code` runs in `6 L + 11` steps, preserves
registers `0` and `1`, and changes no memory outside cell `2`.  Nothing is
claimed about the value written to cell `2`: when `B2` overflows the word it
is the residue `B2 % 2 ^ w`. -/
theorem b2Code_runs_any {w : ℕ} (s : State w) (L : ℕ) (hL1 : 1 ≤ L)
    (hw : 56 < 2 ^ w) (hL : regVal s rL = L) :
    ∃ t, Runs b2Code s t (6 * L + 11) ∧ regVal t 0 = regVal s 0 ∧
      regVal t 1 = regVal s 1 ∧ (∀ x, x < 2 ^ w → x ≠ 2 → memVal t x = memVal s x) := by
  have h1w : 1 < 2 ^ w := by omega
  let s1 := execBlock b2Setup s
  have hSetup : Runs (block b2Setup) s s1 9 := by
    have h := block_runs b2Setup s
    have he : execBlock b2Setup s = s1 := rfl
    rw [he, b2Setup_length] at h
    exact h
  have hMemA : s1.mem = s.mem := mem_execBlock_of_all b2Setup s (by decide)
  have hOne1 : regVal s1 b2One = 1 := by
    have htail : regVal s1 b2One =
        regVal (execBlock [Instr.bin .sub rKB rL b2One, Instr.imm rC56 56,
          Instr.imm rAccB 2] ((Instr.imm b2One 1).exec s)) b2One := rfl
    rw [htail, regVal_execBlock_of_preserves _ _ b2One (by decide)]
    exact imm_val s b2One 1 h1w
  have hK1 : regVal s1 rKB = L - 1 := by
    have hmid : regVal s1 rKB =
        regVal (execBlock [Instr.imm rC56 56, Instr.imm rAccB 2]
          ((Instr.bin .sub rKB rL b2One).exec (execBlock [Instr.imm b2One 1] s))) rKB := rfl
    rw [hmid, regVal_execBlock_of_preserves _ _ rKB (by decide)]
    have hL' : regVal (execBlock [Instr.imm b2One 1] s) rL = L :=
      (regVal_execBlock_of_preserves _ _ rL (by decide)).trans hL
    have hOne' : regVal (execBlock [Instr.imm b2One 1] s) b2One = 1 :=
      imm_val s b2One 1 h1w
    exact bin_sub_val _ rKB rL b2One L 1 hL' hOne'
  have hC1 : regVal s1 rC56 = 56 := by
    have htail : regVal s1 rC56 =
        regVal (execBlock [Instr.imm rAccB 2]
          ((Instr.imm rC56 56).exec (execBlock [Instr.imm b2One 1,
            Instr.bin .sub rKB rL b2One] s))) rC56 := rfl
    rw [htail, regVal_execBlock_of_preserves _ _ rC56 (by decide)]
    exact imm_val _ rC56 56 hw
  obtain ⟨s2, hLoop, _hK2, _hC2, _hOne2, hFr2, hMem2⟩ :=
    b2Loop_runs_any s1 (L - 1) hK1 hC1 hOne1
  let t0 := (Instr.imm rAdr 2).exec s2
  let s3 := (Instr.store rAdr rAccB).exec t0
  have hStore : Runs (block b2Store) s2 s3 5 := by
    have h := block_runs b2Store s2
    have he : execBlock b2Store s2 = s3 := rfl
    rw [he, b2Store_length] at h
    exact h
  have hAdr0 : regVal t0 rAdr = 2 := imm_val s2 rAdr 2 (by omega)
  have hMem3out : ∀ x, x < 2 ^ w → x ≠ 2 → memVal s3 x = memVal s2 x := by
    intro x hx hx2
    have h := memVal_store_other t0 rAdr rAccB 2 (regVal t0 rAccB) x hAdr0 rfl hx2 hx
    rwa [show memVal t0 x = memVal s2 x from rfl] at h
  have hR0 : regVal s3 0 = regVal s 0 := by
    have h3 : regVal s3 0 = regVal s2 0 :=
      regVal_execBlock_of_preserves b2Store s2 0 (by decide)
    have h2 : regVal s2 0 = regVal s1 0 := hFr2 0 (by decide)
    have h1 : regVal s1 0 = regVal s 0 :=
      regVal_execBlock_of_preserves b2Setup s 0 (by decide)
    rw [h3, h2, h1]
  have hR1 : regVal s3 1 = regVal s 1 := by
    have h3 : regVal s3 1 = regVal s2 1 :=
      regVal_execBlock_of_preserves b2Store s2 1 (by decide)
    have h2 : regVal s2 1 = regVal s1 1 := hFr2 1 (by decide)
    have h1 : regVal s1 1 = regVal s 1 :=
      regVal_execBlock_of_preserves b2Setup s 1 (by decide)
    rw [h3, h2, h1]
  have hFrame : ∀ x, x < 2 ^ w → x ≠ 2 → memVal s3 x = memVal s x := by
    intro x hx hx2
    rw [hMem3out x hx hx2]
    have h2 : memVal s2 x = memVal s1 x := by
      show (s2.mem (encode w x)).val = (s1.mem (encode w x)).val
      rw [hMem2]
    have h1 : memVal s1 x = memVal s x := by
      show (s1.mem (encode w x)).val = (s.mem (encode w x)).val
      rw [hMemA]
    rw [h2, h1]
  have h0 := Runs.seq hSetup (Runs.seq hLoop hStore)
  have hc : 1 + 9 + (1 + (6 * (L - 1) + 1) + 5) = 6 * L + 11 := by omega
  exact ⟨s3, hc ▸ h0, hR0, hR1, hFrame⟩

/-! ## 2. The `L`-conditional guard for `18 <= L` never reads cell `2` -/

/-- **The big branch of the `L`-conditional guard.**  For `18 <= L` the
`lGuardCodeW` test takes the `(BND)` path, which reads neither the low cell
`2` nor any field of `SupIn`: only `GuardIn20W` is needed.  The output is
stated in the same `L`-conditional form as `lGuard_runsW`, whose small case is
then unreachable. -/
theorem lGuard_runs_big {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu6 : 6 ≤ u)
    (hgate : gate L u n = true) (h18 : 18 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) :
    ∃ t K, Runs (lGuardCodeW n L) st t K ∧ K ≤ 400000 * (n * L + 1) ∧
      regVal t outOK = (if L ≤ 17 then
          (if AssemblyP1.Noisy5BLGuardQ7.SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)
        else (if AssemblyP1.Noisy5BLGuardRAM21.allOK L n u hn hL0 g rr then 1 else 0)) := by
  have hrun0 := testL17_runs st
  have hmem0 : (execBlock testL17 st).mem = st.mem :=
    AssemblyP1.Noisy5BLGuardRAM2.mem_execBlock_of_all testL17 st (by decide)
  have hN0 : regVal (execBlock testL17 st) 0 = n :=
    (AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves testL17 st 0 (by decide)).trans
      hbin.hN
  have hL0r : regVal (execBlock testL17 st) 1 = L :=
    (AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves testL17 st 1 (by decide)).trans
      hbin.hL
  have hbin0 : GuardIn20W (execBlock testL17 st) L n u B2 rb gb cb gBase qbase bndBase g rr :=
    GuardIn20W.of_mem_eq hbin hmem0 hN0 hL0r
  have hval := testL17_val st
  have hlt : ¬ regVal st 1 < 18 := by rw [hbin.hL]; omega
  have hzero : regVal (execBlock testL17 st) rLt = 0 := by rw [hval, ite_eq_right hlt]
  have hzero' : ((execBlock testL17 st).get rLt).val = 0 := hzero
  obtain ⟨t, K, hrun1, hK1, hout1⟩ :=
    bndGuard_runsW hLa hn hL0 hL2 hu6 hgate (execBlock testL17 st) g rr hbin0
  refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.no hzero' hrun1), ?_, ?_⟩
  · have hA : 1 ≤ n * L + 1 := by omega
    omega
  · rw [hout1]
    rw [ite_eq_right (by omega : ¬ L ≤ 17)]

/-- **The large-`L` assembly without any hypothesis on cell `2`.**  This is
`bigCode_runsW` with the `SupIn` and `B2 = 2 * 56 ^ (L - 1)` hypotheses
removed: at `18 <= L` the `(S)` chain is unreachable, so the value of `B2`
is never read. -/
theorem bigCode_runsW52 {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u)
    (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (h18 : 18 ≤ L) :
    ∃ t K, Runs (bigCodeW n L) st t K ∧ K ≤ 800000 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0) := by
  have hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr := hbin.toGuardInW
  have hrun0 : Runs (block (ldList (uSetupW n L))) st
      (execBlock (ldList (uSetupW n L)) st) 13 := by
    have h := AssemblyP1.CleanRAMMachine.block_runs (ldList (uSetupW n L)) st
    rw [show 2 * (ldList (uSetupW n L)).length + 1 = 13 by
      rw [ldList_length, uSetupW_length]] at h
    exact h
  obtain ⟨hOne, hSumB, hSqB, hmem0⟩ := uSetupW_spec hLa st hin
  have hN0 : regVal (execBlock (ldList (uSetupW n L)) st) rN = n :=
    (regVal_of_preserves hrun0
      (ldList_preserves (uSetupW n L) (r := rN) (by decide)
        (by simp [uSetupW]; decide))).trans hin.hN
  have hL0r : regVal (execBlock (ldList (uSetupW n L)) st) rL = L :=
    (regVal_of_preserves hrun0
      (ldList_preserves (uSetupW n L) (r := rL) (by decide)
        (by simp [uSetupW]; decide))).trans hin.hL
  have hAcc0 : AccMem (execBlock (ldList (uSetupW n L)) st) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    obtain ⟨hA1, hA2⟩ := hin.hAcc
    constructor
    · intro a; rw [hmem0]; exact hA1 a
    · intro a; rw [hmem0]; exact hA2 a
  have wf := uWordFits_of_gate hgate hL2 hu3
  have sf := uStatFits_of_gate hgate hL2 hu3 rr
  obtain ⟨t1, hrunU, hOK1, hmem1⟩ :=
    uCode_runs (execBlock (ldList (uSetupW n L)) st) rr (n * L + 4) (n * L + 8)
      hN0 hL0r hOne hSumB hSqB hAcc0
      (by have := wf.hlayout; omega) (by have := wf.hlayout; omega)
      wf.h4w wf.hw1 wf.hw2 sf.hsfit sf.hqfit sf.hsqmul sf.hS1 sf.hS2
      sf.hfit1 wf.h180 sf.hfit2 sf.hfit3 sf.hfit4 sf.hfit5 wf.h37 sf.hfit6 sf.hfit7
  have hOK : regVal t1 outOK = (if AssemblyP1.Noisy5BLGuardExact.uOK rr then 1 else 0) := by
    rw [hOK1]
    exact uOK_value (by omega) rr
  have hN1 : regVal t1 rN = n :=
    (regVal_of_preserves hrunU AssemblyP1.Noisy5BLGuardRAM26.uCode_preserves_zero_one.1).trans hN0
  have hL1 : regVal t1 rL = L :=
    (regVal_of_preserves hrunU AssemblyP1.Noisy5BLGuardRAM26.uCode_preserves_zero_one.2).trans hL0r
  have hmem : t1.mem = st.mem := hmem1.trans hmem0
  have hbin1 : GuardIn20W t1 L n u B2 rb gb cb gBase qbase bndBase g rr :=
    GuardIn20W.of_mem_eq hbin hmem hN1 hL1
  cases hu : AssemblyP1.Noisy5BLGuardExact.uOK rr with
  | false =>
    have hz : (t1.get outOK).val = 0 := hOK.trans (by simp [hu])
    have hrunB : Runs (.branch outOK (lGuardCodeW n L) failCode) t1
        (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hz (fail_runs t1)
    refine ⟨_, _, Runs.seq hrun0 (Runs.seq hrunU hrunB), by omega, ?_⟩
    rw [fail_val]
    have hpsi : ¬ psiOK hn hL0 hL2 u g rr = true := by
      intro hp
      have := (psiOK_big_iff hn hL0 hL2 u g rr h18).mp hp
      rw [hu] at this
      exact Bool.noConfusion this.2
    rw [ite_eq_right hpsi]
  | true =>
    have ho : (t1.get outOK).val = 1 := hOK.trans (by simp [hu])
    obtain ⟨t2, K, hrunL, hKL, hout⟩ :=
      lGuard_runs_big hLa hn hL0 hL2 hu6 hgate h18 t1 g rr hbin1
    have hrunB : Runs (.branch outOK (lGuardCodeW n L) failCode) t1 t2 (1 + K) :=
      Runs.yes (by rw [ho]; norm_num) hrunL
    refine ⟨t2, 1 + 13 + (1 + 111 + (1 + K)), Runs.seq hrun0 (Runs.seq hrunU hrunB),
      by omega, ?_⟩
    rw [hout, ite_eq_right (by omega)]
    have hiff : psiOK hn hL0 hL2 u g rr = true ↔
        allOK L n u hn hL0 g rr = true := by
      rw [psiOK_big_iff hn hL0 hL2 u g rr h18]
      simp [hu]
    exact (if_eq_if hiff).symm

/-! ## 3. The `L`-conditional guard from a cell `2` value that is exact on `L <= 17` -/

/-- The static input facts `SupIn` of the `(S)` chain, from `GuardIn20W` and
the low cell `2`.  Only the small-`L` branch needs this bundle. -/
theorem supIn_at {n L u B2 : ℕ} {st : State (width n L)} {g : DNARead L}
    {rr : Fin n → DNARead L} (hLa : LayoutW n L u)
    (hbin : GuardIn20W st L n u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr)
    (h2 : memVal st 2 = B2) :
    SupIn st L n u B2 (rbW n L u) (gbW n L u) g rr :=
  { hL := hbin.hL
    h8r := by have := hLa.hrbSB; omega
    h8g := by have := hLa.hgbSB; omega
    hReads := hbin.hReads
    hGenome := hbin.hGenome
    hN := hbin.hMem0
    hU := hbin.hU
    hB2 := h2
    hRb := hbin.hMemRb
    hGb := hbin.hMemGb }

/-- **E43 at `SBw n L`, with the fit only where it is read.**  This is
`e43_runsW` with `SupIn` replaced by its only missing ingredient: the value of
low cell `2`, assumed exact only on `L <= 17`.  For `18 <= L` the `(BND)`
branch never reads cell `2`. -/
theorem e43_runsW52 {L n u : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u)
    (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hbin : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr)
    (h2 : L ≤ 17 → memVal st 2 = 2 * 56 ^ (L - 1))
    (hCb1 : 1 < cbW) (hG6 : 6 ≤ gBaseW n L u) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs (e43CodeW n L) st t K ∧ K ≤ 800008 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0) := by
  have hrun0 := testL17_runs st
  have hmem0 : (execBlock testL17 st).mem = st.mem :=
    AssemblyP1.Noisy5BLGuardRAM2.mem_execBlock_of_all testL17 st (by decide)
  have hN0 : regVal (execBlock testL17 st) 0 = n :=
    (AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves testL17 st 0 (by decide)).trans
      hbin.hN
  have hL0r : regVal (execBlock testL17 st) 1 = L :=
    (AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves testL17 st 1 (by decide)).trans
      hbin.hL
  have hbin0 : GuardIn20W (execBlock testL17 st) L n u (2 * 56 ^ (L - 1))
      (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr :=
    GuardIn20W.of_mem_eq hbin hmem0 hN0 hL0r
  have hval := testL17_val st
  by_cases h17 : L ≤ 17
  · have h2' : memVal (execBlock testL17 st) 2 = 2 * 56 ^ (L - 1) := by
      unfold memVal
      rw [hmem0]
      exact h2 h17
    have hsup0 : SupIn (execBlock testL17 st) L n u (2 * 56 ^ (L - 1))
        (rbW n L u) (gbW n L u) g rr :=
      supIn_at hLa hbin0 h2'
    have hone : regVal (execBlock testL17 st) rLt = 1 := by
      rw [hval, ite_eq_left (by rw [hbin.hL]; omega)]
    obtain ⟨t, K, hrun1, hK1, hout1⟩ :=
      smallCode_runsW hLa hn hL0 hL2 hu3 hu6 h17 hgate hgateS (execBlock testL17 st) g rr
        rfl hbin0 hsup0 hCb1 hG6 hUw
    have hone' : ((execBlock testL17 st).get rLt).val = 1 := hone
    refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.yes (by rw [hone']; norm_num) hrun1),
      ?_, hout1⟩
    have hA : 1 ≤ n * L + 1 := by omega
    omega
  · have h18 : 18 ≤ L := by omega
    have hzero : regVal (execBlock testL17 st) rLt = 0 := by
      rw [hval, ite_eq_right (by rw [hbin.hL]; omega)]
    have hzero' : ((execBlock testL17 st).get rLt).val = 0 := hzero
    obtain ⟨t, K, hrun1, hK1, hout1⟩ :=
      bigCode_runsW52 hLa hn hL0 hL2 hu3 hu6 hgate (execBlock testL17 st) g rr hbin0 h18
    refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.no hzero' hrun1), ?_, hout1⟩
    have hA : 1 ≤ n * L + 1 := by omega
    omega

/-! ## 4. The global pipeline without the word fit -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- **E43 globally for `18 <= L`, with no word-fit hypothesis.**  At the
concrete layout and gate facts, from the reduced bundle `GuardIn20W1` (no
`hAcc`, no `hQTab`) the whole pipeline
`b2Code; letterAccCode; qTabCode; preCodeW; e43CodeW` runs in at most
`803542 (nL + 1)` steps and outputs `psiOK`.  Unlike `e43_global_runsW1`,
this needs no word fit for `B2`: at `18 <= L` the value in low cell `2` is
never read (`e43_runsW52`), and `b2Code` runs at any width
(`b2Code_runs_any`). -/
theorem e43_global_runsW52 {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) (h18 : 18 ≤ L)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (h : GuardIn20W1 st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) :
    ∃ t K, Runs (globalCode n L) st t K ∧ K ≤ 803542 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  have hLa := layoutW_facts hF hL2
  have hnL : 17 ≤ n * L := nL_ge hF.hW hL2 hF.hLN
  have hd : DataDisj n L u cbW (gBaseW n L u) (qBaseW n L) (rbW n L u) (gbW n L u) :=
    dataDisj_layout hLa hnL
  have hCbNL := hd.hCbNL
  have hAccG := hd.hAccGBase
  have hScratchG := hd.hScratchGBase
  have hGBaseRb := hd.hGBaseRb
  have hGBaseGb := hd.hGBaseGb
  have hCbGBase := hd.cbGBase
  have hCbQBase := hd.cbQBase
  have hQBaseG := hd.hQBaseGBase
  have hCb5 := hd.hCb5
  have hcb17 : cbW = 17 := rfl
  have hq16 : qBaseW n L = n * L + 16 := rfl
  have hgBase : gBaseW n L u = n * L + 16 + 9 * GQ u := rfl
  have hSBfar : ∀ k, k < 32 →
      ¬(gBaseW n L u ≤ SBw n L + k ∧ SBw n L + k < gBaseW n L u + L) ∧
      ¬(cbW ≤ SBw n L + k ∧ SBw n L + k < cbW + 4) ∧
      ¬(n * L + 4 ≤ SBw n L + k ∧ SBw n L + k < n * L + 12) :=
    fun k hk => not_regions_SBw hLa hk
  have hLowfar : ∀ k, k < cbW →
      ¬(gBaseW n L u ≤ k ∧ k < gBaseW n L u + L) ∧
      ¬(cbW ≤ k ∧ k < cbW + 4) ∧
      ¬(n * L + 4 ≤ k ∧ k < n * L + 12) :=
    fun k hk => not_regions_low hnL hk
  -- (1) `B2` in cell 2
  obtain ⟨s1, hb2, h0b2, h1b2, hfrb2⟩ :=
    b2Code_runs_any st L (by omega) (lt_pow_width (by norm_num)) h.hL
  have h1 : GuardIn20W1 s1 L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr :=
    of_mem_eq_at_two1 hLa h hfrb2 (by rw [h0b2, h.hN]) (by rw [h1b2, h.hL])
  -- (2) the letter pass
  obtain ⟨s2, hLet, hAcc2, hCnt2, hN2, hL2r, hFrame2⟩ :=
    letterAcc_reduced_runs1 hLa (uWordFits_of_gate hgate hL2 hu3) hnL h1
  -- (3) the `(Q)` table
  have hReads2 : ReadsFlat s2 (rbW n L u) rr := by
    intro i j
    have hx : rbW n L u + i.val * L + j.val < 2 ^ width n L := by
      have hlt : i.val * L + j.val < n * L := by
        calc i.val * L + j.val < i.val * L + L := by omega
          _ = (i.val + 1) * L := by ring
          _ ≤ n * L := Nat.mul_le_mul_right _ (by omega)
      have := h1.hRbW
      omega
    have hacc : ¬(n * L + 4 ≤ rbW n L u + i.val * L + j.val ∧
        rbW n L u + i.val * L + j.val < n * L + 12) := by
      have := hGBaseRb
      have := hAccG
      omega
    calc s2.mem (encode (width n L) (rbW n L u + i.val * L + j.val))
        = s1.mem (encode (width n L) (rbW n L u + i.val * L + j.val)) :=
          mem_eq_of_memVal_eq (hFrame2 _ hx (by omega) (by omega) hacc)
      _ = encode (width n L) (rr i j).val := h1.hReads i j
  have hSB0_2 : memVal s2 (SBw n L + 0) = cbW :=
    (hFrame2 _ (SBw_add_lt_width n L 0 (by norm_num)) (hSBfar 0 (by norm_num)).1 (hSBfar 0 (by norm_num)).2.1 (hSBfar 0 (by norm_num)).2.2).trans
      h1.hCb
  have hSB2_2 : memVal s2 (SBw n L + 2) = qBaseW n L :=
    (hFrame2 _ (SBw_add_lt_width n L 2 (by norm_num)) (hSBfar 2 (by norm_num)).1 (hSBfar 2 (by norm_num)).2.1 (hSBfar 2 (by norm_num)).2.2).trans
      h1.hQBase
  have hSB5_2 : memVal s2 (SBw n L + 5) = u + 2 :=
    (hFrame2 _ (SBw_add_lt_width n L 5 (by norm_num)) (hSBfar 5 (by norm_num)).1 (hSBfar 5 (by norm_num)).2.1 (hSBfar 5 (by norm_num)).2.2).trans
      h1.hU2
  have hRb2 : memVal s2 cellRb = rbW n L u :=
    (hFrame2 _ (lt_pow_width (by norm_num)) (hLowfar 3 (by decide)).1 (hLowfar 3 (by decide)).2.1 (hLowfar 3 (by decide)).2.2).trans h1.hMemRb
  obtain ⟨s3, hTabRuns, hQTab3, hG3, hGr3, hReads3, hCnt3, hL3, hN3, hFrame3⟩ :=
    qTabCode_memEqExcept hF hLa hL2 s2 rr hReads2 hSB2_2 hRb2 hSB5_2 hSB0_2 hL2r hN2
  -- (4) the genome copy and the count table
  have hSB0_3 : memVal s3 (SBw n L + 0) = cbW :=
    (hFrame3 _ (SBw_add_lt_width n L 0 (by norm_num)) (by
      rintro (hp | hp)
      · exact not_qtab_of_ge_end (n := n) (L := L) (u := u) (x := SBw n L + 0) (le_trans hLa.hq_SB (Nat.le_add_right _ _)) hp
      · exact not_cb_region_of_ge (by have := hCbGBase; have := hScratchG; omega) hp)).trans
      hSB0_2
  have hSB1_2 : memVal s2 (SBw n L + 1) = gBaseW n L u :=
    (hFrame2 _ (SBw_add_lt_width n L 1 (by norm_num)) (hSBfar 1 (by norm_num)).1
      (hSBfar 1 (by norm_num)).2.1 (hSBfar 1 (by norm_num)).2.2).trans h1.hGBase
  have hSB1_3 : memVal s3 (SBw n L + 1) = gBaseW n L u :=
    (hFrame3 _ (SBw_add_lt_width n L 1 (by norm_num)) (by
      rintro (hp | hp)
      · exact not_qtab_of_ge_end (n := n) (L := L) (u := u) (x := SBw n L + 1) (le_trans hLa.hq_SB (Nat.le_add_right _ _)) hp
      · exact not_cb_region_of_ge (by have := hCbGBase; have := hScratchG; omega) hp)).trans
      hSB1_2
  have hGb2 : memVal s2 cellGb = gbW n L u :=
    (hFrame2 _ (lt_pow_width (by norm_num)) (hLowfar 4 (by decide)).1 (hLowfar 4 (by decide)).2.1 (hLowfar 4 (by decide)).2.2).trans h1.hMemGb
  have hGb3 : memVal s3 cellGb = gbW n L u :=
    (hFrame3 _ (lt_pow_width (by norm_num)) (by
      rintro (hp | hp)
      · exact not_qtab_low hnL (by decide) hp
      · exact (hLowfar 4 (by decide)).2.1 hp)).trans hGb2
  have hGen2 : GenomeFlat s2 (gbW n L u) g := by
    intro j
    have hx : gbW n L u + j.val < 2 ^ width n L := by have := h1.hGbW; omega
    have hacc : ¬(n * L + 4 ≤ gbW n L u + j.val ∧ gbW n L u + j.val < n * L + 12) :=
      not_acc_of_ge (n := n) (L := L) (u := u) (x := gbW n L u + j.val) (by have := hGBaseGb; omega)
    calc s2.mem (encode (width n L) (gbW n L u + j.val))
        = s1.mem (encode (width n L) (gbW n L u + j.val)) :=
          mem_eq_of_memVal_eq (hFrame2 _ hx (not_gbase_region_of_ge (by have := hGBaseGb; omega)) (not_cb_region_of_ge (by have := hd.cbGb; omega)) hacc)
      _ = encode (width n L) (g j).val := h1.hGenome j
  have hGen3 : GenomeFlat s3 (gbW n L u) g := by
    intro j
    have hx : gbW n L u + j.val < 2 ^ width n L := by have := h1.hGbW; omega
    have hP : ¬((qBaseW n L ≤ gbW n L u + j.val ∧
          gbW n L u + j.val < qBaseW n L + 9 * GQ u) ∨
        (cbW ≤ gbW n L u + j.val ∧ gbW n L u + j.val < cbW + 4)) := by
      rintro (hp | hp)
      · have := hQBaseG
        omega
      · have := hd.cbGb
        omega
    calc s3.mem (encode (width n L) (gbW n L u + j.val))
        = s2.mem (encode (width n L) (gbW n L u + j.val)) :=
          mem_eq_of_memVal_eq (hFrame3 _ hx hP)
      _ = encode (width n L) (g j).val := hGen2 j
  have hAcc3 : AccMem s3 (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr) := by
    constructor
    · intro a
      have ha : a.val < 4 := a.isLt
      have hx : n * L + 4 + a.val < 2 ^ width n L := by have := hLa.hAccW; omega
      have hP : ¬((qBaseW n L ≤ n * L + 4 + a.val ∧
            n * L + 4 + a.val < qBaseW n L + 9 * GQ u) ∨
          (cbW ≤ n * L + 4 + a.val ∧ n * L + 4 + a.val < cbW + 4)) := by
        rintro (hp | hp)
        · unfold qBaseW at hp
          omega
        · unfold cbW at hp
          omega
      calc s3.mem (encode (width n L) (n * L + 4 + a.val))
          = s2.mem (encode (width n L) (n * L + 4 + a.val)) :=
            mem_eq_of_memVal_eq (hFrame3 _ hx hP)
        _ = encode (width n L) (letterSum rr a) := hAcc2.1 a
    · intro a
      have ha : a.val < 4 := a.isLt
      have hx : n * L + 8 + a.val < 2 ^ width n L := by have := hLa.hAccW; omega
      have hP : ¬((qBaseW n L ≤ n * L + 8 + a.val ∧
            n * L + 8 + a.val < qBaseW n L + 9 * GQ u) ∨
          (cbW ≤ n * L + 8 + a.val ∧ n * L + 8 + a.val < cbW + 4)) := by
        rintro (hp | hp)
        · unfold qBaseW at hp
          omega
        · unfold cbW at hp
          omega
      calc s3.mem (encode (width n L) (n * L + 8 + a.val))
          = s2.mem (encode (width n L) (n * L + 8 + a.val)) :=
            mem_eq_of_memVal_eq (hFrame3 _ hx hP)
        _ = encode (width n L) (letterSqSum rr a) := hAcc2.2 a
  have hL3' : regVal s3 rL = L := hL3.trans hL2r
  have hGenLt : gbW n L u + L < 2 ^ width n L := by have := hLa.hRbW; unfold gbW; omega
  obtain ⟨s4, K4, hPc, hK4, hGMem4, hCnt4, _hGen4, hAcc4, hFrame4⟩ :=
    preCodeW_runs (u := u) (_rb := rbW n L u) (gb := gbW n L u) (cb := cbW)
      (gBase := gBaseW n L u) (_qbase := qBaseW n L) (_bndBase := bndBaseW n L u)
      hLa (by omega) hnL hCbNL hCbGBase hGBaseGb hGenLt hAccG s3 hL3' hSB0_3 hSB1_3 hGb3
      hGen3 hAcc3
  -- (5) the full bundle at the end of the preprocessing
  have hQTab4 : AssemblyP1.Noisy5BLGuardRAM6.QTabMem s4 (qBaseW n L) n L u rr :=
    qTabMem_frame hFrame4 hQBaseG hCbQBase h1.hQw hQTab3
  have hN4 : regVal s4 0 = n := by
    have h := (regVal_zero_one_of_runs hPc).1
    exact h.trans (hN3.trans hN2)
  have hL4 : regVal s4 1 = L := by
    have h := (regVal_zero_one_of_runs hPc).2
    exact h.trans (hL3.trans hL2r)
  have hCompFrame : ∀ x, x < 2 ^ width n L → ¬(gBaseW n L u ≤ x ∧ x < gBaseW n L u + L) →
      ¬(cbW ≤ x ∧ x < cbW + 4) → ¬(n * L + 4 ≤ x ∧ x < n * L + 12) →
      ¬(qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) → memVal s4 x = memVal s1 x := by
    intro x hx hg hcb hacc htab
    have hP : ¬((qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) ∨
        (cbW ≤ x ∧ x < cbW + 4)) := by
      rintro (hp | hp)
      · exact htab hp
      · exact hcb hp
    have h34 : memVal s4 x = memVal s3 x := hFrame4 x hx hg hcb
    have h23 : memVal s3 x = memVal s2 x := hFrame3 x hx hP
    have h12 : memVal s2 x = memVal s1 x := hFrame2 x hx hg hcb hacc
    rw [h34, h23, h12]
  have hFull : GuardIn20W s4 L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr :=
    guardIn20W_frame_of1 hLa hnL h1 hd hCompFrame hGMem4 hCnt4 hAcc4 hQTab4 hN4 hL4
  -- (7) the preprocessing run
  rw [hK4] at hPc
  have hpre : Runs (preCode n L) st s4
      (32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217) := by
    have h0 := Runs.seq (Runs.seq hb2 hLet) (Runs.seq hTabRuns hPc)
    have hc : 1 + (1 + (6 * L + 11) + (16 * (n * L) + 136 * n + 105)) +
        (1 + ((16 * L + 136) * n + 96 * GQ u + 55) + (30 * L + 43)) =
        32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217 := by ring
    exact hc ▸ h0
  -- (8) the guard
  have hgateS : gateSmall L (u + 34) n = true := gateSmall_at_u34_of_gate hgate hL2
  have hUw : u + 34 < 2 ^ width n L := by
    have h34 : 34 ≤ AssemblyP1.Noisy5BLGuardCost.Pw n L :=
      le_trans (by norm_num) hF.h235
    have h1 : u + 34 ≤ AssemblyP1.Noisy5BLGuardCost.Pw n L +
        AssemblyP1.Noisy5BLGuardCost.Pw n L := Nat.add_le_add hF.huP h34
    exact lt_of_le_of_lt (le_trans h1 hLa.hPP) hLa.hPw2W
  have hCb1 : 1 < cbW := by unfold cbW; norm_num
  have hG6 : 6 ≤ gBaseW n L u := by unfold gBaseW; omega
  obtain ⟨t, Kg, hguard, hKg, hout⟩ :=
    e43_runsW52 hLa hF.hn0 (by omega) hL2 hu3 hu6 hgate hgateS s4 g rr hFull
      (fun h17 => absurd h17 (by omega)) hCb1 hG6 hUw
  refine ⟨t, 1 + (32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217) + Kg,
    Runs.seq hpre hguard, ?_, hout⟩
  -- (9) the constant
  have hu : u ≤ n := hF.huN
  have hGQ : GQ u ≤ 6 * n + 25 := by unfold GQ; omega
  have hGQ96 : 96 * GQ u ≤ 576 * n + 2400 := by
    have := Nat.mul_le_mul_left 96 hGQ
    omega
  have hn0 : 0 < n := hF.hn0
  have hL0 : 0 < L := by omega
  have hnL1 : 1 ≤ n * L := Nat.mul_pos hn0 hL0
  have hLx : L ≤ n * L := by
    calc L = 1 * L := (one_mul L).symm
      _ ≤ n * L := Nat.mul_le_mul_right L hn0
  have hnx : n ≤ n * L := by
    calc n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * L := Nat.mul_le_mul_left n (by omega)
  have hKpre : 32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217 ≤ 3533 * (n * L + 1) :=
    pre_cost_bound hn0 hL0 hF.huN
  have hKg' : Kg ≤ 800008 * (n * L + 1) := hKg
  have hfin : 1 + (32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217) + Kg
      ≤ 803542 * (n * L + 1) := by
    have hstep : 1 + (32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217) + Kg
        ≤ 1 + 3533 * (n * L + 1) + 800008 * (n * L + 1) :=
      Nat.add_le_add (Nat.add_le_add_left hKpre 1) hKg'
    have hx1 : 1 ≤ n * L + 1 := by omega
    have hcalc : 1 + 3533 * (n * L + 1) + 800008 * (n * L + 1)
        ≤ 803542 * (n * L + 1) := by
      calc 1 + 3533 * (n * L + 1) + 800008 * (n * L + 1)
          = 1 + 803541 * (n * L + 1) := by ring
        _ ≤ (n * L + 1) + 803541 * (n * L + 1) := Nat.add_le_add_right hx1 _
        _ = 803542 * (n * L + 1) := by ring
    exact le_trans hstep hcalc
  exact hfin

/-- **The whole guard with setup, for `18 <= L`, with no word-fit
hypothesis.**  Same constant `803843` as the q55 branches, but valid for
every `L >= 18` instead of only `L <= 97` (width) or `L <= 135` (gate). -/
theorem e43_global_runsW52_of_setup {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (h18 : 18 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hpre : GuardIn20Pre50 st L n u g rr) :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  have hnL : 17 ≤ n * L := nL_ge hF.hW hL2 hF.hLN
  have hLn : L ≤ n * L := Nat.le_mul_of_pos_left L hF.hn0
  obtain ⟨t1, hsetup, hG⟩ := setup_runs50 hF hL2 hpre
  obtain ⟨t2, K2, hglob, hK2, hout⟩ := e43_global_runsW52 hF hL2 hu3 hu6 hgate h18 hG
  refine ⟨t2, _, Runs.seq hsetup hglob, ?_, hout⟩
  have hlog : Nat.log 2 (n * L + L + 2) ≤ 4 * (n * L + 1) := by
    have h1 : Nat.log 2 (n * L + L + 2) ≤ n * L + L + 2 := Nat.log_le_self _ _
    omega
  have hclog : ceilLog2 (16 * L) ≤ 16 * (n * L + 1) := by
    have h1 : ceilLog2 (16 * L) ≤ 16 * L := Nat.clog_le_of_le_pow (le_two_pow (16 * L))
    omega
  have hK1 : 1 + (11 * Nat.log 2 (n * L + L + 2) + 36) +
      (1 + 5 + (1 + (10 * ceilLog2 (16 * L) + 31) + (2 * (flat specs48).length + 1))) ≤
      300 * (n * L + 1) := by
    rw [flat_specs48_length]
    omega
  omega

/-- **E43 unconditionally, for every `L`.**  Below `L = 98` this is the q55
width branch (`e43_global_runsW_small97`); from `L = 98` on it is the
no-word-fit branch `e43_global_runsW52_of_setup`.  No `B2Fits`, no
multi-word arithmetic, same constant `803843`. -/
theorem e43_global_runsW_all {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hpre : GuardIn20Pre50 st L n u g rr) :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  by_cases h97 : L ≤ 97
  · exact e43_global_runsW_small97 hF hL2 h97 hu3 hu6 hgate hpre
  · exact e43_global_runsW52_of_setup hF hL2 (by omega) hu3 hu6 hgate hpre

end AssemblyP1.Noisy5BLGuardRAM52
