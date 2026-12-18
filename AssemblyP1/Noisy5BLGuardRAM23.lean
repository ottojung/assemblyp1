import AssemblyP1.Noisy5BLGuardRAM22

/-!
# Operational word-RAM refinement of the whole guard assembly, part 5
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

The q32 packet: the `(S)` width bounds re-proved from the weak gate
`gateSmall` at the bumped exponent `u + 34`, the test `psiOK` actually
performs in the `L <= 17` branch.

* `gateSmall_of_gate`: the strong gate implies the weak one;
* `gateSmall_facts`: the seven width facts of `gate_facts` (word at least
  35 bits, all of `n`, `L`, `nL`, `u` in one word) follow from `gateSmall`
  once the exponent is at least `34`, without `gate`;
* `gateSmall_facts_at_u34`: the same at the exponent `u + 34` for `6 <= u`;
* `vumFits_of_gateSmall` and `vumFits_at_u34_of_gateSmall`: the full
  `VumFits` word-fit bundle of the `(V)`/`(UM)` program follows from
  `gateSmall` at `u + 34`.

This removes the strong gate from the *width* inputs of the `(S)` chain.
It does not restate `sConj_runs`/`sBranch_runs`: those theorems thread
`hgate` through the q15-q17 modules, whose proofs would have to be
refactored to consume these facts instead.  E43 stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM23

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.Noisy5BLGuardCore
open AssemblyP1.ResearchQuestions
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.CleanScoreWidth
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLGuardRAM
open AssemblyP1.Noisy5BLGuardRAM2 (VumFits lePw_of_pow mulP mulPle)
open AssemblyP1.Noisy5BLGuardQ7 (gateSmall gateSmall_eq_true_iff)
open AssemblyP1.CleanTableCost (wordBits)
open AssemblyP1.CleanLinearRuntime (wordSize_sufficient)

/-! ## 1. The weak gate is weaker -/

/-- The strong gate `gate` implies the weak `gateSmall` tested by `psiOK`
in the `L <= 17` branch: the factor is `10^6` against `10^7` and the
offset `+1` against `+3`. -/
theorem gateSmall_of_gate {L u n : ℕ} (h : gate L u n = true) :
    gateSmall L u n = true := by
  rw [gateSmall_eq_true_iff, gate_eq_true_iff] at *
  have h1 : u + ceilLog2 L + 1 ≤ u + ceilLog2 L + 3 := by omega
  have h2 : (10 : ℕ) ^ 6 ≤ 10 ^ 7 := by norm_num
  calc 10 ^ 6 * L * (u + ceilLog2 L + 1)
      ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul h2 (le_refl L)) h1
    _ ≤ n := h

/-! ## 2. The width facts from `gateSmall` -/

/-- **The seven width facts from the weak gate.**  This is `gate_facts`
with `gate` replaced by `gateSmall`; the only loss is that the exponent
must already be at least `34` (in the packet it is `u + 34 >= 40`).
The proof is `gate_facts`' proof with the `10^7` lower bound replaced by
the `10^6` one, which still forces `n L >= 2^27`. -/
theorem gateSmall_facts {n L u : ℕ} (hgate : gateSmall L u n = true) (hL : 2 ≤ L)
    (hu : 34 ≤ u) :
    35 ≤ W n L ∧ 0 < n ∧ n ≤ Pw n L ∧ L ≤ Pw n L ∧ n * L ≤ Pw n L ∧
      u ≤ Pw n L ∧ (2 : ℕ) ^ 35 ≤ Pw n L := by
  have hg : 10 ^ 6 * L * (u + ceilLog2 L + 1) ≤ n := (gateSmall_eq_true_iff L u n).mp hgate
  have hgm : 10 ^ 6 * L * 35 ≤ n :=
    le_trans (Nat.mul_le_mul_left (10 ^ 6 * L) (by omega)) hg
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hgm
  have hLL : 4 ≤ L * L := Nat.mul_le_mul hL hL
  have hnLge : (2 : ℕ) ^ 27 ≤ n * L := by
    have h1 : 10 ^ 6 * L * 35 * L ≤ n * L := Nat.mul_le_mul_right L hgm
    calc (2 : ℕ) ^ 27 ≤ 10 ^ 6 * 35 * 4 := by norm_num
      _ ≤ 10 ^ 6 * 35 * (L * L) := Nat.mul_le_mul_left _ hLL
      _ = 10 ^ 6 * L * 35 * L := by ring
      _ ≤ n * L := h1
  have hP : n * L + L + 2 < Pw n L := wordSize_sufficient n L
  have hW35 : 35 ≤ W n L := by
    have h27 : (2 : ℕ) ^ 27 ≤ n * L + L + 2 := le_trans hnLge (by omega)
    have hlog2 : 27 ≤ Nat.log2 (n * L + L + 2) := (Nat.le_log2 (by omega)).mpr h27
    have hlog : 27 ≤ Nat.log 2 (n * L + L + 2) := by
      rwa [Nat.log2_eq_log_two] at hlog2
    unfold W wordBits
    omega
  have hu_le : u ≤ n :=
    calc u ≤ u + ceilLog2 L + 1 := by omega
      _ ≤ 10 ^ 6 * L * (u + ceilLog2 L + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ n := hg
  have hnle : n ≤ n * L := Nat.le_mul_of_pos_right n (by omega)
  have hLle : L ≤ n * L := Nat.le_mul_of_pos_left L hn0
  refine ⟨hW35, hn0, by omega, by omega, by omega, ?_, ?_⟩
  · exact hu_le.trans (by omega)
  · exact Nat.pow_le_pow_right (by norm_num) hW35

/-- The width facts at the bumped exponent `u + 34` from the weak gate
there, for `6 <= u` (the exponent is then at least `40`). -/
theorem gateSmall_facts_at_u34 {n L u : ℕ} (hgate : gateSmall L (u + 34) n = true)
    (hL : 2 ≤ L) (hu : 6 ≤ u) :
    35 ≤ W n L ∧ 0 < n ∧ n ≤ Pw n L ∧ L ≤ Pw n L ∧ n * L ≤ Pw n L ∧
      u + 34 ≤ Pw n L ∧ (2 : ℕ) ^ 35 ≤ Pw n L :=
  gateSmall_facts hgate hL (by omega)

/-! ## 3. The `VumFits` bundle from the weak gate -/

set_option maxHeartbeats 800000 in
/-- **The `VumFits` width bundle from `gateSmall`.**  Same proof as
`vumFits_of_gate`: its only use of the strong gate is `gate_facts`, so
`gateSmall_facts` replaces it verbatim (exponent at least `34`). -/
theorem vumFits_of_gateSmall {n L u : ℕ} (hgate : gateSmall L u n = true) (hL : 2 ≤ L)
    (hu : 34 ≤ u) (r : Fin n → DNARead L) (g : DNARead L) : VumFits n L u r g := by
  obtain ⟨hW35, _hn0, hnP, hLP, hnLP, _huP, _⟩ := gateSmall_facts hgate hL hu
  have hlt : ∀ k : ℕ, k < 16 → Pw n L ^ k < 2 ^ (width n L) :=
    fun k hk => pw_pow_lt_width hk (by omega)
  have hP2 : 2 ≤ Pw n L := lePw_of_pow hW35
  have hP1 : 1 ≤ Pw n L := by omega
  have hnP1 : n ≤ Pw n L ^ 1 := hnP.trans_eq (pow_one _).symm
  have hLP1 : L ≤ Pw n L ^ 1 := hLP.trans_eq (pow_one _).symm
  have hnLP1 : n * L ≤ Pw n L ^ 1 := hnLP.trans_eq (pow_one _).symm
  have hPw12 : n * L + 12 ≤ Pw n L ^ 2 := by
    have h4 : 4 ≤ Pw n L := (by norm_num : (4 : ℕ) ≤ 2 ^ 35).trans
      (Nat.pow_le_pow_right (by norm_num) hW35)
    have h12 : 12 ≤ Pw n L := (by norm_num : (12 : ℕ) ≤ 2 ^ 35).trans
      (Nat.pow_le_pow_right (by norm_num) hW35)
    have h1 : n * L + 12 ≤ Pw n L + Pw n L := by omega
    calc n * L + 12 ≤ Pw n L + Pw n L := h1
      _ = Pw n L * 2 := by ring
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_left _ hP2
      _ = Pw n L ^ 2 := by ring
  have hs : ∀ a : DNA, letterSum r a ≤ Pw n L ^ 1 := fun a =>
    (letterSum_le r a).trans hnLP1
  have hq : ∀ a : DNA, letterSqSum r a ≤ Pw n L ^ 2 := by
    intro a
    have h2 : n * L * L ≤ Pw n L ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul hnLP hLP
    exact (letterSqSum_le r a).trans h2
  have hc : ∀ a : DNA, readCount g a ≤ Pw n L ^ 1 := fun a =>
    (readCount_le g a).trans hLP1
  have hnq : ∀ a : DNA, n * letterSqSum r a ≤ Pw n L ^ 3 := fun a =>
    (Nat.mul_le_mul hnP (hq a)).trans_eq (by ring)
  have hP : ∀ a : DNA, 3600 * (n * letterSqSum r a) ≤ Pw n L ^ 4 := fun a =>
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) (hnq a)).trans_eq (by ring)
  have hss : ∀ a : DNA, letterSum r a * letterSum r a ≤ Pw n L ^ 2 := fun a => by
    have h := Nat.mul_le_mul (hs a) (hs a)
    rw [pow_one] at h
    rw [pow_two]
    exact h
  have hM1 : ∀ a : DNA, 3600 * (letterSum r a * letterSum r a) ≤ Pw n L ^ 3 := fun a =>
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) (hss a)).trans_eq (by ring)
  have hc112 : ∀ a : DNA, 112 * readCount g a ≤ Pw n L ^ 2 := fun a =>
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) (hc a)).trans_eq (by ring)
  have h59 : 59 * L ≤ Pw n L ^ 2 :=
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) hLP).trans_eq (by ring)
  have hT : ∀ a : DNA, 112 * readCount g a + 59 * L ≤ Pw n L ^ 3 := fun a => by
    have h := Nat.add_le_add (hc112 a) h59
    have h2 : Pw n L ^ 2 + Pw n L ^ 2 ≤ Pw n L ^ 3 := by
      calc Pw n L ^ 2 + Pw n L ^ 2 = Pw n L ^ 2 * 2 := by ring
        _ ≤ Pw n L ^ 2 * Pw n L := Nat.mul_le_mul_left _ hP2
        _ = Pw n L ^ 3 := by ring
    exact h.trans h2
  have hn2 : n * n ≤ Pw n L ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul hnP hnP
  have hM2 : ∀ a : DNA, n * n * (112 * readCount g a + 59 * L) ≤ Pw n L ^ 5 := fun a =>
    (Nat.mul_le_mul hn2 (hT a)).trans_eq (by ring)
  have hM : ∀ a : DNA, 3600 * (letterSum r a * letterSum r a) +
      n * n * (112 * readCount g a + 59 * L) ≤ Pw n L ^ 6 := fun a => by
    have h := Nat.add_le_add (hM1 a) (hM2 a)
    have h2 : Pw n L ^ 3 + Pw n L ^ 5 ≤ Pw n L ^ 6 := by
      have h35 : Pw n L ^ 3 ≤ Pw n L ^ 5 := Nat.pow_le_pow_right hP1 (by norm_num)
      calc Pw n L ^ 3 + Pw n L ^ 5 ≤ Pw n L ^ 5 + Pw n L ^ 5 :=
            Nat.add_le_add_right h35 _
        _ = Pw n L ^ 5 * 2 := by ring
        _ ≤ Pw n L ^ 5 * Pw n L := Nat.mul_le_mul_left _ hP2
        _ = Pw n L ^ 6 := by ring
    exact h.trans h2
  have hA : ∀ a : DNA, 900 * letterSum r a ≤ Pw n L ^ 2 := fun a =>
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) (hs a)).trans_eq (by ring)
  have h840n : 840 * n ≤ Pw n L ^ 2 :=
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) hnP).trans_eq (by ring)
  have h840c : ∀ a : DNA, 840 * n * readCount g a ≤ Pw n L ^ 3 := fun a =>
    (Nat.mul_le_mul h840n (hc a)).trans_eq (by ring)
  have h15n : 15 * n ≤ Pw n L ^ 2 :=
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) hnP).trans_eq (by ring)
  have h15nL : 15 * n * L ≤ Pw n L ^ 3 :=
    (Nat.mul_le_mul h15n hLP).trans_eq (by ring)
  have hB : ∀ a : DNA, 840 * n * readCount g a + 15 * n * L ≤ Pw n L ^ 4 := fun a => by
    have h := Nat.add_le_add (h840c a) h15nL
    have h2 : Pw n L ^ 3 + Pw n L ^ 3 ≤ Pw n L ^ 4 := by
      calc Pw n L ^ 3 + Pw n L ^ 3 = Pw n L ^ 3 * 2 := by ring
        _ ≤ Pw n L ^ 3 * Pw n L := Nat.mul_le_mul_left _ hP2
        _ = Pw n L ^ 4 := by ring
    exact h.trans h2
  have h5n : 5 * n ≤ Pw n L ^ 2 :=
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) hnP).trans_eq (by ring)
  have h9L : 9 * L ≤ Pw n L ^ 2 :=
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) hLP).trans_eq (by ring)
  have h9L2 : 9 * L * L ≤ Pw n L ^ 3 :=
    (Nat.mul_le_mul h9L hLP).trans_eq (by ring)
  have h9L3 : 9 * L * L * L ≤ Pw n L ^ 4 :=
    (Nat.mul_le_mul h9L2 hLP).trans_eq (by ring)
  have hPwSq : Pw n L + Pw n L ≤ Pw n L ^ 2 := by
    calc Pw n L + Pw n L = Pw n L * 2 := by ring
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_left _ hP2
      _ = Pw n L ^ 2 := by ring
  have hvP : u + 2 ≤ Pw n L ^ 2 := by
    have h : u + 2 ≤ Pw n L + Pw n L := by omega
    exact h.trans hPwSq
  have h9L3v : 9 * L * L * L * (u + 2) ≤ Pw n L ^ 6 :=
    (Nat.mul_le_mul h9L3 hvP).trans_eq (by ring)
  have h3600n : 3600 * n ≤ Pw n L ^ 2 :=
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) hnP).trans_eq (by ring)
  have h3600n2 : 3600 * n * n ≤ Pw n L ^ 3 :=
    (Nat.mul_le_mul h3600n hnP).trans_eq (by ring)
  have hDenV : (3600 * n * n) * (3600 * n * n) ≤ Pw n L ^ 6 :=
    (Nat.mul_le_mul h3600n2 h3600n2).trans_eq (by ring)
  have hRHSv : 9 * L * L * L * (u + 2) * ((3600 * n * n) * (3600 * n * n)) ≤ Pw n L ^ 12 :=
    (Nat.mul_le_mul h9L3v hDenV).trans_eq (by ring)
  have hu3 : u + 3 ≤ Pw n L ^ 2 := by
    have h : u + 3 ≤ Pw n L + Pw n L := by omega
    exact h.trans hPwSq
  have h256u3 : 256 * (u + 3) ≤ Pw n L ^ 3 :=
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) hu3).trans_eq (by ring)
  have h900nL : 900 * (n * L) ≤ Pw n L ^ 2 :=
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) hnLP).trans_eq (by ring)
  have hDenUM : (900 * (n * L)) * (900 * (n * L)) ≤ Pw n L ^ 4 :=
    (Nat.mul_le_mul h900nL h900nL).trans_eq (by ring)
  have hRHSu : 256 * (u + 3) * ((900 * (n * L)) * (900 * (n * L))) ≤ Pw n L ^ 7 :=
    (Nat.mul_le_mul h256u3 hDenUM).trans_eq (by ring)
  refine ⟨hW35, hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (by norm_num : (1 : ℕ) < 2 ^ 1).trans_le (Nat.pow_le_pow_right (by norm_num) (by unfold width; omega))
  · exact (by omega : n * L + 4 + 4 ≤ n * L + 12).trans (hPw12.trans_lt (hlt 2 (by norm_num))).le
  · exact (hPw12.trans_lt (hlt 2 (by norm_num))).le
  · intro a; exact lt_of_le_of_lt (hs a) (hlt 1 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hq a) (hlt 2 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hc a) (hlt 1 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hnq a) (hlt 3 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hP a) (hlt 4 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hss a) (hlt 2 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hM1 a) (hlt 3 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hc112 a) (hlt 2 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hT a) (hlt 3 (by norm_num))
  · exact lt_of_le_of_lt hn2 (hlt 2 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hM2 a) (hlt 5 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hM a) (hlt 6 (by norm_num))
  · intro x hx
    exact mulP hW35 hx hx (by norm_num)
  · intro x hx
    have hxx : x * x ≤ Pw n L ^ 12 := mulPle hx hx
    have h14 : x * x * (5 * n) ≤ Pw n L ^ 14 :=
      (mulPle hxx h5n).trans_eq (by norm_num)
    exact lt_of_le_of_lt h14 (pw_pow_lt_width (by norm_num) (by omega))
  · intro a; exact lt_of_le_of_lt (hA a) (hlt 2 (by norm_num))
  · exact lt_of_le_of_lt h840n (hlt 2 (by norm_num))
  · intro a; exact lt_of_le_of_lt (h840c a) (hlt 3 (by norm_num))
  · exact lt_of_le_of_lt h15n (hlt 2 (by norm_num))
  · exact lt_of_le_of_lt h15nL (hlt 3 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hB a) (hlt 4 (by norm_num))
  · intro x hx
    exact mulP hW35 hx hx (by norm_num)
  · intro x hx
    have hxx : x * x ≤ Pw n L ^ 8 := mulPle hx hx
    have h9 : x * x * (n * L) ≤ Pw n L ^ 9 :=
      (mulPle hxx hnLP1).trans_eq (by norm_num)
    exact lt_of_le_of_lt h9 (pw_pow_lt_width (by norm_num) (by omega))
  · exact lt_of_le_of_lt h5n (hlt 2 (by norm_num))
  · exact lt_of_le_of_lt h59 (hlt 2 (by norm_num))
  · exact lt_of_le_of_lt hnLP1 (hlt 1 (by norm_num))
  · exact lt_of_le_of_lt h9L3v (hlt 6 (by norm_num))
  · exact lt_of_le_of_lt hRHSv (hlt 12 (by norm_num))
  · exact lt_of_le_of_lt hRHSu (hlt 7 (by norm_num))
  · exact lt_of_le_of_lt h256u3 (hlt 3 (by norm_num))
  · exact lt_of_le_of_lt h900nL (hlt 2 (by norm_num))
  · exact lt_of_le_of_lt hDenUM (hlt 4 (by norm_num))
  · exact hP
  · exact hM
  · exact hA
  · exact hB

/-- The `VumFits` input of `sBranch_runs` at the exponent `u + 34`, from
`gateSmall` there (the weak gate `psiOK` tests) instead of `gate`. -/
theorem vumFits_at_u34_of_gateSmall {n L u : ℕ} (hgate : gateSmall L (u + 34) n = true)
    (hL : 2 ≤ L) (hu : 6 ≤ u) (r : Fin n → DNARead L) (g : DNARead L) :
    VumFits n L (u + 34) r g :=
  vumFits_of_gateSmall hgate hL (by omega) r g

end AssemblyP1.Noisy5BLGuardRAM23
