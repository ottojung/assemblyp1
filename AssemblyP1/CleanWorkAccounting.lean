import AssemblyP1.CleanNearEnumerator
import AssemblyP1.CleanGuardedBounds
import AssemblyP1.CleanStreamSelection

/-! Corrected resource envelope for the actual guarded algorithm.
All attempted placements are charged, including rejected placements.
The early shortcut scan is charged even when it does not return.
The confidence encoding is capped before its full length is read.
Standard string-primitive operation bounds remain explicit contracts. -/
namespace AssemblyP1.CleanWorkAccounting
open CleanLinearRuntime CleanNearEnumerator CleanGuardSuccess

local instance (n L t K : ℕ) : Decidable (largeStatGuard n L t K) :=
  inferInstanceAs (Decidable (K*L^2*t≤n/3))

/-- The exact number of placements attempted by the near generator. -/
def nearAttempts (L n t : ℕ) : ℕ :=
  if 2*nearQ t≤ n/3 then nearQ t*(nearPairList L (nearRmax L n t)).length else 0

theorem nearAttempts_le (L n t : ℕ) :
    nearAttempts L n t≤ nearPlacementBound L n t := by
  unfold nearAttempts
  split_ifs
  · have h := nearPairList_length_le L (nearRmax L n t)
    unfold nearPlacementBound
    calc
      _ ≤ nearQ t*(nearRmax L n t*L) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  · exact Nat.zero_le _

theorem actual_near_work_le (P : StringPrimitiveBudget) (L n t : ℕ) :
    nearAttempts L n t*perPlacementBound P L≤96*primFactor P*n*L := by
  have h := Nat.mul_le_mul_right (perPlacementBound P L) (nearAttempts_le L n t)
  exact h.trans (nearCost_le P L n t)

/-- A large generator enumerates at most hmax positive heights. A failed
guard takes no height iterations. -/
def largeAttempts (L n t hmax Ecard : ℕ) : ℕ :=
  if largeStatGuard n L t statK ∧
      largeWorkGuard hmax Ecard (Nat.log 2 (n+L+2)+1) n L workK
  then (List.range hmax).length else 0

theorem largeAttempts_le (L n t hmax Ecard : ℕ) :
    largeAttempts L n t hmax Ecard≤ hmax := by
  unfold largeAttempts
  split_ifs <;> simp

theorem large_attempt_work_le (L n t hmax Ecard : ℕ) :
    largeAttempts L n t hmax Ecard*(Ecard+Nat.log 2 (n+L+2)+1)≤ workK*n*L := by
  unfold largeAttempts
  split_ifs with h
  · rw [List.length_range]
    have hh := h.2
    unfold largeWorkGuard at hh
    exact hh
  · simp

/-- Corrected main-branch work envelope; the extra scan accounts for
checking the shortcut before any guard/fallback. The log-index work is
charged explicitly even on an unsuccessful main branch. -/
def auditedCost (P : StringPrimitiveBudget) (sBits : List Bool)
    (n L t hmax Ecard C₁ : ℕ) (b : Branch) : ℕ :=
  if n=0 then L else
    P.cScan*(n*L) + 4 +
      match b with
      | .shortcut => L
      | .fallback => (decodeCapped n sBits).2 + L
      | .main => costAlong P sBits n L t hmax Ecard workK C₁ .main +
          (Nat.log 2 (n+L+2)+1)

def auditedConst (P : StringPrimitiveBudget) (C₁ : ℕ) : ℕ :=
  totalConst P workK C₁ + P.cScan + 20

/-- The confidence decoder cannot inspect more than logarithmically many
digits on a standard positive binary representation, even if the encoded
confidence exponent is arbitrarily large. -/
theorem capped_decode_linear (n : ℕ) (hn : 0< n) (bits : List Bool)
    (hbits : bits=[] ∨ ∃ bs,bits=true::bs) :
    (decodeCapped n bits).2≤ n+2 := by
  rcases hbits with rfl|⟨bs,rfl⟩
  · exact (decodeCapped_cost_le_length n []).trans (by simp)
  · have h := decodeCapped_cost_le_log n bs hn
    have hlog : Nat.log 2 n≤ n := by
      rw [←Nat.log2_eq_log_two]
      exact Nat.log2_le_self n
    omega

/-- Every branch is input-linear in the declared operation envelope.
The main branch must satisfy its actual input-size guard; shortcuts and
fallbacks require no minimum input size. The binary exponent may be much
longer than the input: its capped decoder is charged by inspected digits. -/
theorem auditedCost_le (P : StringPrimitiveBudget) (sBits : List Bool)
    (n L t hmax Ecard C₁ : ℕ) (hL : 2≤ L)
    (hbits : sBits=[] ∨ ∃ bs,sBits=true::bs)
    (b : Branch) (hmain : b=.main → 64*L≤ n) :
    auditedCost P sBits n L t hmax Ecard C₁ b≤ auditedConst P C₁*(n*L+L) := by
  unfold auditedCost
  by_cases hn : n=0
  · rw [ite_eq_left hn]
    have hk : 1≤ auditedConst P C₁ := by unfold auditedConst; omega
    have h := Nat.mul_le_mul_right (n*L+L) hk
    simpa [hn] using h
  · rw [ite_eq_right hn]
    have hnpos : 0< n := by omega
    have hNL : 1≤ n*L := by nlinarith
    have hd := capped_decode_linear n hnpos sBits hbits
    have hnL : n≤ n*L := by nlinarith
    have hlog : Nat.log 2 (n+L+2)+1≤ n+L+3 := by
      rw [←Nat.log2_eq_log_two]
      have h := Nat.log2_le_self (n+L+2)
      omega
    cases b with
    | shortcut =>
      simp only
      unfold auditedConst
      have hK : 1≤ totalConst P workK C₁ := by unfold totalConst; omega
      nlinarith
    | fallback =>
      simp only
      unfold auditedConst
      have hK : 1≤ totalConst P workK C₁ := by unfold totalConst; omega
      nlinarith
    | main =>
      have hn64 := hmain rfl
      simp only [costAlong]
      have hp := nearCost_le P L n t
      have htab := nearLogTableCost_le L n C₁ hL (by omega)
      have hlarge := largeBranchCost_le hmax Ecard n L workK C₁
      unfold auditedConst totalConst preprocCost
      nlinarith

#print axioms nearAttempts_le
#print axioms actual_near_work_le
#print axioms large_attempt_work_le
#print axioms capped_decode_linear
#print axioms auditedCost_le
end AssemblyP1.CleanWorkAccounting
