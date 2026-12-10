import AssemblyP1.CleanRAMInput
import AssemblyP1.CleanRAMMinimum

/-! Instantiate instruction-level subprogram certificates at the actual
input-size word width. The overlap budget charges every attempted
placement, not just accepted candidates. This is deliberately a local
certificate, not yet an operational implementation of the entire estimator. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLocalCertificate
open ResearchQuestions CleanExplicitOutput
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMMachineStep
open CleanRAMInput CleanRAMPlacement
open CleanLinearRuntime CleanCounterWidth CleanScoreWidth CleanWorkAccounting
open CleanNearRuntime CleanNearEnumerator

theorem input_width (n L : ℕ) (hL : 2≤L) :
    2*n+3<2^width n L ∧ n*L<2^width n L ∧
      n<2^width n L ∧ L<2^width n L ∧ 4≤2^width n L := by
  have h := widen (n:=n) (L:=L) (k:=1) (by decide) (by
    simpa using nL_le_word n L)
  have hn : n*2≤n*L := Nat.mul_le_mul_left n hL
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

def decoderRegisters (n L : ℕ) : Reg → Word (width n L) :=
  fun r => encode _ (if r=0 then n+1 else 0)

theorem actual_decoder (n L : ℕ) (hL : 2≤L) (r : Input n L)
    (bs : List Bool) (hn : 0<n)
    (hbs : bs=[] ∨ ∃ rest,bs=true::rest) :
    let s := initial r bs (decoderRegisters n L)
    ∃ u k,advance k ([CleanRAMDecode.code],s)=some ([],u) ∧
      regVal u 1=(decodeCapped n bs).1 ∧
      u.bits=bs.drop (decodeCapped n bs).2 ∧ u.mem=s.mem ∧
      k≤18*(Nat.log 2 n+2)+12 := by
  let s := initial r bs (decoderRegisters n L)
  have hw := (input_width n L hL).1
  have h0 : regVal s 0=n+1 := by
    simp [s,initial,decoderRegisters,regVal,State.get,encode_exact _ _ (show n+1<2^width n L by omega)]
  have h1 : regVal s 1=0 := by
    simp [s,initial,decoderRegisters,regVal,State.get,encode_exact _ _ (by positivity : 0<2^width n L)]
  obtain ⟨u,k,hr,hv,ht,hm,hk⟩ := CleanRAMDecode.code_runs n s hw h0 h1
  refine ⟨u,k,runs_halt hr,hv,ht,hm,?_⟩
  change k≤18*(decodeCapped n bs).2+12 at hk
  rcases hbs with hb|⟨rest,hb⟩
  · simp [hb,decodeCapped,decodeGo] at hk
    omega
  · rw [hb] at hk
    have hd := decodeCapped_cost_le_log n rest hn
    omega

def overlapRegisters {n L : ℕ} (i j : Fin n) (d : ℕ) : Reg → Word (width n L) :=
  fun r => encode _ (if r=0 then i.val else if r=1 then j.val
    else if r=2 then L else if r=7 then d else 0)

theorem actual_overlap {n L : ℕ} (r : Input n L) (bs : List Bool)
    (i j : Fin n) (d : ℕ) (hL : 2≤L) (hd : d≤L) :
    let s := initial r bs (overlapRegisters (L:=L) i j d)
    ∃ u k,advance k ([overlapCode],s)=some ([],u) ∧
      (regVal u 3=1 ↔ CleanPlacementScan.agreeScan L d (readAt r i) (readAt r j)=true) ∧
      u.mem=s.mem ∧ u.bits=bs ∧ k≤18*(L-d)+21 := by
  let registers := overlapRegisters (L:=L) i j d
  let s := initial r bs registers
  obtain ⟨_,hsize,hn,hl,hw⟩ := input_width n L hL
  have hi : i.val<2^width n L := i.isLt.trans hn
  have hj : j.val<2^width n L := j.isLt.trans hn
  have hd' : d<2^width n L := hd.trans_lt hl
  have h0 : regVal s 0=i.val := by simp [s,registers,initial,overlapRegisters,regVal,State.get,encode_exact _ _ hi]
  have h1 : regVal s 1=j.val := by simp [s,registers,initial,overlapRegisters,regVal,State.get,encode_exact _ _ hj]
  have h2 : regVal s 2=L := by simp [s,registers,initial,overlapRegisters,regVal,State.get,encode_exact _ _ hl]
  have h7 : regVal s 7=d := by simp [s,registers,initial,overlapRegisters,regVal,State.get,encode_exact _ _ hd']
  have h8 : regVal s 8=0 := by simp [s,registers,initial,overlapRegisters,regVal,State.get,encode_exact _ _ (by positivity : 0<2^width n L)]
  obtain ⟨u,k,hr,hm,ht,hv,hk⟩ := input_overlap_runs s 0 d r i j hd hw
    (by simpa using hsize) (initial_region r bs registers hsize) h0 h1 h2 h7 h8
  exact ⟨u,k,runs_halt hr,hv,hm,ht,hk⟩

/-- Summing the per-attempt instruction bound over the actual attempt
count remains input-linear, including rejected placements. This only
accounts for the overlap subprogram calls; enumeration/dispatch and
candidate evaluation are separately accounted for at source level. -/
theorem overlap_budget (L n t : ℕ) (hL : 2≤L) :
    (18*L+21)*nearAttempts L n t≤928*n*L := by
  have ha := attempt_scaled_le L n t
  have hc : 18*L+21≤29*L := by omega
  calc
    _ ≤ (29*L)*nearAttempts L n t := Nat.mul_le_mul_right _ hc
    _ = 29*(L*nearAttempts L n t) := by ring
    _ ≤ 29*(32*n*L) := Nat.mul_le_mul_left _ ha
    _ = _ := by ring

#print axioms actual_decoder
#print axioms actual_overlap
#print axioms overlap_budget
end AssemblyP1.CleanRAMLocalCertificate
