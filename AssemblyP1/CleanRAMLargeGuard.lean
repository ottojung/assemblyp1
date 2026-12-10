import AssemblyP1.CleanRAMLargeLogBound
import AssemblyP1.CleanSharedLogScan

/-! The constant-size finite-word arithmetic after the exact
representative minimum and binary-log scan. This code returns an
explicit option flag, not a cap whose value ambiguously encodes failure.
Connectivity is a supplied Boolean and must be established separately. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeGuard
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanGuardSuccess CleanNearEnumerator CleanIntegerArithmetic
open CleanRAMReachMarks (boolWord)
open CleanGuardedLengthScan CleanSharedLogScan CleanObservedGraph
variable {w : ℕ}

def stat : List Arith :=
  [.imm 2 3,.bin .div 2 0 2,.imm 4 1000000,.bin .mul 5 31 31,
   .bin .mul 5 4 5,.bin .mul 5 5 1,.bin .lt 3 2 5,.imm 4 1,.bin .sub 3 4 3]
def cap : List Arith :=
  [.imm 5 11,.bin .mul 5 5 2,.imm 6 10,.bin .mul 6 6 12,.bin .div 4 5 6]
def work : List Arith :=
  [.bin .add 5 28 15,.bin .mul 5 4 5,.imm 6 16,.bin .mul 6 6 0,
   .bin .mul 6 6 31,.bin .lt 5 6 5,.imm 6 1,.bin .sub 5 6 5,
   .imm 7 0,.bin .lt 7 7 12,.bin .mul 3 3 5,.bin .mul 3 3 7,.bin .mul 3 3 29]
def acode (xs : List Arith) := block (xs.map Arith.instr)
def code : Code := .seq (acode stat) (.seq (acode cap) (acode work))

theorem stat_runs (s : State w) (n L t : ℕ)
    (h0 : regVal s 0=n) (h31 : regVal s 31=L) (h1 : regVal s 1=t)
    (hL : 2≤L) (ht : 0<t) (hf : statK*L^2*t<2^w) :
    ∃ u,Runs (acode stat) s u 19 ∧ regVal u 2=n/3 ∧
      regVal u 3=boolWord (largeStatGuardB n L t statK) ∧ u.mem=s.mem ∧ u.bits=s.bits := by
  have hfit : 1000000*(L*L)*t<2^w := by simpa [statK,pow_two] using hf
  have hprod : 1000000*(L*L)<2^w := by
    have h := Nat.le_mul_of_pos_right (1000000*(L*L)) ht
    omega
  have hLL : L*L<2^w := by omega
  have hconst : 1000000<2^w := by
    have hh : 1≤L*L := by have h : 0<L*L := Nat.mul_pos (by omega) (by omega); omega
    have h := Nat.mul_le_mul_left 1000000 hh
    omega
  have hn : n<2^w := h0 ▸ (s.get 0).isLt
  have hdiv := Nat.div_le_self n 3
  have hw : w≠0 := by intro h; simp [h] at hconst
  have hs : Safe w stat (regVal s) := by
    simp [stat,Safe,Arith.result,Arith.update,Arith.dst,natEval,h0,h31,h1,
      show 3<2^w by omega,show n/3<2^w by omega,hconst,hLL,hprod,hfit,hw]
    split_ifs <;> omega
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines stat s hs
  refine ⟨u,hu,?_,?_,hum,hub⟩
  · rw [hur]; simp [stat,calculate,Arith.result,Arith.update,Arith.dst,natEval,h0]
  · rw [hur]
    simp [stat,calculate,Arith.result,Arith.update,Arith.dst,natEval,h0,h31,h1,
      boolWord,largeStatGuardB,statK,pow_two]
    by_cases h : 1000000*(L*L)*t≤n/3
    · simp [h,show ¬ n/3<1000000*(L*L)*t by omega]
    · simp [h,show n/3<1000000*(L*L)*t by omega]

theorem cap_runs (s : State w) (m k : ℕ)
    (h2 : regVal s 2=m) (h12 : regVal s 12=k)
    (hc : 11<2^w) (hn : 11*m<2^w) (hd : 10*k<2^w) :
    ∃ u,Runs (acode cap) s u 11 ∧ regVal u 4=lengthCap m k ∧
      u.mem=s.mem ∧ u.bits=s.bits := by
  have hdiv := Nat.div_le_self (11*m) (10*k)
  have hs : Safe w cap (regVal s) := by
    simp [cap,Safe,Arith.result,Arith.update,Arith.dst,natEval,h2,h12,hc,hn,hd,
      show 10<2^w by omega,show (11*m)/(10*k)<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines cap s hs
  refine ⟨u,hu,?_,hum,hub⟩
  rw [hur]; simp [cap,calculate,Arith.result,Arith.update,Arith.dst,natEval,h2,h12,lengthCap]

theorem work_runs (s : State w) (n L h E logN k : ℕ) (b accepted : Bool)
    (h0 : regVal s 0=n) (h31 : regVal s 31=L) (h4 : regVal s 4=h)
    (h28 : regVal s 28=E) (h15 : regVal s 15=logN) (h12 : regVal s 12=k)
    (h3 : regVal s 3=boolWord b) (h29 : regVal s 29=boolWord accepted)
    (hL : 2≤L) (hc : 16<2^w) (hsum : E+logN<2^w)
    (hl : h*(E+logN)<2^w) (hr : workK*n*L<2^w) :
    ∃ u,Runs (acode work) s u 27 ∧
      regVal u 3=boolWord (b && largeWorkGuardB h E logN n L workK && decide (0<k) && accepted) ∧
      u.mem=s.mem ∧ u.bits=s.bits := by
  have hr' : 16*n*L<2^w := hr
  have hn : 16*n<2^w := by
    have h := Nat.le_mul_of_pos_right (16*n) (show 0<L by omega)
    omega
  have hmul : (E+logN)*h<2^w := by rw [Nat.mul_comm]; exact hl
  have hs : Safe w work (regVal s) := by
    simp [work,Safe,Arith.result,Arith.update,Arith.dst,natEval,h0,h31,h4,h28,h15,h12,h3,h29,
      hsum,hl,hr',hn,hc,show 1<2^w by omega,show 0<2^w by omega]
    cases b <;> cases accepted <;>
      simp [boolWord] <;> split_ifs <;> omega
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines work s hs
  refine ⟨u,hu,?_,hum,hub⟩
  rw [hur]
  simp [work,calculate,Arith.result,Arith.update,Arith.dst,natEval,h0,h31,h4,h28,h15,h12,h3,h29,
    boolWord,largeWorkGuardB,workK]
  cases b <;> cases accepted <;> simp
  by_cases he : h*(E+logN)≤16*n*L <;> by_cases hk : 0<k <;>
      simp [he,hk,show (16*n*L<h*(E+logN)) ↔ ¬h*(E+logN)≤16*n*L by omega]

theorem option_eq {L K : ℕ} (n t : ℕ) (es : List (Arc L K))
    (flag : Arc L K → Bool) (accepted : Bool) :
    let k := repMinimum es flag
    let h := lengthCap (n/3) k
    let b := largeStatGuardB n L t statK &&
      largeWorkGuardB h es.length (Nat.log 2 (n+L+2)+1) n L workK && decide (0<k) && accepted
    (if b then some h else none)=capForLarge n t es flag accepted := by
  dsimp only
  unfold capForLarge cap?
  cases accepted <;> simp
  case true =>
    by_cases hs : largeStatGuardB n L t statK=true <;> simp [hs]
    by_cases hk : 0<repMinimum es flag <;> simp [hk]

theorem guard_runs (s : State w) (n L t E k : ℕ) (accepted : Bool)
    (h0 : regVal s 0=n) (h31 : regVal s 31=L) (h1 : regVal s 1=t)
    (h28 : regVal s 28=E) (h15 : regVal s 15=Nat.log 2 (n+L+2)+1)
    (h12 : regVal s 12=k) (h29 : regVal s 29=boolWord accepted)
    (hL : 2≤L) (ht : 0<t) (hc : 16<2^w)
    (hstat : statK*L^2*t<2^w) (hm : 11*(n/3)<2^w) (hk : 10*k<2^w)
    (hsum : E+(Nat.log 2 (n+L+2)+1)<2^w)
    (hl : lengthCap (n/3) k*(E+(Nat.log 2 (n+L+2)+1))<2^w)
    (hw : workK*n*L<2^w) :
    let h := lengthCap (n/3) k
    ∃ u,Runs code s u 59 ∧ regVal u 4=h ∧
      regVal u 3=boolWord (largeStatGuardB n L t statK &&
        largeWorkGuardB h E (Nat.log 2 (n+L+2)+1) n L workK && decide (0<k) && accepted) ∧
      u.mem=s.mem ∧ u.bits=s.bits := by
  dsimp only
  obtain ⟨a,ha,ha2,ha3,ham,hab⟩ := stat_runs s n L t h0 h31 h1 hL ht hstat
  have ha12 : regVal a 12=k :=
    (congrArg Fin.val (run_frame ha (by simp [acode,stat,block,preserves,preservesInstr,Arith.instr]))).trans h12
  obtain ⟨b,hb,hb4,hbm,hbb⟩ := cap_runs a (n/3) k ha2 ha12 (by omega) hm hk
  have hab' := Runs.seq ha hb
  have frame (r : Reg) (h : r=0 ∨ r=31 ∨ r=28 ∨ r=15 ∨ r=12 ∨ r=29) : regVal b r=regVal s r := by
    apply congrArg Fin.val
    apply run_frame hab'
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [acode,stat,cap,block,preserves,preservesInstr,Arith.instr]
  have hb3 : regVal b 3=boolWord (largeStatGuardB n L t statK) :=
    (congrArg Fin.val (run_frame hb (by simp [acode,cap,block,preserves,preservesInstr,Arith.instr]))).trans ha3
  obtain ⟨c,hc',hc3,hcm,hcb⟩ := work_runs b n L _ E _ k _ accepted
    ((frame 0 (by decide)).trans h0) ((frame 31 (by decide)).trans h31) hb4
    ((frame 28 (by decide)).trans h28) ((frame 15 (by decide)).trans h15)
    ((frame 12 (by decide)).trans h12) hb3 ((frame 29 (by decide)).trans h29) hL hc hsum hl hw
  have hc4 : regVal c 4=lengthCap (n/3) k :=
    (congrArg Fin.val (run_frame hc' (by simp [acode,work,block,preserves,preservesInstr,Arith.instr]))).trans hb4
  exact ⟨c,Runs.seq ha (Runs.seq hb hc'),hc4,hc3,hcm.trans (hbm.trans ham),hcb.trans (hbb.trans hab)⟩

#print axioms guard_runs

#print axioms stat_runs
#print axioms cap_runs
#print axioms work_runs
#print axioms option_eq
end AssemblyP1.CleanRAMLargeGuard
