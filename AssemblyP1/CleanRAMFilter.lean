import AssemblyP1.CleanRAMNumeric
import AssemblyP1.CleanRAMCallSites

/-! Fixed instruction blocks for actual rounded candidate multiplicities
and integer representative frequency checks. No real-valued arithmetic or
arbitrary precision likelihood computation is a RAM primitive. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMFilter
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanIntegerArithmetic CleanIntegerFilter CleanRAMCallSites

-- Inputs 0=h, 1=c, 2=m; output 7=roundDiv(h*c,m).
def rounding : List Arith :=
  [.imm 3 2,.bin .mul 4 0 1,.bin .mul 4 4 3,.bin .add 5 4 2,
   .bin .mul 6 2 3,.bin .div 7 5 6]

def roundCode : Code := block (rounding.map Arith.instr)

theorem round_runs {w : ℕ} (s : State w) (h c m : ℕ)
    (hw : 2<2^w) (hn : 2*h*c+m<2^w) (hd : 2*m<2^w)
    (h0 : regVal s 0=h) (h1 : regVal s 1=c) (h2 : regVal s 2=m) :
    ∃ t,Runs roundCode s t 13 ∧ regVal t 7=roundDiv (h*c) m ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have he : h*c*2=2*h*c := by ring
  have hm : m*2=2*m := Nat.mul_comm _ _
  have hp : h*c<2^w := by nlinarith
  have hsafe : Safe w rounding (regVal s) := by
    simp [rounding,Safe,Arith.result,Arith.update,Arith.dst,natEval,h0,h1,h2,he,hm]
    exact ⟨hw,hp,by omega,hn,hd,(Nat.div_le_self _ _).trans_lt hn⟩
  obtain ⟨t,hr,hv,hmemory,htape⟩ := block_refines rounding s hsafe
  refine ⟨t,hr,?_,hmemory,htape⟩
  rw [hv]
  simp [rounding,calculate,Arith.result,Arith.update,Arith.dst,natEval,h0,h1,h2,he,hm,roundDiv]
  congr 1
  ring

-- Inputs 0=m, 1=h, 2=a, 3=c, 4=k.
-- 6=20*a*m, 7=20*h*c, 8=h*k, 9=y+tol, 10=x+tol.
-- 11/12 are bad-inequality flags; output 15 is their negated disjunction.
def tolerance : List Arith :=
  [.imm 5 20,.bin .mul 6 2 0,.bin .mul 6 6 5,
   .bin .mul 7 1 3,.bin .mul 7 7 5,.bin .mul 8 1 4,
   .bin .add 9 7 8,.bin .add 10 6 8,
   .bin .lt 11 9 6,.bin .lt 12 10 7,
   .bin .add 13 11 12,.imm 14 0,.bin .eq 15 13 14]

def withinCode : Code := block (tolerance.map Arith.instr)

theorem within_runs {w : ℕ} (s : State w) (m h a c k : ℕ)
    (hw : 20<2^w) (hA : 20*a*m+h*k<2^w) (hB : 20*h*c+h*k<2^w)
    (h0 : regVal s 0=m) (h1 : regVal s 1=h) (h2 : regVal s 2=a)
    (h3 : regVal s 3=c) (h4 : regVal s 4=k) :
    ∃ t,Runs withinCode s t 27 ∧ (regVal t 15=1 ↔ within m h a c k) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have heA : a*m*20=20*a*m := by ring
  have heB : h*c*20=20*h*c := by ring
  have ha : a*m<2^w := by nlinarith
  have hc : h*c<2^w := by nlinarith
  have hsafe : Safe w tolerance (regVal s) := by
    simp [tolerance,Safe,Arith.result,Arith.update,Arith.dst,natEval,h0,h1,h2,h3,h4,heA,heB]
    split_ifs <;> omega
  obtain ⟨t,hr,hv,hmemory,htape⟩ := block_refines tolerance s hsafe
  refine ⟨t,hr,?_,hmemory,htape⟩
  rw [hv]
  simp [tolerance,calculate,Arith.result,Arith.update,Arith.dst,natEval,h0,h1,h2,h3,h4,heA,heB,within]

/-- Rounded multiplicities on actual training inputs fit the chosen
word width even before balance or filter validation. -/
theorem round_actual {n L h c : ℕ} (s : State (width n L))
    (hL : 2≤L) (hh : h≤n+L) (hc : c≤n/3)
    (h0 : regVal s 0=h) (h1 : regVal s 1=c) (h2 : regVal s 2=n/3) :
    ∃ t,Runs roundCode s t 13 ∧ regVal t 7=roundDiv (h*c) (n/3) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hb := filter_bound_fit n L hL
  have hsmall : 2<2^width n L := by omega
  have hs := CleanActualWordBounds.filterArithmetic_le (n/3) h 0 c 0 (n+L)
    (by omega) hh (by omega) (by omega) (by omega)
  exact round_runs s h c (n/3) hsmall (hs.2.2.2.2.2.1.trans_lt hb)
    (hs.2.2.2.2.2.2.trans_lt hb) h0 h1 h2

/-- Length and nonzero-minimum tests use three integer comparisons.
Inputs 0=m, 1=h, 2=k; result 15. -/
def lengthGuard : List Arith :=
  [.imm 3 9,.imm 4 10,.imm 5 11,.bin .mul 6 0 3,
   .bin .mul 7 1 2,.bin .mul 7 7 4,.bin .mul 8 0 5,
   .bin .lt 9 7 6,.bin .lt 10 8 7,.imm 11 0,
   .bin .eq 12 2 11,.bin .add 13 9 10,.bin .add 13 13 12,.bin .eq 15 13 11]

def lengthCode : Code := block (lengthGuard.map Arith.instr)

theorem length_runs {w : ℕ} (s : State w) (m h k : ℕ)
    (hw : 20<2^w) (hm9 : 9*m<2^w) (hm11 : 11*m<2^w)
    (hhk : 10*h*k<2^w)
    (h0 : regVal s 0=m) (h1 : regVal s 1=h) (h2 : regVal s 2=k) :
    ∃ t,Runs lengthCode s t 29 ∧
      (regVal t 15=1 ↔ 0<k ∧ lengthInterval m h k) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have he9 : m*9=9*m := by ring
  have he11 : m*11=11*m := by ring
  have he10 : h*k*10=10*h*k := by ring
  have hk : h*k<2^w := by nlinarith
  have hsafe : Safe w lengthGuard (regVal s) := by
    simp [lengthGuard,Safe,Arith.result,Arith.update,Arith.dst,natEval,h0,h1,h2,he9,he11,he10]
    split_ifs <;> omega
  obtain ⟨t,hr,hv,hmemory,htape⟩ := block_refines lengthGuard s hsafe
  refine ⟨t,hr,?_,hmemory,htape⟩
  rw [hv]
  simp [lengthGuard,calculate,Arith.result,Arith.update,Arith.dst,natEval,h0,h1,h2,he9,he11,he10,
    lengthInterval]
  omega

theorem within_actual {n L h a c k : ℕ} (s : State (width n L))
    (hL : 2≤L) (hh : h≤n+L) (ha : a≤h) (hc : c≤n/3) (hk : k≤n/3)
    (h0 : regVal s 0=n/3) (h1 : regVal s 1=h) (h2 : regVal s 2=a)
    (h3 : regVal s 3=c) (h4 : regVal s 4=k) :
    ∃ t,Runs withinCode s t 27 ∧ (regVal t 15=1 ↔ within (n/3) h a c k) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hb := filter_bound_fit n L hL
  have hsmall : 20<2^width n L := by nlinarith
  have hs := CleanActualWordBounds.filterArithmetic_le (n/3) h a c k (n+L)
    (by omega) hh (ha.trans hh) (by omega) (by omega)
  exact within_runs s _ _ _ _ _ hsmall (hs.2.2.2.1.trans_lt hb)
    (hs.2.2.2.2.1.trans_lt hb) h0 h1 h2 h3 h4

theorem length_actual {n L h k : ℕ} (s : State (width n L))
    (hL : 2≤L) (hh : h≤n+L) (hk : k≤n/3)
    (h0 : regVal s 0=n/3) (h1 : regVal s 1=h) (h2 : regVal s 2=k) :
    ∃ t,Runs lengthCode s t 29 ∧
      (regVal t 15=1 ↔ 0<k ∧ lengthInterval (n/3) h k) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hb := filter_bound_fit n L hL
  have hsmall : 20<2^width n L := by nlinarith
  have hs := CleanActualWordBounds.filterArithmetic_le (n/3) h 0 0 k (n+L)
    (by omega) hh (by omega) (by omega) (by omega)
  exact length_runs s _ _ _ hsmall (hs.1.trans_lt hb) (hs.2.1.trans_lt hb)
    (hs.2.2.1.trans_lt hb) h0 h1 h2

#print axioms round_runs
#print axioms within_runs
#print axioms round_actual
#print axioms length_runs
#print axioms length_actual
#print axioms within_actual
end AssemblyP1.CleanRAMFilter
