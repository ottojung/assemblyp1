import AssemblyP1.CleanRAMNumeric
import AssemblyP1.CleanRAMRegisterFrame
import AssemblyP1.CleanNearEnumerator

/-! Fixed nested loops enumerating the existing near placement grid.
The per-attempt subprogram is a fixed Code, with an explicit Runs
hypothesis (not a unit-cost callback). This theorem is the driver
composition obligation; it does not itself implement candidate scoring.
Registers 13..17 and 19 are the controller state. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearGrid
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanNearEnumerator

def initInner : List Arith :=
  [.bin .sub 15 14 13,.bin .sub 17 13 15,.bin .add 17 17 19]
def nextInner : List Arith := [.bin .add 15 15 19,.bin .sub 17 17 19]
def nextOuter : List Arith := [.bin .add 14 14 19,.bin .sub 16 16 19]
def acode (is : List Arith) : Code := block (is.map Arith.instr)
def inner (attempt : Code) : Code := .loop 17 (.seq attempt (acode nextInner))
def outer (attempt : Code) : Code :=
  .loop 16 (.seq (acode initInner) (.seq (inner attempt) (acode nextOuter)))

def innerPairs (h d q : ℕ) : List (ℕ × ℕ) :=
  (List.range' d q).map (fun x=>(h,x))
def grid (L h r : ℕ) : List (ℕ × ℕ) :=
  (List.range' h r).flatMap (fun a=>innerPairs a (a-L) (L-(a-L)+1))

@[simp] theorem innerPairs_succ (h d q : ℕ) :
    innerPairs h d (q+1)=(h,d)::innerPairs h (d+1) q := rfl
@[simp] theorem grid_succ (L h r : ℕ) :
    grid L h (r+1)=innerPairs h (h-L) (L-(h-L)+1)++grid L (h+1) r := rfl

theorem grid_eq (L r : ℕ) (hr : r≤L) : grid L (L+1) r=nearPairList L r := by
  unfold grid nearPairList innerPairs
  rw [List.range'_eq_map_range,List.flatMap_map]
  apply List.flatMap_congr
  intro j hj
  have hj' := List.mem_range.mp hj
  have he : L+1+j-L=j+1 := by omega
  rw [he,show L-(j+1)+1=L-j by omega,List.range'_eq_map_range,List.map_map]
  rfl

structure Ready {w : ℕ} (s : State w) (L h d r q : ℕ) : Prop where
  len : regVal s 13=L
  height : regVal s 14=h
  disp : regVal s 15=d
  rows : regVal s 16=r
  cols : regVal s 17=q
  one : regVal s 19=1

/-- Stability under the three register-only controller updates. -/
def Stable {w : ℕ} {A : Type} (I : State w → A → Prop) : Prop :=
  ∀ s t a, t.mem=s.mem → t.bits=s.bits →
    (∀ r : Reg,r≠14 → r≠15 → r≠16 → r≠17 → t.get r=s.get r) →
    I s a → I t a

theorem stable_block {w : ℕ} {A : Type} {I : State w → A → Prop}
    (hi : Stable I) (s : State w) (a : A) (is : List Arith)
    (hs : Safe w is (regVal s))
    (hp : ∀ r : Reg,r≠14 → r≠15 → r≠16 → r≠17 → preserves r (acode is))
    (hI : I s a) :
    ∃ t,Runs (acode is) s t (2*is.length+1) ∧
      regVal t=calculate is (regVal s) ∧ I t a := by
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines is s hs
  exact ⟨t,ht,hv,hi s t a hm hb (fun r h1 h2 h3 h4=>run_frame ht (hp r h1 h2 h3 h4)) hI⟩

theorem init_pres (r : Reg) (_h14 : r≠14) (h15 : r≠15) (_h16 : r≠16) (h17 : r≠17) :
    preserves r (acode initInner) := by
  simp [acode,initInner,Arith.instr,preserves,preservesInstr,block,h15,h17]
theorem inner_pres (r : Reg) (_h14 : r≠14) (h15 : r≠15) (_h16 : r≠16) (h17 : r≠17) :
    preserves r (acode nextInner) := by
  simp [acode,nextInner,Arith.instr,preserves,preservesInstr,block,h15,h17]
theorem outer_pres (r : Reg) (h14 : r≠14) (_h15 : r≠15) (h16 : r≠16) (_h17 : r≠17) :
    preserves r (acode nextOuter) := by
  simp [acode,nextOuter,Arith.instr,preserves,preservesInstr,block,h14,h16]

theorem init_runs {w : ℕ} {A : Type} {I : State w → A → Prop}
    (hi : Stable I) (s : State w) (a : A) (L h d r q : ℕ)
    (hr : Ready s L h d r q) (hL : L+1<2^w) (hh : h≤2*L) (hI : I s a) :
    ∃ t,Runs (acode initInner) s t 7 ∧ Ready t L h (h-L) r (L-(h-L)+1) ∧ I t a := by
  obtain ⟨hl,hh',hd,hr',hq,ho⟩ := hr
  have hs : Safe w initInner (regVal s) := by
    simp [initInner,Safe,Arith.result,Arith.update,Arith.dst,natEval,hl,hh',ho]
    omega
  obtain ⟨t,ht,hv,hIt⟩ := stable_block hi s a initInner hs init_pres hI
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_⟩,hIt⟩ <;>
    rw [hv] <;> simp [initInner,calculate,Arith.result,Arith.update,Arith.dst,natEval,hl,hh',hr',ho]

theorem next_inner_runs {w : ℕ} {A : Type} {I : State w → A → Prop}
    (hi : Stable I) (s : State w) (a : A) (L h d r q : ℕ)
    (hr : Ready s L h d r (q+1)) (hd : d+1<2^w) (hI : I s a) :
    ∃ t,Runs (acode nextInner) s t 5 ∧ Ready t L h (d+1) r q ∧ I t a := by
  obtain ⟨hl,hh,hd',hr',hq,ho⟩ := hr
  have hqfit : q+1<2^w := hq ▸ (s.get 17).isLt
  have hs : Safe w nextInner (regVal s) := by
    simp [nextInner,Safe,Arith.result,Arith.update,Arith.dst,natEval,hd',hq,ho]
    omega
  obtain ⟨t,ht,hv,hIt⟩ := stable_block hi s a nextInner hs inner_pres hI
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_⟩,hIt⟩ <;>
    rw [hv] <;> simp [nextInner,calculate,Arith.result,Arith.update,Arith.dst,natEval,hl,hh,hd',hr',hq,ho]

theorem next_outer_runs {w : ℕ} {A : Type} {I : State w → A → Prop}
    (hi : Stable I) (s : State w) (a : A) (L h d r q : ℕ)
    (hr : Ready s L h d (r+1) q) (hh : h+1<2^w) (hI : I s a) :
    ∃ t,Runs (acode nextOuter) s t 5 ∧ Ready t L (h+1) d r q ∧ I t a := by
  obtain ⟨hl,hh',hd,hr',hq,ho⟩ := hr
  have hrfit : r+1<2^w := hr' ▸ (s.get 16).isLt
  have hs : Safe w nextOuter (regVal s) := by
    simp [nextOuter,Safe,Arith.result,Arith.update,Arith.dst,natEval,hh',hr',ho]
    omega
  obtain ⟨t,ht,hv,hIt⟩ := stable_block hi s a nextOuter hs outer_pres hI
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_⟩,hIt⟩ <;>
    rw [hv] <;> simp [nextOuter,calculate,Arith.result,Arith.update,Arith.dst,natEval,hl,hh',hd,hr',hq,ho]

/-- The attempt contract is restricted to actual covering grid points.
It explicitly preserves the controller and supplies an execution
derivation of its fixed program. -/
def Attempt {w : ℕ} {A : Type} (L maxH per : ℕ) (I : State w → A → Prop)
    (f : A → ℕ × ℕ → A) (attempt : Code) : Prop :=
  ∀ s a h d r q, L<h → h≤ maxH → h≤d+L → d≤L →
    Ready s L h d (r+1) (q+1) → I s a →
    ∃ t k,Runs attempt s t k ∧ Ready t L h d (r+1) (q+1) ∧ I t (f a (h,d)) ∧ k≤per

theorem inner_runs {w : ℕ} {A : Type} {I : State w → A → Prop}
    (hi : Stable I) (L maxH per : ℕ) (f : A → ℕ × ℕ → A) (attempt : Code)
    (ha : Attempt L maxH per I f attempt)
    (s : State w) (a : A) (h d r q : ℕ)
    (hh : L<h) (hcap : h≤ maxH) (hc : h≤d+L) (hd : d+q=L+1) (hf : L+1<2^w)
    (hr : Ready s L h d (r+1) q) (hI : I s a) :
    ∃ t k,Runs (inner attempt) s t k ∧ Ready t L h (d+q) (r+1) 0 ∧
      I t ((innerPairs h d q).foldl f a) ∧ k≤q*(per+7)+1 := by
  induction q generalizing s a d with
  | zero => exact ⟨s,1,Runs.done hr.cols,by simpa using hr,hI,by simp⟩
  | succ q ih =>
    obtain ⟨u,ku,hu,hur,huI,hku⟩ := ha s a h d r q hh hcap hc (by omega) hr hI
    obtain ⟨v,hv,hvr,hvI⟩ := next_inner_runs hi u (f a (h,d)) L h d (r+1) q hur (by omega) huI
    obtain ⟨t,k,ht,htr,htI,hk⟩ := ih v (f a (h,d)) (d+1) (by omega) (by omega) hvr hvI
    have hgo : (s.get 17).val≠0 := by change regVal s 17≠0; rw [hr.cols]; omega
    refine ⟨t,1+(1+ku+5)+k,Runs.more hgo (Runs.seq hu hv) ht,?_,?_,?_⟩
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htr
    · simpa [innerPairs_succ] using htI
    · rw [Nat.succ_mul]; omega

theorem outer_runs {w : ℕ} {A : Type} {I : State w → A → Prop}
    (hi : Stable I) (L maxH per : ℕ) (f : A → ℕ × ℕ → A) (attempt : Code)
    (ha : Attempt L maxH per I f attempt)
    (s : State w) (a : A) (h d r q : ℕ)
    (hh : L<h) (hcap : h+r≤ maxH+1) (hmax : h+r≤2*L+1) (hf : 2*L+1<2^w)
    (hr : Ready s L h d r q) (hI : I s a) :
    ∃ t k,Runs (outer attempt) s t k ∧ regVal t 14=h+r ∧ regVal t 16=0 ∧
      I t ((grid L h r).foldl f a) ∧ k≤(grid L h r).length*(per+7)+16*r+1 := by
  induction r generalizing s a h d q with
  | zero =>
    exact ⟨s,1,Runs.done hr.rows,by simpa using hr.height,hr.rows,hI,by simp [grid]⟩
  | succ r ih =>
    obtain ⟨u,hu,hur,huI⟩ := init_runs hi s a L h d (r+1) q hr (by omega) (by omega) hI
    let q' := L-(h-L)+1
    have hq : h-L+q'=L+1 := by dsimp [q']; omega
    obtain ⟨v,kv,hv,hvr,hvI,hkv⟩ := inner_runs hi L maxH per f attempt ha u a h (h-L) r q'
      hh (by omega) (by omega) hq (by omega) hur huI
    obtain ⟨b,hb,hbr,hbI⟩ := next_outer_runs hi v _ L h (h-L+q') r 0 hvr (by omega) hvI
    obtain ⟨t,k,ht,htH,htR,htI,hk⟩ := ih b _ (h+1) (h-L+q') 0 (by omega) (by omega) (by omega) hbr hbI
    have hgo : (s.get 16).val≠0 := by change regVal s 16≠0; rw [hr.rows]; omega
    have hrun := Runs.more hgo (Runs.seq hu (Runs.seq hv hb)) ht
    refine ⟨t,1+(1+7+(1+kv+5))+k,hrun,by omega,htR,?_,?_⟩
    · simpa [grid_succ,List.foldl_append,q'] using htI
    · rw [grid_succ,List.length_append,Nat.add_mul]
      have hlen : (innerPairs h (h-L) (L-(h-L)+1)).length=q' := by simp [innerPairs,q']
      rw [hlen]
      omega

theorem full_grid_runs {w : ℕ} {A : Type} {I : State w → A → Prop}
    (hi : Stable I) (L r per : ℕ) (f : A → ℕ × ℕ → A) (attempt : Code)
    (ha : Attempt L (L+r) per I f attempt) (s : State w) (a : A) (d q : ℕ)
    (hr : r≤L) (hf : 2*L+1<2^w)
    (hready : Ready s L (L+1) d r q) (hI : I s a) :
    ∃ t k,Runs (outer attempt) s t k ∧ regVal t 14=L+1+r ∧ regVal t 16=0 ∧
      I t ((nearPairList L r).foldl f a) ∧ k≤r*L*(per+7)+16*r+1 := by
  obtain ⟨t,k,ht,hh,hz,hIt,hk⟩ := outer_runs hi L (L+r) per f attempt ha s a (L+1) d r q
    (by omega) (by omega) (by omega) hf hready hI
  rw [grid_eq L r hr] at hIt hk
  exact ⟨t,k,ht,hh,hz,hIt,hk.trans (by
    have h := Nat.mul_le_mul_right (per+7) (nearPairList_length_le L r)
    omega)⟩

#print axioms full_grid_runs
end AssemblyP1.CleanRAMNearGrid
