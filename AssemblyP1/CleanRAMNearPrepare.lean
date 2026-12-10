import AssemblyP1.CleanRAMNearPrepareSetup

/-! One operational composition of histogram construction, contiguous
holdout-pair export and indirect representative-pair export. The
three outputs occupy fixed disjoint regions, and no output buffer has
to be initialized by the caller. The input item and representative-ID
arrays are still explicit prerequisites. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearPrepare
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMNearPrepareSetup CleanRAMNearRegion
open CleanRAMLocalHistogram CleanCandidateHistogram CleanCandidateLocalScore CleanLocalFilter
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMSparseAccum (FlatMem)
open CleanRAMCopy (Outside)
open CleanRAMNumeric (Arith)

def itemBase (base L : ℕ) : ℕ := endAddr base L
def cellBase (base L : ℕ) : ℕ := itemBase base L+10*L
def repIDBase (base L : ℕ) : ℕ := cellBase base L+25*L
def prepEnd (base L : ℕ) : ℕ := repIDBase base L+2*L

structure Layout (c : Config) : Prop where
  items : c.items=itemBase c.base c.L
  cells : c.cells=cellBase c.base c.L
  repIDs : c.repIDs=repIDBase c.base c.L
  spill : c.spill=spillBase c.base c.L
  h : c.h≤2*c.L
  K : c.K≤5*c.L
  R : c.R≤2*c.L

theorem layout_values (c : Config) (h : Layout c) :
    c.items=c.base+20*c.L+64 ∧
    c.cells=c.base+30*c.L+64 ∧
    c.repIDs=c.base+55*c.L+64 ∧ c.spill=c.base+20*c.L := by
  simp [h.items,h.cells,h.repIDs,h.spill,itemBase,cellBase,repIDBase,endAddr,spillBase]
  omega

theorem flat_frame {w : ℕ} (s t : State w) (base : ℕ) (xs : List (ℕ×ℕ))
    (h : FlatMem s base xs)
    (hf : ∀ i<2*xs.length,t.mem (encode w (base+i))=s.mem (encode w (base+i))) :
    FlatMem t base xs := by
  intro i hi
  obtain ⟨h1,h2⟩ := h i hi
  constructor
  · rw [hf _ (by omega)]; exact h1
  · rw [show base+2*i+1=base+(2*i+1) by omega,hf _ (by omega)]
    simpa [Nat.add_assoc] using h2

theorem cells_frame {w : ℕ} (s t : State w) (base : ℕ) (a : Array Cell)
    (h : CellsAt s base a)
    (hf : ∀ i<5*a.size,t.mem (encode w (base+i))=s.mem (encode w (base+i))) :
    CellsAt t base a := by
  intro i hi
  apply CleanRAMLocalPairs.cell_frame s t _ _ (h i hi)
  intro j hj
  rw [show base+5*i+j=base+(5*i+j) by omega,hf _ (by omega)]

theorem prepare_runs {w : ℕ} (s : State w) (c : Config)
    (xs : List Item) (rs : List ℕ)
    (hc : ConfigAt s c) (hl : Layout c) (hL : 2≤c.L)
    (hw : prepEnd c.base c.L<2^w)
    (hxs : xs.length=c.h) (hrs : rs.length=c.R)
    (hids : ∀ e∈xs,e.1<c.K) (hrep : ∀ i∈rs,i<c.K)
    (hi : ItemsAt s c.items xs) (hr : IDsAt s c.repIDs rs) :
    ∃ t k,Runs prepareCode s t k ∧ k≤600*c.L ∧ ConfigAt t c ∧
      FlatMem t (pairsBase c.base c.L) (pairs c.K (aggregate c.K xs)) ∧
      FlatMem t (repsBase c.base c.L) (representativePairs (aggregate c.K xs) rs) ∧
      (∀ r∈controlRegs,t.get r=s.get r) ∧
      (∀ b : Word w,Outside b c.cells (5*c.K) →
        Outside b (pairsBase c.base c.L) (2*c.K) →
        Outside b (repsBase c.base c.L) (2*c.R) → t.mem b=s.mem b) ∧
      t.bits=s.bits := by
  obtain ⟨hitems,hcells,hrepIDs,hspill⟩ := layout_values c hl
  have hend : c.base+57*c.L+64<2^w := by
    unfold prepEnd repIDBase cellBase itemBase endAddr spillBase at hw
    omega
  have hsmall : 8<2^w := by omega
  have hH := hl.h
  have hK := hl.K
  have hR := hl.R
  have hpbase : pairsBase c.base c.L=c.base+8*c.L := rfl
  have hrbase : repsBase c.base c.L=c.base+4*c.L := rfl
  let a := aggregate c.K xs
  have hasize : a.size=c.K := aggregate_size c.K xs
  obtain ⟨s1,hs1,hsr,hsk,hs1m,hs1b⟩ := hist_setup_runs s c hc hsmall
  have hitems1 : ItemsAt s1 c.items xs :=
    items_frame s s1 c.items xs hi (fun _ _=>congrFun hs1m _)
  obtain ⟨s2,hs2,ha2,hf2,hb2⟩ :=
    aggregate_runs s1 c.items c.cells c.K xs (by rw [hxs]; exact hsr) hsk
      (by rw [hxs]; omega) (by omega) (by rw [hxs]; omega) hids hitems1
  have hrun2 : Runs histCode s s2 (1+15+(40*c.K+78*xs.length+15)) := Runs.seq hs1 hs2
  have hregs2 (r : Reg) (hm : r∈controlRegs) : s2.get r=s.get r :=
    run_frame hrun2 (hist_preserves r hm)
  have hc2 : ConfigAt s2 c := config_frame s s2 c hc hregs2
  have hf2' (b : Word w) (hb : Outside b c.cells (5*c.K)) : s2.mem b=s.mem b :=
    (hf2 b hb).trans (congrFun hs1m b)
  have ha2' : CellsAt s2 c.cells a := ha2
  have hcount : ∀ i<a.size,a[i]!.count<2^w := by
    intro i hi'
    change ((aggregate c.K xs)[i]!).count<_
    rw [aggregate_count _ _ _ (by omega)]
    have hh := List.countP_le_length (p:=fun e : Item => e.1=i) (l:=xs)
    omega
  obtain ⟨s3,hs3,hpr,hs3m,hs3b⟩ := pair_setup_runs s2 c hc2 hsmall (by omega)
  have ha3 : CellsAt s3 c.cells a :=
    cells_frame s2 s3 _ _ ha2' (fun _ _=>congrFun hs3m _)
  obtain ⟨s4,hs4,hp4,hf4,hb4⟩ := CleanRAMLocalPairs.pairs_runs s3 c.cells (pairsBase c.base c.L) a
    (by rw [hasize]; exact hpr) (by rw [hasize]; omega) (by rw [hasize]; omega)
    (by rw [hasize]; omega) hcount ha3
  rw [hasize] at hs4 hp4 hf4
  have hrun4 : Runs pairCode s2 s4 (1+21+(27*c.K+1)) := Runs.seq hs3 hs4
  have hregs4 (r : Reg) (hm : r∈controlRegs) : s4.get r=s2.get r :=
    run_frame hrun4 (pair_preserves r hm)
  have hc4 : ConfigAt s4 c := config_frame s2 s4 c hc2 hregs4
  have hf4' (b : Word w) (hb : Outside b (pairsBase c.base c.L) (2*c.K)) : s4.mem b=s2.mem b :=
    (hf4 b hb).trans (congrFun hs3m b)
  have ha4 : CellsAt s4 c.cells a := by
    apply cells_frame s2 s4 _ _ ha2'
    intro i hi'
    apply hf4'
    unfold Outside
    rw [encode_exact _ _ (by rw [hasize] at hi'; omega)]
    rw [hasize] at hi'
    omega
  have hr4 : IDsAt s4 c.repIDs rs := by
    intro i hi'
    have haddr : c.repIDs+i<2^w := by omega
    rw [hf4' _ (by unfold Outside; rw [encode_exact _ _ haddr]; omega),
      hf2' _ (by unfold Outside; rw [encode_exact _ _ haddr]; omega)]
    exact hr i hi'
  obtain ⟨s5,hs5,hrr,hs5m,hs5b⟩ := rep_setup_runs s4 c hc4 hsmall (by omega)
  have ha5 : CellsAt s5 c.cells a :=
    cells_frame s4 s5 _ _ ha4 (fun _ _=>congrFun hs5m _)
  have hr5 : IDsAt s5 c.repIDs rs := by
    intro i hi'
    rw [hs5m]
    exact hr4 i hi'
  obtain ⟨s6,hs6,_,hr6,hf6,hb6⟩ := CleanRAMRepresentativePairs.loop_runs s5 c.repIDs
    (repsBase c.base c.L) c.cells rs a (by rw [hrs]; exact hrr)
    (by rw [hrs]; omega) (by rw [hrs]; omega) (by rw [hasize]; omega)
    (by rw [hrs]; omega) (by rw [hasize,hrs]; omega)
    (by rw [hasize]; exact hrep) hr5 ha5
  rw [hrs] at hs6 hf6
  have hrun6 : Runs repCode s4 s6 (1+25+(30*c.R+1)) := Runs.seq hs5 hs6
  have hregs6 (r : Reg) (hm : r∈controlRegs) : s6.get r=s4.get r :=
    run_frame hrun6 (rep_preserves r hm)
  have hc6 : ConfigAt s6 c := config_frame s4 s6 c hc4 hregs6
  have hf6' (b : Word w) (hb : Outside b (repsBase c.base c.L) (2*c.R)) : s6.mem b=s4.mem b :=
    (hf6 b hb).trans (congrFun hs5m b)
  have hp6 : FlatMem s6 (pairsBase c.base c.L) (pairs c.K a) := by
    apply flat_frame s4 s6 _ _ hp4
    intro i hi'
    have hlen : (pairs c.K a).length=c.K := CleanNearRuntime.pairs_length _ _
    apply hf6'
    unfold Outside
    rw [encode_exact _ _ (by rw [hlen] at hi'; omega)]
    rw [hlen] at hi'
    omega
  have hrun := Runs.seq hrun2 (Runs.seq hrun4 hrun6)
  refine ⟨s6,_,hrun,?_,hc6,hp6,hr6,?_,?_,?_⟩
  · rw [hxs]; omega
  · intro r hm
    exact (hregs6 r hm).trans ((hregs4 r hm).trans (hregs2 r hm))
  · intro b hb hp' hr'
    exact (hf6' b hr').trans ((hf4' b hp').trans (hf2' b hb))
  · exact hb6.trans (hs5b.trans (hb4.trans (hs3b.trans (hb2.trans hs1b))))

#print axioms prepare_runs
end AssemblyP1.CleanRAMNearPrepare
