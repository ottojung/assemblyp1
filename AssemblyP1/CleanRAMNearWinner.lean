import AssemblyP1.CleanRAMScoreCopy
import AssemblyP1.CleanRAMPlacement

/-! The winner descriptor records only length and score; the represented
genome is the explicit word in the persistent winner region. This
connects the scoring/copy program to the source streaming fold on whole
genomes, including distinct genomes with the same length or score. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearWinner
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMSelection
open CleanRAMScoreFlag CleanRAMScoreCopy CleanRAMPlacement
open CleanSparseCoverageScore CleanCappedScore CleanRAMCallSites
open CleanRAMSparseAccum (FlatMem LogMem)
open CleanRAMSparseLoop (Ready)
open CleanRAMCopy (Outside)
open ResearchQuestions

def summary (a : Option (DNAGenome × ℤ)) : Option (ℕ × ℤ) :=
  a.map (fun p=>(p.1.len,p.2))

def WinnerAt {w : ℕ} (s : State w) (dst : ℕ) (a : Option (DNAGenome × ℤ)) : Prop :=
  incumbent s=summary a ∧
    ∀ D z,a=some (D,z) → ReadAt s dst D.sym

def select (a : Option (DNAGenome × ℤ)) (D : DNAGenome) (v : Option ℤ) :
    Option (DNAGenome × ℤ) :=
  match v with
  | none => a
  | some z => CleanStreamSelection.pick a (D,z)

theorem select_eq (a : Option (DNAGenome × ℤ)) (D : DNAGenome) (v : Option ℤ) :
    select a D v =
      if better (summary a) (v.map (fun z=>(D.len,z))) then v.map (fun z=>(D,z)) else a := by
  cases v with
  | none => rfl
  | some z =>
    cases a with
    | none => rfl
    | some p => simp [select,summary,better,CleanStreamSelection.pick]

theorem summary_select (a : Option (DNAGenome × ℤ)) (D : DNAGenome) (v : Option ℤ) :
    summary (select a D v) =
      if better (summary a) (v.map (fun z=>(D.len,z))) then v.map (fun z=>(D.len,z)) else summary a := by
  rw [select_eq]
  split <;> cases v <;> rfl

theorem select_step (score : DNAGenome → Option ℤ) (a : Option (DNAGenome × ℤ)) (D : DNAGenome) :
    select a D (score D)=CleanStreamSelection.step score a D := rfl

theorem map_genome_eq (D E : DNAGenome) (v : Option ℤ) (z : ℤ)
    (he : v.map (fun q=>(D,q))=some (E,z)) : D=E := by
  cases v with
  | none => simp at he
  | some q => exact (Prod.mk.inj (Option.some.inj he)).1

theorem winner_runs {n L cap m : ℕ}
    (s : State (width n L)) (cur logBase src dst spill C : ℕ)
    (D : DNAGenome) (a : Option (DNAGenome × ℤ))
    (xs : List (ℕ × ℕ)) (hn : 1≤n) (hL : 2≤L) (hc : cap≤n+L)
    (hm : m≤n) (hh : D.len≤n+L) (hDC : D.len≤C)
    (haC : ∀ E z,a=some (E,z) → E.len≤C)
    (hD : ReadAt s src D.sym) (ha : WinnerAt s dst a)
    (hr : CleanRAMSparseLoop.Ready cur logBase 0 0 xs s)
    (hf : FlatMem s cur xs)
    (hl : LogMem (n:=n) (L:=L) (cap:=cap) s logBase (D.len::2::xs.map Prod.snd))
    (hcur : cur+2*xs.length<2^width n L)
    (haddr : ∀ j∈D.len::2::xs.map Prod.snd,logBase+j<2^width n L)
    (hfit : RAMScoreFits n L cap D.len xs)
    (h11 : regVal s 11=m) (h12 : regVal s 12=D.len)
    (h17 : regVal s 17=src) (h18 : regVal s 18=dst)
    (h28 : regVal s 28=D.len) (h31 : regVal s 31=spill)
    (hspill : spill+2<2^width n L)
    (hsrc : src+D.len<2^width n L) (hdst : dst+C<2^width n L)
    (hsep : src+D.len ≤ dst ∨ dst+C ≤ src)
    (hflat : cur+2*xs.length ≤ spill ∨ spill+2 ≤ cur)
    (hlog : ∀ j∈D.len::2::xs.map Prod.snd,logBase+j<spill ∨ spill+2≤logBase+j)
    (hspSrc : src+D.len ≤ spill ∨ spill+2 ≤ src)
    (hspDst : dst+C ≤ spill ∨ spill+2 ≤ dst) :
    ∃ t k,Runs CleanRAMScoreCopy.code s t k ∧
      WinnerAt t dst (select a D (sparseScore (tableLookup n L cap) m D.len xs)) ∧
      (∀ b : Word (width n L),Outside b spill 2 → Outside b dst C → t.mem b=s.mem b) ∧
      t.bits=s.bits ∧ k≤24*xs.length+12*D.len+110 := by
  obtain ⟨t,k,ht,hinc,hcopy,hframe,hbits,hk⟩ :=
    score_copy_runs s cur logBase src dst spill xs hn hL hc hm hh hr hf hl hcur haddr hfit
      h11 h12 h17 h18 h28 h31 hspill hsrc (by omega) (by omega) hflat hlog hspSrc (by omega)
  rw [ha.1] at hinc hcopy
  let v := sparseScore (tableLookup n L cap) m D.len xs
  refine ⟨t,k,ht,⟨?_,?_⟩,?_,hbits,hk⟩
  · exact hinc.trans (summary_select a D v).symm
  · intro E z he j
    rw [select_eq] at he
    by_cases hbetter : better (summary a) (v.map (fun z=>(D.len,z)))=true
    · rw [ite_eq_left hbetter] at he hcopy
      change v.map (fun z=>(D,z))=some (E,z) at he
      have hDE := map_genome_eq D E v z he
      subst E
      exact (hcopy j.val j.isLt).trans (hD j)
    · rw [ite_eq_right hbetter] at he hcopy
      have hj := j.isLt
      have hE := haC E z he
      rw [hcopy _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
      exact ha.2 E z he j
  · intro b hb hd
    exact hframe b hb (by unfold Outside at *; omega)

#print axioms winner_runs
end AssemblyP1.CleanRAMNearWinner
