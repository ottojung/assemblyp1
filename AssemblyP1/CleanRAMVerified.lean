import AssemblyP1.CleanRAMEndToEnd
import AssemblyP1.CleanRAMConfidence

/-! Observable operational estimator: a deterministic interpreter stops
at the first halt, and its returned DNA is decoded directly from the
explicit output cells. This is a semantics wrapper, not a subroutine
of the RAM program. The same machine output satisfies the established
finite-sample minimax comparison. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMVerified
open SourceFaithfulIs ResearchQuestions FiniteReadRecovery FiniteReadRecoveryGenome
open CleanRAMMachine CleanRAMArithmetic CleanRAMMachineStep
open CleanRAMDecode (regVal)
open CleanRAMEndToEnd CleanExplicitOutput CleanRAMOutput CleanRAMReturn
open CleanMinimaxDefinition CleanBoundaryL CleanLinearRuntime

/-- Stop on the first halt; exhausted fuel on a nonempty control stack
is failure, not an invented result. -/
def runUntil {w : ℕ} : ℕ → Config w → Option (State w)
  | _,([],s) => some s
  | 0,(_::_,_) => none
  | k+1,(c::cs,s) => (next (c::cs,s)).bind (runUntil k)

theorem runUntil_of_advance {w : ℕ} {j fuel : ℕ} {c : Config w} {s : State w}
    (h : advance j c=some ([],s)) (hf : j≤fuel) :
    runUntil fuel c=some s := by
  induction j generalizing fuel c with
  | zero =>
    have hc : c=([],s) := Option.some.inj h
    subst c
    cases fuel <;> rfl
  | succ j ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨cs,t⟩ := c
      cases cs with
      | nil => simp [advance,next] at h
      | cons c cs =>
        change (next (c::cs,t)).bind (advance j)=some ([],s) at h
        cases hn : next (c::cs,t) with
        | none => simp [hn] at h
        | some q =>
          have hq : advance j q=some ([],s) := by simpa only [hn,Option.bind_some] using h
          simp only [runUntil,hn,Option.bind_some]
          exact ih hq (by omega)

def budget (C n L : ℕ) : ℕ := C*max 1 n*L

/-- Decode the external output convention. Zero length is an invalid
output and maps to a fixed nonempty default. Correct runs never use
that branch, nor require reduction of an invalid DNA symbol. -/
def readoutLength {w : ℕ} (s : State w) (len : ℕ) : DNAGenome :=
  if h : 0<len then
    ⟨len,h,fun i=>⟨(s.mem (encode w i.val)).val%4,Nat.mod_lt _ (by decide)⟩⟩
  else CleanStatisticalTheorem.fallback 1

def readout {w : ℕ} (s : State w) : DNAGenome := readoutLength s (regVal s 27)

theorem readout_eq {w : ℕ} (s : State w) (D : DNAGenome)
    (h : Returned s D) (hw : 4≤2^w) : readout s=D := by
  have hm := read_of_output s 0 D h.data
  have he : (fun i : Fin D.len=>⟨(s.mem (encode w i.val)).val%4,Nat.mod_lt _ (by decide)⟩ : Fin D.len → DNA)=D.sym := by
    funext i
    apply Fin.ext
    have hi := (D.sym i).isLt
    have hh : s.mem (encode w i.val)=encode w (D.sym i).val := by simpa only [Nat.zero_add] using hm i
    change (s.mem (encode w i.val)).val%4=(D.sym i).val
    rw [hh,encode_exact _ _ (by omega),Nat.mod_eq_of_lt hi]
  unfold readout
  rw [h.len]
  unfold readoutLength
  rw [dite_eq_left D.len_pos]
  cases D with
  | mk len hp sym =>
    dsimp only at he
    rw [he]

def runState (program : Code) (C : ℕ) {n L : ℕ} (bs : List Bool) (r : Input n L) :
    Option (State (width n L)) :=
  runUntil (budget C n L) ([program],initial r bs)

/-- The deterministic genome produced by a bounded execution. The
fallback on interpreter failure is only to make this observation total;
the termination theorem rules it out on normalized inputs. -/
def estimate (program : Code) (C : ℕ) {n L : ℕ} (bs : List Bool) (r : Input n L) : DNAGenome :=
  match runState program C bs r with
  | some s => readout s
  | none => CleanStatisticalTheorem.fallback L

theorem budget_enough {n L : ℕ} (hL : 2≤L) :
    (6*513*(CleanGuardSuccess.workK+6)+543*(CleanGuardSuccess.workK+2)+266400)*(n*L+L)+2800
      ≤ budget constant n L := by
  let A := 6*513*(CleanGuardSuccess.workK+6)+543*(CleanGuardSuccess.workK+2)+266400
  change A*(n*L+L)+2800≤(2*A+2800)*max 1 n*L
  have h1 : n*L≤ max 1 n*L := Nat.mul_le_mul_right L (le_max_right _ _)
  have h2 : L≤ max 1 n*L := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right L (le_max_left 1 n)
  have h3 : 1≤ max 1 n*L := by omega
  have hh : A*(n*L+L)≤A*(2*(max 1 n*L)) := Nat.mul_le_mul_left A (by omega)
  have ha : 2800≤2800*(max 1 n*L) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2800 h3
  calc
    A*(n*L+L)+2800 ≤ A*(2*(max 1 n*L))+2800*(max 1 n*L) := Nat.add_le_add hh ha
    _ = (2*A+2800)*max 1 n*L := by ring

/-- Runtime and source equality for the actual machine, including zero
reads. For positive n the sharper bound is C*n*L. -/
theorem machine_spec {n L : ℕ} (r : Input n L) (bs : List Bool) (hL : 2≤L)
    (hbs : CleanRAMConfidence.Normalized bs) :
    ∃ t k,advance k ([CleanRAMComplete.code],initial r bs)=some ([],t) ∧
      k≤budget constant n L ∧ runState CleanRAMComplete.code constant bs r=some t ∧
      regVal t 27=(output bs r).size ∧ OutputAt t 0 (output bs r) ∧
      readout t=outputGenome bs r := by
  obtain ⟨t,k,ht,hk,hlen,hout⟩ := halts r bs hL hbs
  have hk' := hk.trans (budget_enough (n:=n) hL)
  have hr : Returned t (CleanConcreteComposition.concreteClean L n bs (readAt r)) :=
    ⟨by simpa only [output,Array.size_ofFn] using hlen,hout⟩
  refine ⟨t,k,ht,hk',runUntil_of_advance ht hk',hlen,hout,?_⟩
  rw [outputGenome_eq]
  exact readout_eq t _ hr (CleanRAMLocalCertificate.input_width n L hL).2.2.2.2

theorem estimate_eq {n L : ℕ} (r : Input n L) (bs : List Bool) (hL : 2≤L)
    (hbs : CleanRAMConfidence.Normalized bs) :
    estimate CleanRAMComplete.code constant bs r=outputGenome bs r := by
  obtain ⟨t,k,ht,hk,hs,hlen,hout,he⟩ := machine_spec r bs hL hbs
  unfold estimate
  rw [hs]
  exact he

open scoped Classical in
/-- An unrestricted randomized comparator at m reads (which may know B)
is matched by the same deterministic fixed RAM program at 10^10*m or
more reads, uniformly in the unknown length and in L. -/
theorem competitive_machine (B L m n : ℕ) (δ : ℝ) (hL : 2≤L) (hLB : L≤B)
    (hδ0 : 0<δ) (hδ : δ≤1/8) (hm : Feasible B L m δ) (hn : 10000000000*m≤n) :
    ∀ S,InClass B L S →
      eventProb (circularReadPMF S L) n (fun r=>
        ¬IsRotation (estimate CleanRAMComplete.code constant
          (CleanRAMConfidence.encode (exponent δ)) (materialize r)) S)≤δ := by
  intro S hS
  simpa only [estimate_eq _ _ hL (CleanRAMConfidence.normalized _)] using
    competitiveOutput B L m n δ _ (CleanRAMConfidence.value _) hL hLB hδ0 hδ hm hn S hS

open scoped Classical in
/-- A single program and an absolute constant work for all dimensions,
all normalized confidence encodings, and all true genomes in the
comparison class. The statistical conclusion refers to the actual
machine output, not to a separately specified estimator. -/
theorem uniform_clean_machine :
    ∃ (program : Code) (C : ℕ), 0<C ∧
      (∀ (n L : ℕ) (bs : List Bool) (r : Input n L),
        2≤L → CleanRAMConfidence.Normalized bs →
        ∃ t k,advance k ([program],initial r bs)=some ([],t) ∧
          k≤C*max 1 n*L ∧
          runState program C bs r=some t ∧
          regVal t 27=(estimate program C bs r).len ∧
          OutputAt t 0 (Array.ofFn (estimate program C bs r).sym)) ∧
      (∀ (B L m n : ℕ) (δ : ℝ),
        2≤L → L≤B → 0<δ → δ≤1/8 → Feasible B L m δ →
        10000000000*m≤n →
        ∀ S,InClass B L S →
          eventProb (circularReadPMF S L) n (fun r=>
            ¬IsRotation (estimate program C
              (CleanRAMConfidence.encode (exponent δ)) (materialize r)) S)≤δ) := by
  refine ⟨CleanRAMComplete.code,constant,by decide,?_,?_⟩
  · intro n L bs r hL hbs
    obtain ⟨t,k,ht,hk,hs,hlen,hout,he⟩ := machine_spec r bs hL hbs
    have hh : estimate CleanRAMComplete.code constant bs r=CleanConcreteComposition.concreteClean L n bs (readAt r) :=
      (estimate_eq r bs hL hbs).trans (outputGenome_eq bs r)
    refine ⟨t,k,ht,hk,hs,?_,?_⟩
    · rw [hh]
      simpa only [output,Array.size_ofFn] using hlen
    · rw [hh]
      exact hout
  · intro B L m n δ hL hLB hδ0 hδ hm hn
    exact competitive_machine B L m n δ hL hLB hδ0 hδ hm hn

#print axioms runUntil_of_advance
#print axioms machine_spec
#print axioms competitive_machine
#print axioms uniform_clean_machine
end AssemblyP1.CleanRAMVerified
