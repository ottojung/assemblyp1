import AssemblyP1.CleanRAMMachine

/-! Instruction-level execution for the same fixed RAM code. A pending
code item is a pointer to static syntax, not a copy of the program.
The continuation stack implements the structured control flow, with at
most two pushes and one pop in a dispatch. A loop pushes itself again
rather than generating an input-dependent code tree. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMMachineStep
open CleanRAMMachine

abbrev Config (w : ℕ) := List Code × State w

/-- Exactly one charged instruction or control dispatch. Halt has no
successor; no source-estimator subroutine is a machine instruction. -/
def next {w : ℕ} : Config w → Option (Config w)
  | ([],_) => none
  | (.skip::cs,s) => some (cs,s)
  | (.prim i::cs,s) => some (cs,i.exec s)
  | (.seq a b::cs,s) => some (a::b::cs,s)
  | (.branch r a b::cs,s) =>
    some ((if (s.get r).val=0 then b else a)::cs,s)
  | (.loop r b::cs,s) =>
    some (if (s.get r).val=0 then (cs,s) else (b::.loop r b::cs,s))

/-- Execute exactly k dispatches. A premature halt is distinguished from
a successful k-step execution by returning none. -/
def advance {w : ℕ} : ℕ → Config w → Option (Config w)
  | 0,s => some s
  | k+1,s => (next s).bind (advance k)

theorem advance_add {w : ℕ} (j k : ℕ) (s : Config w) :
    advance (j+k) s=(advance j s).bind (advance k) := by
  induction j generalizing s with
  | zero => simp [advance]
  | succ j ih =>
    rw [show j+1+k=j+k+1 by omega]
    simp only [advance]
    cases h : next s with
    | none => rfl
    | some t => simp only [Option.bind_some]; exact ih t

theorem advance_cons {w : ℕ} {j : ℕ} {s t : Config w}
    (hn : next s=some t) : advance (j+1) s=advance j t := by
  simp [advance,hn]

/-- Each big-step certificate is an exact derivation of the deterministic
instruction interpreter, even with an arbitrary continuation. -/
theorem runs_advance {w : ℕ} {c : Code} {s t : State w} {k : ℕ}
    (h : Runs c s t k) (cs : List Code) :
    advance k (c::cs,s)=some (cs,t) := by
  induction h generalizing cs with
  | skip s => rfl
  | prim i s => rfl
  | @seq a b s t u j k ha hb ia ib =>
    rw [show 1+j+k=j+k+1 by omega]
    rw [advance_cons (show next (.seq a b::cs,s)=some (a::b::cs,s) by rfl)]
    rw [advance_add,ia (b::cs)]
    exact ib cs
  | @yes r a b s t k hg ha ih =>
    rw [show 1+k=k+1 by omega]
    rw [advance_cons (show next (.branch r a b::cs,s)=some (a::cs,s) by
      simp [next,hg])]
    exact ih cs
  | @no r a b s t k hg hb ih =>
    rw [show 1+k=k+1 by omega]
    rw [advance_cons (show next (.branch r a b::cs,s)=some (b::cs,s) by
      simp [next,hg])]
    exact ih cs
  | @done r b s hg =>
    simp [advance,next,hg]
  | @more r b s t u j k hg hb hl ib il =>
    rw [show 1+j+k=j+k+1 by omega]
    rw [advance_cons (show next (.loop r b::cs,s)=some (b::.loop r b::cs,s) by
      simp [next,hg])]
    rw [advance_add,ib (.loop r b::cs)]
    exact il cs

theorem runs_halt {w : ℕ} {c : Code} {s t : State w} {k : ℕ}
    (h : Runs c s t k) : advance k ([c],s)=some ([],t) :=
  runs_advance h []

theorem advance_halted {w : ℕ} (s : State w) (k : ℕ) :
    advance (k+1) ([],s)=none := rfl

/-- A successful run has unique output and exact halting time. This
prevents a cost derivation from choosing a favourable nondeterministic
execution. -/
theorem halt_unique {w : ℕ} {c : Code} {s t u : State w} {j k : ℕ}
    (hj : advance j ([c],s)=some ([],t))
    (hk : advance k ([c],s)=some ([],u)) : j=k ∧ t=u := by
  have hle : j≤k := by
    by_contra h
    have he : j=k+(j-k-1+1) := by omega
    rw [he,advance_add,hk,Option.bind_some,advance_halted] at hj
    contradiction
  have hge : k≤j := by
    by_contra h
    have he : k=j+(k-j-1+1) := by omega
    rw [he,advance_add,hj,Option.bind_some,advance_halted] at hk
    contradiction
  have he : j=k := by omega
  subst k
  rw [hj] at hk
  exact ⟨rfl,(Prod.mk.inj (Option.some.inj hk)).2⟩

theorem runs_unique {w : ℕ} {c : Code} {s t u : State w} {j k : ℕ}
    (hj : Runs c s t j) (hk : Runs c s u k) : j=k ∧ t=u :=
  halt_unique (runs_halt hj) (runs_halt hk)

#print axioms runs_advance
#print axioms runs_unique
end AssemblyP1.CleanRAMMachineStep
