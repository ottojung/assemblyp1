import AssemblyP1.CleanScoreWidth

/-! Bound the actual sparse-score accumulator, including all prefixes,
and signed score subtraction, for the common input-derived log table. -/
set_option autoImplicit false
namespace AssemblyP1.CleanScoreWordBounds
open SourceFaithfulIs ResearchQuestions
open CleanScoreWidth CleanCounterWidth CleanSparseCoverageScore
open CleanCappedScore CleanTableCost
open CleanCandidateLocalScore CleanNearIndex CleanNearLengthScan
open CleanConcreteComposition CleanReadDictionary CleanFixedTrie CleanDictionaryMatcher
open CleanLargeScore CleanLargeCountVector CleanObservedGraph CleanVertexIndex
open CleanMainComposition CleanRealizableGuard CleanPrimitiveInvocation
open CleanLinearRuntime

theorem prefix_bounds (logs : ℕ → ℕ) (xs : List (ℕ × ℕ)) (n M k : ℕ)
    (hn : ∀ p∈xs,p.1≤n) (hM : ∀ p∈xs,logs p.2≤M) :
    (accumulate logs (xs.take k)).1≤xs.length*n ∧
    0≤(accumulate logs (xs.take k)).2 ∧
    (accumulate logs (xs.take k)).2≤(xs.length*n*M:ℕ) := by
  have h := accumulate_bounds logs (xs.take k) n M
    (fun p hp=>hn p (List.mem_of_mem_take hp))
    (fun p hp=>hM p (List.mem_of_mem_take hp))
  have hl : (xs.take k).length≤xs.length := by rw [List.length_take]; exact min_le_right _ _
  have h1 := Nat.mul_le_mul_right n hl
  have h2 := Nat.mul_le_mul_right M h1
  exact ⟨h.1.trans h1,h.2.1,h.2.2.trans (by exact_mod_cast h2)⟩

/-- A deliberately generous polynomial magnitude bound. It also covers
the first subtraction before the penalty subtraction is performed. -/
theorem score_bounds (logs : ℕ → ℕ) (xs : List (ℕ × ℕ))
    (n M m h : ℕ) (hn : ∀ p∈xs,p.1≤n) (hM : ∀ j,logs j≤M) :
    |(accumulate logs xs).2 - m*(logs h:ℤ)|≤((xs.length*n+m)*M:ℕ) ∧
    |(accumulate logs xs).2 - m*(logs h:ℤ) - 6*h*(logs 2:ℤ)|≤
      ((xs.length*n+m+6*h)*M:ℕ) := by
  have ha := accumulate_bounds logs xs n M hn (fun p _=>hM p.2)
  have hh : (logs h:ℤ)≤M := by exact_mod_cast hM h
  have htwo : (logs 2:ℤ)≤M := by exact_mod_cast hM 2
  have h1 : (m:ℤ)*(logs h:ℤ)≤(m:ℤ)*M :=
    mul_le_mul_of_nonneg_left hh (by positivity)
  have h2 : 6*(h:ℤ)*(logs 2:ℤ)≤6*(h:ℤ)*M :=
    mul_le_mul_of_nonneg_left htwo (by positivity)
  have hz1 : 0≤(m:ℤ)*(logs h:ℤ) := by positivity
  have hz2 : 0≤6*(h:ℤ)*(logs 2:ℤ) := by positivity
  push_cast at ha ⊢
  constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith

/-- With W=log2(nL+L+2)+8, a fixed multiple of W suffices even
when invalid counts cause overcoverage. No success event is assumed. -/
theorem polynomial_width (n L k m h : ℕ)
    (hn : 1≤n) (hL : 2≤L)
    (hk : k≤4*(n+L)+1) (hm : m≤n) (hh : h≤n+L) :
    (k*n+m+6*h)*2^(7*W n L)<2^(11*W n L) := by
  let P := 2^W n L
  have hd : n+L+2<P := dimensions_fit n L hn hL
  have hw : 8≤W n L := by unfold W wordBits; omega
  have hp : 16≤P := by
    change 2^4≤2^W n L
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hk' : k≤4*P := by omega
  have hn' : n≤P := by omega
  have hm' : m≤P := by omega
  have hh' : h≤P := by omega
  have hprod := Nat.mul_le_mul hk' hn'
  have h7 : 7*P≤P*P := Nat.mul_le_mul_right P (by omega)
  have hsmall : k*n+m+6*h≤P^3 := by
    calc k*n+m+6*h ≤ 5*(P*P) := by nlinarith
      _ ≤ P*(P*P) := Nat.mul_le_mul_right _ (by omega)
      _ = P^3 := by ring
  have hmul : (k*n+m+6*h)*2^(7*W n L)≤P^3*2^(7*W n L) :=
    Nat.mul_le_mul_right _ hsmall
  have heq : P^3*2^(7*W n L)=2^(10*W n L) := by
    dsimp [P]
    rw [←pow_mul,←pow_add]
    congr 1
    omega
  rw [heq] at hmul
  exact hmul.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))

theorem sparse_prefix_word_bound (n L cap m h k : ℕ) (xs : List (ℕ × ℕ))
    (hn : 1≤n) (hL : 2≤L) (hc : cap≤n+L)
    (hlen : xs.length≤4*(n+L)+1) (hm : m≤n) (hh : h≤n+L)
    (hfreq : ∀ p∈xs,p.1≤n) :
    (accumulate (tableLookup n L cap) (xs.take k)).1<2^(11*W n L) ∧
    |(accumulate (tableLookup n L cap) (xs.take k)).2|<(2^(11*W n L):ℕ) ∧
    |(accumulate (tableLookup n L cap) xs).2 - m*(tableLookup n L cap h:ℤ)|<
      (2^(11*W n L):ℕ) ∧
    |(accumulate (tableLookup n L cap) xs).2 - m*(tableLookup n L cap h:ℤ) -
      6*h*(tableLookup n L cap 2:ℤ)|<(2^(11*W n L):ℕ) := by
  let M := 2^(7*W n L)
  have hM (j : ℕ) : tableLookup n L cap j≤M :=
    (lookup_fit n L cap j hn hL hc).le
  have hp := prefix_bounds (tableLookup n L cap) xs n M k hfreq (fun p _=>hM p.2)
  have hs := score_bounds (tableLookup n L cap) xs n M m h hfreq hM
  have hb : (xs.length*n+m+6*h)*M < 2^(11*W n L) :=
    polynomial_width n L xs.length m h hn hL hlen hm hh
  have hMpos : 1≤M := by
    apply Nat.succ_le_of_lt
    unfold M
    positivity
  have h1 : xs.length*n≤(xs.length*n+m+6*h)*M := by
    have ht := Nat.mul_le_mul (show xs.length*n≤xs.length*n+m+6*h by omega) hMpos
    simpa using ht
  have h2 : xs.length*n*M≤(xs.length*n+m+6*h)*M :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : (xs.length*n+m)*M≤(xs.length*n+m+6*h)*M :=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨hp.1.trans_lt (h1.trans_lt hb),?_,?_,?_⟩
  · rw [abs_of_nonneg hp.2.1]
    exact hp.2.2.trans_lt (by exact_mod_cast h2.trans_lt hb)
  · exact hs.1.trans_lt (by exact_mod_cast h3.trans_lt hb)
  · exact hs.2.trans_lt (by exact_mod_cast hb)

#print axioms prefix_bounds
#print axioms score_bounds
#print axioms polynomial_width
#print axioms sparse_prefix_word_bound
end AssemblyP1.CleanScoreWordBounds
