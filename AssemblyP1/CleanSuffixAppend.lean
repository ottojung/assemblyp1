import AssemblyP1.CleanSuffixArrayBuild
import AssemblyP1.CleanSuffixLiveIndex

/-!
# Append/endpos splitting for the actual suffix-automaton builder (#506)

This module proves only structural, kernel-checked facts about the *actual*
array-backed builder (`CleanSuffixArrayBuild`) and the *live* forest
(`CleanSuffixLiveIndex`), as a stepping stone toward the live-state
`Semantic` contract. Nothing here restates the abstract
`IsSubstringIndex` threshold theory; every lemma is about concrete stores,
transitions, links, or list appends.

Proved here:

* `delta` (deterministic transition fold from a start state) and
  `SpellsRoot` (existence of an endpoint from the root);
* `delta_setLink`: link assignment never changes transitions, hence never
  changes `delta` (link/transition separation);
* `delta_push_eq`, `delta_clone_eq`, `spellsRoot_push`: allocation and
  cloning never disturb the fold from a live start (append-class
  refinement for the fresh `cur`/clone index `n`);
* list-level append facts: old substrings persist (`substring_mono_append`),
  every suffix is a substring (`suffix_is_substring`), and the splitting
  invariant (`substring_append_split`): a substring of `xs ++ [c]` is either
  an old substring of `xs` or a suffix of `xs ++ [c]` ending at the new edge;
* clone-interval splitting (`clone_branch_lt`, `clone_branch_interval`): on
  the genuine clone branch of `extendFinish`, the new length strictly splits
  `len (link q) < len p + 1 < len q`, where the left inequality is the
  runtime check and the right one follows structurally from `Inv.next_len`;
* live transition/link semantics (`live_next_lt`, `live_next_len`,
  `live_link_lt`): every live transition stays live and strictly increases
  length; every live non-root link strictly decreases length;
* the empty-text semantic base case (`semantic_nil`): the initial builder
  satisfies the live `Semantic` contract for `[]`.

The general `Semantic` for nonempty texts (endpos-class refinement for
`walkC`/`redirectC` and the `longest` witness) remains an explicit open
obligation; the lemmas above isolate exactly the structural pieces that do
not need it.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanSuffixAppend

open AssemblyP1.CleanSuffixAutomaton
open AssemblyP1.CleanSuffixExtend
open AssemblyP1.CleanSuffixStep
open AssemblyP1.CleanSuffixLinkThreshold
open AssemblyP1.CleanSuffixArrayBuild
open AssemblyP1.CleanSuffixLiveIndex
open AssemblyP1.CleanSuffixArrayWalk
open AssemblyP1.CleanSuffixArrayStep

variable {N : ℕ} [NeZero N]

/-! ## Deterministic transition fold -/

/-- Fold transitions from `v` over `w`. -/
def delta (S : Store N) (v : Fin N) : List (Fin 4) → Option (Fin N)
  | [] => some v
  | c :: cs =>
    match (S v).next c with
    | none => none
    | some u => delta S u cs

omit [NeZero N] in
@[simp] theorem delta_nil (S : Store N) (v : Fin N) : delta S v [] = some v := rfl

omit [NeZero N] in
theorem delta_cons (S : Store N) (v : Fin N) (c : Fin 4) (cs : List (Fin 4)) :
    delta S v (c :: cs) =
      match (S v).next c with
      | none => none
      | some u => delta S u cs := rfl

/-- A word is spelled from the root if the fold ends somewhere. -/
def SpellsRoot (S : Store N) (root : Fin N) (w : List (Fin 4)) : Prop :=
  ∃ v : Fin N, delta S root w = some v

omit [NeZero N] in
theorem spellsRoot_nil (S : Store N) (root : Fin N) : SpellsRoot S root [] :=
  ⟨root, rfl⟩

omit [NeZero N] in
/-- Link assignment never changes transitions, hence never changes `delta`. -/
theorem delta_setLink (S : Store N) (u w : Fin N) (v : Fin N) (xs : List (Fin 4)) :
    delta (setLink S u w) v xs = delta S v xs := by
  induction xs generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [delta_cons]
    have h : ((setLink S u w) v).next c = (S v).next c := setLink_next S u w v c
    rw [h]
    cases hq : (S v).next c with
    | none => rfl
    | some u' => exact ih u'

omit [NeZero N] in
theorem spellsRoot_setLink (S : Store N) (root u w : Fin N) (xs : List (Fin 4)) :
    SpellsRoot (setLink S u w) root xs ↔ SpellsRoot S root xs := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, by rw [← delta_setLink S u w root xs, hv]⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, by rw [delta_setLink S u w root xs, hv]⟩

/-- Allocation (`push`) never disturbs the transition fold from a live
start: the fresh `cur` has index `n`, every live transition target stays
below `n`, and `push` agrees with `S` away from `cur`. -/
theorem delta_push_eq {S : Store N} {n m : ℕ} {last cur : Fin N}
    (h : Inv S n m last) (hcur : cur.val = n)
    (v : Fin N) (hv : v.val < n) (w : List (Fin 4)) :
    delta (push S cur m) v w = delta S v w := by
  induction w generalizing v with
  | nil => rfl
  | cons c cs ih =>
    have hne : v ≠ cur := by
      intro he
      rw [he, hcur] at hv
      omega
    have hnext : ((push S cur m) v).next c = (S v).next c := by
      rw [push_of_ne hne]
    simp only [delta_cons, hnext]
    cases hq : (S v).next c with
    | none => rfl
    | some u =>
      have hu : u.val < n := h.next_lt v c u hv hq
      exact ih u hu

/-- Cloning never disturbs the fold from a live start: the clone has index
`n` and `cloneState` agrees with `S` away from it, while live targets stay
below `n`. -/
theorem delta_clone_eq {S : Store N} {n m : ℕ} {last clone q : Fin N}
    (h : Inv S n m last) (hclone : clone.val = n)
    (v : Fin N) (hv : v.val < n) (w : List (Fin 4)) (newLen : ℕ) :
    delta (cloneState S clone q newLen) v w = delta S v w := by
  induction w generalizing v with
  | nil => rfl
  | cons c cs ih =>
    have hne : v ≠ clone := by
      intro he
      rw [he, hclone] at hv
      omega
    have hnext : ((cloneState S clone q newLen) v).next c = (S v).next c := by
      rw [cloneState_of_ne _ _ _ _ hne]
    simp only [delta_cons, hnext]
    cases hq : (S v).next c with
    | none => rfl
    | some u =>
      have hu : u.val < n := h.next_lt v c u hv hq
      exact ih u hu

theorem spellsRoot_push {S : Store N} {n m : ℕ} {last cur root : Fin N}
    (h : Inv S n m last) (hcur : cur.val = n) (hv : root.val < n)
    (w : List (Fin 4)) :
    SpellsRoot (push S cur m) root w ↔ SpellsRoot S root w := by
  constructor
  · rintro ⟨v, hv2⟩
    exact ⟨v, by rw [← delta_push_eq h hcur root hv w, hv2]⟩
  · rintro ⟨v, hv2⟩
    exact ⟨v, by rw [delta_push_eq h hcur root hv w, hv2]⟩

/-! ## List-level append splitting -/

/-- Contiguous substring: `w` occurs somewhere in `xs`. -/
def IsSubstring (w xs : List (Fin 4)) : Prop :=
  ∃ pre suf : List (Fin 4), xs = pre ++ w ++ suf

/-- Suffix ending anywhere (in particular at the end). -/
def IsSuffix (w xs : List (Fin 4)) : Prop :=
  ∃ pre : List (Fin 4), xs = pre ++ w

theorem suffix_is_substring {w xs : List (Fin 4)} (h : IsSuffix w xs) :
    IsSubstring w xs := by
  obtain ⟨pre, rfl⟩ := h
  exact ⟨pre, [], by simp⟩

theorem substring_mono_append {w xs : List (Fin 4)} (c : Fin 4)
    (h : IsSubstring w xs) : IsSubstring w (xs ++ [c]) := by
  obtain ⟨pre, suf, rfl⟩ := h
  exact ⟨pre, suf ++ [c], by simp [List.append_assoc]⟩

/-- Splitting invariant: a substring of the one-letter extension is either
an old substring of `xs` or a suffix of `xs ++ [c]` ending at the new edge. -/
theorem substring_append_split {w xs : List (Fin 4)} (c : Fin 4)
    (h : IsSubstring w (xs ++ [c])) :
    IsSubstring w xs ∨ IsSuffix w (xs ++ [c]) := by
  obtain ⟨pre, suf, heq⟩ := h
  by_cases hsuf : suf = []
  · subst hsuf
    simp at heq
    exact Or.inr ⟨pre, heq⟩
  · left
    -- Write a nonempty `suf` as `suf' ++ [a]` via reversal (core-only).
    have hrev_ne : suf.reverse ≠ [] := by
      intro hcon
      apply hsuf
      have := congrArg List.reverse hcon
      simpa using this
    match hrev : suf.reverse with
    | [] => exact absurd hrev hrev_ne
    | a :: rest =>
      have hdecomp : suf = rest.reverse ++ [a] := by
        have hrr : suf.reverse.reverse = suf := List.reverse_reverse suf
        rw [hrev] at hrr
        simp at hrr
        rw [← hrr]
      have heq2 : (pre ++ w ++ rest.reverse) ++ [a] = xs ++ [c] := by
        rw [hdecomp] at heq
        simpa [List.append_assoc] using heq.symm
      have htail := List.append_inj' heq2 (by simp)
      obtain ⟨hpre, ha⟩ := htail
      have ha' : a = c := by simpa using ha
      subst ha'
      exact ⟨pre, rest.reverse, hpre.symm⟩

/-! ## Clone-interval splitting on the genuine clone branch -/

/-- On the clone branch the new length `len p + 1` lies strictly below
`len q`. `Inv.next_len` gives `len p < len q`, hence `len p + 1 ≤ len q`;
the disequality is the runtime `_heq` test. -/
theorem clone_branch_lt {S1 : Store N} {n m : ℕ} {cur pstop q : Fin N} {c : Fin 4}
    (hInv1 : Inv S1 (n + 1) (m + 1) cur)
    (hpstop : pstop.val < n + 1)
    (hq : (S1 pstop).next c = some q)
    (hne : (S1 pstop).len + 1 ≠ (S1 q).len) :
    (S1 pstop).len + 1 < (S1 q).len := by
  have hlt := hInv1.next_len pstop c q hpstop hq
  omega

/-- The full split interval on the clone branch: the runtime check gives the
left inequality, the structural lemma gives the right one. -/
theorem clone_branch_interval {S1 : Store N} {n m : ℕ} {cur pstop q : Fin N}
    {c : Fin 4}
    (hInv1 : Inv S1 (n + 1) (m + 1) cur)
    (hpstop : pstop.val < n + 1)
    (hq : (S1 pstop).next c = some q)
    (hne : (S1 pstop).len + 1 ≠ (S1 q).len)
    (hc1 : (S1 (S1 q).link).len < (S1 pstop).len + 1) :
    (S1 (S1 q).link).len < (S1 pstop).len + 1 ∧
      (S1 pstop).len + 1 < (S1 q).len :=
  ⟨hc1, clone_branch_lt hInv1 hpstop hq hne⟩

/-! ## Live transition/link semantics for the actual builder -/

theorem live_next_lt (b : Build N) (hb : Valid b) (v q : Fin N)
    (hv : v.val < b.live) (c : Fin 4)
    (hq : (b.store.toFun v).next c = some q) :
    q.val < b.live :=
  hb.1.next_lt v c q hv hq

theorem live_next_len (b : Build N) (hb : Valid b) (v q : Fin N)
    (hv : v.val < b.live) (c : Fin 4)
    (hq : (b.store.toFun v).next c = some q) :
    (b.store.toFun v).len < (b.store.toFun q).len :=
  hb.1.next_len v c q hv hq

theorem live_link_lt (b : Build N) (hb : Valid b) (v : Fin b.live) :
    ((b.store.toFun (Fin.castLE hb.1.n_le v)).link).val < b.live := by
  have h := hb.1.link_lt_n (Fin.castLE hb.1.n_le v)
  omega

theorem live_link_len_lt (b : Build N) (hb : Valid b) (v : Fin b.live)
    (hne : v ≠ (liveForest b hb).root) :
    (liveForest b hb).len ((liveForest b hb).link v) <
      (liveForest b hb).len v := by
  exact (liveForest b hb).len_link_lt v hne

/-! ## Empty-text semantic base case -/

/-- The initial builder satisfies the live `Semantic` contract for `[]`:
with a single live state, the constant-`[]` longest strings work. -/
theorem semantic_nil :
    letI : NeZero (2 * ([] : List (Fin 4)).length + 1) := ⟨by simp⟩
    Semantic (build []) (build_valid []).1 [] := by
  let : NeZero (2 * ([] : List (Fin 4)).length + 1) := ⟨by simp⟩
  have hb := (build_valid []).1
  have hlen : (build []).len = 0 := (build_valid []).2
  refine ⟨fun _ => [], ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro v
      -- `longest v = []` has length `0 = len v`; `len v ≤ b.len = 0`.
      have hle : (liveForest (build []) hb).len v ≤ (build []).len :=
        live_len_bound _ hb v
      rw [hlen] at hle
      have hlenv : (liveForest (build []) hb).len v = 0 := Nat.le_zero.mp hle
      simp [hlenv]
    · intro v
      -- `[] <:+ []`.
      exact List.suffix_refl _
    · intro v u w hv hu
      -- A single live state: any two `Fin live` indices coincide.
      have hlive : (build []).live = 1 := by
        have h1 := hb.1
        -- `live ≤ 2 * len + 1 = 1` and `0 < live`; `live = 1`.
        have h2 := hb.2.1
        rw [hlen] at h2
        have hpos := h1.n_pos
        omega
      have hv0 : v.val = 0 := by have := v.isLt; omega
      have hu0 : u.val = 0 := by have := u.isLt; omega
      exact Fin.ext (by omega)
  · intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp only [List.take_zero]
    refine ⟨List.suffix_refl _, ?_, ?_⟩
    · have hle : (liveForest (build []) hb).len (lastAt (build []) hb 0) ≤
          (build []).len :=
        live_len_bound _ hb _
      rw [hlen] at hle
      simp at hle ⊢
    · intro hne
      have hlt := live_link_len_lt (build []) hb _ hne
      have hle : (liveForest (build []) hb).len (lastAt (build []) hb 0) ≤
          (build []).len :=
        live_len_bound _ hb _
      rw [hlen] at hle
      have hlenv : (liveForest (build []) hb).len (lastAt (build []) hb 0) = 0 :=
        Nat.le_zero.mp hle
      rw [hlenv] at hlt
      exact absurd hlt (Nat.not_lt_zero _)

#print axioms delta_setLink
#print axioms substring_append_split
#print axioms clone_branch_interval
#print axioms live_next_len
#print axioms semantic_nil

end AssemblyP1.CleanSuffixAppend
