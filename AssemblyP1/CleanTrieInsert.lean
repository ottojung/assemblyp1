import AssemblyP1.CleanFixedTrie

/-! Source-level specification of the path-extension phase of dictionary
insertion, and the lookup context invariant used by the operational descent
loop. `ensurePath r xs` is the trie obtained from `r` by creating the nodes
of the path `xs` where they are missing; it is exactly the tree-level
content of the fixed RAM programme in `CleanRAMTrieInsert`.

This module is pure specification: no RAM code, no estimator, no statistical
model. It is checked against the existing `CleanFixedTrie`. -/
set_option autoImplicit false
namespace AssemblyP1.CleanTrieInsert
open CleanFixedTrie

variable {A : Type}

/-- Ensure that the path `xs` exists, creating empty nodes as needed. -/
def ensurePath : Trie A → List (Fin 4) → Trie A
  | r, [] => r
  | r, b::bs => setChild r b (ensurePath (child r b) bs)

@[simp] theorem ensurePath_nil (r : Trie A) : ensurePath r []=r := rfl

theorem ensurePath_cons (r : Trie A) (b : Fin 4) (bs : List (Fin 4)) :
    ensurePath r (b::bs)=setChild r b (ensurePath (child r b) bs) := rfl

/-- The ensured path ends in a node (or in the original tree for the empty
word), and the value at the end of the path is the value of the original
subtree. -/
theorem lookup_ensurePath (r : Trie A) (xs : List (Fin 4)) :
    lookup (ensurePath r xs) xs=lookup r xs := by
  induction xs generalizing r with
  | nil => rfl
  | cons b bs ih =>
    rw [ensurePath_cons,lookup]
    rw [show child (setChild r b (ensurePath (child r b) bs)) b=
        ensurePath (child r b) bs from child_setChild r _ b b ▸ ite_eq_left rfl]
    rw [ih]
    rfl

/-- Descend along a path without creating nodes. -/
def descend : Trie A → List (Fin 4) → Trie A
  | r, [] => r
  | r, b::bs => descend (child r b) bs

/-- Replace the subtree at a path. -/
def replaceAt : Trie A → List (Fin 4) → Trie A → Trie A
  | _, [], s => s
  | r, b::bs, s => setChild r b (replaceAt (child r b) bs s)

/-- Insertion is the terminal update at the end of the path: replacing the
subtree at `xs` by a node with value `v` is exactly `insert`. -/
theorem replaceAt_setValue_insert (r : Trie A) (xs : List (Fin 4)) (s : Trie A) (v : A)
    (h : descend r xs=s) : replaceAt r xs (setValue s v)=insert r v xs := by
  induction xs generalizing r with
  | nil =>
    rw [← h]
    rfl
  | cons b bs ih =>
    show setChild r b (replaceAt (child r b) bs (setValue s v))=
      setChild r b (insert (child r b) v bs)
    rw [ih (child r b) h]


/-- Lookup of the ensured tree after the path, at any continuation. -/
theorem lookup_ensurePath_append (r : Trie A) (xs ys : List (Fin 4)) :
    lookup (ensurePath r xs) (xs++ys)=lookup r (xs++ys) := by
  induction xs generalizing r with
  | nil => rfl
  | cons b bs ih =>
    rw [ensurePath_cons,List.cons_append,lookup]
    rw [show child (setChild r b (ensurePath (child r b) bs)) b=
        ensurePath (child r b) bs from child_setChild r _ b b ▸ ite_eq_left rfl]
    rw [ih]
    rfl

/-- A lookup context: the tree `u` agrees with the original tree `s` on all
words with prefix `pre`. This is the source-level invariant of the descent
loop: descending one symbol composes it with the child operation. -/
def CtxLookup (s u : Trie A) (pre : List (Fin 4)) : Prop :=
  ∀ ys,lookup s (pre++ys)=lookup u ys

theorem ctxLookup_nil (s : Trie A) : CtxLookup s s [] := fun _ => rfl

theorem ctxLookup_step {s u : Trie A} {pre : List (Fin 4)} {b : Fin 4}
    (h : CtxLookup s u pre) : CtxLookup s (child u b) (pre++[b]) := by
  intro ys
  rw [List.append_assoc]
  exact h (b::ys)

/-- After creating the missing child, the context invariant is unchanged on
the new prefix because the original continuation is empty there. -/
theorem ctxLookup_create {s u : Trie A} {pre : List (Fin 4)} {b : Fin 4}
    (h : CtxLookup s u pre) (he : child u b=.empty) :
    CtxLookup s .empty (pre++[b]) := by
  intro ys
  rw [List.append_assoc,List.singleton_append]
  rw [h (b::ys)]
  rw [lookup,he]

/-- The context invariant identifies the value at the end of the consumed
prefix with the value at the current node. -/
theorem ctxLookup_value {s u : Trie A} {pre : List (Fin 4)}
    (h : CtxLookup s u pre) : lookup s pre=value u := by
  have hh := h []
  rw [List.append_nil] at hh
  rw [show lookup u []=value u from rfl] at hh
  exact hh

/-- Terminal write at the end of the path produces the inserted value. -/
theorem ctxLookup_terminal {s u : Trie A} {pre : List (Fin 4)} {v : A}
    (h : CtxLookup s u pre) (hpre : lookup s pre=some v) : value u=some v := by
  rw [← ctxLookup_value h]
  exact hpre

theorem lookup_setValue_nil (u : Trie A) (v : A) : lookup (setValue u v) []=some v := rfl



#print axioms replaceAt_setValue_insert
#print axioms lookup_ensurePath_append
#print axioms ctxLookup_step
end AssemblyP1.CleanTrieInsert
