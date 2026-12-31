import RandomThresholds.PruningParentTree
import Mathlib.GroupTheory.CoprodI

/-! The coset incidence tree for an actual indexed free product.
Vertices are either group elements (their unique reduced words), or
left-factor cosets G_i*g, represented canonically by the tail word
whose first letter is not in G_i. We prove this graph is a tree by
its explicit depth-decreasing parent, and identify adjacency with
genuine group multiplication. -/
namespace RandomThresholds.Pruning

open Monoid.CoprodI SimpleGraph

universe u v
variable {ι : Type u} (M : ι → Type v) [∀ i, Group (M i)]
  [DecidableEq ι] [∀ i, DecidableEq (M i)]

/-- The canonical representative of a left-factor coset. -/
abbrev CosetWord := Σ i : ι, {w : Word M // w.fstIdx ≠ some i}

abbrev CosetVertex := Word M ⊕ CosetWord M

def cosetDepth : CosetVertex M → ℕ
  | .inl w => 2*w.toList.length
  | .inr c => 2*c.2.1.toList.length+1

def cosetParent : CosetVertex M → CosetVertex M
  | .inr c => .inl c.2.1
  | .inl w =>
    match w.fstIdx with
    | none => .inl Word.empty
    | some i => .inr ⟨i, (Word.equivPair i w).tail, (Word.equivPair i w).fstIdx_ne⟩

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem word_eq_empty_of_length_zero (w : Word M) (h : w.toList.length = 0) :
    w = Word.empty := Word.ext (List.length_eq_zero_iff.mp h)

theorem equivPair_cons_eq (i : ι) (m : M i) (w : Word M)
    (h₁ : w.fstIdx ≠ some i) (h₂ : m ≠ 1) :
    Word.equivPair i (Word.cons m w h₁ h₂) = ⟨m,w,h₁⟩ := by
  apply (Word.equivPair i).symm.injective
  rw [Equiv.symm_apply_apply,Word.equivPair_symm,Word.rcons,dite_eq_right h₂]

theorem cosetParent_cons (i : ι) (m : M i) (w : Word M)
    (h₁ : w.fstIdx ≠ some i) (h₂ : m ≠ 1) :
    cosetParent M (.inl (Word.cons m w h₁ h₂)) = .inr ⟨i,w,h₁⟩ := by
  simp [cosetParent,Word.fstIdx_cons,equivPair_cons_eq M i m w h₁ h₂]

/-- The actual bipartite reduced-word incidence tree has a canonical depth
and unique parent: remove the first nonidentity factor letter in two steps. -/
def cosetRootedParent : RootedParent (CosetVertex M) where
  root := .inl Word.empty
  parent := cosetParent M
  depth := cosetDepth M
  root_depth := rfl
  root_parent := rfl
  depth_zero := by
    rintro (w|c) h
    · have hw : w.toList.length = 0 := by
        change 2*w.toList.length = 0 at h
        omega
      rw [word_eq_empty_of_length_zero M w hw]
    · change 2*c.2.1.toList.length+1 = 0 at h
      omega
  decreases := by
    rintro (w|c) h
    · induction w using Word.consRecOn with
      | empty => change 0 < 0 at h; omega
      | cons i m w h₁ h₂ ih =>
        rw [cosetParent_cons M i m w h₁ h₂]
        change 2*w.toList.length+1 < 2*(Word.cons m w h₁ h₂).toList.length
        simp [Word.cons]
        omega
    · change 2*c.2.1.toList.length < 2*c.2.1.toList.length+1
      omega

/-- The rooted-parent construction gives the actual controlling tree. -/
theorem cosetRootedParent_isTree : (cosetRootedParent M).graph.IsTree :=
  (cosetRootedParent M).graph_isTree

/-- This graph is the actual group-coset incidence graph, not an arbitrary
additional tree on the same vertex type: adjacency means that the group
element belongs to the canonically represented coset. -/
def cosetIncGraph : SimpleGraph (CosetVertex M) where
  Adj x y := match x,y with
    | .inl w, .inr c => (Word.equivPair c.1 w).tail = c.2.1
    | .inr c, .inl w => (Word.equivPair c.1 w).tail = c.2.1
    | _,_ => False
  symm := ⟨fun {x y} h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

theorem cosetParent_group_sameSide_depth_zero (w v : Word M)
    (h : cosetParent M (.inl w) = .inl v) : w.toList.length = 0 := by
  cases hi : w.fstIdx with
  | none =>
    have hz : w.toList = [] := by simpa [Word.fstIdx] using hi
    rw [hz]
    rfl
  | some i => simp [cosetParent,hi] at h

theorem cosetIncGraph_adj_iff_parent (w : Word M) (c : CosetWord M) :
    (cosetIncGraph M).Adj (.inl w) (.inr c) ↔
      (cosetRootedParent M).graph.Adj (.inl w) (.inr c) := by
  rcases c with ⟨i,tail,htail⟩
  change (Word.equivPair i w).tail = tail ↔
    (cosetParent M (.inl w) = .inr ⟨i,tail,htail⟩ ∧ 0 < 2*w.toList.length) ∨
    (Sum.inl tail = Sum.inl w ∧ 0 < 2*tail.toList.length+1)
  by_cases h : w.fstIdx = some i
  · have hw : 0 < w.toList.length := by
      by_contra! hh
      have h0 := word_eq_empty_of_length_zero M w (by omega)
      rw [h0] at h
      simp [Word.fstIdx,Word.empty] at h
    have hp : cosetParent M (.inl w) =
        .inr ⟨i, (Word.equivPair i w).tail, (Word.equivPair i w).fstIdx_ne⟩ := by
      simp [cosetParent,h]
    rw [hp]
    constructor
    · intro hh
      left
      refine ⟨?_,by omega⟩
      apply congrArg Sum.inr
      congr 1
      exact Subtype.ext hh
    · rintro (⟨hh,_⟩|⟨hh,_⟩)
      · exact congrArg (fun c : CosetWord M => c.2.1) (Sum.inr.inj hh)
      · have he := Sum.inl.inj hh
        rw [← he] at h
        exact False.elim (htail h)
  · rw [Word.equivPair_eq_of_fstIdx_ne h]
    change w = tail ↔ _
    constructor
    · intro he
      exact Or.inr ⟨congrArg Sum.inl he.symm,by omega⟩
    · rintro (⟨hp,_⟩|⟨hp,_⟩)
      · cases hidx : w.fstIdx with
        | none => simp [cosetParent,hidx] at hp
        | some j =>
          have he : cosetParent M (.inl w) =
              .inr ⟨j,(Word.equivPair j w).tail,(Word.equivPair j w).fstIdx_ne⟩ := by
            simp [cosetParent,hidx]
          rw [he] at hp
          have hji : j = i := congrArg Sigma.fst (Sum.inr.inj hp)
          exact False.elim (h (hidx.trans (congrArg some hji)))
      · exact (Sum.inl.inj hp).symm

theorem cosetIncGraph_eq_parent : cosetIncGraph M = (cosetRootedParent M).graph := by
  ext x y
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      change False ↔
        (cosetParent M (.inl u) = .inl v ∧ 0 < 2*u.toList.length) ∨
        (cosetParent M (.inl v) = .inl u ∧ 0 < 2*v.toList.length)
      constructor
      · exact False.elim
      · rintro (⟨h,hu⟩|⟨h,hv⟩)
        · have hz := cosetParent_group_sameSide_depth_zero M u v h
          omega
        · have hz := cosetParent_group_sameSide_depth_zero M v u h
          omega
    | inr c => exact cosetIncGraph_adj_iff_parent M u c
  | inr c =>
    cases y with
    | inl u =>
      rw [adj_comm,cosetIncGraph_adj_iff_parent M u c,adj_comm]
    | inr d =>
      change False ↔
        (Sum.inl c.2.1 = Sum.inr d ∧ 0 < 2*c.2.1.toList.length+1) ∨
        (Sum.inl d.2.1 = Sum.inr c ∧ 0 < 2*d.2.1.toList.length+1)
      simp

theorem cosetIncGraph_isTree : (cosetIncGraph M).IsTree := by
  rw [cosetIncGraph_eq_parent]
  exact cosetRootedParent_isTree M

/-- Adjacency is equivalent to belonging to the genuine coset G_i*g in
the actual group, under the canonical reduced-word equivalence. -/
theorem cosetIncGraph_adj_iff_group (w : Word M) (c : CosetWord M) :
    (cosetIncGraph M).Adj (.inl w) (.inr c) ↔
      ∃ m : M c.1, w.prod = of m * c.2.1.prod := by
  rcases c with ⟨i,tail,htail⟩
  change (Word.equivPair i w).tail = tail ↔ ∃ m : M i, w.prod = of m * tail.prod
  constructor
  · intro he
    let p := Word.equivPair i w
    refine ⟨p.head,?_⟩
    have h : Word.rcons p = w := (Word.equivPair i).symm_apply_apply w
    rw [← h,Word.prod_rcons,he]
  · rintro ⟨m,hm⟩
    let q : Word.Pair M i := ⟨m,tail,htail⟩
    have he : Word.rcons q = w := by
      apply (Word.equiv (M := M)).symm.injective
      change (Word.rcons q).prod = w.prod
      rw [Word.prod_rcons,hm]
    rw [← he,← Word.equivPair_symm,Equiv.apply_symm_apply]

#print axioms cosetRootedParent_isTree
#print axioms cosetIncGraph_isTree
#print axioms cosetIncGraph_adj_iff_group

end RandomThresholds.Pruning
