module

public import TopComb.Carriers.OrderHomotopy
public import TopComb.Simplicial.VertexComponents

/-!
# A lattice with one atom that is not atomic

`TopComb.LatticeComplements.AtomLattice` is the bounded lattice with an atom `a`, a descending
sequence `c 0 > c 1 > c 2 > ⋯`, and the elements `⊥` and `⊤`; the element `a` is not comparable to
any `c n`.

* `AtomLattice.not_contractibleSpace`: the poset of the elements different from `⊥` and `⊤` is not
  contractible. It has the two components `{a}` and `{c n | n}`.
* `AtomLattice.isAtom_iff`: the element `a` is the only atom.
* `AtomLattice.not_isLUB_of_isCompl`: no complement of `a` is a join of atoms. The complements
  of `a` are the elements `c n`.

So in `TopComb.LatticeComplements.exists_antitone_isCompl_atoms` the condition that every element
different from `⊥` lies above an atom cannot be replaced by the existence of an atom.
-/

@[expose] public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.Nerve TopComb.Carriers
open TauCeti.AbstractSimplicialComplex

namespace TopComb.LatticeComplements

/-- The elements of the lattice: `⊥`, `⊤`, an atom, and a descending sequence. -/
inductive AtomLattice
  | bot
  | top
  | atom
  | seq (n : ℕ)
  deriving DecidableEq

namespace AtomLattice

/-- The order: the atom is not comparable to the sequence, and the sequence is descending. -/
protected def le : AtomLattice → AtomLattice → Prop
  | bot, _ => True
  | _, top => True
  | atom, atom => True
  | seq m, seq n => n ≤ m
  | _, _ => False

/-- The join of two elements. -/
protected def sup : AtomLattice → AtomLattice → AtomLattice
  | bot, x => x
  | x, bot => x
  | atom, atom => atom
  | seq m, seq n => seq (min m n)
  | _, _ => top

/-- The meet of two elements. -/
protected def inf : AtomLattice → AtomLattice → AtomLattice
  | top, x => x
  | x, top => x
  | atom, atom => atom
  | seq m, seq n => seq (max m n)
  | _, _ => bot

instance : Lattice AtomLattice where
  le := AtomLattice.le
  sup := AtomLattice.sup
  inf := AtomLattice.inf
  le_refl x := by cases x <;> simp [AtomLattice.le]
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;> simp [AtomLattice.le]
    exact fun h h' => h'.trans h
  le_antisymm x y := by
    cases x <;> cases y <;> simp [AtomLattice.le]
    exact fun h h' => le_antisymm h' h
  le_sup_left x y := by cases x <;> cases y <;> simp [AtomLattice.le, AtomLattice.sup]
  le_sup_right x y := by cases x <;> cases y <;> simp [AtomLattice.le, AtomLattice.sup]
  sup_le x y z := by
    cases x <;> cases y <;> cases z <;> simp [AtomLattice.le, AtomLattice.sup]
    exact fun h h' => ⟨h, h'⟩
  inf_le_left x y := by cases x <;> cases y <;> simp [AtomLattice.le, AtomLattice.inf]
  inf_le_right x y := by cases x <;> cases y <;> simp [AtomLattice.le, AtomLattice.inf]
  le_inf x y z := by
    cases x <;> cases y <;> cases z <;> simp [AtomLattice.le, AtomLattice.inf]
    exact fun h h' => ⟨h, h'⟩

instance : BoundedOrder AtomLattice where
  bot := bot
  top := top
  bot_le x := by cases x <;> trivial
  le_top x := by cases x <;> trivial

theorem bot_eq : (⊥ : AtomLattice) = bot := rfl

theorem top_eq : (⊤ : AtomLattice) = top := rfl

theorem le_def {x y : AtomLattice} : x ≤ y ↔ AtomLattice.le x y := Iff.rfl

theorem sup_def (x y : AtomLattice) : x ⊔ y = AtomLattice.sup x y := rfl

theorem inf_def (x y : AtomLattice) : x ⊓ y = AtomLattice.inf x y := rfl

/-- The only atom is the element `atom`. -/
theorem isAtom_iff {x : AtomLattice} : IsAtom x ↔ x = atom := by
  constructor
  · intro h
    cases x with
    | bot => exact (h.1 rfl).elim
    | top => exact absurd (h.2 atom ⟨trivial, fun h => h⟩) (by simp [bot_eq])
    | atom => rfl
    | seq n =>
      refine absurd (h.2 (seq (n + 1)) ⟨Nat.le_succ n, fun h => ?_⟩) (by simp [bot_eq])
      exact Nat.not_succ_le_self n h
  · rintro rfl
    refine ⟨by simp [bot_eq], fun y hy => ?_⟩
    cases y with
    | bot => rfl
    | top => exact (hy.2 trivial).elim
    | atom => exact (lt_irrefl _ hy).elim
    | seq n => exact (hy.1 : False).elim

/-- The complements of the atom are the elements of the sequence. -/
theorem isCompl_atom_iff {x : AtomLattice} : IsCompl atom x ↔ ∃ n, x = seq n := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, sup_def, inf_def]
  cases x <;> simp [AtomLattice.sup, AtomLattice.inf, bot_eq, top_eq]

/-- No complement of the atom is a join of atoms. -/
theorem not_isLUB_of_isCompl {x : AtomLattice} (hx : IsCompl atom x) {B : Set AtomLattice}
    (hB : ∀ b ∈ B, IsAtom b) : ¬ IsLUB B x := by
  obtain ⟨n, rfl⟩ := isCompl_atom_iff.1 hx
  intro h
  exact (h.2 fun b hb => (isAtom_iff.1 (hB b hb)).le : seq n ≤ atom)

/-- The poset of the elements different from `⊥` and `⊤` is not contractible. -/
theorem not_contractibleSpace :
    ¬ ContractibleSpace (Poly (fullSub (orderComplex AtomLattice).toPreAbstractSimplicialComplex
      {y : AtomLattice | y ≠ ⊥ ∧ y ≠ ⊤})) := by
  classical
  rw [contractibleSpace_poly_fullSub_iff]
  intro h
  let P : Set AtomLattice := {y : AtomLattice | y ≠ ⊥ ∧ y ≠ ⊤}
  let a : P := ⟨atom, by simp [bot_eq], by simp [top_eq]⟩
  let c : P := ⟨seq 0, by simp [bot_eq], by simp [top_eq]⟩
  have hac := VertexComponents.component_of_joined (orderComplex P)
    (PathConnectedSpace.joined (vertex (orderComplex P) a) (vertex (orderComplex P) c))
  rw [VertexComponents.component_on_star _ (VertexComponents.vertex_mem_star _ a),
    VertexComponents.component_on_star _ (VertexComponents.vertex_mem_star _ c)] at hac
  let f : VertexComponents.Components (orderComplex P) → Prop :=
    Quot.lift (fun x => x.1 = atom) fun x y hxy => by
      have hxy' := (mem_orderComplex_iff'.1 hxy).2 x (by simp) y (by simp)
      obtain ⟨x, hx, hx'⟩ := x
      obtain ⟨y, hy, hy'⟩ := y
      have hxy : AtomLattice.le x y ∨ AtomLattice.le y x := hxy'
      cases x <;> cases y <;> first
        | exact (hx rfl).elim
        | exact (hx' rfl).elim
        | exact (hy rfl).elim
        | exact (hy' rfl).elim
        | simp_all [AtomLattice.le]
  have : f (VertexComponents.ofVertex _ a) = f (VertexComponents.ofVertex _ c) := congrArg f hac
  have h' : seq 0 = atom := cast this rfl
  cases h'

end AtomLattice

/-- **One atom is not enough.** There is a bounded lattice with an atom `a` such that the order
complex of the poset of all elements different from `⊥` and `⊤` is not contractible, and no
complement of `a` is a join of atoms. -/
theorem exists_isAtom_forall_isCompl_not_isLUB :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (a : L), IsAtom a ∧
      ¬ ContractibleSpace (Poly (fullSub (orderComplex L).toPreAbstractSimplicialComplex
        {y : L | y ≠ ⊥ ∧ y ≠ ⊤})) ∧
      ∀ y, IsCompl a y → ¬ ∃ B : Set L, (∀ b ∈ B, IsAtom b) ∧ IsLUB B y :=
  ⟨AtomLattice, inferInstance, inferInstance, .atom, AtomLattice.isAtom_iff.2 rfl,
    AtomLattice.not_contractibleSpace, fun _ hy ⟨_, hB, h⟩ =>
      AtomLattice.not_isLUB_of_isCompl hy hB h⟩

end TopComb.LatticeComplements
