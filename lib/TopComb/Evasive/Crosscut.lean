module

public import TopComb.Evasive.MonotoneMap
public import TopComb.Nerve.RetractionCollapse
public import Mathlib.Order.Atoms

/-!
# Atom crosscut complexes and complexes of closed faces

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.2.2, pp. 235–236.

* `TopComb.Nerve.ClosureRetraction.neReducesTo`: if an embedding `e : Q ↪o P` of posets and
  `ρ : P →o Q` form a closure retraction and `P` is finite, then `Δ(P)` NE-reduces to `Δ(e(Q))`.
  This strengthens `TopComb.Nerve.ClosureRetraction.collapsesTo`.
* `TopComb.crosscutComplex L`: the atom crosscut complex `Γ(L)` of a bounded lattice `L`. The
  vertices are the atoms, and a nonempty finite set of atoms is a face if its join is not `⊤`.
* `TopComb.IsJoinOfAtoms x`: `x` is the join of finitely many atoms; `⊥` is the empty join.
* `TopComb.closureRetraction_atomsBelow`: let `Q` be the poset of all joins of atoms different from
  `⊥` and `⊤`. The embedding of `Q` into the poset of faces of `Γ(L)` that sends `x` to the set of
  atoms below `x`, and the map that sends a set of atoms to its join, form a closure retraction. So
  the barycentric subdivision of `Γ(L)` collapses, and NE-reduces, to a copy of `Δ(Q)`. In an
  atomistic lattice `Q` consists of all elements different from `⊥` and `⊤`.
* `TopComb.closureRetraction_atomSup`: the inclusion of `Q` into the poset of all elements different
  from `⊥` and `⊤`, and the map that sends `x` to the join of the atoms below `x`, form a closure
  retraction as well.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike

namespace TopComb

/-! ### NE-reductions from closure retractions -/

/-- **Closure retractions give NE-reductions.** For finite `P`, the order complex of `P` NE-reduces
to that of the image of `e`. -/
theorem Nerve.ClosureRetraction.neReducesTo {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] {e : Q ↪o P} {ρ : P →o Q} (h : Nerve.ClosureRetraction e ρ) :
    NEReducesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range e)) := by
  obtain ⟨h₀, α, hle, hidem, hge, hfix⟩ := h
  have h₁ := Nerve.neReducesTo_fullSub_of_monotoneMap (S := Set.univ) (T := Set.range α)
    (φ := α) (Set.subset_univ _) (Set.toFinite _) (fun _ _ => Set.toFinite _)
    (α.monotone.monotoneOn _) (Set.mapsTo_univ _ _) (fun x _ => Or.inr (hle x))
    fun x _ hx => ⟨x, hx⟩
  rw [fullSub_univ] at h₁
  refine h₁.trans (Nerve.neReducesTo_fullSub_of_monotoneMap (φ := fun x => e (ρ x)) ?_
    (Set.toFinite _) (fun _ _ => Set.toFinite _)
    ((e.monotone.comp ρ.monotone).monotoneOn _) ?_ ?_ fun x _ hx => ⟨ρ x, hx⟩)
  · rintro _ ⟨q, rfl⟩
    exact ⟨e q, hfix q⟩
  · rintro x -
    exact ⟨e (ρ x), hfix _⟩
  · rintro _ ⟨x, rfl⟩
    exact Or.inl ((hge (α x)).trans (hidem x).le)

/-- The case in which `e ∘ ρ` is a descending closure operator. -/
theorem Nerve.ClosureRetraction.of_ge {P Q : Type*} [PartialOrder P] [PartialOrder Q] {e : Q ↪o P}
    {ρ : P →o Q} (h : ∀ q, ρ (e q) = q) (hle : ∀ x, e (ρ x) ≤ x) : Nerve.ClosureRetraction e ρ :=
  ⟨h, OrderHom.id, fun _ => le_rfl, fun _ => rfl, hle, fun _ => rfl⟩

/-! ### The atom crosscut complex -/

section Crosscut

variable (L : Type*) [Lattice L] [BoundedOrder L]

/-- The **atom crosscut complex** `Γ(L)` of a bounded lattice `L`: the vertices are the atoms of
`L`, and a nonempty finite set of atoms is a face if its join is different from `⊤`. (If `⊤` is an
atom, it is not a vertex.) -/
def crosscutComplex : PreAbstractSimplicialComplex {a : L // IsAtom a} where
  faces := {σ | σ.Nonempty ∧ σ.sup Subtype.val ≠ ⊤}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hτσ hτ =>
    ⟨hτ, fun h => hσ.2 (top_unique (h.ge.trans (Finset.sup_mono hτσ)))⟩⟩

variable {L}

/-- The faces of the crosscut complex are the nonempty sets of atoms whose join is not `⊤`. -/
theorem mem_crosscutComplex {σ : Finset {a : L // IsAtom a}} :
    σ ∈ crosscutComplex L ↔ σ.Nonempty ∧ σ.sup Subtype.val ≠ ⊤ := Iff.rfl

/-- `x` is the join of a finite set of atoms. The empty join is `⊥`. -/
def IsJoinOfAtoms (x : L) : Prop := ∃ σ : Finset {a : L // IsAtom a}, σ.sup Subtype.val = x

/-- The join of a finite set of atoms is a join of atoms. -/
theorem isJoinOfAtoms_sup (σ : Finset {a : L // IsAtom a}) : IsJoinOfAtoms (σ.sup Subtype.val) :=
  ⟨σ, rfl⟩

/-- The element `⊥` is the empty join. -/
theorem isJoinOfAtoms_bot : IsJoinOfAtoms (⊥ : L) := ⟨∅, rfl⟩

/-- An atom is a join of atoms. -/
theorem IsAtom.isJoinOfAtoms {a : L} (ha : IsAtom a) : IsJoinOfAtoms a :=
  ⟨{⟨a, ha⟩}, Finset.sup_singleton⟩

/-- Joins of atoms are closed under joins. -/
theorem IsJoinOfAtoms.sup {x y : L} (hx : IsJoinOfAtoms x) (hy : IsJoinOfAtoms y) :
    IsJoinOfAtoms (x ⊔ y) := by
  classical
  obtain ⟨σ, rfl⟩ := hx
  obtain ⟨τ, rfl⟩ := hy
  exact ⟨σ ∪ τ, Finset.sup_union⟩

variable [Finite L]

/-- The set of the atoms below `x`. -/
noncomputable def atomsBelow (x : L) : Finset {a : L // IsAtom a} :=
  (Set.toFinite {a : {a : L // IsAtom a} | a.1 ≤ x}).toFinset

/-- Membership in `atomsBelow x`. -/
@[simp] theorem mem_atomsBelow {x : L} {a : {a : L // IsAtom a}} :
    a ∈ atomsBelow x ↔ a.1 ≤ x := by
  simp [atomsBelow]

/-- The set of atoms below `x` is monotone in `x`. -/
theorem atomsBelow_mono : Monotone (atomsBelow : L → Finset {a : L // IsAtom a}) :=
  fun _ _ h _ ha => mem_atomsBelow.2 ((mem_atomsBelow.1 ha).trans h)

/-- The join of the atoms below `x`. -/
noncomputable def atomSup (x : L) : L := (atomsBelow x).sup Subtype.val

/-- The join of the atoms below `x` is at most `x`. -/
theorem atomSup_le (x : L) : atomSup x ≤ x := Finset.sup_le fun _ ha => mem_atomsBelow.1 ha

/-- The join of the atoms below `x` is monotone in `x`. -/
theorem atomSup_mono : Monotone (atomSup : L → L) := fun _ _ h =>
  Finset.sup_mono (atomsBelow_mono h)

/-- The join of the atoms below `x` is a join of atoms. -/
theorem isJoinOfAtoms_atomSup (x : L) : IsJoinOfAtoms (atomSup x) := ⟨_, rfl⟩

/-- A set of atoms is contained in the set of atoms below its join. -/
theorem subset_atomsBelow_sup (σ : Finset {a : L // IsAtom a}) :
    σ ⊆ atomsBelow (σ.sup Subtype.val) :=
  fun _ ha => mem_atomsBelow.2 (Finset.le_sup (f := Subtype.val) ha)

/-- An element is a join of atoms if and only if it is the join of the atoms below it. -/
theorem isJoinOfAtoms_iff {x : L} : IsJoinOfAtoms x ↔ atomSup x = x := by
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨σ, rfl⟩
  exact le_antisymm (atomSup_le _) (Finset.sup_mono (subset_atomsBelow_sup σ))

/-- The image of `x ↦ ⋁ {a ≤ x | a an atom}` consists of the joins of atoms. -/
theorem range_atomSup : Set.range (atomSup : L → L) = {x | IsJoinOfAtoms x} :=
  Set.ext fun x => ⟨fun ⟨y, hy⟩ => hy ▸ isJoinOfAtoms_atomSup y,
    fun h => ⟨x, isJoinOfAtoms_iff.1 h⟩⟩

/-- In a finite lattice there is an atom below every element different from `⊥`. -/
theorem atomsBelow_nonempty {x : L} (hx : x ≠ ⊥) : (atomsBelow x).Nonempty := by
  obtain ⟨a, ha, hax⟩ := (IsAtomic.eq_bot_or_exists_atom_le x).resolve_left hx
  exact ⟨⟨a, ha⟩, mem_atomsBelow.2 hax⟩

omit [Finite L] in
/-- The join of a nonempty set of atoms is not `⊥`. -/
theorem sup_ne_bot_of_nonempty {σ : Finset {a : L // IsAtom a}} (hσ : σ.Nonempty) :
    σ.sup Subtype.val ≠ ⊥ := by
  obtain ⟨a, ha⟩ := hσ
  exact fun h => a.2.1 (bot_unique ((Finset.le_sup (f := Subtype.val) ha).trans h.le))

/-- The join of the atoms below `x ≠ ⊥` is not `⊥`. -/
theorem atomSup_ne_bot {x : L} (hx : x ≠ ⊥) : atomSup x ≠ ⊥ :=
  sup_ne_bot_of_nonempty (atomsBelow_nonempty hx)

/-- A finite bounded lattice is atomistic if and only if every element is a join of atoms. -/
theorem isAtomistic_iff_forall_isJoinOfAtoms : IsAtomistic L ↔ ∀ x : L, IsJoinOfAtoms x := by
  refine ⟨fun h => fun x => ?_, fun h => ⟨fun x => ?_⟩⟩
  · obtain ⟨s, hs, hatom⟩ := h.isLUB_atoms x
    refine isJoinOfAtoms_iff.2 (le_antisymm (atomSup_le x) (hs.2 fun a ha => ?_))
    exact Finset.le_sup (f := Subtype.val) (b := ⟨a, hatom a ha⟩) (mem_atomsBelow.2 (hs.1 ha))
  · obtain ⟨σ, rfl⟩ := h x
    refine ⟨{a | ∃ h : IsAtom a, ⟨a, h⟩ ∈ σ}, ⟨?_, fun y hy => ?_⟩, fun a ha => ha.1⟩
    · rintro a ⟨h, ha⟩
      exact Finset.le_sup (f := Subtype.val) ha
    · exact Finset.sup_le fun a ha => hy ⟨a.2, ha⟩

variable {Q : Set L}

/-- Let `Q` be the set of all joins of atoms different from `⊥` and `⊤`. The embedding of `Q` into
the poset of faces of `Γ(L)` that sends `x` to the set of atoms below `x`. -/
noncomputable def atomsBelowEmbedding (hQ : ∀ x, x ∈ Q ↔ x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x) :
    Q ↪o Face (crosscutComplex L) :=
  OrderEmbedding.ofMapLEIff
    (fun x => ⟨atomsBelow x.1, atomsBelow_nonempty ((hQ _).1 x.2).1,
      ((isJoinOfAtoms_iff.1 ((hQ _).1 x.2).2.2).trans_ne ((hQ _).1 x.2).2.1)⟩) fun x y =>
    ⟨fun h => ((isJoinOfAtoms_iff.1 ((hQ _).1 x.2).2.2).ge.trans (Finset.sup_mono h)).trans
      (atomSup_le y.1), fun h => atomsBelow_mono h⟩

/-- The values of `atomsBelowEmbedding`. -/
@[simp] theorem coe_atomsBelowEmbedding (hQ : ∀ x, x ∈ Q ↔ x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x)
    (x : Q) : (atomsBelowEmbedding hQ x).1 = atomsBelow x.1 := rfl

/-- The map that sends a face of `Γ(L)` to its join. -/
def crosscutJoin (hQ : ∀ x, x ∈ Q ↔ x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x) :
    Face (crosscutComplex L) →o Q where
  toFun σ := ⟨σ.1.sup Subtype.val,
    (hQ _).2 ⟨sup_ne_bot_of_nonempty σ.2.1, σ.2.2, isJoinOfAtoms_sup _⟩⟩
  monotone' _ _ h := Finset.sup_mono (f := Subtype.val) h

omit [Finite L] in
/-- The values of `crosscutJoin`. -/
@[simp] theorem coe_crosscutJoin (hQ : ∀ x, x ∈ Q ↔ x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x)
    (σ : Face (crosscutComplex L)) : (crosscutJoin hQ σ : L) = σ.1.sup Subtype.val := rfl

/-- **The crosscut complex and the lattice.** The map `σ ↦ {a | a ≤ ⋁ σ}` is an ascending closure
operator on the poset of faces of `Γ(L)`, whose image is a copy of the poset `Q` of all joins of
atoms different from `⊥` and `⊤`. -/
theorem closureRetraction_atomsBelow (hQ : ∀ x, x ∈ Q ↔ x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x) :
    Nerve.ClosureRetraction (atomsBelowEmbedding hQ) (crosscutJoin hQ) :=
  .of_le (fun x => Subtype.ext (isJoinOfAtoms_iff.1 ((hQ _).1 x.2).2.2))
    fun σ => subset_atomsBelow_sup σ.1

/-- The inclusion of the poset of all joins of atoms different from `⊥` and `⊤` into the poset of
all elements different from `⊥` and `⊤`. -/
def joinOfAtomsInclusion (hQ : ∀ x, x ∈ Q ↔ x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x) :
    Q ↪o {x : L | x ≠ ⊥ ∧ x ≠ ⊤} :=
  OrderEmbedding.ofMapLEIff (fun x => ⟨x.1, ((hQ _).1 x.2).1, ((hQ _).1 x.2).2.1⟩)
    fun _ _ => Iff.rfl

omit [Finite L] in
/-- The values of `joinOfAtomsInclusion`. -/
@[simp] theorem coe_joinOfAtomsInclusion (hQ : ∀ x, x ∈ Q ↔ x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x)
    (x : Q) : (joinOfAtomsInclusion hQ x : L) = x := rfl

/-- The map that sends `x` to the join of the atoms below `x`, on the elements different from `⊥`
and `⊤`. -/
noncomputable def atomSupHom (hQ : ∀ x, x ∈ Q ↔ x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x) :
    {x : L | x ≠ ⊥ ∧ x ≠ ⊤} →o Q where
  toFun x := ⟨atomSup x.1, (hQ _).2 ⟨atomSup_ne_bot x.2.1,
    fun h => x.2.2 (top_unique (h.ge.trans (atomSup_le _))), isJoinOfAtoms_atomSup _⟩⟩
  monotone' _ _ h := atomSup_mono h

/-- The values of `atomSupHom`. -/
@[simp] theorem coe_atomSupHom (hQ : ∀ x, x ∈ Q ↔ x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x)
    (x : {x : L | x ≠ ⊥ ∧ x ≠ ⊤}) : (atomSupHom hQ x : L) = atomSup x.1 := rfl

/-- **The lattice and the joins of atoms.** The map that sends `x` to the join of the atoms below
`x` is a descending closure operator on the poset of the elements different from `⊥` and `⊤`, whose
image is the poset `Q` of all joins of atoms different from `⊥` and `⊤`. -/
theorem closureRetraction_atomSup (hQ : ∀ x, x ∈ Q ↔ x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x) :
    Nerve.ClosureRetraction (joinOfAtomsInclusion hQ) (atomSupHom hQ) :=
  .of_ge (fun x => Subtype.ext (isJoinOfAtoms_iff.1 ((hQ _).1 x.2).2.2)) fun x => atomSup_le x.1

end Crosscut

end TopComb
