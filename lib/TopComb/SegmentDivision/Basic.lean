module

public import TopComb.FairDivision.Basic

/-!
# Divisions of a segment and pseudo-equivariant maps of a simplex

A point `(x_1, …, x_n)` of the standard simplex describes the division of a segment into `n`
consecutive parts of lengths `x_1, …, x_n`. The division does not change if coordinates that are
zero are moved to other positions and the order of the positive coordinates is kept. A permutation
`π` of the positions that is strictly increasing on the support of `x` has this effect on `x`.

* `IsPseudoEquivariantOn f S`: the map `f` satisfies `f (π x) = π (f x)` for all `x` in `S` and all
  permutations `π` that are strictly increasing on the support of `x`;
  `isPseudoEquivariantOn_iff_forall_face` compares this with the definition for pairs of faces.
* `IsBoundaryEquivariantOn f S`: the same for all permutations and all `x` in `S` with a coordinate
  that is zero;
* `IsSegmentPreference`: the closed sets of divisions for which a person prefers part `i`, where
  empty parts may be preferred;
* `IsBoundaryEquivariantPreference`: the same for sets that are equivariant on the boundary;
* `HasEnvyFreeDivision`: some division and some assignment of the parts satisfies everybody.

The definitions are those of S. Avvakumov, R. Karasev, *Envy-free division using mapping degree*,
arXiv:1907.11183.
-/

@[expose] public section

open Set

namespace TopComb.SegmentDivision

variable {n : ℕ}

/-- The boundary of the standard simplex: some coordinate is zero. -/
def simplexBoundary (n : ℕ) : Set (Fin n → ℝ) := {x | x ∈ simplex (Fin n) ∧ ∃ i, x i = 0}

/-- A map `f` of `ℝ^n` is *pseudo-equivariant* on `S` if `f (π x) = π (f x)` for every `x` in `S`
and every permutation `π` of the coordinates that keeps the order of the coordinates of `x` that
are not zero (arXiv:1907.11183, Section 4). Here `(π x) i = x (π⁻¹ i)`. -/
def IsPseudoEquivariantOn (f : (Fin n → ℝ) → Fin n → ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)), ∀ x ∈ S, StrictMonoOn π {i | x i ≠ 0} →
    f (x ∘ π.symm) = f x ∘ π.symm

/-- A map `f` of `ℝ^n` is *equivariant on the boundary* on `S` if `f (π x) = π (f x)` for every
permutation `π` of the coordinates and every `x` in `S` with a coordinate that is zero. -/
def IsBoundaryEquivariantOn (f : (Fin n → ℝ) → Fin n → ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)), ∀ x ∈ S, (∃ i, x i = 0) → f (x ∘ π.symm) = f x ∘ π.symm

/-- A strictly increasing permutation of `Fin n` is the identity. -/
theorem perm_eq_one_of_strictMono {π : Equiv.Perm (Fin n)} (hπ : StrictMono π) : π = 1 := by
  have h := Subsingleton.elim (hπ.orderIsoOfSurjective _ π.surjective) (OrderIso.refl (Fin n))
  ext i
  exact congrArg Fin.val (DFunLike.congr_fun h i)

/-- A map that is equivariant on the boundary is pseudo-equivariant. -/
theorem IsBoundaryEquivariantOn.isPseudoEquivariantOn {f : (Fin n → ℝ) → Fin n → ℝ}
    {S : Set (Fin n → ℝ)} (hf : IsBoundaryEquivariantOn f S) : IsPseudoEquivariantOn f S := by
  intro π x hx hπ
  by_cases h : ∃ i, x i = 0
  · exact hf π x hx h
  · push Not at h
    have h₁ : π = 1 := perm_eq_one_of_strictMono fun i j hij => hπ (h i) (h j) hij
    subst h₁
    rfl

/-- Comparison with the definition by pairs of faces. A face is given by a set `F` of coordinates;
it consists of the points that are zero outside `F`. The relations are required for all sets `F`,
`G` and all permutations `π` that map `F` onto `G` with the order preserved. The values of `π`
outside `F` are an arbitrary bijection `Z` between the complements. -/
theorem isPseudoEquivariantOn_iff_forall_face {f : (Fin n → ℝ) → Fin n → ℝ}
    {S : Set (Fin n → ℝ)} : IsPseudoEquivariantOn f S ↔
      ∀ (F G : Set (Fin n)) (π : Equiv.Perm (Fin n)), π '' F = G → StrictMonoOn π F →
        ∀ x ∈ S, (∀ i, i ∉ F → x i = 0) → f (x ∘ π.symm) = f x ∘ π.symm := by
  constructor
  · intro h F G π _ hF x hx hxF
    exact h π x hx (hF.mono fun i hi => by_contra fun hiF => hi (hxF i hiF))
  · intro h π x hx hπ
    exact h {i | x i ≠ 0} _ π rfl hπ x hx fun i hi => by simpa using hi

/-- The preferences of one person for the division of a segment into `n` parts, where empty parts
may be preferred. For `i = 1, …, n` the set `A i` consists of the divisions for which the person is
satisfied with part `i`. The sets are closed, for every division the person is satisfied with some
part, and the preferences depend only on the division: if zeros are moved to other positions, then
the preferences move with them (arXiv:1907.11183, Section 4). -/
structure IsSegmentPreference (A : Fin n → Set (Fin n → ℝ)) : Prop where
  isClosed : ∀ i, IsClosed (A i)
  exists_mem : ∀ x ∈ simplex (Fin n), ∃ i, x ∈ A i
  mem_of_strictMonoOn : ∀ (π : Equiv.Perm (Fin n)), ∀ x ∈ simplex (Fin n),
    StrictMonoOn π {i | x i ≠ 0} → ∀ i, x ∈ A i → x ∘ π.symm ∈ A (π i)

/-- Preferences of one person that are equivariant on the boundary: if a division has an empty part
and its parts are permuted, then the preferences are permuted in the same way
(arXiv:1907.11183, Section 3). -/
structure IsBoundaryEquivariantPreference (A : Fin n → Set (Fin n → ℝ)) : Prop where
  isClosed : ∀ i, IsClosed (A i)
  exists_mem : ∀ x ∈ simplex (Fin n), ∃ i, x ∈ A i
  mem_of_exists_eq_zero : ∀ (π : Equiv.Perm (Fin n)), ∀ x ∈ simplex (Fin n),
    (∃ i, x i = 0) → ∀ i, x ∈ A i → x ∘ π.symm ∈ A (π i)

/-- Preferences that are equivariant on the boundary are preferences for the division of a
segment. -/
theorem IsBoundaryEquivariantPreference.isSegmentPreference {A : Fin n → Set (Fin n → ℝ)}
    (hA : IsBoundaryEquivariantPreference A) : IsSegmentPreference A where
  isClosed := hA.isClosed
  exists_mem := hA.exists_mem
  mem_of_strictMonoOn π x hx hπ i hi := by
    by_cases h : ∃ i, x i = 0
    · exact hA.mem_of_exists_eq_zero π x hx h i hi
    · push Not at h
      have h₁ : π = 1 := perm_eq_one_of_strictMono fun i j hij => hπ (h i) (h j) hij
      subst h₁
      exact hi

/-- Let `A j i` be the set of divisions for which person `j` is satisfied with part `i`. There is an
*envy-free division* if for some division `x` the parts can be assigned to the persons such that
everybody is satisfied. -/
def HasEnvyFreeDivision (A : Fin n → Fin n → Set (Fin n → ℝ)) : Prop :=
  ∃ x ∈ simplex (Fin n), ∃ σ : Equiv.Perm (Fin n), ∀ j, x ∈ A j (σ j)

end TopComb.SegmentDivision
