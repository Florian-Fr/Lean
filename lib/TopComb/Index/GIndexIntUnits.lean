module

public import TopComb.Index.GroupGenusGIndex
public import TopComb.Index.GroupGenusZ2
public import TopComb.Index.Relations

/-!
# The `G`-index for the group of two elements is the ℤ/2-index

For a space `X` with an action of `ℤˣ = {1, -1}` the library has two indices, both with values in
`WithBot ℕ∞` (`⊥` stands for `-1`):

* `Z2.ind X`, the least `n` with an equivariant map from `X` to the sphere `Sⁿ` with the antipodal
  action;
* `GIndex.gIndex ℤˣ X`, the least `n` with an equivariant map from `X` to `E_n(ℤˣ)`, the
  `(n + 1)`-fold join of the group.

They are equal, `GIndex.gIndex_intUnits : gIndex ℤˣ X = Z2.ind X`, for every space `X` with an
action of `ℤˣ`: the space need not be Hausdorff, nor the action free or continuous. Both are `⊥`
for the empty space and `⊤` if there is no equivariant map to any `Sⁿ`, in particular if the action
has a fixed point. The reason is that there are equivariant maps `Sⁿ → E_n(ℤˣ)` and `E_n(ℤˣ) → Sⁿ`
(`GIndex.nonempty_equivariantMap_sphere_EG`, `GIndex.nonempty_equivariantMap_EG_sphere`), so that
`Z2.IndexLE X n` and `Z2.CoindexGE X n` can be tested with `E_n(ℤˣ)` in place of `Sⁿ`
(`Z2.indexLE_iff_nonempty_equivariantMap_EG`, `Z2.coindexGE_iff_nonempty_equivariantMap_EG`).

The general facts on `gIndex` therefore hold for `Z2.ind`, and `coind X ≤ gIndex ℤˣ X`
(`GIndex.coind_le_gIndex_intUnits`).
-/

@[expose] public section

namespace TopComb

open Examples GIndex GroupGenus

namespace Z2

variable {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X]

/-- A map with `f((-1) • x) = (-1) • f(x)` between spaces with an action of `ℤˣ` is equivariant. -/
theorem map_smul_of_neg_one {X Y : Type*} [MulAction ℤˣ X] [MulAction ℤˣ Y] {f : X → Y}
    (hf : ∀ x, f ((-1 : ℤˣ) • x) = (-1 : ℤˣ) • f x) (g : ℤˣ) (x : X) : f (g • x) = g • f x := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul, one_smul]
  · exact hf x

/-- `ind X ≤ n` exactly when there is an equivariant map from `X` to `Sⁿ` with the antipodal
action. -/
theorem indexLE_iff_nonempty_equivariantMap_sphere {n : ℕ} :
    IndexLE X n ↔ Nonempty (EquivariantMap ℤˣ X (Sphere n)) := by
  constructor
  · rintro ⟨u, hu, ho⟩
    refine ⟨⟨⟨fun x => ⟨u x, mem_sphere_zero_iff_norm.2 (hu x)⟩, u.continuous.subtype_mk _⟩,
      map_smul_of_neg_one fun x => ?_⟩⟩
    rw [TauCeti.Sphere.neg_one_smul]
    exact Subtype.ext (ho x)
  · rintro ⟨f⟩
    refine ⟨⟨fun x => f x, continuous_subtype_val.comp f.toContinuousMap.continuous⟩,
      fun x => mem_sphere_zero_iff_norm.1 (f x).2, fun x => ?_⟩
    have h := f.map_smul (-1) x
    rw [TauCeti.Sphere.neg_one_smul] at h
    exact congrArg Subtype.val h

/-- `coind X ≥ n` exactly when there is an equivariant map to `X` from `Sⁿ` with the antipodal
action. -/
theorem coindexGE_iff_nonempty_equivariantMap_sphere {n : ℕ} :
    CoindexGE X n ↔ Nonempty (EquivariantMap ℤˣ (Sphere n) X) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨f, map_smul_of_neg_one fun x => ?_⟩⟩
    rw [TauCeti.Sphere.neg_one_smul]
    exact hf x
  · rintro ⟨f⟩
    refine ⟨f.toContinuousMap, fun x => ?_⟩
    rw [← TauCeti.Sphere.neg_one_smul]
    exact f.map_smul (-1) x

end Z2

namespace GIndex

/-- There is an equivariant map from `Sⁿ` with the antipodal action to `E_n(ℤˣ)`, the
`(n + 1)`-fold join of the group of two elements. -/
theorem nonempty_equivariantMap_sphere_EG (n : ℕ) :
    Nonempty (EquivariantMap ℤˣ (Sphere n) (EG ℤˣ n)) :=
  genusLE_succ_iff_nonempty_equivariantMap.1 (genusLE_z2_succ_iff.2 (Z2.indexLE_sphere n))

/-- There is an equivariant map from `E_n(ℤˣ)`, the `(n + 1)`-fold join of the group of two
elements, to `Sⁿ` with the antipodal action. -/
theorem nonempty_equivariantMap_EG_sphere (n : ℕ) :
    Nonempty (EquivariantMap ℤˣ (EG ℤˣ n) (Sphere n)) := by
  have : CompactSpace (EG ℤˣ n) :=
    (E ℤˣ n).compactSpace_realization_of_finite_faces (Set.toFinite _)
  exact Z2.indexLE_iff_nonempty_equivariantMap_sphere.1
    (genusLE_z2_succ_iff.1 (genusLE_succ_of_equivariantMap (EquivariantMap.id ℤˣ _)))

end GIndex

namespace Z2

variable {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X]

/-- `ind X ≤ n` exactly when there is an equivariant map from `X` to the `(n + 1)`-fold join of the
group of two elements. -/
theorem indexLE_iff_nonempty_equivariantMap_EG {n : ℕ} :
    IndexLE X n ↔ Nonempty (EquivariantMap ℤˣ X (EG ℤˣ n)) := by
  obtain ⟨a⟩ := nonempty_equivariantMap_sphere_EG n
  obtain ⟨b⟩ := nonempty_equivariantMap_EG_sphere n
  rw [indexLE_iff_nonempty_equivariantMap_sphere]
  exact ⟨fun ⟨f⟩ => ⟨a.comp f⟩, fun ⟨f⟩ => ⟨b.comp f⟩⟩

/-- `coind X ≥ n` exactly when there is an equivariant map to `X` from the `(n + 1)`-fold join of
the group of two elements. -/
theorem coindexGE_iff_nonempty_equivariantMap_EG {n : ℕ} :
    CoindexGE X n ↔ Nonempty (EquivariantMap ℤˣ (EG ℤˣ n) X) := by
  obtain ⟨a⟩ := nonempty_equivariantMap_sphere_EG n
  obtain ⟨b⟩ := nonempty_equivariantMap_EG_sphere n
  rw [coindexGE_iff_nonempty_equivariantMap_sphere]
  exact ⟨fun ⟨f⟩ => ⟨f.comp b⟩, fun ⟨f⟩ => ⟨f.comp a⟩⟩

end Z2

namespace GIndex

variable {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X]

/-- `ind_{ℤˣ} X ≤ n` exactly when there is an equivariant map `X → Sⁿ`. -/
theorem gIndex_intUnits_le_iff {n : ℕ} : gIndex ℤˣ X ≤ n ↔ Z2.IndexLE X n := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases isEmpty_or_nonempty X with hX | hX
    · exact Z2.indexLE_of_isEmpty n
    · obtain ⟨m, hm, hf⟩ := exists_map_of_gIndex_le h
      exact (Z2.indexLE_iff_nonempty_equivariantMap_EG.2 hf).mono hm
  · obtain ⟨f⟩ := Z2.indexLE_iff_nonempty_equivariantMap_EG.1 h
    exact gIndex_le_of_map f

/-- **The `G`-index for the group `ℤˣ` of two elements is the ℤ/2-index**, for every space with an
action of `ℤˣ`: `⊥` for the empty space, `⊤` if there is no equivariant map to a sphere `Sⁿ`, and
otherwise the least such `n`. -/
@[simp]
theorem gIndex_intUnits (X : Type*) [TopologicalSpace X] [MulAction ℤˣ X] :
    gIndex ℤˣ X = Z2.ind X := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [gIndex_eq_bot_iff.2 hX, Z2.ind_eq_bot_iff.2 hX]
  have h₁ : gIndex ℤˣ X ≠ ⊥ := fun h => not_isEmpty_iff.2 hX (gIndex_eq_bot_iff.1 h)
  have h₂ : Z2.ind X ≠ ⊥ := fun h => not_isEmpty_iff.2 hX (Z2.ind_eq_bot_iff.1 h)
  exact le_antisymm
    (Z2.le_of_forall_le_natCast h₂ fun n hn => gIndex_intUnits_le_iff.2 (Z2.ind_le_iff.1 hn))
    (Z2.le_of_forall_le_natCast h₁ fun n hn => Z2.ind_le_iff.2 (gIndex_intUnits_le_iff.1 hn))

/-- **Borsuk–Ulam**: the ℤ/2-coindex is at most the `G`-index for the group of two elements. -/
theorem coind_le_gIndex_intUnits [ContinuousConstSMul ℤˣ X] : Z2.coind X ≤ gIndex ℤˣ X :=
  Z2.coind_le_ind.trans_eq (gIndex_intUnits X).symm

end GIndex

end TopComb
