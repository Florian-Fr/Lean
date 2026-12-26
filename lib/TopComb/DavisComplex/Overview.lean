module

public import TopComb.DavisComplex.FiniteSubgroups
public import TopComb.DavisComplex.GroupRingLowDegrees
public import TopComb.DavisComplex.HomologyManifold
public import TopComb.DavisComplex.OrbitSpace
public import TopComb.DavisComplex.RankTwo
public import TopComb.DavisComplex.RationalHomology
public import TopComb.DavisComplex.RightAngled

/-!
# The Davis complex of a Coxeter group: overview and examples

This is the entry module of the folder `TopComb.DavisComplex`. Let `cs : CoxeterSystem M W` be a
Coxeter system with the set `B` of indices of the simple reflections. The set `B` may be infinite,
except in the results on fixed points of finite subgroups, torsion-free subgroups of finite index,
manifolds, cohomology with coefficients in the group ring, growth series and Euler characteristics,
which are for finite `B`.

* `TopComb.DavisComplex.nerve`: the nerve, the complex of the nonempty spherical sets.
* `TopComb.DavisComplex.SphericalCoset`: the poset of the cosets `w W_T` with `T` spherical, with
  the action of `W`; `TopComb.DavisComplex.davisComplex` is its order complex.
* `TopComb.DavisComplex.contractibleSpace_davisComplex`: the Davis complex is contractible.
* `TopComb.DavisComplex.exists_conj_mem_parabolic`: finite subgroups of `W` are conjugate into
  finite standard parabolic subgroups.
* `TopComb.DavisComplex.contractibleSpace_fixedPoints`,
  `TopComb.DavisComplex.nonempty_fixedPoints_iff`: the fixed point set of a subgroup is contractible
  if the subgroup is finite, and empty otherwise.
* `TopComb.DavisComplex.contractibleSpace_orbitSpace_top`: the orbit space of `W` is contractible.
* `TopComb.DavisComplex.exists_torsionFree_finiteIndex`,
  `TopComb.DavisComplex.exists_finiteIndex_isEilenbergMacLaneSpaceOne`: torsion-free subgroups of
  finite index, with a finite quotient of the Davis complex as classifying space.
* `TopComb.DavisComplex.nonempty_groupHomologyIso`,
  `TopComb.DavisComplex.isZero_groupHomology_coxeterGroup_of_charZero`: the rational homology of a
  subgroup is the homology of the orbit space, and the rational homology of `W` vanishes in positive
  degrees.
* `TopComb.DavisComplex.isZero_groupCohomology_of_torsionFree`,
  `TopComb.DavisComplex.isZero_groupCohomology_of_isUnit`: the cohomological dimension of a
  torsion-free subgroup and the rational cohomological dimension of `W` are at most the dimension of
  the Davis complex.
* `TopComb.DavisComplex.nonempty_groupCohomologyIso_of_torsionFree`,
  `TopComb.DavisComplex.nonempty_groupCohomologyIso_of_isUnit`: Davis's formula for the cohomology
  with coefficients in the group ring, a direct sum over the elements of `W`.
* `TopComb.DavisComplex.nonempty_groupCohomologyIso_nerve`,
  `TopComb.DavisComplex.nontrivial_groupCohomology_iff`: this formula over a field in terms of full
  subcomplexes of the nerve, and the nonvanishing of the cohomology with coefficients in the group
  ring; `TopComb.DavisComplex.nontrivial_and_forall_isZero_groupCohomology` gives groups whose
  cohomological dimension is the dimension of the Davis complex.
* `TopComb.DavisComplex.subsingleton_groupCohomology_one_iff`: the first cohomology with
  coefficients in the group ring vanishes if and only if the nerve stays connected after the removal
  of the vertices of an arbitrary face. This is for infinite `W`, over a field in which the orders
  of the stabilizers are not zero.
* `TopComb.DavisComplex.finrank_groupCohomology_eq_ite`: if the nerve is a combinatorial sphere of
  dimension `d`, then the cohomology with coefficients in the group ring over a field, in which the
  orders of the stabilizers are not zero, is that of a Poincaré duality group of dimension `d + 1`.
* `TopComb.DavisComplex.sum_mul_growthSeries`, `TopComb.DavisComplex.eval_inv_eq_sum_mul`,
  `TopComb.DavisComplex.eulerChar_orbitPoset`: growth series and Euler characteristics.
* `TopComb.DavisComplex.isCombinatorialSphere_link`,
  `TopComb.DavisComplex.exists_aspherical_manifold`: if the nerve is a combinatorial sphere, then
  the Davis complex is a manifold with compact aspherical quotients.
* `TopComb.DavisComplex.isHomologyManifold_davisComplex`,
  `TopComb.DavisComplex.exists_aspherical_homologyManifold`: if the nerve is a homology sphere
  (`IsGorensteinStar`, a condition on the nerve and its links), then the Davis complex and its
  quotients by torsion-free subgroups are homology manifolds.
* `TopComb.DavisComplex.nerve_comparabilityMatrix`: barycentric subdivisions of finite complexes are
  nerves of right-angled Coxeter groups.

## Examples

* The infinite dihedral group: `TopComb.DavisComplex.eulerCharacteristic_infiniteDihedral` shows
  that its Euler characteristic is zero.
* Groups with three simple reflections and the orders `p`, `q`, `r` of the rotations: for a finite
  group `|W| (1/p + 1/q + 1/r - 1) = 4` (`TopComb.DavisComplex.natCard_mul_triangle`), so the group
  is infinite if `1/p + 1/q + 1/r ≤ 1` (`TopComb.DavisComplex.infinite_triangle`). In this case the
  Euler characteristic is `(1/p + 1/q + 1/r - 1) / 2`
  (`TopComb.DavisComplex.eulerCharacteristic_triangle`), the nerve is the boundary of a triangle
  (`TopComb.DavisComplex.nerve_triangle`), and a normal subgroup of finite index is the fundamental
  group of a compact aspherical surface (`TopComb.DavisComplex.exists_aspherical_surface`). The
  cohomology with coefficients in the group ring is computed in
  `TopComb.DavisComplex.finrank_groupCohomology_triangle`.
-/

@[expose] public section

open TauCeti TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb.DavisComplex

/-! ### The infinite dihedral group -/

section Dihedral

variable {W : Type*} [Group W] {M : CoxeterMatrix (Fin 2)} (cs : CoxeterSystem M W)

/-- The spherical sets of the infinite dihedral group are the empty set and the two singletons. -/
theorem sphericalSets_infiniteDihedral (h : M 0 1 = 0) :
    sphericalSets cs = {∅, {0}, {1}} := by
  classical
  have hT : ∀ T : Finset (Fin 2), T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0, 1} := by decide
  have h₁ : ¬ IsSpherical cs ({0, 1} : Set (Fin 2)) := fun h₁ =>
    (isSpherical_pair_iff cs).mp h₁ h
  ext T
  rw [mem_sphericalSets]
  rcases hT T with rfl | rfl | rfl | rfl
  · simpa using isSpherical_empty cs
  · simpa using isSpherical_singleton cs 0
  · simpa using isSpherical_singleton cs 1
  · constructor
    · intro h₂
      exact absurd (by simpa using h₂) h₁
    · intro h₂
      exact absurd h₂ (by decide)

/-- The Euler characteristic of the infinite dihedral group is zero. -/
theorem eulerCharacteristic_infiniteDihedral (h : M 0 1 = 0) : eulerCharacteristic cs = 0 := by
  rw [eulerCharacteristic, sphericalSets_infiniteDihedral cs h, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [natCard_parabolic_singleton, cs.parabolic_empty]

end Dihedral

/-! ### Triangle groups -/

section Triangle

variable {W : Type*} [Group W] {M : CoxeterMatrix (Fin 3)} (cs : CoxeterSystem M W)

/-- The proper subsets of a set of three simple reflections are spherical if every two of the
reflections satisfy a relation. -/
theorem isSpherical_triangle (h₀ : M 0 1 ≠ 0) (h₁ : M 0 2 ≠ 0) (h₂ : M 1 2 ≠ 0)
    {T : Finset (Fin 3)} (hT : T ≠ Finset.univ) : IsSpherical cs (T : Set (Fin 3)) := by
  have hcases : ∀ T : Finset (Fin 3), T = Finset.univ ∨ T ⊆ {0, 1} ∨ T ⊆ {0, 2} ∨ T ⊆ {1, 2} := by
    decide
  rcases (hcases T).resolve_left hT with h | h | h
  · exact ((isSpherical_pair_iff cs).mpr h₀).mono
      (by simpa using Finset.coe_subset.mpr h)
  · exact ((isSpherical_pair_iff cs).mpr h₁).mono
      (by simpa using Finset.coe_subset.mpr h)
  · exact ((isSpherical_pair_iff cs).mpr h₂).mono
      (by simpa using Finset.coe_subset.mpr h)

theorem sum_proper_triangle : ∑ T ∈ Finset.univ.erase (Finset.univ : Finset (Fin 3)),
    (-1 : ℚ) ^ T.card / Nat.card (cs.parabolic (T : Set (Fin 3))) =
      ((M 0 1 : ℚ)⁻¹ + (M 0 2 : ℚ)⁻¹ + (M 1 2 : ℚ)⁻¹ - 1) / 2 := by
  rw [show Finset.univ.erase (Finset.univ : Finset (Fin 3)) =
    {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have h₀ := natCard_parabolic_pair cs 0 1
  have h₁ := natCard_parabolic_pair cs 0 2
  have h₂ := natCard_parabolic_pair cs 1 2
  simp only [Finset.coe_empty, Finset.coe_singleton, Finset.coe_insert, h₀, h₁, h₂,
    natCard_parabolic_singleton, cs.parabolic_empty, Finset.card_empty, Finset.card_singleton,
    Finset.card_pair (show (0 : Fin 3) ≠ 1 by decide),
    Finset.card_pair (show (0 : Fin 3) ≠ 2 by decide),
    Finset.card_pair (show (1 : Fin 3) ≠ 2 by decide), Subgroup.card_bot, Nat.cast_mul, mul_inv,
    div_eq_mul_inv]
  push_cast
  ring

/-- **The Euler characteristic of an infinite triangle group** with the orders `p`, `q`, `r` of the
rotations is `(1/p + 1/q + 1/r - 1) / 2`. -/
theorem eulerCharacteristic_triangle [Infinite W] (h₀ : M 0 1 ≠ 0) (h₁ : M 0 2 ≠ 0)
    (h₂ : M 1 2 ≠ 0) : eulerCharacteristic cs =
      ((M 0 1 : ℚ)⁻¹ + (M 0 2 : ℚ)⁻¹ + (M 1 2 : ℚ)⁻¹ - 1) / 2 := by
  have h : sphericalSets cs = Finset.univ.erase Finset.univ := by
    ext T
    rw [mem_sphericalSets, Finset.mem_erase, and_iff_left (Finset.mem_univ _)]
    refine ⟨?_, isSpherical_triangle cs h₀ h₁ h₂⟩
    rintro h rfl
    rw [Finset.coe_univ, isSpherical_univ_iff] at h
    exact not_finite W
  rw [eulerCharacteristic, h, sum_proper_triangle]

include cs in
/-- **The order of a finite triangle group**: `|W| (1/p + 1/q + 1/r - 1) = 4`. -/
theorem natCard_mul_triangle [Finite W] :
    (Nat.card W : ℚ) * ((M 0 1 : ℚ)⁻¹ + (M 0 2 : ℚ)⁻¹ + (M 1 2 : ℚ)⁻¹ - 1) = 4 := by
  have h : sphericalSets cs = Finset.univ := by
    ext T
    simpa using ((isSpherical_univ_iff cs).mpr ‹_›).mono (Set.subset_univ (T : Set (Fin 3)))
  have h₁ := eulerCharacteristic_of_finite cs
  rw [eulerCharacteristic, h, ← Finset.sum_erase_add _ _ (Finset.mem_univ Finset.univ),
    sum_proper_triangle, Finset.coe_univ, cs.parabolic_univ, Subgroup.card_top, Finset.card_univ,
    Fintype.card_fin] at h₁
  have h₂ : (Nat.card W : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  field_simp at h₁ ⊢
  linarith

include cs in
/-- A triangle group with `1/p + 1/q + 1/r ≤ 1` is infinite. -/
theorem infinite_triangle (h : (M 0 1 : ℚ)⁻¹ + (M 0 2 : ℚ)⁻¹ + (M 1 2 : ℚ)⁻¹ ≤ 1) :
    Infinite W := by
  refine not_finite_iff_infinite.mp fun hfin => ?_
  have h₁ := natCard_mul_triangle cs
  have h₂ : (0 : ℚ) ≤ Nat.card W := Nat.cast_nonneg _
  nlinarith

/-- The nerve of an infinite triangle group is the boundary of a triangle. -/
theorem nerve_triangle [Infinite W] (h₀ : M 0 1 ≠ 0) (h₁ : M 0 2 ≠ 0) (h₂ : M 1 2 ≠ 0) :
    (nerve cs).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin 3)) := by
  refine SetLike.ext fun T => ?_
  rw [PreAbstractSimplicialComplex.mem_simplexBoundary]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => isSpherical_triangle cs h₀ h₁ h₂ h.ne⟩
  refine Finset.ssubset_univ_iff.mpr ?_
  rintro rfl
  have h' : IsSpherical cs ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := h
  rw [Finset.coe_univ, isSpherical_univ_iff] at h'
  exact not_finite W

/-- **An infinite triangle group has a normal subgroup of finite index that is the fundamental group
of a compact aspherical surface**, the quotient of the Davis complex. The Euler characteristic of
the surface is `[W : Γ] (1/p + 1/q + 1/r - 1) / 2`. -/
theorem exists_aspherical_surface [Infinite W] (h₀ : M 0 1 ≠ 0) (h₁ : M 0 2 ≠ 0)
    (h₂ : M 1 2 ≠ 0) :
    ∃ Γ : Subgroup W, Γ.Normal ∧ Γ.FiniteIndex ∧
      CompactSpace (orderComplex (OrbitPoset cs Γ)).Realization ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2))
        (orderComplex (OrbitPoset cs Γ)).Realization) ∧
      (∀ z, IsEilenbergMacLaneSpaceOne Γ (orderComplex (OrbitPoset cs Γ)).Realization z) ∧
      ((orderComplex (OrbitPoset cs Γ)).eulerChar : ℚ) =
        Γ.index * (((M 0 1 : ℚ)⁻¹ + (M 0 2 : ℚ)⁻¹ + (M 1 2 : ℚ)⁻¹ - 1) / 2) := by
  have hN : IsCombinatorialSphere (nerve cs).toPreAbstractSimplicialComplex 1 := by
    rw [nerve_triangle cs h₀ h₁ h₂]
    exact isCombinatorialSphere_simplexBoundary (by simp)
  obtain ⟨Γ, h₃, h₄, h₅⟩ := exists_torsionFree_finiteIndex cs
  refine ⟨Γ, h₃, h₄, inferInstance, nonempty_chartedSpace_orbitPoset hN h₅,
    isEilenbergMacLaneSpaceOne_orbitPoset h₅, ?_⟩
  rw [eulerChar_orbitPoset cs h₅, eulerCharacteristic_triangle cs h₀ h₁ h₂]

/-- **Torsion-free subgroups of infinite triangle groups have the cohomology of surface groups**:
if `Γ` is such a subgroup of finite index, then the dimension of `H^n(Γ; k Γ)` over a field `k` is
one for `n = 2` and zero otherwise. By `subsingleton_groupCohomology_of_ne` the groups in the other
degrees vanish. -/
theorem finrank_groupCohomology_triangle {W : Type} [Group W] {M : CoxeterMatrix (Fin 3)}
    (cs : CoxeterSystem M W) [Infinite W] (h₀ : M 0 1 ≠ 0) (h₁ : M 0 2 ≠ 0) (h₂ : M 1 2 ≠ 0)
    {Γ : Subgroup W} [Γ.FiniteIndex] (hΓ : ∀ x ∈ Γ, IsOfFinOrder x → x = 1) (k : Type) [Field k]
    (n : ℕ) : Module.finrank k (groupCohomology (Rep.leftRegular k Γ) n) = if n = 2 then 1 else 0 :=
  finrank_groupCohomology_eq_ite (cs := cs) (d := 1) (by
    rw [nerve_triangle cs h₀ h₁ h₂]
    exact isCombinatorialSphere_simplexBoundary (by simp)) Γ k (natCard_stabilizer_ne_zero hΓ k) n

end Triangle

end TopComb.DavisComplex
