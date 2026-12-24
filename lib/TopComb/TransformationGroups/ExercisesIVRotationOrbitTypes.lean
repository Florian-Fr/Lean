module

public import TopComb.TransformationGroups.ExercisesIVRotationFixedSets

/-!
# Orbit types of the rotation group in codimension one

Let `SO(3)` act locally smoothly on `X` with principal orbits of dimension three, i.e. with finite
principal isotropy group `H`, and of codimension one. At a nonprincipal orbit the isotropy group
`K ⊇ H` is transitive on a sphere with isotropy group `H`. This file has the consequences for the
different types of `K`, for Exercise IV.8 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), p. 222.

* `exists_transitive_stabilizer_zero`: the sphere has dimension `3 - dim SO(3)/K`;
* `stabilizer_zero_ne_top`: `K ≠ SO(3)`;
* `exists_mem_notMem_axisRotations`: if `K = O(2)`, then `H ⊄ SO(2)`;
* `inv_mul_mem_of_finite`: if `K` is finite, then `H` has index two in `K`;
* `finite_orbit_inter_fixedPoints`: `SO(2)` has finitely many fixed points in each orbit;
* `exists_two_fixedPoints`: `SO(2)` has two fixed points on a cohomology `4`-sphere.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Module Matrix
open scoped Pointwise unitInterval Real

namespace TopComb

open RotationGroup

universe u

variable {X : Type u} [TopologicalSpace X] [MulAction SO3 X] [ContinuousSMul SO3 X] [T2Space X]

section Slice

variable [PreconnectedSpace (orbitRel.Quotient SO3 X)] {H : Subgroup SO3} {γ : C(I, X)}
  (hX : IsLocallySmooth SO3 X)
  (hD : Dense {q : orbitRel.Quotient SO3 X | IsLocallyEuclideanAt q 1})
  (hH : IsPrincipalIsotropy SO3 X H) (hd : coveringDim (SO3 ⧸ H) = 3) (hγ : IsOrbitPath H γ)

include hX hD hH hd hγ

/-- **The sphere at a nonprincipal orbit.** The isotropy group `K` of the initial point of the path
has an orthogonal representation on `ℝᵈ⁺¹`, `d + dim SO(3)/K = 3`, which is transitive on the unit
sphere and for which `H` is the isotropy group of a unit vector. -/
theorem exists_transitive_stabilizer_zero {c d : ℕ}
    (hc : coveringDim (SO3 ⧸ stabilizer SO3 (γ 0)) = c) (hcd : d + c = 3) :
    ∃ (ρ : stabilizer SO3 (γ 0) →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ)
      (v : EuclideanSpace ℝ (Fin (d + 1))), Continuous ρ ∧ ‖v‖ = 1 ∧
      (∀ k : stabilizer SO3 (γ 0),
        orthogonalOp ρ k v = v ↔ k ∈ H.subgroupOf (stabilizer SO3 (γ 0))) ∧
      ∀ w : EuclideanSpace ℝ (Fin (d + 1)), ‖w‖ = 1 →
        ∃ k : stabilizer SO3 (γ 0), orthogonalOp ρ k v = w := by
  have hG := isFiniteDimRealLieGroup_SO3
  have hK : IsClosed (stabilizer SO3 (γ 0) : Set SO3) := isClosed_stabilizer_of_continuousSMul _
  have : CompactSpace (stabilizer SO3 (γ 0)) := isCompact_iff_compactSpace.1 hK.isCompact
  obtain ⟨m, ρ, v, hρ, hv, hL, htr⟩ := exists_orthogonal_transitive_of_mem_closure hG hX hD hH
    hγ.not_isPrincipalOrbit_zero hγ.mem_closure
  obtain ⟨b, c', hb, hc', hbc, -⟩ :=
    exists_coveringDim_quotient_eq_add hG hH.isClosed hK (hγ.le_stabilizer 0)
  obtain rfl : b = c := by
    have : (b : WithBot ℕ∞) = c := hb.symm.trans hc
    exact_mod_cast this
  obtain rfl : c' = d := by
    have : ((b + c' : ℕ) : WithBot ℕ∞) = (3 : ℕ) := hbc.symm.trans hd
    have : b + c' = 3 := by exact_mod_cast this
    omega
  obtain rfl := eq_add_one_of_transitive hρ hv hL htr hc'
  exact ⟨ρ, v, hρ, hv, hL, htr⟩

/-- **No stationary points at the end of the path** (used for Exercise IV.8 of Bredon,
*Introduction to Compact Transformation Groups*, p. 222). -/
theorem stabilizer_zero_ne_top : stabilizer SO3 (γ 0) ≠ ⊤ := by
  intro htop
  have hc : coveringDim (SO3 ⧸ stabilizer SO3 (γ 0)) = (0 : ℕ) := by
    rw [htop]
    have : Subsingleton (SO3 ⧸ (⊤ : Subgroup SO3)) := QuotientGroup.subsingleton_quotient_top
    have : Nonempty (SO3 ⧸ (⊤ : Subgroup SO3)) := ⟨QuotientGroup.mk 1⟩
    have : Finite (SO3 ⧸ (⊤ : Subgroup SO3)) := inferInstance
    have : T1Space (SO3 ⧸ (⊤ : Subgroup SO3)) := inferInstance
    exact coveringDim_eq_zero_of_finite_of_t1Space _
  obtain ⟨ρ, v, hρ, hv, hL, htr⟩ := exists_transitive_stabilizer_zero hX hD hH hd hγ hc
    (show 3 + 0 = 3 from rfl)
  have : Finite H := finite_of_coveringDim_quotient_eq_three hH.isClosed hd
  have : Finite (H.subgroupOf (stabilizer SO3 (γ 0))) :=
    Finite.of_injective (fun k => (⟨k.1.1, k.2⟩ : H)) fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : H => (z : SO3)) h))
  exact not_transitive_of_finite htop (by norm_num) hρ hv hL htr

/-- **The principal isotropy group at an orbit of type `SO(3)/O(2)`** (used for Exercise IV.8 of
Bredon, *Introduction to Compact Transformation Groups*, p. 222). If the initial point of the path
has isotropy group `O(2)`, then `H` contains a half turn about an axis orthogonal to the axis of
`O(2)`. -/
theorem exists_mem_notMem_axisRotations (hO : stabilizer SO3 (γ 0) = axisSymmetries) :
    ∃ f ∈ H, f ∉ axisRotations := by
  obtain ⟨ρ, v, hρ, hv, hL, htr⟩ := exists_transitive_stabilizer_zero hX hD hH hd hγ
    (c := 2) (d := 1) (by rw [hO, coveringDim_quotient_axisSymmetries]; rfl) rfl
  by_contra! hcon
  -- the circle `K/H` is connected
  have hK : IsClosed (stabilizer SO3 (γ 0) : Set SO3) := isClosed_stabilizer_of_continuousSMul _
  have : CompactSpace (stabilizer SO3 (γ 0)) := isCompact_iff_compactSpace.1 hK.isCompact
  obtain ⟨e⟩ := nonempty_quotient_homeomorph_unit_sphere hρ hv hL htr
  have h1 : PreconnectedSpace
      {w : EuclideanSpace ℝ (Fin (1 + 1)) | w ∈ (⊤ : Submodule ℝ _) ∧ ‖w‖ = 1} := by
    rw [← isPreconnected_iff_preconnectedSpace]
    convert (isConnected_sphere (E := EuclideanSpace ℝ (Fin (1 + 1))) (by
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin (1 + 1)) ℝ).toBasis, Fintype.card_fin]
      norm_num) 0 zero_le_one).isPreconnected using 1
    ext w
    simp
  have h2 : PreconnectedSpace (stabilizer SO3 (γ 0) ⧸ H.subgroupOf (stabilizer SO3 (γ 0))) :=
    e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  -- hence so is the image of `K` under the height of `A e₃`, which takes the values `±1`
  have hle : H.subgroupOf (stabilizer SO3 (γ 0)) ≤
      axisRotations.subgroupOf (stabilizer SO3 (γ 0)) := Subgroup.comap_mono hcon
  have h3 : PreconnectedSpace (stabilizer SO3 (γ 0) ⧸
      axisRotations.subgroupOf (stabilizer SO3 (γ 0))) :=
    (surjective_quotientMapOfLE hle).denseRange.preconnectedSpace
      (isOpenQuotientMap_quotientMapOfLE hle).continuous
  have h4 : Finite (stabilizer SO3 (γ 0) ⧸ axisRotations.subgroupOf (stabilizer SO3 (γ 0))) := by
    rw [hO]
    exact finite_axisSymmetries_quotient
  have h5 : IsClosed (axisRotations.subgroupOf (stabilizer SO3 (γ 0)) :
      Set (stabilizer SO3 (γ 0))) := isClosed_axisRotations.preimage continuous_subtype_val
  have h6 : Subsingleton (stabilizer SO3 (γ 0) ⧸
      axisRotations.subgroupOf (stabilizer SO3 (γ 0))) :=
    PreconnectedSpace.trivial_of_discrete
  rw [QuotientGroup.subsingleton_iff, Subgroup.subgroupOf_eq_top, hO] at h6
  exact flip_notMem_axisRotations (h6 (dihedralRotations_le_axisSymmetries 1
    (flip_mem_dihedralRotations 1)))

/-- **Finite nonprincipal isotropy groups** (used for Exercise IV.8 of Bredon, *Introduction to
Compact Transformation Groups*, p. 222). If the isotropy group `K` of the initial point of the path
is finite, then `H` has index two in `K`: it is normal, and `K - H` is one coset. -/
theorem inv_mul_mem_of_finite (hfin : Finite (stabilizer SO3 (γ 0))) :
    (∀ a ∈ stabilizer SO3 (γ 0), ∀ b ∈ stabilizer SO3 (γ 0), a ∉ H → b ∉ H → a⁻¹ * b ∈ H) ∧
      ∀ a ∈ stabilizer SO3 (γ 0), ∀ b ∈ H, a⁻¹ * b * a ∈ H := by
  have hb : IsClosed ((⊥ : Subgroup SO3) : Set SO3) := isClosed_singleton
  have hK : IsClosed (stabilizer SO3 (γ 0) : Set SO3) := isClosed_stabilizer_of_continuousSMul _
  have hc : coveringDim (SO3 ⧸ stabilizer SO3 (γ 0)) = (3 : ℕ) :=
    ((finite_quotient_iff_coveringDim_eq isFiniteDimRealLieGroup_SO3 hb hK bot_le).1.1
      inferInstance).symm.trans coveringDim_SO3_quotient_bot
  obtain ⟨ρ, v, hρ, hv, hL, -⟩ := exists_transitive_stabilizer_zero hX hD hH hd hγ hc
    (show 0 + 3 = 3 from rfl)
  -- the unit vectors of `ℝ¹`
  have hunit : ∀ w : EuclideanSpace ℝ (Fin (0 + 1)), ‖w‖ = 1 → w = v ∨ w = -v := fun w hw =>
    eq_or_eq_neg_of_norm_eq_one hv hw
  have hmem : ∀ a : stabilizer SO3 (γ 0), orthogonalOp ρ a v = v ↔ (a : SO3) ∈ H := fun a =>
    (hL a).trans Subgroup.mem_subgroupOf
  have hop : ∀ a : stabilizer SO3 (γ 0), (a : SO3) ∉ H → orthogonalOp ρ a v = -v := fun a ha =>
    (hunit _ ((ContinuousLinearMap.norm_map_of_mem_unitary (orthogonalOp_mem_unitary ρ a) v).trans
      hv)).resolve_left fun h => ha ((hmem a).1 h)
  have hinv : ∀ a : stabilizer SO3 (γ 0), (a : SO3) ∉ H → orthogonalOp ρ a⁻¹ v = -v := fun a ha =>
    hop a⁻¹ fun h => ha (inv_mem_iff.1 h)
  have key1 : ∀ a b : stabilizer SO3 (γ 0), (a : SO3) ∉ H → (b : SO3) ∉ H →
      ((a⁻¹ * b : stabilizer SO3 (γ 0)) : SO3) ∈ H := fun a b ha hb => by
    rw [← hmem, orthogonalOp_mul_apply, hop b hb, map_neg, hinv a ha, neg_neg]
  have key2 : ∀ a b : stabilizer SO3 (γ 0), (a : SO3) ∉ H → (b : SO3) ∈ H →
      ((a⁻¹ * b * a : stabilizer SO3 (γ 0)) : SO3) ∈ H := fun a b ha hb => by
    rw [← hmem, orthogonalOp_mul_apply, hop a ha, map_neg, orthogonalOp_mul_apply, (hmem b).2 hb,
      hinv a ha, neg_neg]
  refine ⟨fun a ha b hb haH hbH => key1 ⟨a, ha⟩ ⟨b, hb⟩ haH hbH, fun a ha b hb => ?_⟩
  by_cases haH : a ∈ H
  · exact mul_mem (mul_mem (inv_mem haH) hb) haH
  · exact key2 ⟨a, ha⟩ ⟨b, hγ.le_stabilizer 0 hb⟩ haH hb

end Slice

/-! ### Fixed points of the rotations about the axis -/

section FixedPoints

omit [TopologicalSpace X] [ContinuousSMul SO3 X] [T2Space X] in
/-- If the isotropy groups of `x` and of `h x` contain `SO(2)` and that of `x` lies in `O(2)`, then
`h ∈ O(2)`. -/
theorem mem_axisSymmetries_of_le_stabilizer {x : X} (hx : stabilizer SO3 x ≤ axisSymmetries)
    {h : SO3} (hh : axisRotations ≤ stabilizer SO3 (h • x)) : h ∈ axisSymmetries := by
  set A := rotation (2 * π / (3 : ℕ)) with hA
  have hA2 : A * A ≠ 1 := rotation_mul_self_ne_one le_rfl
  have hA1 : A ≠ 1 := fun h => hA2 (by rw [h, one_mul])
  have hAN : A ∈ axisRotations := rotation_mulVec_e₃ _
  have h1 : h⁻¹ * A * h ∈ stabilizer SO3 x := by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, mem_stabilizer_iff.1 (hh hAN), inv_smul_smul]
  have h2 : h⁻¹ * A * h ∈ axisRotations := by
    refine mem_axisRotations_of_sq_ne_one (hx h1) fun h3 => hA2 ?_
    have h4 : h⁻¹ * (A * A) * h = 1 := by
      rw [← h3]
      group
    have h5 := congrArg (fun z => h * z * h⁻¹) h4
    simpa [mul_assoc] using h5
  have h3 := mem_axisSymmetries_of_conj (g := h⁻¹) hAN hA1 (by rwa [inv_inv])
  simpa using inv_mem h3

omit [TopologicalSpace X] [ContinuousSMul SO3 X] [T2Space X] in
/-- In an orbit of type `SO(3)/O(2)`, the group `SO(2)` has one fixed point. -/
theorem eq_of_stabilizer_eq_axisSymmetries {x y : X} (hx : stabilizer SO3 x = axisSymmetries)
    (hxy : y ∈ orbit SO3 x) (hy : axisRotations ≤ stabilizer SO3 y) : y = x := by
  obtain ⟨h, rfl⟩ := hxy
  exact mem_stabilizer_iff.1 (hx ▸ mem_axisSymmetries_of_le_stabilizer hx.le hy)

omit [TopologicalSpace X] [ContinuousSMul SO3 X] [T2Space X] in
/-- In an orbit of type `SO(3)/SO(2)`, the group `SO(2)` has two fixed points. -/
theorem eq_or_eq_of_stabilizer_eq_axisRotations {x y : X}
    (hx : stabilizer SO3 x = axisRotations) (hxy : y ∈ orbit SO3 x)
    (hy : axisRotations ≤ stabilizer SO3 y) : y = x ∨ y = RotationGroup.flip • x := by
  obtain ⟨h, rfl⟩ := hxy
  have h1 := mem_axisSymmetries_of_le_stabilizer (hx.le.trans axisRotations_le_axisSymmetries) hy
  rcases mem_axisSymmetries.1 h1 with h2 | h2
  · exact Or.inl (mem_stabilizer_iff.1 (hx ▸ h2 : h ∈ stabilizer SO3 x))
  · right
    have h3 : RotationGroup.flip⁻¹ * h ∈ stabilizer SO3 x := by
      rw [hx, mem_axisRotations, mul_mulVec, inv_mulVec_eq_iff, h2, flip_mulVec_e₃]
    change h • x = RotationGroup.flip • x
    rwa [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at h3

omit [T2Space X] [ContinuousSMul SO3 X] [TopologicalSpace X] in
/-- A point with finite isotropy group is not fixed by `SO(2)`. -/
theorem not_axisRotations_le_of_finite {x : X} (h : Finite (stabilizer SO3 x)) :
    ¬axisRotations ≤ stabilizer SO3 x := fun hle =>
  have := infinite_axisRotations
  not_finite_iff_infinite.2 this (Finite.of_injective _ (Subgroup.inclusion_injective hle))

/-- Every orbit has finitely many points which are fixed by `SO(2)`. -/
theorem finite_orbit_inter_fixedPoints (x : X) :
    {y ∈ orbit SO3 x | axisRotations ≤ stabilizer SO3 y}.Finite := by
  have hK : IsClosed (stabilizer SO3 x : Set SO3) := isClosed_stabilizer_of_continuousSMul _
  rcases finite_or_conj_of_isClosed hK with h | ⟨g, hg⟩ | ⟨g, hg⟩ | h
  · refine finite_empty.subset ?_
    rintro _ ⟨⟨g, rfl⟩, hy⟩
    refine not_axisRotations_le_of_finite ?_ hy
    change Finite (stabilizer SO3 (g • x))
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact Set.Finite.to_subtype (Set.Finite.image _ (toFinite (stabilizer SO3 x : Set SO3)))
  · rw [← stabilizer_smul_eq_stabilizer_map_conj] at hg
    refine ((finite_singleton (RotationGroup.flip • g • x)).insert (g • x)).subset ?_
    rintro y ⟨hyx, hy⟩
    refine eq_or_eq_of_stabilizer_eq_axisRotations hg ?_ hy
    rwa [orbit_smul]
  · rw [← stabilizer_smul_eq_stabilizer_map_conj] at hg
    refine (finite_singleton (g • x)).subset ?_
    rintro y ⟨hyx, hy⟩
    refine eq_of_stabilizer_eq_axisSymmetries hg ?_ hy
    rwa [orbit_smul]
  · refine (finite_singleton x).subset ?_
    rintro _ ⟨⟨g, rfl⟩, -⟩
    exact mem_stabilizer_iff.1 (h ▸ Subgroup.mem_top g)

end FixedPoints

/-! ### The two fixed points of the rotations about the axis -/

section TwoFixedPoints

variable [CompactSpace X] [SecondCountableTopology X] {H : Subgroup SO3} {γ : C(I, X)}
  (hX : IsLocallySmooth SO3 X) (hXn : Cech.IsLocallyEuclidean 4 X) (ho : Cech.IsOrientable ℤ 4 X)
  (hS : Cech.IsIntCohomologySphere X 4) (hHfin : Finite H) (hγ : IsOrbitPath H γ)

include hHfin hγ in
omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] [ContinuousSMul SO3 X] in
/-- A point which is fixed by `SO(2)` lies on one of the two nonprincipal orbits. -/
theorem mem_orbit_or_mem_orbit_of_axisRotations_le {y : X}
    (hy : axisRotations ≤ stabilizer SO3 y) : y ∈ orbit SO3 (γ 0) ∨ y ∈ orbit SO3 (γ 1) := by
  obtain ⟨g, s, rfl⟩ := hγ.exists_smul_eq y
  rcases eq_or_ne s 0 with rfl | h0
  · exact Or.inl ⟨g, rfl⟩
  rcases eq_or_ne s 1 with rfl | h1
  · exact Or.inr ⟨g, rfl⟩
  refine absurd hy (not_axisRotations_le_of_finite ?_)
  rw [stabilizer_smul_eq_stabilizer_map_conj, hγ.stabilizer_eq s h0 h1]
  exact Set.Finite.to_subtype (Set.Finite.image _ (toFinite (H : Set SO3)))

include hX hXn ho hS hHfin hγ in
/-- **`SO(2)` has two fixed points** (used for Exercise IV.8 of Bredon, *Introduction to Compact
Transformation Groups*, p. 222), as the fixed set is finite and not a single point. -/
theorem exists_two_fixedPoints : ∃ a b : X, a ≠ b ∧
    ∀ y : X, axisRotations ≤ stabilizer SO3 y ↔ y = a ∨ y = b := by
  have hG := isFiniteDimRealLieGroup_SO3
  have hmem : ∀ y : X, y ∈ fixedPoints axisRotations X ↔ axisRotations ≤ stabilizer SO3 y :=
    fun y => ⟨fun h A hA => h ⟨A, hA⟩, fun h A => h A.2⟩
  have hfin : (fixedPoints axisRotations X).Finite := by
    refine ((finite_orbit_inter_fixedPoints (γ 0)).union
      (finite_orbit_inter_fixedPoints (γ 1))).subset fun y hy => ?_
    have hy' := (hmem y).1 hy
    exact (mem_orbit_or_mem_orbit_of_axisRotations_le hHfin hγ hy').imp
      (fun h => ⟨h, hy'⟩) fun h => ⟨h, hy'⟩
  obtain ⟨⟨a, ha⟩, hcard⟩ := nonempty_fixedPoints_and_natCard_le_two hG hX hS (by decide)
    isTorus_axisRotations
  have hcard' := hcard hfin.to_subtype
  have hne := fixedPoints_ne_singleton_of_isTorus hG hX (by norm_num) hXn ho
    isTorus_axisRotations a
  obtain ⟨b, hb, hab⟩ : ∃ b ∈ fixedPoints axisRotations X, b ≠ a := by
    by_contra! hcon
    exact hne (Subset.antisymm hcon (singleton_subset_iff.2 ha))
  refine ⟨a, b, hab.symm, fun y => ?_⟩
  rw [← hmem]
  have h2 : ({a, b} : Set X) = fixedPoints axisRotations X := by
    refine Set.eq_of_subset_of_ncard_le (insert_subset ha (singleton_subset_iff.2 hb)) ?_ hfin
    rw [ncard_pair hab.symm]
    exact hcard'
  rw [← h2]
  rfl

end TwoFixedPoints

end TopComb
