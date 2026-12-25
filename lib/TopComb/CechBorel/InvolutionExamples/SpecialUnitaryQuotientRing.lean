module

public import TopComb.BorelCech.CircleGysin
public import TopComb.Cech.EmbeddingConnecting
public import TopComb.Cech.FreeInvolutionSpheres
public import TopComb.Cech.ProjectiveRingGysin
public import TopComb.Cech.SegmentSuspensionCup
public import TopComb.Cech.StrongExcision
public import TopComb.CechBorel.DualityClassification
public import TopComb.CechBorel.InvolutionExamples.SpecialUnitaryQuotient
public import TopComb.CechBorel.InvolutionSquaresPlane
public import TopComb.CechBorel.SphereProductDegrees

/-!
# The mod 2 cohomology ring of `SU(3)/SO(3)`

The symmetric space `SU(3)/SO(3)` has the mod 2 cohomology ring of `S² × S³` (G. E. Bredon,
*Introduction to Compact Transformation Groups*, Section VII.8, p. 414):
`TopComb.isCohomologySphereProduct_specialUnitaryQuotient`.

**Proof.** Let `Y` be the space of the symmetric matrices in `SU(3)`, homeomorphic to
`SU(3)/SO(3)`, let `E` be the mapping cylinder of the Hopf map `S³ → S³/S¹ = S²`, and let `S³ ⊆ E`
be its bottom.

* `TopComb.cylinderMap`: the parametrization `TopComb.cylinderPoint` defines a map
  `E × [-1, 1] → Y`, a relative homeomorphism of `(E × [-1, 1], E × {±1} ∪ S³ × [-1, 1])` onto
  `(Y, R)`, where `R` is the set of the `S` with `S₀₀` real and not negative; and `E × {-1}` is
  mapped homeomorphically onto `R`. By the suspension isomorphism and the Thom isomorphism
  `Ȟⁿ(Y, R) ≅ Ȟⁿ⁻¹(E, S³) ≅ Ȟⁿ⁻³(S²)`.
* The exact sequence of `(Y, R)` gives `Ȟⁱ(Y) = 0` for `i ≠ 0, 2, 3, 5` and `Ȟ⁵(Y) ≅ ℤ₂`, and
  `Ȟ²(Y)`, `Ȟ³(Y)` are the kernel and the cokernel of a map `ℤ₂ → ℤ₂`. If this map is not zero, the
  inequality of Floyd for complex conjugation with the fixed point set `pt ⊔ ℝP²` does not hold.
* For `x ∈ Ȟ²(Y)`, `x ≠ 0`, and the Thom class `τ` the element `τ ∪ x|E` is not zero, and
  `Ȟ⁵(Y, R) → Ȟ⁵(Y)` is injective. This gives a product `x ∪ y ≠ 0` with `y ∈ Ȟ³(Y)`.
-/

@[expose] public section

noncomputable section

open Matrix Metric Module Function Set MulAction Topology CategoryTheory TauCeti
open TauCeti.MappingCylinder TopComb.Cech TopComb.Cech.EvenThom

namespace TopComb

/-- The mapping cylinder `E` of the orbit map `S³ → S³/S¹`. -/
abbrev HopfCylinder : Type := OrbitCyl Circle UnitVectorTwo

/-- The point `[t, z]` of `E`. -/
abbrev hopfCyl (t : unitInterval) (z : UnitVectorTwo) : HopfCylinder :=
  mkCyl (orbitMk Circle UnitVectorTwo) (t, z)

theorem exists_hopfCyl_eq (m : HopfCylinder) : ∃ t z, hopfCyl t z = m := by
  obtain ⟨⟨t, z⟩, h⟩ := EvenThom.exists_mkCyl_eq m
  exact ⟨t, z, h⟩

instance compactSpace_hopfCylinder : CompactSpace HopfCylinder :=
  MappingCylinder.compactSpace _

instance t2Space_hopfQuotient : T2Space (orbitRel.Quotient Circle UnitVectorTwo) :=
  t2Space_orbitRel_quotient

instance t2Space_hopfCylinder : T2Space HopfCylinder :=
  MappingCylinder.t2Space

/-- The quotient map `([0, 1] × S³) × [-1, 1] → E × [-1, 1]`. -/
def hopfCylProd : C((unitInterval × UnitVectorTwo) × Seg, HopfCylinder × Seg) :=
  (mkCyl (orbitMk Circle UnitVectorTwo)).prodMap (ContinuousMap.id Seg)

theorem isQuotientMap_hopfCylProd : IsQuotientMap hopfCylProd := by
  refine hopfCylProd.continuous.isClosedMap.isQuotientMap hopfCylProd.continuous ?_
  rintro ⟨m, s⟩
  obtain ⟨t, z, rfl⟩ := exists_hopfCyl_eq m
  exact ⟨((t, z), s), rfl⟩

theorem cylinderPoint_eq_of_hopfCyl_eq {t t' : unitInterval} {z z' : UnitVectorTwo} (s : Seg)
    (h : hopfCyl t z = hopfCyl t' z') : cylinderPoint t z s = cylinderPoint t' z' s := by
  rcases mkCyl_eq_mkCyl_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h'⟩
  · rfl
  · obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h'))
    exact cylinderPoint_smul g z' s

theorem hopfCyl_eq_of_cylinderPoint_eq {t t' : unitInterval} {z z' : UnitVectorTwo} {s : Seg}
    (h : cylinderPoint t z s = cylinderPoint t' z' s) : hopfCyl t z = hopfCyl t' z' := by
  obtain ⟨rfl, rfl | ⟨rfl, g, rfl⟩⟩ := cylinderPoint_eq h
  · rfl
  · exact mkCyl_eq_mkCyl_iff.2 (Or.inr ⟨rfl, rfl, Quotient.sound ⟨g, rfl⟩⟩)

/-- The map `([0, 1] × S³) × [-1, 1] → Y`, `((t, z), s) ↦ cylinderPoint t z s`. -/
def cylinderPointMap : C((unitInterval × UnitVectorTwo) × Seg, SymmetricUnitary) where
  toFun p := cylinderPoint p.1.1 p.1.2 p.2
  continuous_toFun := by
    have h : Continuous fun p : (unitInterval × UnitVectorTwo) × Seg =>
      (p.1.1, p.1.2, p.2) := by fun_prop
    have h' := continuous_cylinderPoint.comp h
    exact h'

theorem factorsThrough_cylinderPointMap : FactorsThrough cylinderPointMap hopfCylProd := by
  rintro ⟨⟨t, z⟩, s⟩ ⟨⟨t', z'⟩, s'⟩ h
  obtain rfl : s = s' := congrArg Prod.snd h
  exact cylinderPoint_eq_of_hopfCyl_eq s (congrArg Prod.fst h)

/-- **The parametrization** `E × [-1, 1] → Y`, `([t, z], s) ↦ cylinderPoint t z s`. -/
def cylinderMap : C(HopfCylinder × Seg, SymmetricUnitary) :=
  isQuotientMap_hopfCylProd.lift cylinderPointMap factorsThrough_cylinderPointMap

theorem cylinderMap_mk (t : unitInterval) (z : UnitVectorTwo) (s : Seg) :
    cylinderMap (hopfCyl t z, s) = cylinderPoint t z s :=
  DFunLike.congr_fun (isQuotientMap_hopfCylProd.lift_comp cylinderPointMap
    factorsThrough_cylinderPointMap) ((t, z), s)

theorem surjective_cylinderMap : Surjective cylinderMap := fun S => by
  obtain ⟨t, z, s, h⟩ := exists_cylinderPoint S
  exact ⟨(hopfCyl t z, s), (cylinderMap_mk t z s).trans h⟩

theorem cylinderMap_preimage :
    cylinderMap ⁻¹' nonnegSet = segRel (orbitCylBottom Circle UnitVectorTwo) := by
  ext ⟨m, s⟩
  obtain ⟨t, z, rfl⟩ := exists_hopfCyl_eq m
  rw [mem_preimage, cylinderMap_mk, cylinderPoint_mem_nonnegSet]
  exact or_congr Iff.rfl mkCyl_mem_range_incl_iff.symm

theorem injOn_cylinderMap :
    InjOn cylinderMap (segRel (orbitCylBottom Circle UnitVectorTwo))ᶜ := by
  rintro ⟨m, s⟩ hm ⟨m', s'⟩ _ h
  obtain ⟨t, z, rfl⟩ := exists_hopfCyl_eq m
  obtain ⟨t', z', rfl⟩ := exists_hopfCyl_eq m'
  rw [cylinderMap_mk, cylinderMap_mk] at h
  have hs : |(s : ℝ)| ≠ 1 := fun h => hm (Or.inl h)
  have ht : t ≠ 0 := fun h => hm (Or.inr (mkCyl_mem_range_incl_iff.2 h))
  obtain rfl := segment_eq_of_cylinderPoint_eq hs ht h
  rw [hopfCyl_eq_of_cylinderPoint_eq h]

/-- **The end `s = -1` of the parametrization**, `E → Y`. -/
def cylinderEnd : C(HopfCylinder, SymmetricUnitary) :=
  cylinderMap.comp ⟨segBot, continuous_segBot⟩

theorem isClosedEmbedding_cylinderEnd : IsClosedEmbedding cylinderEnd := by
  refine cylinderEnd.continuous.isClosedEmbedding fun m m' h => ?_
  obtain ⟨t, z, rfl⟩ := exists_hopfCyl_eq m
  obtain ⟨t', z', rfl⟩ := exists_hopfCyl_eq m'
  exact hopfCyl_eq_of_cylinderPoint_eq ((cylinderMap_mk t z _).symm.trans
    (h.trans (cylinderMap_mk t' z' _)))

theorem range_cylinderEnd : range cylinderEnd = nonnegSet := by
  ext S
  constructor
  · rintro ⟨m, rfl⟩
    exact cylinderMap_preimage.ge (segBot_mem_segRel _ m)
  · rintro ⟨t, h⟩
    obtain ⟨z, hz⟩ := exists_cylinderPoint_eq (S := S) (t := t)
      (s := ⟨-1, by norm_num, by norm_num⟩)
      (by rw [h, (star_halfCircle_sq_eq_one_iff _).2 (by norm_num), one_mul])
    exact ⟨hopfCyl t z, (cylinderMap_mk t z _).trans hz⟩

/-! ### The groups of the pairs `(E, S³)` and `(Y, R)` -/

/-- The coefficients `ℤ₂`. -/
abbrev modTwo : ModuleCat.{0} (ZMod 2) := Smith.fieldCoeff.{0, 0} (ZMod 2)

/-- `Ȟⁱ(E) ≅ Ȟⁱ(S³/S¹)`, by the projection. -/
def hopfCylinderEquiv (i : ℕ) : cohomology PUnit.{1} (orbitRel.Quotient Circle UnitVectorTwo) ∅
    modTwo i ≃ₗ[ZMod 2] PairGroup (ZMod 2) HopfCylinder ∅ i :=
  LinearEquiv.ofBijective _
    (bijective_cohomologyMap_proj (orbitMk Circle UnitVectorTwo) modTwo i ∅)

/-- `Ȟⁱ(E; ℤ₂) = ℤ₂` for `i = 0, 2`, and `Ȟⁱ(E; ℤ₂) = 0` for all other `i`. -/
theorem cohomology_hopfCylinder (i : ℕ) :
    ((i = 0 ∨ i = 2) → Nonempty (PairGroup (ZMod 2) HopfCylinder ∅ i ≃ₗ[ZMod 2] ZMod 2)) ∧
      (¬(i = 0 ∨ i = 2) → Subsingleton (PairGroup (ZMod 2) HopfCylinder ∅ i)) := by
  have h := cohomology_complexProjectiveSpace 1 modTwo i
  have e := (orbitCohomologyEquiv 1 modTwo i).symm.trans (hopfCylinderEquiv i)
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · obtain ⟨φ⟩ := h.1 (by rcases hi with rfl | rfl <;> decide)
    exact ⟨e.symm.trans (φ.trans ULift.moduleEquiv)⟩
  · have := h.2 (by rintro ⟨⟨m, rfl⟩, hm⟩; omega)
    exact e.symm.toEquiv.subsingleton

/-- The Thom class `τ ∈ Ȟ²(E, S³; ℤ₂)`: `x ↦ τ ∪ x` is injective on `Ȟ²(E; ℤ₂)`. -/
theorem exists_thomClass_cup_ne_zero : ∃ τ : PairGroup (ZMod 2) HopfCylinder
      (orbitCylBottom Circle UnitVectorTwo) 2,
    ∀ x : PairGroup (ZMod 2) HopfCylinder ∅ 2, x ≠ 0 →
      cup (Smith.smulPairing (ZMod 2) modTwo) subset_union_left (rfl : 2 + 2 = 4) τ x ≠ 0 := by
  let u := EvenThom.freeThomClass (BorelCech.isThomGroup_circle (ZMod 2)) (hopfSphere_free 1)
    (finitistic_orbit 1)
  refine ⟨u, fun x hx h => hx ?_⟩
  obtain ⟨a, rfl⟩ := (hopfCylinderEquiv 2).surjective x
  have h1 := (EvenThom.isThom_freeThomClass (BorelCech.isThomGroup_circle (ZMod 2))
    (hopfSphere_free 1) (finitistic_orbit 1) isClosed_empty modTwo).1 2
  have h2 := bijective_cohomologyMapOfSubset_of_eq modTwo 4 (subset_union_left :
    orbitCylBottom Circle UnitVectorTwo ⊆ _ ∪ proj (orbitMk Circle UnitVectorTwo) ⁻¹' ∅)
    (by rw [preimage_empty, union_empty])
  rw [(injective_iff_map_eq_zero _).1 h1.1 a ((injective_iff_map_eq_zero _).1 h2.1 _ ?_), map_zero]
  rw [EvenThom.thomMap_apply, cohomologyMapOfSubset_cup (G := PUnit.{1})
    (Smith.smulPairing (ZMod 2) modTwo) _ (subset_union_left) (subset_refl _) (subset_refl _),
    cohomologyMapOfSubset_refl, cohomologyMapOfSubset_refl, ModuleCat.hom_id, ModuleCat.hom_id,
    LinearMap.id_apply, LinearMap.id_apply]
  exact h

/-- `q^* : Ȟⁿ(Y, R) → Ȟⁿ(E × [-1, 1], E × {±1} ∪ S³ × [-1, 1])`. -/
abbrev cylinderPull (n : ℕ) : PairGroup (ZMod 2) SymmetricUnitary nonnegSet n →ₗ[ZMod 2]
    PairGroup (ZMod 2) (HopfCylinder × Seg) (segRel (orbitCylBottom Circle UnitVectorTwo)) n :=
  (Cech.cohomologyMap .rel modTwo n cylinderMap.continuous (punit_equivariant _)
    cylinderMap_preimage.ge).hom

instance compactSpace_symmetricUnitary : CompactSpace SymmetricUnitary :=
  quotientSymmetricHomeomorph.compactSpace

theorem bijective_cylinderPull (n : ℕ) : Bijective (cylinderPull n) :=
  bijective_cohomologyMap_of_relHomeomorph modTwo n cylinderMap.continuous surjective_cylinderMap
    cylinderMap_preimage injOn_cylinderMap

/-- `Ȟⁿ⁺¹(Y, R; ℤ₂) = ℤ₂` for `n = 2, 4`, and `Ȟⁿ⁺¹(Y, R; ℤ₂) = 0` for all other `n`. -/
theorem cohomology_nonnegSet (n : ℕ) : ((n = 2 ∨ n = 4) → Nonempty
      (PairGroup (ZMod 2) SymmetricUnitary nonnegSet (n + 1) ≃ₗ[ZMod 2] ZMod 2)) ∧
    (¬(n = 2 ∨ n = 4) →
      Subsingleton (PairGroup (ZMod 2) SymmetricUnitary nonnegSet (n + 1))) := by
  obtain ⟨σ, -⟩ := exists_segSuspension_cup (S := orbitCylBottom Circle UnitVectorTwo)
    (isClosed_orbitCylBottom) (ZMod 2)
  have e := (LinearEquiv.ofBijective _ (bijective_cylinderPull (n + 1))).trans (σ n).symm
  obtain ⟨h1, h2⟩ := EvenThom.isThom_bottom modTwo (BorelCech.isThomGroup_circle (ZMod 2))
    (hopfSphere_free 1) (finitistic_orbit 1)
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, n = 2 + i := ⟨n - 2, by omega⟩
    obtain ⟨φ⟩ := h1 i _ rfl
    obtain ⟨χ⟩ := (cohomology_hopfCylinder i).1 (by omega)
    exact ⟨e.trans (φ.symm.trans ((hopfCylinderEquiv i).trans χ))⟩
  · by_cases h : n < 2
    · have := h2 n h
      exact e.toEquiv.subsingleton
    · obtain ⟨i, rfl⟩ : ∃ i, n = 2 + i := ⟨n - 2, by omega⟩
      obtain ⟨φ⟩ := h1 i _ rfl
      have := (cohomology_hopfCylinder i).2 (by omega)
      exact (e.trans (φ.symm.trans (hopfCylinderEquiv i))).toEquiv.subsingleton

/-! ### The cohomology ring of `Y` -/

/-- `j^* : Ȟⁿ(Y, R) → Ȟⁿ(Y)`. -/
abbrev symmetricForget (n : ℕ) : PairGroup (ZMod 2) SymmetricUnitary nonnegSet n →ₗ[ZMod 2]
    PairGroup (ZMod 2) SymmetricUnitary ∅ n :=
  (Cech.cohomologyMap (G := PUnit.{1}) .rel modTwo n continuous_id (fun _ _ => rfl)
    (empty_subset (id ⁻¹' nonnegSet))).hom

/-- `ψ^* : Ȟⁿ(Y) → Ȟⁿ(E)`, the restriction to `R ≅ E`. -/
abbrev symmetricRestrict (n : ℕ) : PairGroup (ZMod 2) SymmetricUnitary ∅ n →ₗ[ZMod 2]
    PairGroup (ZMod 2) HopfCylinder ∅ n :=
  (cechCohomologyMap cylinderEnd modTwo n).hom

theorem injective_symmetricRestrict {n : ℕ}
    (h : Subsingleton (PairGroup (ZMod 2) SymmetricUnitary nonnegSet n)) :
    Injective (symmetricRestrict n) :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨y, rfl⟩ := (exact_embedding₁ isClosedEmbedding_cylinderEnd range_cylinderEnd x).1 hx
    rw [Subsingleton.elim y 0, map_zero]

theorem surjective_symmetricForget {n : ℕ}
    (h : Subsingleton (PairGroup (ZMod 2) HopfCylinder ∅ n)) : Surjective (symmetricForget n) :=
  fun x => (exact_embedding₁ isClosedEmbedding_cylinderEnd range_cylinderEnd x).1
    (Subsingleton.elim _ _)

theorem injective_symmetricForget {n : ℕ}
    (h : Subsingleton (PairGroup (ZMod 2) HopfCylinder ∅ n)) :
    Injective (symmetricForget (n + 1)) :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨y, rfl⟩ := (exact_embedding₃ isClosedEmbedding_cylinderEnd range_cylinderEnd x).1 hx
    rw [Subsingleton.elim y 0, map_zero]

/-- `Ȟⁱ(Y; ℤ₂) = 0` for `i ≠ 0, 2, 3, 5`. -/
theorem subsingleton_symmetricUnitary {i : ℕ} (hi : ¬(i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 5)) :
    Subsingleton (PairGroup (ZMod 2) SymmetricUnitary ∅ i) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have := (cohomology_nonnegSet n).2 (by omega)
  exact (surjective_symmetricForget ((cohomology_hopfCylinder (n + 1)).2 (by omega))).subsingleton

instance connectedSpace_symmetricUnitary : ConnectedSpace SymmetricUnitary := by
  have : ConnectedSpace UnitVectorTwo := isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_real_of_complex, finrank_euclideanSpace_fin]
    norm_num) 0 zero_le_one)
  have : ConnectedSpace Seg := Subtype.connectedSpace (isConnected_Icc (by norm_num))
  have : Surjective cylinderPointMap := fun S => by
    obtain ⟨t, z, s, h⟩ := exists_cylinderPoint S
    exact ⟨((t, z), s), h⟩
  exact this.connectedSpace cylinderPointMap.continuous

/-- **Floyd's inequality for complex conjugation**: `Ȟ²(Y; ℤ₂)` and `Ȟ³(Y; ℤ₂)` are not both zero,
since the fixed point set is `pt ⊔ ℝP²`. -/
theorem not_subsingleton_two_and_three
    (h2 : Subsingleton (PairGroup (ZMod 2) SymmetricUnitary ∅ 2))
    (h3 : Subsingleton (PairGroup (ZMod 2) SymmetricUnitary ∅ 3)) : False := by
  let X := specialUnitaryGroup (Fin 3) ℂ ⧸ realSpecialUnitary
  let e : X ≃ₜ SymmetricUnitary := quotientSymmetricHomeomorph
  have := e.symm.t2Space
  have := e.symm.compactSpace
  let φ i := LinearEquiv.ofBijective _ (bijective_groupMap_homeomorph (R := ZMod 2) e i)
  obtain ⟨χ⟩ := (cohomology_nonnegSet 4).1 (Or.inr rfl)
  have h5 : Surjective ((φ 5).toLinearMap ∘ₗ symmetricForget 5 ∘ₗ χ.symm.toLinearMap) :=
    (φ 5).surjective.comp ((surjective_symmetricForget
      ((cohomology_hopfCylinder 5).2 (by decide))).comp χ.symm.surjective)
  have hs i (hi : ¬(i = 0 ∨ i = 5)) : Subsingleton (PairGroup (ZMod 2) X ∅ i) := by
    have : Subsingleton (PairGroup (ZMod 2) SymmetricUnitary ∅ i) := by
      by_cases h : i = 2 ∨ i = 3
      · rcases h with rfl | rfl <;> assumption
      · exact subsingleton_symmetricUnitary (by omega)
    exact (φ i).symm.toEquiv.subsingleton
  have hf i : FiniteDimensional (ZMod 2) (PairGroup (ZMod 2) X ∅ i) := by
    by_cases hi : i = 0 ∨ i = 5
    · rcases hi with rfl | rfl
      · obtain ⟨ξ⟩ := nonempty_cohomology_zero_equiv (X := SymmetricUnitary) modTwo
        exact Module.Finite.equiv ((ξ.trans ULift.moduleEquiv).symm.trans (φ 0))
      · exact Module.Finite.of_surjective _ h5
    · have := hs i hi
      infer_instance
  let _ := involutionAction _ canonicalInvolution_involutive
  have := continuousConstSMul_involutionAction _ canonicalInvolution_involutive
    continuous_canonicalInvolution
  obtain ⟨hF, hle⟩ := CechBorel.finiteDimensional_and_sum_finrank_fixedPoints_le (p := 2)
    nat_card_units_int (X := X) finitistic_of_compactSpace (N := 5) (fun i hi => hs i (by omega))
  let F := fixedPoints ℤˣ X
  let ε : F ≃ₜ PUnit.{1} ⊕ RealProjectiveSpace 2 := (Homeomorph.setCongr (Set.ext fun _ =>
    mem_fixedPoints_involutionAction _ canonicalInvolution_involutive)).trans fixedConjHomeomorph
  let r : C(F, RealProjectiveSpace 2) :=
    ⟨Sum.elim (fun _ => RealProjectiveSpace.mk 2 (Classical.arbitrary _)) id ∘ ε,
      (continuous_const.sumElim continuous_id).comp ε.continuous⟩
  let ι : C(RealProjectiveSpace 2, F) := ⟨ε.symm ∘ Sum.inr, by fun_prop⟩
  have hr : r ∘ ι = id := funext fun x => by
    simp only [r, ι, ContinuousMap.coe_mk, Function.comp_apply, ε.apply_symm_apply, Sum.elim_inr]
  have hid : ∀ (f : RealProjectiveSpace 2 → RealProjectiveSpace 2) (hf : Continuous f), f = id →
      ∀ i x, groupMap (R := ZMod 2) hf i x = x := by
    rintro _ hf rfl i x
    exact groupMap_id hf x
  have hi i := LinearMap.finrank_le_finrank_of_injective
    (f := groupMap (R := ZMod 2) r.continuous i)
    (LeftInverse.injective (g := groupMap ι.continuous i) fun x =>
      (groupMap_comp ι.continuous r.continuous (r.comp ι).continuous x).symm.trans
        (hid _ _ hr i x))
  have hP := (CechBorel.isCohomologyProjectiveSpace_realProjectiveSpace (n := 2)
    (by norm_num)).finrank_plane
  have h := hle 1
  have h0 i (hi : ¬(i = 0 ∨ i = 5)) : finrank (ZMod 2) (PairGroup (ZMod 2) X ∅ i) = 0 := by
    have := hs i hi
    exact finrank_zero_of_subsingleton
  have h1 : finrank (ZMod 2) (PairGroup (ZMod 2) X ∅ 5) ≤ 1 :=
    (LinearMap.finrank_le_finrank_of_surjective h5).trans (finrank_self _).le
  simp only [Finset.sum_Ico_eq_sum_range, Nat.reduceAdd, Nat.reduceSub, Finset.sum_range_succ,
    Finset.sum_range_zero, h0 1 (by decide), h0 2 (by decide), h0 3 (by decide),
    h0 4 (by decide)] at h
  have e1 : 1 ≤ finrank (ZMod 2) (PairGroup (ZMod 2) (fixedPoints ℤˣ X) ∅ 1) :=
    (hP 1).2.ge.trans (hi 1)
  have e2 : 1 ≤ finrank (ZMod 2) (PairGroup (ZMod 2) (fixedPoints ℤˣ X) ∅ 2) :=
    (hP 2).2.ge.trans (hi 2)
  omega

/-- **A product** `x ∪ y ≠ 0` of classes `x ∈ Ȟ²(Y; ℤ₂)` and `y ∈ Ȟ³(Y; ℤ₂)`: `y` is the image of
the suspension of the Thom class. -/
theorem exists_ringCup_ne_zero_symmetricUnitary :
    ∃ (x : Cech.CohomologyGroup (ZMod 2) SymmetricUnitary 2)
      (y : Cech.CohomologyGroup (ZMod 2) SymmetricUnitary 3),
      ringCup (rfl : 2 + 3 = 5) x y ≠ 0 := by
  have hj3 := surjective_symmetricForget ((cohomology_hopfCylinder 3).2 (by decide))
  -- `Ȟ²(Y)` is not zero
  obtain ⟨x, hx⟩ : ∃ x : Cech.CohomologyGroup (ZMod 2) SymmetricUnitary 2, x ≠ 0 := by
    by_contra! h
    have h2 : Subsingleton (PairGroup (ZMod 2) SymmetricUnitary ∅ 2) :=
      ⟨fun a b => (h a).trans (h b).symm⟩
    obtain ⟨α⟩ := (cohomology_hopfCylinder 2).1 (Or.inr rfl)
    obtain ⟨β⟩ := (cohomology_nonnegSet 2).1 (Or.inl rfl)
    have := Module.Finite.equiv α.symm
    have := Module.Finite.equiv β.symm
    have hδ : Injective
        (embeddingConnecting modTwo 2 isClosedEmbedding_cylinderEnd range_cylinderEnd) :=
      (injective_iff_map_eq_zero _).2 fun a ha => by
        obtain ⟨b, rfl⟩ :=
          (exact_embedding₂ isClosedEmbedding_cylinderEnd range_cylinderEnd a).1 ha
        rw [Subsingleton.elim b 0, map_zero]
    have hδ' := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (α.trans β.symm).finrank_eq).1 hδ
    refine not_subsingleton_two_and_three h2 (subsingleton_of_forall_eq 0 fun a => ?_)
    obtain ⟨b, rfl⟩ := hj3 a
    exact (exact_embedding₃ isClosedEmbedding_cylinderEnd range_cylinderEnd b).2 (hδ' b)
  obtain ⟨τ, hτ⟩ := exists_thomClass_cup_ne_zero
  obtain ⟨σ, hσ⟩ := exists_segSuspension_cup (S := orbitCylBottom Circle UnitVectorTwo)
    isClosed_orbitCylBottom (ZMod 2)
  obtain ⟨y, hy⟩ := (bijective_cylinderPull 3).2 (σ 2 τ)
  -- `q^* (y ∪ x) = σ(τ ∪ ψ^* x)`
  have hx' := (map_ne_zero_iff _
    (injective_symmetricRestrict ((cohomology_nonnegSet 1).2 (by decide)))).2 hx
  have h1 : cup (Smith.smulPairing (ZMod 2) modTwo) subset_union_left (rfl : 3 + 2 = 5) y x ≠
      0 := by
    refine fun h => hτ _ hx' ((σ 4).map_eq_zero_iff.1 (Eq.trans ?_
      ((congrArg (cylinderPull 5) h).trans (map_zero _))))
    refine Eq.trans ?_ (Cech.cohomologyMap_cup cylinderMap.continuous (punit_equivariant _) _
      subset_union_left subset_union_left cylinderMap_preimage.ge (empty_subset _)
      cylinderMap_preimage.ge rfl y x).symm
    refine Eq.trans ?_ (congrArg (fun z => cup (Smith.smulPairing (ZMod 2) modTwo)
      subset_union_left (rfl : 3 + 2 = 5) z (groupMap cylinderMap.continuous 2 x)) hy.symm)
    refine Eq.trans (congrArg (fun z => σ 4 (cup (Smith.smulPairing (ZMod 2) modTwo)
      subset_union_left (rfl : 2 + 2 = 4) τ z)) ?_) (hσ 2 2 4 rfl rfl τ _)
    exact groupMap_comp continuous_segBot cylinderMap.continuous cylinderEnd.continuous x
  refine ⟨x, symmetricForget 3 y, fun h => h1 (injective_symmetricForget
    ((cohomology_hopfCylinder 4).2 (by decide)) (Eq.trans ?_ (map_zero _).symm))⟩
  refine (Cech.cohomologyMap_cup continuous_id (fun _ _ => rfl) _ subset_union_left (empty_subset _)
    (empty_subset _) (empty_subset _) (empty_subset _) rfl y x).trans ?_
  refine (congrArg _ (groupMap_id continuous_id x)).trans ?_
  exact (pairCup_comm (k := ZMod 2) (rfl : 3 + 2 = 5) (rfl : 2 + 3 = 5) _ x).trans
    ((congrArg _ h).trans (smul_zero _))

/-- **`SU(3)/SO(3)` has the mod 2 cohomology ring of `S² × S³`** (Bredon, *Introduction to Compact
Transformation Groups*, Section VII.8, p. 414). -/
theorem isCohomologySphereProduct_specialUnitaryQuotient :
    IsCohomologySphereProduct (ZMod 2) (specialUnitaryGroup (Fin 3) ℂ ⧸ realSpecialUnitary)
      2 3 := by
  refine IsCohomologySphereProduct.of_homeomorph quotientSymmetricHomeomorph ?_
  obtain ⟨x, y, hxy⟩ := exists_ringCup_ne_zero_symmetricUnitary
  let A := Cech.CohomologyGroup (ZMod 2) SymmetricUnitary
  have h1 : (one PUnit.{1} _ (ZMod 2) : A 0) ≠ 0 := fun h => hxy (by
    rw [← ringCup_one_left (zero_add 5) (ringCup (rfl : 2 + 3 = 5) x y), h, map_zero,
      LinearMap.zero_apply])
  have hx : x ≠ 0 := fun h => hxy (by rw [h, map_zero, LinearMap.zero_apply])
  have hy : y ≠ 0 := fun h => hxy (by rw [h, map_zero])
  -- the groups of the degrees `0, 2, 3, 5` have dimension at most one
  have hle : ∀ i, (i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 5) → ∃ f : ZMod 2 →ₗ[ZMod 2] A i, Surjective f := by
    rintro i (rfl | rfl | rfl | rfl)
    · obtain ⟨ξ⟩ := nonempty_cohomology_zero_equiv (X := SymmetricUnitary) modTwo
      exact ⟨_, (ξ.trans ULift.moduleEquiv).symm.surjective⟩
    · obtain ⟨α⟩ := (cohomology_hopfCylinder 2).1 (Or.inr rfl)
      let f := α.toLinearMap ∘ₗ symmetricRestrict 2
      have hf : Injective f := α.injective.comp
        (injective_symmetricRestrict ((cohomology_nonnegSet 1).2 (by decide)))
      exact ⟨_, (LinearEquiv.ofBijective f ⟨hf, LinearMap.surjective fun h => hx (hf (by
        rw [h, LinearMap.zero_apply, LinearMap.zero_apply]))⟩).symm.surjective⟩
    · obtain ⟨β⟩ := (cohomology_nonnegSet 2).1 (Or.inl rfl)
      exact ⟨symmetricForget 3 ∘ₗ β.symm.toLinearMap, (surjective_symmetricForget
        ((cohomology_hopfCylinder 3).2 (by decide))).comp β.symm.surjective⟩
    · obtain ⟨β⟩ := (cohomology_nonnegSet 4).1 (Or.inr rfl)
      exact ⟨symmetricForget 5 ∘ₗ β.symm.toLinearMap, (surjective_symmetricForget
        ((cohomology_hopfCylinder 5).2 (by decide))).comp β.symm.surjective⟩
  have hs : ∀ i, (i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 5) → ∀ v : A i, v ≠ 0 → ∀ w : A i,
      ∃ c : ZMod 2, c • v = w := fun i hi v hv w => by
    obtain ⟨f, hf⟩ := hle i hi
    obtain ⟨a, rfl⟩ := hf v
    obtain ⟨b, rfl⟩ := hf w
    have ha : a ≠ 0 := fun h => hv (by rw [h, map_zero])
    exact ⟨b / a, by rw [← map_smul, smul_eq_mul, div_mul_cancel₀ _ ha]⟩
  let v : ∀ j, A ((![0, 2, 3, 5] : Fin 4 → ℕ) j) := Fin.cons (one PUnit.{1} _ (ZMod 2))
    (Fin.cons x (Fin.cons y (Fin.cons (ringCup (rfl : 2 + 3 = 5) x y) finZeroElim)))
  have hv : ∀ j, v j ≠ 0 := fun j => by
    fin_cases j
    exacts [h1, hx, hy, hxy]
  have hb := bijective_sum_smul_of_homogeneous (k := ZMod 2) (A := A) (d := ![0, 2, 3, 5])
    (by decide) v hv (fun j => hs _ (by fin_cases j <;> decide) _ (hv j)) (fun i hi =>
      subsingleton_symmetricUnitary fun h => hi (by
        rcases h with rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]))
  refine ⟨x, y, ?_, of_mul_of_eq_zero (subsingleton_symmetricUnitary (by decide)) x x,
    of_mul_of_eq_zero (subsingleton_symmetricUnitary (by decide)) y y⟩
  refine (congrArg Bijective (funext fun c => Finset.sum_congr rfl fun j _ => ?_)).mpr hb
  fin_cases j
  exacts [rfl, rfl, rfl, congrArg (c 3 • ·) (of_mul_of_eq (rfl : 2 + 3 = 5) x y)]

end TopComb
