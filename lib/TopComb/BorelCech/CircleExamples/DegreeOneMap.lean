module

public import TopComb.Cech.ManifoldTopDegree
public import TopComb.Cech.OrientationSubspace
public import TopComb.Dimension.ManifoldDimension
public import TopComb.BorelCech.CircleExamples.SphereFactors
public import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Maps of manifolds and of products of two spheres to a sphere

* `Cech.exists_surjective_groupMap_sphere`: a nonempty connected compact `n`-manifold `X` has a
  map to `Sⁿ` that is onto on `Ȟⁿ( ; R)` for every commutative ring `R`: the map that collapses the
  complement of an open cell.
* `Cech.IsRoundSphere.exists_bijective_prod`: for `m, n ≥ 1` there is a map `Sᵐ × Sⁿ → Sᵐ⁺ⁿ` that
  induces an isomorphism of `Ȟᵐ⁺ⁿ( ; ℤ)`; both groups are infinite cyclic.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Metric Module TensorProduct DirectSum TopComb.KTheory

namespace TopComb.Cech

/-- **The collapse of the complement of a cell**: a nonempty connected compact Hausdorff, second
countable space `X` that is locally Euclidean of dimension `n` has a map `f : X → Sⁿ` such that
`f^* : Ȟⁿ(Sⁿ; R) → Ȟⁿ(X; R)` is onto for every commutative ring `R`. -/
theorem exists_surjective_groupMap_sphere {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [SecondCountableTopology X] [PreconnectedSpace X] [Nonempty X] {n : ℕ}
    (hX : IsLocallyEuclidean n X) :
    ∃ f : C(X, sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), ∀ (R : Type) [CommRing R],
      Function.Surjective (groupMap (R := R) f.continuous n) := by
  obtain ⟨W, hW, -⟩ := hX (Classical.arbitrary X)
  obtain ⟨e⟩ := hW.2
  let h : OnePoint W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    e.onePointCongr.trans (onePointEquivSphereOfFinrankEq (by simp))
  have hc := continuous_onePointRestrict hW.1
  have hg : Continuous fun x : X => onePointRestrict W (x : OnePoint X) :=
    hc.comp OnePoint.continuous_coe
  refine ⟨⟨fun x => h (onePointRestrict W (x : OnePoint X)), h.continuous.comp hg⟩,
    fun R _ y => ?_⟩
  obtain ⟨z, rfl⟩ := (bijective_cohomologyMap_coe_onePoint (X := X)
    (Smith.fieldCoeff.{0, 0} R) n).2 y
  obtain ⟨z, rfl⟩ := surjective_toInftyMap (Smith.fieldCoeff.{0, 0} R) hX hW z
  obtain ⟨w, rfl⟩ := (bijective_cohomologyMap_onePointRestrict_infty_compl
    (Smith.fieldCoeff.{0, 0} R) n hW.1).2 z
  refine ⟨groupMap (R := R) h.symm.continuous n
    ((restrictMap (Smith.fieldCoeff.{0, 0} R) n (empty_subset {OnePoint.infty})).hom w), ?_⟩
  refine (groupMap_groupMap (R := R) _ _ hg (fun x => h.symm_apply_apply _) _).trans ?_
  have h₀ : (∅ : Set X) ⊆ (fun x : X => (x : OnePoint X)) ⁻¹' {OnePoint.infty} := empty_subset _
  have h₁ : {OnePoint.infty} ⊆ onePointRestrict W ⁻¹' {OnePoint.infty} :=
    (singleton_infty_subset_onePointCompl W).trans
      (onePointCompl_subset_preimage_onePointRestrict W)
  refine (cohomologyMap_restrictMap_apply _ n hg (empty_subset _) (empty_subset _)
    (empty_subset _) w).trans ?_
  refine (cohomologyMap_apply_comp OnePoint.continuous_coe hc hg (fun _ => rfl) h₁ h₀
    (empty_subset _) w).symm.trans ?_
  exact congrArg _ (restrictMap_cohomologyMap_apply _ n hc _ _ h₁ w).symm

/-- An abelian group with a generator that is not a torsion element is infinite cyclic. -/
theorem IsGenerator.nonempty_linearEquiv {A : Type*} [AddCommGroup A] [inst : Module ℤ A] {x : A}
    (hx : IsGenerator x) (h : ∀ k : ℤ, k • x = 0 → k = 0) : Nonempty (A ≃ₗ[ℤ] ℤ) := by
  obtain rfl : inst = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  exact ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ A x)
    ⟨(injective_iff_map_eq_zero _).2 fun k hk => h k hk, fun y =>
      (hx y).imp fun _ h => h.symm⟩).symm⟩

/-- An infinite cyclic group has a generator that is not zero. -/
theorem exists_isGenerator_of_equiv {A : Type*} [AddCommGroup A] [inst : Module ℤ A]
    (e : A ≃ₗ[ℤ] ℤ) : ∃ x : A, IsGenerator x ∧ x ≠ 0 :=
  ⟨e.symm 1, fun y => ⟨e y, e.injective (by
    rw [map_zsmul, e.apply_symm_apply, smul_eq_mul, mul_one])⟩, fun h => one_ne_zero (α := ℤ) (by
      rw [← e.apply_symm_apply 1, h, map_zero])⟩

section Bilinear

variable {R : Type} [CommRing R] {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {i j n : ℕ}
  (h : i + j = n)

theorem crossClass_smul_smul (r s : R) (a : CohomologyGroup R Y i) (b : CohomologyGroup R Z j) :
    crossClass h (r • a) (s • b) = (r * s) • crossClass h a b := by
  rw [crossClass, map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
    mul_comm s r]

theorem crossClass_zero_left (b : CohomologyGroup R Z j) :
    crossClass h (0 : CohomologyGroup R Y i) b = 0 := by
  rw [crossClass, map_zero, map_zero, LinearMap.zero_apply]

theorem crossClass_zero_right (a : CohomologyGroup R Y i) :
    crossClass h a (0 : CohomologyGroup R Z j) = 0 := by
  rw [crossClass, map_zero, map_zero]

theorem crossClass_smul_one_left (r : R) (b : CohomologyGroup R Z j) :
    crossClass (zero_add j) (r • one PUnit.{1} Y R) b =
      groupMap (R := R) (continuous_snd : Continuous (Prod.snd : Y × Z → Z)) j (r • b) := by
  rw [crossClass, map_smul, map_smul, map_smul, LinearMap.smul_apply, groupMap_one,
    ringCup_one_left]

theorem crossClass_smul_one_right (r : R) (a : CohomologyGroup R Y i) :
    crossClass (add_zero i) a (r • one PUnit.{1} Z R) =
      groupMap (R := R) (continuous_fst : Continuous (Prod.fst : Y × Z → Y)) i (r • a) := by
  rw [crossClass, map_smul, map_smul, map_smul, groupMap_one,
    ringCup_comm (add_zero i) (zero_add i), mul_zero, pow_zero, one_smul, ringCup_one_left]

end Bilinear

/-- **An infinite cyclic group in the cohomology of a product**: suppose that the cross product
`Ȟ^*(Y; ℤ) ⊗ Ȟ^*(Z; ℤ) → Ȟ^*(Y × Z; ℤ)` is bijective, that `Ȟⁱ(Y; ℤ) ≅ ℤ ≅ Ȟʲ(Z; ℤ)`, and that
`(i, j)` is the only pair of degrees with sum `i + j` in which both groups are different from zero.
Then `Ȟⁱ⁺ʲ(Y × Z; ℤ) ≅ ℤ`. -/
theorem nonempty_equiv_int_of_crossMap {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (hb : Function.Bijective (crossMap ℤ Y (∅ : Set Z))) {i j : ℕ}
    (φ : CohomologyGroup ℤ Y i ≃ₗ[ℤ] ℤ) (ψ : CohomologyGroup ℤ Z j ≃ₗ[ℤ] ℤ)
    (h : ∀ i' j', i' + j' = i + j → i' ≠ i → Subsingleton (CohomologyGroup ℤ Y i') ∨
      Subsingleton (CohomologyGroup ℤ Z j')) :
    Nonempty (CohomologyGroup ℤ (Y × Z) (i + j) ≃ₗ[ℤ] ℤ) := by
  obtain ⟨u, hu, hu0⟩ := exists_isGenerator_of_equiv φ
  obtain ⟨v, hv, hv0⟩ := exists_isGenerator_of_equiv ψ
  refine IsGenerator.nonempty_linearEquiv (x := crossClass (rfl : i + j = i + j) u v) (fun y => ?_)
    fun k hk => ((eq_zero_of_smul_crossClass hb.1 φ ψ
      ((int_smul_eq_zsmul _ k _).trans hk)).resolve_right (by simp [hu0, hv0]))
  suffices hy : y ∈ LinearMap.range (LinearMap.toSpanSingleton ℤ (CohomologyGroup ℤ (Y × Z) (i + j))
      (crossClass (rfl : i + j = i + j) u v)) by
    obtain ⟨k, hk⟩ := hy
    exact ⟨k, hk.symm.trans (int_smul_eq_zsmul _ k _)⟩
  refine mem_of_surjective_crossMap hb.2 _ (fun i' j' h' a b => ?_) y
  by_cases hi : i' = i
  · subst hi
    obtain rfl : j' = j := by omega
    obtain ⟨k, rfl⟩ := hu a
    obtain ⟨l, rfl⟩ := hv b
    refine ⟨k * l, ?_⟩
    exact (crossClass_smul_smul h' k l u v).symm.trans (congrArg₂ (crossClass h')
      (int_smul_eq_zsmul _ k u) (int_smul_eq_zsmul _ l v))
  · rcases h i' j' h' hi with _ | _
    · rw [Subsingleton.elim a 0, crossClass_zero_left]
      exact Submodule.zero_mem _
    · rw [Subsingleton.elim b 0, crossClass_zero_right]
      exact Submodule.zero_mem _

namespace IsRoundSphere

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {m n : ℕ}

/-- Round spheres are locally Euclidean. -/
theorem isLocallyEuclideanAt (h : IsRoundSphere m Y) (y : Y) : IsLocallyEuclideanAt y m := by
  obtain ⟨e⟩ := h
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨by simp⟩
  refine .of_map e.isOpenEmbedding ?_
  have h := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin m)) (e y)
  rwa [finrank_euclideanSpace_fin] at h

theorem isLocallyEuclidean_prod (hY : IsRoundSphere m Y) (hZ : IsRoundSphere n Z) :
    IsLocallyEuclidean (m + n) (Y × Z) :=
  isLocallyEuclidean_iff.2 fun x =>
    (hY.isLocallyEuclideanAt x.1).prod (hZ.isLocallyEuclideanAt x.2)

/-- The group of degree zero of a round sphere of positive dimension is infinite cyclic. -/
theorem nonempty_zeroEquiv (hm : m ≠ 0) (h : IsRoundSphere m Y) :
    Nonempty (CohomologyGroup ℤ Y 0 ≃ₗ[ℤ] ℤ) :=
  ⟨((h.isIntCohomologySphere hm).zeroEquiv hm).trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)⟩

/-- The group of degree `i + j` of the product of an `m`-sphere and an `n`-sphere is infinite
cyclic if `(i, j) = (0, 0)` or `(i, j) = (m, n)`. -/
theorem nonempty_equiv_prod_add (hm : m ≠ 0) (hn : n ≠ 0) (hY : IsRoundSphere m Y)
    (hZ : IsRoundSphere n Z) {i j : ℕ} (hij : i = 0 ∧ j = 0 ∨ i = m ∧ j = n) :
    Nonempty (CohomologyGroup ℤ (Y × Z) (i + j) ≃ₗ[ℤ] ℤ) := by
  obtain ⟨e⟩ := hY
  obtain ⟨f⟩ := hZ
  have hS := isIntCohomologySphere_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) hn (by simp)
  have (j : ℕ) : Module.Free ℤ (RelCohomology ℤ
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∅ j) := .of_equiv (hS j).some.symm
  have hY' : IsRoundSphere m (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ⟨Homeomorph.refl _⟩
  have hZ' : IsRoundSphere n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨Homeomorph.refl _⟩
  have hb := bijective_crossMap_sphere (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    ℤ (m + 1) isClosed_empty
  have key : Nonempty (CohomologyGroup ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (i + j) ≃ₗ[ℤ] ℤ) := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨φ⟩ := hY'.nonempty_zeroEquiv hm
      obtain ⟨ψ⟩ := hZ'.nonempty_zeroEquiv hn
      exact nonempty_equiv_int_of_crossMap hb φ ψ fun i j h hi => absurd h (by omega)
    · obtain ⟨φ⟩ := hY'.nonempty_topEquiv hm
      obtain ⟨ψ⟩ := hZ'.nonempty_topEquiv hn
      refine nonempty_equiv_int_of_crossMap hb φ ψ fun i j h hi => ?_
      by_cases h0 : i = 0
      · exact Or.inr (hZ'.subsingleton hn (by omega) (by omega))
      · exact Or.inl (hY'.subsingleton hm h0 hi)
  obtain ⟨χ⟩ := key
  exact ⟨(LinearEquiv.ofBijective _ (bijective_groupMap_homeomorph (R := ℤ) (e.prodCongr f)
    (i + j))).symm.trans χ⟩

/-- The top group of the product of two spheres is infinite cyclic. -/
theorem nonempty_topEquiv_prod (hm : m ≠ 0) (hn : n ≠ 0) (hY : IsRoundSphere m Y)
    (hZ : IsRoundSphere n Z) : Nonempty (CohomologyGroup ℤ (Y × Z) (m + n) ≃ₗ[ℤ] ℤ) :=
  nonempty_equiv_prod_add hm hn hY hZ (Or.inr ⟨rfl, rfl⟩)

/-- **The groups of a product of two spheres** of positive dimensions `m ≠ n` in the degrees `0`,
`m`, `n`, `m + n` are infinite cyclic. -/
theorem nonempty_equiv_prod [Nonempty Y] [Nonempty Z] (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m ≠ n)
    (hY : IsRoundSphere m Y) (hZ : IsRoundSphere n Z) {i : ℕ}
    (hi : i = 0 ∨ i = m ∨ i = n ∨ i = m + n) :
    Nonempty (CohomologyGroup ℤ (Y × Z) i ≃ₗ[ℤ] ℤ) := by
  rcases hi with rfl | rfl | rfl | rfl
  · exact nonempty_equiv_prod_add hm hn hY hZ (i := 0) (j := 0) (Or.inl ⟨rfl, rfl⟩)
  · obtain ⟨φ⟩ := nonempty_topEquiv hm hY
    have h := bijective_fst (Z := Z) hm hn hY hZ hm (by omega) hmn
    exact ⟨(LinearEquiv.ofBijective _ h).symm.trans φ⟩
  · obtain ⟨φ⟩ := nonempty_topEquiv hn hZ
    have h := bijective_snd (Y := Y) hm hn hY hZ hn (by omega) hmn.symm
    exact ⟨(LinearEquiv.ofBijective _ h).symm.trans φ⟩
  · exact nonempty_topEquiv_prod hm hn hY hZ

/-- **Maps of degree one**: for `m, n ≥ 1` the product of an `m`-sphere and an `n`-sphere has a map
`f` to `Sᵐ⁺ⁿ` such that `f^* : Ȟᵐ⁺ⁿ(Sᵐ⁺ⁿ; ℤ) → Ȟᵐ⁺ⁿ(Sᵐ × Sⁿ; ℤ)` is bijective. -/
theorem exists_bijective_prod (hm : m ≠ 0) (hn : n ≠ 0) (hY : IsRoundSphere m Y)
    (hZ : IsRoundSphere n Z) :
    ∃ f : C(Y × Z, Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + n + 1))) 1),
      Function.Bijective (groupMap (R := ℤ) f.continuous (m + n)) := by
  obtain ⟨e⟩ := id hY
  obtain ⟨e'⟩ := id hZ
  have hc : ∀ k : ℕ, k ≠ 0 →
      ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := fun k hk =>
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < k + 1)) _ zero_le_one)
  have := hc m hm
  have := hc n hn
  have := e.symm.surjective.connectedSpace e.symm.continuous
  have := e'.symm.surjective.connectedSpace e'.symm.continuous
  have := e.symm.compactSpace
  have := e'.symm.compactSpace
  have := e.symm.t2Space
  have := e'.symm.t2Space
  have := e.secondCountableTopology
  have := e'.secondCountableTopology
  obtain ⟨f, hf⟩ := exists_surjective_groupMap_sphere (hY.isLocallyEuclidean_prod hZ)
  obtain ⟨φ⟩ := nonempty_topEquiv (Y := Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + n + 1))) 1)
    (by omega) ⟨Homeomorph.refl _⟩
  obtain ⟨ψ⟩ := nonempty_topEquiv_prod hm hn hY hZ
  refine ⟨f, ?_, hf ℤ⟩
  have h := OrzechProperty.injective_of_surjective_endomorphism
    ((ψ.toLinearMap ∘ₗ groupMap (R := ℤ) f.continuous (m + n)) ∘ₗ φ.symm.toLinearMap)
    ((ψ.surjective.comp (hf ℤ)).comp φ.symm.surjective)
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h₀ : φ x = 0 := h (by
    refine Eq.trans ?_ (map_zero _).symm
    change ψ (groupMap (R := ℤ) f.continuous (m + n) (φ.symm (φ x))) = 0
    rw [φ.symm_apply_apply, hx, map_zero])
  exact φ.map_eq_zero_iff.1 h₀

end IsRoundSphere

end TopComb.Cech
