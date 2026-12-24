module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
public import TopComb.Homotopy.Sphere
public import TopComb.TransformationGroups.KnotSpacePoints
public import TopComb.TransformationGroups.UnitaryKnotSpaces.HomologyEquivalence
public import TopComb.TransformationGroups.UnitaryKnotSpaces.Local

/-!
# The linking sphere of a homology sphere of higher codimension

Let `B` be a compact oriented `n`-manifold which is path connected and has no integral cohomology in
the degrees `0 < p < n`, and `A ⊆ B` a closed oriented `k`-manifold which is an integral homology
`k`-sphere, `n = k + d + 1`, `d = dim K`, `K = ℂ` or `ℍ`. In a flat chart `e : E₁ × (ℝ ⊕ K) → B` of
`(B, A)` the linking sphere `S^d → B - A`, `z ↦ e(0, z)`, induces isomorphisms of all integral
homology groups (`TopComb.UnitaryKnot.intHomologyEquivalence_linkMap`). In degree `d` this extends
`TopComb.AlexanderDuality.bijective_linkingCircle`; the case `k = 0`, where `A` consists of two
points, is included.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace CategoryTheory Limits Module TauCeti Function Metric

namespace TopComb

open AlexanderDuality Cech

namespace UnitaryKnot

/-- Maps between path connected spaces induce isomorphisms in degree zero. -/
theorem bijective_singularHomologyMap_zero {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [PathConnectedSpace Y] [PathConnectedSpace Z] (f : C(Y, Z)) :
    Bijective (singularHomologyMap intModule 0 (TopCat.ofHom f)) := by
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  have h (m : ℤ) : singularHomologyMap intModule 0 (TopCat.ofHom f) (m • pointClass y) =
      m • pointClass (f y) := by rw [map_zsmul, singularHomologyMap_pointClass]
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun w => ?_⟩
  · obtain ⟨m, rfl⟩ := exists_eq_zsmul_pointClass y z
    rw [h] at hz
    rw [eq_zero_of_zsmul_pointClass_eq_zero _ hz, zero_zsmul]
  · obtain ⟨m, rfl⟩ := exists_eq_zsmul_pointClass (f y) w
    exact ⟨_, h m⟩

section Complement

variable {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  {n k : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin n)) n)
  (hB : ∀ p, p ≠ 0 → p < n → Subsingleton (cohomology PUnit.{1} B ∅ intModule p))
  {A : Set B} (hA : IsClosed A) [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)

include hA oA in
/-- The cohomology of `A` vanishes above the dimension. -/
theorem subsingleton_cohomology_above {p : ℕ} (hp : k < p) :
    Subsingleton (cohomology PUnit.{1} A ∅ intModule p) :=
  have := isCompact_iff_compactSpace.1 hA.isCompact
  subsingleton_cohomology_of_lt oA finrank_euclideanSpace_fin intModule (Z := TopCat.of A)
    (j := 𝟙 _) IsOpenEmbedding.id (by simp) p hp

include oB oA in
/-- **The complement of a submanifold of codimension at least two is path connected.** -/
theorem pathConnectedSpace_complOpens [PathConnectedSpace B] (hkn : k + 1 < n)
    (hne : (Aᶜ : Set B).Nonempty) :
    PathConnectedSpace (complOpens hA) := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have h1 := subsingleton_cohomology_above hA oA (p := m) (by lia)
  have h2 := subsingleton_cohomology_above hA oA (p := m + 1) (by lia)
  have hex := exact_alexanderDuality_complVal oB hn intModule hA m 0 rfl
  let g : singularHomology intModule 0 (TopCat.of (complOpens hA)) →+
      singularHomology intModule 0 (TopCat.of B) :=
    (singularHomologyMap intModule 0 (complVal hA)).hom.toAddMonoidHom
  have hinj : Injective g := (injective_iff_map_eq_zero _).2 fun z hz => by
    obtain ⟨x, rfl⟩ := (hex z).1 hz
    rw [Subsingleton.elim x 0, map_zero]
  obtain ⟨y, hy⟩ := hne
  refine pathConnectedSpace_of_zeroth g ⟨hinj, fun w => ?_⟩
  obtain ⟨m, rfl⟩ := exists_eq_zsmul_pointClass y w
  refine ⟨m • pointClass ⟨y, hy⟩, ?_⟩
  rw [map_zsmul]
  exact congrArg (m • ·) (singularHomologyMap_pointClass ⟨Subtype.val, continuous_subtype_val⟩
    (⟨y, hy⟩ : complOpens hA))

variable [PathConnectedSpace B] (hAs : IsIntCohomologySphere A k)

omit [T2Space B] [SecondCountableTopology B] [CompactSpace B] in
include hAs in
omit [ChartedSpace (EuclideanSpace ℝ (Fin k)) ↑A] [PathConnectedSpace B] in
/-- `Ȟᵏ(A; ℤ)` as a power of `ℤ`. -/
theorem exists_equiv_of_sphere (i : ℕ) : Nonempty (cohomology PUnit.{1} A ∅ intModule i ≃ₗ[ℤ]
    (Fin ((if i = 0 then 1 else 0) + (if i = k then 1 else 0)) → ℤ)) :=
  ⟨(coefficientIso (G := PUnit.{1}) .rel (∅ : Set A) i
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).symm.toModuleIso).toLinearEquiv.trans (hAs i).some⟩

include hAs hA oA in
omit [PathConnectedSpace B] in
/-- A homology sphere of positive dimension is path connected. -/
theorem pathConnectedSpace_of_sphere (hk : k ≠ 0) : PathConnectedSpace A := by
  have := isCompact_iff_compactSpace.1 hA.isCompact
  obtain ⟨φ⟩ := exists_equiv_of_sphere hAs k
  have hc : (if k = 0 then 1 else 0) + (if k = k then 1 else 0) = 1 := by simp [hk]
  rw [hc] at φ
  let D := (LinearEquiv.ofBijective (topDuality oA finrank_euclideanSpace_fin).hom
    (bijective_topDuality oA finrank_euclideanSpace_fin)).symm
  let P : singularHomology intModule 0 (TopCat.of PUnit.{1}) →+ ℤ := zerothHom (fun _ => 1)
    fun _ _ _ => rfl
  have hP : Bijective P := by
    have h (m : ℤ) : P (m • pointClass PUnit.unit) = m := by
      rw [map_zsmul, zerothHom_pointClass, smul_eq_mul, mul_one]
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun m => ⟨_, h m⟩⟩
    obtain ⟨m, rfl⟩ := exists_eq_zsmul_pointClass PUnit.unit z
    rw [h] at hz
    rw [hz, zero_zsmul]
  let Q : (Fin 1 → ℤ) ≃ₗ[ℤ] ℤ := LinearEquiv.funUnique (Fin 1) ℤ ℤ
  let F := ((AddEquiv.ofBijective P hP).symm.toAddMonoidHom.comp
    Q.toLinearMap.toAddMonoidHom).comp (φ.toLinearMap.toAddMonoidHom.comp
      D.toLinearMap.toAddMonoidHom)
  exact pathConnectedSpace_of_zeroth F (((AddEquiv.ofBijective P hP).symm.bijective.comp
    Q.bijective).comp (φ.bijective.comp D.bijective))

include hAs hA oA in
omit [PathConnectedSpace B] in
/-- **The restriction `Ȟ⁰(B; ℤ) → Ȟ⁰(A; ℤ)` is surjective** for a homology sphere `A` of positive
dimension. -/
theorem surjective_restriction_zero (hk : k ≠ 0) :
    Surjective (cohomologyRestriction A intModule 0) := by
  have := pathConnectedSpace_of_sphere hA oA hAs hk
  obtain ⟨φ⟩ := exists_equiv_of_sphere hAs 0
  have hc : (if (0 : ℕ) = 0 then 1 else 0) + (if 0 = k then 1 else 0) = 1 := by simp [hk.symm]
  rw [hc] at φ
  obtain ⟨a⟩ : Nonempty A := inferInstance
  obtain ⟨u, hu⟩ := exists_valueAt_eq_one A
  obtain ⟨v, hv⟩ := exists_valueAt_eq_one B
  -- the value at `a` is injective
  let Q : cohomology PUnit.{1} A ∅ intModule 0 ≃ₗ[ℤ] ℤ :=
    φ.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)
  let ψ : ℤ →ₗ[ℤ] ℤ := ((valueAt a).comp Q.symm.toLinearMap.toAddMonoidHom).toIntLinearMap
  have hψ : Surjective ψ := fun m => ⟨Q (m • u), by
    change valueAt a (Q.symm (Q (m • u))) = m
    rw [Q.symm_apply_apply, map_zsmul, hu, smul_eq_mul, mul_one]⟩
  have hinj : Injective (valueAt a) := fun x y hxy => by
    have h := OrzechProperty.injective_of_surjective_endomorphism ψ hψ (a₁ := Q x) (a₂ := Q y) (by
      change valueAt a (Q.symm (Q x)) = valueAt a (Q.symm (Q y))
      rw [Q.symm_apply_apply, Q.symm_apply_apply, hxy])
    exact Q.injective h
  intro x
  refine ⟨valueAt a x • v, hinj ?_⟩
  refine (valueAt_map continuous_subtype_val a _).trans ?_
  rw [map_zsmul, hv, smul_eq_mul, mul_one]

include oB hB hA oA hAs in
/-- **The homology of the complement**: `H_q(B - A; ℤ) = 0` for `q ≠ 0, d`, `k + d + 1 = n`. -/
theorem subsingleton_homology_compl {d : ℕ} (hd : d ≠ 0) (hkd : k + d + 1 = n)
    (hne : (Aᶜ : Set B).Nonempty) (hAne : A.Nonempty) {q : ℕ} (hq : q ≠ 0) (hqd : q ≠ d) :
    Subsingleton (singularHomology intModule q (TopCat.of (complOpens hA))) := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have := isCompact_iff_compactSpace.1 hA.isCompact
  obtain hqn | hqn := lt_or_ge q n
  · obtain ⟨p, hp⟩ : ∃ p, p + 1 + q = n := ⟨n - 1 - q, by lia⟩
    have h1 : Surjective (alexanderDuality oB hn intModule hA p q hp) :=
      surjective_alexanderDuality oB hn intModule hA p q hp (hB _ (by lia) (by lia))
    refine ⟨fun x y => ?_⟩
    rw [← sub_eq_zero]
    obtain ⟨z, hz⟩ := h1 (x - y)
    rw [← hz]
    by_cases hp0 : p = 0
    · subst hp0
      obtain ⟨w, hw⟩ := surjective_restriction_zero hA oA hAs (by lia) z
      exact (exact_alexanderDuality oB hn intModule hA 0 q hp z).2 ⟨w, hw⟩
    · have := hAs.subsingleton_intModule hp0 (by lia)
      rw [Subsingleton.elim z 0, map_zero]
  · have := pathConnectedSpace_complOpens oB hA oA (by lia) hne
    have hnc : NoncompactSpace (complOpens hA) := by
      refine not_compactSpace_iff.1 fun hc => ?_
      have h1 : IsClosed (Aᶜ : Set B) := (isCompact_iff_compactSpace.2 hc).isClosed
      obtain h | h := isClopen_iff.1 (⟨h1, hA.isOpen_compl⟩ : IsClopen (Aᶜ : Set B))
      · exact hne.ne_empty h
      · obtain ⟨a, ha⟩ := hAne
        exact (h.symm.subset (mem_univ a)) ha
    exact ModuleCat.subsingleton_of_isZero
      (isZero_singularHomology_of_noncompactSpace (E := EuclideanSpace ℝ (Fin n)) intModule hn hqn)

/-! ### The dual class of a point -/

section DualClass

variable [CompactSpace A]

include hB hAs in
omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] in
/-- **The dual class of a point generates `Ȟᵏ(A; ℤ)` modulo the restrictions from `B`**, and the
quotient is infinite cyclic. For `k = 0`, where `A` consists of two points, the restrictions are the
constants. -/
theorem dualClass_generates (hkn : k < n) (a : A) :
    (∀ x : cohomology PUnit.{1} A ∅ intModule k, ∃ (m : ℤ) (y : cohomology PUnit.{1} B ∅
      intModule k), x = m • dualClass oA finrank_euclideanSpace_fin a +
        cohomologyRestriction A intModule k y) ∧
    ∀ (m : ℤ) (y : cohomology PUnit.{1} B ∅ intModule k),
      m • dualClass oA finrank_euclideanSpace_fin a = cohomologyRestriction A intModule k y →
        m = 0 := by
  have hA : IsClosed A := (isCompact_iff_compactSpace.2 ‹_›).isClosed
  have ht := bijective_topDuality oA (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k))
  obtain rfl | hk := eq_or_ne k 0
  · -- `A` consists of two points
    classical
    have := discreteTopology_of_chartedSpace_zero A
    have : Finite A := finite_of_compact_of_discrete
    have := Fintype.ofFinite A
    obtain ⟨φ⟩ := exists_equiv_of_sphere hAs 0
    choose ε hε using fun a => isUnit_valueAt_dualClass oA a
    let V : cohomology PUnit.{1} A ∅ intModule 0 →+ (A → ℤ) :=
      { toFun := fun x b => valueAt b x
        map_zero' := funext fun b => map_zero _
        map_add' := fun x y => funext fun b => map_add _ _ _ }
    have hV0 : ∀ x : cohomology PUnit.{1} A ∅ intModule 0, (∀ b, valueAt b x = 0) → x = 0 :=
      fun x hx => by
        obtain ⟨m, hm, hv⟩ := exists_eq_sum_dualClass oA x
        refine ht.1 ?_
        rw [hm, map_zero]
        refine Finset.sum_eq_zero fun b _ => ?_
        have h1 : m b = 0 := by
          have h2 := hv b
          rw [hx b, ← hε b] at h2
          exact ((mul_eq_zero.1 h2.symm).resolve_right (ε b).ne_zero)
        rw [h1, zero_zsmul]
    have hV : Bijective V := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => hV0 x fun b => congrFun hx b,
        fun w => ⟨∑ b, (w b * ε b) • dualClass oA finrank_euclideanSpace_fin b, ?_⟩⟩
      funext b
      change valueAt b _ = _
      rw [map_sum, Finset.sum_eq_single b, map_zsmul, smul_eq_mul, ← hε b, mul_assoc,
        ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
      · intro c _ hc
        rw [map_zsmul, valueAt_dualClass_of_ne oA hc.symm, smul_zero]
      · exact fun h => (h (Finset.mem_univ b)).elim
    have hcard : Fintype.card A = 2 := by
      let Φ : (Fin 2 → ℤ) ≃ₗ[ℤ] (A → ℤ) :=
        ((φ.symm.toAddEquiv.trans (AddEquiv.ofBijective V hV))).toIntLinearEquiv
      have h := Φ.finrank_eq
      rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at h
      exact h.symm
    obtain ⟨b, hba⟩ : ∃ b, b ≠ a := Fintype.exists_ne_of_one_lt_card (by lia) a
    have hAab : ∀ c : A, c = a ∨ c = b := fun c => by
      by_contra h
      have h3 : ({a, b, c} : Finset A).card = 3 := by
        rw [Finset.card_eq_three]
        exact ⟨a, b, c, hba.symm, fun h' => h (.inl h'.symm), fun h' => h (.inr h'.symm), rfl⟩
      have := Finset.card_le_univ ({a, b, c} : Finset A)
      lia
    obtain ⟨v, hv⟩ := exists_valueAt_eq_one B
    have hr (c : A) (y : cohomology PUnit.{1} B ∅ intModule 0) :
        valueAt c (cohomologyRestriction A intModule 0 y) = valueAt (c : B) y :=
      valueAt_map continuous_subtype_val c y
    refine ⟨fun x => ⟨(valueAt a x - valueAt b x) * ε a, valueAt b x • v, ?_⟩, fun m y h => ?_⟩
    · rw [← sub_eq_zero]
      refine hV0 _ fun c => ?_
      rw [map_sub, map_add, map_zsmul, map_zsmul, map_zsmul, hr, hv]
      obtain rfl | rfl := hAab c
      · rw [← hε c, smul_eq_mul, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
          smul_eq_mul]
        ring
      · rw [valueAt_dualClass_of_ne oA hba, smul_zero, smul_eq_mul]
        ring
    · have h1 := congrArg (valueAt b) h
      have h2 := congrArg (valueAt a) h
      rw [hr, map_zsmul, valueAt_dualClass_of_ne oA hba, smul_zero] at h1
      rw [hr, valueAt_eq (a : B) (b : B), ← h1, map_zsmul, smul_eq_mul, ← hε a] at h2
      exact (mul_eq_zero.1 h2).resolve_right (ε a).ne_zero
  · have := pathConnectedSpace_of_sphere hA oA hAs hk
    have := hB k hk hkn
    refine ⟨fun x => ?_, fun m y h => ?_⟩
    · obtain ⟨m, hx⟩ := exists_eq_zsmul_pointClass a
        (topDuality oA finrank_euclideanSpace_fin x)
      refine ⟨m, 0, ht.1 ?_⟩
      rw [map_zero, add_zero, hx, map_zsmul, topDuality_dualClass]
    · rw [Subsingleton.elim y 0, map_zero] at h
      refine eq_zero_of_zsmul_pointClass_eq_zero a ?_
      rw [← topDuality_dualClass oA finrank_euclideanSpace_fin a, ← map_zsmul, h, map_zero]

end DualClass

/-! ### The linking sphere -/

section Link

variable {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K]
  {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]

/-- The linking sphere is a deformation retract of the pairs `(v, w)` with `w ≠ 0`. -/
def linkEquiv (K E₁ : Type) [NormedDivisionRing K] [NormedAlgebra ℝ K] [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] :
    ContinuousMap.HomotopyEquiv (ESphere K) {p : E₁ × ESpace K // p.2 ≠ 0} where
  toFun := ⟨fun z => ⟨(0, z), ne_zero_of_mem_unit_sphere z⟩, by fun_prop⟩
  invFun := radial E₁
  left_inv := by
    convert ContinuousMap.Homotopic.refl (ContinuousMap.id (ESphere K)) using 1
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    change ‖(z : ESpace K)‖⁻¹ • (z : ESpace K) = z
    rw [norm_eq_of_mem_sphere, inv_one, one_smul]
  right_inv := homotopic_link_radial.symm

include oB hB hA hAs oA in
omit [StarRing K] [UnitaryScalars K] in
/-- **The linking sphere in degree `d`**: the homomorphism `H_d(S^d; ℤ) → H_d(B - A; ℤ)` is
bijective. -/
theorem bijective_linkMap {d : ℕ} (hd : d ≠ 0) (hkd : k + d + 1 = n)
    {e : C(E₁ × ESpace K, B)} (heo : IsOpenEmbedding e) (he : ∀ p, e p ∈ A ↔ p.2 = 0) :
    Bijective (singularHomologyMap intModule d
      (TopCat.ofHom (linkMap e he : C(ESphere K, complOpens hA)))) := by
  have := isCompact_iff_compactSpace.1 hA.isCompact
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hk : finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have h : k + 1 + d = n := by lia
  let a : A := ⟨e (0, 0), (he _).2 rfl⟩
  have hK : IsClosed (range e)ᶜ := heo.isOpen_range.isClosed_compl
  have hKA := hK.preimage (continuous_subtype_val (p := (· ∈ A)))
  -- the trace of `A` in the chart is path connected
  have hP : PathConnectedSpace ↥(complOpens hKA) := by
    let f : E₁ → complOpens hKA := fun x =>
      ⟨⟨e (x, 0), (he _).2 rfl⟩, fun hx => hx (mem_range_self _)⟩
    have hf : Continuous f := by fun_prop
    refine Surjective.pathConnectedSpace (f := f) ?_ hf
    rintro ⟨⟨x, hx⟩, hxK⟩
    obtain ⟨⟨u, w⟩, rfl⟩ := not_not.1 hxK
    obtain rfl : w = 0 := (he _).1 hx
    exact ⟨u, rfl⟩
  obtain ⟨y, hy, hgen⟩ := exists_restrictMap_eq_dualClass oA hk hKA (a := a)
    (fun hx => hx (mem_range_self _))
  -- the chart is contractible
  have h₀ : Subsingleton (singularHomology intModule d (TopCat.of (complOpens hK))) := by
    let φ : (E₁ × ESpace K) ≃ₜ complOpens hK :=
      heo.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr (compl_compl _).symm)
    have : ContractibleSpace (complOpens hK) := φ.contractibleSpace_iff.1 inferInstance
    exact ModuleCat.subsingleton_of_isZero
      (isZero_singularHomologyFunctor_of_contractibleSpace _ (TopCat.of (complOpens hK)) hd)
  have hs := surjective_localDuality oB hn intModule hA hK k d h h₀
  -- the sphere in the chart
  let f : {p : E₁ × ESpace K // p.2 ≠ 0} → complOpens (hA.union hK) := fun p =>
    ⟨e p, fun hp => hp.elim (fun hx => p.2 ((he _).1 hx)) fun hx => hx (mem_range_self _)⟩
  have hf : IsOpenEmbedding f := by
    refine .of_comp _ (hA.union hK).isOpen_compl.isOpenEmbedding_subtypeVal ?_
    exact heo.comp (isOpen_ne_fun continuous_snd continuous_const).isOpenEmbedding_subtypeVal
  have hfs : Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨p, rfl⟩ := not_not.1 fun h => hx (Or.inr h)
    exact ⟨⟨p, fun hw => hx (Or.inl ((he _).2 hw))⟩, rfl⟩
  let φ : {p : E₁ × ESpace K // p.2 ≠ 0} ≃ₜ complOpens (hA.union hK) :=
    hf.isEmbedding.toHomeomorphOfSurjective hfs
  let c : C(ESphere K, complOpens (hA.union hK)) := (φ : C(_, _)).comp (linkEquiv K E₁).toFun
  have hc : Bijective (singularHomologyMap intModule d (TopCat.ofHom c)) :=
    ((linkEquiv K E₁).trans φ.toHomotopyEquiv).bijective_singularHomologyMap ℤ d
  obtain ⟨g, hg⟩ := hc.2 (localDuality oB hn intModule hA hK k d h y)
  have hg' : ∀ z : singularHomology intModule d (TopCat.of (ESphere K)), ∃ m : ℤ, z = m • g :=
    fun z => by
      obtain ⟨x, hx⟩ := hs (singularHomologyMap intModule d (TopCat.ofHom c) z)
      obtain ⟨m, rfl⟩ := hgen x
      refine ⟨m, hc.1 ?_⟩
      rw [← hx, map_zsmul, map_zsmul, hg]
  have hm : alexanderDuality oB hn intModule hA k d h (dualClass oA hk a) =
      singularHomologyMap intModule d
        (TopCat.ofHom (linkMap e he : C(ESphere K, complOpens hA))) g := by
    rw [← hy]
    refine (alexanderDuality_restrictMap oB hn intModule hA hK k d h y).trans ?_
    rw [← hg]
    refine apply_eq_of_eq_comp ?_ g
    rw [← Functor.map_comp]
    exact congrArg (singularHomologyMap intModule d)
      (TopCat.hom_ext (ContinuousMap.ext fun z => Subtype.ext rfl))
  obtain ⟨hD, hD'⟩ := dualClass_generates hB oA hAs (by lia) a
  have hex := exact_alexanderDuality oB hn intModule hA k d h
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun w => ?_⟩
  · obtain ⟨m, rfl⟩ := hg' z
    rw [map_zsmul, ← hm, ← map_zsmul] at hz
    obtain ⟨v, hv⟩ := (hex _).1 hz
    rw [hD' m v hv.symm, zero_zsmul]
  · obtain ⟨x, rfl⟩ := surjective_alexanderDuality oB hn intModule hA k d h
      (hB _ (by lia) (by lia)) w
    obtain ⟨m, v, rfl⟩ := hD x
    refine ⟨m • g, ?_⟩
    rw [map_zsmul, ← hm, map_add, map_zsmul, (hex _).2 ⟨v, rfl⟩, add_zero]

variable (K) in
/-- The homology of the sphere `S(ℝ ⊕ K)` vanishes in the degrees different from `0` and `dim K`. -/
theorem subsingleton_homology_eSphere {q : ℕ} (hq : q ≠ 0)
    (hqd : q ≠ finrank ℝ K) :
    Subsingleton (singularHomology intModule q (TopCat.of (ESphere K))) := by
  have := Module.finite_of_finrank_pos (finrank_pos : 0 < finrank ℝ K)
  let L : ESpace K ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ K + 1)) :=
    .ofFinrankEq (by rw [finrank_eSpace, finrank_euclideanSpace_fin])
  have h := (unitSphereHomeomorph L).toHomotopyEquiv.bijective_singularHomologyMap ℤ q
  have h2 : Subsingleton (singularHomology intModule q
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ K + 1))) 1))) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
    exact ModuleCat.subsingleton_of_isZero
      ((isZero_reducedSingularHomologyFunctor_sphere_of_ne intModule finrank_euclideanSpace_fin
        hqd).of_iso ((reducedSingularHomologySuccIso intModule q).app _).symm)
  exact ⟨fun x y => h.1 (h2.elim _ _)⟩

include oB hB hA hAs oA in
/-- **The linking sphere is an integral homology equivalence** `S^d → B - A`, `d = dim K`, for a
closed oriented `k`-manifold `A` that is an integral homology sphere, in a path connected compact
oriented `(k + d + 1)`-manifold `B` with the cohomology of a sphere. -/
theorem intHomologyEquivalence_linkMap (hkd : k + finrank ℝ K + 1 = n)
    {e : C(E₁ × ESpace K, B)} (heo : IsOpenEmbedding e) (he : ∀ p, e p ∈ A ↔ p.2 = 0) :
    IntHomologyEquivalence (linkMap e he) := by
  have hd : finrank ℝ K ≠ 0 := finrank_pos.ne'
  have hS := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (one_lt_rank_eSpace K) 0 zero_le_one)
  obtain ⟨z⟩ : Nonempty (ESphere K) := inferInstance
  have hne : (Aᶜ : Set B).Nonempty := ⟨_, (linkMap e he z).2⟩
  have := pathConnectedSpace_complOpens oB hA oA (by lia) hne
  intro q
  obtain rfl | hq := eq_or_ne q 0
  · exact bijective_singularHomologyMap_zero (Z := complOpens hA) (linkMap e he)
  obtain rfl | hqd := eq_or_ne q (finrank ℝ K)
  · exact bijective_linkMap oB hB hA oA hAs hd hkd heo he
  have h1 := subsingleton_homology_compl oB hB hA oA hAs hd hkd hne
    ⟨e (0, 0), (he _).2 rfl⟩ hq hqd
  have h2 := subsingleton_homology_eSphere K hq hqd
  exact ⟨fun x y _ => h2.elim x y, fun y => ⟨0, h1.elim _ _⟩⟩

end Link

end Complement

end UnitaryKnot

end TopComb
