module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.Slab
public import TopComb.TransformationGroups.HomotopySphereInvolutions.SumTopology
public import TopComb.TransformationGroups.InfiniteSphereJoinAction
public import TopComb.TransformationGroups.InvolutionCylinder

/-!
# Fixed sets of involutions of homotopy spheres

The statements of `TopComb.TransformationGroups.SphereInvolutions.FixedCylinder` and of the last
part of `TopComb.TransformationGroups.SphereInvolutions.Charts` on involutions of `Sⁿ` and of
`Sⁿ × ℝ`, for closed manifolds `M` with the mod `2` cohomology of `Sⁿ`.

* `TopComb.SmoothInvolution.isModCohomologySphere_fixed`: the fixed set is a mod `2` cohomology
  sphere; for `M = Sⁿ` this is `TopComb.SphereInvolution.isModCohomologySphere_fixed`;
* `TopComb.SmoothInvolution.isPreconnected_fixed`: it is connected, for `0 < k < n`;
* `TopComb.SmoothInvolution.Cylinder.isPreconnected_fixed`: the fixed set of a cylinder is
  connected; for `M = Sⁿ` this is `TopComb.SphereInvolution.Cylinder.isPreconnected_fixed`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb.SmoothInvolution

variable {n k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] {A B : SmoothInvolution n k M}

/-- The fixed set has dimension `k` near the points of an invariant chart. -/
theorem IsPositiveChart.isLocallyEuclideanAt (hk : k ≤ n) {e : Euc n → M}
    (h : A.IsPositiveChart e) (h0 : A (e 0) = e 0) :
    IsLocallyEuclideanAt (⟨e 0, h0⟩ : {x | A x = x}) k := by
  let W : Submodule ℝ (Euc n) := Submodule.span ℝ (range (stdFrame n k))
  have hW : finrank ℝ W = k := by
    rw [finrank_span_eq_card (linearIndependent_stdFrame hk), Fintype.card_fin]
  have hWe : (W : Set (Euc n)) = e ⁻¹' {x | A x = x} := by
    ext v
    change v ∈ W ↔ A (e v) = e v
    rw [mem_span_stdFrame_iff hk, ← h.apply_eq, h.injective.eq_iff]
  let φ : Euc k ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq (by simp [hW])
  have h1 := (h.isOpenEmbedding.restrictPreimage {x | A x = x}).comp
    (φ.toHomeomorph.trans (Homeomorph.setCongr hWe)).isOpenEmbedding
  exact ⟨_, h1, 0, Subtype.ext (congrArg e (congrArg Subtype.val (map_zero φ)))⟩

variable [T2Space M] [CompactSpace M]

/-- **The fixed set is a mod `2` cohomology sphere** of dimension `k`, if `k < n`. -/
theorem isModCohomologySphere_fixed (hM : Cech.IsModCohomologySphere 2 M n) (hk : k < n)
    (A : SmoothInvolution n k M) : Cech.IsModCohomologySphere 2 {x | A x = x} k := by
  let := involutionAction A A.involutive
  have hfix := fixedPoints_involutionAction A.involutive
  have : ContinuousConstSMul ℤˣ M := ⟨fun g => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact continuous_id.congr fun x => (one_smul _ x).symm
    · exact A.contMDiff.continuous.congr fun x => (involutionAction_neg_one A.involutive x).symm⟩
  have : CompactSpace {x | A x = x} := isCompact_iff_compactSpace.1
    (isClosed_eq A.contMDiff.continuous continuous_id).isCompact
  have hloc : ∀ z : {x | A x = x}, IsLocallyEuclideanAt z k := fun z => by
    obtain ⟨e, he, h0⟩ := exists_isPositiveChart hk A z.2
    have h1 : A (e 0) = e 0 := by rw [h0]; exact z.2
    have h2 := he.isLocallyEuclideanAt hk.le h1
    rwa [show (⟨e 0, h1⟩ : {x | A x = x}) = z from Subtype.ext h0] at h2
  obtain ⟨x, hx⟩ := A.exists_apply_eq
  rcases Cech.fixed_isModCohomologySphere (p := 2) (G := ℤˣ)
    (IsPGroup.of_card (n := 1) (by simp)) Cech.finitistic_of_compactSpace hM with
    ⟨h, -⟩ | ⟨r, -, h, -⟩
  · rw [hfix] at h
    exact h.elim ⟨x, hx⟩
  · rw [hfix] at h
    exact Cech.IsModCohomologySphere.eq_of_isLocallyEuclideanAt (fun z => ⟨k, hloc z⟩)
      (hloc ⟨x, hx⟩) h ▸ h

/-- **The fixed set is connected** if its dimension `k` satisfies `0 < k < n`. -/
theorem isPreconnected_fixed (hM : Cech.IsModCohomologySphere 2 M n) (hk0 : k ≠ 0)
    (hk : k < n) (A : SmoothInvolution n k M) : IsPreconnected {x | A x = x} :=
  isPreconnected_iff_preconnectedSpace.2
    ((A.isModCohomologySphere_fixed hM hk).preconnectedSpace hk0)

omit [T2Space M] [CompactSpace M] in
/-- **Restriction of a cylinder to a slab** that contains the region between the product ends. -/
theorem Cylinder.exists_slab (K : Cylinder A B) : ∃ (a c : ℝ)
    (J : M × Icc (0 : ℝ) 1 → M × Icc (0 : ℝ) 1), 0 < c ∧ a < K.lo ∧ K.hi < a + c ∧
      ContMDiff (modelC n) (modelC n) ∞ J ∧ Function.Involutive J ∧
      (∀ z, cylSlab a c (J z) = K (cylSlab a c z)) ∧ (∀ x, J (x, 0) = (A x, 0)) ∧
      ∀ x, J (x, 1) = (B x, 1) := by
  set a := min K.lo K.hi - 1 with ha
  set b := max K.lo K.hi + 1 with hb
  have ha' : a < K.lo := by linarith [min_le_left K.lo K.hi]
  have hb' : K.hi < b := by linarith [le_max_right K.lo K.hi]
  have hab : 0 < b - a := by linarith [min_le_left K.lo K.hi, le_max_left K.lo K.hi]
  set c := b - a
  have hc : a + c = b := add_sub_cancel a b
  have hslab : ∀ z : M × Icc (0 : ℝ) 1, (cylSlab a c z).2 ∈ Icc a b := fun z => by
    have h1 := mul_nonneg hab.le z.2.2.1
    have h2 := mul_le_mul_of_nonneg_left z.2.2.2 hab.le
    exact ⟨le_add_of_nonneg_right h1, by change a + c * z.2 ≤ b; linarith⟩
  have hK : ∀ z : M × ℝ, z.2 ∈ Icc a b → (K z).2 ∈ Icc a b := fun z hz => by
    refine ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
    · have h1 := congrArg Prod.snd ((K.involutive z).symm.trans
        (K.eq_lo (K z).1 (K z).2 (h.trans ha').le))
      exact h.not_ge (h1 ▸ hz.1)
    · have h1 := congrArg Prod.snd ((K.involutive z).symm.trans
        (K.eq_hi (K z).1 (K z).2 (hb'.trans h).le))
      exact h.not_ge (h1 ▸ hz.2)
  let J : M × Icc (0 : ℝ) 1 → M × Icc (0 : ℝ) 1 := fun z =>
    ((K (cylSlab a c z)).1, ⟨((K (cylSlab a c z)).2 - a) / c, by
      have h1 := hK _ (hslab z)
      exact ⟨div_nonneg (by linarith [h1.1]) hab.le,
        (div_le_one hab).2 (sub_le_sub_right h1.2 a)⟩⟩)
  have hJK : ∀ z, cylSlab a c (J z) = K (cylSlab a c z) := fun z => Prod.ext rfl (by
    change a + c * (((K (cylSlab a c z)).2 - a) / c) = _
    rw [mul_div_cancel₀ _ hab.ne']
    ring)
  have hinj := injective_slab (M := M) (a := a) hab
  have hKs := K.contMDiff.comp (contMDiff_slab (n := n) (a := a) (c := c))
  have hJs : ContMDiff (modelC n) (modelC n) ∞ J :=
    (contMDiff_fst.comp hKs).prodMk (contMDiff_Icc_of_coe
      (((contMDiff_snd.comp hKs).sub contMDiff_const).div_const c))
  have hi : Function.Involutive J := fun z => hinj (by rw [hJK, hJK, K.involutive])
  exact ⟨a, c, J, hab, ha', hc ▸ hb', hJs, hi, hJK,
    fun x => hinj (by rw [hJK, slab_zero, slab_zero, K.eq_lo x a ha'.le]),
    fun x => hinj (by rw [hJK, slab_one, slab_one, hc, K.eq_hi x b hb'.le])⟩

/-- **The fixed set of an involution of `M × [0, 1]` with ends `A` and `B` is connected.** -/
theorem isPreconnected_fixed_of_ends (hM : Cech.IsModCohomologySphere 2 M n) (hk0 : k ≠ 0)
    (hk : k < n) {J : M × Icc (0 : ℝ) 1 → M × Icc (0 : ℝ) 1}
    (hJ : ContMDiff (modelC n) (modelC n) ∞ J)
    (hi : Function.Involutive J) (h₀ : ∀ x, J (x, 0) = (A x, 0))
    (h₁ : ∀ x, J (x, 1) = (B x, 1)) : IsPreconnected {z | J z = z} := by
  obtain ⟨x, hx⟩ := A.exists_apply_eq
  have hF : CompactSpace {z | J z = z} := isCompact_iff_compactSpace.1
    (isClosed_eq hJ.continuous continuous_id).isCompact
  have := ChartedSpace.secondCountable_of_sigmaCompact (Euc n) M
  rcases involution_cylinder_isManifoldWithBoundary (cylinderFunctional_ne_zero n)
    (range_modelWithCorners_cylinder n) (hJ.of_le (by simp)) hi (A := {z | z.2 = 0})
    (B := {z | z.2 = 1}) (isClosed_eq continuous_snd continuous_const)
    (isClosed_eq continuous_snd continuous_const)
    (disjoint_left.2 fun z (hz : z.2 = 0) hz' => zero_ne_one (hz.symm.trans hz'))
    (by
      rw [boundary_product]
      ext z
      exact and_iff_right (mem_univ z.1)) (by
      rintro ⟨x, t⟩ (rfl : t = 0)
      exact congrArg Prod.snd (h₀ x)) (by
      rintro ⟨x, t⟩ (rfl : t = 1)
      exact congrArg Prod.snd (h₁ x)) (Cech.subsingleton_cohomology_prod_unitInterval _ 0)
    (Cech.subsingleton_cohomology_prod_unitInterval _ 1)
    (hM.of_homeomorph (Cech.levelHomeomorph _ 0)) with h | ⟨-, -, -, h, -⟩
  · exact h.elim ⟨(x, 0), (h₀ x).trans (by rw [hx])⟩
  have hcl : IsClosed {z : {z | J z = z} | z.1.2 = 0} :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  let e : {x | A x = x} ≃ₜ {z : {z | J z = z} | z.1.2 = 0} :=
    { toFun := fun x => ⟨⟨(x.1, 0), (h₀ _).trans (congrArg (·, 0) x.2)⟩, rfl⟩
      invFun := fun z => ⟨z.1.1.1, by
        have h2 : z.1.1 = (z.1.1.1, 0) := Prod.ext rfl z.2
        have h3 := z.1.2
        rw [mem_ofPred_eq, h2, h₀] at h3
        exact congrArg Prod.fst h3⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl z.2.symm))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h2 := (A.isModCohomologySphere_fixed hM hk).of_homeomorph e
  have h3 : Cech.IsModCohomologySphere 2 {z | J z = z} k := fun i => (h2 i).symm ▸
    congrArg Cardinal.toENat (LinearEquiv.ofBijective _
      (Cech.bijective_cohomologyRestriction_of_subsingleton _ hcl h i)).rank_eq
  exact isPreconnected_iff_preconnectedSpace.2 (h3.preconnectedSpace hk0)

/-- **The fixed set of a cylinder is connected.** -/
theorem Cylinder.isPreconnected_fixed (hM : Cech.IsModCohomologySphere 2 M n) (hk0 : k ≠ 0)
    (hk : k < n) (K : Cylinder A B) : IsPreconnected {z | K z = z} := by
  obtain ⟨a, c, J, hc, ha, hb, hJs, hi, hJK, hJ₀, hJ₁⟩ := K.exists_slab
  obtain ⟨x, hx⟩ := A.exists_apply_eq
  obtain ⟨y, hy⟩ := B.exists_apply_eq
  have h := (isPreconnected_fixed_of_ends hM hk0 hk hJs hi hJ₀ hJ₁).image (cylSlab a c)
    (contMDiff_slab (n := n)).continuous.continuousOn
  have hA := (A.isPreconnected_fixed hM hk0 hk).prod (isPreconnected_Iic (a := a))
  have hB := (B.isPreconnected_fixed hM hk0 hk).prod (isPreconnected_Ici (a := a + c))
  have h1 := hA.union (x, a) (mk_mem_prod hx self_mem_Iic)
    (⟨(x, 0), (hJ₀ x).trans (by rw [hx]), slab_zero x⟩ : (x, a) ∈ cylSlab a c '' _) h
  have h2 := h1.union (y, a + c) (Or.inr (⟨(y, 1), (hJ₁ y).trans (by rw [hy]), slab_one y⟩ :
    (y, a + c) ∈ cylSlab a c '' _)) (mk_mem_prod hy self_mem_Ici) hB
  convert h2 using 1
  ext ⟨z, s⟩
  refine ⟨fun hz => ?_, ?_⟩
  · rcases le_total s a with hs | hs
    · exact Or.inl (Or.inl ⟨congrArg Prod.fst ((K.eq_lo z s (hs.trans ha.le)).symm.trans hz), hs⟩)
    rcases le_total (a + c) s with hs' | hs'
    · exact Or.inr ⟨congrArg Prod.fst ((K.eq_hi z s (hb.le.trans hs')).symm.trans hz), hs'⟩
    have h3 : cylSlab a c (z, ⟨(s - a) / c, div_nonneg (sub_nonneg.2 hs) hc.le,
        (div_le_one hc).2 (sub_le_iff_le_add'.2 hs')⟩) = (z, s) := Prod.ext rfl (by
      change a + c * ((s - a) / c) = s
      rw [mul_div_cancel₀ _ hc.ne', add_sub_cancel])
    refine Or.inl (Or.inr ⟨_, injective_slab hc (a := a) ?_, h3⟩)
    rw [hJK, h3]
    exact hz
  · rintro ((⟨h3, h4⟩ | ⟨w, hw, h3⟩) | ⟨h3, h4⟩)
    · exact (K.eq_lo z s (le_trans h4 ha.le)).trans (congrArg (·, s) h3)
    · rw [← h3]
      exact (hJK w).symm.trans (congrArg _ hw)
    · exact (K.eq_hi z s (hb.le.trans h4)).trans (congrArg (·, s) h3)

end TopComb.SmoothInvolution

namespace TopComb

variable {n k : ℕ}

/-- A homotopy sphere is a mod `2` cohomology sphere. -/
theorem isModCohomologySphere_of_homotopySphere {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] (h : Nonempty (ContinuousMap.HomotopyEquiv M (USph n))) :
    Cech.IsModCohomologySphere 2 M n := by
  obtain ⟨e⟩ := h
  exact (Cech.IsIntCohomologySphere.of_homotopyEquiv e
    (Cech.isIntCohomologySphere_euclideanSphere n)).isModCohomologySphere 2

namespace HomotopySphereInvolution

variable (A : HomotopySphereInvolution n k)

theorem isModCohomologySphere : Cech.IsModCohomologySphere 2 A.Carrier n :=
  isModCohomologySphere_of_homotopySphere A.nonempty_homotopyEquiv

/-- **The fixed set of an involution of a homotopy sphere is connected**, for `0 < k < n`. -/
theorem isPreconnected_fixed (hk0 : k ≠ 0) (hk : k < n) :
    IsPreconnected {x | A.involution x = x} :=
  A.involution.isPreconnected_fixed A.isModCohomologySphere hk0 hk

theorem preconnectedSpace (hn : n ≠ 0) : PreconnectedSpace A.Carrier :=
  A.isModCohomologySphere.preconnectedSpace hn

end HomotopySphereInvolution

end TopComb
