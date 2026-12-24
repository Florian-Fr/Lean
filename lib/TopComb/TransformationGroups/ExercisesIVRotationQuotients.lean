module

public import TopComb.TransformationGroups.ExercisesIVRotationSubgroups
public import TopComb.TransformationGroups.StrataEstimates
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Homogeneous spaces of the rotation group

The rotation group `SO(3)` acts transitively on the unit sphere of `ℝ³`, with isotropy group `SO(2)`
at the last basis vector, and on the projective plane, with isotropy group `O(2)`. Hence
`SO(3)/SO(2) ≈ S²` and `SO(3)/O(2) ≈ ℝP²`, and `dim SO(3) = 3`. This is used in Chapter IV of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), for instance
in Exercise IV.8 (p. 222).

* `nonempty_quotient_axisRotations_homeomorph`: `SO(3)/SO(2) ≈ S²`;
* `nonempty_quotient_axisSymmetries_homeomorph`: `SO(3)/O(2) ≈ ℝP²`;
* `coveringDim_quotient_axisRotations`, `coveringDim_quotient_axisSymmetries`,
  `coveringDim_SO3_quotient_bot`: the dimensions `2`, `2` and `3`;
* `finite_of_coveringDim_quotient_eq_three`: a closed subgroup `H` with `dim SO(3)/H = 3` is
  finite;
* `finite_or_conj_of_isClosed`: a closed subgroup is finite, or `SO(3)`, or conjugate to `SO(2)` or
  to `O(2)`.
-/

@[expose] public section

noncomputable section

open Matrix MulAction Real Set Topology Module
open scoped Pointwise ContDiff Manifold

namespace TopComb.RotationGroup

/-- The point `A e₃` of the unit sphere. -/
def poleMap (A : SO3) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 :=
  ⟨WithLp.toLp 2 (A.1 *ᵥ e₃), by
    have h : (A.1 *ᵥ e₃) ⬝ᵥ (A.1 *ᵥ e₃) = 1 := by
      rw [dotProduct_mulVec_mulVec, e₃_dotProduct_self]
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one]
    simpa [dotProduct, sq] using h⟩

lemma poleMap_eq_iff {A B : SO3} : poleMap A = poleMap B ↔ A.1 *ᵥ e₃ = B.1 *ᵥ e₃ :=
  ⟨fun h => congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 =>
    WithLp.ofLp v.1) h, fun h => Subtype.ext (congrArg (WithLp.toLp 2) h)⟩

lemma poleMap_eq_neg_iff {A B : SO3} : poleMap A = -poleMap B ↔ A.1 *ᵥ e₃ = -(B.1 *ᵥ e₃) :=
  ⟨fun h => congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 =>
    WithLp.ofLp v.1) h, fun h => Subtype.ext (congrArg (WithLp.toLp 2) h)⟩

lemma continuous_poleMap : Continuous poleMap :=
  ((PiLp.continuous_toLp 2 _).comp (continuous_mulVec e₃)).subtype_mk _

lemma surjective_poleMap : Function.Surjective poleMap := fun v => by
  have hv : WithLp.ofLp v.1 ⬝ᵥ WithLp.ofLp v.1 = 1 := by
    have h := mem_sphere_zero_iff_norm.1 v.2
    rw [EuclideanSpace.norm_eq, sqrt_eq_one] at h
    simpa [dotProduct, sq] using h
  obtain ⟨g, hg⟩ := exists_mulVec_eq_e₃ hv
  refine ⟨g⁻¹, Subtype.ext ?_⟩
  change WithLp.toLp 2 (g⁻¹.1 *ᵥ e₃) = v.1
  rw [inv_mulVec_eq_iff.2 hg.symm]

lemma inv_mul_mem_axisRotations_iff {A B : SO3} :
    A⁻¹ * B ∈ axisRotations ↔ A.1 *ᵥ e₃ = B.1 *ᵥ e₃ := by
  rw [mem_axisRotations, mul_mulVec, inv_mulVec_eq_iff, eq_comm]

lemma inv_mul_mem_axisSymmetries_iff {A B : SO3} :
    A⁻¹ * B ∈ axisSymmetries ↔ A.1 *ᵥ e₃ = B.1 *ᵥ e₃ ∨ A.1 *ᵥ e₃ = -(B.1 *ᵥ e₃) := by
  rw [mem_axisSymmetries, mul_mulVec, inv_mulVec_eq_iff, inv_mulVec_eq_iff, mulVec_neg,
    eq_comm (b := A.1 *ᵥ e₃), eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, add_comm]

/-- **The sphere `S² = SO(3)/SO(2)`.** -/
theorem nonempty_quotient_axisRotations_homeomorph :
    Nonempty (SO3 ⧸ axisRotations ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) := by
  let f : SO3 ⧸ axisRotations → Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 :=
    Quotient.lift poleMap fun A B h => poleMap_eq_iff.2
      (inv_mul_mem_axisRotations_iff.1 (QuotientGroup.leftRel_apply.1 h))
  have hf : Continuous f := continuous_poleMap.quotient_lift _
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨?_, fun v => ?_⟩)⟩
  · intro p q h
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective q
    exact QuotientGroup.eq.2 (inv_mul_mem_axisRotations_iff.2 (poleMap_eq_iff.1 h))
  · obtain ⟨A, rfl⟩ := surjective_poleMap v
    exact ⟨(A : SO3 ⧸ axisRotations), rfl⟩

/-- **The projective plane `ℝP² = SO(3)/O(2)`.** -/
theorem nonempty_quotient_axisSymmetries_homeomorph :
    Nonempty (SO3 ⧸ axisSymmetries ≃ₜ TauCeti.RealProjectiveSpace 2) := by
  have hiff : ∀ A B : SO3, TauCeti.RealProjectiveSpace.mk 2 (poleMap A) =
      TauCeti.RealProjectiveSpace.mk 2 (poleMap B) ↔ A⁻¹ * B ∈ axisSymmetries := fun A B => by
    rw [TauCeti.RealProjectiveSpace.mk_eq_mk_iff, inv_mul_mem_axisSymmetries_iff, poleMap_eq_iff,
      poleMap_eq_neg_iff]
  let f : SO3 ⧸ axisSymmetries → TauCeti.RealProjectiveSpace 2 :=
    Quotient.lift (fun A => TauCeti.RealProjectiveSpace.mk 2 (poleMap A)) fun A B h =>
      (hiff A B).2 (QuotientGroup.leftRel_apply.1 h)
  have hf : Continuous f := Continuous.quotient_lift
    ((TauCeti.RealProjectiveSpace.continuous_mk 2).comp continuous_poleMap) _
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨?_, fun v => ?_⟩)⟩
  · intro p q h
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective q
    exact QuotientGroup.eq.2 ((hiff A B).1 h)
  · obtain ⟨w, rfl⟩ := TauCeti.RealProjectiveSpace.mk_surjective 2 v
    obtain ⟨A, rfl⟩ := surjective_poleMap w
    exact ⟨(A : SO3 ⧸ axisSymmetries), rfl⟩

/-! ### Dimensions -/

/-- `dim SO(3)/SO(2) = 2`. -/
theorem coveringDim_quotient_axisRotations : coveringDim (SO3 ⧸ axisRotations) = 2 := by
  obtain ⟨e⟩ := nonempty_quotient_axisRotations_homeomorph
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩
  rw [e.coveringDim_congr, coveringDim_eq_of_chartedSpace (E := EuclideanSpace ℝ (Fin 2)),
    finrank_euclideanSpace_fin]
  rfl

/-- The quotient of `O(2)` by `SO(2)` is finite. -/
lemma finite_axisSymmetries_quotient :
    Finite (axisSymmetries ⧸ axisRotations.subgroupOf axisSymmetries) := by
  let f : axisSymmetries ⧸ axisRotations.subgroupOf axisSymmetries →
      ({e₃, -e₃} : Set (Fin 3 → ℝ)) :=
    Quotient.lift (fun A => ⟨A.1.1 *ᵥ e₃, A.2⟩) fun A B h => Subtype.ext
      ((inv_mul_mem_axisRotations_iff (A := A.1) (B := B.1)).1 (QuotientGroup.leftRel_apply.1 h :
        A⁻¹ * B ∈ axisRotations.subgroupOf axisSymmetries))
  refine Finite.of_injective f fun p q h => ?_
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective q
  exact QuotientGroup.eq.2 (inv_mul_mem_axisRotations_iff.2 (congrArg Subtype.val h))

/-- `dim SO(3)/O(2) = 2`. -/
theorem coveringDim_quotient_axisSymmetries : coveringDim (SO3 ⧸ axisSymmetries) = 2 := by
  rw [← coveringDim_quotient_axisRotations, ← (finite_quotient_iff_coveringDim_eq
    isFiniteDimRealLieGroup_SO3 isClosed_axisRotations isClosed_axisSymmetries
    axisRotations_le_axisSymmetries).1.1 finite_axisSymmetries_quotient]

/-- `dim SO(3) = 3`. -/
theorem coveringDim_SO3_quotient_bot : coveringDim (SO3 ⧸ (⊥ : Subgroup SO3)) = 3 := by
  have hb : IsClosed ((⊥ : Subgroup SO3) : Set SO3) := isClosed_singleton
  rw [coveringDim_quotient_eq_add isFiniteDimRealLieGroup_SO3 hb isClosed_axisRotations bot_le,
    coveringDim_quotient_axisRotations]
  suffices h : coveringDim (axisRotations ⧸ (⊥ : Subgroup SO3).subgroupOf axisRotations) = 1 by
    rw [h]
    rfl
  -- the circle
  have hval : ∀ θ : ℝ, (rotation θ).1 0 0 = cos θ ∧ (rotation θ).1 1 0 = sin θ := fun θ => by
    simp [rotation]
  let g : axisRotations → ℂ := fun A => ⟨A.1.1 0 0, A.1.1 1 0⟩
  have hgθ : ∀ (θ : ℝ) (h : rotation θ ∈ axisRotations), g ⟨rotation θ, h⟩ = Circle.exp θ := by
    intro θ h
    rw [Circle.coe_exp, Complex.exp_mul_I]
    refine Complex.ext ?_ ?_
    · simp [g, (hval θ).1, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    · simp [g, (hval θ).2, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hmem : ∀ A : axisRotations, ∃ z : Circle, (z : ℂ) = g A := by
    rintro ⟨A, hA⟩
    obtain ⟨θ, rfl⟩ := mem_axisRotations_iff.1 hA
    exact ⟨_, (hgθ θ hA).symm⟩
  choose z hz using hmem
  have hzc : Continuous z := by
    have h1 : Continuous fun A : axisRotations => A.1.1 0 0 :=
      (continuous_subtype_val.comp continuous_subtype_val).matrix_elem 0 0
    have h2 : Continuous fun A : axisRotations => A.1.1 1 0 :=
      (continuous_subtype_val.comp continuous_subtype_val).matrix_elem 1 0
    have h3 : Continuous g := Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)
    exact continuous_induced_rng.2 (h3.congr fun A => (hz A).symm)
  have hzi : Function.Injective z := by
    rintro ⟨A, hA⟩ ⟨B, hB⟩ h
    have h1 : g ⟨A, hA⟩ = g ⟨B, hB⟩ := by rw [← hz, ← hz, h]
    obtain ⟨θ, rfl⟩ := mem_axisRotations_iff.1 hA
    obtain ⟨η, rfl⟩ := mem_axisRotations_iff.1 hB
    have h2 : cos θ = cos η := by
      have h2 := congrArg Complex.re h1
      exact (hval θ).1.symm.trans (h2.trans (hval η).1)
    have h3 : sin θ = sin η := by
      have h3 := congrArg Complex.im h1
      exact (hval θ).2.symm.trans (h3.trans (hval η).2)
    refine Subtype.ext (ext_mulVec fun v => ?_)
    change (rotation θ).1 *ᵥ v = (rotation η).1 *ᵥ v
    rw [rotation_mulVec, rotation_mulVec, h2, h3]
  have hzs : Function.Surjective z := fun w => by
    refine ⟨⟨rotation (Complex.arg w), rotation_mulVec_e₃ _⟩, Circle.ext ?_⟩
    rw [hz, hgθ _ (rotation_mulVec_e₃ _), Circle.exp_arg]
  have hker : ∀ A B : axisRotations,
      A⁻¹ * B ∈ (⊥ : Subgroup SO3).subgroupOf axisRotations ↔ A = B := fun A B => by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_bot, OneMemClass.coe_eq_one, inv_mul_eq_one]
  let f : axisRotations ⧸ (⊥ : Subgroup SO3).subgroupOf axisRotations → Circle :=
    Quotient.lift z fun A B h => congrArg z ((hker A B).1 (QuotientGroup.leftRel_apply.1 h))
  have hf : Continuous f := hzc.quotient_lift _
  have : CompactSpace axisRotations := isCompact_iff_compactSpace.1 isTorus_axisRotations.isCompact
  have hfb : Function.Bijective f := by
    refine ⟨fun p q h => ?_, fun w => ?_⟩
    · obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective q
      exact congrArg _ (hzi h)
    · obtain ⟨A, rfl⟩ := hzs w
      exact ⟨QuotientGroup.mk A, rfl⟩
  rw [(hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)).coveringDim_congr,
    coveringDim_eq_of_chartedSpace (E := EuclideanSpace ℝ (Fin 1)), finrank_euclideanSpace_fin]
  rfl

/-- **Principal orbits of dimension three have finite isotropy groups.** A closed subgroup `H` of
`SO(3)` with `dim SO(3)/H = 3` is finite. -/
theorem finite_of_coveringDim_quotient_eq_three {H : Subgroup SO3} (hH : IsClosed (H : Set SO3))
    (h : coveringDim (SO3 ⧸ H) = 3) : Finite H := by
  have h1 := (finite_quotient_iff_coveringDim_eq isFiniteDimRealLieGroup_SO3
    (K := ⊥) (L := H) isClosed_singleton hH bot_le).1.2 (by rw [h, coveringDim_SO3_quotient_bot])
  refine Finite.of_injective (fun a : H => (a : H ⧸ (⊥ : Subgroup SO3).subgroupOf H))
    fun a b hab => ?_
  have h2 := QuotientGroup.eq.1 hab
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_bot] at h2
  exact inv_mul_eq_one.1 (Subtype.ext h2)

/-- **The closed subgroups of the rotation group.** A closed subgroup of `SO(3)` is finite, or
conjugate to `SO(2)` or to `O(2)`, or equal to `SO(3)`. -/
theorem finite_or_conj_of_isClosed {K : Subgroup SO3} (hK : IsClosed (K : Set SO3)) :
    Finite K ∨ (∃ g : SO3, K.map (MulAut.conj g).toMonoidHom = axisRotations) ∨
      (∃ g : SO3, K.map (MulAut.conj g).toMonoidHom = axisSymmetries) ∨ K = ⊤ := by
  rcases finite_or_infinite K with h | h
  · exact Or.inl h
  right
  obtain ⟨g, hg⟩ := exists_conj_le_of_infinite hK (infinite_coe_iff.1 h)
  have h1 : axisRotations ≤ K.map (MulAut.conj g⁻¹).toMonoidHom := fun A hA =>
    ⟨g * A * g⁻¹, hg ⟨A, hA, rfl⟩, by
      change g⁻¹ * (g * A * g⁻¹) * g⁻¹⁻¹ = A
      group⟩
  rcases eq_axisRotations_or_eq_axisSymmetries_or_eq_top h1 with h2 | h2 | h2
  · exact Or.inl ⟨_, h2⟩
  · exact Or.inr (Or.inl ⟨_, h2⟩)
  · refine Or.inr (Or.inr (eq_top_iff.2 fun A _ => ?_))
    obtain ⟨B, hB, hBA⟩ := h2 ▸ Subgroup.mem_top (g⁻¹ * A * g)
    have h3 : g⁻¹ * B * g⁻¹⁻¹ = g⁻¹ * A * g := hBA
    rw [inv_inv, mul_left_inj, mul_right_inj] at h3
    exact h3 ▸ hB

end TopComb.RotationGroup
