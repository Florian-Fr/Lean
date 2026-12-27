module

public import TopComb.PseudosphereArrangements.Classification
public import TopComb.OrientedMatroid.Realizable
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Arrangements of linear hyperplanes and realizable oriented matroids

A family of vectors `v i ≠ 0` in `ℝ ^ (n + 1)` that span different lines gives an arrangement of
pseudospheres in the sphere of dimension `n`: the great spheres orthogonal to the vectors `v i`. The
arrangements of this kind are called *linear*. An arrangement of pseudospheres is *stretchable* if a
homeomorphism of the sphere carries it to a linear arrangement. This holds if and only if its
oriented matroid is realizable over the real numbers.

## Main definitions

* `linearArrangement v`: the arrangement of the great spheres orthogonal to the vectors `v i`.
* `PseudosphereArrangement.IsLinear`, `PseudosphereArrangement.IsStretchable`.

## Main results

* `isArrangement_linearSign`: the signs of the inner products with `v i` satisfy the axioms of an
  arrangement.
* `PseudosphereArrangement.toOrientedMatroid_eq_ofVectors`: the oriented matroid of a linear
  arrangement is that of the vectors `v i`.
* `PseudosphereArrangement.isStretchable_iff_isRealizable`: **stretchable arrangements are those
  with a realizable oriented matroid**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 7.4, Definition 7.27.
-/

@[expose] public section

noncomputable section

open Set Metric Module TopComb.OrientedMatroid
open scoped RealInnerProductSpace

namespace TopComb.PseudosphereArrangements

variable {I J : Type*} {n : ℕ}

/-- The signs of the inner products of a point of the sphere with vectors `v i`. -/
def linearSign (v : I → EuclideanSpace ℝ (Fin (n + 1))) (x : UnitSphere n) (i : I) : SignType :=
  SignType.sign ⟪v i, x.1⟫

/-- The unit sphere of a subspace `S` with a unit vector `w` is a standard sphere such that the
inner product with `w` is the last coordinate. -/
theorem exists_homeomorph_sphere_submodule (S : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : w ∈ S) (hw1 : ‖w‖ = 1) :
    ∃ (j : ℕ) (f : UnitSphere j ≃ₜ {x : UnitSphere n | x.1 ∈ S}),
      ∀ x, ⟪w, (f x).1.1⟫ = x.1 (Fin.last j) := by
  have hpos : 0 < finrank ℝ S := by
    have : Nontrivial S := ⟨⟨w, hw⟩, 0, fun h => by
      have h1 : w = 0 := congrArg Subtype.val h
      rw [h1, norm_zero] at hw1
      exact zero_ne_one hw1⟩
    exact finrank_pos
  obtain ⟨j, hj⟩ : ∃ j, finrank ℝ S = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have hon : Orthonormal ℝ (({Fin.last j} : Set (Fin (j + 1))).domRestrict
      fun _ => (⟨w, hw⟩ : S)) := by
    constructor
    · exact fun _ => hw1
    · intro a b hab
      exact absurd (Subsingleton.elim a b) hab
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simpa using hj)
  have hbw : b (Fin.last j) = ⟨w, hw⟩ := hb _ rfl
  let L := b.repr
  refine ⟨j, ⟨⟨fun x => ⟨⟨(L.symm x.1 : S), ?_⟩, (L.symm x.1).2⟩,
    fun y => ⟨L ⟨y.1.1, y.2⟩, ?_⟩, fun x => ?_, fun y => ?_⟩, ?_, ?_⟩, fun x => ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    exact (L.symm.norm_map x.1).trans (mem_sphere_zero_iff_norm.1 x.2)
  · rw [mem_sphere_zero_iff_norm, L.norm_map]
    exact mem_sphere_zero_iff_norm.1 y.1.2
  · ext1
    exact L.apply_symm_apply _
  · refine Subtype.ext (Subtype.ext ?_)
    change ((L.symm (L ⟨y.1.1, y.2⟩) : S) : EuclideanSpace ℝ (Fin (n + 1))) = y.1.1
    rw [L.symm_apply_apply]
  · exact Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
      (L.symm.continuous.comp continuous_subtype_val)) _) _
  · exact Continuous.subtype_mk (L.continuous.comp (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_subtype_val) _)) _
  · change ⟪(⟨w, hw⟩ : S), L.symm x.1⟫ = _
    rw [← hbw, ← b.repr_apply_apply]
    exact congrArg (fun y : EuclideanSpace ℝ (Fin (j + 1)) => y (Fin.last j))
      (L.apply_symm_apply x.1)

/-- The signs of the inner products with vectors form an arrangement. -/
theorem isArrangement_linearSign (v : I → EuclideanSpace ℝ (Fin (n + 1))) :
    IsArrangement univ (linearSign v) := by
  -- the flats are the unit spheres of subspaces
  let S : Set I → Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := fun A =>
    (Submodule.span ℝ (v '' A))ᗮ
  have hS : ∀ A x, x ∈ S A ↔ ∀ i ∈ A, ⟪v i, x⟫ = 0 := fun A x => by
    rw [Submodule.mem_orthogonal]
    refine ⟨fun h i hi => h _ (Submodule.subset_span ⟨i, hi, rfl⟩), fun h u hu => ?_⟩
    have h1 : Submodule.span ℝ (v '' A) ≤ (Submodule.span ℝ {x})ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact h i hi
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h1 hu)
  have hflat : ∀ A, flat univ (linearSign v) A = {x : UnitSphere n | x.1 ∈ S A} := fun A => by
    ext x
    rw [mem_flat, and_iff_right (mem_univ x), mem_ofPred_eq, hS]
    exact forall₂_congr fun i _ => sign_eq_zero_iff
  constructor
  · rintro A ⟨x, hx⟩
    rw [hflat] at hx ⊢
    obtain ⟨j, f, -⟩ := exists_homeomorph_sphere_submodule (S A) hx
      (mem_sphere_zero_iff_norm.1 x.2)
    exact ⟨j, ⟨f⟩⟩
  · intro A i _
    rw [hflat]
    let p := (S A).starProjection (v i)
    have hp : ∀ x ∈ S A, ⟪v i, x⟫ = ⟪p, x⟫ := fun x hx => by
      have h1 := (S A).starProjection_inner_eq_zero (v i) x hx
      rw [inner_sub_left, sub_eq_zero] at h1
      exact h1
    by_cases h0 : p = 0
    · refine Or.inl fun x hx => ?_
      rw [linearSign, hp _ hx, h0, inner_zero_left, sign_zero]
    · have hn : 0 < ‖p‖ := norm_pos_iff.2 h0
      obtain ⟨j, f, hf⟩ := exists_homeomorph_sphere_submodule (S A) (w := ‖p‖⁻¹ • p)
        ((S A).smul_mem _ ((S A).starProjection_apply_mem _)) (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
      refine Or.inr ⟨j, f, fun x => ?_⟩
      change SignType.sign ⟪v i, (f x).1.1⟫ = _
      rw [← hf, hp _ (f x).2, inner_smul_left, sign_mul]
      simp [sign_pos hn]

/-- **Linear arrangements**: the great spheres orthogonal to vectors `v i ≠ 0` that span different
lines. The positive side of a great sphere contains `v i`. -/
def linearArrangement (v : I → EuclideanSpace ℝ (Fin (n + 1))) (h0 : ∀ i, v i ≠ 0)
    (hinj : Function.Injective fun i => Submodule.span ℝ {v i}) :
    PseudosphereArrangement I (UnitSphere n) :=
  .ofSign (linearSign v) (isArrangement_linearSign v)
    (fun i => ⟨⟨‖v i‖⁻¹ • v i, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 i))]⟩, by
      rw [linearSign, Ne, sign_eq_zero_iff, inner_smul_right, real_inner_self_eq_norm_sq,
        mul_eq_zero, not_or]
      exact ⟨inv_ne_zero (norm_ne_zero_iff.2 (h0 i)),
        pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 i))⟩⟩)
    fun i j hij => hinj (by
      have key : ∀ k, ∀ x : EuclideanSpace ℝ (Fin (n + 1)), x ∈ (Submodule.span ℝ {v k})ᗮ ↔
          x = 0 ∨ ∃ y ∈ {y : UnitSphere n | linearSign v y k = 0}, ∃ c : ℝ, x = c • y.1 := by
        intro k x
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        constructor
        · refine fun h => or_iff_not_imp_left.2 fun hx => ?_
          have hx' := norm_ne_zero_iff.2 hx
          refine ⟨⟨‖x‖⁻¹ • x, by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx']⟩,
            ?_, ‖x‖, by rw [smul_smul, mul_inv_cancel₀ hx', one_smul]⟩
          rw [mem_ofPred_eq, linearSign, inner_smul_right, h, mul_zero, sign_zero]
        · rintro (rfl | ⟨y, hy, c, rfl⟩)
          · exact inner_zero_right _
          · rw [inner_smul_right, sign_eq_zero_iff.1 hy, mul_zero]
      have h1 : (Submodule.span ℝ {v i})ᗮ = (Submodule.span ℝ {v j})ᗮ := by
        ext x
        have hij' : {y : UnitSphere n | linearSign v y i = 0} =
          {y | linearSign v y j = 0} := hij
        rw [key, key, hij']
      have h2 := congrArg Submodule.orthogonal h1
      rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at h2)

@[simp]
theorem sign_linearArrangement (v : I → EuclideanSpace ℝ (Fin (n + 1))) (h0 : ∀ i, v i ≠ 0)
    (hinj : Function.Injective fun i => Submodule.span ℝ {v i}) :
    (linearArrangement v h0 hinj).sign = linearSign v :=
  PseudosphereArrangement.sign_ofSign _ _ _ _

namespace PseudosphereArrangement

/-- An arrangement of pseudospheres is linear if it consists of the great spheres orthogonal to some
vectors `v i`, and the positive sides contain these vectors. -/
def IsLinear (𝒜 : PseudosphereArrangement I (UnitSphere n)) : Prop :=
  ∃ v : I → EuclideanSpace ℝ (Fin (n + 1)), 𝒜.sign = linearSign v

theorem isLinear_linearArrangement (v : I → EuclideanSpace ℝ (Fin (n + 1))) (h0 : ∀ i, v i ≠ 0)
    (hinj : Function.Injective fun i => Submodule.span ℝ {v i}) :
    (linearArrangement v h0 hinj).IsLinear := ⟨v, sign_linearArrangement v h0 hinj⟩

/-- An arrangement of pseudospheres is stretchable if a homeomorphism of the sphere carries it to a
linear arrangement. -/
def IsStretchable (𝒜 : PseudosphereArrangement I (UnitSphere n)) : Prop :=
  ∃ ℬ : PseudosphereArrangement I (UnitSphere n), ℬ.IsLinear ∧ 𝒜.Equivalent ℬ

variable [Finite I]

/-- The oriented matroid of a linear arrangement is that of the vectors. -/
theorem toOrientedMatroid_eq_ofVectors {𝒜 : PseudosphereArrangement I (UnitSphere n)}
    {v : I → EuclideanSpace ℝ (Fin (n + 1))} (hv : 𝒜.sign = linearSign v) :
    𝒜.toOrientedMatroid = ofVectors ℝ v := by
  refine OrientedMatroid.ext (Set.ext fun X => ?_)
  rw [𝒜.mem_covectors, mem_covectors_ofVectors, hv]
  constructor
  · rintro (rfl | ⟨x, rfl⟩)
    · exact ⟨0, fun i => sign_zero⟩
    · exact ⟨(innerSL ℝ x.1).toLinearMap, fun i => congrArg SignType.sign
        (real_inner_comm (v i) x.1)⟩
  · rintro ⟨f, hf⟩
    let y := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm
      f.toContinuousLinearMap
    have hy : ∀ u, ⟪u, y⟫ = f u := fun u => by
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    by_cases h0 : y = 0
    · left
      funext i
      rw [← hf, ← hy, h0, inner_zero_right, sign_zero]
      rfl
    · right
      have hn := norm_ne_zero_iff.2 h0
      refine ⟨⟨‖y‖⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩,
        funext fun i => ?_⟩
      rw [linearSign, inner_smul_right, hy, sign_mul,
        sign_pos (inv_pos.2 (norm_pos_iff.2 h0)), one_mul, hf]

/-- The oriented matroid of an arrangement in the sphere of dimension `n` has at most the rank
`n + 1`. -/
theorem rank_toOrientedMatroid_le (𝒜 : PseudosphereArrangement I (UnitSphere n)) :
    𝒜.toOrientedMatroid.rank ≤ n + 1 := by
  rcases 𝒜.isArrangement.flat_eq_empty_or ⟨(Homeomorph.Set.univ _).symm⟩ univ with h | ⟨j, -, h⟩
  · exact (𝒜.rank_toOrientedMatroid (𝒜.flat_univ_eq_empty_iff.1 h.1)).le
  · rw [OrientedMatroid.rk_univ] at h
    change 𝒜.toOrientedMatroid.rank + j = n at h
    omega

/-- An arrangement whose oriented matroid is realizable has the same oriented matroid as a linear
arrangement. -/
theorem exists_isLinear_of_isRealizable (𝒜 : PseudosphereArrangement I (UnitSphere n))
    (h : 𝒜.toOrientedMatroid.IsRealizable ℝ) :
    ∃ ℬ : PseudosphereArrangement I (UnitSphere n), ℬ.IsLinear ∧
      ℬ.toOrientedMatroid = 𝒜.toOrientedMatroid := by
  obtain ⟨v, -, hv⟩ := h.exists_span_eq_top
  obtain ⟨L, hL⟩ : ∃ L : (Fin 𝒜.toOrientedMatroid.rank → ℝ) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)), Function.Injective L := by
    let e := Fin.castLE 𝒜.rank_toOrientedMatroid_le
    let T := (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm
    refine ⟨T.toLinearMap ∘ₗ Function.ExtendByZero.linearMap ℝ ℝ e,
      fun a b hab => funext fun k => ?_⟩
    have h1 : Function.extend e a 0 = Function.extend e b 0 := T.injective hab
    have h2 := congrFun h1 (e k)
    have he : Function.Injective e := Fin.castLE_injective _
    rwa [he.extend_apply, he.extend_apply] at h2
  have hw : 𝒜.toOrientedMatroid = ofVectors ℝ (L ∘ v) :=
    hv.trans (ofVectors_congr (VectorConfiguration.values_comp v hL).symm)
  have hval : ∀ x, ∃ f : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] ℝ,
      ∀ i, SignType.sign (f ((L ∘ v) i)) = 𝒜.sign x i := fun x => by
    rw [← mem_covectors_ofVectors, ← hw]
    exact 𝒜.mem_covectors.2 (Or.inr ⟨x, rfl⟩)
  have h0 : ∀ i, (L ∘ v) i ≠ 0 := fun i hi => by
    obtain ⟨x, hx⟩ := 𝒜.exists_sign_ne_zero i
    obtain ⟨f, hf⟩ := hval x
    exact hx (by rw [← hf, hi, map_zero, sign_zero])
  have hinj : Function.Injective fun i => Submodule.span ℝ {(L ∘ v) i} := by
    intro i j hij
    -- the signs at `i` and `j` have the same zeros
    refine 𝒜.injective ?_
    have hz : ∀ f : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] ℝ,
        f ((L ∘ v) i) = 0 ↔ f ((L ∘ v) j) = 0 := fun f => by
      have h1 : ∀ k, f ((L ∘ v) k) = 0 ↔ Submodule.span ℝ {(L ∘ v) k} ≤ LinearMap.ker f :=
        fun k => by rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      rw [h1, h1]
      exact iff_of_eq (congrArg (· ≤ LinearMap.ker f) hij)
    ext x
    obtain ⟨f, hf⟩ := hval x
    rw [← 𝒜.sign_eq_zero, ← 𝒜.sign_eq_zero, ← hf, ← hf, sign_eq_zero_iff, sign_eq_zero_iff, hz]
  exact ⟨linearArrangement (L ∘ v) h0 hinj, isLinear_linearArrangement _ h0 hinj,
    (toOrientedMatroid_eq_ofVectors (sign_linearArrangement _ h0 hinj)).trans hw.symm⟩

/-- **Stretchable arrangements** (G. M. Ziegler, *Lectures on Polytopes*, Definition 7.27): a finite
arrangement of pseudospheres in the sphere of dimension `n` is carried to an arrangement of great
spheres by a homeomorphism of the sphere if and only if its oriented matroid is realizable. -/
theorem isStretchable_iff_isRealizable (𝒜 : PseudosphereArrangement I (UnitSphere n)) :
    𝒜.IsStretchable ↔ 𝒜.toOrientedMatroid.IsRealizable ℝ := by
  constructor
  · rintro ⟨ℬ, ⟨v, hv⟩, φ, hφ⟩
    obtain ⟨φ, π, h⟩ := equivalent_iff.1 ⟨φ, hφ⟩
    obtain ⟨ε, hε⟩ := 𝒜.exists_isSignedIso ℬ φ π h
    rw [hε.isRealizable_iff, toOrientedMatroid_eq_ofVectors hv]
    exact isRealizable_ofVectors v
  · intro h
    obtain ⟨ℬ, hℬ, h1⟩ := 𝒜.exists_isLinear_of_isRealizable h
    refine ⟨ℬ, hℬ, (𝒜.equivalent_iff_nonempty_iso ℬ).2 ?_⟩
    rw [toInvolution, toInvolution, InvolutionOrientedMatroid.nonempty_iso_ofOrientedMatroid_iff,
      h1]
    exact ⟨Equiv.refl I, 1, IsSignedIso.refl _⟩

end PseudosphereArrangement

end TopComb.PseudosphereArrangements
