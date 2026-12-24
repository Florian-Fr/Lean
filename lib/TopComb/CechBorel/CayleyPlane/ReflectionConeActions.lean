module

public import TopComb.CechBorel.CayleyPlane.ReflectionCones

/-!
# Actions on the mapping cones `X_n`

The reflections `θ_x` satisfy `φ θ_x φ⁻¹ = θ_{φ(x)}` for every linear isometry `φ` of `V`. So every
orthogonal representation of a group `G` on `V` gives an action of `G` on the space `X_V`
(`TopComb.KTheory.reflectionAction`), in particular `O(n)` acts on `X_n`
(`TopComb.KTheory.orthogonalReflectionAction`). If the fixed space of `G` in `V` is `ℝᵏ`, then the
fixed point set of `G` in `X_V` is `X_k`
(`TopComb.KTheory.nonempty_homeomorph_fixedPoints_reflectionAction`); `X_0` consists of three points
(`TopComb.KTheory.card_reflectionCone_of_subsingleton`). See Bredon, *Introduction to Compact
Transformation Groups*, Section VII.4 (p. 390).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TopComb.Cech Matrix
open scoped OnePoint RealInnerProductSpace

namespace TopComb.KTheory

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {G : Type*} [Group G]

/-- A linear isometry `V → W` is compatible with the reflections. -/
def reflectionHom (φ : V →ₗᵢ[ℝ] W) :
    BiradialMap.IsometricHom (reflectionMap V) (reflectionMap W) where
  left := φ
  right := φ
  target := φ
  map_toFun := reflectionMap_isometry φ

/-- **The action on `X_V` given by an orthogonal representation** on `V`. -/
def reflectionAction (σ : G →* (V ≃ₗᵢ[ℝ] V)) : IsometricAction G (reflectionMap V) where
  left := σ
  right := σ
  target := σ
  map_toFun g := reflectionMap_isometry (σ g).toLinearIsometry

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The action on `X_V` is continuous if the representation is. -/
theorem continuousSMul_reflectionAction [TopologicalSpace G] (σ : G →* (V ≃ₗᵢ[ℝ] V))
    (h : Continuous fun q : G × V => σ q.1 q.2) :
    letI := (reflectionAction σ).mulAction
    ContinuousSMul G (ReflectionCone V) :=
  (reflectionAction σ).continuousSMul h h h

/-- **The fixed point set in `X_V`**: if the isometry `f : W → V` identifies `W` with the fixed
space of `G` in `V`, then the fixed point set of `G` in `X_V` is homeomorphic to `X_W`. -/
def reflectionFixedPoints (σ : G →* (V ≃ₗᵢ[ℝ] V)) (f : W →ₗᵢ[ℝ] V)
    (hf : ∀ a, (∀ g, σ g a = a) ↔ a ∈ range f) :
    letI := (reflectionAction σ).mulAction
    ReflectionCone W ≃ₜ MulAction.fixedPoints G (ReflectionCone V) :=
  (reflectionAction σ).fixedPointsHomeomorph (reflectionHom f) hf hf hf

omit [FiniteDimensional ℝ V] in
/-- The fixed space of a group of linear isometries. -/
def fixedSubspace (σ : G →* (V ≃ₗᵢ[ℝ] V)) : Submodule ℝ V where
  carrier := {v | ∀ g, σ g v = v}
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero _
  smul_mem' r a ha g := by rw [map_smul, ha g]

/-- **`F(G, X_n) = X_k` if `F(G, ℝⁿ) = ℝᵏ`** (Bredon, *Introduction to Compact Transformation
Groups*, Section VII.4, p. 390): if the fixed space of `G` in `V` has dimension `k`, then the fixed
point set of `G` in `X_V` is homeomorphic to `X_k`. -/
theorem nonempty_homeomorph_fixedPoints_reflectionAction (σ : G →* (V ≃ₗᵢ[ℝ] V)) {k : ℕ}
    (hk : finrank ℝ (fixedSubspace σ) = k) :
    letI := (reflectionAction σ).mulAction
    Nonempty (ReflectionCone (EuclideanSpace ℝ (Fin k)) ≃ₜ
      MulAction.fixedPoints G (ReflectionCone V)) := by
  let e := ((stdOrthonormalBasis ℝ (fixedSubspace σ)).reindex (finCongr hk)).repr.symm
  exact ⟨reflectionFixedPoints σ ((fixedSubspace σ).subtypeₗᵢ.comp e.toLinearIsometry) fun a =>
    ⟨fun h => ⟨e.symm ⟨a, h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨a, h⟩)⟩, by
      rintro ⟨b, rfl⟩
      exact (e b).2⟩⟩

/-- Isometric inner product spaces have homeomorphic spaces `X_V`. -/
def reflectionConeCongr (e : W ≃ₗᵢ[ℝ] V) : ReflectionCone W ≃ₜ ReflectionCone V :=
  letI := (reflectionAction (1 : PUnit.{1} →* (V ≃ₗᵢ[ℝ] V))).mulAction
  (reflectionFixedPoints 1 e.toLinearIsometry fun a =>
    iff_of_true (fun _ => rfl) ⟨e.symm a, e.apply_symm_apply a⟩).trans
      ((Homeomorph.setCongr (eq_univ_of_forall fun x _ => one_smul PUnit.{1} x)).trans
        (Homeomorph.Set.univ _))

/-! ### The action of `O(n)` -/

section Orthogonal

variable {n : ℕ}

/-- The linear isometry of `ℝⁿ` given by an orthogonal matrix. -/
def orthogonalIsometry (n : ℕ) :
    orthogonalGroup (Fin n) ℝ →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) where
  toFun A :=
    { toFun := fun v => A • v
      invFun := fun v => A⁻¹ • v
      map_add' := smul_add A
      map_smul' := fun r v => smul_comm A r v
      left_inv := inv_smul_smul A
      right_inv := smul_inv_smul A
      norm_map' := norm_orthogonalGroup_smul A }
  map_one' := LinearIsometryEquiv.ext fun v => one_smul (orthogonalGroup (Fin n) ℝ) v
  map_mul' A B := LinearIsometryEquiv.ext fun v => mul_smul A B v

theorem orthogonalIsometry_apply (A : orthogonalGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    orthogonalIsometry n A v = A • v := rfl

/-- **The action of `O(n)` on `X_n`** (Bredon, *Introduction to Compact Transformation Groups*,
Section VII.4, p. 390). -/
def orthogonalReflectionAction (n : ℕ) :
    IsometricAction (orthogonalGroup (Fin n) ℝ) (reflectionMap (EuclideanSpace ℝ (Fin n))) :=
  reflectionAction (orthogonalIsometry n)

theorem continuousSMul_orthogonalReflectionAction (n : ℕ) :
    letI := (orthogonalReflectionAction n).mulAction
    ContinuousSMul (orthogonalGroup (Fin n) ℝ) (ReflectionCone (EuclideanSpace ℝ (Fin n))) := by
  have := continuousSMul_orthogonalGroup_euclideanSpace n
  exact continuousSMul_reflectionAction _ continuous_smul

end Orthogonal

/-! ### The space `X_0` -/

omit [FiniteDimensional ℝ V] in
/-- **`X_0` consists of three points** (Bredon, *Introduction to Compact Transformation Groups*,
Section VII.4, p. 390). -/
theorem card_reflectionCone_of_subsingleton [Subsingleton V] : Nat.card (ReflectionCone V) = 3 := by
  let B := reflectionMap V
  have hn (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      ‖(WithLp.toLp 2 ((0 : V), ε) : WithLp 2 (V × ℝ))‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
    rcases hε with rfl | rfl <;> simp
  let q (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : HopfSpace B :=
    ⟨(∞, WithLp.toLp 2 (0, ε)), Or.inr ⟨rfl, hn ε hε⟩⟩
  let q₁ := q 1 (Or.inl rfl)
  let q₂ := q (-1) (Or.inr rfl)
  have h12 : q₁ ≠ q₂ := fun h => by
    have h1 : (1 : ℝ) = -1 := congrArg (fun x : HopfSpace B => x.1.2.snd) h
    norm_num at h1
  have h0 (ε hε) : HopfSpace.cell B 0 0 ≠ q ε hε := fun h => by
    have h1 : homPoint (pair (0 : V) 0) 1 = ∞ := congrArg (fun x : HopfSpace B => x.1.1) h
    rw [homPoint_one] at h1
    exact OnePoint.coe_ne_infty _ h1
  have hu : (univ : Set (HopfSpace B)) = {HopfSpace.cell B 0 0, q₁, q₂} := by
    refine (eq_univ_of_forall fun x => ?_).symm
    rcases HopfSpace.eq_cell_or_eq_infty B x with ⟨a, b, rfl⟩ | hx
    · exact Or.inl (by rw [Subsingleton.elim a 0, Subsingleton.elim b 0])
    · right
      have h1 : ‖x.1.2‖ ^ 2 = 1 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs,
          HopfSpace.norm_sq_of_mem_base hx]
      rw [WithLp.prod_norm_sq_eq_of_L2, Subsingleton.elim x.1.2.fst 0, norm_zero,
        Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, zero_add] at h1
      have h2 (ε hε) (h : x.1.2.snd = ε) : x = q ε hε :=
        HopfSpace.ext hx (WithLp.ofLp_injective 2 (Prod.ext (Subsingleton.elim _ _) h))
      exact (sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans (one_pow 2).symm)).imp (h2 1 (Or.inl rfl))
        (h2 (-1) (Or.inr rfl))
  rw [← Set.ncard_univ]
  change (univ : Set (HopfSpace B)).ncard = 3
  rw [hu]
  exact Set.ncard_eq_three.2 ⟨_, _, _, h0 1 (Or.inl rfl), h0 (-1) (Or.inr rfl), h12, rfl⟩

end TopComb.KTheory
