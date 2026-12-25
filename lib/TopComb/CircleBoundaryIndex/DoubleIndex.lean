module

public import TopComb.CircleBoundaryIndex.BoundaryValues
public import TopComb.CircleBoundaryIndex.CollarCohomology
public import TopComb.CircleBoundaryIndex.PuncturedCollar
public import TopComb.CircleBoundaryIndex.SphereFamilies
public import TopComb.ClassifyingSpaces.Circle.UniversalCircle
public import TopComb.FramedManifolds.TopClass
public import TopComb.Homotopy.MooreSpaces.ConeHomology

@[expose] public section

/-!
# The connected sum of a manifold with itself

Let `Y` be a closed manifold of dimension `d` with a ball `e : ℝᵈ → Y` around `y₀`, and let `ρ` be
a reflection. Two copies of `Y ∖ y₀`, with the collars `(t, y) ↦ e(t y)` and `(t, y) ↦ e(t ρ(y))`,
are glued to a closed manifold `Y # Y`. As `ρ` acts by `-1` on `Hᵈ⁻¹(Sᵈ⁻¹)`, the index of `Y # Y` is
twice the index of `Y` (`TopComb.FramedManifolds.exists_cupIndex_double`). For the collar
`(t, y) ↦ e(t y)` on both sides one gets the index zero.
-/

noncomputable section

open CategoryTheory Set Metric Function Topology Module TauCeti Manifold
open TopComb.SimplexCochains

open scoped ContDiff Manifold CategoryTheory RealInnerProductSpace

namespace TopComb

/-- The reflection of the sphere is the restriction of a linear isometry. -/
theorem sphereHomeomorph_reflection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ = 1) (y : sphere (0 : E) 1) :
    sphereHomeomorph (ℝ ∙ e)ᗮ.reflection y = unitSphereReflection he y := by
  refine Subtype.ext ?_
  change (ℝ ∙ e)ᗮ.reflection (y : E) = (y : E) - (2 * ⟪e, (y : E)⟫) • e
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, he]
  norm_num
  module

namespace FramedManifolds

variable {q : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

/-- **A reflection acts by** `-1` on the top cohomology of the sphere. -/
theorem absPull_reflection {k : Type} [CommRing k] {v : 𝔼} (hv : v ≠ 0)
    (θ : C(sphere (0 : 𝔼) 1, sphere (0 : 𝔼) 1))
    (hθ : ∀ y, (θ y : 𝔼) = (ℝ ∙ v)ᗮ.reflection (y : 𝔼)) (b : AbsH k (sphere (0 : 𝔼) 1) (q + 1)) :
    b + absPull θ (q + 1) b = 0 := by
  have h1 : θ = ⟨(ℝ ∙ v)ᗮ.reflection.toLinearIsometry.unitSphereMap,
      (ℝ ∙ v)ᗮ.reflection.toLinearIsometry.continuous_unitSphereMap⟩ :=
    ContinuousMap.ext fun y ↦ Subtype.ext
      ((hθ y).trans (LinearIsometry.coe_unitSphereMap_apply
        (ℝ ∙ v)ᗮ.reflection.toLinearIsometry y).symm)
  have h2 : absPull θ (q + 1) b = θ.sphereDegree • b :=
    MooreSpace.cohomologyMap_sphere_eq_zsmul θ k b
  rw [h2, h1, ContinuousMap.sphereDegree_reflection hv, neg_one_zsmul, add_neg_cancel]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  {e : EuclideanSpace ℝ (Fin (q + 2)) → Y}

/-- **The functional on the punctured manifold**: each functional `μ` on `Hᵈ(Y; ℝ)` gives a
functional `ν` on the cohomology of `(Y ∖ y₀, collar)` with the same index. -/
theorem exists_puncturedFunctional (he : IsOpenEmbedding e)
    (y₀ : sphere (0 : EuclideanSpace ℝ (Fin (q + 2))) 1) {m : ℕ} (h : m + m = q + 2) (hm : 1 < m)
    (μ : AbsH ℝ Y (q + 2) →ₗ[ℝ] ℝ) :
    ∃ ν : PairH ℝ (punctured e) (puncturedCollar he y₀).collarSet (q + 2) →ₗ[ℝ] ℝ,
      pairIndex (puncturedCollar he y₀).collarSet h ν = cupIndex h μ := by
  let B : Set Y := {y | punctureDist e y < 1}
  let f : C(punctured e, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf : MapsTo f (puncturedCollar he y₀).collarSet B := fun _ h ↦ h
  have hb : ∀ n, Bijective (pairPull (k := ℝ) f hf n) := fun n ↦
    bijective_pairPull_of_union (punctured e).isOpen.isOpenEmbedding_subtypeVal
      (isOpen_lt (continuous_punctureDist he) continuous_const) (fun z ↦ by
        by_cases hz : z = e 0
        · refine .inr ?_
          change punctureDist e z < 1
          rw [hz, punctureDist_apply he, norm_zero]
          exact (min_le_left _ _).trans_lt one_pos
        · exact .inl ⟨⟨z, hz⟩, rfl⟩) (fun _ ↦ .rfl) n
  -- the ball is contractible
  have hB : ContractibleSpace B := by
    have h1 : e '' ball 0 1 = B := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        change punctureDist e (e v) < 1
        rw [punctureDist_apply he]
        exact (min_le_left _ _).trans_lt (mem_ball_zero_iff.1 hv)
      · intro hy
        obtain ⟨v, hv, h2, -⟩ := exists_of_punctureDist_lt he hy
        exact ⟨v, mem_ball_zero_iff.2 h2, hv⟩
    have h2 : ContractibleSpace (ball (0 : 𝔼) 1) :=
      (convex_ball (0 : 𝔼) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
    exact ((he.isEmbedding.homeomorphImage _).trans (.setCongr h1)).symm.contractibleSpace
  have hs : ∀ n, 0 < n → Subsingleton (AbsH ℝ B n) := fun n hn ↦
    subsingleton_cohomologyGroup_of_contractible ℝ (TopCat.of B) hn.ne'
  have hbt : Bijective (toAbs (k := ℝ) B m) := by
    have := hs (m - 1) (by omega)
    have := hs m (by omega)
    exact ⟨injective_toAbs B (i := m - 1) (by omega),
      fun x ↦ (absPull_val_eq_zero_iff B m x).1 (Subsingleton.elim _ _)⟩
  let F := LinearEquiv.ofBijective _ (hb (q + 2))
  refine ⟨(μ ∘ₗ toAbs B (q + 2)) ∘ₗ F.symm.toLinearMap, ?_⟩
  rw [← pairIndex_comp_pairPull h f hf (hb m), ← pairIndex_comp_toAbs h hbt]
  refine congrArg (pairIndex B h) (LinearMap.ext fun x ↦ ?_)
  exact congrArg (fun x ↦ μ (toAbs B (q + 2) x)) (F.symm_apply_apply x)

/-- **The index of the connected sum** `Y # Y`. Let two copies of `Y ∖ y₀` be glued along the
collars `(t, y) ↦ e(t y)` and `(t, y) ↦ e(t ρ(y))`, where `ρ` is a reflection. The index of the
union is twice the index of `Y`. -/
theorem exists_cupIndex_double (he : IsOpenEmbedding e)
    (y₀ : sphere (0 : EuclideanSpace ℝ (Fin (q + 2))) 1) {v : EuclideanSpace ℝ (Fin (q + 2))}
    (hv : v ≠ 0) {Z : Type} [TopologicalSpace Z] {s₁ s₂ : punctured e → Z}
    (o₁ : IsOpenEmbedding s₁) (o₂ : IsOpenEmbedding s₂) (hc : ∀ z, z ∈ range s₁ ∨ z ∈ range s₂)
    (hs : ∀ x y, s₁ x = s₂ y ↔ x ∈ (puncturedCollar he y₀).collarSet ∧
      (puncturedCollar he y₀).neck
        ((puncturedCollar he y₀).twist (sphereHomeomorph (ℝ ∙ v)ᗮ.reflection)) rfl x = y)
    {m : ℕ} (h : m + m = q + 2) (hm : 1 < m) [FiniteDimensional ℝ (AbsH ℝ Z m)]
    (μ : AbsH ℝ Y (q + 2) →ₗ[ℝ] ℝ) :
    ∃ μ' : AbsH ℝ Z (q + 2) →ₗ[ℝ] ℝ, cupIndex h μ' = 2 * cupIndex h μ := by
  let c := puncturedCollar he y₀
  let φ := sphereHomeomorph (ℝ ∙ v)ᗮ.reflection
  obtain ⟨ν, hν⟩ := exists_puncturedFunctional he y₀ h hm μ
  have hφ : φ.symm = φ := by
    refine Homeomorph.ext fun y ↦ (φ.symm_apply_eq).2 (Subtype.ext ?_)
    exact ((ℝ ∙ v)ᗮ.reflection_reflection (y : EuclideanSpace ℝ (Fin (q + 2)))).symm
  obtain ⟨w, hw, hw'⟩ := exists_boundaryValue ν c.sliceCollar c.projCollar
    c.projCollar_comp_sliceCollar (c.bijective_absPull_sliceCollar _).1
    (φ : C(sphere (0 : EuclideanSpace ℝ (Fin (q + 2))) 1, _))
    (absPull_reflection hv _ fun y ↦ rfl)
  have hw₂ : HasBoundaryValue (A := (c.twist φ).collarSet) ν (c.twist φ).slice fun ψ ↦
      w fun σ ↦ ψ (push
        (TopCat.ofHom (φ : C(sphere (0 : EuclideanSpace ℝ (Fin (q + 2))) 1, _))) σ) := by
    intro γ a ha
    refine (hw γ a ha).trans (congrArg w (funext fun σ ↦ congrArg γ ?_))
    have h1 : TopCat.ofHom (φ : C(sphere (0 : EuclideanSpace ℝ (Fin (q + 2))) 1, _)) ≫
        TopCat.ofHom (c.twist φ).slice = TopCat.ofHom c.slice := by
      refine TopCat.hom_ext (ContinuousMap.ext fun y ↦ ?_)
      exact congrArg (fun y ↦ c.param (c.size / 2, y))
        ((congrArg (fun F : _ ≃ₜ _ ↦ F (φ y)) hφ).symm.trans (φ.symm_apply_apply y))
    exact (congrArg (fun F ↦ push F σ) h1).symm
  have S₁ : Subsingleton (AbsH ℝ (sphere (0 : EuclideanSpace ℝ (Fin (q + 2))) 1) (m - 1)) := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    exact MooreSpace.subsingleton_cohomology_sphere ℝ (m := q + 1) (i := j) (by omega)
  have S₂ : Subsingleton (AbsH ℝ (sphere (0 : EuclideanSpace ℝ (Fin (q + 2))) 1) m) := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    exact MooreSpace.subsingleton_cohomology_sphere ℝ (m := q + 1) (i := j) (by omega)
  obtain ⟨μ', hμ'⟩ := OpenCollar.exists_cupIndex_eq_add (c₁ := c) (c₂ := c.twist φ) (h := rfl)
    o₁ o₂ hc hs (i := m - 1) (m := m) (n := q + 1) (by omega) h S₁ S₂ hw hw₂ hw'
  refine ⟨μ', hμ'.trans ?_⟩
  rw [two_mul]
  exact congrArg₂ (· + ·) hν hν

end FramedManifolds

end TopComb
