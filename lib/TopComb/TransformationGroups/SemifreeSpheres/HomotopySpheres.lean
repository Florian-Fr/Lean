module

public import DifferentialGeometry.Topology.HighDimensional.PoincareHighDim
public import TopComb.TransformationGroups.SemifreeSpheres.EmbeddedDisks

/-!
# Semifree circle actions on homotopy spheres

The two corollaries of Bredon, *Introduction to Compact Transformation Groups*, Section VI.9
(p. 350), for a homotopy sphere `M` of dimension `n ≥ 7` with a twisted sphere as fixed point set.

* `IsTwistedSphere.exists_union_of_disks`: `M` is the union of two smoothly embedded closed disks
  with the action of `S¹` on the unit ball of the representation `ℂʳ × ℝᵏ`, `n = 2r + k`; they are
  glued by an equivariant diffeomorphism of the unit sphere.
* `IsTwistedSphere.exists_homeomorph_orthogonal`: an equivariant homeomorphism carries `M` onto `Sⁿ`
  with an orthogonal action; it is a diffeomorphism outside a point.

The theorem of Poincaré type for homotopy spheres of dimension at least five gives the homeomorphism
of `M` with `Sⁿ` that is used in the proofs.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology Module Metric ContinuousMap
open scoped ContDiff Manifold

namespace TopComb.SemifreeSpheres

open SemifreeDisks

namespace StandardRep

variable {r k : ℕ}

/-- The action on the closed unit ball `D_kⁿ` of the standard representation. -/
instance : MulAction Circle (closedBall (0 : StandardRep r k) 1) where
  smul g x := ⟨g • (x : StandardRep r k), by
    rw [mem_closedBall_zero_iff, norm_smul_eq]
    exact mem_closedBall_zero_iff.1 x.2⟩
  one_smul x := Subtype.ext (one_smul Circle (x : StandardRep r k))
  mul_smul g h x := Subtype.ext (mul_smul g h (x : StandardRep r k))

/-- The action on the unit sphere of the standard representation. -/
instance : MulAction Circle (sphere (0 : StandardRep r k) 1) where
  smul g x := ⟨g • (x : StandardRep r k), by
    rw [mem_sphere_zero_iff_norm, norm_smul_eq]
    exact mem_sphere_zero_iff_norm.1 x.2⟩
  one_smul x := Subtype.ext (one_smul Circle (x : StandardRep r k))
  mul_smul g h x := Subtype.ext (mul_smul g h (x : StandardRep r k))

end StandardRep

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MulAction Circle M] [ContMDiffSMul (𝓡 1) (𝓡 n) ∞ Circle M]
  {k : ℕ} {Ω₀ Ω₁ : Set (EuclideanSpace ℝ (Fin k))} {d₀ d₁ : EuclideanSpace ℝ (Fin k) → M}

/-- **Two linear disks** (Bredon, *Introduction to Compact Transformation Groups*, Corollary VI.9.2,
p. 350). Let the circle act smoothly, semifreely and not trivially on a homotopy sphere `M` of
dimension `n ≥ 7` with a twisted `k`-sphere as fixed point set. Then `M` is the union of two
equivariantly and smoothly embedded closed disks `j₀` and `j₁` with the standard linear action,
`n = 2r + k`. A point `j₀ x` lies in the second disk exactly if `x` is in the unit sphere, and then
it is `j₁ (φ x)` for an equivariant diffeomorphism `φ` of the unit sphere. -/
theorem IsTwistedSphere.exists_union_of_disks (h : IsTwistedSphere (𝓡 n) Ω₀ Ω₁ d₀ d₁) (h7 : 7 ≤ n)
    (hS : Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hsemi : ∀ x : M, (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    (hne : ∃ (g : Circle) (x : M), g • x ≠ x) :
    ∃ (r : ℕ) (_ : Fact (finrank ℝ (StandardRep r k) = n))
      (_ : Fact (finrank ℝ (StandardRep r k) = n - 1 + 1))
      (j₀ j₁ : closedBall (0 : StandardRep r k) 1 → M)
      (φ : sphere (0 : StandardRep r k) 1 ≃ₘ^∞⟮𝓡 (n - 1), 𝓡 (n - 1)⟯
        sphere (0 : StandardRep r k) 1),
      n = 2 * r + k ∧ IsSmoothEmbedding (𝓡∂ n) (𝓡 n) ∞ j₀ ∧ IsSmoothEmbedding (𝓡∂ n) (𝓡 n) ∞ j₁ ∧
      (∀ (g : Circle) x, j₀ (g • x) = g • j₀ x) ∧ (∀ (g : Circle) x, j₁ (g • x) = g • j₁ x) ∧
      (∀ (g : Circle) x, φ (g • x) = g • φ x) ∧ range j₀ ∪ range j₁ = univ ∧
      ∀ x y, j₀ x = j₁ y ↔ ∃ s : sphere (0 : StandardRep r k) 1,
        (x : StandardRep r k) = s ∧ (y : StandardRep r k) = φ s := by
  obtain ⟨eS⟩ := DifferentialGeometry.Topology.poincare_high_dim_topological (by omega) hS.some
  have key := h.exists_standard_charts (by rwa [finrank_euclideanSpace_fin]) hsemi hne eS (by omega)
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at key
  obtain ⟨r, hr, χ₀, χ₁, p₁, h₀, h₁, -, hc⟩ := key
  have f1 : Fact (finrank ℝ (StandardRep r k) = n) := ⟨StandardRep.finrank_eq.trans hr.symm⟩
  have f2 : Fact (finrank ℝ (StandardRep r k) = n - 1 + 1) := ⟨by rw [f1.out]; omega⟩
  have hb (x : closedBall (0 : StandardRep r k) 1) : ‖(x : StandardRep r k)‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 x.2
  refine ⟨r, f1, f2, fun x ↦ χ₀.symm x, fun x ↦ χ₁.symm x, hc.gluing h₀ h₁ (n - 1), hr,
    isSmoothEmbedding_chart_symm h₀.smooth h₀.smooth_symm hc.fst_target,
    isSmoothEmbedding_chart_symm h₁.smooth h₁.smooth_symm hc.snd_target,
    fun g x ↦ (h₀.smul_symm g (hc.fst_target x.2)).2.symm,
    fun g x ↦ (h₁.smul_symm g (hc.snd_target x.2)).2.symm,
    fun g x ↦ Subtype.ext (hc.gluing_smul h₀ h₁ (n - 1) g x _ rfl), ?_, fun x y ↦ ?_⟩
  · refine eq_univ_of_forall fun x ↦ (hc.cover x).imp ?_ ?_ <;>
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  · refine (hc.eq_iff (hb x) (hb y)).trans ⟨fun h1 ↦ ?_, ?_⟩
    · exact ⟨⟨x, mem_sphere_zero_iff_norm.2 h1.1⟩, rfl, h1.2⟩
    · rintro ⟨s, hs, hy⟩
      rw [hs]
      exact ⟨mem_sphere_zero_iff_norm.1 s.2, hy⟩

omit [NeZero n] in
/-- **Topological equivalence with an orthogonal action** (Bredon, *Introduction to Compact
Transformation Groups*, Corollary VI.9.3, p. 350). Let the circle act smoothly, semifreely and not
trivially on a homotopy sphere `M` of dimension `n ≥ 7` with a twisted `k`-sphere as fixed point
set. The circle acts orthogonally on `ℝⁿ⁺¹` by the standard representation `ℂʳ × ℝᵏ⁺¹`,
`n = 2r + k`, in the orthonormal coordinates `e`. There is an equivariant homeomorphism `F` of `M`
with `Sⁿ`, and it restricts to a diffeomorphism between the complement of a fixed point `p` and the
complement of `F p`. -/
theorem IsTwistedSphere.exists_homeomorph_orthogonal (h : IsTwistedSphere (𝓡 n) Ω₀ Ω₁ d₀ d₁)
    (h7 : 7 ≤ n) (hS : Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hsemi : ∀ x : M, (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    (hne : ∃ (g : Circle) (x : M), g • x ≠ x) :
    ∃ (r : ℕ) (e : StandardRep r (k + 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (F : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (p : M),
      n = 2 * r + k ∧
      (∀ (g : Circle) x, (F (g • x) : EuclideanSpace ℝ (Fin (n + 1))) = e (g • e.symm (F x))) ∧
      (∀ g : Circle, g • p = p) ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ F {p}ᶜ ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ F.symm {F p}ᶜ := by
  obtain ⟨eS⟩ := DifferentialGeometry.Topology.poincare_high_dim_topological (by omega) hS.some
  have key := h.exists_homeomorph_sphere (by rwa [finrank_euclideanSpace_fin]) hsemi hne eS
    (by omega)
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at key
  obtain ⟨r, hr, F, hF, hFs⟩ := key
  have f1 : finrank ℝ (StandardRep r (k + 1)) = n + 1 :=
    StandardRep.finrank_eq.trans (by rw [hr]; ring)
  have : Fact (finrank ℝ (StandardRep r (k + 1)) = n + 1) := ⟨f1⟩
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1))
  obtain ⟨hF1, hF2⟩ := hFs n
  let e : StandardRep r (k + 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ((stdOrthonormalBasis ℝ (StandardRep r (k + 1))).reindex (finCongr f1)).repr
  have he (x) (hx : x ∈ sphere (0 : StandardRep r (k + 1)) 1) : e x ∈ sphere 0 1 := by
    rwa [mem_sphere_zero_iff_norm, e.norm_map, ← mem_sphere_zero_iff_norm]
  have he' (x) (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      e.symm x ∈ sphere 0 1 := by
    rwa [mem_sphere_zero_iff_norm, e.symm.norm_map, ← mem_sphere_zero_iff_norm]
  let G : sphere (0 : StandardRep r (k + 1)) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    { toFun := fun x ↦ ⟨e x, he x x.2⟩
      invFun := fun x ↦ ⟨e.symm x, he' x x.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x)
      contMDiff_toFun := ContMDiff.codRestrict_sphere
        (e.contDiff.contMDiff.comp contMDiff_coe_sphere) _
      contMDiff_invFun := ContMDiff.codRestrict_sphere
        (e.symm.contDiff.contMDiff.comp contMDiff_coe_sphere) _ }
  refine ⟨r, e, F.trans G.toHomeomorph, d₀ 0, hr, fun g x ↦ ?_,
    h.fst.fixed 0 (mem_closedBall_self zero_le_one), G.contMDiff.comp_contMDiffOn hF1,
    hF2.comp G.symm.contMDiff.contMDiffOn fun x hx h1 ↦ hx (G.symm_apply_eq.1 h1)⟩
  change e (F (g • x)) = e (g • e.symm (e (F x)))
  rw [e.symm_apply_apply, hF]

end TopComb.SemifreeSpheres
