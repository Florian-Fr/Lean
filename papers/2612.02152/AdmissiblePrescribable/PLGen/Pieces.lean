module

public import AdmissiblePrescribable.PLGen.FixedBlock
public import AdmissiblePrescribable.PLGen.PieceDim

@[expose] public section

/-!
# The dimension of an `m`-fold piece

`piece_dimLE`: for simplices `τ j` of a complex and a map `g` affine on each, the tuples of points
`z j` in the open simplices with a common image form a set of dimension
`≤ dim ⋂_{j ∈ S} span (g(τ j), 1) + ∑ⱼ #(τ j \ C j) - 1`, whenever the lifted vertex values on
`C j ⊆ τ j` are independent. The tuples are the images of their barycentric coordinates, which
lie in an affine slice of the solution space `solSp` (`PieceDim.lean`).
-/

noncomputable section

open Set Finset Module Geometry

namespace AdmissiblePrescribable.PLGen

open PLApprox (liftw)

variable {M d : ℕ}

local notation "𝔼" => Fin M → ℝ

/-- **The dimension of a piece.** -/
theorem piece_dimLE' {K : SimplicialComplex ℝ 𝔼} {m : ℕ} (τ : Fin m → Finset 𝔼)
    (hτ : ∀ j, τ j ∈ K.faces) (j₀ : Fin m) (g : Fin m → 𝔼 → Fin d → ℝ)
    (Aff : Fin m → 𝔼 →ᵃ[ℝ] (Fin d → ℝ))
    (hAff : ∀ j, EqOn (g j) (Aff j) (convexHull ℝ (τ j : Set 𝔼)))
    (S : Finset (Fin m)) (Cs : Fin m → Finset 𝔼) (hCs : ∀ j, Cs j ⊆ τ j)
    (hli : ∀ j, LinearIndependent ℝ fun v : ↥(Cs j) => liftw (g j v) 1) {B : ℤ}
    (hB : (finrank ℝ ↥(⨅ j ∈ S, Submodule.span ℝ ((fun v => liftw (g j v) 1) '' (τ j : Set 𝔼))) :
      ℤ) ≤ B) :
    DimLE {z : Fin m → 𝔼 | (∀ j, z j ∈ openS (τ j)) ∧ ∀ j l, g j (z j) = g l (z l)}
      (B + ∑ j, (#(τ j \ Cs j) : ℤ) - 1) := by
  classical
  set P := {z : Fin m → 𝔼 | (∀ j, z j ∈ openS (τ j)) ∧ ∀ j l, g j (z j) = g l (z l)}
  rcases P.eq_empty_or_nonempty with hP | ⟨z₀, hz₀⟩
  · rw [hP]; exact dimLE_empty _
  set X : Fin m → 𝔼 → Fin (d + 1) → ℝ := fun j v => liftw (g j v) 1
  -- barycentric coordinates
  have hco : ∀ (z : Fin m → 𝔼) j, z j ∈ openS (τ j) → ∃ w : 𝔼 → ℝ,
      (∀ v ∈ τ j, 0 < w v) ∧ ∑ v ∈ τ j, w v = 1 ∧ ∑ v ∈ τ j, w v • v = z j :=
    fun z j hz => (mem_openS_iff (K.indep (hτ j))).1 hz
  choose wc hwc0 hwc1 hwcz using hco
  let q : ∀ z : Fin m → 𝔼, z ∈ P → CoefSp τ := fun z hz j v => wc z j (hz.1 j) v
  -- values of coordinates
  have hval : ∀ z (hz : z ∈ P) j, valL τ X j (q z hz) = liftw (g j (z j)) 1 := by
    intro z hz j
    simp only [valL, LinearMap.coe_mk, AddHom.coe_mk, q]
    rw [Finset.sum_coe_sort (τ j) fun v => wc z j (hz.1 j) v • X j v, liftw_sum,
      hwc1 z j (hz.1 j)]
    congr 1
    have hzc : z j ∈ convexHull ℝ (τ j : Set 𝔼) := intrinsicInterior_subset (hz.1 j)
    rw [hAff j hzc, ← hwcz z j (hz.1 j), affine_sum (Aff j) _ _ _ (hwc1 z j (hz.1 j))]
    exact Finset.sum_congr rfl fun v hv => by rw [hAff j (subset_convexHull ℝ _ hv)]
  have hsol : ∀ z (hz : z ∈ P), q z hz ∈ solSp τ X j₀ := fun z hz =>
    mem_solSp.2 fun j => by rw [hval z hz j, hval z hz j₀, hz.2 j j₀]
  let σ₀ : CoefSp τ →ₗ[ℝ] ℝ :=
    ∑ v : ↥(τ j₀), (LinearMap.proj (R := ℝ) (φ := fun _ : ↥(τ j₀) => ℝ) v) ∘ₗ
      (LinearMap.proj (R := ℝ) (φ := fun j : Fin m => ↥(τ j) → ℝ) j₀)
  have hσapp : ∀ q', σ₀ q' = ∑ v, q' j₀ v := fun q' => by
    simp [σ₀, LinearMap.sum_apply]
  have hσ : ∀ z (hz : z ∈ P), σ₀ (q z hz) = 1 := fun z hz => by
    rw [hσapp]
    simp only [q]
    rw [Finset.sum_coe_sort (τ j₀) fun v => wc z j₀ (hz.1 j₀) v]
    exact hwc1 z j₀ (hz.1 j₀)
  set dir := solSp τ X j₀ ⊓ LinearMap.ker σ₀
  let Λ : AffineSubspace ℝ (CoefSp τ) := AffineSubspace.mk' (q z₀ hz₀) dir
  -- the points from coordinates
  let β : CoefSp τ →ₗ[ℝ] (Fin m → 𝔼) :=
    LinearMap.pi fun j => (Fintype.linearCombination ℝ fun v : ↥(τ j) => (v : 𝔼)) ∘ₗ
      LinearMap.proj j
  have hsub : P ⊆ β.toAffineMap '' (Λ : Set (CoefSp τ)) := by
    intro z hz
    refine ⟨q z hz, ?_, ?_⟩
    · rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
      refine ⟨Submodule.sub_mem _ (hsol z hz) (hsol z₀ hz₀), ?_⟩
      show σ₀ (q z hz - q z₀ hz₀) = 0
      rw [map_sub, hσ z hz, hσ z₀ hz₀, sub_self]
    · funext j
      simp only [LinearMap.coe_toAffineMap, β, LinearMap.pi_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.proj_apply, Fintype.linearCombination_apply, q]
      rw [Finset.sum_coe_sort (τ j) fun v => wc z j (hz.1 j) v • v]
      exact hwcz z j (hz.1 j)
  have hΛ : DimLE (Λ : Set (CoefSp τ)) (finrank ℝ dir) :=
    ⟨1, fun _ => Λ, fun x hx => mem_iUnion.2 ⟨0, hx⟩, fun _ => by
      rw [AffineSubspace.direction_mk']⟩
  refine ((hΛ.image β.toAffineMap).mono hsub ?_)
  -- the dimension count
  have hlt : dir < solSp τ X j₀ := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have : σ₀ (q z₀ hz₀) = 0 := (h ▸ hsol z₀ hz₀ : q z₀ hz₀ ∈ dir).2
    rw [hσ z₀ hz₀] at this
    exact one_ne_zero this
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 : finrank ℝ (solSp τ X j₀) ≤ finrank ℝ ↥(⨅ j ∈ S,
      Submodule.span ℝ ((fun v => liftw (g j v) 1) '' (τ j : Set 𝔼))) + ∑ j, #(τ j \ Cs j) :=
    finrank_solSp_le τ X j₀ S Cs hCs hli
  have h3 : ((∑ j, #(τ j \ Cs j) : ℕ) : ℤ) = ∑ j, (#(τ j \ Cs j) : ℤ) := by push_cast; rfl
  omega

/-- **The dimension of a piece** (one map for all carriers). -/
theorem piece_dimLE {K : SimplicialComplex ℝ 𝔼} {m : ℕ} (τ : Fin m → Finset 𝔼)
    (hτ : ∀ j, τ j ∈ K.faces) (j₀ : Fin m) (g : 𝔼 → Fin d → ℝ)
    (Aff : Fin m → 𝔼 →ᵃ[ℝ] (Fin d → ℝ)) (hAff : ∀ j, EqOn g (Aff j) (convexHull ℝ (τ j : Set 𝔼)))
    (S : Finset (Fin m)) (Cs : Fin m → Finset 𝔼) (hCs : ∀ j, Cs j ⊆ τ j)
    (hli : ∀ j, LinearIndependent ℝ fun v : ↥(Cs j) => liftw (g v) 1) {B : ℤ}
    (hB : (finrank ℝ ↥(⨅ j ∈ S, Submodule.span ℝ ((fun v => liftw (g v) 1) '' (τ j : Set 𝔼))) :
      ℤ) ≤ B) :
    DimLE {z : Fin m → 𝔼 | (∀ j, z j ∈ openS (τ j)) ∧ ∀ j l, g (z j) = g (z l)}
      (B + ∑ j, (#(τ j \ Cs j) : ℤ) - 1) :=
  piece_dimLE' τ hτ j₀ (fun _ => g) Aff hAff S Cs hCs hli hB

end AdmissiblePrescribable.PLGen
