module

public import TopComb.AlgebraicHelly.ShatterKoszulE1
public import TopComb.AlgebraicHelly.ShatterSpectralRanks

/-! # Exact ranks of Koszul spectral page maps

The first-page product comparison is natural, so the rank on that
page is the sum of the ranks of its support-cohomology maps.
The next-page rank inequality then bounds the incoming E₂-map.
-/

@[expose] public section
noncomputable section

open CategoryTheory Module HomologicalComplex TopComb.Leray.ShatterKoszul
universe u v w
namespace TopComb.AlgebraicHelly

variable {F : Type v} [Field F]

section ProductRanks

variable {I : Type w} {A B : I → Type w}
    [∀ i, AddCommGroup (A i)] [∀ i, Module F (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)]

/-- A coordinatewise product of a family of linear maps. -/
def shatterProductMap (f : ∀ i, A i →ₗ[F] B i) : (∀ i, A i) →ₗ[F] (∀ i, B i) where
  toFun x i := f i (x i)
  map_add' x y := by funext i; exact map_add (f i) (x i) (y i)
  map_smul' a x := by funext i; exact map_smul (f i) a (x i)

/-- The image of a product map is the product of the images, as a
linear equivalence. -/
def shatterProductRangeEquiv (f : ∀ i, A i →ₗ[F] B i) :
    LinearMap.range (shatterProductMap f) ≃ₗ[F] (∀ i, LinearMap.range (f i)) where
  toFun x i := ⟨x.1 i,by
    obtain ⟨y,hy⟩ := x.2
    exact ⟨y i,congrFun hy i⟩⟩
  invFun y := ⟨fun i => (y i).1,by
    classical
    choose x hx using fun i => (y i).2
    exact ⟨x,funext hx⟩⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv y := by funext i; apply Subtype.ext; rfl
  map_add' x y := by funext i; apply Subtype.ext; rfl
  map_smul' a x := by funext i; apply Subtype.ext; rfl

/-- Exact sum of ranks of a finite product of linear maps. -/
theorem shatterProductMap_rank [Fintype I] (f : ∀ i, A i →ₗ[F] B i)
    [∀ i, Module.Finite F (LinearMap.range (f i))] :
    finrank F (LinearMap.range (shatterProductMap f)) =
      ∑ i, finrank F (LinearMap.range (f i)) :=
  (shatterProductRangeEquiv f).finrank_eq.trans (Module.finrank_pi_fintype F)

/-- Conjugating a map by source and target linear equivalences
identifying it with a product map gives its exact rank. -/
theorem shatter_rank_of_product_conjugacy [Fintype I]
    {X Y : Type w} [AddCommGroup X] [Module F X] [Module.Finite F X]
    [AddCommGroup Y] [Module F Y]
    (a : X ≃ₗ[F] (∀ i, A i)) (b : Y ≃ₗ[F] (∀ i,B i))
    (g : X →ₗ[F] Y) (f : ∀ i, A i →ₗ[F] B i)
    [∀ i, Module.Finite F (LinearMap.range (f i))]
    (h : b.toLinearMap.comp g = (shatterProductMap f).comp a.toLinearMap) :
    finrank F (LinearMap.range g) = ∑ i, finrank F (LinearMap.range (f i)) := by
  have h₁ := shatter_rank_comp_injective g b.toLinearMap b.injective
  rw [h,shatter_range_comp_surjective _ _ a.surjective,shatterProductMap_rank] at h₁
  exact h₁.symm

end ProductRanks

namespace ShatterRestrictionCochains

variable {ι : Type w} [DecidableEq ι] [Fintype ι]
    {C C' : ShatterRestrictionCochains.{w,v,w} ι F}
    {J : Type w} [DecidableEq J] [Fintype J] [CharP F 2]

/-- The rank on E₁ is the sum of the individual support-cohomology
ranks over the exterior slots and exponent vectors. -/
theorem firstPageSupport_rank (f : ShatterRestrictionCochains.Hom C C')
    (b : J → ι → F) (N e k : ℕ) (hN : e+k=N) (q : ℤ)
    [Fintype (KoszulCoefficientIndex J ι e k)]
    [Module.Finite F (((C.linearKoszulBicomplex b N).filtration.spectralSequence.page 1).X (-(e : ℤ),q))]
    (hfinite : ∀ s : KoszulCoefficientIndex J ι e k, Module.Finite F
      (LinearMap.range (homologyMap (f.supportMap s.2.1.support) q).hom)) :
    finrank F (LinearMap.range (((f.linearKoszulSpectralMap b N).hom 1 zero_le_one).f
      (-(e : ℤ),q)).hom) =
      ∑ s : KoszulCoefficientIndex J ι e k,
        finrank F (LinearMap.range (homologyMap (f.supportMap s.2.1.support) q).hom) := by
  let := hfinite
  apply shatter_rank_of_product_conjugacy (C.firstPageSupportEquiv b N e k hN q)
    (C'.firstPageSupportEquiv b N e k hN q) _ (fun s => (homologyMap (f.supportMap s.2.1.support) q).hom)
  apply LinearMap.ext
  intro x
  funext s
  exact C.firstPageSupportEquiv_natural f b N e k hN q x s

/-- The E₂ rank is bounded by that sum on E₁. -/
theorem secondPageSupport_rank_le (f : ShatterRestrictionCochains.Hom C C')
    (b : J → ι → F) (N e k : ℕ) (hN : e+k=N) (q : ℤ)
    [Fintype (KoszulCoefficientIndex J ι e k)]
    [Module.Finite F (((C.linearKoszulBicomplex b N).filtration.spectralSequence.page 1).X (-(e : ℤ),q))]
    (hfinite : ∀ s : KoszulCoefficientIndex J ι e k, Module.Finite F
      (LinearMap.range (homologyMap (f.supportMap s.2.1.support) q).hom)) :
    finrank F (LinearMap.range (((f.linearKoszulSpectralMap b N).hom 2 (by omega)).f
      (-(e : ℤ),q)).hom) ≤
      ∑ s : KoszulCoefficientIndex J ι e k,
        finrank F (LinearMap.range (homologyMap (f.supportMap s.2.1.support) q).hom) := by
  exact (shatter_rank_spectral_succ_le (f.linearKoszulSpectralMap b N) 1 zero_le_one
    (-(e : ℤ),q)).trans_eq (firstPageSupport_rank f b N e k hN q hfinite)

end ShatterRestrictionCochains

end TopComb.AlgebraicHelly
